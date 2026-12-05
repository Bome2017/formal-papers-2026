module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madalina Erascu, Johannes Middeke,
   "Automatic Generation of Polynomial Symmetry Breaking Constraints", arXiv:2602.08297,
   https://arxiv.org/abs/2602.08297. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08297.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Order.Real

/-!
# Main Symmetry Breaking Theorems and Fundamental Regions

This module formalizes Section 2 of Erascu and Middeke, *Automatic Generation of Polynomial
Symmetry Breaking Constraints* (`arXiv:2602.08297`):

- `thm_mainResult` (`thm:MainResult`, `main.tex:517-543`): for any feasible integer program
  `(IP)`, any polynomial `h ∈ ℝ[x]`, and any symmetry `P ∈ G`, there exists an optimal solution
  `y*` satisfying `h(P y*) - h(y*) ≤ 0`.
- `thm_mainResult_family` (Remark, `main.tex:546-559`): simultaneously adding all inequalities
  `h(P x) - h(x) ≤ 0` for any subset `S ⊆ G` preserves feasibility and optimal solutions.
- `isSymmetryBreaker_polySymmetryBreaker_of_ne`: whenever `h(P x*) ≠ h(x*)` for some optimal
  `x*`, the inequality `h(P x) - h(x) ≤ 0` is a strict `IsSymmetryBreaker`.
- The two-variable Example (`main.tex:573-615`, Figure 1 `main.tex:339-424`) for all three base
  polynomials `2x + y²`, `x³ - 3x`, and `2x + y`.
- Remark on linear base polynomials (`main.tex:618-627`) and equivalence with the Euclidean
  distance criterion of Margot (`[50Years, Thm. 17.3]`).
- `thm_fundamentalRegion` (`thm:FundamentalRegion`, `main.tex:653-710`) and its generalization
  `isFundamentalRegion_fundamentalCandidate_of_finite` to arbitrary finite subgroups
  `G ≤ O_n(ℝ)` (`main.tex:650-651`), proved unconditionally via density of the non-vanishing
  locus of nonzero real multivariate polynomials (alongside
  `closure_strictBreakerRegion_ssubset_nonStrict`, demonstrating that the paper's intermediate
  closure equality at `main.tex:699-703` can fail strictly at isolated zeros).
- Existence of a linear base polynomial satisfying the hypotheses of `thm:FundamentalRegion`
  (Remark, `main.tex:713-719`, both explicitly for `G ≤ Π_n` and for any finite `G ≤ O_n(ℝ)`).
-/

public section

namespace Papers.arxiv_2602_08297

open Matrix MvPolynomial

/-! ### Theorem 1 (`thm:MainResult`) and Simultaneous Families (Remark 1) -/

/-- Strong orbit form of `thm:MainResult` (`main.tex:517-543`): given an optimal solution `x*`
of `(IP)` and any `h ∈ ℝ[x]`, there exists `Q ∈ G` such that `y* = Q x*` is optimal and
satisfies `h(P y*) - h(y*) ≤ 0` simultaneously for all `P ∈ G`. -/
theorem exists_isOptimal_in_orbit_forall_polySymmetryBreaker_le_zero {m n : ℕ}
    (ip : IntegerProgram m n) {x : Fin n → ℝ} (hx : ip.IsOptimal x)
    (h : MvPolynomial (Fin n) ℝ) :
    ∃ Q ∈ ip.symmetryGroup,
      let y : Fin n → ℝ := (Q : Matrix (Fin n) (Fin n) ℝ) *ᵥ x
      ip.IsOptimal y ∧
        ∀ P ∈ ip.symmetryGroup,
          MvPolynomial.eval y (polySymmetryBreaker (P : Matrix (Fin n) (Fin n) ℝ) h) ≤ 0 := by
  classical
  have : Fintype ip.symmetryGroup := Fintype.ofFinite ip.symmetryGroup
  have hne : (Finset.univ : Finset ip.symmetryGroup).Nonempty :=
    ⟨⟨1, ip.symmetryGroup.one_mem⟩, Finset.mem_univ _⟩
  obtain ⟨Q, _, hQmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset ip.symmetryGroup)
      (fun R : ip.symmetryGroup ↦
        MvPolynomial.eval ((R.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) h) hne
  refine ⟨Q.1, Q.2, ip.isOptimal_mulVec_of_mem_symmetryGroup Q.2 hx, ?_⟩
  intro P hP
  rw [eval_polySymmetryBreaker, sub_nonpos]
  have hPQ : (⟨P * Q.1, ip.symmetryGroup.mul_mem hP Q.2⟩ : ip.symmetryGroup) ∈ Finset.univ :=
    Finset.mem_univ _
  have hle := hQmax ⟨P * Q.1, ip.symmetryGroup.mul_mem hP Q.2⟩ hPQ
  simpa only [Matrix.UnitaryGroup.mul_val, Matrix.mulVec_mulVec] using hle

/-- Theorem (`thm:MainResult`, `main.tex:517-528`): for any feasible integer program `(IP)`,
any polynomial `h ∈ ℝ[x]`, and any symmetry `P ∈ G`, there exists an optimal solution `y*`
satisfying `h(P y*) - h(y*) ≤ 0`. -/
theorem thm_mainResult {m n : ℕ} (ip : IntegerProgram m n)
    (hfeas : ∃ x, ip.IsFeasible x) (h : MvPolynomial (Fin n) ℝ)
    {P : Matrix.orthogonalGroup (Fin n) ℝ} (hP : P ∈ ip.symmetryGroup) :
    ∃ y : Fin n → ℝ, ip.IsOptimal y ∧
      MvPolynomial.eval ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) h - MvPolynomial.eval y h ≤ 0 := by
  obtain ⟨x, hx⟩ := ip.exists_isOptimal_of_exists_isFeasible hfeas
  obtain ⟨Q, _, hopt, hle⟩ :=
    exists_isOptimal_in_orbit_forall_polySymmetryBreaker_le_zero ip hx h
  refine ⟨(Q : Matrix (Fin n) (Fin n) ℝ) *ᵥ x, hopt, ?_⟩
  simpa only [eval_polySymmetryBreaker] using hle P hP

/-- Remark 1 (`main.tex:546-559`): for any fixed polynomial `h ∈ ℝ[x]` and any subset `S ⊆ G`,
there exists an optimal solution `y*` simultaneously satisfying `h(P y*) - h(y*) ≤ 0` for all
`P ∈ S`, so adding the entire family to `(IP)` preserves feasibility and optimality. -/
theorem thm_mainResult_family {m n : ℕ} (ip : IntegerProgram m n)
    (hfeas : ∃ x, ip.IsFeasible x) (h : MvPolynomial (Fin n) ℝ)
    (S : Set (Matrix.orthogonalGroup (Fin n) ℝ)) (hS : S ⊆ (ip.symmetryGroup : Set _)) :
    ∃ y : Fin n → ℝ,
      ip.IsOptimalWithConstraint
        (fun z ↦ ∀ P ∈ S, MvPolynomial.eval z
          (polySymmetryBreaker (P : Matrix (Fin n) (Fin n) ℝ) h) ≤ 0) y ∧
      ip.IsOptimal y := by
  obtain ⟨x, hx⟩ := ip.exists_isOptimal_of_exists_isFeasible hfeas
  obtain ⟨Q, _, hopt, hle⟩ :=
    exists_isOptimal_in_orbit_forall_polySymmetryBreaker_le_zero ip hx h
  exact ip.exists_isOptimalWithConstraint_of_exists_isOptimal
    ⟨(Q : Matrix (Fin n) (Fin n) ℝ) *ᵥ x, hopt, fun P hPS ↦ hle P (hS hPS)⟩

/-- Any optimal solution of `(IP)` augmented with a family `{h(Px) - h(x) ≤ 0 | P ∈ S}`
(`S ⊆ G`) is optimal for the original problem `(IP)` (`main.tex:546-559`). -/
theorem isOptimal_of_isOptimalWithConstraint_family {m n : ℕ} (ip : IntegerProgram m n)
    (hfeas : ∃ x, ip.IsFeasible x) (h : MvPolynomial (Fin n) ℝ)
    (S : Set (Matrix.orthogonalGroup (Fin n) ℝ)) (hS : S ⊆ (ip.symmetryGroup : Set _))
    {z : Fin n → ℝ}
    (hz : ip.IsOptimalWithConstraint
      (fun w ↦ ∀ P ∈ S, MvPolynomial.eval w
        (polySymmetryBreaker (P : Matrix (Fin n) (Fin n) ℝ) h) ≤ 0) z) :
    ip.IsOptimal z := by
  obtain ⟨y, hycon, hyopt⟩ := thm_mainResult_family ip hfeas h S hS
  exact ip.isOptimal_of_isOptimalWithConstraint
    ⟨y, hyopt, ((ip.isOptimalWithConstraint_iff _ _).mp hycon).1.2⟩ hz

/-- If `h` is invariant under `P`, then the polynomial breaker `h(Px) - h(x)` is identically
zero (`main.tex:562-564`). -/
theorem polySymmetryBreaker_eq_zero_of_invariant {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (h : MvPolynomial (Fin n) ℝ)
    (hinv : substMatrix P h = h) :
    polySymmetryBreaker P h = 0 := by
  rw [polySymmetryBreaker_eq_sub, hinv, sub_self]

/-- A `G`-invariant polynomial `h` yields a trivial predicate `0 ≤ 0` that is never an
`IsSymmetryBreaker` (`main.tex:562-564`). -/
theorem not_isSymmetryBreaker_of_invariant {m n : ℕ} (ip : IntegerProgram m n)
    {P : Matrix.orthogonalGroup (Fin n) ℝ} (h : MvPolynomial (Fin n) ℝ)
    (hinv : substMatrix (P : Matrix (Fin n) (Fin n) ℝ) h = h) :
    ¬ ip.IsSymmetryBreaker
      (fun x ↦ MvPolynomial.eval x
        (polySymmetryBreaker (P : Matrix (Fin n) (Fin n) ℝ) h) ≤ 0) := by
  intro hsb
  rcases (ip.isSymmetryBreaker_iff _).mp hsb with ⟨x, _, _, Q, _, hQ⟩
  rw [polySymmetryBreaker_eq_zero_of_invariant _ _ hinv, map_zero] at hQ
  exact hQ le_rfl

/-- If `h(P x*) ≠ h(x*)` for some optimal solution `x*` and `P ∈ G`, then `h(P x) - h(x) ≤ 0`
satisfies the strict `IsSymmetryBreaker` definition (`main.tex:476-482`). -/
theorem isSymmetryBreaker_polySymmetryBreaker_of_ne {m n : ℕ} (ip : IntegerProgram m n)
    {P : Matrix.orthogonalGroup (Fin n) ℝ} (hP : P ∈ ip.symmetryGroup)
    (h : MvPolynomial (Fin n) ℝ) {x : Fin n → ℝ} (hx : ip.IsOptimal x)
    (hne : MvPolynomial.eval ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) h ≠ MvPolynomial.eval x h) :
    ip.IsSymmetryBreaker
      (fun z ↦ MvPolynomial.eval z
        (polySymmetryBreaker (P : Matrix (Fin n) (Fin n) ℝ) h) ≤ 0) := by
  obtain ⟨Q, hQ, hoptQ, hleQ⟩ :=
    exists_isOptimal_in_orbit_forall_polySymmetryBreaker_le_zero ip hx h
  let pG : ip.symmetryGroup := ⟨P, hP⟩
  have hfin : IsOfFinOrder pG := isOfFinOrder_of_finite pG
  set k : ℕ := orderOf pG
  have hkpos : 0 < k := hfin.orderOf_pos
  have hpowk : (pG ^ k : ip.symmetryGroup) = 1 := pow_orderOf_eq_one pG
  -- Define orbit sequence `s r = h(P^r x)`. Since `s k = s 0` and `s 1 ≠ s 0`, some step rises.
  let s : ℕ → ℝ := fun r ↦
    MvPolynomial.eval (((pG ^ r : ip.symmetryGroup).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) h
  have hrise : ∃ r : ℕ, s r < s (r + 1) := by
    by_contra hall
    push Not at hall
    have hanti : ∀ r : ℕ, s (r + 1) ≤ s 1 := by
      intro r
      induction r with
      | zero => exact le_rfl
      | succ r ih => exact le_trans (hall (r + 1)) ih
    have hs1_le_s0 : s 1 ≤ s 0 := hall 0
    have hsk_le_s1 : s k ≤ s 1 := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
      rw [hj]
      exact hanti j
    have hsk_eq_s0 : s k = s 0 := by
      dsimp only [s]
      rw [hpowk]
      rfl
    have hs1_eq_s0 : s 1 = s 0 := le_antisymm hs1_le_s0 (hsk_eq_s0 ▸ hsk_le_s1)
    have hs1 : s 1 = MvPolynomial.eval ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) h := by
      dsimp only [s, pG]
      rw [pow_one]
    have hs0 : s 0 = MvPolynomial.eval x h := by
      dsimp only [s]
      rw [pow_zero]
      change MvPolynomial.eval ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) h = _
      rw [Matrix.one_mulVec]
    exact hne (hs1 ▸ hs0 ▸ hs1_eq_s0)
  rcases hrise with ⟨r, hr⟩
  rw [ip.isSymmetryBreaker_iff]
  refine ⟨(Q : Matrix (Fin n) (Fin n) ℝ) *ᵥ x, hoptQ, hleQ P hP,
    (pG ^ r).1 * Q⁻¹, ip.symmetryGroup.mul_mem (pG ^ r).2 (ip.symmetryGroup.inv_mem hQ), ?_⟩
  rw [eval_polySymmetryBreaker, not_le, sub_pos]
  have hvec1 :
      (((pG ^ r).1 * Q⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ
        ((Q : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) =
      ((pG ^ r).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x := by
    rw [Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec, orthogonal_inv_mulVec_mulVec]
  have hvec2 :
      (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ (((pG ^ r).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) =
      ((pG ^ (r + 1) : ip.symmetryGroup).1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x := by
    rw [Matrix.mulVec_mulVec, ← Matrix.UnitaryGroup.mul_val]
    have hmul : P * (pG ^ r).1 = (pG ^ (r + 1) : ip.symmetryGroup).1 := by
      change (pG * pG ^ r : ip.symmetryGroup).1 = (pG ^ (r + 1) : ip.symmetryGroup).1
      rw [pow_succ']
    rw [hmul]
  rw [hvec1, hvec2]
  exact hr

/-! ### Two-Variable Example (`main.tex:573-615`, Figure 1) -/

/-- The two-variable integer program from the Example (`main.tex:573-582`):
minimize `x + y` subject to `x + y ≥ 1` and `x, y ∈ {0, 1}`. -/
noncomputable def exampleIP : IntegerProgram 1 2 where
  objective := MvPolynomial.X 0 + MvPolynomial.X 1
  constraintMatrix := Matrix.of fun _ _ ↦ 1
  constraintRhs := fun _ ↦ 1
  domain := {0, 1}

/-- The transposition `(0 1) ∈ S_2` (written `(1 2)` in 1-indexed notation at `main.tex:585`). -/
def swapFin2 : Equiv.Perm (Fin 2) :=
  Equiv.swap 0 1

/-- The feasible points of `exampleIP` are `(1, 0)`, `(0, 1)`, and `(1, 1)`. -/
theorem exampleIP_isFeasible_iff (v : Fin 2 → ℝ) :
    exampleIP.IsFeasible v ↔ v = ![1, 0] ∨ v = ![0, 1] ∨ v = ![1, 1] := by
  rw [exampleIP.isFeasible_iff]
  constructor
  · rintro ⟨hdom, hcon⟩
    have h0 : v 0 = 0 ∨ v 0 = 1 := by
      simpa [exampleIP] using hdom 0
    have h1 : v 1 = 0 ∨ v 1 = 1 := by
      simpa [exampleIP] using hdom 1
    have hsum : 1 ≤ v 0 + v 1 := by
      have h := hcon 0
      simpa [exampleIP, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    rcases h0 with hv0 | hv0 <;> rcases h1 with hv1 | hv1
    · linarith
    · right; left; ext i; fin_cases i <;> simp [hv0, hv1]
    · left; ext i; fin_cases i <;> simp [hv0, hv1]
    · right; right; ext i; fin_cases i <;> simp [hv0, hv1]
  · rintro (rfl | rfl | rfl) <;>
    · refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i <;> simp [exampleIP]
      · fin_cases i
        simp [exampleIP, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The optimal solutions of `exampleIP` are `(1, 0)` and `(0, 1)` (`main.tex:595-596`). -/
theorem exampleIP_isOptimal_iff (v : Fin 2 → ℝ) :
    exampleIP.IsOptimal v ↔ v = ![1, 0] ∨ v = ![0, 1] := by
  rw [exampleIP.isOptimal_iff]
  have heval : ∀ w : Fin 2 → ℝ, MvPolynomial.eval w exampleIP.objective = w 0 + w 1 := by
    intro w
    simp [exampleIP]
  constructor
  · rintro ⟨hfeas, hmin⟩
    rcases (exampleIP_isFeasible_iff v).mp hfeas with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have h10 : exampleIP.IsFeasible ![1, 0] := (exampleIP_isFeasible_iff _).mpr (Or.inl rfl)
      have hle := hmin ![1, 0] h10
      rw [heval, heval] at hle
      norm_num at hle
  · rintro (rfl | rfl)
    · refine ⟨(exampleIP_isFeasible_iff _).mpr (Or.inl rfl), fun y hy ↦ ?_⟩
      rcases (exampleIP_isFeasible_iff y).mp hy with rfl | rfl | rfl <;>
        · simp only [heval]; norm_num
    · refine ⟨(exampleIP_isFeasible_iff _).mpr (Or.inr (Or.inl rfl)), fun y hy ↦ ?_⟩
      rcases (exampleIP_isFeasible_iff y).mp hy with rfl | rfl | rfl <;>
        · simp only [heval]; norm_num

/-- The symmetry group of `exampleIP` is all of `Π_2 = {1, M_{(1 2)}}` (`main.tex:583-585`). -/
theorem exampleIP_symmetryGroup_eq :
    exampleIP.symmetryGroup = permMatrixGroup 2 := by
  apply le_antisymm
  · exact exampleIP.symmetryGroup_le_permMatrixGroup
  · intro P hP
    rw [exampleIP.mem_symmetryGroup_iff, exampleIP.isSymmetry_iff]
    rcases mem_permMatrixGroup_iff.mp hP with ⟨σ, hσ⟩
    refine ⟨hP, fun x _ ↦ ?_⟩
    rw [hσ, Matrix.permMatrix_mulVec]
    have hsum : (x ∘ σ) 0 + (x ∘ σ) 1 = x 0 + x 1 := by
      simpa [Fin.sum_univ_two] using Equiv.sum_comp σ x
    constructor
    · simp only [exampleIP, map_add, eval_X]
      exact hsum
    · have hcon : ∀ w : Fin 2 → ℝ,
          (exampleIP.constraintRhs ≤ exampleIP.constraintMatrix *ᵥ w) ↔ 1 ≤ w 0 + w 1 := by
        intro w
        constructor
        · intro h
          simpa [exampleIP, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h 0
        · intro h i
          fin_cases i
          simpa [exampleIP, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
      rw [hcon, hcon, hsum]

/-- First base polynomial `h₁(x, y) = 2x + y²` from the Example (`main.tex:586-598`). -/
noncomputable def exampleBasePoly₁ : MvPolynomial (Fin 2) ℝ :=
  2 * MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2

/-- Second base polynomial `h₂(x, y) = x³ - 3x` from the Example (`main.tex:600-606`). -/
noncomputable def exampleBasePoly₂ : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 3 - 3 * MvPolynomial.X 0

/-- Third base polynomial `h₃(x, y) = 2x + y` from the Example (`main.tex:608-615`). -/
noncomputable def exampleBasePoly₃ : MvPolynomial (Fin 2) ℝ :=
  2 * MvPolynomial.X 0 + MvPolynomial.X 1

/-- Explicit algebraic formula `2y + x² - 2x - y²` for the first example symmetry breaker
(`main.tex:588-594`). -/
theorem exampleBreaker₁_eq :
    polySymmetryBreaker (swapFin2.permMatrix ℝ) exampleBasePoly₁ =
      2 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 0 -
        MvPolynomial.X 1 ^ 2 := by
  rw [polySymmetryBreaker_eq_sub, substMatrix_permMatrix, exampleBasePoly₁]
  simp only [map_add, map_mul, map_pow, map_ofNat, rename_X, swapFin2, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  ring

/-- For `h₁ = 2x + y²`, `(1, 0)` satisfies the breaker inequality, `(0, 1)` violates it, and the
inequality is a genuine symmetry breaker (`main.tex:596-598`). -/
theorem exampleBreaker₁_spec :
    MvPolynomial.eval (![1, 0] : Fin 2 → ℝ)
        (polySymmetryBreaker (swapFin2.permMatrix ℝ) exampleBasePoly₁) ≤ 0 ∧
      ¬ (MvPolynomial.eval (![0, 1] : Fin 2 → ℝ)
        (polySymmetryBreaker (swapFin2.permMatrix ℝ) exampleBasePoly₁) ≤ 0) ∧
      exampleIP.IsSymmetryBreaker
        (fun v ↦ MvPolynomial.eval v
          (polySymmetryBreaker (swapFin2.permMatrix ℝ) exampleBasePoly₁) ≤ 0) := by
  have h1 : MvPolynomial.eval (![1, 0] : Fin 2 → ℝ)
      (polySymmetryBreaker (swapFin2.permMatrix ℝ) exampleBasePoly₁) ≤ 0 := by
    rw [exampleBreaker₁_eq]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have h2 : ¬ (MvPolynomial.eval (![0, 1] : Fin 2 → ℝ)
      (polySymmetryBreaker (swapFin2.permMatrix ℝ) exampleBasePoly₁) ≤ 0) := by
    rw [exampleBreaker₁_eq]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  refine ⟨h1, h2, (exampleIP.isSymmetryBreaker_iff _).mpr ⟨![1, 0],
    (exampleIP_isOptimal_iff _).mpr (Or.inl rfl), h1, permMatrixOrthogonal swapFin2, ?_, ?_⟩⟩
  · rw [exampleIP_symmetryGroup_eq]
    exact permMatrixOrthogonal_mem_permMatrixGroup swapFin2
  · have hswap : (permMatrixOrthogonal swapFin2 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        (![1, 0] : Fin 2 → ℝ) = ![0, 1] := by
      rw [permMatrixOrthogonal_coe, Matrix.permMatrix_mulVec]
      ext i
      fin_cases i <;> simp [swapFin2]
    rw [hswap]
    exact h2

/-- Explicit algebraic formula `y³ - 3y + 3x - x³` for the second example symmetry breaker
(`main.tex:600-604`). -/
theorem exampleBreaker₂_eq :
    polySymmetryBreaker (swapFin2.permMatrix ℝ) exampleBasePoly₂ =
      MvPolynomial.X 1 ^ 3 - 3 * MvPolynomial.X 1 + 3 * MvPolynomial.X 0 -
        MvPolynomial.X 0 ^ 3 := by
  rw [polySymmetryBreaker_eq_sub, substMatrix_permMatrix, exampleBasePoly₂]
  simp only [map_sub, map_mul, map_pow, map_ofNat, rename_X, swapFin2, Equiv.swap_apply_left]
  ring

/-- For `h₂ = x³ - 3x`, `(0, 1)` satisfies the breaker inequality, `(1, 0)` violates it, and the
inequality is a genuine symmetry breaker (`main.tex:605-606`). -/
theorem exampleBreaker₂_spec :
    MvPolynomial.eval (![0, 1] : Fin 2 → ℝ)
        (polySymmetryBreaker (swapFin2.permMatrix ℝ) exampleBasePoly₂) ≤ 0 ∧
      ¬ (MvPolynomial.eval (![1, 0] : Fin 2 → ℝ)
        (polySymmetryBreaker (swapFin2.permMatrix ℝ) exampleBasePoly₂) ≤ 0) ∧
      exampleIP.IsSymmetryBreaker
        (fun v ↦ MvPolynomial.eval v
          (polySymmetryBreaker (swapFin2.permMatrix ℝ) exampleBasePoly₂) ≤ 0) := by
  have h1 : MvPolynomial.eval (![0, 1] : Fin 2 → ℝ)
      (polySymmetryBreaker (swapFin2.permMatrix ℝ) exampleBasePoly₂) ≤ 0 := by
    rw [exampleBreaker₂_eq]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have h2 : ¬ (MvPolynomial.eval (![1, 0] : Fin 2 → ℝ)
      (polySymmetryBreaker (swapFin2.permMatrix ℝ) exampleBasePoly₂) ≤ 0) := by
    rw [exampleBreaker₂_eq]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  refine ⟨h1, h2, (exampleIP.isSymmetryBreaker_iff _).mpr ⟨![0, 1],
    (exampleIP_isOptimal_iff _).mpr (Or.inr rfl), h1, permMatrixOrthogonal swapFin2, ?_, ?_⟩⟩
  · rw [exampleIP_symmetryGroup_eq]
    exact permMatrixOrthogonal_mem_permMatrixGroup swapFin2
  · have hswap : (permMatrixOrthogonal swapFin2 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        (![0, 1] : Fin 2 → ℝ) = ![1, 0] := by
      rw [permMatrixOrthogonal_coe, Matrix.permMatrix_mulVec]
      ext i
      fin_cases i <;> simp [swapFin2]
    rw [hswap]
    exact h2

/-- Explicit algebraic formula `y - x` for the third (linear) example symmetry breaker
(`main.tex:608-612`). -/
theorem exampleBreaker₃_eq :
    polySymmetryBreaker (swapFin2.permMatrix ℝ) exampleBasePoly₃ =
      MvPolynomial.X 1 - MvPolynomial.X 0 := by
  rw [polySymmetryBreaker_eq_sub, substMatrix_permMatrix, exampleBasePoly₃]
  simp only [map_add, map_mul, map_ofNat, rename_X, swapFin2, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  ring

/-- For `h₃ = 2x + y`, `(1, 0)` satisfies `y - x ≤ 0`, `(0, 1)` violates it, and the inequality
is a genuine symmetry breaker (`main.tex:608-615`). -/
theorem exampleBreaker₃_spec :
    MvPolynomial.eval (![1, 0] : Fin 2 → ℝ)
        (polySymmetryBreaker (swapFin2.permMatrix ℝ) exampleBasePoly₃) ≤ 0 ∧
      ¬ (MvPolynomial.eval (![0, 1] : Fin 2 → ℝ)
        (polySymmetryBreaker (swapFin2.permMatrix ℝ) exampleBasePoly₃) ≤ 0) ∧
      exampleIP.IsSymmetryBreaker
        (fun v ↦ MvPolynomial.eval v
          (polySymmetryBreaker (swapFin2.permMatrix ℝ) exampleBasePoly₃) ≤ 0) := by
  have h1 : MvPolynomial.eval (![1, 0] : Fin 2 → ℝ)
      (polySymmetryBreaker (swapFin2.permMatrix ℝ) exampleBasePoly₃) ≤ 0 := by
    rw [exampleBreaker₃_eq]
    simp only [map_sub, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have h2 : ¬ (MvPolynomial.eval (![0, 1] : Fin 2 → ℝ)
      (polySymmetryBreaker (swapFin2.permMatrix ℝ) exampleBasePoly₃) ≤ 0) := by
    rw [exampleBreaker₃_eq]
    simp only [map_sub, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  refine ⟨h1, h2, (exampleIP.isSymmetryBreaker_iff _).mpr ⟨![1, 0],
    (exampleIP_isOptimal_iff _).mpr (Or.inl rfl), h1, permMatrixOrthogonal swapFin2, ?_, ?_⟩⟩
  · rw [exampleIP_symmetryGroup_eq]
    exact permMatrixOrthogonal_mem_permMatrixGroup swapFin2
  · have hswap : (permMatrixOrthogonal swapFin2 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        (![1, 0] : Fin 2 → ℝ) = ![0, 1] := by
      rw [permMatrixOrthogonal_coe, Matrix.permMatrix_mulVec]
      ext i
      fin_cases i <;> simp [swapFin2]
    rw [hswap]
    exact h2

/-! ### Linear Base Polynomials and Margot's Linear Symmetry Breakers (Remark 2) -/

/-- The linear base polynomial `h_v(x) = ∑ᵢ vᵢ xᵢ` associated with a vector `v ∈ ℝ^n`
(`main.tex:619-624`). -/
noncomputable def linearBasePoly {n : ℕ} (v : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, MvPolynomial.C (v i) * MvPolynomial.X i

/-- Evaluation of `linearBasePoly v` is the dot product `v ⬝ᵥ x`. -/
@[simp]
theorem eval_linearBasePoly {n : ℕ} (v x : Fin n → ℝ) :
    MvPolynomial.eval x (linearBasePoly v) = v ⬝ᵥ x := by
  simp [linearBasePoly, dotProduct]

/-- For a linear base polynomial `h_v`, the symmetry breaker `h_v(Px) - h_v(x)` evaluates to
the linear form `(Pᵀ v - v) ⬝ᵥ x` (`main.tex:619-624`). -/
theorem eval_polySymmetryBreaker_linearBasePoly {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (v x : Fin n → ℝ) :
    MvPolynomial.eval x (polySymmetryBreaker P (linearBasePoly v)) = (Pᵀ *ᵥ v - v) ⬝ᵥ x := by
  rw [eval_polySymmetryBreaker, eval_linearBasePoly, eval_linearBasePoly, sub_dotProduct,
    Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Remark 2 (`main.tex:618-627`): for any orthogonal matrix `P ∈ O_n(ℝ)` and base vector
`v ∈ ℝ^n`, the linear symmetry breaker `h_v(Px) - h_v(x) ≤ 0` is equivalent to the Euclidean
Voronoi / fundamental-domain inequality `‖x - v‖² ≤ ‖P x - v‖²` from Margot
(`[50Years, Thm. 17.3]`). -/
theorem eval_polySymmetryBreaker_linearBasePoly_le_zero_iff_sq_dist {n : ℕ}
    (P : Matrix.orthogonalGroup (Fin n) ℝ) (v x : Fin n → ℝ) :
    MvPolynomial.eval x (polySymmetryBreaker (P : Matrix (Fin n) (Fin n) ℝ)
      (linearBasePoly v)) ≤ 0 ↔
      ∑ i : Fin n, (x i - v i) ^ 2 ≤
        ∑ i : Fin n, (((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) i - v i) ^ 2 := by
  have hnorm :
      ∑ i : Fin n, (((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) i) ^ 2 = ∑ i : Fin n, (x i) ^ 2 := by
    have hdot : ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) ⬝ᵥ
        ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) = x ⬝ᵥ x := by
      have horth : (P : Matrix (Fin n) (Fin n) ℝ)ᵀ * (P : Matrix (Fin n) (Fin n) ℝ) = 1 :=
        Matrix.UnitaryGroup.star_mul_self P
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, horth, Matrix.vecMul_one]
    simpa only [dotProduct, sq] using hdot
  have hexpand : ∀ w : Fin n → ℝ,
      ∑ i : Fin n, (w i - v i) ^ 2 =
        (∑ i : Fin n, (w i) ^ 2) - 2 * (v ⬝ᵥ w) + ∑ i : Fin n, (v i) ^ 2 := by
    intro w
    have h1 : ∀ i : Fin n, (w i - v i) ^ 2 = (w i) ^ 2 - 2 * (v i * w i) + (v i) ^ 2 := by
      intro i; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, dotProduct]
  rw [eval_polySymmetryBreaker, eval_linearBasePoly, eval_linearBasePoly,
    hexpand x, hexpand ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x), hnorm]
  constructor <;> intro h <;> linarith

/-! ### Theorem 2 (`thm:FundamentalRegion`) and Density of Non-Vanishing Polynomial Loci -/

/-- The strict region `L_P = {x ∈ ℝ^n | h(P x) - h(x) < 0}` (`main.tex:657`). -/
def strictBreakerRegion {n : ℕ} (h : MvPolynomial (Fin n) ℝ)
    (P : Matrix.orthogonalGroup (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {x | MvPolynomial.eval ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) h - MvPolynomial.eval x h < 0}

/-- The candidate fundamental region `F = ⋂_{P ∈ G \ {1}} L_P` (`main.tex:660`). -/
def fundamentalCandidate {n : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ))
    (h : MvPolynomial (Fin n) ℝ) : Set (Fin n → ℝ) :=
  ⋂ P ∈ (G : Set (Matrix.orthogonalGroup (Fin n) ℝ)),
    ⋂ (_ : P ≠ 1), strictBreakerRegion h P

/-- Membership characterization of `fundamentalCandidate G h` (`main.tex:675`). -/
theorem mem_fundamentalCandidate_iff {n : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ))
    (h : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    x ∈ fundamentalCandidate G h ↔
      ∀ P ∈ G, P ≠ 1 →
        MvPolynomial.eval ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) h < MvPolynomial.eval x h := by
  simp only [fundamentalCandidate, strictBreakerRegion, Set.mem_iInter, Set.mem_ofPred_eq,
    sub_lt_zero, SetLike.mem_coe]

/-- Matrix-vector multiplication by any fixed matrix `A` is continuous on `Fin n → ℝ`. -/
private theorem continuous_mulVec_real {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ A *ᵥ x) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun x : Fin n → ℝ ↦ ∑ j : Fin n, A i j * x j
  have hsum : ∀ s : Finset (Fin n), Continuous fun x : Fin n → ℝ ↦ ∑ j ∈ s, A i j * x j := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous fun _ : Fin n → ℝ ↦ (0 : ℝ))
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (continuous_const.mul (continuous_apply j)).add ih
  exact hsum Finset.univ

/-- Closure commutes with finite indexed unions over a `Finset`. -/
private theorem closure_biUnion_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → Set α) :
    closure (⋃ i ∈ s, f i) = ⋃ i ∈ s, closure (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    have h1 : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by ext x; simp
    have h2 : (⋃ i ∈ insert a s, closure (f i)) = closure (f a) ∪ ⋃ i ∈ s, closure (f i) := by
      ext x; simp
    rw [h1, h2, closure_union, ih]

/-- Each strict region `L_P` is open in `ℝ^n` (`main.tex:669-670`). -/
theorem isOpen_strictBreakerRegion {n : ℕ} (h : MvPolynomial (Fin n) ℝ)
    (P : Matrix.orthogonalGroup (Fin n) ℝ) :
    IsOpen (strictBreakerRegion h P) := by
  have hcont1 : Continuous fun x : Fin n → ℝ ↦
      MvPolynomial.eval ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) h :=
    (MvPolynomial.continuous_eval h).comp
      (continuous_mulVec_real (P : Matrix (Fin n) (Fin n) ℝ))
  have hcont : Continuous fun x : Fin n → ℝ ↦
      MvPolynomial.eval ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) h - MvPolynomial.eval x h :=
    hcont1.sub (MvPolynomial.continuous_eval h)
  exact isOpen_lt hcont continuous_const

/-- Image characterization `P F = {y | ∀ U ∈ G, U ≠ P⁻¹ → h(U y) < h(P⁻¹ y)}`
(`main.tex:679-688`). -/
theorem image_fundamentalCandidate {n : ℕ} (G : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ))
    (h : MvPolynomial (Fin n) ℝ) {P : Matrix.orthogonalGroup (Fin n) ℝ} (hP : P ∈ G) :
    ((fun x ↦ (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) '' fundamentalCandidate G h) =
      {y : Fin n → ℝ | ∀ U ∈ G, U ≠ P⁻¹ →
        MvPolynomial.eval ((U : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) h <
          MvPolynomial.eval (((P⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) *ᵥ y) h} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ U hU hUne
    have hUP : U * P ∈ G := G.mul_mem hU hP
    have hUPne : U * P ≠ 1 := by
      intro heq
      exact hUne (eq_inv_of_mul_eq_one_left heq)
    have hlt := (mem_fundamentalCandidate_iff G h x).mp hx (U * P) hUP hUPne
    rw [Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec] at hlt
    simpa only [orthogonal_inv_mulVec_mulVec] using hlt
  · intro hy
    refine ⟨((P⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ y, ?_,
      orthogonal_mulVec_inv_mulVec P y⟩
    rw [mem_fundamentalCandidate_iff]
    intro Q hQ hQne
    have hQP : Q * P⁻¹ ∈ G := G.mul_mem hQ (G.inv_mem hP)
    have hQPne : Q * P⁻¹ ≠ P⁻¹ := by
      intro heq
      have : Q = 1 := by
        simpa using congrArg (· * P) heq
      exact hQne this
    have hlt := hy (Q * P⁻¹) hQP hQPne
    simpa only [Matrix.UnitaryGroup.mul_val, Matrix.mulVec_mulVec] using hlt

/-- Elementary algebraic-geometry lemma: if a real multivariate polynomial `p ∈ ℝ[x₁, ..., xₙ]`
does not vanish identically on `ℝ^n`, then `{x ∈ ℝ^n | p(x) ≠ 0}` is dense in `ℝ^n`. -/
theorem dense_mvPolynomial_eval_ne_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hne : ∃ x₀ : Fin n → ℝ, MvPolynomial.eval x₀ p ≠ 0) :
    Dense {x : Fin n → ℝ | MvPolynomial.eval x p ≠ 0} := by
  rcases hne with ⟨x₀, hx₀⟩
  rw [Metric.dense_iff]
  intro y ε hε
  -- Restrict `p` to the affine line `t ↦ y + t • (x₀ - y)` as a univariate polynomial `q ∈ ℝ[t]`.
  let lineMap : Fin n → Polynomial ℝ :=
    fun i ↦ Polynomial.C (y i) + Polynomial.C (x₀ i - y i) * Polynomial.X
  have heval_line : ∀ (r : MvPolynomial (Fin n) ℝ) (t : ℝ),
      Polynomial.eval t (MvPolynomial.aeval lineMap r) =
        MvPolynomial.eval (fun i ↦ y i + (x₀ i - y i) * t) r := by
    intro r t
    induction r using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
    | mul_X p₁ i hp₁ =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
      simp [lineMap]
  let q : Polynomial ℝ := MvPolynomial.aeval lineMap p
  have hq_ne : q ≠ 0 := by
    intro hzero
    have h1 := heval_line p 1
    change Polynomial.eval 1 q = _ at h1
    rw [hzero, Polynomial.eval_zero] at h1
    have hpt : (fun i ↦ y i + (x₀ i - y i) * (1 : ℝ)) = x₀ := by
      ext i; ring
    rw [hpt] at h1
    exact hx₀ h1.symm
  let δ : ℝ := ε / (dist x₀ y + 1)
  have hδpos : 0 < δ := by positivity
  have hroots_fin : {t : ℝ | Polynomial.IsRoot q t}.Finite :=
    Polynomial.finite_setOfPred_isRoot hq_ne
  have hdiff : (Set.Ioo (0 : ℝ) δ \ {t : ℝ | Polynomial.IsRoot q t}).Nonempty :=
    ((Set.Ioo_infinite hδpos).sdiff hroots_fin).nonempty
  rcases hdiff with ⟨t, ⟨ht0, htδ⟩, htnotroot⟩
  refine ⟨fun i ↦ y i + (x₀ i - y i) * t, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    have hsub : y i + (x₀ i - y i) * t - y i = (x₀ i - y i) * t := by ring
    rw [hsub, abs_mul, abs_of_pos ht0]
    have hcoord : |x₀ i - y i| ≤ dist x₀ y := by
      simpa [Real.dist_eq] using dist_le_pi_dist x₀ y i
    have hstep1 : |x₀ i - y i| * t ≤ dist x₀ y * t :=
      mul_le_mul_of_nonneg_right hcoord (le_of_lt ht0)
    have hstep2 : dist x₀ y * t < (dist x₀ y + 1) * δ := by
      have h1 : dist x₀ y < dist x₀ y + 1 := lt_add_one _
      calc dist x₀ y * t
          ≤ dist x₀ y * δ := mul_le_mul_of_nonneg_left (le_of_lt htδ) dist_nonneg
        _ < (dist x₀ y + 1) * δ := mul_lt_mul_of_pos_right h1 hδpos
    have hcancel : (dist x₀ y + 1) * δ = ε := by
      dsimp only [δ]
      have hpos : dist x₀ y + 1 ≠ 0 := by positivity
      exact mul_div_cancel₀ ε hpos
    linarith
  · change MvPolynomial.eval (fun i ↦ y i + (x₀ i - y i) * t) p ≠ 0
    rw [← heval_line p t]
    exact htnotroot

/-- Generalization of `thm:FundamentalRegion` (`main.tex:650-651, 653-710`) to any finite
subgroup `G ≤ O_n(ℝ)`: if `L_P ≠ ∅` for every `P ∈ G \ {1}`, then
`F = ⋂_{P ∈ G \ {1}} L_P` is a fundamental region with respect to `G`. -/
theorem isFundamentalRegion_fundamentalCandidate_of_finite {n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)) [Finite G]
    (h : MvPolynomial (Fin n) ℝ)
    (hL : ∀ P ∈ G, P ≠ 1 → (strictBreakerRegion h P).Nonempty) :
    IsFundamentalRegion G (fundamentalCandidate G h) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  -- Step 1: `F` is open as a finite intersection of open sets `L_P`.
  have hOpen : IsOpen (fundamentalCandidate G h) := by
    have hEq : fundamentalCandidate G h =
        ⋂ P ∈ (Finset.univ.filter fun P : G ↦ P.1 ≠ 1), strictBreakerRegion h P.1 := by
      ext x
      simp only [fundamentalCandidate, Set.mem_iInter, Finset.mem_filter, Finset.mem_univ,
        true_and, SetLike.mem_coe]
      exact ⟨fun hx P hPne ↦ hx P.1 P.2 hPne, fun hx P hP hPne ↦ hx ⟨P, hP⟩ hPne⟩
    rw [hEq]
    exact isOpen_biInter_finset fun P _ ↦ isOpen_strictBreakerRegion h P.1
  -- Step 2: `P F ∩ F = ∅` for all `P ∈ G \ {1}`.
  have hDisj : ∀ P ∈ G, P ≠ 1 →
      ((fun x ↦ (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) '' fundamentalCandidate G h) ∩
        fundamentalCandidate G h = ∅ := by
    intro P hP hPne
    rw [image_fundamentalCandidate G h hP, Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxPF, hxF⟩
    have hPinvNe : P⁻¹ ≠ 1 := inv_ne_one.mpr hPne
    have h1 : MvPolynomial.eval x h <
        MvPolynomial.eval (((P⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ) *ᵥ x) h := by
      have hU := hxPF 1 G.one_mem (Ne.symm hPinvNe)
      simpa only [Matrix.UnitaryGroup.one_val, Matrix.one_mulVec] using hU
    have h2 : MvPolynomial.eval (((P⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ) *ᵥ x) h < MvPolynomial.eval x h :=
      (mem_fundamentalCandidate_iff G h x).mp hxF P⁻¹ (G.inv_mem hP) hPinvNe
    exact lt_asymm h1 h2
  -- Step 3: `⋃_{P ∈ G} closure (P F) = ℝ^n` via open-dense locus of distinct orbit values.
  have hCover :
      (⋃ P ∈ (G : Set (Matrix.orthogonalGroup (Fin n) ℝ)),
        closure ((fun x ↦ (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) ''
          fundamentalCandidate G h)) = Set.univ := by
    let pairPoly : G × G → MvPolynomial (Fin n) ℝ :=
      fun pq ↦ substMatrix (pq.1.1 : Matrix (Fin n) (Fin n) ℝ) h -
        substMatrix (pq.2.1 : Matrix (Fin n) (Fin n) ℝ) h
    let sepSet : G × G → Set (Fin n → ℝ) :=
      fun pq ↦ {x | MvPolynomial.eval x (pairPoly pq) ≠ 0}
    let offDiag : Finset (G × G) := Finset.univ.filter fun pq ↦ pq.1 ≠ pq.2
    let D : Set (Fin n → ℝ) := ⋂ pq ∈ offDiag, sepSet pq
    have hOpenDense : ∀ pq ∈ offDiag, IsOpen (sepSet pq) ∧ Dense (sepSet pq) := by
      intro pq hpq
      have hne : pq.1 ≠ pq.2 := (Finset.mem_filter.mp hpq).2
      have hOpenPQ : IsOpen (sepSet pq) :=
        isOpen_ne_fun (MvPolynomial.continuous_eval (pairPoly pq)) continuous_const
      have hDensePQ : Dense (sepSet pq) := by
        apply dense_mvPolynomial_eval_ne_zero
        let R : Matrix.orthogonalGroup (Fin n) ℝ := pq.1.1 * pq.2.1⁻¹
        have hRG : R ∈ G := G.mul_mem pq.1.2 (G.inv_mem pq.2.2)
        have hRne : R ≠ 1 := by
          intro hR1
          apply hne
          apply Subtype.ext
          exact mul_inv_eq_one.mp hR1
        obtain ⟨z, hz⟩ := hL R hRG hRne
        have hzlt : MvPolynomial.eval ((R : Matrix (Fin n) (Fin n) ℝ) *ᵥ z) h -
            MvPolynomial.eval z h < 0 := hz
        refine ⟨((pq.2.1⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ) *ᵥ z, ?_⟩
        simp only [pairPoly, map_sub, eval_substMatrix]
        rw [Matrix.mulVec_mulVec, ← Matrix.UnitaryGroup.mul_val, orthogonal_mulVec_inv_mulVec]
        exact ne_of_lt hzlt
      exact ⟨hOpenPQ, hDensePQ⟩
    have hDenseD : Dense D := by
      have haux : ∀ s : Finset (G × G), (∀ pq ∈ s, IsOpen (sepSet pq) ∧ Dense (sepSet pq)) →
          Dense (⋂ pq ∈ s, sepSet pq) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _
          simp [dense_univ]
        | insert a s _ ih =>
          intro hs
          have hmemA := hs a (Finset.mem_insert_self a s)
          have hrest := ih fun pq hpq ↦ hs pq (Finset.mem_insert_of_mem hpq)
          have hset : (⋂ pq ∈ insert a s, sepSet pq) = sepSet a ∩ ⋂ pq ∈ s, sepSet pq := by
            ext x; simp
          rw [hset]
          exact Dense.inter_of_isOpen_left hmemA.2 hrest hmemA.1
      exact haux offDiag hOpenDense
    have hD_sub : D ⊆ ⋃ P ∈ (G : Set (Matrix.orthogonalGroup (Fin n) ℝ)),
        ((fun x ↦ (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) '' fundamentalCandidate G h) := by
      intro x hxD
      have hneG : (Finset.univ : Finset G).Nonempty := ⟨⟨1, G.one_mem⟩, Finset.mem_univ _⟩
      obtain ⟨Q₀, _, hQ₀max⟩ :=
        Finset.exists_max_image (Finset.univ : Finset G)
          (fun Q : G ↦ MvPolynomial.eval ((Q.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) h) hneG
      refine Set.mem_iUnion₂.mpr ⟨Q₀.1⁻¹, G.inv_mem Q₀.2, ?_⟩
      rw [image_fundamentalCandidate G h (G.inv_mem Q₀.2)]
      intro U hU hUne
      have hUne' : (⟨U, hU⟩ : G) ≠ Q₀ := by
        intro heq
        apply hUne
        rw [inv_inv]
        exact congrArg Subtype.val heq
      have hle := hQ₀max ⟨U, hU⟩ (Finset.mem_univ _)
      have hmem : (⟨U, hU⟩, Q₀) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUne'⟩
      have hneq : MvPolynomial.eval x (pairPoly (⟨U, hU⟩, Q₀)) ≠ 0 :=
        (Set.mem_iInter₂.mp hxD) (⟨U, hU⟩, Q₀) hmem
      simp only [pairPoly, map_sub, eval_substMatrix, sub_ne_zero] at hneq
      rw [inv_inv]
      exact lt_of_le_of_ne hle hneq
    have hDenseUnion : Dense (⋃ P ∈ (G : Set (Matrix.orthogonalGroup (Fin n) ℝ)),
        ((fun x ↦ (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) '' fundamentalCandidate G h)) :=
      hDenseD.mono hD_sub
    have hFinUnion :
        closure (⋃ P ∈ (G : Set (Matrix.orthogonalGroup (Fin n) ℝ)),
          ((fun x ↦ (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) '' fundamentalCandidate G h)) =
        ⋃ P ∈ (G : Set (Matrix.orthogonalGroup (Fin n) ℝ)),
          closure ((fun x ↦ (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) ''
            fundamentalCandidate G h) := by
      have hEq1 : (⋃ P ∈ (G : Set (Matrix.orthogonalGroup (Fin n) ℝ)),
          ((fun x ↦ (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) '' fundamentalCandidate G h)) =
          ⋃ P ∈ (Finset.univ : Finset G), ((fun x ↦ (P.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) ''
            fundamentalCandidate G h) := by
        ext x; simp
      have hEq2 : (⋃ P ∈ (G : Set (Matrix.orthogonalGroup (Fin n) ℝ)),
          closure ((fun x ↦ (P : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) ''
            fundamentalCandidate G h)) =
          ⋃ P ∈ (Finset.univ : Finset G),
            closure ((fun x ↦ (P.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) ''
              fundamentalCandidate G h) := by
        ext x; simp
      rw [hEq1, hEq2, closure_biUnion_finset]
    rw [← hFinUnion]
    exact hDenseUnion.closure_eq
  exact (isFundamentalRegion_iff G (fundamentalCandidate G h)).mpr ⟨hOpen, hDisj, hCover⟩

/-- Theorem (`thm:FundamentalRegion`, `main.tex:653-662`): for any subgroup `G ≤ Π_n` of
permutation matrices and any polynomial `h ∈ ℝ[x]`, if `L_P = {x | h(Px) - h(x) < 0}` is
nonempty for every `P ∈ G \ {1}`, then `F = ⋂_{P ∈ G \ {1}} L_P` is a fundamental region with
respect to `G`. -/
theorem thm_fundamentalRegion {n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)) (hG : G ≤ permMatrixGroup n)
    (h : MvPolynomial (Fin n) ℝ)
    (hL : ∀ P ∈ G, P ≠ 1 → (strictBreakerRegion h P).Nonempty) :
    IsFundamentalRegion G (fundamentalCandidate G h) := by
  have : Finite G :=
    Finite.of_injective
      (fun P : G ↦ (⟨P.1, hG P.2⟩ : permMatrixGroup n))
      (fun _ _ hEq ↦ Subtype.ext (congrArg (Subtype.val : permMatrixGroup n → _) hEq))
  exact isFundamentalRegion_fundamentalCandidate_of_finite G h hL

/-- Under the hypotheses of `isFundamentalRegion_fundamentalCandidate_of_finite`, the fundamental
region `F` is nonempty. -/
theorem fundamentalCandidate_nonempty {n : ℕ}
    (G : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)) [Finite G]
    (h : MvPolynomial (Fin n) ℝ)
    (hL : ∀ P ∈ G, P ≠ 1 → (strictBreakerRegion h P).Nonempty) :
    (fundamentalCandidate G h).Nonempty := by
  have hFR := (isFundamentalRegion_iff _ _).mp
    (isFundamentalRegion_fundamentalCandidate_of_finite G h hL)
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hcov := hFR.2.2
  simp only [hemp, Set.image_empty, closure_empty, Set.iUnion_empty] at hcov
  exact Set.empty_ne_univ hcov

/-- Proof-method counterexample to the paper's intermediate closure claim at `main.tex:699-703`:
for `G = Π_2` and `h(x, y) = x ((x - 1)² + (y - 2)²) ((x - 2)² + (y - 1)²)`, the point `(1, 2)`
satisfies the non-strict inequality `h(τ(1, 2)) ≤ h(1, 2)` yet does not lie in `closure F`,
showing `closure F ⊂neq {y | ∀ U ≠ 1, h(U y) ≤ h(y)}` even though `thm:FundamentalRegion`
itself holds unconditionally. -/
theorem closure_strictBreakerRegion_ssubset_nonStrict :
    let h : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.X 0 *
        ((MvPolynomial.X 0 - 1) ^ 2 + (MvPolynomial.X 1 - 2) ^ 2) *
        ((MvPolynomial.X 0 - 2) ^ 2 + (MvPolynomial.X 1 - 1) ^ 2)
    let P : Matrix.orthogonalGroup (Fin 2) ℝ := permMatrixOrthogonal swapFin2
    MvPolynomial.eval ((P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (![1, 2] : Fin 2 → ℝ)) h ≤
        MvPolynomial.eval (![1, 2] : Fin 2 → ℝ) h ∧
      (![1, 2] : Fin 2 → ℝ) ∉ closure (strictBreakerRegion h P) := by
  intro h P
  have heval_h : ∀ v : Fin 2 → ℝ, MvPolynomial.eval v h =
      v 0 * ((v 0 - 1) ^ 2 + (v 1 - 2) ^ 2) * ((v 0 - 2) ^ 2 + (v 1 - 1) ^ 2) := by
    intro v
    simp [h]
  have hswap : ∀ v : Fin 2 → ℝ,
      ((P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 0 = v 1 ∧
      ((P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 1 = v 0 := by
    intro v
    dsimp only [P]
    rw [permMatrixOrthogonal_coe, Matrix.permMatrix_mulVec]
    simp [swapFin2]
  constructor
  · rw [heval_h, heval_h, (hswap _).1, (hswap _).2]
    norm_num
  · rw [Metric.mem_closure_iff]
    push Not
    refine ⟨1 / 4, by norm_num, fun v hv ↦ by_contra fun hnotle ↦ ?_⟩
    have hdist : dist (![1, 2] : Fin 2 → ℝ) v < 1 / 4 := not_le.mp hnotle
    have h0 : |v 0 - 1| < 1 / 4 := by
      have := lt_of_le_of_lt (dist_le_pi_dist (![1, 2] : Fin 2 → ℝ) v 0) hdist
      rw [Real.dist_eq] at this
      simpa [abs_sub_comm] using this
    have h1 : |v 1 - 2| < 1 / 4 := by
      have := lt_of_le_of_lt (dist_le_pi_dist (![1, 2] : Fin 2 → ℝ) v 1) hdist
      rw [Real.dist_eq] at this
      simpa [abs_sub_comm] using this
    have hv0 : v 0 < 5 / 4 := by linarith [(abs_lt.mp h0).2]
    have hv1 : 7 / 4 < v 1 := by linarith [(abs_lt.mp h1).1]
    have hlt : MvPolynomial.eval ((P : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) h -
        MvPolynomial.eval v h < 0 := hv
    rw [heval_h, heval_h, (hswap v).1, (hswap v).2] at hlt
    have hfactor :
        v 1 * ((v 1 - 1) ^ 2 + (v 0 - 2) ^ 2) * ((v 1 - 2) ^ 2 + (v 0 - 1) ^ 2) -
          v 0 * ((v 0 - 1) ^ 2 + (v 1 - 2) ^ 2) * ((v 0 - 2) ^ 2 + (v 1 - 1) ^ 2) =
        (v 1 - v 0) * ((v 0 - 1) ^ 2 + (v 1 - 2) ^ 2) * ((v 0 - 2) ^ 2 + (v 1 - 1) ^ 2) := by
      ring
    rw [hfactor] at hlt
    have hnonneg :
        0 ≤ (v 1 - v 0) * ((v 0 - 1) ^ 2 + (v 1 - 2) ^ 2) *
          ((v 0 - 2) ^ 2 + (v 1 - 1) ^ 2) := by
      have hdiff : 0 ≤ v 1 - v 0 := by linarith
      have hq1 : 0 ≤ (v 0 - 1) ^ 2 + (v 1 - 2) ^ 2 := by positivity
      have hq2 : 0 ≤ (v 0 - 2) ^ 2 + (v 1 - 1) ^ 2 := by positivity
      positivity
    linarith

/-! ### Existence of Linear Base Polynomials (Remark 3, `main.tex:713-719`) -/

/-- Remark 3 (`main.tex:713-719`): for any subgroup `G ≤ Π_n` of permutation matrices, the
explicit linear polynomial `h(x) = ∑ᵢ i · xᵢ` satisfies `L_P ≠ ∅` for every `P ∈ G \ {1}`. -/
theorem exists_linear_strictBreakerRegion_nonempty (n : ℕ)
    (G : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)) (hG : G ≤ permMatrixGroup n) :
    ∃ a : Fin n → ℝ, ∀ P ∈ G, P ≠ 1 → (strictBreakerRegion (linearBasePoly a) P).Nonempty := by
  refine ⟨fun i ↦ (i.val : ℝ), fun P hP hPne ↦ ?_⟩
  rcases mem_permMatrixGroup_iff.mp (hG hP) with ⟨σ, hσ⟩
  have hσne : σ ≠ 1 := by
    intro h1
    apply hPne
    apply Subtype.ext
    rw [hσ, h1, Matrix.permMatrix_one, Matrix.UnitaryGroup.one_val]
  have hex : ∃ j : Fin n, σ⁻¹ j ≠ j := by
    by_contra hall
    push Not at hall
    apply hσne
    refine Equiv.ext fun i ↦ ?_
    have hi := congrArg σ (hall (σ i))
    simpa using hi.symm
  rcases hex with ⟨j, hj⟩
  let a : Fin n → ℝ := fun i ↦ (i.val : ℝ)
  let c : ℝ := a (σ⁻¹ j) - a j
  have hcne : c ≠ 0 := by
    intro hzero
    have hval : ((σ⁻¹ j).val : ℝ) = (j.val : ℝ) := sub_eq_zero.mp hzero
    exact hj (Fin.ext (Nat.cast_injective hval))
  refine ⟨Pi.single j (-c), ?_⟩
  change MvPolynomial.eval ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single j (-c))
      (linearBasePoly a) - MvPolynomial.eval (Pi.single j (-c)) (linearBasePoly a) < 0
  rw [hσ, eval_linearBasePoly, eval_linearBasePoly, Matrix.permMatrix_mulVec]
  have h1 : a ⬝ᵥ (Pi.single j (-c) ∘ σ) = a (σ⁻¹ j) * (-c) := by
    rw [dotProduct, Finset.sum_eq_single (σ⁻¹ j)]
    · simp [Function.comp_apply]
    · intro i _ hi
      have hne' : σ i ≠ j := by
        intro hEq
        exact hi (by simpa [hEq] using (Equiv.symm_apply_apply σ i).symm)
      simp [Function.comp_apply, hne']
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have h2 : a ⬝ᵥ Pi.single j (-c) = a j * (-c) := by
    rw [dotProduct, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [h1, h2]
  have hsq : a (σ⁻¹ j) * (-c) - a j * (-c) = -(c ^ 2) := by
    dsimp only [c]; ring
  rw [hsq]
  have hpos : 0 < c ^ 2 := sq_pos_of_ne_zero hcne
  linarith

/-- General Grove–Benson existence lemma (`[GroveBenson1985, Thm. 3.1.2]`, `main.tex:713-719`)
for any finite subgroup `G ≤ O_n(ℝ)`: there exists a linear polynomial `h_a(x) = a ⬝ᵥ x` with
`L_P ≠ ∅` for all `P ∈ G \ {1}`. -/
theorem exists_linear_strictBreakerRegion_nonempty_orthogonal (n : ℕ)
    (G : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ)) [Finite G] :
    ∃ a : Fin n → ℝ, ∀ P ∈ G, P ≠ 1 → (strictBreakerRegion (linearBasePoly a) P).Nonempty := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let nonId : Finset G := Finset.univ.filter fun P : G ↦ P.1 ≠ 1
  let goodSet : G → Set (Fin n → ℝ) :=
    fun P ↦ {a | (P.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ a - a ≠ 0}
  have hOpenDense : ∀ P ∈ nonId, IsOpen (goodSet P) ∧ Dense (goodSet P) := by
    intro P hP
    have hPne : P.1 ≠ 1 := (Finset.mem_filter.mp hP).2
    have hOpenP : IsOpen (goodSet P) := by
      have hcont : Continuous fun a : Fin n → ℝ ↦
          (P.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ a - a :=
        (continuous_mulVec_real (P.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ).sub continuous_id
      exact isOpen_ne_fun hcont continuous_const
    -- Since `P ≠ 1`, `Pᵀ ≠ 1`, so some coordinate `(Pᵀ a - a) i` is a nonzero linear polynomial.
    have hex : ∃ i j : Fin n, ((P.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ - 1) i j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hPne
      apply Subtype.ext
      have hT : (P.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
        ext i j
        have hij := hall i j
        simp only [Matrix.sub_apply] at hij
        exact sub_eq_zero.mp hij
      have := congrArg Matrix.transpose hT
      simpa using this
    rcases hex with ⟨i, j, hij⟩
    let linPoly : MvPolynomial (Fin n) ℝ :=
      ∑ k : Fin n,
        MvPolynomial.C (((P.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ - 1) i k) * MvPolynomial.X k
    have hsub : {a : Fin n → ℝ | MvPolynomial.eval a linPoly ≠ 0} ⊆ goodSet P := by
      intro a ha hzero
      apply ha
      have hi : ((P.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ a - a) i = 0 := congrFun hzero i
      have heval : MvPolynomial.eval a linPoly =
          ((P.1 : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ a - a) i := by
        simp only [linPoly, map_sum, map_mul, eval_C, eval_X, Pi.sub_apply, Matrix.mulVec,
          dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [heval, hi]
    have hDenseP : Dense (goodSet P) := by
      apply (dense_mvPolynomial_eval_ne_zero linPoly ?_).mono hsub
      refine ⟨Pi.single j 1, ?_⟩
      simp only [linPoly, map_sum, map_mul, eval_C, eval_X]
      rw [Finset.sum_eq_single j]
      · simpa using hij
      · intro k _ hk
        simp [hk]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    exact ⟨hOpenP, hDenseP⟩
  have hDenseInter : Dense (⋂ P ∈ nonId, goodSet P) := by
    have haux : ∀ s : Finset G, (∀ P ∈ s, IsOpen (goodSet P) ∧ Dense (goodSet P)) →
        Dense (⋂ P ∈ s, goodSet P) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp [dense_univ]
      | insert a s _ ih =>
        intro hs
        have hA := hs a (Finset.mem_insert_self a s)
        have hR := ih fun P hP ↦ hs P (Finset.mem_insert_of_mem hP)
        have hset : (⋂ P ∈ insert a s, goodSet P) = goodSet a ∩ ⋂ P ∈ s, goodSet P := by
          ext x; simp
        rw [hset]
        exact Dense.inter_of_isOpen_left hA.2 hR hA.1
    exact haux nonId hOpenDense
  obtain ⟨a, ha⟩ := hDenseInter.nonempty
  refine ⟨a, fun P hP hPne ↦ ?_⟩
  have hmem : (⟨P, hP⟩ : G) ∈ nonId := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPne⟩
  have hne : (P : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ a - a ≠ 0 :=
    (Set.mem_iInter₂.mp ha) ⟨P, hP⟩ hmem
  let w : Fin n → ℝ := (P : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ a - a
  refine ⟨-w, ?_⟩
  change MvPolynomial.eval ((P : Matrix (Fin n) (Fin n) ℝ) *ᵥ (-w)) (linearBasePoly a) -
      MvPolynomial.eval (-w) (linearBasePoly a) < 0
  have heq := eval_polySymmetryBreaker_linearBasePoly (P : Matrix (Fin n) (Fin n) ℝ) a (-w)
  rw [eval_polySymmetryBreaker] at heq
  rw [heq]
  have hdot : w ⬝ᵥ (-w) = -(∑ i : Fin n, (w i) ^ 2) := by
    simp [dotProduct, sq, Finset.sum_neg_distrib]
  change w ⬝ᵥ (-w) < 0
  rw [hdot]
  have hex : ∃ i : Fin n, w i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  have hpos : 0 < ∑ i : Fin n, (w i) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (w i)) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
  linarith

/-! ### Non-Degenerate Joint Witness for `thm_fundamentalRegion` on Non-Abelian `Π_3` -/

/-- Non-degenerate intended-domain witness for `thm_fundamentalRegion`: for `n = 3`, the
non-abelian permutation group `Π_3` (order `6`), and `h(x) = x₁ + 2 x₂`, the region
`fundamentalCandidate (permMatrixGroup 3) h` is a nonempty fundamental region containing
`(0, 1, 2)`. -/
theorem fundamentalCandidate_permMatrixGroup_three_witness :
    let h : MvPolynomial (Fin 3) ℝ := linearBasePoly ![0, 1, 2]
    IsFundamentalRegion (permMatrixGroup 3) (fundamentalCandidate (permMatrixGroup 3) h) ∧
      (![0, 1, 2] : Fin 3 → ℝ) ∈ fundamentalCandidate (permMatrixGroup 3) h := by
  intro h
  have hpt : (![0, 1, 2] : Fin 3 → ℝ) ∈ fundamentalCandidate (permMatrixGroup 3) h := by
    rw [mem_fundamentalCandidate_iff]
    intro P hP hPne
    rcases mem_permMatrixGroup_iff.mp hP with ⟨σ, hσ⟩
    have hσne : σ ≠ 1 := by
      intro h1
      apply hPne
      apply Subtype.ext
      rw [hσ, h1, Matrix.permMatrix_one, Matrix.UnitaryGroup.one_val]
    rw [hσ, Matrix.permMatrix_mulVec]
    simp only [h, eval_linearBasePoly, dotProduct, Fin.sum_univ_three, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have h01 : σ 0 ≠ σ 1 := fun e ↦ absurd (σ.injective e) (by decide)
    have h02 : σ 0 ≠ σ 2 := fun e ↦ absurd (σ.injective e) (by decide)
    have h12 : σ 1 ≠ σ 2 := fun e ↦ absurd (σ.injective e) (by decide)
    generalize hσ0 : σ 0 = a at h01 h02
    generalize hσ1 : σ 1 = b at h01 h12
    generalize hσ2 : σ 2 = c at h02 h12
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals first | contradiction | norm_num
    -- Remaining case: `σ 0 = 0, σ 1 = 1, σ 2 = 2`, contradicting `σ ≠ 1`.
    exfalso
    apply hσne
    refine Equiv.ext fun i ↦ ?_
    fin_cases i <;> simp [hσ0, hσ1, hσ2]
  refine ⟨thm_fundamentalRegion (permMatrixGroup 3) le_rfl h ?_, hpt⟩
  intro P hP hPne
  exact ⟨![0, 1, 2], sub_lt_zero.mpr ((mem_fundamentalCandidate_iff _ _ _).mp hpt P hP hPne)⟩

end Papers.arxiv_2602_08297

end
