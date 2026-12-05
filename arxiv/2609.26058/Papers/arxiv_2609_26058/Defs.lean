module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import PaperLib.NumberTheory.Farey.Neighbors
public import PaperLib.Geometry.Convex.Zonotope
public import PaperLib.Geometry.Polygon.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Extreme

/-!
# Core Definitions for the Karpelevič Eigenvalue Region

Core definitions and API lemmas for *A proof of the Karpelevič theorem via invariant polygons*
(`arXiv:2609.26058`):

* `karpelevicSet`: the set $\Theta_n \subseteq \mathbb{C}$ of eigenvalues of order-$n$ real
  row-stochastic matrices (`Matrix.rowStochastic ℝ (Fin n)`), together with its characteristic
  polynomial characterization `mem_karpelevicSet_iff_isRoot_charpoly`.
* `radialMax`: the radial maximum $R_n(\theta)$ along ray $e^{i\theta}$ in $\Theta_n$.
* `fareyPos` and `IsConsecutiveFareyPos`: positive-half Farey sequence $F_n^+ = F_n \cap [0, 1/2]$
  built on `Rat.fareyFinset` and `Rat.IsConsecutiveFarey`.
* `radialEqLHS`, `candidateRoot`, and `candidateModulus`: the trigonometric root equation and
  candidate boundary radius $K_n(\theta)$ for $n \ge 3$.
* `ExtremalPolygonSpec`: the extremality conditions for a minimal invariant polygon.

All declarations live under `namespace Papers.arxiv_2609_26058` and hold under standard Lean
axioms.
-/

@[expose] public section

open scoped ComplexConjugate Pointwise
open Matrix

namespace Papers.arxiv_2609_26058

/-! ### Karpelevič Eigenvalue Region and Radial Maximum -/

/-- The set $\Theta_n \subseteq \mathbb{C}$ of eigenvalues of real row-stochastic matrices of
order $n$. -/
def karpelevicSet (n : ℕ) : Set ℂ :=
  {μ : ℂ | ∃ A ∈ Matrix.rowStochastic ℝ (Fin n),
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ (A.map Complex.ofReal) *ᵥ v = μ • v}

/-- Definitional unfolding of `karpelevicSet`. -/
theorem karpelevicSet_def (n : ℕ) :
    karpelevicSet n = {μ : ℂ | ∃ A ∈ Matrix.rowStochastic ℝ (Fin n),
      ∃ v : Fin n → ℂ, v ≠ 0 ∧ (A.map Complex.ofReal) *ᵥ v = μ • v} :=
  rfl

/-- Membership criterion for `karpelevicSet`. -/
@[simp, grind =]
theorem mem_karpelevicSet_iff {n : ℕ} {μ : ℂ} :
    μ ∈ karpelevicSet n ↔ ∃ A ∈ Matrix.rowStochastic ℝ (Fin n),
      ∃ v : Fin n → ℂ, v ≠ 0 ∧ (A.map Complex.ofReal) *ᵥ v = μ • v :=
  Iff.rfl

/-- Characterization of `karpelevicSet n` via roots of the characteristic polynomial of a real
row-stochastic matrix of order `n`. -/
theorem mem_karpelevicSet_iff_isRoot_charpoly {n : ℕ} {μ : ℂ} :
    μ ∈ karpelevicSet n ↔
      ∃ A ∈ Matrix.rowStochastic ℝ (Fin n), (A.map Complex.ofReal).charpoly.IsRoot μ := by
  constructor
  · rintro ⟨A, hA, v, hv, hAv⟩
    refine ⟨A, hA, ?_⟩
    rw [← Matrix.charpoly_toLin' (A.map Complex.ofReal),
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv⟩
    rw [Module.End.mem_eigenspace_iff]
    simpa [Matrix.toLin'_apply] using hAv
  · rintro ⟨A, hA, hroot⟩
    refine ⟨A, hA, ?_⟩
    have heig : Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
      exact hroot
    obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector heig
    refine ⟨v, hv.2, ?_⟩
    simpa [Matrix.toLin'_apply] using Module.End.mem_eigenspace_iff.mp hv.1

/-- Every matrix order `n ≥ 1` has `1 ∈ karpelevicSet n`. -/
theorem one_mem_karpelevicSet {n : ℕ} (hn : 1 ≤ n) : (1 : ℂ) ∈ karpelevicSet n := by
  classical
  refine ⟨(1 : Matrix (Fin n) (Fin n) ℝ), (Matrix.rowStochastic ℝ (Fin n)).one_mem,
    fun _ ↦ 1, ?_, ?_⟩
  · intro h
    have h0 := congrFun h ⟨0, hn⟩
    simp at h0
  · ext i
    simp [Matrix.map_one]

/-- Every matrix order `n ≥ 2` has `0 ∈ karpelevicSet n`. -/
theorem zero_mem_karpelevicSet {n : ℕ} (hn : 2 ≤ n) : (0 : ℂ) ∈ karpelevicSet n := by
  classical
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ j ↦ if j.val = 0 then 1 else 0
  have hA : A ∈ Matrix.rowStochastic ℝ (Fin n) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · dsimp [A]; split_ifs <;> norm_num
    · dsimp [A]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro j _ hj
        have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [hj0]
      · intro h; exact (h (Finset.mem_univ _)).elim
  let v : Fin n → ℂ := fun i ↦ if i.val = 0 then 0 else 1
  refine ⟨A, hA, v, ?_, ?_⟩
  · intro h
    have h1 := congrFun h ⟨1, by omega⟩
    simp [v] at h1
  · ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, zero_smul, Pi.zero_apply]
    dsimp [A, v]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hj0]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Non-vacuity witness: `karpelevicSet 0 = ∅` while `karpelevicSet n` is nonempty for `1 ≤ n`. -/
theorem karpelevicSet_zero : karpelevicSet 0 = ∅ := by
  ext μ
  simp only [mem_karpelevicSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro A _ v hv _
  exact hv (Subsingleton.elim v 0)

/-- The radial maximum $R_n(\theta) = \sup \{r \ge 0 : r e^{i\theta} \in \Theta_n\}$. -/
noncomputable def radialMax (n : ℕ) (θ : ℝ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ (r : ℂ) * Complex.exp (θ * Complex.I) ∈ karpelevicSet n}

/-- Definitional unfolding of `radialMax`. -/
theorem radialMax_def (n : ℕ) (θ : ℝ) :
    radialMax n θ =
      sSup {r : ℝ | 0 ≤ r ∧ (r : ℂ) * Complex.exp (θ * Complex.I) ∈ karpelevicSet n} :=
  rfl

/-- `0 ≤ radialMax n θ` for every `n` and `θ`. -/
theorem radialMax_nonneg (n : ℕ) (θ : ℝ) : 0 ≤ radialMax n θ := by
  rw [radialMax_def]
  exact Real.sSup_nonneg fun r hr ↦ hr.1

/-! ### Positive-Half Farey Fractions and Candidate Boundary Equation -/

/-- The positive-half Farey set $F_n^+ = F_n \cap [0, 1/2]$. -/
def fareyPos (n : ℕ) : Finset ℚ :=
  (Rat.fareyFinset n).filter (· ≤ 1 / 2)

/-- Definitional unfolding of `fareyPos`. -/
theorem fareyPos_def (n : ℕ) : fareyPos n = (Rat.fareyFinset n).filter (· ≤ 1 / 2) :=
  rfl

/-- Membership criterion for `fareyPos`. -/
@[simp, grind =]
theorem mem_fareyPos_iff {n : ℕ} {q : ℚ} :
    q ∈ fareyPos n ↔ q ∈ Rat.fareyFinset n ∧ q ≤ 1 / 2 := by
  rw [fareyPos_def, Finset.mem_filter]

/-- `0 ∈ fareyPos n` for `1 ≤ n`. -/
theorem zero_mem_fareyPos {n : ℕ} (hn : 1 ≤ n) : (0 : ℚ) ∈ fareyPos n :=
  mem_fareyPos_iff.mpr ⟨Rat.zero_mem_fareyFinset hn, by norm_num⟩

/-- `1 / 2 ∈ fareyPos n` for `2 ≤ n`. -/
theorem one_half_mem_fareyPos {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℚ) ∈ fareyPos n := by
  rw [mem_fareyPos_iff, Rat.mem_fareyFinset]
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, le_rfl⟩
  have hden : ((1 / 2 : ℚ)).den = 2 := by norm_num
  omega

/-- Consecutive pair `(f, g)` in `F_n^+`: `f` and `g` are consecutive in `Rat.fareyFinset n` and
both satisfy `≤ 1 / 2`. -/
def IsConsecutiveFareyPos (n : ℕ) (f g : ℚ) : Prop :=
  Rat.IsConsecutiveFarey n f g ∧ f ≤ 1 / 2 ∧ g ≤ 1 / 2

/-- Definitional unfolding of `IsConsecutiveFareyPos`. -/
theorem isConsecutiveFareyPos_def (n : ℕ) (f g : ℚ) :
    IsConsecutiveFareyPos n f g ↔ Rat.IsConsecutiveFarey n f g ∧ f ≤ 1 / 2 ∧ g ≤ 1 / 2 :=
  Iff.rfl

/-- Characterization of `IsConsecutiveFareyPos` directly in terms of `fareyPos n`. -/
theorem isConsecutiveFareyPos_iff_mem_fareyPos {n : ℕ} {f g : ℚ} :
    IsConsecutiveFareyPos n f g ↔
      f ∈ fareyPos n ∧ g ∈ fareyPos n ∧ f < g ∧ ∀ h ∈ fareyPos n, ¬ (f < h ∧ h < g) := by
  rw [isConsecutiveFareyPos_def, Rat.isConsecutiveFarey_iff]
  constructor
  · rintro ⟨⟨hf, hg, hfg, hnot⟩, hf2, hg2⟩
    exact ⟨mem_fareyPos_iff.mpr ⟨hf, hf2⟩, mem_fareyPos_iff.mpr ⟨hg, hg2⟩, hfg,
      fun h hh ↦ hnot h (mem_fareyPos_iff.mp hh).1⟩
  · rintro ⟨hf, hg, hfg, hnot⟩
    rw [mem_fareyPos_iff] at hf hg
    refine ⟨⟨hf.1, hg.1, hfg, fun h hh ⟨hfh, hhg⟩ ↦ ?_⟩, hf.2, hg.2⟩
    exact hnot h (mem_fareyPos_iff.mpr ⟨hh, hhg.le.trans hg.2⟩) ⟨hfh, hhg⟩

/-- Left-hand side $\rho^{s/m} \sin A + \rho^q \sin B$ of the trigonometric candidate equation. -/
noncomputable def radialEqLHS (q s m : ℕ) (A B ρ : ℝ) : ℝ :=
  ρ ^ ((s : ℝ) / m) * Real.sin A + ρ ^ q * Real.sin B

/-- Definitional unfolding of `radialEqLHS`. -/
theorem radialEqLHS_def (q s m : ℕ) (A B ρ : ℝ) :
    radialEqLHS q s m A B ρ = ρ ^ ((s : ℝ) / m) * Real.sin A + ρ ^ q * Real.sin B :=
  rfl

/-- Evaluation of `radialEqLHS` at `ρ = 0` when `q ≠ 0`, `s ≠ 0`, and `m ≠ 0`. -/
@[simp, grind =]
theorem radialEqLHS_zero {q s m : ℕ} (hq : q ≠ 0) (hs : s ≠ 0) (hm : m ≠ 0) (A B : ℝ) :
    radialEqLHS q s m A B 0 = 0 := by
  have hdiv : (s : ℝ) / m ≠ 0 := by positivity
  rw [radialEqLHS_def, Real.zero_rpow hdiv, zero_pow hq, zero_mul, zero_mul, add_zero]

/-- Evaluation of `radialEqLHS` at `ρ = 1`. -/
@[simp, grind =]
theorem radialEqLHS_one (q s m : ℕ) (A B : ℝ) :
    radialEqLHS q s m A B 1 = Real.sin A + Real.sin B := by
  simp [radialEqLHS_def]

/-- Candidate boundary modulus solving $\rho^{s/m} \sin A + \rho^q \sin B = \sin(A + B)$ in
$(0, 1)$, defined via the supremum of sub-solutions in $(0, 1)$. -/
noncomputable def candidateRoot (q s m : ℕ) (A B : ℝ) : ℝ :=
  sSup {ρ : ℝ | 0 < ρ ∧ ρ < 1 ∧ radialEqLHS q s m A B ρ ≤ Real.sin (A + B)}

/-- Definitional unfolding of `candidateRoot`. -/
theorem candidateRoot_def (q s m : ℕ) (A B : ℝ) :
    candidateRoot q s m A B =
      sSup {ρ : ℝ | 0 < ρ ∧ ρ < 1 ∧ radialEqLHS q s m A B ρ ≤ Real.sin (A + B)} :=
  rfl

/-- Every `candidateRoot` lies in `[0, 1]`. -/
theorem candidateRoot_nonneg (q s m : ℕ) (A B : ℝ) : 0 ≤ candidateRoot q s m A B := by
  rw [candidateRoot_def]
  exact Real.sSup_nonneg fun ρ hρ ↦ hρ.1.le

/-- Every `candidateRoot` is at most `1`. -/
theorem candidateRoot_le_one (q s m : ℕ) (A B : ℝ) : candidateRoot q s m A B ≤ 1 := by
  rw [candidateRoot_def]
  by_cases hne : ({ρ : ℝ | 0 < ρ ∧ ρ < 1 ∧ radialEqLHS q s m A B ρ ≤ Real.sin (A + B)}).Nonempty
  · exact csSup_le hne fun ρ hρ ↦ hρ.2.1.le
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    norm_num

/-- Factor count `m = ⌊n / q⌋` associated with Farey denominator `q`. -/
def arcM (n q : ℕ) : ℕ := n / q

/-- Definitional unfolding of `arcM`. -/
theorem arcM_def (n q : ℕ) : arcM n q = n / q := rfl

/-- Left angular parameter $A = q \vartheta - 2\pi p$ on a Farey interval $(p/q, r/s)$. -/
noncomputable def arcA (q : ℕ) (p : ℤ) (ϑ : ℝ) : ℝ :=
  (q : ℝ) * ϑ - 2 * Real.pi * (p : ℝ)

/-- Definitional unfolding of `arcA`. -/
theorem arcA_def (q : ℕ) (p : ℤ) (ϑ : ℝ) :
    arcA q p ϑ = (q : ℝ) * ϑ - 2 * Real.pi * (p : ℝ) :=
  rfl

/-- Right angular parameter $B = (2\pi r - s \vartheta) / m$ on a Farey interval $(p/q, r/s)$. -/
noncomputable def arcB (m s : ℕ) (r : ℤ) (ϑ : ℝ) : ℝ :=
  (2 * Real.pi * (r : ℝ) - (s : ℝ) * ϑ) / (m : ℝ)

/-- Definitional unfolding of `arcB`. -/
theorem arcB_def (m s : ℕ) (r : ℤ) (ϑ : ℝ) :
    arcB m s r ϑ = (2 * Real.pi * (r : ℝ) - (s : ℝ) * ϑ) / (m : ℝ) :=
  rfl

/-- Oriented Farey interval data `(p, q, r, s, y)` from a pair `f < g` in `F_n^+` and `x = θ/(2π)`:
if `f.den ≤ g.den`, `(p/q, r/s, y) = (f, g, x)`, otherwise reflected `(1 - g, 1 - f, 1 - x)`. -/
noncomputable def orientFareyPair (f g : ℚ) (x : ℝ) : ℤ × ℕ × ℤ × ℕ × ℝ :=
  if f.den ≤ g.den then (f.num, f.den, g.num, g.den, x)
  else ((1 - g).num, (1 - g).den, (1 - f).num, (1 - f).den, 1 - x)

/-- Definitional unfolding of `orientFareyPair`. -/
theorem orientFareyPair_def (f g : ℚ) (x : ℝ) :
    orientFareyPair f g x =
      if f.den ≤ g.den then (f.num, f.den, g.num, g.den, x)
      else ((1 - g).num, (1 - g).den, (1 - f).num, (1 - f).den, 1 - x) :=
  rfl

/-- Oriented Farey data when `f.den ≤ g.den`. -/
@[simp, grind =]
theorem orientFareyPair_of_le {f g : ℚ} (h : f.den ≤ g.den) (x : ℝ) :
    orientFareyPair f g x = (f.num, f.den, g.num, g.den, x) := by
  rw [orientFareyPair_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim]

/-- Oriented Farey data when `g.den < f.den`. -/
@[simp, grind =]
theorem orientFareyPair_of_lt {f g : ℚ} (h : g.den < f.den) (x : ℝ) :
    orientFareyPair f g x = ((1 - g).num, (1 - g).den, (1 - f).num, (1 - f).den, 1 - x) := by
  rw [orientFareyPair_def, ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt h hle).elim]

/-- Left consecutive Farey element in `fareyPos n` below `x = θ / (2π)`. -/
noncomputable def fareyLeftEndpoint (n : ℕ) (x : ℝ) : ℚ :=
  by
    classical
    exact if h : ((fareyPos n).filter fun r : ℚ ↦ (r : ℝ) ≤ x).Nonempty
      then ((fareyPos n).filter fun r : ℚ ↦ (r : ℝ) ≤ x).max' h
      else 0

/-- Definitional unfolding of `fareyLeftEndpoint`. -/
theorem fareyLeftEndpoint_def (n : ℕ) (x : ℝ) :
    fareyLeftEndpoint n x = by
      classical
      exact if h : ((fareyPos n).filter fun r : ℚ ↦ (r : ℝ) ≤ x).Nonempty
        then ((fareyPos n).filter fun r : ℚ ↦ (r : ℝ) ≤ x).max' h
        else 0 :=
  rfl

/-- Candidate boundary modulus $K_n(\theta)$ for $n \ge 3$ and $0 \le \theta \le \pi$:
equals $1$ when $\theta/(2\pi) \in F_n^+$, and the unique root in $(0, 1)$ of
$\rho^{s/m} \sin A + \rho^q \sin B = \sin(A + B)$ on each open Farey interval of $F_n^+$. -/
noncomputable def candidateModulus (n : ℕ) (θ : ℝ) : ℝ :=
  by
    classical
    exact if θ / (2 * Real.pi) < 0 ∨ 1 / 2 < θ / (2 * Real.pi) then 0
    else if ∃ r ∈ fareyPos n, (r : ℝ) = θ / (2 * Real.pi) then 1
    else if n < 3 then 0
    else
      let d := orientFareyPair (fareyLeftEndpoint n (θ / (2 * Real.pi)))
        (Rat.fareySucc n (fareyLeftEndpoint n (θ / (2 * Real.pi)))) (θ / (2 * Real.pi))
      candidateRoot d.2.1 d.2.2.2.1 (arcM n d.2.1)
        (arcA d.2.1 d.1 (2 * Real.pi * d.2.2.2.2))
        (arcB (arcM n d.2.1) d.2.2.2.1 d.2.2.1 (2 * Real.pi * d.2.2.2.2))

/-- Definitional unfolding of `candidateModulus`. -/
theorem candidateModulus_def (n : ℕ) (θ : ℝ) :
    candidateModulus n θ = by
      classical
      exact if θ / (2 * Real.pi) < 0 ∨ 1 / 2 < θ / (2 * Real.pi) then 0
      else if ∃ r ∈ fareyPos n, (r : ℝ) = θ / (2 * Real.pi) then 1
      else if n < 3 then 0
      else
        let d := orientFareyPair (fareyLeftEndpoint n (θ / (2 * Real.pi)))
          (Rat.fareySucc n (fareyLeftEndpoint n (θ / (2 * Real.pi)))) (θ / (2 * Real.pi))
        candidateRoot d.2.1 d.2.2.2.1 (arcM n d.2.1)
          (arcA d.2.1 d.1 (2 * Real.pi * d.2.2.2.2))
          (arcB (arcM n d.2.1) d.2.2.2.1 d.2.2.1 (2 * Real.pi * d.2.2.2.2)) :=
  rfl

/-- Characterization of `fareyLeftEndpoint` and `Rat.fareySucc` when `x ∈ [0, 1/2]` lies outside
`fareyPos n` for `2 ≤ n`. -/
theorem isConsecutiveFareyPos_fareyLeftEndpoint {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx0 : 0 ≤ x) (_hx1 : x ≤ 1 / 2) (hx_not : ∀ r ∈ fareyPos n, (r : ℝ) ≠ x) :
    let f := fareyLeftEndpoint n x
    let g := Rat.fareySucc n f
    IsConsecutiveFareyPos n f g ∧ (f : ℝ) < x ∧ x < (g : ℝ) := by
  classical
  have hzero_mem : (0 : ℚ) ∈ (fareyPos n).filter fun r : ℚ ↦ (r : ℝ) ≤ x := by
    rw [Finset.mem_filter]
    exact ⟨zero_mem_fareyPos (by omega), by simpa using hx0⟩
  have hne : ((fareyPos n).filter fun r : ℚ ↦ (r : ℝ) ≤ x).Nonempty := ⟨0, hzero_mem⟩
  set f : ℚ := fareyLeftEndpoint n x
  have hf_eq : f = ((fareyPos n).filter fun r : ℚ ↦ (r : ℝ) ≤ x).max' hne := by
    dsimp [f]
    simp only [fareyLeftEndpoint_def, hne, ↓reduceDIte]
  have hf_mem_filter : f ∈ (fareyPos n).filter fun r : ℚ ↦ (r : ℝ) ≤ x := by
    rw [hf_eq]; exact Finset.max'_mem _ hne
  rw [Finset.mem_filter] at hf_mem_filter
  have hf_pos : f ∈ fareyPos n := hf_mem_filter.1
  have hf_le : (f : ℝ) ≤ x := hf_mem_filter.2
  have hf_lt : (f : ℝ) < x := lt_of_le_of_ne hf_le (hx_not f hf_pos)
  have hf_lt_half : f < 1 / 2 := by
    have : (f : ℝ) < ((1 / 2 : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      have hne_half : x ≠ 1 / 2 := by
        intro heq
        exact hx_not (1 / 2) (one_half_mem_fareyPos hn) (by norm_num [heq])
      exact lt_of_lt_of_le hf_lt (lt_of_le_of_ne _hx1 hne_half).le
    exact_mod_cast this
  have hf_lt_one : f < 1 := lt_trans hf_lt_half (by norm_num)
  have hf_halfOpen : f ∈ Rat.fareyHalfOpenFinset n := by
    rw [Rat.mem_fareyHalfOpenFinset]
    have hf_fin := Rat.mem_fareyFinset.mp (mem_fareyPos_iff.mp hf_pos).1
    exact ⟨⟨hf_fin.1.1, hf_lt_one⟩, hf_fin.2⟩
  set g : ℚ := Rat.fareySucc n f
  have hcons : Rat.IsConsecutiveFarey n f g := Rat.isConsecutiveFarey_fareySucc hf_halfOpen
  have hg_le_half : g ≤ 1 / 2 := by
    by_contra hgt
    rw [not_le] at hgt
    have hhalf_mem := (mem_fareyPos_iff.mp (one_half_mem_fareyPos hn)).1
    exact hcons.not_between hhalf_mem ⟨hf_lt_half, hgt⟩
  have hg_pos : g ∈ fareyPos n := mem_fareyPos_iff.mpr ⟨hcons.right_mem, hg_le_half⟩
  have hx_lt_g : x < (g : ℝ) := by
    by_contra hle
    rw [not_lt] at hle
    have hg_filter : g ∈ (fareyPos n).filter fun r : ℚ ↦ (r : ℝ) ≤ x :=
      Finset.mem_filter.mpr ⟨hg_pos, hle⟩
    have hg_le_f : g ≤ f := by
      rw [hf_eq]
      exact Finset.le_max' _ g hg_filter
    exact not_lt_of_ge hg_le_f hcons.lt
  exact ⟨⟨hcons, (mem_fareyPos_iff.mp hf_pos).2, hg_le_half⟩, hf_lt, hx_lt_g⟩

/-- Whenever `θ / (2π)` lies in `[0, 1/2]` and belongs to `fareyPos n`, `candidateModulus n θ = 1`.
-/
theorem candidateModulus_eq_one_of_mem {n : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi)
    {r : ℚ} (hr : r ∈ fareyPos n) (hrx : (r : ℝ) = θ / (2 * Real.pi)) :
    candidateModulus n θ = 1 := by
  classical
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hx0 : ¬ (θ / (2 * Real.pi) < 0 ∨ 1 / 2 < θ / (2 * Real.pi)) := by
    rw [not_or, not_lt, not_lt]
    exact ⟨div_nonneg h0 (by positivity), by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith⟩
  rw [candidateModulus_def, ite_eq_right_iff.mpr fun h ↦ (hx0 h).elim,
    ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨r, hr, hrx⟩).elim]

/-- Formula for `candidateModulus n θ` on an open Farey interval `(f, g)` of `F_n^+` when
`3 ≤ n`. -/
theorem candidateModulus_eq_of_between {n : ℕ} (hn : 3 ≤ n) {f g : ℚ}
    (hcons : IsConsecutiveFareyPos n f g) {θ : ℝ}
    (hf : (f : ℝ) < θ / (2 * Real.pi)) (hg : θ / (2 * Real.pi) < (g : ℝ)) :
    let d := orientFareyPair f g (θ / (2 * Real.pi))
    let p := d.1; let q := d.2.1; let r := d.2.2.1; let s := d.2.2.2.1; let y := d.2.2.2.2
    candidateModulus n θ =
      candidateRoot q s (arcM n q) (arcA q p (2 * Real.pi * y))
        (arcB (arcM n q) s r (2 * Real.pi * y)) := by
  classical
  set x : ℝ := θ / (2 * Real.pi)
  have hf_fin := Rat.mem_fareyFinset.mp hcons.1.left_mem
  have hx0 : 0 < x := lt_of_le_of_lt (by exact_mod_cast hf_fin.1.1) hf
  have hg_real : (g : ℝ) ≤ 1 / 2 := by
    have : (g : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hcons.2.2
    simpa [Rat.cast_div] using this
  have hx_half : x < 1 / 2 := lt_of_lt_of_le hg hg_real
  have hnot_out : ¬ (x < 0 ∨ 1 / 2 < x) := by
    rw [not_or, not_lt, not_lt]; exact ⟨hx0.le, hx_half.le⟩
  have hnot_mem : ¬ ∃ r ∈ fareyPos n, (r : ℝ) = x := by
    rintro ⟨r, hr, hr_eq⟩
    have hfr : f < r := by
      have : (f : ℝ) < (r : ℝ) := hr_eq ▸ hf
      exact_mod_cast this
    have hrg : r < g := by
      have : (r : ℝ) < (g : ℝ) := hr_eq.symm ▸ hg
      exact_mod_cast this
    exact hcons.1.not_between (mem_fareyPos_iff.mp hr).1 ⟨hfr, hrg⟩
  have hnot_lt3 : ¬ n < 3 := by omega
  have hleft := isConsecutiveFareyPos_fareyLeftEndpoint (by omega) hx0.le hx_half.le
    (fun r hr hrx ↦ hnot_mem ⟨r, hr, hrx⟩)
  set f' := fareyLeftEndpoint n x
  set g' := Rat.fareySucc n f'
  have hff' : f' = f := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfg' : f < g' := by
        have : (f : ℝ) < (g' : ℝ) := lt_trans hf hleft.2.2
        exact_mod_cast this
      exact hleft.1.1.not_between hcons.1.left_mem ⟨hlt, hfg'⟩
    · have hf'g : f' < g := by
        have : (f' : ℝ) < (g : ℝ) := lt_trans hleft.2.1 hg
        exact_mod_cast this
      exact hcons.1.not_between hleft.1.1.left_mem ⟨hgt, hf'g⟩
  have hgg' : g' = g := by
    rw [← hff'] at hcons
    exact (hcons.1.right_eq_of_isConsecutiveFarey hleft.1.1).symm
  rw [candidateModulus_def,
    ite_eq_right_iff.mpr fun h ↦ (hnot_out h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hnot_mem h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hnot_lt3 h).elim]
  have hleft_eq : fareyLeftEndpoint n (θ / (2 * Real.pi)) = f := hff'
  have hsucc_eq : Rat.fareySucc n f = g := by rw [← hff']; exact hgg'
  dsimp only
  rw [hleft_eq, hsucc_eq]

/-- Nonnegativity of `candidateModulus n θ`. -/
theorem candidateModulus_nonneg (n : ℕ) (θ : ℝ) : 0 ≤ candidateModulus n θ := by
  classical
  rw [candidateModulus_def]
  by_cases h1 : θ / (2 * Real.pi) < 0 ∨ 1 / 2 < θ / (2 * Real.pi)
  · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot h1).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
    by_cases h2 : ∃ r ∈ fareyPos n, (r : ℝ) = θ / (2 * Real.pi)
    · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot h2).elim]; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
      by_cases h3 : n < 3
      · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot h3).elim]
      · rw [ite_eq_right_iff.mpr fun h ↦ (h3 h).elim]
        exact candidateRoot_nonneg _ _ _ _ _

/-- Upper bound `candidateModulus n θ ≤ 1`. -/
theorem candidateModulus_le_one (n : ℕ) (θ : ℝ) : candidateModulus n θ ≤ 1 := by
  classical
  rw [candidateModulus_def]
  by_cases h1 : θ / (2 * Real.pi) < 0 ∨ 1 / 2 < θ / (2 * Real.pi)
  · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot h1).elim]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
    by_cases h2 : ∃ r ∈ fareyPos n, (r : ℝ) = θ / (2 * Real.pi)
    · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot h2).elim]
    · rw [ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
      by_cases h3 : n < 3
      · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot h3).elim]; norm_num
      · rw [ite_eq_right_iff.mpr fun h ↦ (h3 h).elim]
        exact candidateRoot_le_one _ _ _ _ _

/-! ### Extremal Invariant-Polygon Predicate -/

/-- The extremality conditions for a nonreal complex number $\zeta$ with $0 < |\zeta| < 1$ and
integer vertex count $N$:
1. $N$ is the minimum vertex count among polygons $P \subset \mathbb{C}$ (polytopes with
   nonempty interior) satisfying $\zeta P \subseteq P$.
2. For every real $t > 1$, no non-singleton polytope $P \subset \mathbb{C}$ with at most $N$
   vertices satisfies $(t \zeta) P \subseteq P$. -/
def ExtremalPolygonSpec (N : ℕ) (ζ : ℂ) : Prop :=
  ζ.im ≠ 0 ∧ 0 < ‖ζ‖ ∧ ‖ζ‖ < 1 ∧
  (∃ P : Set ℂ, Convex.IsPolytope P ∧ (interior P).Nonempty ∧
    (ζ • P) ⊆ P ∧ (P.extremePoints ℝ).ncard = N) ∧
  (∀ P : Set ℂ, Convex.IsPolytope P → (interior P).Nonempty →
    (ζ • P) ⊆ P → N ≤ (P.extremePoints ℝ).ncard) ∧
  (∀ t : ℝ, 1 < t → ∀ P : Set ℂ, P.Nontrivial → Convex.IsPolytope P →
    (((t : ℂ) * ζ) • P) ⊆ P → N < (P.extremePoints ℝ).ncard)

/-- Definitional unfolding of `ExtremalPolygonSpec`. -/
theorem extremalPolygonSpec_def (N : ℕ) (ζ : ℂ) :
    ExtremalPolygonSpec N ζ ↔
      ζ.im ≠ 0 ∧ 0 < ‖ζ‖ ∧ ‖ζ‖ < 1 ∧
      (∃ P : Set ℂ, Convex.IsPolytope P ∧ (interior P).Nonempty ∧
        (ζ • P) ⊆ P ∧ (P.extremePoints ℝ).ncard = N) ∧
      (∀ P : Set ℂ, Convex.IsPolytope P → (interior P).Nonempty →
        (ζ • P) ⊆ P → N ≤ (P.extremePoints ℝ).ncard) ∧
      (∀ t : ℝ, 1 < t → ∀ P : Set ℂ, P.Nontrivial → Convex.IsPolytope P →
        (((t : ℂ) * ζ) • P) ⊆ P → N < (P.extremePoints ℝ).ncard) :=
  Iff.rfl

/-- Any `ExtremalPolygonSpec N ζ` forces `3 ≤ N` (since a polytope in `ℂ` with nonempty interior
has at least `3` extreme points). -/
theorem extremalPolygonSpec_three_le {N : ℕ} {ζ : ℂ} (h : ExtremalPolygonSpec N ζ) :
    3 ≤ N := by
  classical
  rcases h with ⟨_, _, _, ⟨P, hpoly, hint, _, hcard⟩, _, _⟩
  by_contra hlt
  have hle : (P.extremePoints ℝ).ncard ≤ 2 := by omega
  obtain ⟨S, hS⟩ := Convex.isPolytope_iff.mp hpoly
  have hfin : (P.extremePoints ℝ).Finite := by
    refine S.finite_toSet.subset ?_
    rw [← hS]
    exact extremePoints_convexHull_subset
  have hP_sub : P = convexHull ℝ (P.extremePoints ℝ) := by
    have hcl := closure_convexHull_extremePoints hpoly.isCompact hpoly.convex
    have hc : IsCompact (convexHull ℝ (P.extremePoints ℝ)) := hfin.isCompact_convexHull (𝕜 := ℝ)
    rw [hc.isClosed.closure_eq] at hcl
    exact hcl.symm
  have hint_hull : (interior (convexHull ℝ (P.extremePoints ℝ))).Nonempty := by
    rwa [← hP_sub]
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top] at hint_hull
  have hne : (P.extremePoints ℝ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp] at hint_hull
    simp at hint_hull
  have hpos : 0 < (P.extremePoints ℝ).ncard := (Set.ncard_pos hfin).mpr hne
  have hfinset_eq : (hfin.toFinset : Set ℂ) = P.extremePoints ℝ := hfin.coe_toFinset
  have hcard_eq : Fintype.card hfin.toFinset = N := by
    rw [Fintype.card_coe, ← hcard, ← Set.ncard_coe_finset hfin.toFinset, hfinset_eq]
  let e : Fin N ≃ hfin.toFinset := (Fintype.equivFinOfCardEq hcard_eq).symm
  let p : Fin N → ℂ := fun i ↦ (e i).1
  have hrange : Set.range p = P.extremePoints ℝ := by
    rw [← hfinset_eq]
    ext x
    simp only [Set.mem_range, p, SetLike.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
  have hvspan_le : Module.finrank ℝ (vectorSpan ℝ (P.extremePoints ℝ)) ≤ 1 := by
    rw [← hrange]
    have hN : N = (N - 1) + 1 := by omega
    have hle1 : N - 1 ≤ 1 := by omega
    have hr := finrank_vectorSpan_range_le ℝ p (n := N - 1) (by simpa using hN)
    exact hr.trans hle1
  have hvspan_eq : vectorSpan ℝ (P.extremePoints ℝ) = ⊤ := by
    rw [← direction_affineSpan, hint_hull]
    simp
  rw [hvspan_eq, finrank_top, Complex.finrank_real_complex] at hvspan_le
  omega

end Papers.arxiv_2609_26058
