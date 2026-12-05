module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "Infinite Words with very
   Low Factor Complexity: an introduction to Combinatorics on Words", arXiv:2603.07816,
   https://arxiv.org/abs/2603.07816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.Recurrence
public import PaperLib.Dynamics.Torus.KroneckerClosure
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2603_07816.Defs
public import Papers.arxiv_2603_07816.SturmianRotation
public import Papers.arxiv_2603_07816.SturmianSubshift

import PaperLib.Combinatorics.Words.InfiniteWord
import PaperLib.NumberTheory.Equidistribution.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_07816.MorseHedlund
import Papers.arxiv_2603_07816.SturmianFrequencies

/-!
# Dynamical and Geometrical Descriptions of Sturmian Words

Formalizes the billiard, cutting-sequence, torus-flow, and minimality-irrationality results of
Chapter 1, Section 3.5 ("Equivalent dynamical and geometrical descriptions of Sturmian words") of
Mélodie Andrieu's lecture notes *Infinite Words with very Low Factor Complexity: an introduction to
Combinatorics on Words* (`arXiv:2603.07816`, lines 733–1057 of `Valpo_Lecture.tex`) under
standard Lean axioms. See `Papers.arxiv_2603_07816.SturmianRotation` for rotation words
(`exo:sturmian_rotation`), non-rotation Sturmians (`exo:all_rotations_are_sturmian`,
`rk:sturmian_neq_rotation`), and mirror invariance.

## Main declarations

* Trajectory codings and equivalence theorem (`th:sturmian_dynamics`):
  `NonCornerHitting`, `nthTime`, `gridCrossings`, `crossingTimes`, `wLine`, `foldUnit`,
  `billiardPos`, `billiardCrossings`, `billiardTimes`, `wBilliard`, `poincareSection`,
  `flowCrossings`, `flowTimes`, `wFlow`, `obliqueProj`, `wBilliard_eq_wLine`, `wFlow_eq_wLine`,
  `wLine_eq_wRotation`, `nonCornerHitting_zero_letterFreq`, `th_sturmian_dynamics`.
* Minimality and irrationality equivalence (`rk:minimal_equiv_irratinality`):
  `isMinimalSubset_circleRotation_iff_irrational`, `denseRange_torusFlow_iff_irrational_ratio`,
  `denseRange_billiard_iff_irrational_ratio`.

## Source correspondence

Corresponds to `Valpo_Lecture.tex` (`arXiv:2603.07816`),
Chapter 1 §3.5, lines 733–1057 (including Figures 1 and 2, `th:sturmian_dynamics`, and
`rk:minimal_equiv_irratinality`).

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2603_07816

/-! ### 1. Geometric & Dynamical Codings and Theorem `th:sturmian_dynamics` -/

section DynamicalCodings

/-- Non-corner-hitting condition for trajectory `(x, θ)` on `ℝ²`: the ray `x + t • θ` for
`t > 0` never meets `ℤ²`. -/
def NonCornerHitting (x θ : Fin 2 → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ¬ ((∃ k : ℤ, x 0 + t * θ 0 = k) ∧ (∃ m : ℤ, x 1 + t * θ 1 = m))

theorem nonCornerHitting_def (x θ : Fin 2 → ℝ) :
    NonCornerHitting x θ =
      (∀ t : ℝ, 0 < t → ¬ ((∃ k : ℤ, x 0 + t * θ 0 = k) ∧ (∃ m : ℤ, x 1 + t * θ 1 = m))) := by
  rfl

@[simp]
theorem nonCornerHitting_iff {x θ : Fin 2 → ℝ} :
    NonCornerHitting x θ ↔
      ∀ t : ℝ, 0 < t → ¬ ((∃ k : ℤ, x 0 + t * θ 0 = k) ∧ (∃ m : ℤ, x 1 + t * θ 1 = m)) := Iff.rfl

/-- Successive elements of a discrete positive subset `S ⊆ ℝ` via iterated infima. -/
noncomputable def nthTime (S : Set ℝ) : ℕ → ℝ
  | 0 => sInf S
  | n + 1 => sInf {t ∈ S | nthTime S n < t}

@[simp]
theorem nthTime_zero (S : Set ℝ) : nthTime S 0 = sInf S := by rfl

theorem nthTime_succ (S : Set ℝ) (n : ℕ) :
    nthTime S (n + 1) = sInf {t ∈ S | nthTime S n < t} := by rfl

/-- Set of strictly positive intersection times of the ray `x + t • θ` with the integer grid
`(ℤ × ℝ) ∪ (ℝ × ℤ)`. -/
def gridCrossings (x θ : Fin 2 → ℝ) : Set ℝ :=
  {t : ℝ | 0 < t ∧ ((∃ k : ℤ, x 0 + t * θ 0 = k) ∨ (∃ m : ℤ, x 1 + t * θ 1 = m))}

theorem gridCrossings_def (x θ : Fin 2 → ℝ) :
    gridCrossings x θ =
      {t : ℝ | 0 < t ∧ ((∃ k : ℤ, x 0 + t * θ 0 = k) ∨ (∃ m : ℤ, x 1 + t * θ 1 = m))} := by rfl

@[simp]
theorem mem_gridCrossings_iff {x θ : Fin 2 → ℝ} {t : ℝ} :
    t ∈ gridCrossings x θ ↔
      0 < t ∧ ((∃ k : ℤ, x 0 + t * θ 0 = k) ∨ (∃ m : ℤ, x 1 + t * θ 1 = m)) := Iff.rfl

/-- Ordered sequence of strictly positive grid-crossing times for `t ↦ x + t • θ`. -/
noncomputable def crossingTimes (x θ : Fin 2 → ℝ) : ℕ → ℝ :=
  nthTime (gridCrossings x θ)

theorem crossingTimes_def (x θ : Fin 2 → ℝ) :
    crossingTimes x θ = nthTime (gridCrossings x θ) := by rfl

/-- Cutting sequence `w_line(x, θ)` encoding vertical (`0`) vs horizontal (`1`) grid crossings. -/
noncomputable def wLine (x θ : Fin 2 → ℝ) (n : ℕ) : Fin 2 := by
  classical exact if ∃ k : ℤ, x 0 + crossingTimes x θ n * θ 0 = k then 0 else 1

theorem wLine_def (x θ : Fin 2 → ℝ) :
    wLine x θ = fun n ↦
      (by classical exact if ∃ k : ℤ, x 0 + crossingTimes x θ n * θ 0 = k then 0 else 1) := by
  rfl

@[simp]
theorem wLine_apply (x θ : Fin 2 → ℝ) (n : ℕ) :
    wLine x θ n =
      (by classical exact if ∃ k : ℤ, x 0 + crossingTimes x θ n * θ 0 = k then 0 else 1) := by
  rfl

/-- Reflection folding map from `ℝ` onto `[0, 1]` corresponding to unfolding square-table billiard
bounces. -/
noncomputable def foldUnit (u : ℝ) : ℝ :=
  if ⌊u⌋ % 2 = 0 then Int.fract u else 1 - Int.fract u

theorem foldUnit_def (u : ℝ) :
    foldUnit u = if ⌊u⌋ % 2 = 0 then Int.fract u else 1 - Int.fract u := by rfl

theorem foldUnit_mem_Icc (u : ℝ) : foldUnit u ∈ Icc (0 : ℝ) 1 := by
  rw [foldUnit_def]
  have h0 := Int.fract_nonneg u
  have h1 := Int.fract_lt_one u
  split_ifs <;> exact ⟨by linarith, by linarith⟩

theorem foldUnit_mem_zero_one_iff (u : ℝ) :
    foldUnit u ∈ ({0, 1} : Set ℝ) ↔ ∃ k : ℤ, u = k := by
  rw [foldUnit_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h0 := Int.fract_nonneg u
  have h1 := Int.fract_lt_one u
  have hfr : Int.fract u = 0 ↔ ∃ k : ℤ, u = k :=
    ⟨fun h ↦ ⟨⌊u⌋, by linarith [Int.fract_add_floor u]⟩, fun ⟨k, hk⟩ ↦ by
      rw [hk, Int.fract_intCast]⟩
  rw [← hfr]
  split_ifs
  · exact ⟨fun h ↦ h.elim id fun h' ↦ absurd h' h1.ne, fun h ↦ Or.inl h⟩
  · exact ⟨fun h ↦ h.elim (fun h' ↦ by linarith) (fun h' ↦ by linarith),
      fun h ↦ Or.inr (by linarith)⟩

/-- Position of a reflected billiard ball on `[0, 1]²` at time `t` launched from `x` with velocity
`θ`. -/
noncomputable def billiardPos (x θ : Fin 2 → ℝ) (t : ℝ) (i : Fin 2) : ℝ :=
  foldUnit (x i + t * θ i)

theorem billiardPos_def (x θ : Fin 2 → ℝ) (t : ℝ) (i : Fin 2) :
    billiardPos x θ t i = foldUnit (x i + t * θ i) := by rfl

@[simp]
theorem billiardPos_apply (x θ : Fin 2 → ℝ) (t : ℝ) (i : Fin 2) :
    billiardPos x θ t i = foldUnit (x i + t * θ i) := by rfl

theorem billiardPos_mem_Icc (x θ : Fin 2 → ℝ) (t : ℝ) (i : Fin 2) :
    billiardPos x θ t i ∈ Icc (0 : ℝ) 1 :=
  foldUnit_mem_Icc _

/-- Positive times at which the reflected square billiard hits a side of `[0, 1]²`. -/
def billiardCrossings (x θ : Fin 2 → ℝ) : Set ℝ :=
  {t : ℝ | 0 < t ∧
    (billiardPos x θ t 0 ∈ ({0, 1} : Set ℝ) ∨ billiardPos x θ t 1 ∈ ({0, 1} : Set ℝ))}

theorem billiardCrossings_eq_gridCrossings (x θ : Fin 2 → ℝ) :
    billiardCrossings x θ = gridCrossings x θ := by
  ext t
  simp only [billiardCrossings, gridCrossings, Set.mem_ofPred_eq, billiardPos_apply,
    foldUnit_mem_zero_one_iff]

/-- Ordered sequence of strictly positive billiard boundary-hit times. -/
noncomputable def billiardTimes (x θ : Fin 2 → ℝ) : ℕ → ℝ :=
  nthTime (billiardCrossings x θ)

theorem billiardTimes_eq_crossingTimes (x θ : Fin 2 → ℝ) :
    billiardTimes x θ = crossingTimes x θ := by
  rw [billiardTimes, crossingTimes, billiardCrossings_eq_gridCrossings]

/-- Billiard coding word `w_billiard(x, θ)`: `0` when hitting vertical edges `{0, 1} × [0, 1]`,
`1` when hitting horizontal edges. -/
noncomputable def wBilliard (x θ : Fin 2 → ℝ) (n : ℕ) : Fin 2 := by
  classical exact if billiardPos x θ (billiardTimes x θ n) 0 ∈ ({0, 1} : Set ℝ) then 0 else 1

theorem wBilliard_def (x θ : Fin 2 → ℝ) :
    wBilliard x θ = fun n ↦
      (by classical exact if billiardPos x θ (billiardTimes x θ n) 0 ∈ ({0, 1} : Set ℝ)
        then 0 else 1) := by rfl

@[simp]
theorem wBilliard_apply (x θ : Fin 2 → ℝ) (n : ℕ) :
    wBilliard x θ n =
      (by classical exact if billiardPos x θ (billiardTimes x θ n) 0 ∈ ({0, 1} : Set ℝ)
        then 0 else 1) := by rfl

/-- Exact equality `wBilliard x θ = wLine x θ` by unfolding the square table. -/
theorem wBilliard_eq_wLine (x θ : Fin 2 → ℝ) : wBilliard x θ = wLine x θ := by
  funext n; classical
  simp only [wBilliard_apply, wLine_apply, billiardTimes_eq_crossingTimes, billiardPos_apply,
    foldUnit_mem_zero_one_iff]

/-- Poincaré section `P = ({0} × ℝ/ℤ) ∪ (ℝ/ℤ × {0})` on `UnitAddTorus (Fin 2)`. -/
def poincareSection : Set (UnitAddTorus (Fin 2)) :=
  {p | p 0 = 0 ∨ p 1 = 0}

theorem poincareSection_def :
    poincareSection = {p : UnitAddTorus (Fin 2) | p 0 = 0 ∨ p 1 = 0} := by rfl

@[simp]
theorem mem_poincareSection_iff {p : UnitAddTorus (Fin 2)} :
    p ∈ poincareSection ↔ p 0 = 0 ∨ p 1 = 0 := Iff.rfl

private lemma torusMk_coord_eq_zero_iff (u : ℝ) :
    ((u : UnitAddCircle) = 0) ↔ ∃ k : ℤ, u = k := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; simpa [zsmul_one] using hk.symm
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; simpa [zsmul_one] using hk.symm

private lemma coe_add_intCast (x : ℝ) (m : ℤ) :
    ((x + (m : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [AddCircle.coe_add, (torusMk_coord_eq_zero_iff (m : ℝ)).mpr ⟨m, rfl⟩, add_zero]

/-- Positive times at which the torus linear flow `t ↦ torusMk (x + t • θ)` crosses
`poincareSection`. -/
def flowCrossings (x θ : Fin 2 → ℝ) : Set ℝ :=
  {t : ℝ | 0 < t ∧ UnitAddTorus.torusMk (x + t • θ) ∈ poincareSection}

theorem flowCrossings_eq_gridCrossings (x θ : Fin 2 → ℝ) :
    flowCrossings x θ = gridCrossings x θ := by
  ext t
  simp only [flowCrossings, gridCrossings, Set.mem_ofPred_eq, mem_poincareSection_iff,
    UnitAddTorus.torusMk_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    torusMk_coord_eq_zero_iff]

/-- Ordered sequence of strictly positive Poincaré section crossing times on
`UnitAddTorus (Fin 2)`. -/
noncomputable def flowTimes (x θ : Fin 2 → ℝ) : ℕ → ℝ :=
  nthTime (flowCrossings x θ)

theorem flowTimes_eq_crossingTimes (x θ : Fin 2 → ℝ) :
    flowTimes x θ = crossingTimes x θ := by
  rw [flowTimes, crossingTimes, flowCrossings_eq_gridCrossings]

/-- Torus flow coding word `w_flow(x, θ)`: `0` on the vertical branch of `poincareSection`, `1` on
the horizontal branch. -/
noncomputable def wFlow (x θ : Fin 2 → ℝ) (n : ℕ) : Fin 2 := by
  classical exact if (UnitAddTorus.torusMk (x + flowTimes x θ n • θ)) 0 = 0 then 0 else 1

theorem wFlow_def (x θ : Fin 2 → ℝ) :
    wFlow x θ = fun n ↦
      (by classical exact if (UnitAddTorus.torusMk (x + flowTimes x θ n • θ)) 0 = 0
        then 0 else 1) := by rfl

@[simp]
theorem wFlow_apply (x θ : Fin 2 → ℝ) (n : ℕ) :
    wFlow x θ n =
      (by classical exact if (UnitAddTorus.torusMk (x + flowTimes x θ n • θ)) 0 = 0
        then 0 else 1) := by rfl

/-- Exact equality `wFlow x θ = wLine x θ` via the quotient `ℝ² → ℝ²/ℤ²`. -/
theorem wFlow_eq_wLine (x θ : Fin 2 → ℝ) : wFlow x θ = wLine x θ := by
  funext n; classical
  simp only [wFlow_apply, wLine_apply, flowTimes_eq_crossingTimes, UnitAddTorus.torusMk_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, torusMk_coord_eq_zero_iff]

/-- Oblique projection of initial point `x ∈ [0, 1)²` along flow direction `θ ∈ ℝ_{>0}²` onto the
rescaled Poincaré circle `[0, 1)`: `(θ 1 * (1 - x 0) + θ 0 * x 1) / (θ 0 + θ 1)`. -/
noncomputable def obliqueProj (x θ : Fin 2 → ℝ) : ℝ :=
  (θ 1 * (1 - x 0) + θ 0 * x 1) / (θ 0 + θ 1)

theorem obliqueProj_def (x θ : Fin 2 → ℝ) :
    obliqueProj x θ = (θ 1 * (1 - x 0) + θ 0 * x 1) / (θ 0 + θ 1) := by rfl

theorem obliqueProj_zero {f : Fin 2 → ℝ} (hsum : f 0 + f 1 = 1) : obliqueProj 0 f = f 1 := by
  rw [obliqueProj_def]; simp [hsum]

private noncomputable def vTime (x θ : Fin 2 → ℝ) (j : ℕ) : ℝ :=
  ((j + 1 : ℝ) - x 0) / θ 0

private noncomputable def hTime (x θ : Fin 2 → ℝ) (l : ℕ) : ℝ :=
  ((l + 1 : ℝ) - x 1) / θ 1

private noncomputable def mergePair (x θ : Fin 2 → ℝ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    let p := mergePair x θ n
    if vTime x θ p.1 < hTime x θ p.2 then (p.1 + 1, p.2) else (p.1, p.2 + 1)

private noncomputable def mergeTime (x θ : Fin 2 → ℝ) (n : ℕ) : ℝ :=
  min (vTime x θ (mergePair x θ n).1) (hTime x θ (mergePair x θ n).2)

private lemma mergePair_sum (x θ : Fin 2 → ℝ) :
    ∀ n : ℕ, (mergePair x θ n).1 + (mergePair x θ n).2 = n
  | 0 => rfl
  | n + 1 => by
    have ih := mergePair_sum x θ n
    rw [mergePair]; split_ifs <;> omega

private lemma vTime_strictMono {x θ : Fin 2 → ℝ} (hθ0 : 0 < θ 0) :
    StrictMono (vTime x θ) := fun j₁ j₂ hj ↦ by
  dsimp only [vTime]; gcongr

private lemma hTime_strictMono {x θ : Fin 2 → ℝ} (hθ1 : 0 < θ 1) :
    StrictMono (hTime x θ) := fun l₁ l₂ hl ↦ by
  dsimp only [hTime]; gcongr

private lemma vTime_mem_gridCrossings {x θ : Fin 2 → ℝ} (hx0 : x 0 ∈ Ico (0 : ℝ) 1)
    (hθ0 : 0 < θ 0) (j : ℕ) : vTime x θ j ∈ gridCrossings x θ := by
  dsimp only [vTime]; refine ⟨div_pos (by linarith [hx0.2]) hθ0, Or.inl ⟨j + 1, ?_⟩⟩
  field_simp [hθ0.ne']; push_cast; ring

private lemma hTime_mem_gridCrossings {x θ : Fin 2 → ℝ} (hx1 : x 1 ∈ Ico (0 : ℝ) 1)
    (hθ1 : 0 < θ 1) (l : ℕ) : hTime x θ l ∈ gridCrossings x θ := by
  dsimp only [hTime]; refine ⟨div_pos (by linarith [hx1.2]) hθ1, Or.inr ⟨l + 1, ?_⟩⟩
  field_simp [hθ1.ne']; push_cast; ring

private lemma vTime_ne_hTime {x θ : Fin 2 → ℝ} (hx0 : x 0 ∈ Ico (0 : ℝ) 1) (hθ0 : 0 < θ 0)
    (hθ1 : 0 < θ 1) (hnc : NonCornerHitting x θ) (j l : ℕ) : vTime x θ j ≠ hTime x θ l := by
  intro heq
  have hpos : 0 < vTime x θ j := div_pos (by linarith [hx0.2]) hθ0
  apply hnc (vTime x θ j) hpos
  refine ⟨⟨j + 1, ?_⟩, ⟨l + 1, ?_⟩⟩
  · dsimp only [vTime]; field_simp [hθ0.ne']; push_cast; ring
  · rw [heq]; dsimp only [hTime]; field_simp [hθ1.ne']; push_cast; ring

private lemma mem_gridCrossings_eq_vTime_or_hTime {x θ : Fin 2 → ℝ} (hx0 : x 0 ∈ Ico (0 : ℝ) 1)
    (hx1 : x 1 ∈ Ico (0 : ℝ) 1) (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) {t : ℝ}
    (ht : t ∈ gridCrossings x θ) :
    (∃ j : ℕ, t = vTime x θ j) ∨ (∃ l : ℕ, t = hTime x θ l) := by
  rcases ht with ⟨ht_pos, ⟨k, hk⟩ | ⟨m, hm⟩⟩
  · refine Or.inl ⟨(k - 1).toNat, ?_⟩
    have hk_pos : (0 : ℝ) < k := by nlinarith [hx0.1]
    have hk1 : 1 ≤ k := Int.cast_pos.mp hk_pos
    have hcast_z : ((k - 1).toNat : ℤ) + 1 = k := by omega
    have hcast : ((k - 1).toNat : ℝ) + 1 = k := by exact_mod_cast hcast_z
    dsimp only [vTime]; rw [hcast, ← hk]; field_simp [hθ0.ne']; ring
  · refine Or.inr ⟨(m - 1).toNat, ?_⟩
    have hm_pos : (0 : ℝ) < m := by nlinarith [hx1.1]
    have hm1 : 1 ≤ m := Int.cast_pos.mp hm_pos
    have hcast_z : ((m - 1).toNat : ℤ) + 1 = m := by omega
    have hcast : ((m - 1).toNat : ℝ) + 1 = m := by exact_mod_cast hcast_z
    dsimp only [hTime]; rw [hcast, ← hm]; field_simp [hθ1.ne']; ring

private lemma mergeTime_strictMono {x θ : Fin 2 → ℝ} (hx0 : x 0 ∈ Ico (0 : ℝ) 1)
    (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) (hnc : NonCornerHitting x θ) :
    StrictMono (mergeTime x θ) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  dsimp only [mergeTime]
  rw [mergePair]
  set p := mergePair x θ n
  have hv := vTime_strictMono (x := x) hθ0 (Nat.lt_succ_self p.1)
  have hh := hTime_strictMono (x := x) hθ1 (Nat.lt_succ_self p.2)
  have hne := vTime_ne_hTime hx0 hθ0 hθ1 hnc p.1 p.2
  split_ifs with hlt
  · rw [min_eq_left hlt.le]; exact lt_min hv hlt
  · have hlt' : hTime x θ p.2 < vTime x θ p.1 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    rw [min_eq_right hlt'.le]; exact lt_min hlt' hh

private lemma mergeTime_mem_gridCrossings {x θ : Fin 2 → ℝ} (hx0 : x 0 ∈ Ico (0 : ℝ) 1)
    (hx1 : x 1 ∈ Ico (0 : ℝ) 1) (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) (n : ℕ) :
    mergeTime x θ n ∈ gridCrossings x θ := by
  dsimp only [mergeTime]
  rcases min_choice (vTime x θ (mergePair x θ n).1) (hTime x θ (mergePair x θ n).2) with h | h <;>
    rw [h]
  · exact vTime_mem_gridCrossings hx0 hθ0 _
  · exact hTime_mem_gridCrossings hx1 hθ1 _

private lemma mergePair_prev_visited (x θ : Fin 2 → ℝ) : ∀ n : ℕ,
    (∀ j' < (mergePair x θ n).1, ∃ k < n, mergeTime x θ k = vTime x θ j') ∧
    (∀ l' < (mergePair x θ n).2, ∃ k < n, mergeTime x θ k = hTime x θ l')
  | 0 => ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨ihv, ihh⟩ := mergePair_prev_visited x θ n
    rw [mergePair]; set p := mergePair x θ n
    split_ifs with hlt
    · refine ⟨fun j' hj' ↦ ?_, fun l' hl' ↦ ?_⟩
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with h | rfl
        · obtain ⟨k, hk, heq⟩ := ihv j' h; exact ⟨k, by omega, heq⟩
        · exact ⟨n, by omega, by dsimp only [mergeTime]; rw [min_eq_left hlt.le]⟩
      · obtain ⟨k, hk, heq⟩ := ihh l' hl'; exact ⟨k, by omega, heq⟩
    · refine ⟨fun j' hj' ↦ ?_, fun l' hl' ↦ ?_⟩
      · obtain ⟨k, hk, heq⟩ := ihv j' hj'; exact ⟨k, by omega, heq⟩
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hl') with h | rfl
        · obtain ⟨k, hk, heq⟩ := ihh l' h; exact ⟨k, by omega, heq⟩
        · exact ⟨n, by omega, by dsimp only [mergeTime]; rw [min_eq_right (not_lt.mp hlt)]⟩

private lemma crossingTimes_eq_mergeTime {x θ : Fin 2 → ℝ} (hx0 : x 0 ∈ Ico (0 : ℝ) 1)
    (hx1 : x 1 ∈ Ico (0 : ℝ) 1) (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) (hnc : NonCornerHitting x θ) :
    ∀ n : ℕ, crossingTimes x θ n = mergeTime x θ n := by
  have hmono := mergeTime_strictMono hx0 hθ0 hθ1 hnc
  have hlb : ∀ (n : ℕ) {t : ℝ}, t ∈ gridCrossings x θ →
      (∀ k < n, mergeTime x θ k < t) → mergeTime x θ n ≤ t := by
    intro n t ht hgt
    obtain ⟨ihv, ihh⟩ := mergePair_prev_visited x θ n
    rcases mem_gridCrossings_eq_vTime_or_hTime hx0 hx1 hθ0 hθ1 ht with ⟨j', rfl⟩ | ⟨l', rfl⟩
    · by_cases hj : j' < (mergePair x θ n).1
      · obtain ⟨k, hk, heq⟩ := ihv j' hj; exact absurd (heq ▸ hgt k hk) (lt_irrefl _)
      · exact (min_le_left _ _).trans (vTime_strictMono hθ0 |>.monotone (not_lt.mp hj))
    · by_cases hl : l' < (mergePair x θ n).2
      · obtain ⟨k, hk, heq⟩ := ihh l' hl; exact absurd (heq ▸ hgt k hk) (lt_irrefl _)
      · exact (min_le_right _ _).trans (hTime_strictMono hθ1 |>.monotone (not_lt.mp hl))
  intro n; induction n with
  | zero =>
    rw [crossingTimes_def, nthTime_zero]
    refine le_antisymm
      (csInf_le ⟨0, fun _ h ↦ h.1.le⟩ (mergeTime_mem_gridCrossings hx0 hx1 hθ0 hθ1 0))
      (le_csInf ⟨mergeTime x θ 0, mergeTime_mem_gridCrossings hx0 hx1 hθ0 hθ1 0⟩ fun t ht ↦
        hlb 0 ht fun _ h ↦ absurd h (Nat.not_lt_zero _))
  | succ n ih =>
    rw [crossingTimes_def, nthTime_succ, ← crossingTimes_def, ih]
    refine le_antisymm
      (csInf_le ⟨0, fun _ h ↦ h.1.1.le⟩
        ⟨mergeTime_mem_gridCrossings hx0 hx1 hθ0 hθ1 (n + 1), hmono (Nat.lt_succ_self n)⟩)
      (le_csInf
        ⟨mergeTime x θ (n + 1), mergeTime_mem_gridCrossings hx0 hx1 hθ0 hθ1 (n + 1),
          hmono (Nat.lt_succ_self n)⟩
        fun t ⟨ht, hnt⟩ ↦ hlb (n + 1) ht fun k hk ↦ by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
          · exact (hmono hlt).trans hnt
          · exact hnt)

/-- Under standard trajectory hypotheses (`x ∈ [0, 1)²`, `θ ∈ ℝ_{>0}²`, non-corner-hitting),
`crossingTimes x θ` is strictly increasing. -/
theorem crossingTimes_strictMono {x θ : Fin 2 → ℝ} (hx0 : x 0 ∈ Ico (0 : ℝ) 1)
    (hx1 : x 1 ∈ Ico (0 : ℝ) 1) (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) (hnc : NonCornerHitting x θ) :
    StrictMono (crossingTimes x θ) := by
  rw [funext (crossingTimes_eq_mergeTime hx0 hx1 hθ0 hθ1 hnc)]
  exact mergeTime_strictMono hx0 hθ0 hθ1 hnc

/-- Every `crossingTimes x θ n` is strictly positive. -/
theorem crossingTimes_pos {x θ : Fin 2 → ℝ} (hx0 : x 0 ∈ Ico (0 : ℝ) 1) (hx1 : x 1 ∈ Ico (0 : ℝ) 1)
    (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) (hnc : NonCornerHitting x θ) (n : ℕ) :
    0 < crossingTimes x θ n := by
  rw [crossingTimes_eq_mergeTime hx0 hx1 hθ0 hθ1 hnc n]
  exact (mergeTime_mem_gridCrossings hx0 hx1 hθ0 hθ1 n).1

/-- The range of `crossingTimes x θ` equals `gridCrossings x θ`. -/
theorem range_crossingTimes_eq_gridCrossings {x θ : Fin 2 → ℝ} (hx0 : x 0 ∈ Ico (0 : ℝ) 1)
    (hx1 : x 1 ∈ Ico (0 : ℝ) 1) (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) (hnc : NonCornerHitting x θ) :
    Set.range (crossingTimes x θ) = gridCrossings x θ := by
  ext t
  simp only [Set.mem_range, crossingTimes_eq_mergeTime hx0 hx1 hθ0 hθ1 hnc]
  refine ⟨fun ⟨n, hn⟩ ↦ hn ▸ mergeTime_mem_gridCrossings hx0 hx1 hθ0 hθ1 n, fun ht ↦ ?_⟩
  have hmono := mergeTime_strictMono hx0 hθ0 hθ1 hnc
  rcases mem_gridCrossings_eq_vTime_or_hTime hx0 hx1 hθ0 hθ1 ht with ⟨j, rfl⟩ | ⟨l, rfl⟩
  · obtain ⟨L, hL⟩ := exists_nat_gt (vTime x θ j * θ 1 + x 1)
    let N := j + L + 1
    by_cases hj : j < (mergePair x θ N).1
    · obtain ⟨k, -, heq⟩ := (mergePair_prev_visited x θ N).1 j hj; exact ⟨k, heq⟩
    · exfalso
      have hl : L < (mergePair x θ N).2 := by have := mergePair_sum x θ N; omega
      obtain ⟨k, hk, heq⟩ := (mergePair_prev_visited x θ N).2 L hl
      have h1 : mergeTime x θ N ≤ vTime x θ j :=
        (min_le_left _ _).trans (vTime_strictMono hθ0 |>.monotone (not_lt.mp hj))
      have h2 : vTime x θ j < hTime x θ L := by
        dsimp only [hTime]; rw [lt_div_iff₀ hθ1]; linarith
      have h3 : hTime x θ L < mergeTime x θ N := by rw [← heq]; exact hmono hk
      linarith
  · obtain ⟨J, hJ⟩ := exists_nat_gt (hTime x θ l * θ 0 + x 0)
    let N := J + l + 1
    by_cases hl : l < (mergePair x θ N).2
    · obtain ⟨k, -, heq⟩ := (mergePair_prev_visited x θ N).2 l hl; exact ⟨k, heq⟩
    · exfalso
      have hj : J < (mergePair x θ N).1 := by have := mergePair_sum x θ N; omega
      obtain ⟨k, hk, heq⟩ := (mergePair_prev_visited x θ N).1 J hj
      have h1 : mergeTime x θ N ≤ hTime x θ l :=
        (min_le_right _ _).trans (hTime_strictMono hθ1 |>.monotone (not_lt.mp hl))
      have h2 : hTime x θ l < vTime x θ J := by
        dsimp only [vTime]; rw [lt_div_iff₀ hθ0]; linarith
      have h3 : vTime x θ J < mergeTime x θ N := by rw [← heq]; exact hmono hk
      linarith

/-- Exact projection equivalence (Proof of `th:sturmian_dynamics`, L956–1056):
for any `x ∈ [0, 1)²`, `θ ∈ ℝ_{>0}²`, and non-corner-hitting trajectory,
`wLine x θ = wRotation (obliqueProj x θ) (θ 1 / (θ 0 + θ 1))`. -/
theorem wLine_eq_wRotation {x θ : Fin 2 → ℝ} (hx0 : x 0 ∈ Ico (0 : ℝ) 1) (hx1 : x 1 ∈ Ico (0 : ℝ) 1)
    (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) (hnc : NonCornerHitting x θ) :
    wLine x θ = wRotation (obliqueProj x θ) (θ 1 / (θ 0 + θ 1)) := by
  funext n
  set α : ℝ := θ 1 / (θ 0 + θ 1)
  set y : ℝ := obliqueProj x θ
  have hsum_pos : 0 < θ 0 + θ 1 := add_pos hθ0 hθ1
  have hα_pos : 0 < α := div_pos hθ1 hsum_pos
  have h1α_eq : 1 - α = θ 0 / (θ 0 + θ 1) := by dsimp only [α]; field_simp [hsum_pos.ne']; ring
  have h1α_pos : 0 < 1 - α := by rw [h1α_eq]; exact div_pos hθ0 hsum_pos
  set p := mergePair x θ n
  set j : ℕ := p.1
  set l : ℕ := p.2
  have hjl_sum : j + l = n := mergePair_sum x θ n
  have hct := crossingTimes_eq_mergeTime hx0 hx1 hθ0 hθ1 hnc n
  have hct_pos : 0 < crossingTimes x θ n := crossingTimes_pos hx0 hx1 hθ0 hθ1 hnc n
  have hmono := mergeTime_strictMono hx0 hθ0 hθ1 hnc
  rw [wLine_apply, wRotation_apply]
  by_cases hlt : vTime x θ j < hTime x θ l
  · have ht_eq : crossingTimes x θ n = vTime x θ j := by
      rw [hct]; exact min_eq_left hlt.le
    have hx0_int : x 0 + crossingTimes x θ n * θ 0 = (((j : ℤ) + 1 : ℤ) : ℝ) := by
      rw [ht_eq]; dsimp only [vTime]; field_simp [hθ0.ne']; push_cast; ring
    have hx1_lt : x 1 + crossingTimes x θ n * θ 1 < (l : ℝ) + 1 := by
      have ht_lt : crossingTimes x θ n < hTime x θ l := ht_eq ▸ hlt
      dsimp only [hTime] at ht_lt; rw [lt_div_iff₀ hθ1] at ht_lt; linarith
    have hx1_gt : (l : ℝ) < x 1 + crossingTimes x θ n * θ 1 := by
      cases hl_eq : l with
      | zero => simp only [Nat.cast_zero]; nlinarith [hx1.1]
      | succ l' =>
        have hl_lt : l' < (mergePair x θ n).2 := by change l' < l; omega
        obtain ⟨k, hk, heq⟩ := (mergePair_prev_visited x θ n).2 l' hl_lt
        have hk_lt : hTime x θ l' < crossingTimes x θ n := by
          rw [← heq, hct]; exact hmono hk
        dsimp only [hTime] at hk_lt; rw [div_lt_iff₀ hθ1] at hk_lt; push_cast at hk_lt ⊢; linarith
    have hrem : y + (n : ℝ) * α - (l : ℝ) = (1 - α) * (x 1 + crossingTimes x θ n * θ 1 - l) := by
      dsimp only [y, obliqueProj, α]
      rw [h1α_eq, ← hjl_sum, Nat.cast_add]
      have htx0 : θ 0 * crossingTimes x θ (j + l) = (j : ℝ) + 1 - x 0 := by
        rw [hjl_sum, mul_comm]; push_cast at hx0_int; linarith
      field_simp [hsum_pos.ne']
      rw [← sub_eq_zero]
      calc θ 1 * (1 - x 0) + θ 0 * x 1 + θ 1 * ((j : ℝ) + (l : ℝ)) - (θ 0 + θ 1) * (l : ℝ) -
            θ 0 * (x 1 + θ 1 * crossingTimes x θ (j + l) - (l : ℝ))
          = θ 1 * (((j : ℝ) + 1 - x 0) - θ 0 * crossingTimes x θ (j + l)) := by ring
        _ = 0 := by rw [htx0, sub_self, mul_zero]
    have hfr_eq : Int.fract (y + (n : ℝ) * α) = y + (n : ℝ) * α - (l : ℝ) := by
      refine Int.fract_eq_iff.mpr ⟨?_, ?_, ⟨(l : ℤ), by push_cast; ring⟩⟩
      · rw [hrem]; exact mul_nonneg h1α_pos.le (by linarith)
      · rw [hrem]; nlinarith
    have hfr_lt : Int.fract (y + (n : ℝ) * α) < 1 - α := by
      rw [hfr_eq, hrem]; nlinarith
    have hex0 : ∃ k : ℤ, x 0 + crossingTimes x θ n * θ 0 = k := ⟨(j : ℤ) + 1, hx0_int⟩
    simp [hex0, hfr_lt]
  · have hlt' : hTime x θ l < vTime x θ j :=
      lt_of_le_of_ne (not_lt.mp hlt) (vTime_ne_hTime hx0 hθ0 hθ1 hnc j l).symm
    have ht_eq : crossingTimes x θ n = hTime x θ l := by
      rw [hct]; exact min_eq_right hlt'.le
    have hx1_int : x 1 + crossingTimes x θ n * θ 1 = (((l : ℤ) + 1 : ℤ) : ℝ) := by
      rw [ht_eq]; dsimp only [hTime]; field_simp [hθ1.ne']; push_cast; ring
    have hnot0 : ¬ ∃ k : ℤ, x 0 + crossingTimes x θ n * θ 0 = k := fun hk ↦
      hnc (crossingTimes x θ n) hct_pos ⟨hk, ⟨(l : ℤ) + 1, hx1_int⟩⟩
    have hx0_lt : x 0 + crossingTimes x θ n * θ 0 < (j : ℝ) + 1 := by
      have ht_lt : crossingTimes x θ n < vTime x θ j := ht_eq ▸ hlt'
      dsimp only [vTime] at ht_lt; rw [lt_div_iff₀ hθ0] at ht_lt; linarith
    have hx0_gt : (j : ℝ) < x 0 + crossingTimes x θ n * θ 0 := by
      cases hj_eq : j with
      | zero => simp only [Nat.cast_zero]; nlinarith [hx0.1]
      | succ j' =>
        have hj_lt : j' < (mergePair x θ n).1 := by change j' < j; omega
        obtain ⟨k, hk, heq⟩ := (mergePair_prev_visited x θ n).1 j' hj_lt
        have hk_lt : vTime x θ j' < crossingTimes x θ n := by
          rw [← heq, hct]; exact hmono hk
        dsimp only [vTime] at hk_lt; rw [div_lt_iff₀ hθ0] at hk_lt; push_cast at hk_lt ⊢; linarith
    have hrem : y + (n : ℝ) * α - (l : ℝ) =
        (1 - α) + α * ((j : ℝ) + 1 - (x 0 + crossingTimes x θ n * θ 0)) := by
      dsimp only [y, obliqueProj, α]
      rw [h1α_eq, ← hjl_sum, Nat.cast_add]
      have htx1 : θ 1 * crossingTimes x θ (j + l) = (l : ℝ) + 1 - x 1 := by
        rw [hjl_sum, mul_comm]; push_cast at hx1_int; linarith
      field_simp [hsum_pos.ne']
      rw [← sub_eq_zero]
      calc θ 1 * (1 - x 0) + θ 0 * x 1 + θ 1 * ((j : ℝ) + (l : ℝ)) - (θ 0 + θ 1) * (l : ℝ) -
            (θ 0 + θ 1 * ((j : ℝ) + 1 - (x 0 + θ 0 * crossingTimes x θ (j + l))))
          = θ 0 * (θ 1 * crossingTimes x θ (j + l) - ((l : ℝ) + 1 - x 1)) := by ring
        _ = 0 := by rw [htx1, sub_self, mul_zero]
    have hfr_eq : Int.fract (y + (n : ℝ) * α) = y + (n : ℝ) * α - (l : ℝ) := by
      refine Int.fract_eq_iff.mpr ⟨?_, ?_, ⟨(l : ℤ), by push_cast; ring⟩⟩
      · rw [hrem]; nlinarith
      · rw [hrem]; nlinarith
    have hfr_gt : ¬ Int.fract (y + (n : ℝ) * α) < 1 - α := by
      rw [hfr_eq, hrem]; push Not; nlinarith
    simp [hnot0, hfr_gt]

/-- Any Sturmian word launched from `(0, 0)` in direction `letterFreq w` is non-corner-hitting. -/
theorem nonCornerHitting_zero_letterFreq {w : ℕ → Fin 2} (hw : IsSturmian w) :
    NonCornerHitting 0 (letterFreq w) := by
  rintro t ht ⟨⟨k, hk⟩, ⟨m, hm⟩⟩
  simp only [Pi.zero_apply, zero_add] at hk hm
  have hm0 : (m : ℝ) ≠ 0 := by
    have := mul_pos ht (hw.letterFreq_pos 1); linarith
  apply hw.irrational_freqRatio
  refine ⟨(k : ℚ) / (m : ℚ), ?_⟩
  push_cast
  rw [div_eq_div_iff hm0 (hw.letterFreq_pos 1).ne']
  apply mul_left_cancel₀ ht.ne'
  rw [← hk, ← hm]; ring

/-- Theorem `th:sturmian_dynamics`: every standard Sturmian word `w` with letter frequencies
`f := letterFreq w` coincides simultaneously with `wBilliard 0 f`, `wLine 0 f`, `wFlow 0 f`, and
`wRotation (f 1) (f 1)`. -/
theorem th_sturmian_dynamics {w : ℕ → Fin 2} (hw : IsStandardSturmian w) :
    let f := letterFreq w
    w = wBilliard 0 f ∧ w = wLine 0 f ∧ w = wFlow 0 f ∧ w = wRotation (f 1) (f 1) := by
  intro f
  have hst := hw.isSturmian
  have hsum : f 0 + f 1 = 1 := by
    have hs := sum_eq_one_of_mem_subseqFreqLimitSet
      (show f ∈ subseqFreqLimitSet w by
        rw [subseqFreqLimitSet_eq_singleton_of_hasLetterFreqs hst.hasLetterFreqs]
        exact Set.mem_singleton _)
    simpa [Fin.sum_univ_two, f] using hs
  have hrot : w = wRotation (f 1) (f 1) := eq_wRotation_self_of_isStandardSturmian hw
  have hline : wLine 0 f = wRotation (f 1) (f 1) := by
    have h0Ico : (0 : Fin 2 → ℝ) 0 ∈ Ico (0 : ℝ) 1 := ⟨le_refl 0, zero_lt_one⟩
    have h1Ico : (0 : Fin 2 → ℝ) 1 ∈ Ico (0 : ℝ) 1 := ⟨le_refl 0, zero_lt_one⟩
    have heq := wLine_eq_wRotation h0Ico h1Ico (hst.letterFreq_pos 0) (hst.letterFreq_pos 1)
      (nonCornerHitting_zero_letterFreq hst)
    rwa [obliqueProj_zero hsum, hsum, div_one] at heq
  have hwline : w = wLine 0 f := hrot.trans hline.symm
  exact ⟨hwline.trans (wBilliard_eq_wLine 0 f).symm, hwline, hwline.trans (wFlow_eq_wLine 0 f).symm,
    hrot⟩

end DynamicalCodings

/-! ### 2. Minimality and Irrationality Equivalence (`rk:minimal_equiv_irratinality`) -/

section MinimalityEquivalence

/-- Remark `rk:minimal_equiv_irratinality` (circle rotation): the circle rotation
`p ↦ p + torusMk (fun _ ↦ α)` on `UnitAddTorus (Fin 1)` is minimal iff `Irrational α`. -/
theorem isMinimalSubset_circleRotation_iff_irrational (α : ℝ) :
    Dynamics.IsMinimalSubset
        (fun p : UnitAddTorus (Fin 1) ↦ p + UnitAddTorus.torusMk (fun _ ↦ α)) Set.univ ↔
      Irrational α := by
  let R : UnitAddTorus (Fin 1) → UnitAddTorus (Fin 1) :=
    fun p ↦ p + UnitAddTorus.torusMk (fun _ ↦ α)
  have hcont : Continuous R := continuous_id.add continuous_const
  have hiter : ∀ (n : ℕ) (p : UnitAddTorus (Fin 1)),
      R^[n] p = p + n • UnitAddTorus.torusMk (fun _ ↦ α) := fun n p ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]; dsimp only [R]; rw [succ_nsmul]; abel
  rw [Dynamics.isMinimalSubset_univ_iff hcont]
  constructor
  · rintro ⟨-, hdense⟩ ⟨q, rfl⟩
    have hq_torus : q.den • UnitAddTorus.torusMk (fun _ : Fin 1 ↦ (q : ℝ)) = 0 := by
      rw [← UnitAddTorus.torusMk_nsmul]
      have hmul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
        rw [Rat.cast_def]; field_simp [q.den_nz]
      have heq : q.den • (fun _ : Fin 1 ↦ (q : ℝ)) = fun _ ↦ (q.num : ℝ) := by
        ext _; simp [nsmul_eq_mul, hmul]
      rw [heq, UnitAddTorus.torusMk_intCast]
    have hrange : (Set.range fun n : ℕ ↦ R^[n] (0 : UnitAddTorus (Fin 1))) ⊆
        (fun k : Fin q.den ↦ k.val • UnitAddTorus.torusMk (fun _ ↦ (q : ℝ))) '' Set.univ := by
      rintro _ ⟨n, rfl⟩
      refine ⟨⟨n % q.den, Nat.mod_lt n q.pos⟩, Set.mem_univ _, ?_⟩
      dsimp only
      rw [hiter n 0, zero_add]
      conv_rhs =>
        rw [← Nat.div_add_mod n q.den, add_nsmul, mul_nsmul, hq_torus, smul_zero, zero_add]
    have hfin : (Set.range fun n : ℕ ↦ R^[n] (0 : UnitAddTorus (Fin 1))).Finite :=
      (Set.finite_univ.image _).subset hrange
    have hcl : closure (Set.range fun n : ℕ ↦ R^[n] (0 : UnitAddTorus (Fin 1))) = Set.univ :=
      (hdense 0).closure_eq
    rw [hfin.isClosed.closure_eq] at hcl
    have hinf : Infinite (UnitAddTorus (Fin 1)) := by
      refine Infinite.of_injective (fun n : ℕ ↦
          UnitAddTorus.torusMk (fun _ : Fin 1 ↦ 1 / ((n : ℝ) + 2))) fun n₁ n₂ heq ↦ ?_
      obtain ⟨m, hm⟩ := UnitAddTorus.torusMk_eq_iff.mp heq
      have h0 := congr_fun hm 0; dsimp only [Pi.add_apply] at h0
      have hn₁_pos : (0 : ℝ) < 1 / ((n₁ : ℝ) + 2) := by positivity
      have hn₁_lt : 1 / ((n₁ : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have hn₂_pos : (0 : ℝ) < 1 / ((n₂ : ℝ) + 2) := by positivity
      have hn₂_lt : 1 / ((n₂ : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have hm0 : m 0 = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have : (m 0 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
          linarith
        · have : (1 : ℝ) ≤ (m 0 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
          linarith
      rw [hm0, Int.cast_zero, add_zero] at h0
      have hden : (n₁ : ℝ) + 2 = (n₂ : ℝ) + 2 := by
        rw [one_div, one_div, inv_inj] at h0
        exact h0.symm
      exact_mod_cast (by linarith : (n₁ : ℝ) = n₂)
    have hfin_univ : (Set.univ : Set (UnitAddTorus (Fin 1))).Finite := hcl ▸ hfin
    have _ : Finite (UnitAddTorus (Fin 1)) := Set.finite_univ_iff.mp hfin_univ
    exact not_finite (UnitAddTorus (Fin 1))
  · intro hα
    refine ⟨⟨0⟩, fun p ↦ ?_⟩
    have hnr : UnitAddTorus.IsNonResonantModZ (fun _ : Fin 1 ↦ α) := by
      rw [UnitAddTorus.isNonResonantModZ_iff]; intro γ hγ m hm
      rw [Fin.sum_univ_one] at hm
      have hγ0 : γ 0 ≠ 0 := fun h0 ↦ hγ (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
      exact hα ⟨(m : ℚ) / (γ 0 : ℚ), by
        push_cast; rw [eq_comm, eq_div_iff (Int.cast_ne_zero.mpr hγ0)]; linarith⟩
    simpa only [DenseRange, hiter] using
      UnitAddTorus.denseRange_add_nsmul_torusMk_of_isNonResonantModZ hnr p

/-- Remark `rk:minimal_equiv_irratinality` (torus linear flow): for `θ ∈ ℝ_{>0}²`, every forward
orbit `t ≥ 0` of `t ↦ x + torusMk (t • θ)` is dense in `UnitAddTorus (Fin 2)` iff
`Irrational (θ 0 / θ 1)`. -/
theorem denseRange_torusFlow_iff_irrational_ratio {θ : Fin 2 → ℝ} (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) :
    (∀ x : UnitAddTorus (Fin 2),
        Dense {p : UnitAddTorus (Fin 2) | ∃ t : ℝ, 0 ≤ t ∧ x + UnitAddTorus.torusMk (t • θ) = p}) ↔
      Irrational (θ 0 / θ 1) := by
  constructor
  · intro hdense ⟨q, hq⟩
    have hq_pos : 0 < q := by
      have : (0 : ℝ) < (q : ℝ) := by rw [hq]; exact div_pos hθ0 hθ1
      exact Rat.cast_pos.mp this
    let a : ℕ := q.num.toNat
    let b : ℕ := q.den
    have ha_pos : 0 < a := by
      have hnum : 0 < q.num := Rat.num_pos.mpr hq_pos
      dsimp only [a]; omega
    have hb_pos : 0 < b := q.pos
    have hrel : (b : ℝ) * θ 0 = (a : ℝ) * θ 1 := by
      have hnum : (a : ℝ) = (q.num : ℝ) := by
        have h1 : 0 < q.num := Rat.num_pos.mpr hq_pos
        exact_mod_cast Int.toNat_of_nonneg h1.le
      have hrat : (θ 0 / θ 1) = (a : ℝ) / (b : ℝ) := by
        rw [← hq, Rat.cast_def, hnum]
      rw [div_eq_div_iff hθ1.ne' (Nat.cast_ne_zero.mpr hb_pos.ne')] at hrat; linarith
    let F : UnitAddTorus (Fin 2) → UnitAddCircle := fun p ↦ b • p 0 - a • p 1
    have hF_cont : Continuous F :=
      ((continuous_nsmul b).comp (continuous_apply 0)).sub
        ((continuous_nsmul a).comp (continuous_apply 1))
    have hF_sub :
        {p : UnitAddTorus (Fin 2) | ∃ t : ℝ, 0 ≤ t ∧ (0 : UnitAddTorus (Fin 2)) +
          UnitAddTorus.torusMk (t • θ) = p} ⊆ F ⁻¹' {0} := by
      rintro _ ⟨t, -, rfl⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff, zero_add]
      dsimp only [F]; rw [UnitAddTorus.torusMk_apply, UnitAddTorus.torusMk_apply]
      rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul,
        ← AddCircle.coe_sub, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have hzero : (b : ℝ) * (t * θ 0) - (a : ℝ) * (t * θ 1) = 0 :=
        calc (b : ℝ) * (t * θ 0) - (a : ℝ) * (t * θ 1)
            = t * ((b : ℝ) * θ 0 - (a : ℝ) * θ 1) := by ring
          _ = 0 := by rw [hrel, sub_self, mul_zero]
      rw [hzero, AddCircle.coe_zero]
    have hF_cl : IsClosed (F ⁻¹' {(0 : UnitAddCircle)}) := isClosed_singleton.preimage hF_cont
    have hcl := closure_minimal hF_sub hF_cl
    rw [(hdense 0).closure_eq] at hcl
    let p₀ : UnitAddTorus (Fin 2) :=
      UnitAddTorus.torusMk (fun i : Fin 2 ↦ if i = 0 then 1 / (2 * (b : ℝ)) else 0)
    have hp₀ := hcl (Set.mem_univ p₀)
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hp₀
    dsimp only [F, p₀] at hp₀
    simp only [UnitAddTorus.torusMk_apply, ↓reduceIte, Fin.isValue, one_ne_zero] at hp₀
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_zero, nsmul_zero, sub_zero] at hp₀
    have hhalf : ((b : ℝ) * (1 / (2 * (b : ℝ))) : ℝ) = 1 / 2 := by
      have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
      field_simp [hb0]
    rw [hhalf] at hp₀
    obtain ⟨m, hm⟩ := (torusMk_coord_eq_zero_iff (1 / 2)).mp hp₀
    have : 2 * m = 1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 1)
    omega
  · intro hirr x
    obtain ⟨x₀, rfl⟩ := UnitAddTorus.surjective_torusMk x
    rw [dense_iff_inter_open]
    intro U hUo ⟨u, huU⟩
    obtain ⟨y, rfl⟩ := UnitAddTorus.surjective_torusMk u
    let t₀ : ℝ := Int.fract (y 1 - x₀ 1) / θ 1
    have ht₀_nn : 0 ≤ t₀ := div_nonneg (Int.fract_nonneg _) hθ1.le
    let φ : UnitAddTorus (Fin 1) → UnitAddTorus (Fin 2) :=
      fun c i ↦ if i = 0 then c 0 else (y 1 : UnitAddCircle)
    have hφ_cont : Continuous φ := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact continuous_apply 0
      · exact continuous_const
    have hφ_y : φ (UnitAddTorus.torusMk (fun _ ↦ y 0)) = UnitAddTorus.torusMk y := by
      ext i; fin_cases i <;> simp [φ]
    have hpre_ne : (φ ⁻¹' U).Nonempty :=
      ⟨UnitAddTorus.torusMk (fun _ ↦ y 0), by simpa [hφ_y] using huU⟩
    have hnr : UnitAddTorus.IsNonResonantModZ (fun _ : Fin 1 ↦ θ 0 / θ 1) := by
      rw [UnitAddTorus.isNonResonantModZ_iff]; intro γ hγ m hm
      rw [Fin.sum_univ_one] at hm
      have hγ0 : γ 0 ≠ 0 := fun h0 ↦ hγ (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
      exact hirr ⟨(m : ℚ) / (γ 0 : ℚ), by
        push_cast; rw [eq_comm, eq_div_iff (Int.cast_ne_zero.mpr hγ0)]; linarith⟩
    have hdense1 := UnitAddTorus.denseRange_add_nsmul_torusMk_of_isNonResonantModZ hnr
      (UnitAddTorus.torusMk (fun _ ↦ x₀ 0 + t₀ * θ 0))
    obtain ⟨n, hn⟩ := hdense1.exists_mem_open (hUo.preimage hφ_cont) hpre_ne
    refine ⟨φ (UnitAddTorus.torusMk (fun _ ↦ x₀ 0 + t₀ * θ 0) +
        n • UnitAddTorus.torusMk (fun _ ↦ θ 0 / θ 1)),
      hn, ⟨t₀ + (n : ℝ) / θ 1, add_nonneg ht₀_nn (div_nonneg (Nat.cast_nonneg _) hθ1.le), ?_⟩⟩
    ext i; fin_cases i
    · change (UnitAddTorus.torusMk (x₀ + (t₀ + (n : ℝ) / θ 1) • θ)) 0 =
        φ (UnitAddTorus.torusMk (fun _ ↦ x₀ 0 + t₀ * θ 0) +
          n • UnitAddTorus.torusMk (fun _ ↦ θ 0 / θ 1)) 0
      dsimp only [φ]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      simp only [Pi.add_apply, UnitAddTorus.torusMk_apply, Pi.smul_apply, smul_eq_mul,
        ← AddCircle.coe_nsmul, nsmul_eq_mul, ← AddCircle.coe_add]
      congr 1; field_simp [hθ1.ne']; ring
    · change (UnitAddTorus.torusMk (x₀ + (t₀ + (n : ℝ) / θ 1) • θ)) 1 =
        φ (UnitAddTorus.torusMk (fun _ ↦ x₀ 0 + t₀ * θ 0) +
          n • UnitAddTorus.torusMk (fun _ ↦ θ 0 / θ 1)) 1
      dsimp only [φ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
      simp only [UnitAddTorus.torusMk_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hy1 : x₀ 1 + (t₀ + (n : ℝ) / θ 1) * θ 1 =
          y 1 + (((n : ℤ) - ⌊y 1 - x₀ 1⌋ : ℤ) : ℝ) := by
        dsimp only [t₀]
        have hf := Int.fract_add_floor (y 1 - x₀ 1)
        push_cast; field_simp [hθ1.ne']; linarith
      rw [hy1, coe_add_intCast]

private lemma distInt_eq_abs_of_abs_le_half {y : ℝ} (hy : |y| ≤ 1 / 2) :
    Real.distInt y = |y| := by
  refine le_antisymm (Real.distInt_le_abs y) ?_
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq y
  rw [hm]
  by_cases hm0 : m = 0
  · rw [hm0, Int.cast_zero, sub_zero]
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have htri : |(m : ℝ)| - |y| ≤ |y - (m : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (m : ℝ) y
      rw [abs_sub_comm] at this; exact this
    linarith

private lemma foldUnit_eq_two_mul_distInt (u : ℝ) :
    foldUnit u = 2 * Real.distInt (u / 2) := by
  rw [foldUnit_def]
  set k : ℤ := ⌊u⌋
  set f : ℝ := Int.fract u
  have hf0 : 0 ≤ f := Int.fract_nonneg u
  have hf1 : f < 1 := Int.fract_lt_one u
  have hk_add : u = (k : ℝ) + f := by linarith [Int.fract_add_floor u]
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := Int.emod_two_eq_zero_or_one k
  have hdiv : 2 * (k / 2) + k % 2 = k := Int.mul_ediv_add_emod k 2
  rcases hmod with h0 | h1
  · simp only [h0, ↓reduceIte]
    have hu2 : u / 2 = (k / 2 : ℤ) + f / 2 := by
      have : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) := by exact_mod_cast (by omega : k = 2 * (k / 2))
      rw [hk_add, this]; ring
    rw [hu2, add_comm, Real.distInt_add_intCast,
      distInt_eq_abs_of_abs_le_half (by rw [abs_of_nonneg (by linarith)]; linarith),
      abs_of_nonneg (by linarith)]
    ring
  · have hne : k % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hu2 : u / 2 = ((k / 2 + 1 : ℤ) : ℝ) - (1 - f) / 2 := by
      have : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) + 1 := by
        exact_mod_cast (by omega : k = 2 * (k / 2) + 1)
      rw [hk_add, this]; push_cast; ring
    rw [hu2, show ((k / 2 + 1 : ℤ) : ℝ) - (1 - f) / 2 =
          -((1 - f) / 2) + ((k / 2 + 1 : ℤ) : ℝ) by ring,
      Real.distInt_add_intCast, Real.distInt_neg,
      distInt_eq_abs_of_abs_le_half (by rw [abs_of_nonneg (by linarith)]; linarith),
      abs_of_nonneg (by linarith)]
    ring

private lemma two_mul_distInt_mem_Icc (r : ℝ) : 2 * Real.distInt r ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [Real.distInt_nonneg r], by linarith [Real.distInt_le_half r]⟩

/-- Remark `rk:minimal_equiv_irratinality` (square billiard): for `θ ∈ ℝ_{>0}²`, every billiard
trajectory `t ≥ 0` on `[0, 1]²` from `x ∈ [0, 1)²` is dense in `[0, 1]²` iff
`Irrational (θ 0 / θ 1)`. -/
theorem denseRange_billiard_iff_irrational_ratio {θ : Fin 2 → ℝ} (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) :
    (∀ x : Fin 2 → ℝ, x 0 ∈ Ico (0 : ℝ) 1 → x 1 ∈ Ico (0 : ℝ) 1 →
        Dense {p : Fin 2 → Icc (0 : ℝ) 1 |
          ∃ t : ℝ, 0 ≤ t ∧ ∀ i : Fin 2, (p i : ℝ) = billiardPos x θ t i}) ↔
      Irrational (θ 0 / θ 1) := by
  let foldTorus : UnitAddTorus (Fin 2) → (Fin 2 → Icc (0 : ℝ) 1) :=
    fun p i ↦ ⟨2 * Real.distInt (Quotient.out (p i)), two_mul_distInt_mem_Icc _⟩
  have hfold_mk : ∀ (z : Fin 2 → ℝ) (i : Fin 2),
      (foldTorus (UnitAddTorus.torusMk z) i : ℝ) = 2 * Real.distInt (z i) := fun z i ↦ by
    dsimp only [foldTorus]
    have hcoe : ((Quotient.out (UnitAddTorus.torusMk z i) : ℝ) : UnitAddCircle) =
        (z i : UnitAddCircle) := Quotient.out_eq (z i : UnitAddCircle)
    have hsub : (((Quotient.out (UnitAddTorus.torusMk z i) - z i : ℝ)) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hcoe, sub_self]
    obtain ⟨m, hm⟩ := (torusMk_coord_eq_zero_iff _).mp hsub
    have heq : Quotient.out (UnitAddTorus.torusMk z i) = z i + (m : ℝ) := by linarith
    rw [heq, Real.distInt_add_intCast]
  have hfold_cont : Continuous foldTorus := by
    rw [UnitAddTorus.isOpenQuotientMap_torusMk.isQuotientMap.continuous_iff]
    refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
    have heq : (fun z : Fin 2 → ℝ ↦ (foldTorus (UnitAddTorus.torusMk z) i : ℝ)) =
        fun z ↦ 2 * Real.distInt (z i) := funext fun z ↦ hfold_mk z i
    rw [heq]
    exact continuous_const.mul (Real.continuous_distInt.comp (continuous_apply i))
  have hfold_surj : Function.Surjective foldTorus := fun y ↦ by
    refine ⟨UnitAddTorus.torusMk (fun i ↦ (y i : ℝ) / 2), funext fun i ↦ Subtype.ext ?_⟩
    rw [hfold_mk, distInt_eq_abs_of_abs_le_half, abs_of_nonneg (by linarith [(y i).2.1])]
    · ring
    · rw [abs_of_nonneg (by linarith [(y i).2.1])]; linarith [(y i).2.2]
  constructor
  · intro hdense ⟨q, hq⟩
    have hq_pos : 0 < q := by
      have : (0 : ℝ) < (q : ℝ) := by rw [hq]; exact div_pos hθ0 hθ1
      exact Rat.cast_pos.mp this
    let a : ℕ := q.num.toNat
    let b : ℕ := q.den
    have ha_pos : 0 < a := by
      have hnum : 0 < q.num := Rat.num_pos.mpr hq_pos; dsimp only [a]; omega
    have hb_pos : 0 < b := q.pos
    have hrel : (b : ℝ) * θ 0 = (a : ℝ) * θ 1 := by
      have hnum : (a : ℝ) = (q.num : ℝ) := by
        have h1 : 0 < q.num := Rat.num_pos.mpr hq_pos
        exact_mod_cast Int.toNat_of_nonneg h1.le
      have hrat : (θ 0 / θ 1) = (a : ℝ) / (b : ℝ) := by rw [← hq, Rat.cast_def, hnum]
      rw [div_eq_div_iff hθ1.ne' (Nat.cast_ne_zero.mpr hb_pos.ne')] at hrat; linarith
    let F : UnitAddTorus (Fin 2) → UnitAddCircle := fun p ↦ b • p 0 - a • p 1
    have hF_cont : Continuous F :=
      ((continuous_nsmul b).comp (continuous_apply 0)).sub
        ((continuous_nsmul a).comp (continuous_apply 1))
    let K : Set (Fin 2 → Icc (0 : ℝ) 1) := foldTorus '' (F ⁻¹' {0})
    have hK_cl : IsClosed K :=
      ((isClosed_singleton.preimage hF_cont).isCompact.image hfold_cont).isClosed
    have hsub : {p : Fin 2 → Icc (0 : ℝ) 1 |
        ∃ t : ℝ, 0 ≤ t ∧ ∀ i : Fin 2, (p i : ℝ) = billiardPos 0 θ t i} ⊆ K := by
      rintro p ⟨t, -, hp⟩
      refine ⟨UnitAddTorus.torusMk (fun i ↦ t * θ i / 2), ?_, funext fun i ↦ Subtype.ext ?_⟩
      · rw [Set.mem_preimage, Set.mem_singleton_iff]
        dsimp only [F]
        simp only [UnitAddTorus.torusMk_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul,
          ← AddCircle.coe_sub]
        have hzero : (b : ℝ) * (t * θ 0 / 2) - (a : ℝ) * (t * θ 1 / 2) = 0 :=
          calc (b : ℝ) * (t * θ 0 / 2) - (a : ℝ) * (t * θ 1 / 2)
              = (t / 2) * ((b : ℝ) * θ 0 - (a : ℝ) * θ 1) := by ring
            _ = 0 := by rw [hrel, sub_self, mul_zero]
        rw [hzero, AddCircle.coe_zero]
      · rw [hfold_mk, hp i, billiardPos_apply, Pi.zero_apply, zero_add,
          foldUnit_eq_two_mul_distInt]
    have hcl := closure_minimal hsub hK_cl
    rw [(hdense 0 ⟨le_refl 0, zero_lt_one⟩ ⟨le_refl 0, zero_lt_one⟩).closure_eq] at hcl
    let y₀ : Fin 2 → Icc (0 : ℝ) 1 := fun i ↦
      if i = 0 then ⟨1 / (b : ℝ), div_nonneg zero_le_one (Nat.cast_nonneg _),
        div_le_one_of_le₀ (by exact_mod_cast hb_pos) (Nat.cast_nonneg _)⟩
      else ⟨0, le_refl 0, zero_le_one⟩
    obtain ⟨p, hpK, hpy⟩ := hcl (Set.mem_univ y₀)
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hpK
    have hp0_eq := congrArg (fun f : Fin 2 → Icc (0 : ℝ) 1 ↦ (f 0 : ℝ)) hpy
    have hp1_eq := congrArg (fun f : Fin 2 → Icc (0 : ℝ) 1 ↦ (f 1 : ℝ)) hpy
    dsimp only [foldTorus, y₀] at hp0_eq hp1_eq
    simp only [↓reduceIte, Fin.isValue, one_ne_zero] at hp0_eq hp1_eq
    have hd0 : Real.distInt (Quotient.out (p 0)) = 1 / (2 * (b : ℝ)) := by
      have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
      field_simp [hb0] at hp0_eq ⊢; linarith
    have hd1 : Real.distInt (Quotient.out (p 1)) = 0 := by linarith
    obtain ⟨m₀, hm₀⟩ := Real.exists_int_distInt_eq (Quotient.out (p 0))
    rw [hd0] at hm₀
    have hp1_zero : p 1 = 0 := by
      obtain ⟨m₁, hm₁⟩ := Real.distInt_eq_zero_iff.mp hd1
      have h1 : p 1 = ((Quotient.out (p 1) : ℝ) : UnitAddCircle) := (Quotient.out_eq (p 1)).symm
      rw [h1, hm₁, (torusMk_coord_eq_zero_iff (m₁ : ℝ)).mpr ⟨m₁, rfl⟩]
    have hp0_half : b • p 0 = ((1 / 2 : ℝ) : UnitAddCircle) := by
      have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
      have hsub : b • p 0 = (((b : ℝ) * (Quotient.out (p 0) - m₀) : ℝ) : UnitAddCircle) := by
        conv_lhs => rw [← Quotient.out_eq (p 0)]
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
        have heq : (b : ℝ) * Quotient.out (p 0) =
            (b : ℝ) * (Quotient.out (p 0) - m₀) + ((b * m₀ : ℤ) : ℝ) := by push_cast; ring
        rw [heq, coe_add_intCast]
      rw [hsub]
      rcases abs_eq (by positivity : 0 ≤ 1 / (2 * (b : ℝ))) |>.mp hm₀.symm with hpos | hneg
      · rw [hpos, show (b : ℝ) * (1 / (2 * (b : ℝ))) = 1 / 2 by field_simp [hb0]]
      · rw [hneg, show (b : ℝ) * (-(1 / (2 * (b : ℝ)))) = 1 / 2 + ((-1 : ℤ) : ℝ) by
            push_cast; field_simp [hb0]; ring,
          coe_add_intCast]
    dsimp only [F] at hpK
    rw [hp0_half, hp1_zero, nsmul_zero, sub_zero] at hpK
    obtain ⟨m, hm⟩ := (torusMk_coord_eq_zero_iff (1 / 2)).mp hpK
    have : 2 * m = 1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 1)
    omega
  · intro hirr x _ _
    let θ' : Fin 2 → ℝ := fun i ↦ θ i / 2
    have hθ'0 : 0 < θ' 0 := div_pos hθ0 two_pos
    have hθ'1 : 0 < θ' 1 := div_pos hθ1 two_pos
    have hirr' : Irrational (θ' 0 / θ' 1) := by
      have heq : θ' 0 / θ' 1 = θ 0 / θ 1 := by dsimp only [θ']; ring
      rwa [heq]
    have hdenseT := (denseRange_torusFlow_iff_irrational_ratio hθ'0 hθ'1).mpr hirr'
      (UnitAddTorus.torusMk (fun i ↦ x i / 2))
    have himg : foldTorus '' {q : UnitAddTorus (Fin 2) | ∃ t : ℝ, 0 ≤ t ∧
          UnitAddTorus.torusMk (fun i ↦ x i / 2) + UnitAddTorus.torusMk (t • θ') = q} ⊆
        {p : Fin 2 → Icc (0 : ℝ) 1 |
          ∃ t : ℝ, 0 ≤ t ∧ ∀ i : Fin 2, (p i : ℝ) = billiardPos x θ t i} := by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨t, ht, fun i ↦ ?_⟩
      rw [← UnitAddTorus.torusMk_add, hfold_mk]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, θ', billiardPos_apply,
        foldUnit_eq_two_mul_distInt]
      congr 2; ring
    have hcl_eq : closure (foldTorus '' {q : UnitAddTorus (Fin 2) | ∃ t : ℝ, 0 ≤ t ∧
          UnitAddTorus.torusMk (fun i ↦ x i / 2) + UnitAddTorus.torusMk (t • θ') = q}) =
        Set.univ := by
      have h1 := image_closure_subset_closure_image hfold_cont
        (s := {q : UnitAddTorus (Fin 2) | ∃ t : ℝ, 0 ≤ t ∧
          UnitAddTorus.torusMk (fun i ↦ x i / 2) + UnitAddTorus.torusMk (t • θ') = q})
      rw [hdenseT.closure_eq, Set.image_univ, hfold_surj.range_eq] at h1
      exact Set.eq_univ_of_subset h1 rfl
    rw [dense_iff_closure_eq]
    exact Set.eq_univ_of_subset (closure_mono himg) hcl_eq

end MinimalityEquivalence

end Papers.arxiv_2603_07816
