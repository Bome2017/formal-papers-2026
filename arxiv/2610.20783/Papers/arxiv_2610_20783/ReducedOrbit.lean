module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Rasoul Etesami, Behrouz Touri,
   "Heterogeneous Hegselmann-Krause Dynamics Need Not Converge", arXiv:2610.20783,
   https://arxiv.org/abs/2610.20783. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Insert
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Reduced Two-Dimensional Dynamics and Parametric Itinerary

This module formalizes, under standard Lean axioms, the reduced two-dimensional piecewise-affine
dynamical system governing the symmetric six-agent heterogeneous Hegselmann--Krause counterexample
of Etesami and Touri, together with its parametric ten-step itinerary on the parameter interval
$I = [139 / 1000, 7 / 50]$ and the fundamental period-$10$ orbit at the unique fixed point
$z^* = 34576 / 248589$ of the ten-step return map $z \mapsto 2161 / 15552 + z / 1024$.

## Main declarations

* `Papers.arxiv_2610_20783.zStar`: the rational fixed-point coordinate $z^* = 34576 / 248589$,
  with `zStar_fixed_eq`, `fixed_eq_iff_eq_zStar`, and `existsUnique_fixed_eq`.
* `Papers.arxiv_2610_20783.workingIntervalG`, `Papers.arxiv_2610_20783.workingIntervalB`,
  `Papers.arxiv_2610_20783.paramIntervalI`: the working intervals $I_g = [1 / 250, 7 / 50]$,
  $I_b = [1 / 4, 2 / 5]$, and parameter interval $I = [139 / 1000, 7 / 50]$, together with
  `zStar_mem_interior_paramIntervalI` and the separation inequalities `working_chain_lt`,
  `working_endpoint_exclusion`, `working_green_exclusions`, and `working_blue_bounds`.
* `Papers.arxiv_2610_20783.gateV`, `Papers.arxiv_2610_20783.gateU`,
  `Papers.arxiv_2610_20783.reducedNextB`, `Papers.arxiv_2610_20783.reducedNextG`,
  `Papers.arxiv_2610_20783.reducedStep`: the binary threshold indicators and the reduced
  two-dimensional update map $(b, g) \mapsto (b', g')$.
* `Papers.arxiv_2610_20783.itineraryB`, `Papers.arxiv_2610_20783.itineraryG`,
  `Papers.arxiv_2610_20783.itinerarySwitches`: the closed-form ten-step parametric trajectory and
  switch sequence for $z \in I$, verified in `itinerary_mem_working`, `itinerary_gates_eq`,
  `reducedStep_itinerary`, `reducedStep_iterate_eq_itinerary`, and `reducedStep_iterate_ten`.
* `Papers.arxiv_2610_20783.isPeriodicPt_reducedStep_ten_iff`,
  `Papers.arxiv_2610_20783.minimalPeriod_reducedStep_zStar`,
  `Papers.arxiv_2610_20783.reducedStep_iterate_zStar_mod`: characterization of $z^*$ as the
  unique period-$10$ parameter in $I$ and proof that $(2 / 5, z^*)$ has minimal period $10$.

## Source correspondence

* Fixed-point equation  and initial coordinate $z^*$ — `zStar`, `one_sub_zStar`,
  `zStar_fixed_eq`, `fixed_eq_iff_eq_zStar`, `existsUnique_fixed_eq`.
* Working intervals  and neighborhood separation inequalities —
  `workingIntervalG`, `workingIntervalB`, `paramIntervalI`, `working_chain_lt`,
  `working_endpoint_exclusion`, `working_green_exclusions`, `working_blue_bounds`.
* Binary indicator gates  and reduced update rule  — `gateV`,
  `gateU`, `reducedNextB`, `reducedNextG`, `reducedStep`.
* Parametric ten-step itinerary , strict switch inequalities on $I$, and
  period-$10$ conclusion — `itineraryB`, `itineraryG`, `itinerarySwitches`, `itinerary_add_gt`,
  `itinerary_add_lt`, `itinerary_sub_gt`, `itinerary_sub_lt`, `reducedStep_iterate_ten`,
  `minimalPeriod_reducedStep_zStar`, `reducedStep_iterate_zStar_mod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_20783

/-! ### Fixed-point coordinate $z^*$ -/

/-- The initial left-green opinion $z^* = 34576 / 248589$, which is the unique fixed point of the
affine ten-step return map $z \mapsto 2161 / 15552 + z / 1024$. -/
noncomputable def zStar : ℝ := 34576 / 248589

/-- Definitional unfolding of `zStar`. -/
theorem zStar_def : zStar = 34576 / 248589 := by rfl

/-- The reflected initial right-green opinion $1 - z^*$ equals $214013 / 248589$. -/
theorem one_sub_zStar : 1 - zStar = 214013 / 248589 := by
  rw [zStar_def]
  norm_num

/-- The value `zStar` satisfies the affine fixed-point equation $z = 2161 / 15552 + z / 1024$. -/
theorem zStar_fixed_eq : zStar = 2161 / 15552 + zStar / 1024 := by
  rw [zStar_def]
  norm_num

/-- A real number $z$ satisfies $z = 2161 / 15552 + z / 1024$ if and only if $z = z^*$. -/
@[simp]
theorem fixed_eq_iff_eq_zStar {z : ℝ} : z = 2161 / 15552 + z / 1024 ↔ z = zStar := by
  rw [zStar_def]
  constructor <;> intro h <;> linarith

/-- The affine fixed-point equation $z = 2161 / 15552 + z / 1024$ admits $z^*$ as its unique real
solution. -/
theorem existsUnique_fixed_eq : ∃! z : ℝ, z = 2161 / 15552 + z / 1024 :=
  ⟨zStar, zStar_fixed_eq, fun _ hz => fixed_eq_iff_eq_zStar.mp hz⟩

/-! ### Working intervals and separation bounds -/

/-- The working interval $I_g = [1 / 250, 7 / 50]$ for the left-green coordinate $g$. -/
noncomputable def workingIntervalG : Set ℝ := Set.Icc (1 / 250) (7 / 50)

/-- The working interval $I_b = [1 / 4, 2 / 5]$ for the left-blue coordinate $b$. -/
noncomputable def workingIntervalB : Set ℝ := Set.Icc (1 / 4) (2 / 5)

/-- The compact parameter interval $I = [139 / 1000, 7 / 50]$ on which the ten-step switch sequence
is invariant. -/
noncomputable def paramIntervalI : Set ℝ := Set.Icc (139 / 1000) (7 / 50)

/-- Definitional unfolding of `workingIntervalG`. -/
theorem workingIntervalG_def : workingIntervalG = Set.Icc (1 / 250) (7 / 50) := by rfl

/-- Definitional unfolding of `workingIntervalB`. -/
theorem workingIntervalB_def : workingIntervalB = Set.Icc (1 / 4) (2 / 5) := by rfl

/-- Definitional unfolding of `paramIntervalI`. -/
theorem paramIntervalI_def : paramIntervalI = Set.Icc (139 / 1000) (7 / 50) := by rfl

/-- Membership characterization for `workingIntervalG`. -/
@[simp]
theorem mem_workingIntervalG {g : ℝ} : g ∈ workingIntervalG ↔ 1 / 250 ≤ g ∧ g ≤ 7 / 50 := by
  rfl

/-- Membership characterization for `workingIntervalB`. -/
@[simp]
theorem mem_workingIntervalB {b : ℝ} : b ∈ workingIntervalB ↔ 1 / 4 ≤ b ∧ b ≤ 2 / 5 := by
  rfl

/-- Membership characterization for `paramIntervalI`. -/
@[simp]
theorem mem_paramIntervalI {z : ℝ} : z ∈ paramIntervalI ↔ 139 / 1000 ≤ z ∧ z ≤ 7 / 50 := by
  rfl

/-- The parameter interval $I = [139 / 1000, 7 / 50]$ is contained in the green working interval
$I_g = [1 / 250, 7 / 50]$. -/
theorem paramIntervalI_subset_workingIntervalG : paramIntervalI ⊆ workingIntervalG := by
  intro z hz
  obtain ⟨hz₁, hz₂⟩ := mem_paramIntervalI.mp hz
  exact ⟨by linarith, hz₂⟩

/-- Strict two-sided rational bounds placing `zStar` strictly inside $(139 / 1000, 7 / 50)$. -/
theorem zStar_bounds : (139 / 1000 : ℝ) < zStar ∧ zStar < 7 / 50 := by
  rw [zStar_def]
  norm_num

/-- The fixed point `zStar` belongs to the topological interior of `paramIntervalI`. -/
theorem zStar_mem_interior_paramIntervalI : zStar ∈ interior paramIntervalI := by
  rw [paramIntervalI_def, interior_Icc]
  exact zStar_bounds

/-- The fixed point `zStar` belongs to `paramIntervalI`. -/
theorem zStar_mem_paramIntervalI : zStar ∈ paramIntervalI :=
  interior_subset zStar_mem_interior_paramIntervalI

/-- The fixed point `zStar` belongs to the green working interval `workingIntervalG`. -/
theorem zStar_mem_workingIntervalG : zStar ∈ workingIntervalG :=
  paramIntervalI_subset_workingIntervalG zStar_mem_paramIntervalI

/-- Throughout the working region $I_b \times I_g$, the six symmetric agent positions satisfy the
strict ordering $0 < g < b < 1 - b < 1 - g < 1$. -/
theorem working_chain_lt {b g : ℝ} (hb : b ∈ workingIntervalB) (hg : g ∈ workingIntervalG) :
    0 < g ∧ g < b ∧ b < 1 - b ∧ 1 - b < 1 - g ∧ 1 - g < 1 := by
  obtain ⟨hb₁, hb₂⟩ := mem_workingIntervalB.mp hb
  obtain ⟨hg₁, hg₂⟩ := mem_workingIntervalG.mp hg
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- For $g \in I_g$, the left-green opinion stays strictly beyond the endpoint confidence radius
$1 / 1000$ from $0$. -/
theorem working_endpoint_exclusion {g : ℝ} (hg : g ∈ workingIntervalG) :
    (1 / 1000 : ℝ) < g := by
  obtain ⟨hg₁, _⟩ := mem_workingIntervalG.mp hg
  linarith

/-- For $(b, g) \in I_b \times I_g$, the distances from the left-green agent at $g$ to the right
three agents $1 - b$, $1 - g$, and $1$ all strictly exceed the green confidence radius $1 / 4$. -/
theorem working_green_exclusions {b g : ℝ} (hb : b ∈ workingIntervalB)
    (hg : g ∈ workingIntervalG) :
    (46 / 100 : ℝ) ≤ 1 - b - g ∧ (72 / 100 : ℝ) ≤ 1 - 2 * g ∧
      (1 / 4 : ℝ) < 1 - b - g ∧ (1 / 4 : ℝ) < 1 - 2 * g ∧ (1 / 4 : ℝ) < 1 - g := by
  obtain ⟨hb₁, hb₂⟩ := mem_workingIntervalB.mp hb
  obtain ⟨hg₁, hg₂⟩ := mem_workingIntervalG.mp hg
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- For $(b, g) \in I_b \times I_g$, the distances from the left-blue agent at $b$ to $0$, $g$, and
$1 - b$ are at most $59 / 100$, while the distance $1 - b$ to the right endpoint $1$ strictly
exceeds $59 / 100$. -/
theorem working_blue_bounds {b g : ℝ} (hb : b ∈ workingIntervalB) (hg : g ∈ workingIntervalG) :
    b ≤ 59 / 100 ∧ b - g ≤ 59 / 100 ∧ 1 - 2 * b ≤ 59 / 100 ∧ (59 / 100 : ℝ) < 1 - b := by
  obtain ⟨hb₁, hb₂⟩ := mem_workingIntervalB.mp hb
  obtain ⟨hg₁, _⟩ := mem_workingIntervalG.mp hg
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Binary indicator gates and reduced two-dimensional update map -/

/-- Binary indicator $v \in \{0, 1\}$ testing whether the left-blue agent at $b$ observes the
right-green agent at $1 - g$, which on $I_b \times I_g$ is equivalent to $41 / 100 \le b + g$. -/
noncomputable def gateV (b g : ℝ) : ℕ := by
  classical exact if 41 / 100 ≤ b + g then 1 else 0

/-- Binary indicator $u \in \{0, 1\}$ testing whether the left-green agent at $g$ observes the
left-blue agent at $b$, which on $I_b \times I_g$ is equivalent to $b - g \le 1 / 4$. -/
noncomputable def gateU (b g : ℝ) : ℕ := by
  classical exact if b - g ≤ 1 / 4 then 1 else 0

/-- Conditional formula for `gateV`. -/
theorem gateV_def (b g : ℝ) : gateV b g = if 41 / 100 ≤ b + g then 1 else 0 := by
  unfold gateV
  split_ifs <;> rfl

/-- Conditional formula for `gateU`. -/
theorem gateU_def (b g : ℝ) : gateU b g = if b - g ≤ 1 / 4 then 1 else 0 := by
  unfold gateU
  split_ifs <;> rfl

/-- The gate `gateV b g` equals $1$ if and only if $41 / 100 \le b + g$. -/
@[simp]
theorem gateV_eq_one_iff {b g : ℝ} : gateV b g = 1 ↔ 41 / 100 ≤ b + g := by
  simp [gateV_def]

/-- The gate `gateV b g` equals $0$ if and only if $b + g < 41 / 100$. -/
@[simp]
theorem gateV_eq_zero_iff {b g : ℝ} : gateV b g = 0 ↔ b + g < 41 / 100 := by
  simp [gateV_def]

/-- The gate `gateU b g` equals $1$ if and only if $b - g \le 1 / 4$. -/
@[simp]
theorem gateU_eq_one_iff {b g : ℝ} : gateU b g = 1 ↔ b - g ≤ 1 / 4 := by
  simp [gateU_def]

/-- The gate `gateU b g` equals $0$ if and only if $1 / 4 < b - g$. -/
@[simp]
theorem gateU_eq_zero_iff {b g : ℝ} : gateU b g = 0 ↔ 1 / 4 < b - g := by
  rw [gateU_def]
  split_ifs with h
  · exact ⟨fun h1 => absurd h1 (by decide), fun hlt => absurd hlt (not_lt_of_ge h)⟩
  · exact ⟨fun _ => lt_of_not_ge h, fun _ => rfl⟩

/-- Next left-blue opinion under the reduced dynamics: $2 / 5$ when `gateV b g = 1`, and
$(1 + g) / 4$ otherwise. -/
noncomputable def reducedNextB (b g : ℝ) : ℝ :=
  if gateV b g = 1 then 2 / 5 else (1 + g) / 4

/-- Next left-green opinion under the reduced dynamics: $(b + g) / 3$ when `gateU b g = 1`, and
$g / 2$ otherwise. -/
noncomputable def reducedNextG (b g : ℝ) : ℝ :=
  if gateU b g = 1 then (b + g) / 3 else g / 2

/-- One step of the reduced two-dimensional dynamics on $(b, g) \in \mathbb{R}^2$. -/
noncomputable def reducedStep (p : ℝ × ℝ) : ℝ × ℝ :=
  (reducedNextB p.1 p.2, reducedNextG p.1 p.2)

/-- Definitional unfolding of `reducedNextB`. -/
theorem reducedNextB_def (b g : ℝ) :
    reducedNextB b g = if gateV b g = 1 then 2 / 5 else (1 + g) / 4 := by rfl

/-- Definitional unfolding of `reducedNextG`. -/
theorem reducedNextG_def (b g : ℝ) :
    reducedNextG b g = if gateU b g = 1 then (b + g) / 3 else g / 2 := by rfl

/-- Definitional unfolding of `reducedStep`. -/
theorem reducedStep_def (p : ℝ × ℝ) :
    reducedStep p = (reducedNextB p.1 p.2, reducedNextG p.1 p.2) := by rfl

/-- First coordinate of `reducedStep p`. -/
@[simp]
theorem reducedStep_fst (p : ℝ × ℝ) : (reducedStep p).1 = reducedNextB p.1 p.2 := by rfl

/-- Second coordinate of `reducedStep p`. -/
@[simp]
theorem reducedStep_snd (p : ℝ × ℝ) : (reducedStep p).2 = reducedNextG p.1 p.2 := by rfl

/-- Evaluation of `reducedStep` on an explicit pair `(b, g)`. -/
theorem reducedStep_mk (b g : ℝ) :
    reducedStep (b, g) = (reducedNextB b g, reducedNextG b g) := by rfl

/-- When $41 / 100 \le b + g$, the updated left-blue coordinate resets to $2 / 5$. -/
theorem reducedNextB_of_le {b g : ℝ} (h : 41 / 100 ≤ b + g) : reducedNextB b g = 2 / 5 := by
  rw [reducedNextB_def]
  split_ifs with hv
  · rfl
  · exact absurd (gateV_eq_one_iff.mpr h) hv

/-- When $b + g < 41 / 100$, the updated left-blue coordinate equals $(1 + g) / 4$. -/
theorem reducedNextB_of_lt {b g : ℝ} (h : b + g < 41 / 100) :
    reducedNextB b g = (1 + g) / 4 := by
  rw [reducedNextB_def]
  split_ifs with hv
  · exact absurd (gateV_eq_one_iff.mp hv) (not_le_of_gt h)
  · rfl

/-- When $b - g \le 1 / 4$, the updated left-green coordinate equals $(b + g) / 3$. -/
theorem reducedNextG_of_le {b g : ℝ} (h : b - g ≤ 1 / 4) :
    reducedNextG b g = (b + g) / 3 := by
  rw [reducedNextG_def]
  split_ifs with hu
  · rfl
  · exact absurd (gateU_eq_one_iff.mpr h) hu

/-- When $1 / 4 < b - g$, the updated left-green coordinate equals $g / 2$. -/
theorem reducedNextG_of_lt {b g : ℝ} (h : 1 / 4 < b - g) : reducedNextG b g = g / 2 := by
  rw [reducedNextG_def]
  split_ifs with hu
  · exact absurd (gateU_eq_one_iff.mp hu) (not_le_of_gt h)
  · rfl

/-! ### Parametric ten-step itinerary -/

/-- Parametric left-blue trajectory $b(t)$ over steps $t = 0, \dots, 10$ starting from
$(2 / 5, z)$. -/
noncomputable def itineraryB (z : ℝ) : ℕ → ℝ
  | 0 | 1 | 2 | 3 | 4 => 2 / 5
  | 5 => 1 / 4 + z / 64
  | 6 => 1 / 4 + z / 128
  | 7 => 13 / 48 + z / 256
  | 8 => 5 / 18 + z / 512
  | 9 => 487 / 1728 + z / 1024
  | _ => 2 / 5

/-- Parametric left-green trajectory $g(t)$ over steps $t = 0, \dots, 10$ starting from
$(2 / 5, z)$. -/
noncomputable def itineraryG (z : ℝ) : ℕ → ℝ
  | 0 => z
  | 1 => z / 2
  | 2 => z / 4
  | 3 => z / 8
  | 4 => z / 16
  | 5 => z / 32
  | 6 => 1 / 12 + z / 64
  | 7 => 1 / 9 + z / 128
  | 8 => 55 / 432 + z / 256
  | 9 => 175 / 1296 + z / 512
  | _ => 2161 / 15552 + z / 1024

/-- Switch pair sequence $(v(t), u(t))$ governing steps $t = 0, \dots, 9$ of the parametric
itinerary. -/
def itinerarySwitches : ℕ → ℕ × ℕ
  | 0 | 1 | 2 | 3 => (1, 0)
  | 4 => (0, 0)
  | 5 | 6 | 7 | 8 => (0, 1)
  | _ => (1, 1)

/-- Value of `itineraryB z` at step $0$. -/
@[simp] theorem itineraryB_zero (z : ℝ) : itineraryB z 0 = 2 / 5 := by rfl

/-- Value of `itineraryB z` at step $1$. -/
@[simp] theorem itineraryB_one (z : ℝ) : itineraryB z 1 = 2 / 5 := by rfl

/-- Value of `itineraryB z` at step $2$. -/
@[simp] theorem itineraryB_two (z : ℝ) : itineraryB z 2 = 2 / 5 := by rfl

/-- Value of `itineraryB z` at step $3$. -/
@[simp] theorem itineraryB_three (z : ℝ) : itineraryB z 3 = 2 / 5 := by rfl

/-- Value of `itineraryB z` at step $4$. -/
@[simp] theorem itineraryB_four (z : ℝ) : itineraryB z 4 = 2 / 5 := by rfl

/-- Value of `itineraryB z` at step $5$. -/
@[simp] theorem itineraryB_five (z : ℝ) : itineraryB z 5 = 1 / 4 + z / 64 := by rfl

/-- Value of `itineraryB z` at step $6$. -/
@[simp] theorem itineraryB_six (z : ℝ) : itineraryB z 6 = 1 / 4 + z / 128 := by rfl

/-- Value of `itineraryB z` at step $7$. -/
@[simp] theorem itineraryB_seven (z : ℝ) : itineraryB z 7 = 13 / 48 + z / 256 := by rfl

/-- Value of `itineraryB z` at step $8$. -/
@[simp] theorem itineraryB_eight (z : ℝ) : itineraryB z 8 = 5 / 18 + z / 512 := by rfl

/-- Value of `itineraryB z` at step $9$. -/
@[simp] theorem itineraryB_nine (z : ℝ) : itineraryB z 9 = 487 / 1728 + z / 1024 := by rfl

/-- Value of `itineraryB z` at step $10$. -/
@[simp] theorem itineraryB_ten (z : ℝ) : itineraryB z 10 = 2 / 5 := by rfl

/-- Value of `itineraryG z` at step $0$. -/
@[simp] theorem itineraryG_zero (z : ℝ) : itineraryG z 0 = z := by rfl

/-- Value of `itineraryG z` at step $1$. -/
@[simp] theorem itineraryG_one (z : ℝ) : itineraryG z 1 = z / 2 := by rfl

/-- Value of `itineraryG z` at step $2$. -/
@[simp] theorem itineraryG_two (z : ℝ) : itineraryG z 2 = z / 4 := by rfl

/-- Value of `itineraryG z` at step $3$. -/
@[simp] theorem itineraryG_three (z : ℝ) : itineraryG z 3 = z / 8 := by rfl

/-- Value of `itineraryG z` at step $4$. -/
@[simp] theorem itineraryG_four (z : ℝ) : itineraryG z 4 = z / 16 := by rfl

/-- Value of `itineraryG z` at step $5$. -/
@[simp] theorem itineraryG_five (z : ℝ) : itineraryG z 5 = z / 32 := by rfl

/-- Value of `itineraryG z` at step $6$. -/
@[simp] theorem itineraryG_six (z : ℝ) : itineraryG z 6 = 1 / 12 + z / 64 := by rfl

/-- Value of `itineraryG z` at step $7$. -/
@[simp] theorem itineraryG_seven (z : ℝ) : itineraryG z 7 = 1 / 9 + z / 128 := by rfl

/-- Value of `itineraryG z` at step $8$. -/
@[simp] theorem itineraryG_eight (z : ℝ) : itineraryG z 8 = 55 / 432 + z / 256 := by rfl

/-- Value of `itineraryG z` at step $9$. -/
@[simp] theorem itineraryG_nine (z : ℝ) : itineraryG z 9 = 175 / 1296 + z / 512 := by rfl

/-- Value of `itineraryG z` at step $10$. -/
@[simp] theorem itineraryG_ten (z : ℝ) : itineraryG z 10 = 2161 / 15552 + z / 1024 := by rfl

/-- Value of `itinerarySwitches` at step $0$. -/
@[simp] theorem itinerarySwitches_zero : itinerarySwitches 0 = (1, 0) := by rfl

/-- Value of `itinerarySwitches` at step $1$. -/
@[simp] theorem itinerarySwitches_one : itinerarySwitches 1 = (1, 0) := by rfl

/-- Value of `itinerarySwitches` at step $2$. -/
@[simp] theorem itinerarySwitches_two : itinerarySwitches 2 = (1, 0) := by rfl

/-- Value of `itinerarySwitches` at step $3$. -/
@[simp] theorem itinerarySwitches_three : itinerarySwitches 3 = (1, 0) := by rfl

/-- Value of `itinerarySwitches` at step $4$. -/
@[simp] theorem itinerarySwitches_four : itinerarySwitches 4 = (0, 0) := by rfl

/-- Value of `itinerarySwitches` at step $5$. -/
@[simp] theorem itinerarySwitches_five : itinerarySwitches 5 = (0, 1) := by rfl

/-- Value of `itinerarySwitches` at step $6$. -/
@[simp] theorem itinerarySwitches_six : itinerarySwitches 6 = (0, 1) := by rfl

/-- Value of `itinerarySwitches` at step $7$. -/
@[simp] theorem itinerarySwitches_seven : itinerarySwitches 7 = (0, 1) := by rfl

/-- Value of `itinerarySwitches` at step $8$. -/
@[simp] theorem itinerarySwitches_eight : itinerarySwitches 8 = (0, 1) := by rfl

/-- Value of `itinerarySwitches` at step $9$. -/
@[simp] theorem itinerarySwitches_nine : itinerarySwitches 9 = (1, 1) := by rfl

/-- For every parameter $z \in I$ and every step $0 \le t \le 10$, the itinerary pair
`(itineraryB z t, itineraryG z t)` remains inside `workingIntervalB × workingIntervalG`. -/
theorem itinerary_mem_working {z : ℝ} (hz : z ∈ paramIntervalI) {t : ℕ} (ht : t ≤ 10) :
    itineraryB z t ∈ workingIntervalB ∧ itineraryG z t ∈ workingIntervalG := by
  obtain ⟨hz₁, hz₂⟩ := mem_paramIntervalI.mp hz
  rw [mem_workingIntervalB, mem_workingIntervalG]
  interval_cases t <;> simp only [itineraryB, itineraryG] <;>
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- For $z \in I$ and $t \in \{0, 1, 2, 3, 9\}$, the sum $b(t) + g(t)$ strictly exceeds the upper
gate threshold $41 / 100$. -/
theorem itinerary_add_gt {z : ℝ} (hz : z ∈ paramIntervalI) {t : ℕ}
    (ht : t ∈ ({0, 1, 2, 3, 9} : Finset ℕ)) :
    (41 / 100 : ℝ) < itineraryB z t + itineraryG z t := by
  obtain ⟨hz₁, hz₂⟩ := mem_paramIntervalI.mp hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp only [itineraryB, itineraryG] <;> linarith

/-- For $z \in I$ and $t \in \{4, 5, 6, 7, 8\}$, the sum $b(t) + g(t)$ lies strictly below the
gate threshold $41 / 100$. -/
theorem itinerary_add_lt {z : ℝ} (hz : z ∈ paramIntervalI) {t : ℕ}
    (ht : t ∈ ({4, 5, 6, 7, 8} : Finset ℕ)) :
    itineraryB z t + itineraryG z t < 41 / 100 := by
  obtain ⟨hz₁, hz₂⟩ := mem_paramIntervalI.mp hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp only [itineraryB, itineraryG] <;> linarith

/-- For $z \in I$ and $t \in \{0, 1, 2, 3, 4\}$, the difference $b(t) - g(t)$ strictly exceeds the
green confidence radius $1 / 4$. -/
theorem itinerary_sub_gt {z : ℝ} (hz : z ∈ paramIntervalI) {t : ℕ}
    (ht : t ∈ ({0, 1, 2, 3, 4} : Finset ℕ)) :
    (1 / 4 : ℝ) < itineraryB z t - itineraryG z t := by
  obtain ⟨hz₁, hz₂⟩ := mem_paramIntervalI.mp hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp only [itineraryB, itineraryG] <;> linarith

/-- For $z \in I$ and $t \in \{5, 6, 7, 8, 9\}$, the difference $b(t) - g(t)$ lies strictly below
the green confidence radius $1 / 4$. -/
theorem itinerary_sub_lt {z : ℝ} (hz : z ∈ paramIntervalI) {t : ℕ}
    (ht : t ∈ ({5, 6, 7, 8, 9} : Finset ℕ)) :
    itineraryB z t - itineraryG z t < 1 / 4 := by
  obtain ⟨hz₁, hz₂⟩ := mem_paramIntervalI.mp hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp only [itineraryB, itineraryG] <;> linarith

/-- Throughout $z \in I$ and $0 \le t < 10$, the binary indicators `(gateV, gateU)` evaluated along
the parametric itinerary agree with `itinerarySwitches t`. -/
theorem itinerary_gates_eq {z : ℝ} (hz : z ∈ paramIntervalI) {t : ℕ} (ht : t < 10) :
    (gateV (itineraryB z t) (itineraryG z t), gateU (itineraryB z t) (itineraryG z t)) =
      itinerarySwitches t := by
  interval_cases t
  · exact Prod.ext (gateV_eq_one_iff.mpr (itinerary_add_gt hz (by decide)).le)
      (gateU_eq_zero_iff.mpr (itinerary_sub_gt hz (by decide)))
  · exact Prod.ext (gateV_eq_one_iff.mpr (itinerary_add_gt hz (by decide)).le)
      (gateU_eq_zero_iff.mpr (itinerary_sub_gt hz (by decide)))
  · exact Prod.ext (gateV_eq_one_iff.mpr (itinerary_add_gt hz (by decide)).le)
      (gateU_eq_zero_iff.mpr (itinerary_sub_gt hz (by decide)))
  · exact Prod.ext (gateV_eq_one_iff.mpr (itinerary_add_gt hz (by decide)).le)
      (gateU_eq_zero_iff.mpr (itinerary_sub_gt hz (by decide)))
  · exact Prod.ext (gateV_eq_zero_iff.mpr (itinerary_add_lt hz (by decide)))
      (gateU_eq_zero_iff.mpr (itinerary_sub_gt hz (by decide)))
  · exact Prod.ext (gateV_eq_zero_iff.mpr (itinerary_add_lt hz (by decide)))
      (gateU_eq_one_iff.mpr (itinerary_sub_lt hz (by decide)).le)
  · exact Prod.ext (gateV_eq_zero_iff.mpr (itinerary_add_lt hz (by decide)))
      (gateU_eq_one_iff.mpr (itinerary_sub_lt hz (by decide)).le)
  · exact Prod.ext (gateV_eq_zero_iff.mpr (itinerary_add_lt hz (by decide)))
      (gateU_eq_one_iff.mpr (itinerary_sub_lt hz (by decide)).le)
  · exact Prod.ext (gateV_eq_zero_iff.mpr (itinerary_add_lt hz (by decide)))
      (gateU_eq_one_iff.mpr (itinerary_sub_lt hz (by decide)).le)
  · exact Prod.ext (gateV_eq_one_iff.mpr (itinerary_add_gt hz (by decide)).le)
      (gateU_eq_one_iff.mpr (itinerary_sub_lt hz (by decide)).le)

/-- One application of `reducedStep` advances `(itineraryB z t, itineraryG z t)` to
`(itineraryB z (t + 1), itineraryG z (t + 1))` for all $z \in I$ and $0 \le t < 10$. -/
theorem reducedStep_itinerary {z : ℝ} (hz : z ∈ paramIntervalI) {t : ℕ} (ht : t < 10) :
    reducedStep (itineraryB z t, itineraryG z t) =
      (itineraryB z (t + 1), itineraryG z (t + 1)) := by
  obtain ⟨hv, hu⟩ := Prod.mk.inj (itinerary_gates_eq hz ht)
  rw [reducedStep_mk, reducedNextB_def, reducedNextG_def, hv, hu]
  interval_cases t <;>
    simp only [Nat.reduceAdd, Nat.reduceEqDiff, itineraryB, itineraryG, ↓reduceIte] <;>
    exact Prod.ext (by ring) (by ring)

/-- For every $z \in I$ and $0 \le t \le 10$, the $t$-th iterate of `reducedStep` starting from
`(2 / 5, z)` equals `(itineraryB z t, itineraryG z t)`. -/
theorem reducedStep_iterate_eq_itinerary {z : ℝ} (hz : z ∈ paramIntervalI) {t : ℕ}
    (ht : t ≤ 10) :
    reducedStep^[t] (2 / 5, z) = (itineraryB z t, itineraryG z t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le ht),
      reducedStep_itinerary hz (Nat.lt_of_succ_le ht)]

/-- Ten steps of `reducedStep` map `(2 / 5, z)` to `(2 / 5, 2161 / 15552 + z / 1024)` uniformly
for all $z \in I$. -/
theorem reducedStep_iterate_ten {z : ℝ} (hz : z ∈ paramIntervalI) :
    reducedStep^[10] (2 / 5, z) = (2 / 5, 2161 / 15552 + z / 1024) :=
  reducedStep_iterate_eq_itinerary hz (le_refl 10)

/-! ### Period-$10$ orbit at $z = z^*$ -/

/-- For $z \in I$, the initial pair `(2 / 5, z)` is a period-$10$ point of `reducedStep` if and
only if $z = z^*$. -/
theorem isPeriodicPt_reducedStep_ten_iff {z : ℝ} (hz : z ∈ paramIntervalI) :
    Function.IsPeriodicPt reducedStep 10 (2 / 5, z) ↔ z = zStar := by
  rw [Function.IsPeriodicPt, Function.IsFixedPt, reducedStep_iterate_ten hz, Prod.mk.injEq]
  simp only [true_and]
  exact ⟨fun h => fixed_eq_iff_eq_zStar.mp h.symm, fun h => (fixed_eq_iff_eq_zStar.mpr h).symm⟩

/-- The state `(2 / 5, zStar)` is a periodic point of `reducedStep` of period $10$. -/
theorem isPeriodicPt_reducedStep_ten_zStar :
    Function.IsPeriodicPt reducedStep 10 (2 / 5, zStar) :=
  (isPeriodicPt_reducedStep_ten_iff zStar_mem_paramIntervalI).mpr rfl

/-- No positive iterate $0 < t < 10$ of `reducedStep` returns `(2 / 5, zStar)` to itself. -/
theorem reducedStep_iterate_ne_zStar {t : ℕ} (ht0 : 0 < t) (ht10 : t < 10) :
    reducedStep^[t] (2 / 5, zStar) ≠ (2 / 5, zStar) := by
  rw [reducedStep_iterate_eq_itinerary zStar_mem_paramIntervalI ht10.le, ne_eq, Prod.mk.injEq,
    not_and_or]
  interval_cases t <;> simp only [itineraryB, itineraryG] <;> rw [zStar_def] <;> norm_num

/-- The minimal period of `(2 / 5, zStar)` under `reducedStep` is $10$. -/
theorem minimalPeriod_reducedStep_zStar :
    Function.minimalPeriod reducedStep (2 / 5, zStar) = 10 := by
  have hpos : 0 < Function.minimalPeriod reducedStep (2 / 5, zStar) :=
    isPeriodicPt_reducedStep_ten_zStar.minimalPeriod_pos (by decide)
  have hle : Function.minimalPeriod reducedStep (2 / 5, zStar) ≤ 10 :=
    isPeriodicPt_reducedStep_ten_zStar.minimalPeriod_le (by decide)
  rcases hle.lt_or_eq with hlt | heq
  · exact False.elim (reducedStep_iterate_ne_zStar hpos hlt
      (Function.iterate_minimalPeriod (f := reducedStep) (x := (2 / 5, zStar))))
  · exact heq

/-- Every iterate `reducedStep^[t] (2 / 5, zStar)` is given by evaluating the ten-step itinerary
at `zStar` modulo $10$. -/
theorem reducedStep_iterate_zStar_mod (t : ℕ) :
    reducedStep^[t] (2 / 5, zStar) = (itineraryB zStar (t % 10), itineraryG zStar (t % 10)) := by
  rw [← isPeriodicPt_reducedStep_ten_zStar.iterate_mod_apply t]
  exact reducedStep_iterate_eq_itinerary zStar_mem_paramIntervalI
    (Nat.le_of_lt (Nat.mod_lt t (by decide)))

/-- Every iterate `reducedStep^[t] (2 / 5, zStar)` stays in the working region
`workingIntervalB × workingIntervalG` for all $t \in \mathbb{N}$. -/
theorem reducedStep_iterate_zStar_mem_working (t : ℕ) :
    (reducedStep^[t] (2 / 5, zStar)).1 ∈ workingIntervalB ∧
      (reducedStep^[t] (2 / 5, zStar)).2 ∈ workingIntervalG := by
  rw [reducedStep_iterate_zStar_mod t]
  exact itinerary_mem_working zStar_mem_paramIntervalI
    (Nat.le_of_lt (Nat.mod_lt t (by decide)))

end Papers.arxiv_2610_20783
