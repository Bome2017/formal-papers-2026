module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Positive Lower Density for
   Hofstadter's $ab-1$ Problem", arXiv:2608.07910v1, https://arxiv.org/abs/2608.07910v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases

/-!
# Stationary Drift Vectors, Convex Hull Interior, and Deterministic Feedback

This module formalizes the exact rational stationary distributions on the $19$ coding intervals,
the four stationary mean drift vectors in $\mathbb{Q}^3$ and $\mathbb{R}^3$, the proof that the
origin lies in the interior of their convex hull, and the deterministic feedback rule
$\alpha(h)$ for Samuel Korsky's proof of positive lower density for Hofstadter's $ab - 1$ problem
(`arXiv:2608.07910`).

## Main declarations

* `Papers.«arxiv-2608.07910».stationaryNum`, `Papers.«arxiv-2608.07910».stationaryDen`,
  `Papers.«arxiv-2608.07910».stationaryRat`, `Papers.«arxiv-2608.07910».stationaryRat_pos`,
  `Papers.«arxiv-2608.07910».stationaryRat_nonneg`,
  `Papers.«arxiv-2608.07910».sum_stationaryRat`: exact rational stationary probability
  distributions $\pi_{\alpha_0}, \ldots, \pi_{\alpha_3}$ on the $19$ interval states.
* `Papers.«arxiv-2608.07910».driftRat`, `Papers.«arxiv-2608.07910».driftVec`,
  `Papers.«arxiv-2608.07910».intToEuclidean3`,
  `Papers.«arxiv-2608.07910».one_le_norm_intToEuclidean3_of_ne_zero`,
  `Papers.«arxiv-2608.07910».driftDelta`, `Papers.«arxiv-2608.07910».driftDelta_pos`: exact
  stationary drift vectors $d_{\alpha_0}, \ldots, d_{\alpha_3}$ in $\mathbb{Q}^3$ and
  $\mathbb{R}^3$, embedding of $\mathbb{Z}^3$ into Euclidean $3$-space, and the uniform negative
  directional drift constant $\delta = 1 / 2000$.
* `Papers.«arxiv-2608.07910».ball_subset_convexHull_driftVec`,
  `Papers.«arxiv-2608.07910».zero_mem_interior_convexHull_driftVec`,
  `Papers.«arxiv-2608.07910».exists_inner_driftVec_le_neg_driftDelta`: inclusion of the open
  Euclidean ball of radius $1 / 2000$ inside $\mathrm{conv}\{d_{\alpha_0}, d_{\alpha_1},
  d_{\alpha_2}, d_{\alpha_3}\}$, the origin lying in the interior of that convex hull, and
  existence of an assignment with directional drift at most $-\delta$ along every unit vector.
* `Papers.«arxiv-2608.07910».driftScoreRat`, `Papers.«arxiv-2608.07910».chooseAssignment`,
  `Papers.«arxiv-2608.07910».inner_intToEuclidean3_driftVec`,
  `Papers.«arxiv-2608.07910».inner_chooseAssignment_le`,
  `Papers.«arxiv-2608.07910».inner_unit_chooseAssignment_le`,
  `Papers.«arxiv-2608.07910».inner_unit_chooseAssignment_le_neg_driftDelta`,
  `Papers.«arxiv-2608.07910».inner_chooseAssignment_le_neg_driftDelta_mul_norm`: computable
  deterministic feedback selection $\alpha(h)$ minimizing $\langle h, d_\alpha \rangle$ with
  smallest-index tie-breaking and its uniform negative drift bounds.

## Source correspondence

* Section 2 (stationary distributions $\pi_\alpha$, stationary mean drift vectors $d_{\alpha_0},
  \ldots, d_{\alpha_3}$, and origin in the interior of $\mathrm{conv}\{d_{\alpha_0},
  d_{\alpha_1}, d_{\alpha_2}, d_{\alpha_3}\}$): `stationaryNum`, `stationaryDen`,
  `stationaryRat`, `driftRat`, `driftVec`, `zero_mem_interior_convexHull_driftVec`.
* Section 3, proof of `\label{lem:recurrence}` (uniform negative directional drift $\delta$ and
  deterministic feedback policy $\alpha(h)$): `driftDelta`,
  `exists_inner_driftVec_le_neg_driftDelta`, `chooseAssignment`,
  `inner_unit_chooseAssignment_le_neg_driftDelta`,
  `inner_chooseAssignment_le_neg_driftDelta_mul_norm`.
-/

@[expose] public section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2608_07910

/-! ### 1. Exact rational stationary distributions and drift vectors -/

/-- Exact numerators of the rational stationary distributions on the $19$ interval states for the
four multiplier assignments. -/
def stationaryNum (α : Fin 4) : Fin 19 → ℕ :=
  match α with
  | 0 => ![7350, 11550, 34020, 66150, 189000, 145125, 264600, 211680, 52920, 151200,
      202000, 707000, 320040, 490644, 303450, 202300, 586670, 441294, 1260840]
  | 1 => ![126000, 198000, 583200, 1008045, 2880000, 2160000, 3910725, 3124980, 781245,
      2232000, 2976000, 10380000, 4703400, 7211349, 4461450, 2974000, 8572400, 6450654,
      18426840]
  | 2 => ![48510, 76230, 224532, 87318, 239400, 201825, 352800, 282240, 70560, 191520,
      258000, 903000, 418824, 628236, 391650, 237580, 688982, 498918, 1143240]
  | 3 => ![877590, 1379070, 4061988, 2296350, 6561000, 5323725, 3483900, 2787120, 696780,
      1990800, 2702160, 9457560, 4481568, 6841800, 2487450, 1658300, 4809070, 3668238,
      10480680]

/-- Definitional equality for `stationaryNum`. -/
lemma stationaryNum_def (α : Fin 4) :
    stationaryNum α =
      match α with
      | 0 => ![7350, 11550, 34020, 66150, 189000, 145125, 264600, 211680, 52920, 151200,
          202000, 707000, 320040, 490644, 303450, 202300, 586670, 441294, 1260840]
      | 1 => ![126000, 198000, 583200, 1008045, 2880000, 2160000, 3910725, 3124980, 781245,
          2232000, 2976000, 10380000, 4703400, 7211349, 4461450, 2974000, 8572400, 6450654,
          18426840]
      | 2 => ![48510, 76230, 224532, 87318, 239400, 201825, 352800, 282240, 70560, 191520,
          258000, 903000, 418824, 628236, 391650, 237580, 688982, 498918, 1143240]
      | 3 => ![877590, 1379070, 4061988, 2296350, 6561000, 5323725, 3483900, 2787120, 696780,
          1990800, 2702160, 9457560, 4481568, 6841800, 2487450, 1658300, 4809070, 3668238,
          10480680] :=
  rfl

/-- Evaluation of `stationaryNum` at an assignment `α` and interval state `i`. -/
@[simp, grind =]
lemma stationaryNum_apply (α : Fin 4) (i : Fin 19) :
    stationaryNum α i =
      (match α with
      | 0 => ![7350, 11550, 34020, 66150, 189000, 145125, 264600, 211680, 52920, 151200,
          202000, 707000, 320040, 490644, 303450, 202300, 586670, 441294, 1260840]
      | 1 => ![126000, 198000, 583200, 1008045, 2880000, 2160000, 3910725, 3124980, 781245,
          2232000, 2976000, 10380000, 4703400, 7211349, 4461450, 2974000, 8572400, 6450654,
          18426840]
      | 2 => ![48510, 76230, 224532, 87318, 239400, 201825, 352800, 282240, 70560, 191520,
          258000, 903000, 418824, 628236, 391650, 237580, 688982, 498918, 1143240]
      | 3 => ![877590, 1379070, 4061988, 2296350, 6561000, 5323725, 3483900, 2787120, 696780,
          1990800, 2702160, 9457560, 4481568, 6841800, 2487450, 1658300, 4809070, 3668238,
          10480680]) i :=
  rfl

/-- Exact common denominators of the rational stationary distributions for the four multiplier
assignments. -/
def stationaryDen (α : Fin 4) : ℕ :=
  match α with
  | 0 => 5647833
  | 1 => 83160288
  | 2 => 6943365
  | 3 => 76045149

/-- Definitional equality for `stationaryDen`. -/
lemma stationaryDen_def :
    stationaryDen = fun α : Fin 4 ↦
      match α with
      | 0 => 5647833
      | 1 => 83160288
      | 2 => 6943365
      | 3 => 76045149 :=
  rfl

/-- Evaluation of `stationaryDen` at an assignment `α`. -/
@[simp, grind =]
lemma stationaryDen_apply (α : Fin 4) :
    stationaryDen α =
      match α with
      | 0 => 5647833
      | 1 => 83160288
      | 2 => 6943365
      | 3 => 76045149 :=
  rfl

/-- Exact rational stationary probability vectors $\pi_{\alpha_0}, \pi_{\alpha_1}, \pi_{\alpha_2},
\pi_{\alpha_3}$ on the $19$ interval states. -/
def stationaryRat (α : Fin 4) (i : Fin 19) : ℚ :=
  (stationaryNum α i : ℚ) / (stationaryDen α : ℚ)

/-- Definitional equality for `stationaryRat`. -/
lemma stationaryRat_def (α : Fin 4) :
    stationaryRat α = fun i : Fin 19 ↦ (stationaryNum α i : ℚ) / (stationaryDen α : ℚ) :=
  rfl

/-- Evaluation of `stationaryRat` at an assignment `α` and interval state `i`. -/
@[simp, grind =]
lemma stationaryRat_apply (α : Fin 4) (i : Fin 19) :
    stationaryRat α i = (stationaryNum α i : ℚ) / (stationaryDen α : ℚ) :=
  rfl

private lemma stationaryNum_pos : ∀ (α : Fin 4) (i : Fin 19), 0 < stationaryNum α i := by
  decide

private lemma stationaryDen_pos : ∀ α : Fin 4, 0 < stationaryDen α := by
  decide

private lemma sum_stationaryNum_eq_stationaryDen :
    ∀ α : Fin 4, ∑ i : Fin 19, stationaryNum α i = stationaryDen α := by
  decide

/-- Every entry of each of the four stationary distributions `stationaryRat α` is strictly
positive. -/
theorem stationaryRat_pos (α : Fin 4) (i : Fin 19) : 0 < stationaryRat α i := by
  rw [stationaryRat_apply]
  exact div_pos (Nat.cast_pos.mpr (stationaryNum_pos α i)) (Nat.cast_pos.mpr (stationaryDen_pos α))

/-- Every entry of `stationaryRat α` is nonnegative. -/
theorem stationaryRat_nonneg (α : Fin 4) (i : Fin 19) : 0 ≤ stationaryRat α i :=
  (stationaryRat_pos α i).le

/-- Each rational stationary vector `stationaryRat α` sums to $1$ over `Fin 19`. -/
theorem sum_stationaryRat (α : Fin 4) : ∑ i : Fin 19, stationaryRat α i = 1 := by
  simp only [stationaryRat_apply, ← Finset.sum_div]
  have hsum : (∑ i : Fin 19, (stationaryNum α i : ℚ)) = (stationaryDen α : ℚ) := by
    exact_mod_cast sum_stationaryNum_eq_stationaryDen α
  have hden : (stationaryDen α : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (stationaryDen_pos α).ne'
  rw [hsum, div_self hden]

/-- Exact rational stationary mean drift vectors $d_{\alpha_0}, d_{\alpha_1}, d_{\alpha_2},
d_{\alpha_3} \in \mathbb{Q}^3$ of the prime-exponent imbalance map. -/
def driftRat (α : Fin 4) : Fin 3 → ℚ :=
  match α with
  | 0 => ![82502 / 209179, 60472 / 209179, 22315 / 209179]
  | 1 => ![4122816 / 9240032, 3176276 / 9240032, 1187745 / 9240032]
  | 2 => ![-17374 / 154297, 2952 / 154297, -12847 / 154297]
  | 3 => ![-410774 / 938829, -384064 / 938829, -82315 / 938829]

/-- Definitional equality for `driftRat`. -/
lemma driftRat_def (α : Fin 4) :
    driftRat α =
      (match α with
      | 0 => ![82502 / 209179, 60472 / 209179, 22315 / 209179]
      | 1 => ![4122816 / 9240032, 3176276 / 9240032, 1187745 / 9240032]
      | 2 => ![-17374 / 154297, 2952 / 154297, -12847 / 154297]
      | 3 => ![-410774 / 938829, -384064 / 938829, -82315 / 938829] : Fin 3 → ℚ) :=
  rfl

/-- Evaluation of `driftRat` at an assignment `α` and coordinate `c`. -/
@[simp, grind =]
lemma driftRat_apply (α : Fin 4) (c : Fin 3) :
    driftRat α c =
      (match α with
      | 0 => ![82502 / 209179, 60472 / 209179, 22315 / 209179]
      | 1 => ![4122816 / 9240032, 3176276 / 9240032, 1187745 / 9240032]
      | 2 => ![-17374 / 154297, 2952 / 154297, -12847 / 154297]
      | 3 => ![-410774 / 938829, -384064 / 938829, -82315 / 938829] : Fin 3 → ℚ) c :=
  rfl

/-- Stationary mean drift vectors $d_\alpha \in \mathbb{R}^3$ viewed in the Euclidean space
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def driftVec (α : Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun c ↦ (driftRat α c : ℝ))

/-- Definitional equality for `driftVec`. -/
lemma driftVec_def (α : Fin 4) :
    driftVec α = WithLp.toLp 2 (fun c ↦ (driftRat α c : ℝ)) :=
  rfl

/-- Coordinate evaluation of `driftVec`. -/
@[simp, grind =]
lemma driftVec_apply (α : Fin 4) (c : Fin 3) :
    driftVec α c = (driftRat α c : ℝ) :=
  rfl

/-- Canonical embedding of integer imbalance vectors $h \in \mathbb{Z}^3$ into Euclidean $3$-space
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def intToEuclidean3 (h : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun c ↦ (h c : ℝ))

/-- Definitional equality for `intToEuclidean3`. -/
lemma intToEuclidean3_def (h : Fin 3 → ℤ) :
    intToEuclidean3 h = WithLp.toLp 2 (fun c ↦ (h c : ℝ)) :=
  rfl

/-- Coordinate evaluation of `intToEuclidean3`. -/
@[simp, grind =]
lemma intToEuclidean3_apply (h : Fin 3 → ℤ) (c : Fin 3) :
    intToEuclidean3 h c = (h c : ℝ) :=
  rfl

/-- Embedding of the zero vector in $\mathbb{Z}^3$. -/
@[simp]
lemma intToEuclidean3_zero : intToEuclidean3 0 = 0 := by
  ext c
  simp

/-- Additivity of `intToEuclidean3`. -/
@[simp]
lemma intToEuclidean3_add (h₁ h₂ : Fin 3 → ℤ) :
    intToEuclidean3 (h₁ + h₂) = intToEuclidean3 h₁ + intToEuclidean3 h₂ := by
  ext c
  simp

/-- Subtraction compatibility of `intToEuclidean3`. -/
@[simp]
lemma intToEuclidean3_sub (h₁ h₂ : Fin 3 → ℤ) :
    intToEuclidean3 (h₁ - h₂) = intToEuclidean3 h₁ - intToEuclidean3 h₂ := by
  ext c
  simp

/-- Characterization of `intToEuclidean3 h = 0`. -/
@[simp]
lemma intToEuclidean3_eq_zero_iff {h : Fin 3 → ℤ} :
    intToEuclidean3 h = 0 ↔ h = 0 := by
  constructor
  · intro hh
    funext c
    have hc : (h c : ℝ) = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v c) hh
    exact Int.cast_eq_zero.mp hc
  · rintro rfl
    exact intToEuclidean3_zero

/-- Positivity of `‖intToEuclidean3 h‖` iff `h ≠ 0`. -/
lemma norm_intToEuclidean3_pos_iff {h : Fin 3 → ℤ} :
    0 < ‖intToEuclidean3 h‖ ↔ h ≠ 0 := by
  rw [norm_pos_iff, Ne, intToEuclidean3_eq_zero_iff]

/-- Every nonzero integer vector $h \in \mathbb{Z}^3$ has Euclidean norm at least $1$. -/
theorem one_le_norm_intToEuclidean3_of_ne_zero {h : Fin 3 → ℤ} (hh : h ≠ 0) :
    1 ≤ ‖intToEuclidean3 h‖ := by
  have hex : ∃ c : Fin 3, h c ≠ 0 := by
    by_contra! hall
    exact hh (funext hall)
  obtain ⟨c, hc⟩ := hex
  have hc1 : (1 : ℤ) ≤ |h c| := Int.one_le_abs hc
  have hcR : (1 : ℝ) ≤ |(h c : ℝ)| := by exact_mod_cast hc1
  calc (1 : ℝ) ≤ |(h c : ℝ)| := hcR
    _ = ‖intToEuclidean3 h c‖ := by rw [intToEuclidean3_apply, Real.norm_eq_abs]
    _ ≤ ‖intToEuclidean3 h‖ := PiLp.norm_apply_le (intToEuclidean3 h) c

/-! ### 2. Origin in the interior of the convex hull and uniform directional drift -/

/-- The explicit uniform negative directional drift constant $\delta = 1 / 2000$. -/
noncomputable def driftDelta : ℝ := 1 / 2000

/-- Definitional equality for `driftDelta`. -/
lemma driftDelta_def : driftDelta = 1 / 2000 :=
  rfl

/-- `driftDelta` is strictly positive. -/
theorem driftDelta_pos : 0 < driftDelta := by
  rw [driftDelta_def]
  norm_num

/-- Exact rational barycentric weights witnessing that each signed coordinate vertex
$\pm (1 / 1000) e_j \in \mathbb{R}^3$ is a strict convex combination of $d_{\alpha_0}, \ldots,
d_{\alpha_3}$. -/
private def octahedronWeightRat (j : Fin 3) (b : Bool) (α : Fin 4) : ℚ :=
  match j, b, α with
  | 0, true, 0 => 1346695319291143971721 / 9650337988554592000000
  | 0, true, 1 => 211621185430397891 / 769319036077375000
  | 0, true, 2 => 1135699021245146501 / 4650765295688960000
  | 0, true, 3 => 235177932152918421 / 689309856325328000
  | 0, false, 0 => 454088111273777848279 / 9650337988554592000000
  | 0, false, 1 => 275508167616822109 / 769319036077375000
  | 0, false, 2 => 1158068139974673499 / 4650765295688960000
  | 0, false, 3 => 238377430874853579 / 689309856325328000
  | 1, true, 0 => 142158134087158687851 / 2412584497138648000000
  | 1, true, 1 => 66817940304822121 / 192329759019343750
  | 1, true, 2 => 291615715073628231 / 1162691323922240000
  | 1, true, 3 => 118165644441431721 / 344654928162664000
  | 1, false, 0 => 308037723554071767149 / 2412584497138648000000
  | 1, false, 1 => 54964397956982879 / 192329759019343750
  | 1, false, 2 => 281826075231326769 / 1162691323922240000
  | 1, false, 3 => 118612037072454279 / 344654928162664000
  | 2, true, 0 => 225979024959864083 / 9424158191947843750
  | 2, true, 1 => 36892136553937604 / 96164879509671875
  | 2, true, 2 => 8784573666965239 / 36334103872570000
  | 2, true, 3 => 30210294764187297 / 86163732040666000
  | 2, false, 0 => 49043153406438156219 / 301573062142331000000
  | 2, false, 1 => 23999032576964896 / 96164879509671875
  | 2, false, 2 => 36541929120258419 / 145336415490280000
  | 2, false, 3 => 28984125614284203 / 86163732040666000

private lemma octahedronWeightRat_pos :
    ∀ (j : Fin 3) (b : Bool) (α : Fin 4), 0 < octahedronWeightRat j b α := by
  intro j b α
  fin_cases j <;> cases b <;> fin_cases α <;> norm_num [octahedronWeightRat]

private lemma sum_octahedronWeightRat :
    ∀ (j : Fin 3) (b : Bool), ∑ α : Fin 4, octahedronWeightRat j b α = 1 := by
  intro j b
  fin_cases j <;> cases b <;> simp only [Fin.sum_univ_four] <;> norm_num [octahedronWeightRat]

private lemma sum_octahedronWeightRat_mul_driftRat :
    ∀ (j : Fin 3) (b : Bool) (c : Fin 3),
      ∑ α : Fin 4, octahedronWeightRat j b α * driftRat α c =
        if c = j then (if b then 1 / 1000 else -(1 / 1000)) else 0 := by
  intro j b c
  fin_cases j <;> cases b <;> fin_cases c <;> simp only [Fin.sum_univ_four] <;>
    norm_num [octahedronWeightRat, driftRat_apply, Fin.ext_iff]

private lemma signedSingle_mem_convexHull_driftVec (j : Fin 3) (b : Bool) :
    EuclideanSpace.single j (if b then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ)) ∈
      convexHull ℝ (Set.range driftVec) := by
  have hw0 : ∀ α ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ (octahedronWeightRat j b α : ℝ) :=
    fun α _ ↦ Rat.cast_nonneg.mpr (octahedronWeightRat_pos j b α).le
  have hw1 : ∑ α ∈ (Finset.univ : Finset (Fin 4)), (octahedronWeightRat j b α : ℝ) = 1 := by
    exact_mod_cast sum_octahedronWeightRat j b
  have hmem : (∑ α : Fin 4, (octahedronWeightRat j b α : ℝ) • driftVec α) ∈
      convexHull ℝ (Set.range driftVec) :=
    (convex_convexHull ℝ (Set.range driftVec)).sum_mem hw0 hw1
      fun α _ ↦ subset_convexHull ℝ _ ⟨α, rfl⟩
  suffices hEq : ∑ α : Fin 4, (octahedronWeightRat j b α : ℝ) • driftVec α =
      EuclideanSpace.single j (if b then (1 / 1000 : ℝ) else -(1 / 1000 : ℝ)) by
    rwa [← hEq]
  ext c
  have hrat := congrArg (fun q : ℚ ↦ (q : ℝ)) (sum_octahedronWeightRat_mul_driftRat j b c)
  push_cast at hrat
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, driftVec_apply,
    PiLp.single_apply]
  rw [hrat]
  by_cases hcj : c = j
  · subst hcj
    cases b <;> simp
  · simp [hcj]

private lemma mem_convexHull_driftVec_of_l1_le {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ∑ c : Fin 3, |v c| ≤ 1 / 1000) :
    v ∈ convexHull ℝ (Set.range driftVec) := by
  have hzero : (0 : EuclideanSpace ℝ (Fin 3)) ∈ convexHull ℝ (Set.range driftVec) := by
    have hpos : EuclideanSpace.single (0 : Fin 3) (1 / 1000 : ℝ) ∈
        convexHull ℝ (Set.range driftVec) := by
      simpa using signedSingle_mem_convexHull_driftVec 0 true
    have hneg : EuclideanSpace.single (0 : Fin 3) (-(1 / 1000 : ℝ)) ∈
        convexHull ℝ (Set.range driftVec) := by
      simpa using signedSingle_mem_convexHull_driftVec 0 false
    have hmid := (convex_convexHull ℝ (Set.range driftVec)) hpos hneg
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert hmid using 1
    ext c
    simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    split_ifs <;> ring
  by_cases hs : ∑ c : Fin 3, |v c| = 0
  · have hall : ∀ c : Fin 3, v c = 0 := fun c ↦ by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ |v i| := fun i _ ↦ abs_nonneg _
      exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hs c (Finset.mem_univ c))
    have hv0 : v = 0 := by ext c; exact hall c
    rwa [hv0]
  · set S := ∑ c : Fin 3, |v c|
    let u : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun c ↦
      if 0 ≤ v c then EuclideanSpace.single c (1 / 1000 : ℝ)
      else EuclideanSpace.single c (-(1 / 1000 : ℝ))
    have hu_mem : ∀ c : Fin 3, u c ∈ convexHull ℝ (Set.range driftVec) := fun c ↦ by
      dsimp [u]
      split_ifs
      · simpa using signedSingle_mem_convexHull_driftVec c true
      · simpa using signedSingle_mem_convexHull_driftVec c false
    let w : Option (Fin 3) → ℝ
      | none => 1 - 1000 * S
      | some c => 1000 * |v c|
    let z : Option (Fin 3) → EuclideanSpace ℝ (Fin 3)
      | none => 0
      | some c => u c
    have hw0 : ∀ o ∈ (Finset.univ : Finset (Option (Fin 3))), 0 ≤ w o := by
      rintro (_ | c) _
      · dsimp [w]; linarith
      · dsimp [w]; positivity
    have hw1 : ∑ o ∈ (Finset.univ : Finset (Option (Fin 3))), w o = 1 := by
      rw [Fintype.sum_option]
      dsimp [w]
      rw [← Finset.mul_sum]
      change 1 - 1000 * S + 1000 * S = 1
      ring
    have hz_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin 3))),
        z o ∈ convexHull ℝ (Set.range driftVec) := by
      rintro (_ | c) _
      · exact hzero
      · exact hu_mem c
    have hcomb := (convex_convexHull ℝ (Set.range driftVec)).sum_mem hw0 hw1 hz_mem
    suffices hEq : ∑ o : Option (Fin 3), w o • z o = v by
      rwa [← hEq]
    rw [Fintype.sum_option]
    dsimp [w, z]
    rw [smul_zero, zero_add]
    ext c
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single c]
    · dsimp [u]
      split_ifs with hvc
      · simp [abs_of_nonneg hvc]; ring
      · push Not at hvc
        simp [abs_of_neg hvc]; ring
    · intro j _ hjc
      dsimp [u]
      split_ifs <;> simp [hjc.symm]
    · intro hc; exact absurd (Finset.mem_univ c) hc

private lemma sum_abs_le_two_mul_norm (v : EuclideanSpace ℝ (Fin 3)) :
    ∑ c : Fin 3, |v c| ≤ 2 * ‖v‖ := by
  have hsq_norm : ∑ c : Fin 3, (v c) ^ 2 = ‖v‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 ↦ ℝ) v).symm
  have hcauchy : (∑ c : Fin 3, |v c|) ^ 2 ≤ 3 * ∑ c : Fin 3, (v c) ^ 2 := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have h01 : 0 ≤ (|v 0| - |v 1|) ^ 2 := sq_nonneg _
    have h12 : 0 ≤ (|v 1| - |v 2|) ^ 2 := sq_nonneg _
    have h20 : 0 ≤ (|v 2| - |v 0|) ^ 2 := sq_nonneg _
    have hs0 : |v 0| ^ 2 = (v 0) ^ 2 := sq_abs (v 0)
    have hs1 : |v 1| ^ 2 = (v 1) ^ 2 := sq_abs (v 1)
    have hs2 : |v 2| ^ 2 = (v 2) ^ 2 := sq_abs (v 2)
    nlinarith
  have hsq4 : (∑ c : Fin 3, |v c|) ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    have hnorm_sq : 0 ≤ ‖v‖ ^ 2 := sq_nonneg ‖v‖
    nlinarith [hcauchy, hsq_norm]
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg zero_le_two (norm_nonneg v)) hsq4

/-- The open Euclidean ball of radius $1 / 2000$ centered at the origin is contained in the convex
hull of the four stationary drift vectors $d_{\alpha_0}, \ldots, d_{\alpha_3}$. -/
theorem ball_subset_convexHull_driftVec :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / 2000) ⊆
      convexHull ℝ (Set.range driftVec) := by
  intro v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  refine mem_convexHull_driftVec_of_l1_le ?_
  calc ∑ c : Fin 3, |v c| ≤ 2 * ‖v‖ := sum_abs_le_two_mul_norm v
    _ ≤ 1 / 1000 := by linarith

/-- The origin lies in the topological interior of the convex hull of the four stationary drift
vectors $d_{\alpha_0}, d_{\alpha_1}, d_{\alpha_2}, d_{\alpha_3}$. -/
theorem zero_mem_interior_convexHull_driftVec :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (convexHull ℝ (Set.range driftVec)) :=
  mem_interior.mpr ⟨Metric.ball 0 (1 / 2000), ball_subset_convexHull_driftVec,
    Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩

/-- For every unit vector $v \in \mathbb{R}^3$, at least one of the four assignments $\alpha$ has
inner product $\langle v, d_\alpha \rangle \le -\delta$. -/
theorem exists_inner_driftVec_le_neg_driftDelta {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    ∃ α : Fin 4, ⟪v, driftVec α⟫ ≤ -driftDelta := by
  have hl1 : ∑ c : Fin 3, |((-driftDelta) • v) c| ≤ 1 / 1000 := by
    have hterm : ∀ c : Fin 3, |((-driftDelta) • v) c| = driftDelta * |v c| := fun c ↦ by
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_of_pos driftDelta_pos]
    simp_rw [hterm, ← Finset.mul_sum]
    have hv_l1 := sum_abs_le_two_mul_norm v
    rw [hv, mul_one] at hv_l1
    rw [driftDelta_def]
    linarith
  have hmem : (-driftDelta) • v ∈ convexHull ℝ (Set.range driftVec) :=
    mem_convexHull_driftVec_of_l1_le hl1
  by_contra! hall
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {x | -driftDelta < ⟪v, x⟫}
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right, S] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab
      subst hab
      simpa using hy
    · have h1 : a * (-driftDelta) < a * ⟪v, x⟫ := mul_lt_mul_of_pos_left hx ha'
      have h2 : b * (-driftDelta) ≤ b * ⟪v, y⟫ := mul_le_mul_of_nonneg_left hy.le hb
      calc -driftDelta = (a + b) * (-driftDelta) := by rw [hab, one_mul]
        _ = a * (-driftDelta) + b * (-driftDelta) := add_mul a b (-driftDelta)
        _ < a * ⟪v, x⟫ + b * ⟪v, y⟫ := add_lt_add_of_lt_of_le h1 h2
  have hrange : Set.range driftVec ⊆ S := by
    rintro _ ⟨α, rfl⟩
    exact hall α
  have hfalse : (-driftDelta) • v ∈ S := convexHull_min hrange hS_conv hmem
  simp only [Set.mem_ofPred_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow,
    mul_one, lt_self_iff_false, S] at hfalse

/-! ### 3. Deterministic feedback policy $\alpha(h)$ -/

/-- Exact rational directional drift score $\langle h, d_\alpha \rangle \in \mathbb{Q}$ for an
integer imbalance vector $h \in \mathbb{Z}^3$ and assignment $\alpha \in \mathrm{Fin}\,4$. -/
def driftScoreRat (h : Fin 3 → ℤ) (α : Fin 4) : ℚ :=
  ∑ c : Fin 3, (h c : ℚ) * driftRat α c

/-- Definitional equality for `driftScoreRat`. -/
lemma driftScoreRat_def (h : Fin 3 → ℤ) :
    driftScoreRat h = fun α : Fin 4 ↦ ∑ c : Fin 3, (h c : ℚ) * driftRat α c :=
  rfl

/-- Evaluation of `driftScoreRat` at `h` and `α`. -/
@[simp, grind =]
lemma driftScoreRat_apply (h : Fin 3 → ℤ) (α : Fin 4) :
    driftScoreRat h α = ∑ c : Fin 3, (h c : ℚ) * driftRat α c :=
  rfl

/-- Deterministic feedback policy $\alpha(h)$ selecting $\alpha_0$ when $h = 0$ and otherwise
selecting the assignment $\alpha \in \mathrm{Fin}\,4$ minimizing $\langle h, d_\alpha \rangle$
with smallest-index tie-breaking. -/
def chooseAssignment (h : Fin 3 → ℤ) : Fin 4 :=
  if h = 0 then 0
  else
    let α₁ : Fin 4 := if driftScoreRat h 1 < driftScoreRat h 0 then 1 else 0
    let α₂ : Fin 4 := if driftScoreRat h 2 < driftScoreRat h α₁ then 2 else α₁
    if driftScoreRat h 3 < driftScoreRat h α₂ then 3 else α₂

/-- Definitional equality for `chooseAssignment`. -/
lemma chooseAssignment_def (h : Fin 3 → ℤ) :
    chooseAssignment h =
      if h = 0 then 0
      else
        let α₁ : Fin 4 := if driftScoreRat h 1 < driftScoreRat h 0 then 1 else 0
        let α₂ : Fin 4 := if driftScoreRat h 2 < driftScoreRat h α₁ then 2 else α₁
        if driftScoreRat h 3 < driftScoreRat h α₂ then 3 else α₂ :=
  rfl

/-- At the zero imbalance vector, `chooseAssignment 0` selects $\alpha_0$. -/
@[simp]
lemma chooseAssignment_zero : chooseAssignment 0 = 0 := by
  simp [chooseAssignment_def]

private lemma driftScoreRat_chooseAssignment_le (h : Fin 3 → ℤ) (α : Fin 4) :
    driftScoreRat h (chooseAssignment h) ≤ driftScoreRat h α := by
  by_cases hh : h = 0
  · subst hh
    simp [driftScoreRat_apply]
  · simp only [chooseAssignment_def, hh, ↓reduceIte]
    set α₁ : Fin 4 := if driftScoreRat h 1 < driftScoreRat h 0 then 1 else 0
    have h0 : driftScoreRat h α₁ ≤ driftScoreRat h 0 := by
      by_cases h10 : driftScoreRat h 1 < driftScoreRat h 0
      · simp only [α₁, h10, ↓reduceIte]; exact h10.le
      · simp only [α₁, h10, ↓reduceIte, le_rfl]
    have h1 : driftScoreRat h α₁ ≤ driftScoreRat h 1 := by
      by_cases h10 : driftScoreRat h 1 < driftScoreRat h 0
      · simp only [α₁, h10, ↓reduceIte, le_rfl]
      · simp only [α₁, h10, ↓reduceIte]; exact le_of_not_gt h10
    set α₂ : Fin 4 := if driftScoreRat h 2 < driftScoreRat h α₁ then 2 else α₁
    have hα₁ : driftScoreRat h α₂ ≤ driftScoreRat h α₁ := by
      by_cases h21 : driftScoreRat h 2 < driftScoreRat h α₁
      · simp only [α₂, h21, ↓reduceIte]; exact h21.le
      · simp only [α₂, h21, ↓reduceIte, le_rfl]
    have h2 : driftScoreRat h α₂ ≤ driftScoreRat h 2 := by
      by_cases h21 : driftScoreRat h 2 < driftScoreRat h α₁
      · simp only [α₂, h21, ↓reduceIte, le_rfl]
      · simp only [α₂, h21, ↓reduceIte]; exact le_of_not_gt h21
    set α₃ : Fin 4 := if driftScoreRat h 3 < driftScoreRat h α₂ then 3 else α₂
    have hα₂ : driftScoreRat h α₃ ≤ driftScoreRat h α₂ := by
      by_cases h32 : driftScoreRat h 3 < driftScoreRat h α₂
      · simp only [α₃, h32, ↓reduceIte]; exact h32.le
      · simp only [α₃, h32, ↓reduceIte, le_rfl]
    have h3 : driftScoreRat h α₃ ≤ driftScoreRat h 3 := by
      by_cases h32 : driftScoreRat h 3 < driftScoreRat h α₂
      · simp only [α₃, h32, ↓reduceIte, le_rfl]
      · simp only [α₃, h32, ↓reduceIte]; exact le_of_not_gt h32
    fin_cases α
    · exact hα₂.trans (hα₁.trans h0)
    · exact hα₂.trans (hα₁.trans h1)
    · exact hα₂.trans h2
    · exact h3

/-- The Euclidean inner product $\langle h, d_\alpha \rangle$ in $\mathbb{R}^3$ equals the real
coercion of `driftScoreRat h α`. -/
theorem inner_intToEuclidean3_driftVec (h : Fin 3 → ℤ) (α : Fin 4) :
    ⟪intToEuclidean3 h, driftVec α⟫ = (driftScoreRat h α : ℝ) := by
  rw [PiLp.inner_apply, driftScoreRat_apply]
  push_cast
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, intToEuclidean3_apply, driftVec_apply, mul_comm]

/-- For every integer imbalance vector $h \in \mathbb{Z}^3$ and every assignment $\alpha$, the
feedback choice `chooseAssignment h` minimizes $\langle h, d_\alpha \rangle$. -/
theorem inner_chooseAssignment_le (h : Fin 3 → ℤ) (α : Fin 4) :
    ⟪intToEuclidean3 h, driftVec (chooseAssignment h)⟫ ≤ ⟪intToEuclidean3 h, driftVec α⟫ := by
  rw [inner_intToEuclidean3_driftVec, inner_intToEuclidean3_driftVec]
  exact_mod_cast driftScoreRat_chooseAssignment_le h α

/-- For every nonzero $h \in \mathbb{Z}^3$ and every assignment $\alpha$, `chooseAssignment h`
minimizes $\langle h / \|h\|, d_\alpha \rangle$. -/
theorem inner_unit_chooseAssignment_le {h : Fin 3 → ℤ} (hh : h ≠ 0) (α : Fin 4) :
    ⟪‖intToEuclidean3 h‖⁻¹ • intToEuclidean3 h, driftVec (chooseAssignment h)⟫ ≤
      ⟪‖intToEuclidean3 h‖⁻¹ • intToEuclidean3 h, driftVec α⟫ := by
  have hpos : 0 < ‖intToEuclidean3 h‖⁻¹ := inv_pos.mpr (norm_intToEuclidean3_pos_iff.mpr hh)
  rw [real_inner_smul_left, real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (inner_chooseAssignment_le h α) hpos.le

/-- For every nonzero $h \in \mathbb{Z}^3$, the unit directional drift under `chooseAssignment h`
is at most $-\delta$. -/
theorem inner_unit_chooseAssignment_le_neg_driftDelta {h : Fin 3 → ℤ} (hh : h ≠ 0) :
    ⟪‖intToEuclidean3 h‖⁻¹ • intToEuclidean3 h, driftVec (chooseAssignment h)⟫ ≤ -driftDelta := by
  have hnorm_ne : ‖intToEuclidean3 h‖ ≠ 0 := (norm_intToEuclidean3_pos_iff.mpr hh).ne'
  have hunit : ‖‖intToEuclidean3 h‖⁻¹ • intToEuclidean3 h‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_ne]
  obtain ⟨α, hα⟩ := exists_inner_driftVec_le_neg_driftDelta hunit
  exact (inner_unit_chooseAssignment_le hh α).trans hα

/-- For every $h \in \mathbb{Z}^3$ (including $h = 0$), the inner product of $h$ with the chosen
stationary drift vector satisfies $\langle h, d_{\alpha(h)} \rangle \le -\delta \|h\|$. -/
theorem inner_chooseAssignment_le_neg_driftDelta_mul_norm (h : Fin 3 → ℤ) :
    ⟪intToEuclidean3 h, driftVec (chooseAssignment h)⟫ ≤ -driftDelta * ‖intToEuclidean3 h‖ := by
  by_cases hh : h = 0
  · subst hh
    simp
  · have hpos : 0 < ‖intToEuclidean3 h‖ := norm_intToEuclidean3_pos_iff.mpr hh
    have hunit := inner_unit_chooseAssignment_le_neg_driftDelta hh
    rw [real_inner_smul_left] at hunit
    have hmul := mul_le_mul_of_nonneg_right hunit hpos.le
    calc ⟪intToEuclidean3 h, driftVec (chooseAssignment h)⟫
        = ‖intToEuclidean3 h‖⁻¹ * ⟪intToEuclidean3 h, driftVec (chooseAssignment h)⟫ *
            ‖intToEuclidean3 h‖ := by
          field_simp [hpos.ne']
      _ ≤ -driftDelta * ‖intToEuclidean3 h‖ := hmul

end Papers.arxiv_2608_07910
