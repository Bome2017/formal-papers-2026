module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Dooley, Camden Kilton, Brynley
   Needham, Graham Walther, Todd R. Young, "Population Structures with Positive Feedback and
   Asymmetric Division", arXiv:2608.03604 (v1), https://arxiv.org/abs/2608.03604v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Core Models, Coordinate Spaces, Return Shifts, and Event Orders

This module defines the foundational mathematical objects from Sections 2.1–2.4 of *Population
Structures with Positive Feedback and Asymmetric Division* by Gabriel Dooley, Camden Kilton, Brynley
Needham, Graham Walther, and Todd R. Young (`arXiv:2608.03604v1`) under standard Lean axioms:

1. **Cell-cycle regions and positive feedback (`Section 2.1`)**: `RegionParams`,
   `IsPositiveFeedback` ($\rho(0) = 0$ and monotone nondecreasing, matching the paper's exact
   definition), `IsStrictPositiveFeedback`, `cellSignalingFraction`, `cellVelocity`, `CellRole`,
   and `DivisionConvention` ($\mathbf{c_a}, \mathbf{c_f}, \mathbf{c_s}$).
2. **Cluster state, shifts, and cell embedding (`Section 2.2`)**: `ClusterState`,
   `clusterSignalingFraction`, `clusterPointVelocity`, `fixedClusterShift` ($\mathbf{C_f}$),
   `switchingClusterShift` ($\mathbf{C_s}$), `embedClusterToCells`, and invariance of signaling
   fraction and velocity on the clustered subspace.
3. **Poincaré section, factor shifts, and Jacobian criteria (`Section 2.3`)**: `onPoincareSection`,
   `poincareSection`, `fixedReturnCoords`, `switchingReturnCoords`, `cyclicShiftPerm`,
   `fixedIndexShift_iterate_lcm`, `switchingIndexShift_iterate_add`,
   `IsJacobianAsymptoticallyStable`, `IsJacobianUnstable`, and `Fin 2` coordinate helpers
   `pairVec`, `fin2_ext`.
4. **Threshold events and distances (`Section 2.4`)**: `ClusterEvent`, `OccursAtEvent`,
   `canonicalEventOrder`, `FollowsEventOrder`, and `clusterDist`.

## Source correspondence

- `Asymmetric_Positive_Feedback.tex` (Sections 2.1–2.4, lines
  526–999):
  - Equation (1), Equation (2), line 547 positive feedback,
    Definition 2.1 ($\mathbf{c_a}$), Definition 2.2 (`\label{def:cfs}`,
    $\mathbf{c_f}, \mathbf{c_s}$).
  - Equation (3), Definition 2.3 ($\mathbf{C_f}, \mathbf{C_s}$),
    lines 720–722 invariant subspace embedding.
  - Section 2.3: Poincaré section $\Sigma = \{M_1 = g\}$ and periods
    $\mathrm{lcm}(p, q)$ and $p + q$.
  - Section 2.4, Definition 2.6 (`\mathbf{s_1, s_2, r_1, r_2, 1}`).
-/

public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_2608_03604

/-! ### Section 2.1: Regions, Positive Feedback, and Individual Cell Model -/

/-- Phase interval parameters $0 < s_1 < s_2 < r_1 < r_2 < 1$ defining the signaling region
$S = [s_1, s_2]$ and responsive region $R = [r_1, r_2]$ in the normalized cell cycle $[0, 1]$. -/
@[ext]
structure RegionParams where
  /-- Left endpoint $s_1$ of the signaling region $S = [s_1, s_2]$. -/
  s₁ : ℝ
  /-- Right endpoint $s_2$ of the signaling region $S = [s_1, s_2]$. -/
  s₂ : ℝ
  /-- Left endpoint $r_1$ of the responsive region $R = [r_1, r_2]$. -/
  r₁ : ℝ
  /-- Right endpoint $r_2$ of the responsive region $R = [r_1, r_2]$. -/
  r₂ : ℝ
  /-- Strict positivity $0 < s_1$. -/
  s₁_pos : 0 < s₁
  /-- Strict ordering $s_1 < s_2$. -/
  s₁_lt_s₂ : s₁ < s₂
  /-- Strict separation $s_2 < r_1$ between signaling and responsive regions. -/
  s₂_lt_r₁ : s₂ < r₁
  /-- Strict ordering $r_1 < r_2$. -/
  r₁_lt_r₂ : r₁ < r₂
  /-- Upper bound $r_2 < 1$ before the division threshold $1$. -/
  r₂_lt_one : r₂ < 1

/-- Concrete benchmark region parameters $(s_1, s_2, r_1, r_2) = (0.1, 0.4, 0.55, 0.7)$ used in
the paper's mode $1:2$ simulations. -/
@[expose] noncomputable def defaultRegionParams : RegionParams where
  s₁ := 1 / 10
  s₂ := 4 / 10
  r₁ := 55 / 100
  r₂ := 7 / 10
  s₁_pos := by norm_num
  s₁_lt_s₂ := by norm_num
  s₂_lt_r₁ := by norm_num
  r₁_lt_r₂ := by norm_num
  r₂_lt_one := by norm_num

@[simp] theorem defaultRegionParams_s₁ : defaultRegionParams.s₁ = 1 / 10 := rfl
@[simp] theorem defaultRegionParams_s₂ : defaultRegionParams.s₂ = 4 / 10 := rfl
@[simp] theorem defaultRegionParams_r₁ : defaultRegionParams.r₁ = 55 / 100 := rfl
@[simp] theorem defaultRegionParams_r₂ : defaultRegionParams.r₂ = 7 / 10 := rfl

noncomputable instance : Inhabited RegionParams := ⟨defaultRegionParams⟩

namespace RegionParams

variable (P : RegionParams)

/-- Strict positivity $0 < s_2$. -/
theorem s₂_pos : 0 < P.s₂ := P.s₁_pos.trans P.s₁_lt_s₂

/-- Strict positivity $0 < r_1$. -/
theorem r₁_pos : 0 < P.r₁ := P.s₂_pos.trans P.s₂_lt_r₁

/-- Strict positivity $0 < r_2$. -/
theorem r₂_pos : 0 < P.r₂ := P.r₁_pos.trans P.r₁_lt_r₂

/-- Strict ordering $s_1 < r_1$. -/
theorem s₁_lt_r₁ : P.s₁ < P.r₁ := P.s₁_lt_s₂.trans P.s₂_lt_r₁

/-- Strict ordering $s_1 < r_2$. -/
theorem s₁_lt_r₂ : P.s₁ < P.r₂ := P.s₁_lt_r₁.trans P.r₁_lt_r₂

/-- Strict ordering $s_1 < 1$. -/
theorem s₁_lt_one : P.s₁ < 1 := P.s₁_lt_r₂.trans P.r₂_lt_one

/-- Strict ordering $s_2 < r_2$. -/
theorem s₂_lt_r₂ : P.s₂ < P.r₂ := P.s₂_lt_r₁.trans P.r₁_lt_r₂

/-- Strict ordering $s_2 < 1$. -/
theorem s₂_lt_one : P.s₂ < 1 := P.s₂_lt_r₂.trans P.r₂_lt_one

/-- Strict ordering $r_1 < 1$. -/
theorem r₁_lt_one : P.r₁ < 1 := P.r₁_lt_r₂.trans P.r₂_lt_one

/-- The signaling region $S = [s_1, s_2] \subset (0, 1)$. -/
@[expose] def signalingRegion : Set ℝ := Set.Icc P.s₁ P.s₂

/-- The responsive region $R = [r_1, r_2] \subset (0, 1)$. -/
@[expose] def responsiveRegion : Set ℝ := Set.Icc P.r₁ P.r₂

/-- Definitional unfolding of `RegionParams.signalingRegion`. -/
theorem signalingRegion_def : P.signalingRegion = Set.Icc P.s₁ P.s₂ := rfl

/-- Definitional unfolding of `RegionParams.responsiveRegion`. -/
theorem responsiveRegion_def : P.responsiveRegion = Set.Icc P.r₁ P.r₂ := rfl

/-- Membership characterization for `RegionParams.signalingRegion`. -/
@[simp, grind =]
theorem mem_signalingRegion_iff {x : ℝ} :
    x ∈ P.signalingRegion ↔ P.s₁ ≤ x ∧ x ≤ P.s₂ := Iff.rfl

/-- Membership characterization for `RegionParams.responsiveRegion`. -/
@[simp, grind =]
theorem mem_responsiveRegion_iff {x : ℝ} :
    x ∈ P.responsiveRegion ↔ P.r₁ ≤ x ∧ x ≤ P.r₂ := Iff.rfl

/-- The signaling region $S = [s_1, s_2]$ is contained in $(0, 1)$. -/
theorem signalingRegion_subset_Ioo : P.signalingRegion ⊆ Set.Ioo 0 1 := fun _ hx ↦
  ⟨P.s₁_pos.trans_le hx.1, hx.2.trans_lt P.s₂_lt_one⟩

/-- The responsive region $R = [r_1, r_2]$ is contained in $(0, 1)$. -/
theorem responsiveRegion_subset_Ioo : P.responsiveRegion ⊆ Set.Ioo 0 1 := fun _ hx ↦
  ⟨P.r₁_pos.trans_le hx.1, hx.2.trans_lt P.r₂_lt_one⟩

/-- The signaling region $S$ and responsive region $R$ are disjoint since $s_2 < r_1$. -/
theorem disjoint_signalingRegion_responsiveRegion :
    Disjoint P.signalingRegion P.responsiveRegion := by
  rw [Set.disjoint_iff]
  rintro x ⟨⟨_, hxs₂⟩, ⟨hxr₁, _⟩⟩
  linarith [P.s₂_lt_r₁]

/-- No point of $S$ lies in $R$. -/
theorem notMem_responsiveRegion_of_mem_signalingRegion {x : ℝ} (hx : x ∈ P.signalingRegion) :
    x ∉ P.responsiveRegion :=
  Set.disjoint_left.mp P.disjoint_signalingRegion_responsiveRegion hx

/-- No point of $R$ lies in $S$. -/
theorem notMem_signalingRegion_of_mem_responsiveRegion {x : ℝ} (hx : x ∈ P.responsiveRegion) :
    x ∉ P.signalingRegion :=
  Set.disjoint_right.mp P.disjoint_signalingRegion_responsiveRegion hx

/-- Phase $0$ does not belong to the signaling region $S$. -/
theorem zero_notMem_signalingRegion : (0 : ℝ) ∉ P.signalingRegion := by
  rw [mem_signalingRegion_iff, not_and_or]
  exact Or.inl (not_le.mpr P.s₁_pos)

/-- Phase $0$ does not belong to the responsive region $R$. -/
theorem zero_notMem_responsiveRegion : (0 : ℝ) ∉ P.responsiveRegion := by
  rw [mem_responsiveRegion_iff, not_and_or]
  exact Or.inl (not_le.mpr P.r₁_pos)

/-- Phase $1$ does not belong to the signaling region $S$. -/
theorem one_notMem_signalingRegion : (1 : ℝ) ∉ P.signalingRegion := by
  rw [mem_signalingRegion_iff, not_and_or]
  exact Or.inr (not_le.mpr P.s₂_lt_one)

/-- Phase $1$ does not belong to the responsive region $R$. -/
theorem one_notMem_responsiveRegion : (1 : ℝ) ∉ P.responsiveRegion := by
  rw [mem_responsiveRegion_iff, not_and_or]
  exact Or.inr (not_le.mpr P.r₂_lt_one)

end RegionParams

/-- A feedback function $\rho : \mathbb{R} \to \mathbb{R}$ represents positive feedback if
$\rho(0) = 0$ and $\rho$ is monotonically nondecreasing, matching the exact definition in
Section 2.1 of the paper. -/
@[expose] def IsPositiveFeedback (ρ : ℝ → ℝ) : Prop :=
  ρ 0 = 0 ∧ Monotone ρ

/-- Definitional unfolding of `IsPositiveFeedback`. -/
theorem isPositiveFeedback_def (ρ : ℝ → ℝ) :
    IsPositiveFeedback ρ = (ρ 0 = 0 ∧ Monotone ρ) := rfl

/-- Characterization of `IsPositiveFeedback`. -/
@[grind =]
theorem isPositiveFeedback_iff {ρ : ℝ → ℝ} :
    IsPositiveFeedback ρ ↔ ρ 0 = 0 ∧ Monotone ρ := Iff.rfl

namespace IsPositiveFeedback

variable {ρ : ℝ → ℝ}

/-- A positive feedback function vanishes at $0$. -/
theorem map_zero (hρ : IsPositiveFeedback ρ) : ρ 0 = 0 := hρ.1

/-- A positive feedback function is monotone nondecreasing. -/
theorem monotone (hρ : IsPositiveFeedback ρ) : Monotone ρ := hρ.2

/-- Under positive feedback, $\rho(x) \ge 0$ for all $x \ge 0$. -/
theorem nonneg_of_nonneg (hρ : IsPositiveFeedback ρ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ρ x := by
  rw [← hρ.map_zero]
  exact hρ.monotone hx

/-- Under positive feedback, $1 \le 1 + \rho(x)$ for all $x \ge 0$. -/
theorem one_le_one_add_of_nonneg (hρ : IsPositiveFeedback ρ) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ 1 + ρ x := by
  linarith [hρ.nonneg_of_nonneg hx]

/-- Under positive feedback, $1 + \rho(x) > 0$ for all $x \ge 0$. -/
theorem one_add_pos_of_nonneg (hρ : IsPositiveFeedback ρ) {x : ℝ} (hx : 0 ≤ x) :
    0 < 1 + ρ x := by
  linarith [hρ.one_le_one_add_of_nonneg hx]

end IsPositiveFeedback

/-- Strictly increasing positive feedback: $\rho(0) = 0$ and `StrictMono ρ`. -/
@[expose] def IsStrictPositiveFeedback (ρ : ℝ → ℝ) : Prop :=
  ρ 0 = 0 ∧ StrictMono ρ

/-- Definitional unfolding of `IsStrictPositiveFeedback`. -/
theorem isStrictPositiveFeedback_def (ρ : ℝ → ℝ) :
    IsStrictPositiveFeedback ρ = (ρ 0 = 0 ∧ StrictMono ρ) := rfl

/-- Characterization of `IsStrictPositiveFeedback`. -/
@[grind =]
theorem isStrictPositiveFeedback_iff {ρ : ℝ → ℝ} :
    IsStrictPositiveFeedback ρ ↔ ρ 0 = 0 ∧ StrictMono ρ := Iff.rfl

namespace IsStrictPositiveFeedback

variable {ρ : ℝ → ℝ}

/-- Every strictly positive feedback function is a positive feedback function. -/
theorem isPositiveFeedback (hρ : IsStrictPositiveFeedback ρ) : IsPositiveFeedback ρ :=
  ⟨hρ.1, hρ.2.monotone⟩

/-- A strictly positive feedback function satisfies $\rho(x) > 0$ for $x > 0$. -/
theorem pos_of_pos (hρ : IsStrictPositiveFeedback ρ) {x : ℝ} (hx : 0 < x) : 0 < ρ x := by
  rw [← hρ.1]
  exact hρ.2 hx

/-- Under strictly positive feedback, $1 < 1 + \rho(x)$ for $x > 0$. -/
theorem one_lt_one_add_of_pos (hρ : IsStrictPositiveFeedback ρ) {x : ℝ} (hx : 0 < x) :
    1 < 1 + ρ x := by
  linarith [hρ.pos_of_pos hx]

end IsStrictPositiveFeedback

/-- Zero feedback $\rho \equiv 0$ satisfies `IsPositiveFeedback`. -/
theorem isPositiveFeedback_zero : IsPositiveFeedback (fun _ : ℝ ↦ 0) :=
  ⟨rfl, fun _ _ _ ↦ le_rfl⟩

/-- The identity function $\rho(x) = x$ is a positive feedback function. -/
theorem isPositiveFeedback_id : IsPositiveFeedback id :=
  ⟨rfl, monotone_id⟩

/-- The identity function $\rho(x) = x$ is strictly positive feedback. -/
theorem isStrictPositiveFeedback_id : IsStrictPositiveFeedback id :=
  ⟨rfl, strictMono_id⟩

/-- Linear scaling $\rho(x) = c x$ with $c \ge 0$ is a positive feedback function. -/
theorem isPositiveFeedback_const_mul {c : ℝ} (hc : 0 ≤ c) :
    IsPositiveFeedback (fun x ↦ c * x) :=
  ⟨mul_zero c, fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc⟩

/-- Linear scaling $\rho(x) = c x$ with $c > 0$ is strictly positive feedback. -/
theorem isStrictPositiveFeedback_const_mul {c : ℝ} (hc : 0 < c) :
    IsStrictPositiveFeedback (fun x ↦ c * x) :=
  ⟨mul_zero c, strictMono_mul_left_of_pos hc⟩

/-- Proportion $I = \#\{i : x_i \in S\} / n$ of cells located inside the signaling region $S$. -/
noncomputable def cellSignalingFraction (P : RegionParams) {n : ℕ} (x : Fin n → ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun i : Fin n ↦ x i ∈ P.signalingRegion).card : ℝ) / (n : ℝ)

/-- Definitional unfolding of `cellSignalingFraction`. -/
theorem cellSignalingFraction_def (P : RegionParams) {n : ℕ} (x : Fin n → ℝ) :
    cellSignalingFraction P x =
      by
        classical
        exact ((Finset.univ.filter fun i : Fin n ↦ x i ∈ P.signalingRegion).card : ℝ) / (n : ℝ) :=
  by unfold cellSignalingFraction; rfl

/-- The signaling fraction $I$ is always nonnegative. -/
theorem cellSignalingFraction_nonneg (P : RegionParams) {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ cellSignalingFraction P x := by
  classical
  rw [cellSignalingFraction_def]
  positivity

/-- The signaling fraction $I$ is at most $1$. -/
theorem cellSignalingFraction_le_one (P : RegionParams) {n : ℕ} (x : Fin n → ℝ) :
    cellSignalingFraction P x ≤ 1 := by
  classical
  rw [cellSignalingFraction_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hcard :
        (Finset.univ.filter fun i : Fin n ↦ x i ∈ P.signalingRegion).card ≤ n := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ x i ∈ P.signalingRegion)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact (div_le_one hn_pos).mpr (Nat.cast_le.mpr hcard)

/-- Phase velocity $dx_i / dt$ of cell $i$ in the $n$-cell population: $1 + \rho(I)$ when
$x_i \in R$, and $1$ when $x_i \notin R$. -/
noncomputable def cellVelocity (P : RegionParams) (ρ : ℝ → ℝ) {n : ℕ}
    (x : Fin n → ℝ) (i : Fin n) : ℝ := by
  classical
  exact if x i ∈ P.responsiveRegion then 1 + ρ (cellSignalingFraction P x) else 1

/-- Definitional unfolding of `cellVelocity`. -/
theorem cellVelocity_def (P : RegionParams) (ρ : ℝ → ℝ) {n : ℕ}
    (x : Fin n → ℝ) (i : Fin n) :
    cellVelocity P ρ x i =
      by
        classical
        exact if x i ∈ P.responsiveRegion then 1 + ρ (cellSignalingFraction P x) else 1 :=
  by unfold cellVelocity; rfl

/-- Velocity of a cell located inside the responsive region $R$. -/
@[simp]
theorem cellVelocity_of_mem_responsiveRegion (P : RegionParams) (ρ : ℝ → ℝ) {n : ℕ}
    (x : Fin n → ℝ) (i : Fin n) (hi : x i ∈ P.responsiveRegion) :
    cellVelocity P ρ x i = 1 + ρ (cellSignalingFraction P x) := by
  classical
  simp [cellVelocity_def, hi]

/-- Velocity of a cell located outside the responsive region $R$. -/
@[simp]
theorem cellVelocity_of_notMem_responsiveRegion (P : RegionParams) (ρ : ℝ → ℝ) {n : ℕ}
    (x : Fin n → ℝ) (i : Fin n) (hi : x i ∉ P.responsiveRegion) :
    cellVelocity P ρ x i = 1 := by
  classical
  simp [cellVelocity_def, hi]

/-- Under positive feedback, every cell has phase velocity at least $1$. -/
theorem one_le_cellVelocity (P : RegionParams) {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    1 ≤ cellVelocity P ρ x i := by
  classical
  rw [cellVelocity_def]
  split_ifs
  · exact hρ.one_le_one_add_of_nonneg (cellSignalingFraction_nonneg P x)
  · exact le_rfl

/-- Under positive feedback, every cell has strictly positive phase velocity. -/
theorem cellVelocity_pos (P : RegionParams) {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    0 < cellVelocity P ρ x i :=
  zero_lt_one.trans_le (one_le_cellVelocity P hρ x i)

/-- Cell lineage designation in asymmetric division: daughter cell (resetting to $0$) or mother
cell (resetting to $g \in (0, 1)$). -/
inductive CellRole
  | daughter
  | mother
  deriving DecidableEq, Repr

instance : Fintype CellRole where
  elems := {.daughter, .mother}
  complete := fun r ↦ by cases r <;> simp

namespace CellRole

/-- Opposite cell role (mother $\leftrightarrow$ daughter). -/
@[expose] def flip : CellRole → CellRole
  | .daughter => .mother
  | .mother => .daughter

@[simp]
theorem flip_daughter : CellRole.daughter.flip = .mother := rfl

@[simp]
theorem flip_mother : CellRole.mother.flip = .daughter := rfl

@[simp]
theorem flip_flip (r : CellRole) : r.flip.flip = r := by
  cases r <;> rfl

theorem flip_ne_self (r : CellRole) : r.flip ≠ r := by
  cases r <;> decide

/-- Post-division reset position in $[0, 1)$: $0$ for a daughter cell and $g$ for a mother cell. -/
@[expose] def resetPos (g : ℝ) : CellRole → ℝ
  | .daughter => 0
  | .mother => g

@[simp]
theorem resetPos_daughter (g : ℝ) : CellRole.daughter.resetPos g = 0 := rfl

@[simp]
theorem resetPos_mother (g : ℝ) : CellRole.mother.resetPos g = g := rfl

end CellRole

/-- Cell-level division role conventions:
- `.alternating` ($\mathbf{c_a}$): each dividing cell takes the opposite role of the previous
  dividing cell;
- `.fixed` ($\mathbf{c_f}$): each dividing cell keeps its own mother/daughter role;
- `.switching` ($\mathbf{c_s}$): each dividing cell switches its own mother/daughter role. -/
inductive DivisionConvention
  | alternating
  | fixed
  | switching
  deriving DecidableEq, Repr

namespace DivisionConvention

/-- Post-division role assigned to a cell of role `currRole` when the previous dividing cell was
assigned `prevRole`. -/
@[expose] def assignRole : DivisionConvention → CellRole → CellRole → CellRole
  | .alternating, prevRole, _ => prevRole.flip
  | .fixed, _, currRole => currRole
  | .switching, _, currRole => currRole.flip

@[simp]
theorem assignRole_alternating (prevRole currRole : CellRole) :
    DivisionConvention.alternating.assignRole prevRole currRole = prevRole.flip := rfl

@[simp]
theorem assignRole_fixed (prevRole currRole : CellRole) :
    DivisionConvention.fixed.assignRole prevRole currRole = currRole := rfl

@[simp]
theorem assignRole_switching (prevRole currRole : CellRole) :
    DivisionConvention.switching.assignRole prevRole currRole = currRole.flip := rfl

/-- Post-division role and reset position pair `(nextRole, nextRole.resetPos g)`. -/
@[expose] def divisionReset (conv : DivisionConvention) (g : ℝ) (prevRole currRole : CellRole) :
    CellRole × ℝ :=
  let nextRole := conv.assignRole prevRole currRole
  (nextRole, nextRole.resetPos g)

@[simp]
theorem divisionReset_alternating (g : ℝ) (prevRole currRole : CellRole) :
    DivisionConvention.alternating.divisionReset g prevRole currRole =
      (prevRole.flip, prevRole.flip.resetPos g) := rfl

@[simp]
theorem divisionReset_fixed (g : ℝ) (prevRole currRole : CellRole) :
    DivisionConvention.fixed.divisionReset g prevRole currRole =
      (currRole, currRole.resetPos g) := rfl

@[simp]
theorem divisionReset_switching (g : ℝ) (prevRole currRole : CellRole) :
    DivisionConvention.switching.divisionReset g prevRole currRole =
      (currRole.flip, currRole.flip.resetPos g) := rfl

/-- Under the alternating convention $\mathbf{c_a}$, two consecutive division events always assign
opposite roles `(prevRole.flip, prevRole)`. -/
theorem alternating_two_consecutive_roles (prevRole r₁ r₂ : CellRole) :
    let role₁ := DivisionConvention.alternating.assignRole prevRole r₁
    let role₂ := DivisionConvention.alternating.assignRole role₁ r₂
    role₁ = prevRole.flip ∧ role₂ = prevRole ∧ role₁ ≠ role₂ := by
  refine ⟨rfl, ?_, ?_⟩
  · simp
  · simp [CellRole.flip_ne_self]

/-- Under the switching convention $\mathbf{c_s}$, two divisions of the same cell restore its
original role. -/
theorem assignRole_switching_twice (prev₁ prev₂ currRole : CellRole) :
    DivisionConvention.switching.assignRole prev₂
      (DivisionConvention.switching.assignRole prev₁ currRole) = currRole := by
  simp

end DivisionConvention

/-! ### Section 2.2: The Cluster Model and Embedding -/

/-- Phase coordinates of a clustered configuration consisting of $q$ daughter clusters
$D_1, \dots, D_q$ and $p$ mother clusters $M_1, \dots, M_p$. -/
@[ext]
structure ClusterState (p q : ℕ) where
  /-- Phases $D_0, \dots, D_{q-1}$ of the $q$ daughter clusters. -/
  daughter : Fin q → ℝ
  /-- Phases $M_0, \dots, M_{p-1}$ of the $p$ mother clusters. -/
  mother : Fin p → ℝ

/-- Signaling fraction $I$ of a $(p, q)$ clustered configuration: the total number of daughter
and mother clusters inside $S = [s_1, s_2]$ divided by $p + q$. -/
noncomputable def clusterSignalingFraction (P : RegionParams) {p q : ℕ}
    (X : ClusterState p q) : ℝ := by
  classical
  exact (((Finset.univ.filter fun i : Fin q ↦ X.daughter i ∈ P.signalingRegion).card +
    (Finset.univ.filter fun j : Fin p ↦ X.mother j ∈ P.signalingRegion).card : ℕ) : ℝ) /
    ((p + q : ℕ) : ℝ)

/-- Definitional unfolding of `clusterSignalingFraction`. -/
theorem clusterSignalingFraction_def (P : RegionParams) {p q : ℕ}
    (X : ClusterState p q) :
    clusterSignalingFraction P X =
      by
        classical
        exact (((Finset.univ.filter fun i : Fin q ↦ X.daughter i ∈ P.signalingRegion).card +
          (Finset.univ.filter fun j : Fin p ↦ X.mother j ∈ P.signalingRegion).card : ℕ) : ℝ) /
          ((p + q : ℕ) : ℝ) :=
  by unfold clusterSignalingFraction; rfl

/-- The cluster signaling fraction is always nonnegative. -/
theorem clusterSignalingFraction_nonneg (P : RegionParams) {p q : ℕ}
    (X : ClusterState p q) :
    0 ≤ clusterSignalingFraction P X := by
  classical
  rw [clusterSignalingFraction_def]
  positivity

/-- The cluster signaling fraction is at most $1$. -/
theorem clusterSignalingFraction_le_one (P : RegionParams) {p q : ℕ}
    (X : ClusterState p q) :
    clusterSignalingFraction P X ≤ 1 := by
  classical
  rw [clusterSignalingFraction_def]
  rcases Nat.eq_zero_or_pos (p + q) with hpq0 | hpq_pos
  · simp [hpq0]
  · have hcard_d :
        (Finset.univ.filter fun i : Fin q ↦ X.daughter i ∈ P.signalingRegion).card ≤ q := by
      simpa using Finset.card_le_univ
        (Finset.univ.filter fun i : Fin q ↦ X.daughter i ∈ P.signalingRegion)
    have hcard_m :
        (Finset.univ.filter fun j : Fin p ↦ X.mother j ∈ P.signalingRegion).card ≤ p := by
      simpa using Finset.card_le_univ
        (Finset.univ.filter fun j : Fin p ↦ X.mother j ∈ P.signalingRegion)
    have hsum :
        (Finset.univ.filter fun i : Fin q ↦ X.daughter i ∈ P.signalingRegion).card +
          (Finset.univ.filter fun j : Fin p ↦ X.mother j ∈ P.signalingRegion).card ≤ p + q := by
      omega
    have hpos : (0 : ℝ) < ((p + q : ℕ) : ℝ) := Nat.cast_pos.mpr hpq_pos
    exact (div_le_one hpos).mpr (Nat.cast_le.mpr hsum)

/-- When no daughter or mother cluster lies in $S$, the cluster signaling fraction is $0$. -/
theorem clusterSignalingFraction_eq_zero_of_notMem (P : RegionParams) {p q : ℕ}
    (X : ClusterState p q)
    (hd : ∀ i : Fin q, X.daughter i ∉ P.signalingRegion)
    (hm : ∀ j : Fin p, X.mother j ∉ P.signalingRegion) :
    clusterSignalingFraction P X = 0 := by
  classical
  have hd_empty :
      (Finset.univ.filter fun i : Fin q ↦ X.daughter i ∈ P.signalingRegion) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _
    exact hd i
  have hm_empty :
      (Finset.univ.filter fun j : Fin p ↦ X.mother j ∈ P.signalingRegion) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _
    exact hm j
  rw [clusterSignalingFraction_def, hd_empty, hm_empty]
  simp

/-- When exactly one daughter cluster $i_0$ and no mother clusters lie in $S$, the cluster
signaling fraction equals $1 / (p + q)$. -/
theorem clusterSignalingFraction_eq_one_div_of_unique_daughter (P : RegionParams) {p q : ℕ}
    (X : ClusterState p q) (i₀ : Fin q)
    (hi₀ : X.daughter i₀ ∈ P.signalingRegion)
    (hd : ∀ i : Fin q, i ≠ i₀ → X.daughter i ∉ P.signalingRegion)
    (hm : ∀ j : Fin p, X.mother j ∉ P.signalingRegion) :
    clusterSignalingFraction P X = 1 / ((p + q : ℕ) : ℝ) := by
  classical
  have hd_eq :
      (Finset.univ.filter fun i : Fin q ↦ X.daughter i ∈ P.signalingRegion) = {i₀} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hmem⟩
      by_contra hne
      exact hd i hne hmem
    · rintro rfl
      exact ⟨Finset.mem_univ _, hi₀⟩
  have hm_empty :
      (Finset.univ.filter fun j : Fin p ↦ X.mother j ∈ P.signalingRegion) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j _
    exact hm j
  rw [clusterSignalingFraction_def, hd_eq, hm_empty]
  simp [one_div]

/-- Phase velocity of any cluster at phase position `pos` in a $(p, q)$ clustered configuration:
$1 + \rho(I)$ when $\mathrm{pos} \in R$, and $1$ when $\mathrm{pos} \notin R$. -/
noncomputable def clusterPointVelocity (P : RegionParams) (ρ : ℝ → ℝ) {p q : ℕ}
    (X : ClusterState p q) (pos : ℝ) : ℝ := by
  classical
  exact if pos ∈ P.responsiveRegion then 1 + ρ (clusterSignalingFraction P X) else 1

/-- Definitional unfolding of `clusterPointVelocity`. -/
theorem clusterPointVelocity_def (P : RegionParams) (ρ : ℝ → ℝ) {p q : ℕ}
    (X : ClusterState p q) (pos : ℝ) :
    clusterPointVelocity P ρ X pos =
      by
        classical
        exact if pos ∈ P.responsiveRegion then 1 + ρ (clusterSignalingFraction P X) else 1 :=
  by unfold clusterPointVelocity; rfl

/-- Cluster velocity inside the responsive region $R$. -/
@[simp]
theorem clusterPointVelocity_of_mem_responsiveRegion (P : RegionParams) (ρ : ℝ → ℝ) {p q : ℕ}
    (X : ClusterState p q) {pos : ℝ} (hpos : pos ∈ P.responsiveRegion) :
    clusterPointVelocity P ρ X pos = 1 + ρ (clusterSignalingFraction P X) := by
  classical
  simp [clusterPointVelocity_def, hpos]

/-- Cluster velocity outside the responsive region $R$. -/
@[simp]
theorem clusterPointVelocity_of_notMem_responsiveRegion (P : RegionParams) (ρ : ℝ → ℝ) {p q : ℕ}
    (X : ClusterState p q) {pos : ℝ} (hpos : pos ∉ P.responsiveRegion) :
    clusterPointVelocity P ρ X pos = 1 := by
  classical
  simp [clusterPointVelocity_def, hpos]

/-- Under positive feedback, every cluster has velocity at least $1$. -/
theorem one_le_clusterPointVelocity (P : RegionParams) {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    {p q : ℕ} (X : ClusterState p q) (pos : ℝ) :
    1 ≤ clusterPointVelocity P ρ X pos := by
  classical
  rw [clusterPointVelocity_def]
  split_ifs
  · exact hρ.one_le_one_add_of_nonneg (clusterSignalingFraction_nonneg P X)
  · exact le_rfl

/-- Under positive feedback, every cluster has strictly positive velocity. -/
theorem clusterPointVelocity_pos (P : RegionParams) {ρ : ℝ → ℝ} (hρ : IsPositiveFeedback ρ)
    {p q : ℕ} (X : ClusterState p q) (pos : ℝ) :
    0 < clusterPointVelocity P ρ X pos :=
  zero_lt_one.trans_le (one_le_clusterPointVelocity P hρ X pos)

/-- Fixed clustered division reset ($\mathbf{C_f}$): when the leading mother cluster reaches $1$
it remains a mother cluster and resets to $g$, while a daughter cluster reaching $1$ remains a
daughter cluster and resets to $0$. -/
@[expose] noncomputable def fixedClusterShift (g : ℝ) {p q : ℕ} (X : ClusterState p q) :
    ClusterState p q where
  daughter i :=
    if _h : i.val = 0 then
      if _hq : 0 < q then
        let dLast := X.daughter ⟨q - 1, by omega⟩
        if 1 ≤ dLast then dLast - 1 else dLast
      else 0
    else X.daughter ⟨i.val - 1, by omega⟩
  mother j := if _h : j.val = 0 then g else X.mother ⟨j.val - 1, by omega⟩

/-- Switching clustered division reset ($\mathbf{C_s}$): when the leading daughter cluster reaches
$1$ it switches role to become the new first mother cluster at $g$, while the leading mother
cluster switches role to become the new first daughter cluster (wrapped past $1$ to $0$ when at or
past $1$). -/
@[expose] noncomputable def switchingClusterShift (g : ℝ) {p q : ℕ} (X : ClusterState p q) :
    ClusterState p q where
  daughter i :=
    if _h : i.val = 0 then
      if _hp : 0 < p then
        let mLast := X.mother ⟨p - 1, by omega⟩
        if 1 ≤ mLast then mLast - 1 else mLast
      else 0
    else X.daughter ⟨i.val - 1, by omega⟩
  mother j := if _h : j.val = 0 then g else X.mother ⟨j.val - 1, by omega⟩

@[simp]
theorem fixedClusterShift_daughter_zero_of_eq_one (g : ℝ) {p q : ℕ} (hq : 0 < q)
    (X : ClusterState p q) (hd : X.daughter ⟨q - 1, by omega⟩ = 1) :
    (fixedClusterShift g X).daughter ⟨0, hq⟩ = 0 := by
  simp [fixedClusterShift, hq, hd]

@[simp]
theorem fixedClusterShift_mother_zero (g : ℝ) {p q : ℕ} (hp : 0 < p) (X : ClusterState p q) :
    (fixedClusterShift g X).mother ⟨0, hp⟩ = g := by
  simp [fixedClusterShift]

@[simp]
theorem switchingClusterShift_daughter_zero_of_eq_one (g : ℝ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (X : ClusterState p q) (hm : X.mother ⟨p - 1, by omega⟩ = 1) :
    (switchingClusterShift g X).daughter ⟨0, hq⟩ = 0 := by
  simp [switchingClusterShift, hp, hm]

@[simp]
theorem switchingClusterShift_mother_zero (g : ℝ) {p q : ℕ} (hp : 0 < p) (X : ClusterState p q) :
    (switchingClusterShift g X).mother ⟨0, hp⟩ = g := by
  simp [switchingClusterShift]

theorem fixedClusterShift_daughter_of_ne_zero (g : ℝ) {p q : ℕ} (X : ClusterState p q)
    {i : Fin q} (h0 : i.val ≠ 0) :
    (fixedClusterShift g X).daughter i = X.daughter ⟨i.val - 1, by omega⟩ := by
  simp [fixedClusterShift, h0]

theorem fixedClusterShift_mother_of_ne_zero (g : ℝ) {p q : ℕ} (X : ClusterState p q)
    {j : Fin p} (h0 : j.val ≠ 0) :
    (fixedClusterShift g X).mother j = X.mother ⟨j.val - 1, by omega⟩ := by
  simp [fixedClusterShift, h0]

theorem switchingClusterShift_daughter_of_ne_zero (g : ℝ) {p q : ℕ} (X : ClusterState p q)
    {i : Fin q} (h0 : i.val ≠ 0) :
    (switchingClusterShift g X).daughter i = X.daughter ⟨i.val - 1, by omega⟩ := by
  simp [switchingClusterShift, h0]

theorem switchingClusterShift_mother_of_ne_zero (g : ℝ) {p q : ℕ} (X : ClusterState p q)
    {j : Fin p} (h0 : j.val ≠ 0) :
    (switchingClusterShift g X).mother j = X.mother ⟨j.val - 1, by omega⟩ := by
  simp [switchingClusterShift, h0]

/-- Embedding of a $(p, q)$ cluster configuration `X` into an individual cell population of size
$n = m(p + q)$ with $m$ cells in each of the $q$ daughter clusters followed by $m$ cells in each
of the $p$ mother clusters. -/
def embedClusterToCells {p q : ℕ} (m : ℕ) (X : ClusterState p q) :
    Fin (m * (p + q)) → ℝ := fun k ↦
  have hdiv : k.val / m < p + q := Nat.div_lt_of_lt_mul k.isLt
  if hq : k.val / m < q then
    X.daughter ⟨k.val / m, hq⟩
  else
    X.mother ⟨k.val / m - q, by omega⟩

/-- On the $i$-th daughter block (`k.val / m = i.val`), `embedClusterToCells m X k` equals
`X.daughter i`. -/
theorem embedClusterToCells_of_div_lt {p q m : ℕ} (X : ClusterState p q)
    (k : Fin (m * (p + q))) (hq : k.val / m < q) :
    embedClusterToCells m X k = X.daughter ⟨k.val / m, hq⟩ := by
  simp [embedClusterToCells, hq]

/-- On the $j$-th mother block (`q ≤ k.val / m`), `embedClusterToCells m X k` equals
`X.mother ⟨k.val / m - q, _⟩`. -/
theorem embedClusterToCells_of_le_div {p q m : ℕ} (X : ClusterState p q)
    (k : Fin (m * (p + q))) (hq : q ≤ k.val / m) :
    embedClusterToCells m X k =
      X.mother ⟨k.val / m - q, by have := Nat.div_lt_of_lt_mul k.isLt; omega⟩ := by
  have hnot : ¬ k.val / m < q := not_lt.mpr hq
  simp [embedClusterToCells, hnot]

private def blockCellEquiv (p q m : ℕ) (hm : 0 < m) :
    (Fin q ⊕ Fin p) × Fin m ≃ Fin (m * (p + q)) where
  toFun
    | (Sum.inl i, r) =>
      ⟨i.val * m + r.val, by
        have h1 : i.val * m + r.val < (i.val + 1) * m := by
          calc i.val * m + r.val < i.val * m + m := Nat.add_lt_add_left r.isLt (i.val * m)
            _ = (i.val + 1) * m := by ring
        have h2 : (i.val + 1) * m ≤ m * (p + q) := by
          rw [mul_comm m (p + q)]
          exact Nat.mul_le_mul_right m (by omega)
        exact h1.trans_le h2⟩
    | (Sum.inr j, r) =>
      ⟨(q + j.val) * m + r.val, by
        have h1 : (q + j.val) * m + r.val < (q + j.val + 1) * m := by
          calc (q + j.val) * m + r.val < (q + j.val) * m + m :=
                Nat.add_lt_add_left r.isLt ((q + j.val) * m)
            _ = (q + j.val + 1) * m := by ring
        have h2 : (q + j.val + 1) * m ≤ m * (p + q) := by
          rw [mul_comm m (p + q)]
          exact Nat.mul_le_mul_right m (by omega)
        exact h1.trans_le h2⟩
  invFun k :=
    have hdiv : k.val / m < p + q := Nat.div_lt_of_lt_mul k.isLt
    (if hq : k.val / m < q then Sum.inl ⟨k.val / m, hq⟩
     else Sum.inr ⟨k.val / m - q, by omega⟩,
     ⟨k.val % m, Nat.mod_lt k.val hm⟩)
  left_inv := by
    rintro ⟨i | j, r⟩
    · have hdiv : (i.val * m + r.val) / m = i.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt r.isLt, zero_add]
      have hmod : (i.val * m + r.val) % m = r.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      ext <;> simp [hdiv, i.isLt, hmod]
    · have hdiv : ((q + j.val) * m + r.val) / m = q + j.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt r.isLt, zero_add]
      have hmod : ((q + j.val) * m + r.val) % m = r.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      have hnot : ¬ (q + j.val < q) := by omega
      ext <;> simp [hdiv, hnot, hmod]
  right_inv k := by
    ext
    dsimp only
    split_ifs with hq
    · dsimp only
      rw [mul_comm (k.val / m) m]
      exact Nat.div_add_mod k.val m
    · dsimp only
      have hdiv : k.val / m < p + q := Nat.div_lt_of_lt_mul k.isLt
      have hsub : q + (k.val / m - q) = k.val / m := by omega
      rw [hsub, mul_comm (k.val / m) m]
      exact Nat.div_add_mod k.val m

private lemma embedClusterToCells_blockCellEquiv {p q m : ℕ} (hm : 0 < m)
    (X : ClusterState p q) (x : (Fin q ⊕ Fin p) × Fin m) :
    embedClusterToCells m X (blockCellEquiv p q m hm x) =
      Sum.elim X.daughter X.mother x.1 := by
  rcases x with ⟨i | j, r⟩
  · have hdiv : (i.val * m + r.val) / m = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt r.isLt, zero_add]
    simp [embedClusterToCells, blockCellEquiv, hdiv, i.isLt]
  · have hdiv : ((q + j.val) * m + r.val) / m = q + j.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt r.isLt, zero_add]
    have hnot : ¬ (q + j.val < q) := by omega
    simp [embedClusterToCells, blockCellEquiv, hdiv, hnot]

/-- **Signaling fraction invariance on the clustered subspace**: when each of the $q$ daughter
clusters and $p$ mother clusters has equal size $m \ge 1$, the cell-level signaling fraction $I$ of
`embedClusterToCells m X` equals `clusterSignalingFraction P X`. -/
@[simp]
theorem cellSignalingFraction_embedClusterToCells (P : RegionParams) {p q m : ℕ} (hm : 1 ≤ m)
    (X : ClusterState p q) :
    cellSignalingFraction P (embedClusterToCells m X) = clusterSignalingFraction P X := by
  classical
  have hm_pos : 0 < m := hm
  rw [cellSignalingFraction_def, clusterSignalingFraction_def]
  have hcard_eq :
      (Finset.univ.filter fun k : Fin (m * (p + q)) ↦
        embedClusterToCells m X k ∈ P.signalingRegion).card =
      ((Finset.univ.filter fun i : Fin q ↦ X.daughter i ∈ P.signalingRegion).card +
        (Finset.univ.filter fun j : Fin p ↦ X.mother j ∈ P.signalingRegion).card) * m := by
    have hbij :
        (Finset.univ.filter fun k : Fin (m * (p + q)) ↦
          embedClusterToCells m X k ∈ P.signalingRegion).card =
        (Finset.univ.filter fun x : (Fin q ⊕ Fin p) × Fin m ↦
          embedClusterToCells m X (blockCellEquiv p q m hm_pos x) ∈ P.signalingRegion).card := by
      symm
      refine Finset.card_bij (fun x _ ↦ blockCellEquiv p q m hm_pos x) ?_ ?_ ?_
      · intro x hx
        simpa using hx
      · intro x₁ _ x₂ _ h
        exact (blockCellEquiv p q m hm_pos).injective h
      · intro k hk
        refine ⟨(blockCellEquiv p q m hm_pos).symm k, ?_,
          (blockCellEquiv p q m hm_pos).apply_symm_apply k⟩
        simpa using hk
    rw [hbij]
    simp_rw [embedClusterToCells_blockCellEquiv hm_pos X]
    have hprod :
        (Finset.univ.filter fun x : (Fin q ⊕ Fin p) × Fin m ↦
          Sum.elim X.daughter X.mother x.1 ∈ P.signalingRegion) =
        (Finset.univ.filter fun c : Fin q ⊕ Fin p ↦
          Sum.elim X.daughter X.mother c ∈ P.signalingRegion) ×ˢ
          (Finset.univ : Finset (Fin m)) := by
      ext ⟨c, r⟩
      simp
    rw [hprod, Finset.card_product, Finset.card_fin]
    congr 1
    have hsum :
        (Finset.univ.filter fun c : Fin q ⊕ Fin p ↦
          Sum.elim X.daughter X.mother c ∈ P.signalingRegion) =
        (Finset.univ.filter fun i : Fin q ↦ X.daughter i ∈ P.signalingRegion).disjSum
          (Finset.univ.filter fun j : Fin p ↦ X.mother j ∈ P.signalingRegion) := by
      ext (i | j) <;> simp
    rw [hsum, Finset.card_disjSum]
  rw [hcard_eq]
  push_cast
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  rw [mul_comm _ (m : ℝ), mul_div_mul_left _ _ hm_ne]

/-- **Velocity invariance on the clustered subspace**: for $m \ge 1$, every cell in the embedded
population `embedClusterToCells m X` moves with the exact cluster velocity of its cluster phase. -/
@[simp]
theorem cellVelocity_embedClusterToCells (P : RegionParams) (ρ : ℝ → ℝ) {p q m : ℕ}
    (hm : 1 ≤ m) (X : ClusterState p q) (k : Fin (m * (p + q))) :
    cellVelocity P ρ (embedClusterToCells m X) k =
      clusterPointVelocity P ρ X (embedClusterToCells m X k) := by
  classical
  simp only [cellVelocity_def, clusterPointVelocity_def,
    cellSignalingFraction_embedClusterToCells P hm X]

/-! ### Section 2.3: Poincaré Section, Return Shifts, and Linear Stability -/

/-- A clustered configuration `X` lies on the Poincaré section $\Sigma = \{M_1 = g\}$ when its
first mother cluster sits at $g$. -/
@[expose] def onPoincareSection {p q : ℕ} (hp : 0 < p) (g : ℝ) (X : ClusterState p q) : Prop :=
  X.mother ⟨0, hp⟩ = g

/-- The Poincaré section $\Sigma = \{X \in \mathrm{ClusterState}\; p\; q \mid M_1 = g\}$. -/
@[expose] def poincareSection {p q : ℕ} (hp : 0 < p) (g : ℝ) : Set (ClusterState p q) :=
  {X | onPoincareSection hp g X}

/-- Definitional unfolding of `onPoincareSection`. -/
theorem onPoincareSection_def {p q : ℕ} (hp : 0 < p) (g : ℝ) (X : ClusterState p q) :
    onPoincareSection hp g X = (X.mother ⟨0, hp⟩ = g) := rfl

/-- Membership characterization for `poincareSection`. -/
@[simp, grind =]
theorem mem_poincareSection_iff {p q : ℕ} (hp : 0 < p) (g : ℝ) {X : ClusterState p q} :
    X ∈ poincareSection hp g ↔ X.mother ⟨0, hp⟩ = g := Iff.rfl

/-- Partial return coordinate re-indexing $F_{\mathbf{f}}$ for the fixed clustered model
$\mathbf{C_f}$ at return time $t^*_{\mathbf{f}}$ where $M_p(t^*_{\mathbf{f}}) = 1 \sim g$:
$(D_q, D_1, \dots, D_{q-1})$ and $(g, M_1, \dots, M_{p-1})$. -/
@[expose] def fixedReturnCoords (g : ℝ) {p q : ℕ} (X : ClusterState p q) : ClusterState p q where
  daughter i :=
    if _h : i.val = 0 then
      if _hq : 0 < q then X.daughter ⟨q - 1, by omega⟩ else 0
    else
      X.daughter ⟨i.val - 1, by omega⟩
  mother j :=
    if _h : j.val = 0 then g else X.mother ⟨j.val - 1, by omega⟩

@[simp]
theorem fixedReturnCoords_daughter_apply (g : ℝ) {p q : ℕ} (X : ClusterState p q) (i : Fin q) :
    (fixedReturnCoords g X).daughter i =
      if _h : i.val = 0 then X.daughter ⟨q - 1, by have := i.isLt; omega⟩
      else X.daughter ⟨i.val - 1, by omega⟩ := by
  have hq : 0 < q := Nat.zero_lt_of_lt i.isLt
  simp [fixedReturnCoords, hq]

@[simp]
theorem fixedReturnCoords_mother_apply (g : ℝ) {p q : ℕ} (X : ClusterState p q) (j : Fin p) :
    (fixedReturnCoords g X).mother j =
      if _h : j.val = 0 then g else X.mother ⟨j.val - 1, by omega⟩ := rfl

/-- Partial return coordinate re-indexing $F_{\mathbf{s}}$ for the switching clustered model
$\mathbf{C_s}$ at return time $t^*_{\mathbf{s}}$ where $D_q(t^*_{\mathbf{s}}) = 1$:
$(M_p, D_1, \dots, D_{q-1})$ and $(g, M_1, \dots, M_{p-1})$. -/
@[expose] def switchingReturnCoords (g : ℝ) {p q : ℕ} (X : ClusterState p q) :
    ClusterState p q where
  daughter i :=
    if _h : i.val = 0 then
      if _hp : 0 < p then X.mother ⟨p - 1, by omega⟩ else 0
    else
      X.daughter ⟨i.val - 1, by omega⟩
  mother j :=
    if _h : j.val = 0 then g else X.mother ⟨j.val - 1, by omega⟩

@[simp]
theorem switchingReturnCoords_daughter_apply (g : ℝ) {p q : ℕ} (X : ClusterState p q)
    (i : Fin q) :
    (switchingReturnCoords g X).daughter i =
      if _h : i.val = 0 then
        if _hp : 0 < p then X.mother ⟨p - 1, by omega⟩ else 0
      else X.daughter ⟨i.val - 1, by omega⟩ := rfl

@[simp]
theorem switchingReturnCoords_mother_apply (g : ℝ) {p q : ℕ} (X : ClusterState p q) (j : Fin p) :
    (switchingReturnCoords g X).mother j =
      if _h : j.val = 0 then g else X.mother ⟨j.val - 1, by omega⟩ := rfl

/-- Cyclic forward shift $i \mapsto (i + 1) \bmod n$ on `Fin n`. -/
def cyclicShiftPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  invFun i := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  left_inv i := by
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    apply Fin.ext
    dsimp only
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt i.isLt) with hlt | heq
    · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod, show i.val + 1 + n - 1 = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · have h1 : i.val + 1 = n := by omega
      rw [h1, Nat.mod_self, zero_add, ← heq, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    apply Fin.ext
    dsimp only
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · rw [hi0, zero_add]
      have hmod : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod, show n - 1 + 1 = n by omega, Nat.mod_self]
    · have hlt : i.val - 1 < n := by have := i.isLt; omega
      have hsub : i.val + n - 1 = (i.val - 1) + n := by omega
      have hmod : (i.val - 1) % n = i.val - 1 := Nat.mod_eq_of_lt hlt
      rw [hsub, Nat.add_mod_right, hmod,
        show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]

/-- Iterating `cyclicShiftPerm n` $k$ times shifts the index by $+ k \pmod n$. -/
theorem cyclicShiftPerm_iterate_val {n : ℕ} (k : ℕ) (i : Fin n) :
    ((cyclicShiftPerm n)^[k] i).val = (i.val + k) % n := by
  induction k generalizing i with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    dsimp [cyclicShiftPerm]
    rw [Nat.mod_add_mod, ← add_assoc, add_right_comm i.val 1 k]

/-- Whenever $n \mid k$, iterating `cyclicShiftPerm n` $k$ times returns every element of `Fin n`
to itself. -/
theorem cyclicShiftPerm_iterate_of_dvd {n k : ℕ} (hdvd : n ∣ k) :
    ((cyclicShiftPerm n : Fin n → Fin n)^[k]) = id := by
  funext i
  obtain ⟨m, rfl⟩ := hdvd
  apply Fin.ext
  rw [cyclicShiftPerm_iterate_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt, id_eq]

/-- Cluster index permutation induced by one application of $F_{\mathbf{f}}$ on a mode $p:q$ PCS
under the fixed model $\mathbf{C_f}$: the $q$ daughter clusters cycle with period $q$ and the $p$
mother clusters cycle with period $p$. -/
def fixedIndexShift (p q : ℕ) : Equiv.Perm (Fin q × Fin p) :=
  (cyclicShiftPerm q).prodCongr (cyclicShiftPerm p)

/-- Under the fixed cluster model $\mathbf{C_f}$, iterating the partial return shift
$F_{\mathbf{f}}$ $\mathrm{lcm}(p, q)$ times returns all $q$ daughter clusters and all $p$ mother
clusters to their original positions. -/
@[simp]
theorem fixedIndexShift_iterate_lcm (p q : ℕ) :
    ((fixedIndexShift p q : Fin q × Fin p → Fin q × Fin p)^[Nat.lcm p q]) = id := by
  funext ⟨i, j⟩
  have hiter : ∀ k : ℕ, ((fixedIndexShift p q)^[k] (i, j)) =
      ((cyclicShiftPerm q)^[k] i, (cyclicShiftPerm p)^[k] j) := by
    intro k
    induction k generalizing i j with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ih ((cyclicShiftPerm q) i) ((cyclicShiftPerm p) j)
  rw [hiter, cyclicShiftPerm_iterate_of_dvd (Nat.dvd_lcm_right p q),
    cyclicShiftPerm_iterate_of_dvd (Nat.dvd_lcm_left p q)]
  rfl

/-- Pointwise form of `fixedIndexShift_iterate_lcm`. -/
theorem fixedIndexShift_iterate_lcm_apply (p q : ℕ) (idx : Fin q × Fin p) :
    (fixedIndexShift p q)^[Nat.lcm p q] idx = idx :=
  congrFun (fixedIndexShift_iterate_lcm p q) idx

/-- Cluster index permutation induced by one application of $F_{\mathbf{s}}$ on a mode $p:q$ PCS
under the switching model $\mathbf{C_s}$: all $p + q$ clusters cycle together in a single
$(p + q)$-cycle. -/
def switchingIndexShift (p q : ℕ) : Equiv.Perm (Fin (p + q)) :=
  cyclicShiftPerm (p + q)

/-- Under the switching cluster model $\mathbf{C_s}$, iterating the partial return shift
$F_{\mathbf{s}}$ $p + q$ times returns every cluster to its original position. -/
@[simp]
theorem switchingIndexShift_iterate_add (p q : ℕ) :
    ((switchingIndexShift p q : Fin (p + q) → Fin (p + q))^[p + q]) = id :=
  cyclicShiftPerm_iterate_of_dvd dvd_rfl

/-- Pointwise form of `switchingIndexShift_iterate_add`. -/
theorem switchingIndexShift_iterate_add_apply (p q : ℕ) (idx : Fin (p + q)) :
    (switchingIndexShift p q)^[p + q] idx = idx :=
  congrFun (switchingIndexShift_iterate_add p q) idx

/-- A Poincaré map Jacobian matrix $J \in M_d(\mathbb{R})$ is locally asymptotically stable if
every complex root $z \in \mathbb{C}$ of its characteristic polynomial satisfies $\|z\| < 1$. -/
@[expose] def IsJacobianAsymptoticallyStable {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ z : ℂ, aeval z J.charpoly = 0 → ‖z‖ < 1

/-- A Poincaré map Jacobian matrix $J \in M_d(\mathbb{R})$ is unstable if its characteristic
polynomial has a complex root $z \in \mathbb{C}$ with $\|z\| > 1$. -/
@[expose] def IsJacobianUnstable {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ z : ℂ, aeval z J.charpoly = 0 ∧ 1 < ‖z‖

/-- Definitional unfolding of `IsJacobianAsymptoticallyStable`. -/
theorem isJacobianAsymptoticallyStable_def {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) :
    IsJacobianAsymptoticallyStable J = (∀ z : ℂ, aeval z J.charpoly = 0 → ‖z‖ < 1) := rfl

/-- Characterization of `IsJacobianAsymptoticallyStable`. -/
@[grind =]
theorem isJacobianAsymptoticallyStable_iff {d : ℕ} {J : Matrix (Fin d) (Fin d) ℝ} :
    IsJacobianAsymptoticallyStable J ↔ ∀ z : ℂ, aeval z J.charpoly = 0 → ‖z‖ < 1 := Iff.rfl

/-- Definitional unfolding of `IsJacobianUnstable`. -/
theorem isJacobianUnstable_def {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) :
    IsJacobianUnstable J = (∃ z : ℂ, aeval z J.charpoly = 0 ∧ 1 < ‖z‖) := rfl

/-- Characterization of `IsJacobianUnstable`. -/
@[grind =]
theorem isJacobianUnstable_iff {d : ℕ} {J : Matrix (Fin d) (Fin d) ℝ} :
    IsJacobianUnstable J ↔ ∃ z : ℂ, aeval z J.charpoly = 0 ∧ 1 < ‖z‖ := Iff.rfl

/-- An asymptotically stable Jacobian matrix cannot be unstable. -/
theorem not_isJacobianUnstable_of_isJacobianAsymptoticallyStable {d : ℕ}
    {J : Matrix (Fin d) (Fin d) ℝ} (hJ : IsJacobianAsymptoticallyStable J) :
    ¬ IsJacobianUnstable J := by
  rintro ⟨z, hz, hgt⟩
  exact (hJ z hz).not_gt hgt

/-- Two-coordinate real vector `(a, b) : Fin 2 → ℝ`. -/
@[expose] def pairVec (a b : ℝ) : Fin 2 → ℝ := fun i ↦ if i = 0 then a else b

/-- Definitional unfolding of `pairVec`. -/
theorem pairVec_def (a b : ℝ) :
    pairVec a b = fun i ↦ if i = 0 then a else b := rfl

/-- Coordinate evaluation of `pairVec`. -/
theorem pairVec_apply (a b : ℝ) (i : Fin 2) :
    pairVec a b i = if i = 0 then a else b := rfl

@[simp]
theorem pairVec_zero (a b : ℝ) : pairVec a b 0 = a := rfl

@[simp]
theorem pairVec_one (a b : ℝ) : pairVec a b 1 = b := by
  simp [pairVec]

/-- Coordinatewise extensionality for `Fin 2 → ℝ`. -/
theorem fin2_ext {x y : Fin 2 → ℝ} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x = y := by
  ext i
  fin_cases i <;> assumption

/-! ### Section 2.4: Threshold Events and Phase Metric -/

/-- The five threshold events of a daughter cluster trajectory $D(t) = (D_1(t), \dots, D_q(t))$:
crossing $s_1$, $s_2$, $r_1$, $r_2$, or the division threshold $1$. -/
inductive ClusterEvent
  | s₁
  | s₂
  | r₁
  | r₂
  | one
  deriving DecidableEq, Repr

namespace ClusterEvent

/-- Phase threshold in $(0, 1]$ corresponding to a `ClusterEvent`. -/
@[expose] def threshold (P : RegionParams) : ClusterEvent → ℝ
  | .s₁ => P.s₁
  | .s₂ => P.s₂
  | .r₁ => P.r₁
  | .r₂ => P.r₂
  | .one => 1

@[simp]
theorem threshold_s₁ (P : RegionParams) : ClusterEvent.s₁.threshold P = P.s₁ := rfl

@[simp]
theorem threshold_s₂ (P : RegionParams) : ClusterEvent.s₂.threshold P = P.s₂ := rfl

@[simp]
theorem threshold_r₁ (P : RegionParams) : ClusterEvent.r₁.threshold P = P.r₁ := rfl

@[simp]
theorem threshold_r₂ (P : RegionParams) : ClusterEvent.r₂.threshold P = P.r₂ := rfl

@[simp]
theorem threshold_one (P : RegionParams) : ClusterEvent.one.threshold P = 1 := rfl

/-- Every event threshold lies in $(0, 1]$. -/
theorem threshold_mem_Ioc (P : RegionParams) (e : ClusterEvent) :
    e.threshold P ∈ Set.Ioc (0 : ℝ) 1 := by
  cases e
  · exact ⟨P.s₁_pos, P.s₁_lt_one.le⟩
  · exact ⟨P.s₂_pos, P.s₂_lt_one.le⟩
  · exact ⟨P.r₁_pos, P.r₁_lt_one.le⟩
  · exact ⟨P.r₂_pos, P.r₂_lt_one.le⟩
  · exact ⟨zero_lt_one, le_rfl⟩

/-- Because $0 < s_1 < s_2 < r_1 < r_2 < 1$, the threshold map is injective. -/
theorem threshold_injective (P : RegionParams) :
    Function.Injective (ClusterEvent.threshold P) := by
  intro e₁ e₂ h
  cases e₁ <;> cases e₂ <;> simp only [threshold] at h <;>
    first | rfl | linarith [P.s₁_lt_s₂, P.s₂_lt_r₁, P.r₁_lt_r₂, P.r₂_lt_one]

end ClusterEvent

/-- Event `e` occurs at time `t` along the daughter cluster trajectory `D : ℝ → Fin q → ℝ` when
some daughter cluster $D_i(t)$ attains `e.threshold P`. -/
@[expose] def OccursAtEvent (P : RegionParams) {q : ℕ} (D : ℝ → Fin q → ℝ)
    (e : ClusterEvent) (t : ℝ) : Prop :=
  ∃ i : Fin q, D t i = e.threshold P

/-- Definitional unfolding of `OccursAtEvent`. -/
theorem occursAtEvent_def (P : RegionParams) {q : ℕ} (D : ℝ → Fin q → ℝ)
    (e : ClusterEvent) (t : ℝ) :
    OccursAtEvent P D e t = (∃ i : Fin q, D t i = e.threshold P) := rfl

/-- Characterization of `OccursAtEvent`. -/
@[grind =]
theorem occursAtEvent_iff {P : RegionParams} {q : ℕ} {D : ℝ → Fin q → ℝ}
    {e : ClusterEvent} {t : ℝ} :
    OccursAtEvent P D e t ↔ ∃ i : Fin q, D t i = e.threshold P := Iff.rfl

/-- The canonical 5-event sequence $\mathbf{r_1 s_1 r_2 s_2 1}$ analyzed for mode $1:2$ and
mode $p:q$ PCS trajectories. -/
@[expose] def canonicalEventOrder : List ClusterEvent :=
  [.r₁, .s₁, .r₂, .s₂, .one]

/-- Definitional unfolding of `canonicalEventOrder`. -/
theorem canonicalEventOrder_def :
    canonicalEventOrder = [.r₁, .s₁, .r₂, .s₂, .one] := rfl

@[simp]
theorem canonicalEventOrder_length : canonicalEventOrder.length = 5 := rfl

theorem canonicalEventOrder_nodup : canonicalEventOrder.Nodup := by decide

/-- A daughter cluster trajectory `D` follows the ordered sequence of `events` at `times` when
`times` is strictly increasing and each event occurs at its corresponding time. -/
@[expose] def FollowsEventOrder (P : RegionParams) {q : ℕ} (D : ℝ → Fin q → ℝ)
    (events : List ClusterEvent) (times : List ℝ) : Prop :=
  List.IsChain (· < ·) times ∧ List.Forall₂ (OccursAtEvent P D) events times

/-- Definitional unfolding of `FollowsEventOrder`. -/
theorem followsEventOrder_def (P : RegionParams) {q : ℕ} (D : ℝ → Fin q → ℝ)
    (events : List ClusterEvent) (times : List ℝ) :
    FollowsEventOrder P D events times =
      (List.IsChain (· < ·) times ∧ List.Forall₂ (OccursAtEvent P D) events times) := rfl

/-- Characterization of `FollowsEventOrder`. -/
@[grind =]
theorem followsEventOrder_iff {P : RegionParams} {q : ℕ} {D : ℝ → Fin q → ℝ}
    {events : List ClusterEvent} {times : List ℝ} :
    FollowsEventOrder P D events times ↔
      List.IsChain (· < ·) times ∧ List.Forall₂ (OccursAtEvent P D) events times := Iff.rfl

/-- If `FollowsEventOrder P D events times`, then `events` and `times` have the same length. -/
theorem FollowsEventOrder.length_eq {P : RegionParams} {q : ℕ} {D : ℝ → Fin q → ℝ}
    {events : List ClusterEvent} {times : List ℝ}
    (h : FollowsEventOrder P D events times) :
    events.length = times.length :=
  h.2.length_eq

/-- $\ell^1$ phase distance between two $(p, q)$ cluster configurations. -/
@[expose] def clusterDist {p q : ℕ} (X Y : ClusterState p q) : ℝ :=
  (∑ i : Fin q, |X.daughter i - Y.daughter i|) +
    (∑ j : Fin p, |X.mother j - Y.mother j|)

/-- Definitional unfolding of `clusterDist`. -/
theorem clusterDist_def {p q : ℕ} (X Y : ClusterState p q) :
    clusterDist X Y =
      (∑ i : Fin q, |X.daughter i - Y.daughter i|) +
        (∑ j : Fin p, |X.mother j - Y.mother j|) := rfl

@[simp]
theorem clusterDist_self {p q : ℕ} (X : ClusterState p q) : clusterDist X X = 0 := by
  simp [clusterDist]

theorem clusterDist_nonneg {p q : ℕ} (X Y : ClusterState p q) : 0 ≤ clusterDist X Y :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem clusterDist_comm {p q : ℕ} (X Y : ClusterState p q) :
    clusterDist X Y = clusterDist Y X := by
  simp only [clusterDist, abs_sub_comm]

end Papers.arxiv_2608_03604
