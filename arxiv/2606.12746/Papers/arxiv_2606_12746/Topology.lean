module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Constructive Notes
   on Locally Convex Spaces", arXiv:2606.12746, https://arxiv.org/abs/2606.12746. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import Mathlib.Analysis.LocallyConvex.PointwiseConvergence
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Locally Convex Topologies, F-Balls, Continuity, and Canonical Examples

Formalizes the Section 2 foundations of Douglas S. Bridges, *Constructive Notes on Locally Convex
Spaces* (`arXiv:2606.12746`), built directly on `Mathlib.Analysis.LocallyConvex.WithSeminorms`
and Mathlib's canonical operator and dual spaces.

## Main declarations

- **F-balls, separation, closure, separability, boundedness, and continuity**:
  `LocallyConvex.openFBall`, `LocallyConvex.closedFBall`, `LocallyConvex.IsSeparating`,
  `LocallyConvex.isSeparating_iff_t1Space`, `LocallyConvex.fClosure`,
  `LocallyConvex.fClosure_eq_closure`, `LocallyConvex.IsLCClosed`, `LocallyConvex.IsLCDense`,
  `LocallyConvex.IsLCSeparable`, `LocallyConvex.isLCSeparable_univ_iff_separableSpace`,
  `LocallyConvex.IsLCBounded`, `LocallyConvex.isLCBounded_iff_isVonNBounded`,
  `LocallyConvex.IsContinuousWithinAt`, `LocallyConvex.IsUniformlyContinuousOn`.
- **Distance and locatedness**: `LocallyConvex.fDist`, `LocallyConvex.fDist_le_add_fDist`,
  `LocallyConvex.IsFLocated`, `LocallyConvex.IsLocatedOn`, `LocallyConvex.IsLocated`.
- **Canonical Section 2 examples**: `LocallyConvex.unitNormFamily`,
  `LocallyConvex.sotSeminormFamily`, `LocallyConvex.weakStarSeminormFamily`,
  `LocallyConvex.wotSeminormFamily`, together with `WithSeminorms` and `IsSeparating` proofs.
- **Section 2 propositions**: `LocallyConvex.uniformContinuous_sum_seminorm_sub` and
  `LocallyConvex.uniformContinuous_seminorm` (Proposition `jan22p2`), and
  `LocallyConvex.linearMap_continuous_tfae` (Proposition `jan20p1`).

## Source correspondence

- `locally_convex_spaces_110626.tex`, Section 2:
  - Open/closed $F$-balls, separating seminorms, closure, closed, dense, and bounded sets
    (lines 135–185).
  - Canonical locally convex spaces: normed spaces, $\mathbb{R}/\mathbb{C}$, $\mathcal{B}(X, Y)$
    with strong operator topology, $X^*$ with weak$^*$ topology, and $\mathcal{B}(H)$ with weak
    operator topology (lines 186–220).
  - Pointwise and uniform continuity (lines 222–233), distance $\rho^F(x, S)$ and locatedness
    (lines 320–326, 622–632).
  - Proposition `\ref{jan22p2}` (lines 235–253): `LocallyConvex.uniformContinuous_sum_seminorm_sub`.
  - Proposition `\ref{jan20p1}` (lines 267–310): `LocallyConvex.linearMap_continuous_tfae`.

## Formalization notes

- In Section 2 (lines 174–175), $\tau_X$ is described as finite unions of open $F$-balls rather
  than arbitrary unions; here the locally convex topology is modeled by Mathlib's `WithSeminorms`.
- In Section 2 (lines 182–184), boundedness uses $\exists F$ rather than $\forall F$; here
  `LocallyConvex.IsLCBounded` quantifies over all nonempty finite $F$, matching von Neumann
  boundedness (`LocallyConvex.isLCBounded_iff_isVonNBounded`).
- In Section 2 (lines 228–229, 233) and equation `(30a)` of Proposition `\ref{jan20p1}`
  (line 283), $\sum_{j \in J}$ is written for $\sum_{j \in G}$; our definitions and
  `linearMap_continuous_tfae` use the finite subset `G`.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace Pointwise Uniformity

namespace Papers.arxiv_2606_12746.LocallyConvex

section BasicDefs

variable {𝕜 X ι : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
variable (p : SeminormFamily 𝕜 X ι)

/-- The open `F`-ball centered at `x₀` of radius `r`: `{ x | ∑ i ∈ F, p i (x - x₀) < r }`. -/
def openFBall (F : Finset ι) (x₀ : X) (r : ℝ) : Set X :=
  { x : X | ∑ i ∈ F, p i (x - x₀) < r }

/-- Definitional unfolding of `LocallyConvex.openFBall`. -/
theorem openFBall_def (F : Finset ι) (x₀ : X) (r : ℝ) :
    openFBall p F x₀ r = { x : X | ∑ i ∈ F, p i (x - x₀) < r } := rfl

/-- Membership characterization for `LocallyConvex.openFBall`. -/
@[simp, grind =]
theorem mem_openFBall_iff (F : Finset ι) (x₀ x : X) (r : ℝ) :
    x ∈ openFBall p F x₀ r ↔ ∑ i ∈ F, p i (x - x₀) < r := Iff.rfl

/-- The closed `F`-ball centered at `x₀` of radius `r`: `{ x | ∑ i ∈ F, p i (x - x₀) ≤ r }`. -/
def closedFBall (F : Finset ι) (x₀ : X) (r : ℝ) : Set X :=
  { x : X | ∑ i ∈ F, p i (x - x₀) ≤ r }

/-- Definitional unfolding of `LocallyConvex.closedFBall`. -/
theorem closedFBall_def (F : Finset ι) (x₀ : X) (r : ℝ) :
    closedFBall p F x₀ r = { x : X | ∑ i ∈ F, p i (x - x₀) ≤ r } := rfl

/-- Membership characterization for `LocallyConvex.closedFBall`. -/
@[simp, grind =]
theorem mem_closedFBall_iff (F : Finset ι) (x₀ x : X) (r : ℝ) :
    x ∈ closedFBall p F x₀ r ↔ ∑ i ∈ F, p i (x - x₀) ≤ r := Iff.rfl

/-- Every open `F`-ball is contained in the closed `F`-ball of the same center and radius. -/
theorem openFBall_subset_closedFBall (F : Finset ι) (x₀ : X) (r : ℝ) :
    openFBall p F x₀ r ⊆ closedFBall p F x₀ r :=
  fun _ hx ↦ (mem_closedFBall_iff ..).mpr ((mem_openFBall_iff ..).mp hx).le

/-- The center `x₀` belongs to `openFBall p F x₀ r` whenever `0 < r`. -/
theorem mem_openFBall_self (F : Finset ι) (x₀ : X) {r : ℝ} (hr : 0 < r) :
    x₀ ∈ openFBall p F x₀ r := by
  simp [hr]

/-- The center `x₀` belongs to `closedFBall p F x₀ r` whenever `0 ≤ r`. -/
theorem mem_closedFBall_self (F : Finset ι) (x₀ : X) {r : ℝ} (hr : 0 ≤ r) :
    x₀ ∈ closedFBall p F x₀ r := by
  simp [hr]

/-- A family of seminorms is separating if `x ≠ 0 ↔ ∃ i, 0 < p i x`. -/
def IsSeparating : Prop :=
  ∀ x : X, x ≠ 0 ↔ ∃ i : ι, 0 < p i x

/-- Definitional unfolding of `LocallyConvex.IsSeparating`. -/
theorem isSeparating_def :
    IsSeparating p = ∀ x : X, x ≠ 0 ↔ ∃ i : ι, 0 < p i x := rfl

/-- Characterization of `LocallyConvex.IsSeparating`. -/
@[simp, grind =]
theorem isSeparating_iff :
    IsSeparating p ↔ ∀ x : X, x ≠ 0 → ∃ i : ι, p i x ≠ 0 := by
  refine ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨i, hi⟩ := (h x).mp hx
    exact ⟨i, hi.ne'⟩
  · refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ h0 ↦ ?_⟩
    · obtain ⟨i, hi⟩ := h x hx
      exact ⟨i, lt_of_le_of_ne (apply_nonneg _ _) hi.symm⟩
    · simp [h0] at hi

/-- The closure `S^c` of a subset `S ⊆ X` via open `F`-balls. -/
def fClosure (S : Set X) : Set X :=
  { x : X | ∀ F : Finset ι, F.Nonempty → ∀ r > (0 : ℝ), (S ∩ openFBall p F x r).Nonempty }

/-- Definitional unfolding of `LocallyConvex.fClosure`. -/
theorem fClosure_def (S : Set X) :
    fClosure p S =
      { x : X | ∀ F : Finset ι, F.Nonempty → ∀ r > (0 : ℝ), (S ∩ openFBall p F x r).Nonempty } :=
  rfl

/-- Membership characterization for `LocallyConvex.fClosure`. -/
@[simp, grind =]
theorem mem_fClosure_iff (S : Set X) (x : X) :
    x ∈ fClosure p S ↔
      ∀ F : Finset ι, F.Nonempty → ∀ r > (0 : ℝ), (S ∩ openFBall p F x r).Nonempty :=
  Iff.rfl

/-- Every set is contained in its `F`-ball closure. -/
theorem subset_fClosure (S : Set X) : S ⊆ fClosure p S :=
  fun x hx F _ _ hr ↦ ⟨x, hx, mem_openFBall_self p F x hr⟩

/-- A subset `S ⊆ X` is closed if `S = S^c`. -/
def IsLCClosed (S : Set X) : Prop :=
  S = fClosure p S

/-- Definitional unfolding of `LocallyConvex.IsLCClosed`. -/
theorem isLCClosed_def (S : Set X) : IsLCClosed p S = (S = fClosure p S) := rfl

/-- Characterization of `LocallyConvex.IsLCClosed`. -/
@[simp, grind =]
theorem isLCClosed_iff (S : Set X) : IsLCClosed p S ↔ fClosure p S ⊆ S :=
  ⟨fun h ↦ h ▸ Subset.rfl, fun h ↦ Subset.antisymm (subset_fClosure p S) h⟩

/-- A subset `S ⊆ X` is dense in `X` if `S^c = Set.univ`. -/
def IsLCDense (S : Set X) : Prop :=
  fClosure p S = Set.univ

/-- Definitional unfolding of `LocallyConvex.IsLCDense`. -/
theorem isLCDense_def (S : Set X) : IsLCDense p S = (fClosure p S = Set.univ) := rfl

/-- Characterization of `LocallyConvex.IsLCDense`. -/
@[simp, grind =]
theorem isLCDense_iff (S : Set X) : IsLCDense p S ↔ ∀ x : X, x ∈ fClosure p S :=
  Set.eq_univ_iff_forall

/-- A subset `S ⊆ X` is separable in `(X, p)` if it contains a countable subset `D` whose
`F`-closure covers `S`. -/
def IsLCSeparable (S : Set X) : Prop :=
  ∃ D ⊆ S, D.Countable ∧ S ⊆ fClosure p D

/-- Definitional unfolding of `LocallyConvex.IsLCSeparable`. -/
theorem isLCSeparable_def (S : Set X) :
    IsLCSeparable p S = ∃ D ⊆ S, D.Countable ∧ S ⊆ fClosure p D := rfl

/-- Characterization of `LocallyConvex.IsLCSeparable`. -/
@[simp, grind =]
theorem isLCSeparable_iff (S : Set X) :
    IsLCSeparable p S ↔ ∃ D ⊆ S, D.Countable ∧ ∀ x ∈ S, x ∈ fClosure p D :=
  ⟨fun ⟨D, hDS, hDc, hDf⟩ ↦ ⟨D, hDS, hDc, fun _ hx ↦ hDf hx⟩,
    fun ⟨D, hDS, hDc, hDf⟩ ↦ ⟨D, hDS, hDc, fun _ hx ↦ hDf _ hx⟩⟩

end BasicDefs

section BoundedAndContinuityDefs

variable {𝕜 𝕜₁ 𝕜₂ X Y ι ι' : Type*} [RCLike 𝕜] [RCLike 𝕜₁] [RCLike 𝕜₂]
  [AddCommGroup X] [Module 𝕜 X] [Module 𝕜₁ X] [AddCommGroup Y] [Module 𝕜₂ Y]

/-- A subset `S ⊆ X` is bounded in the locally convex space `(X, p)` if for every nonempty
finite `F ⊆ ι`, there exist `c > 0` and `r > 0` with `S ⊆ c • openFBall p F 0 r`. -/
def IsLCBounded (p : SeminormFamily 𝕜 X ι) (S : Set X) : Prop :=
  ∀ F : Finset ι, F.Nonempty → ∃ c > (0 : ℝ), ∃ r > (0 : ℝ),
    S ⊆ (c : 𝕜) • openFBall p F 0 r

/-- Definitional unfolding of `LocallyConvex.IsLCBounded`. -/
theorem isLCBounded_def (p : SeminormFamily 𝕜 X ι) (S : Set X) :
    IsLCBounded p S =
      ∀ F : Finset ι, F.Nonempty → ∃ c > (0 : ℝ), ∃ r > (0 : ℝ),
        S ⊆ (c : 𝕜) • openFBall p F 0 r :=
  rfl

/-- Characterization of `LocallyConvex.IsLCBounded` as uniform boundedness of each finite
seminorm sum on `S`. -/
theorem isLCBounded_iff_forall_exists_lt (p : SeminormFamily 𝕜 X ι) (S : Set X) :
    IsLCBounded p S ↔ ∀ F : Finset ι, F.Nonempty → ∃ M > (0 : ℝ), ∀ x ∈ S, ∑ i ∈ F, p i x < M := by
  refine ⟨fun h F hF ↦ ?_, fun h F hF ↦ ?_⟩
  · obtain ⟨c, hc, r, hr, hS⟩ := h F hF
    refine ⟨c * r, mul_pos hc hr, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := hS hx
    simp only [mem_openFBall_iff, sub_zero] at hy
    calc ∑ i ∈ F, p i ((c : 𝕜) • y)
        = ∑ i ∈ F, c * p i y := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hc]
      _ = c * ∑ i ∈ F, p i y := (Finset.mul_sum ..).symm
      _ < c * r := mul_lt_mul_of_pos_left hy hc
  · obtain ⟨M, hM, hS⟩ := h F hF
    refine ⟨1, one_pos, M, hM, fun x hx ↦ ?_⟩
    rw [RCLike.ofReal_one, one_smul, mem_openFBall_iff, sub_zero]
    exact hS x hx

/-- Pointwise continuity of `f : X → Y` on `S ⊆ X` at `a` in the `F`-ball sense. -/
def IsContinuousWithinAt (p : SeminormFamily 𝕜₁ X ι) (q : SeminormFamily 𝕜₂ Y ι')
    (f : X → Y) (S : Set X) (a : X) : Prop :=
  ∀ G : Finset ι', G.Nonempty → ∀ ε > (0 : ℝ),
    ∃ F : Finset ι, F.Nonempty ∧ ∃ δ > (0 : ℝ),
      ∀ x ∈ S, ∑ i ∈ F, p i (x - a) < δ → ∑ j ∈ G, q j (f x - f a) < ε

/-- Definitional unfolding of `LocallyConvex.IsContinuousWithinAt`. -/
theorem isContinuousWithinAt_def (p : SeminormFamily 𝕜₁ X ι) (q : SeminormFamily 𝕜₂ Y ι')
    (f : X → Y) (S : Set X) (a : X) :
    IsContinuousWithinAt p q f S a =
      ∀ G : Finset ι', G.Nonempty → ∀ ε > (0 : ℝ),
        ∃ F : Finset ι, F.Nonempty ∧ ∃ δ > (0 : ℝ),
          ∀ x ∈ S, ∑ i ∈ F, p i (x - a) < δ → ∑ j ∈ G, q j (f x - f a) < ε :=
  rfl

/-- Uniform continuity of `f : X → Y` on `S ⊆ X` in the `F`-ball sense. -/
def IsUniformlyContinuousOn (p : SeminormFamily 𝕜₁ X ι) (q : SeminormFamily 𝕜₂ Y ι')
    (f : X → Y) (S : Set X) : Prop :=
  ∀ G : Finset ι', G.Nonempty → ∀ ε > (0 : ℝ),
    ∃ F : Finset ι, F.Nonempty ∧ ∃ δ > (0 : ℝ),
      ∀ x ∈ S, ∀ y ∈ S, ∑ i ∈ F, p i (x - y) < δ → ∑ j ∈ G, q j (f x - f y) < ε

/-- Definitional unfolding of `LocallyConvex.IsUniformlyContinuousOn`. -/
theorem isUniformlyContinuousOn_def (p : SeminormFamily 𝕜₁ X ι) (q : SeminormFamily 𝕜₂ Y ι')
    (f : X → Y) (S : Set X) :
    IsUniformlyContinuousOn p q f S =
      ∀ G : Finset ι', G.Nonempty → ∀ ε > (0 : ℝ),
        ∃ F : Finset ι, F.Nonempty ∧ ∃ δ > (0 : ℝ),
          ∀ x ∈ S, ∀ y ∈ S, ∑ i ∈ F, p i (x - y) < δ → ∑ j ∈ G, q j (f x - f y) < ε :=
  rfl

/-- Uniform continuity on `S` implies pointwise continuity within `S` at every `a ∈ S`. -/
theorem IsUniformlyContinuousOn.isContinuousWithinAt {p : SeminormFamily 𝕜₁ X ι}
    {q : SeminormFamily 𝕜₂ Y ι'} {f : X → Y} {S : Set X}
    (hf : IsUniformlyContinuousOn p q f S) {a : X} (ha : a ∈ S) :
    IsContinuousWithinAt p q f S a := by
  intro G hG ε hε
  obtain ⟨F, hF, δ, hδ, h⟩ := hf G hG ε hε
  exact ⟨F, hF, δ, hδ, fun x hx hpx ↦ h x hx a ha hpx⟩

end BoundedAndContinuityDefs

section LocatedDefs

variable {𝕜 X ι : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
variable (p : SeminormFamily 𝕜 X ι)

/-- The `F`-distance `ρ^F(x, S) = inf { ∑ i ∈ F, p i (x - y) | y ∈ S }`. -/
noncomputable def fDist (F : Finset ι) (x : X) (S : Set X) : ℝ :=
  sInf ((fun y ↦ ∑ i ∈ F, p i (x - y)) '' S)

/-- Definitional unfolding of `LocallyConvex.fDist`. -/
theorem fDist_def (F : Finset ι) (x : X) (S : Set X) :
    fDist p F x S = sInf ((fun y ↦ ∑ i ∈ F, p i (x - y)) '' S) := rfl

/-- The `F`-distance `fDist p F x S` is always nonnegative. -/
theorem fDist_nonneg (F : Finset ι) (x : X) (S : Set X) : 0 ≤ fDist p F x S := by
  rw [fDist_def]
  exact Real.sInf_nonneg fun r ⟨y, _, hy⟩ ↦ hy ▸ Finset.sum_nonneg fun i _ ↦ apply_nonneg _ _

/-- For `y ∈ S`, `fDist p F x S ≤ ∑ i ∈ F, p i (x - y)`. -/
theorem fDist_le_of_mem {F : Finset ι} {x y : X} {S : Set X} (hy : y ∈ S) :
    fDist p F x S ≤ ∑ i ∈ F, p i (x - y) := by
  rw [fDist_def]
  refine csInf_le ⟨0, fun r ⟨z, _, hz⟩ ↦ hz ▸ Finset.sum_nonneg fun i _ ↦ apply_nonneg _ _⟩
    ⟨y, hy, rfl⟩

/-- When `x ∈ S`, the `F`-distance `fDist p F x S` vanishes. -/
theorem fDist_eq_zero_of_mem {F : Finset ι} {x : X} {S : Set X} (hx : x ∈ S) :
    fDist p F x S = 0 := by
  refine le_antisymm ?_ (fDist_nonneg p F x S)
  simpa using fDist_le_of_mem (x := x) p hx

/-- The image `{ ∑ i ∈ F, p i (x - y) | y ∈ S }` is bounded below by `0`. -/
theorem bddBelow_image_sum_sub (F : Finset ι) (x : X) (S : Set X) :
    BddBelow ((fun y ↦ ∑ i ∈ F, p i (x - y)) '' S) :=
  ⟨0, fun _ ⟨_, _, hz⟩ ↦ hz ▸ Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _⟩

/-- Triangle inequality for `ρ^F(·, K)`: `ρ^F(x, K) ≤ ∑ i ∈ F, p i (x - y) + ρ^F(y, K)` for
nonempty `K`. -/
theorem fDist_le_add_fDist {F : Finset ι} (x y : X) {K : Set X} (hK : K.Nonempty) :
    fDist p F x K ≤ ∑ i ∈ F, p i (x - y) + fDist p F y K := by
  rw [fDist_def, fDist_def, ← sub_le_iff_le_add']
  refine le_csInf (hK.image _) fun r ⟨z, hz, hr⟩ ↦ ?_
  rw [sub_le_iff_le_add', ← hr]
  calc sInf ((fun w ↦ ∑ i ∈ F, p i (x - w)) '' K)
      ≤ ∑ i ∈ F, p i (x - z) := fDist_le_of_mem p hz
    _ = ∑ i ∈ F, p i ((x - y) + (y - z)) := by simp [sub_add_sub_cancel]
    _ ≤ ∑ i ∈ F, (p i (x - y) + p i (y - z)) := Finset.sum_le_sum fun i _ ↦ map_add_le_add _ _ _
    _ = ∑ i ∈ F, p i (x - y) + ∑ i ∈ F, p i (y - z) := Finset.sum_add_distrib

private lemma nonempty_of_forall_isGLB {F : Finset ι} {S : Set X}
    (h : ∀ x : X, ∃ d : ℝ, IsGLB ((fun y ↦ ∑ i ∈ F, p i (x - y)) '' S) d) : S.Nonempty := by
  obtain ⟨d, hd⟩ := h 0
  by_contra hE
  rw [Set.not_nonempty_iff_eq_empty] at hE
  subst hE
  simp only [Set.image_empty, isGLB_empty_iff] at hd
  exact (lt_add_one d).not_ge (hd (d + 1))

/-- A subset `S ⊆ X` is `F`-located in `X` if `ρ^F(x, S)` exists as a GLB for every `x ∈ X`. -/
def IsFLocated (F : Finset ι) (S : Set X) : Prop :=
  ∀ x : X, ∃ d : ℝ, IsGLB ((fun y ↦ ∑ i ∈ F, p i (x - y)) '' S) d

/-- Definitional unfolding of `LocallyConvex.IsFLocated`. -/
theorem isFLocated_def (F : Finset ι) (S : Set X) :
    IsFLocated p F S = ∀ x : X, ∃ d : ℝ, IsGLB ((fun y ↦ ∑ i ∈ F, p i (x - y)) '' S) d := rfl

/-- Characterization of `LocallyConvex.IsFLocated`. -/
@[simp, grind =]
theorem isFLocated_iff (F : Finset ι) (S : Set X) :
    IsFLocated p F S ↔ ∀ x : X, IsGLB ((fun y ↦ ∑ i ∈ F, p i (x - y)) '' S) (fDist p F x S) := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ⟨fDist p F x S, h x⟩⟩
  have hne : S.Nonempty := nonempty_of_forall_isGLB p h
  have hd := (h x).choose_spec
  rw [fDist_def, hd.csInf_eq (hne.image _)]
  exact hd

/-- When `S` is `F`-located, `fDist p F x S` is a greatest lower bound for the `F`-distances
from `x` to points of `S`. -/
theorem isGLB_fDist_of_isFLocated {F : Finset ι} {S : Set X} (hS : IsFLocated p F S) (x : X) :
    IsGLB ((fun y ↦ ∑ i ∈ F, p i (x - y)) '' S) (fDist p F x S) :=
  (isFLocated_iff p F S).mp hS x

/-- In classical Dedekind-complete `ℝ`, `F`-locatedness of `S` holds if and only if `S` is
nonempty. -/
theorem isFLocated_iff_nonempty {F : Finset ι} {S : Set X} :
    IsFLocated p F S ↔ S.Nonempty :=
  ⟨nonempty_of_forall_isGLB p,
    fun hS x ↦ ⟨_, isGLB_csInf (hS.image _) (bddBelow_image_sum_sub p F x S)⟩⟩

/-- A subset `S ⊆ X` is located in `K` if `ρ^F(x, S)` exists for all nonempty finite `F` and
all `x ∈ K`. -/
def IsLocatedOn (S K : Set X) : Prop :=
  ∀ F : Finset ι, F.Nonempty → ∀ x ∈ K, ∃ d : ℝ, IsGLB ((fun y ↦ ∑ i ∈ F, p i (x - y)) '' S) d

/-- Definitional unfolding of `LocallyConvex.IsLocatedOn`. -/
theorem isLocatedOn_def (S K : Set X) :
    IsLocatedOn p S K =
      ∀ F : Finset ι, F.Nonempty → ∀ x ∈ K,
        ∃ d : ℝ, IsGLB ((fun y ↦ ∑ i ∈ F, p i (x - y)) '' S) d :=
  rfl

/-- Characterization of `LocallyConvex.IsLocatedOn`. -/
@[simp, grind =]
theorem isLocatedOn_iff (S K : Set X) :
    IsLocatedOn p S K ↔
      ∀ F : Finset ι, F.Nonempty → ∀ x ∈ K,
        IsGLB ((fun y ↦ ∑ i ∈ F, p i (x - y)) '' S) (fDist p F x S) := by
  refine ⟨fun h F hF x hx ↦ ?_, fun h F hF x hx ↦ ⟨fDist p F x S, h F hF x hx⟩⟩
  have hne : S.Nonempty := by
    obtain ⟨d, hd0⟩ := h F hF x hx
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    subst hE
    simp only [Set.image_empty, isGLB_empty_iff] at hd0
    exact (lt_add_one d).not_ge (hd0 (d + 1))
  have hd := (h F hF x hx).choose_spec
  rw [fDist_def, hd.csInf_eq (hne.image _)]
  exact hd

/-- A subset `S ⊆ X` is located in `X` if it is `F`-located for all nonempty finite `F ⊆ ι`. -/
def IsLocated (S : Set X) : Prop :=
  ∀ F : Finset ι, F.Nonempty → IsFLocated p F S

/-- Definitional unfolding of `LocallyConvex.IsLocated`. -/
theorem isLocated_def (S : Set X) :
    IsLocated p S = ∀ F : Finset ι, F.Nonempty → IsFLocated p F S := rfl

/-- Characterization of `LocallyConvex.IsLocated`. -/
@[simp, grind =]
theorem isLocated_iff (S : Set X) :
    IsLocated p S ↔ ∀ F : Finset ι, F.Nonempty → IsFLocated p F S := Iff.rfl

/-- Any subset located in `X` is located on any subset `K ⊆ X`. -/
theorem IsLocated.isLocatedOn {S : Set X} (hS : IsLocated p S) (K : Set X) :
    IsLocatedOn p S K := fun F hF x _ ↦ hS F hF x

end LocatedDefs

section TopologicalEquivalences

variable {𝕜 𝕜₁ 𝕜₂ X Y ι ι' : Type*} [RCLike 𝕜] [RCLike 𝕜₁] [RCLike 𝕜₂]
  [AddCommGroup X] [Module 𝕜 X] [Module 𝕜₁ X] [AddCommGroup Y] [Module 𝕜₂ Y]

/-- A seminorm family induces a `T₁` topology if and only if it is separating. -/
theorem isSeparating_iff_t1Space [TopologicalSpace X] {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) : IsSeparating p ↔ T1Space X := by
  rw [isSeparating_iff, hp.separating_iff_T1]

private lemma sum_le_card_mul_finsetSup {𝕜₀ E ι₀ : Type*} [NormedField 𝕜₀] [AddCommGroup E]
    [Module 𝕜₀ E] (p : SeminormFamily 𝕜₀ E ι₀) (F : Finset ι₀) (x : E) :
    ∑ i ∈ F, p i x ≤ (F.card : ℝ) * (F.sup p) x := by
  calc ∑ i ∈ F, p i x ≤ ∑ _ ∈ F, (F.sup p) x :=
        Finset.sum_le_sum fun i hi ↦ Seminorm.le_finset_sup_apply hi
    _ = (F.card : ℝ) * (F.sup p) x := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma finsetSup_le_sum_apply {𝕜₀ E ι₀ : Type*} [NormedField 𝕜₀] [AddCommGroup E]
    [Module 𝕜₀ E] (p : SeminormFamily 𝕜₀ E ι₀) (s : Finset ι₀) (v : E) :
    (s.sup p) v ≤ ∑ i ∈ s, p i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sup_insert, Seminorm.coe_sup, Pi.sup_apply, Finset.sum_insert has]
    exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ apply_nonneg _ _))
      (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))

private lemma openFBall_subset_finsetSup_ball {𝕜₀ E ι₀ : Type*} [NormedField 𝕜₀] [AddCommGroup E]
    [Module 𝕜₀ E] [Nonempty ι₀] (p : SeminormFamily 𝕜₀ E ι₀)
    (s : Finset ι₀) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ∃ F : Finset ι₀, F.Nonempty ∧ openFBall p F x₀ r ⊆ (s.sup p).ball x₀ r := by
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  · obtain ⟨i₀⟩ := ‹Nonempty ι₀›
    refine ⟨{i₀}, Finset.singleton_nonempty i₀, fun x _ ↦ ?_⟩
    simp [hr]
  · refine ⟨s, hs, fun x hx ↦ ?_⟩
    rw [mem_openFBall_iff] at hx
    rw [Seminorm.mem_ball]
    exact (finsetSup_le_sum_apply p s (x - x₀)).trans_lt hx

private lemma finsetSup_ball_subset_openFBall {𝕜₀ E ι₀ : Type*} [NormedField 𝕜₀] [AddCommGroup E]
    [Module 𝕜₀ E] (p : SeminormFamily 𝕜₀ E ι₀)
    {F : Finset ι₀} (hF : F.Nonempty) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), (F.sup p).ball x₀ δ ⊆ openFBall p F x₀ r := by
  have hcard : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  refine ⟨r / (F.card : ℝ), div_pos hr hcard, fun x hx ↦ ?_⟩
  rw [Seminorm.mem_ball] at hx
  rw [mem_openFBall_iff]
  calc ∑ i ∈ F, p i (x - x₀) ≤ (F.card : ℝ) * (F.sup p) (x - x₀) :=
        sum_le_card_mul_finsetSup p F (x - x₀)
    _ < (F.card : ℝ) * (r / (F.card : ℝ)) := mul_lt_mul_of_pos_left hx hcard
    _ = r := mul_div_cancel₀ r hcard.ne'

/-- Open `F`-balls around `x₀` form a neighborhood basis in a space with `WithSeminorms p`. -/
theorem mem_nhds_iff_openFBall {𝕜₀ E ι₀ : Type*} [NormedField 𝕜₀] [AddCommGroup E]
    [Module 𝕜₀ E] [TopologicalSpace E] [Nonempty ι₀] {p : SeminormFamily 𝕜₀ E ι₀}
    (hp : WithSeminorms p) (x₀ : E) (U : Set E) :
    U ∈ 𝓝 x₀ ↔ ∃ F : Finset ι₀, F.Nonempty ∧ ∃ r > (0 : ℝ), openFBall p F x₀ r ⊆ U := by
  rw [hp.mem_nhds_iff]
  refine ⟨fun ⟨s, r, hr, hU⟩ ↦ ?_, fun ⟨F, hF, r, hr, hU⟩ ↦ ?_⟩
  · obtain ⟨F, hF, hFU⟩ := openFBall_subset_finsetSup_ball p s x₀ hr
    exact ⟨F, hF, r, hr, hFU.trans hU⟩
  · obtain ⟨δ, hδ, hδF⟩ := finsetSup_ball_subset_openFBall p hF x₀ hr
    exact ⟨F, δ, hδ, hδF.trans hU⟩

private lemma univ_mem_nhds_of_isEmpty [TopologicalSpace Y] [IsEmpty ι']
    {q : SeminormFamily 𝕜₂ Y ι'} (hq : WithSeminorms q) (y₀ : Y) {V : Set Y} (hV : V ∈ 𝓝 y₀) :
    V = Set.univ := by
  rw [hq.mem_nhds_iff] at hV
  obtain ⟨s, r, hr, hsub⟩ := hV
  have hs : s = ∅ := Subsingleton.elim s ∅
  subst hs
  refine Set.eq_univ_of_univ_subset (Subset.trans (fun y _ ↦ ?_) hsub)
  simp [hr]

/-- Under `WithSeminorms p` with nonempty index set `ι`, `fClosure p S` coincides with the
topological closure `closure S`. -/
theorem fClosure_eq_closure [TopologicalSpace X] [Nonempty ι] {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) (S : Set X) : fClosure p S = closure S := by
  ext x
  rw [mem_fClosure_iff, mem_closure_iff_nhds]
  refine ⟨fun h U hU ↦ ?_, fun h F hF r hr ↦ ?_⟩
  · obtain ⟨F, hF, r, hr, hFU⟩ := (mem_nhds_iff_openFBall hp x U).mp hU
    rw [Set.inter_comm]
    exact (h F hF r hr).mono (Set.inter_subset_inter_right S hFU)
  · rw [Set.inter_comm]
    exact h (openFBall p F x r)
      ((mem_nhds_iff_openFBall hp x _).mpr ⟨F, hF, r, hr, Subset.rfl⟩)

/-- A subset `S ⊆ X` is closed in the `F`-ball sense if and only if it is topologically
closed. -/
theorem isLCClosed_iff_isClosed [TopologicalSpace X] [Nonempty ι] {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) (S : Set X) : IsLCClosed p S ↔ IsClosed S := by
  rw [isLCClosed_def, fClosure_eq_closure hp, eq_comm, closure_eq_iff_isClosed]

/-- A subset `S ⊆ X` is dense in the `F`-ball sense if and only if it is topologically dense. -/
theorem isLCDense_iff_dense [TopologicalSpace X] [Nonempty ι] {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) (S : Set X) : IsLCDense p S ↔ Dense S := by
  rw [isLCDense_def, fClosure_eq_closure hp, dense_iff_closure_eq]

/-- The ambient space `(X, p)` is separable in the `F`-ball sense if and only if `X` is a
separable topological space. -/
theorem isLCSeparable_univ_iff_separableSpace [TopologicalSpace X] [Nonempty ι]
    {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p) :
    IsLCSeparable p Set.univ ↔ TopologicalSpace.SeparableSpace X := by
  refine ⟨fun ⟨D, _, hDc, hDu⟩ ↦ ⟨⟨D, hDc, ?_⟩⟩, fun hsep ↦ ?_⟩
  · rw [dense_iff_closure_eq, ← fClosure_eq_closure hp]
    exact Set.eq_univ_of_univ_subset hDu
  · obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense X
    refine ⟨D, Set.subset_univ D, hDc, ?_⟩
    rw [fClosure_eq_closure hp, hDd.closure_eq]

/-- `IsLCBounded p S` coincides with Mathlib's von Neumann boundedness `Bornology.IsVonNBounded
𝕜 S`. -/
theorem isLCBounded_iff_isVonNBounded [TopologicalSpace X] {p : SeminormFamily 𝕜 X ι}
    (hp : WithSeminorms p) (S : Set X) : IsLCBounded p S ↔ Bornology.IsVonNBounded 𝕜 S := by
  rw [isLCBounded_iff_forall_exists_lt, hp.isVonNBounded_iff_seminorm_bounded]
  refine ⟨fun h i ↦ ?_, fun h F hF ↦ ?_⟩
  · obtain ⟨M, hM, hS⟩ := h {i} (Finset.singleton_nonempty i)
    exact ⟨M, hM, fun x hx ↦ by simpa using hS x hx⟩
  · choose r hr hS using h
    refine ⟨∑ i ∈ F, r i, Finset.sum_pos (fun i _ ↦ hr i) hF, fun x hx ↦ ?_⟩
    exact Finset.sum_lt_sum_of_nonempty hF fun i _ ↦ hS i x hx

/-- Continuity within `S` at `a` in the `F`-ball sense coincides with Mathlib's
`ContinuousWithinAt`. -/
theorem isContinuousWithinAt_iff_continuousWithinAt [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty ι] {p : SeminormFamily 𝕜₁ X ι} {q : SeminormFamily 𝕜₂ Y ι'}
    (hp : WithSeminorms p) (hq : WithSeminorms q) (f : X → Y) (S : Set X) (a : X) :
    IsContinuousWithinAt p q f S a ↔ ContinuousWithinAt f S a := by
  rcases isEmpty_or_nonempty ι' with hι' | hι'
  · refine ⟨fun _ ↦ ?_, fun _ G hG ↦ False.elim (hι'.false hG.choose)⟩
    intro V hV
    rw [Filter.mem_map, univ_mem_nhds_of_isEmpty hq (f a) hV, Set.preimage_univ]
    exact Filter.univ_mem
  · rw [ContinuousWithinAt, Filter.Tendsto]
    refine ⟨fun h V hV ↦ ?_, fun h G hG ε hε ↦ ?_⟩
    · rw [Filter.mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter]
      obtain ⟨G, hG, ε, hε, hGV⟩ := (mem_nhds_iff_openFBall hq (f a) V).mp hV
      obtain ⟨F, hF, δ, hδ, hFG⟩ := h G hG ε hε
      refine ⟨openFBall p F a δ,
        (mem_nhds_iff_openFBall hp a _).mpr ⟨F, hF, δ, hδ, Subset.rfl⟩, ?_⟩
      rintro x ⟨hxF, hxS⟩
      exact hGV (hFG x hxS hxF)
    · have hmem : f ⁻¹' openFBall q G (f a) ε ∈ 𝓝[S] a :=
        h ((mem_nhds_iff_openFBall hq (f a) _).mpr ⟨G, hG, ε, hε, Subset.rfl⟩)
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hmem
      obtain ⟨U, hU, hUS⟩ := hmem
      obtain ⟨F, hF, δ, hδ, hFU⟩ := (mem_nhds_iff_openFBall hp a U).mp hU
      exact ⟨F, hF, δ, hδ, fun x hxS hxF ↦ hUS ⟨hFU hxF, hxS⟩⟩

/-- Uniform continuity on `S` in the `F`-ball sense coincides with Mathlib's
`UniformContinuousOn`. -/
theorem isUniformlyContinuousOn_iff_uniformContinuousOn [UniformSpace X] [IsUniformAddGroup X]
    [UniformSpace Y] [IsUniformAddGroup Y] [Nonempty ι]
    {p : SeminormFamily 𝕜₁ X ι} {q : SeminormFamily 𝕜₂ Y ι'}
    (hp : WithSeminorms p) (hq : WithSeminorms q) (f : X → Y) (S : Set X) :
    IsUniformlyContinuousOn p q f S ↔ UniformContinuousOn f S := by
  have hUX : (𝓤 X).HasBasis (fun sr : Finset ι × ℝ ↦ sr.1.Nonempty ∧ 0 < sr.2)
      (fun sr ↦ (fun xy : X × X ↦ xy.2 - xy.1) ⁻¹' openFBall p sr.1 0 sr.2) := by
    have h0 : (𝓝 (0 : X)).HasBasis (fun sr : Finset ι × ℝ ↦ sr.1.Nonempty ∧ 0 < sr.2)
        (fun sr ↦ openFBall p sr.1 0 sr.2) := by
      refine ⟨fun U ↦ ?_⟩
      rw [mem_nhds_iff_openFBall hp 0 U]
      exact ⟨fun ⟨F, hF, r, hr, h⟩ ↦ ⟨⟨F, r⟩, ⟨hF, hr⟩, h⟩,
        fun ⟨⟨F, r⟩, ⟨hF, hr⟩, h⟩ ↦ ⟨F, hF, r, hr, h⟩⟩
    have hUeq : 𝓤 X = Filter.comap (fun xy : X × X ↦ xy.2 - xy.1) (𝓝 (0 : X)) :=
      uniformity_eq_comap_nhds_zero X
    rw [hUeq]
    exact h0.comap (fun xy : X × X ↦ xy.2 - xy.1)
  rw [UniformContinuousOn, Filter.tendsto_iff_comap]
  rcases isEmpty_or_nonempty ι' with hι' | hι'
  · refine ⟨fun _ ↦ ?_, fun _ G hG ↦ False.elim (hι'.false hG.choose)⟩
    have h𝓤Y : 𝓤 Y = ⊤ := by
      rw [eq_top_iff]
      intro V hV
      rw [uniformity_eq_comap_nhds_zero Y, Filter.mem_comap] at hV
      obtain ⟨U, hU, hUV⟩ := hV
      rw [univ_mem_nhds_of_isEmpty hq 0 hU, Set.preimage_univ, Set.univ_subset_iff] at hUV
      rw [Filter.mem_top, hUV]
    rw [h𝓤Y, Filter.comap_top]
    exact le_top
  · have hUY : (𝓤 Y).HasBasis (fun sr : Finset ι' × ℝ ↦ sr.1.Nonempty ∧ 0 < sr.2)
        (fun sr ↦ (fun xy : Y × Y ↦ xy.2 - xy.1) ⁻¹' openFBall q sr.1 0 sr.2) := by
      have h0 : (𝓝 (0 : Y)).HasBasis (fun sr : Finset ι' × ℝ ↦ sr.1.Nonempty ∧ 0 < sr.2)
          (fun sr ↦ openFBall q sr.1 0 sr.2) := by
        refine ⟨fun V ↦ ?_⟩
        rw [mem_nhds_iff_openFBall hq 0 V]
        exact ⟨fun ⟨G, hG, ε, hε, h⟩ ↦ ⟨⟨G, ε⟩, ⟨hG, hε⟩, h⟩,
          fun ⟨⟨G, ε⟩, ⟨hG, hε⟩, h⟩ ↦ ⟨G, hG, ε, hε, h⟩⟩
      have hUeq : 𝓤 Y = Filter.comap (fun xy : Y × Y ↦ xy.2 - xy.1) (𝓝 (0 : Y)) :=
        uniformity_eq_comap_nhds_zero Y
      rw [hUeq]
      exact h0.comap (fun xy : Y × Y ↦ xy.2 - xy.1)
    rw [← Filter.tendsto_iff_comap]
    rw [(hUX.inf_principal (S ×ˢ S)).tendsto_iff hUY]
    refine ⟨fun h ⟨G, ε⟩ ⟨hG, hε⟩ ↦ ?_, fun h G hG ε hε ↦ ?_⟩
    · obtain ⟨F, hF, δ, hδ, hFG⟩ := h G hG ε hε
      refine ⟨⟨F, δ⟩, ⟨hF, hδ⟩, ?_⟩
      rintro ⟨x, y⟩ ⟨hxy, hx, hy⟩
      simp only [Set.mem_preimage, mem_openFBall_iff, sub_zero] at hxy ⊢
      exact hFG y hy x hx hxy
    · obtain ⟨⟨F, δ⟩, ⟨hF, hδ⟩, hFG⟩ := h ⟨G, ε⟩ ⟨hG, hε⟩
      refine ⟨F, hF, δ, hδ, fun x hx y hy hxy ↦ ?_⟩
      have hmem := @hFG (y, x) ⟨by simpa [sub_zero] using hxy, hy, hx⟩
      simpa [sub_zero] using hmem

end TopologicalEquivalences

section CanonicalExamples

/-- Defining seminorm family of a normed linear space (`Unit`-indexed). -/
def unitNormFamily (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    SeminormFamily 𝕜 X Unit :=
  fun _ ↦ normSeminorm 𝕜 X

@[simp, grind =]
theorem unitNormFamily_apply (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (u : Unit) (x : X) : unitNormFamily 𝕜 X u x = ‖x‖ := rfl

/-- The normed topology on `X` is generated by `unitNormFamily 𝕜 X`. -/
theorem withSeminorms_unitNormFamily (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] : WithSeminorms (unitNormFamily 𝕜 X) :=
  norm_withSeminorms 𝕜 X

/-- `unitNormFamily 𝕜 X` is separating for any `NormedAddCommGroup X`. -/
theorem isSeparating_unitNormFamily (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : IsSeparating (unitNormFamily 𝕜 X) :=
  (isSeparating_iff_t1Space (withSeminorms_unitNormFamily 𝕜 X)).mpr inferInstance

private noncomputable def unitBallScale {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (x : E) : Metric.closedBall (0 : E) 1 :=
  ⟨(((‖x‖ + 1)⁻¹ : ℝ) : 𝕜) • x, by
    have hc : 0 < ‖x‖ + 1 := by positivity
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (inv_nonneg.mpr hc.le)]
    calc (‖x‖ + 1)⁻¹ * ‖x‖ ≤ (‖x‖ + 1)⁻¹ * (‖x‖ + 1) := by gcongr; linarith [norm_nonneg x]
      _ = 1 := inv_mul_cancel₀ hc.ne'⟩

private lemma eq_scale_unitBallScale {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (x : E) :
    x = ((‖x‖ + 1 : ℝ) : 𝕜) • (unitBallScale (𝕜 := 𝕜) x : E) := by
  change x = ((‖x‖ + 1 : ℝ) : 𝕜) • (((‖x‖ + 1)⁻¹ : ℝ) : 𝕜) • x
  have hc : (‖x‖ + 1 : ℝ) ≠ 0 := by positivity
  rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hc, RCLike.ofReal_one, one_smul]

/-- Strong operator topology defining seminorms on `X →Lₚₜ[𝕜] Y`, indexed by `closedBall 0 1`. -/
def sotSeminormFamily (𝕜 X Y : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    SeminormFamily 𝕜 (X →Lₚₜ[𝕜] Y) (Metric.closedBall (0 : X) 1) :=
  fun x ↦ PointwiseConvergenceCLM.seminorm (x : X)

@[simp, grind =]
theorem sotSeminormFamily_apply {𝕜 X Y : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (x : Metric.closedBall (0 : X) 1) (T : X →Lₚₜ[𝕜] Y) :
    sotSeminormFamily 𝕜 X Y x T = ‖T (x : X)‖ := rfl

/-- The strong operator topology on `X →Lₚₜ[𝕜] Y` is generated by `sotSeminormFamily 𝕜 X Y`. -/
theorem withSeminorms_sotSeminormFamily (𝕜 X Y : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    WithSeminorms (sotSeminormFamily 𝕜 X Y) := by
  refine (PointwiseConvergenceCLM.withSeminorms (σ := RingHom.id 𝕜) (E := X) (F := Y)).congr ?_ ?_
  · refine Seminorm.IsBounded.of_real fun x' ↦ ⟨{(x' : X)}, 1, fun T ↦ ?_⟩
    simp only [LinearMap.id_coe, id_eq, Finset.sup_singleton, one_mul]
    exact le_rfl
  · refine Seminorm.IsBounded.of_real fun x ↦ ?_
    let c : ℝ := ‖x‖ + 1
    have hc : 0 < c := by positivity
    let x' := unitBallScale (𝕜 := 𝕜) x
    refine ⟨{x'}, c, fun T ↦ ?_⟩
    simp only [LinearMap.id_coe, id_eq, Finset.sup_singleton, sotSeminormFamily_apply]
    calc PointwiseConvergenceCLM.seminormFamily (RingHom.id 𝕜) X Y x T
        = ‖T x‖ := rfl
      _ = ‖T ((c : 𝕜) • (x' : X))‖ := by rw [← eq_scale_unitBallScale (𝕜 := 𝕜) x]
      _ = c * ‖T (x' : X)‖ := by
          rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hc]
      _ ≤ c * ‖T (x' : X)‖ := le_rfl

/-- `sotSeminormFamily 𝕜 X Y` is separating when `Y` is a `NormedAddCommGroup`. -/
theorem isSeparating_sotSeminormFamily (𝕜 X Y : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    IsSeparating (sotSeminormFamily 𝕜 X Y) :=
  (isSeparating_iff_t1Space (withSeminorms_sotSeminormFamily 𝕜 X Y)).mpr inferInstance

/-- Weak-$^*$ topology defining seminorms on `WeakDual 𝕜 X`, indexed by `closedBall 0 1`. -/
def weakStarSeminormFamily (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] :
    SeminormFamily 𝕜 (WeakDual 𝕜 X) (Metric.closedBall (0 : X) 1) :=
  fun x ↦ (topDualPairing 𝕜 X).toSeminormFamily (x : X)

@[simp, grind =]
theorem weakStarSeminormFamily_apply {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] (x : Metric.closedBall (0 : X) 1) (u : WeakDual 𝕜 X) :
    weakStarSeminormFamily 𝕜 X x u = ‖u (x : X)‖ := rfl

/-- The weak-$^\ast$ topology on `WeakDual 𝕜 X` is generated by `weakStarSeminormFamily 𝕜 X`. -/
theorem withSeminorms_weakStarSeminormFamily (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] : WithSeminorms (weakStarSeminormFamily 𝕜 X) := by
  refine (WeakDual.withSeminorms 𝕜 X).congr ?_ ?_
  · refine Seminorm.IsBounded.of_real fun x' ↦ ⟨{(x' : X)}, 1, fun u ↦ ?_⟩
    simp
  · refine Seminorm.IsBounded.of_real fun x ↦ ?_
    let c : ℝ := ‖x‖ + 1
    have hc : 0 < c := by positivity
    let x' := unitBallScale (𝕜 := 𝕜) x
    refine ⟨{x'}, c, fun u ↦ ?_⟩
    simp only [LinearMap.id_coe, id_eq, Finset.sup_singleton, weakStarSeminormFamily_apply]
    calc (WeakDual.seminormFamily 𝕜 X x) u = ‖u x‖ := rfl
      _ = ‖u ((c : 𝕜) • (x' : X))‖ := by rw [← eq_scale_unitBallScale (𝕜 := 𝕜) x]
      _ = c * ‖u (x' : X)‖ := by
          rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hc]
      _ ≤ c * ‖u (x' : X)‖ := le_rfl

/-- `weakStarSeminormFamily 𝕜 X` is separating on `WeakDual 𝕜 X`. -/
theorem isSeparating_weakStarSeminormFamily (𝕜 X : Type*) [RCLike 𝕜] [SeminormedAddCommGroup X]
    [NormedSpace 𝕜 X] : IsSeparating (weakStarSeminormFamily 𝕜 X) :=
  (isSeparating_iff_t1Space (withSeminorms_weakStarSeminormFamily 𝕜 X)).mpr inferInstance

/-- Single weak-operator seminorm `T ↦ ‖⟪y, T x⟫_𝕜‖` on `H →WOT[𝕜] H`. -/
def wotSeminorm (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (x y : H) : Seminorm 𝕜 (H →WOT[𝕜] H) where
  toFun T := ‖⟪y, T x⟫_𝕜‖
  map_zero' := by simp
  add_le' A B := by simpa [inner_add_right] using norm_add_le ⟪y, A x⟫_𝕜 ⟪y, B x⟫_𝕜
  neg' A := by simp
  smul' c A := by simp [inner_smul_right]

@[simp, grind =]
theorem wotSeminorm_apply {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (x y : H) (T : H →WOT[𝕜] H) :
    wotSeminorm 𝕜 x y T = ‖⟪y, T x⟫_𝕜‖ := rfl

/-- Weak operator topology defining seminorms on `H →WOT[𝕜] H`, indexed by pairs `(x, y)`
with `‖x‖ ≤ 1` and `‖y‖ ≤ 1`. -/
def wotSeminormFamily (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] :
    SeminormFamily 𝕜 (H →WOT[𝕜] H) (Metric.closedBall (0 : H) 1 × Metric.closedBall (0 : H) 1) :=
  fun xy ↦ wotSeminorm 𝕜 (xy.1 : H) (xy.2 : H)

@[simp, grind =]
theorem wotSeminormFamily_apply {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (xy : Metric.closedBall (0 : H) 1 × Metric.closedBall (0 : H) 1)
    (T : H →WOT[𝕜] H) :
    wotSeminormFamily 𝕜 H xy T = ‖⟪(xy.2 : H), T (xy.1 : H)⟫_𝕜‖ := rfl

/-- The weak operator topology on `H →WOT[𝕜] H` is generated by `wotSeminormFamily 𝕜 H` for a
Hilbert space `H`. -/
theorem withSeminorms_wotSeminormFamily (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    WithSeminorms (wotSeminormFamily 𝕜 H) := by
  refine (@ContinuousLinearMapWOT.withSeminorms 𝕜 𝕜 _ _ (RingHom.id 𝕜) H H _ _ _ _ _ _).congr ?_ ?_
  · refine Seminorm.IsBounded.of_real fun xy ↦ ?_
    refine ⟨{((xy.1 : H), InnerProductSpace.toDual 𝕜 H (xy.2 : H))}, 1, fun T ↦ ?_⟩
    simp only [LinearMap.id_coe, id_eq, Finset.sup_singleton, one_mul, wotSeminormFamily_apply]
    refine le_of_eq ?_
    change ‖⟪(xy.2 : H), T (xy.1 : H)⟫_𝕜‖ =
      ‖(InnerProductSpace.toDual 𝕜 H (xy.2 : H)) (T (xy.1 : H))‖
    rw [InnerProductSpace.toDual_apply_apply]
  · refine Seminorm.IsBounded.of_real fun xf ↦ ?_
    let x : H := xf.1
    let y : H := (InnerProductSpace.toDual 𝕜 H).symm xf.2
    let cx : ℝ := ‖x‖ + 1
    let cy : ℝ := ‖y‖ + 1
    have hcx : 0 < cx := by positivity
    have hcy : 0 < cy := by positivity
    let x' := unitBallScale (𝕜 := 𝕜) x
    let y' := unitBallScale (𝕜 := 𝕜) y
    refine ⟨{(x', y')}, cx * cy, fun T ↦ ?_⟩
    simp only [LinearMap.id_coe, id_eq, Finset.sup_singleton, wotSeminormFamily_apply]
    calc ContinuousLinearMapWOT.seminormFamily (RingHom.id 𝕜) H H xf T
        = ‖xf.2 (T x)‖ := rfl
      _ = ‖⟪y, T x⟫_𝕜‖ := by rw [← InnerProductSpace.toDual_symm_apply]
      _ = ‖⟪(cy : 𝕜) • (y' : H), T ((cx : 𝕜) • (x' : H))⟫_𝕜‖ := by
          rw [← eq_scale_unitBallScale (𝕜 := 𝕜) x, ← eq_scale_unitBallScale (𝕜 := 𝕜) y]
      _ = cx * cy * ‖⟪(y' : H), T (x' : H)⟫_𝕜‖ := by
          rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
            norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
            abs_of_pos hcx, abs_of_pos hcy]
          ring
      _ ≤ cx * cy * ‖⟪(y' : H), T (x' : H)⟫_𝕜‖ := le_rfl

/-- `wotSeminormFamily 𝕜 H` is separating on `H →WOT[𝕜] H` for a Hilbert space `H`. -/
theorem isSeparating_wotSeminormFamily (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    IsSeparating (wotSeminormFamily 𝕜 H) :=
  (isSeparating_iff_t1Space (withSeminorms_wotSeminormFamily 𝕜 H)).mpr inferInstance

end CanonicalExamples

section Section2Propositions

variable {𝕜 X Y ι ι' : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
  [AddCommGroup Y] [Module 𝕜 Y]

private lemma abs_sub_apply_le {𝕜₀ E : Type*} [NormedField 𝕜₀] [AddCommGroup E] [Module 𝕜₀ E]
    (q : Seminorm 𝕜₀ E) (a b : E) : |q a - q b| ≤ q (a - b) := by
  refine abs_le.2 ⟨?_, ?_⟩
  · rw [neg_le_sub_iff_le_add]
    calc q b = q (a + (b - a)) := by simp
      _ ≤ q a + q (b - a) := map_add_le_add q a (b - a)
      _ = q a + q (a - b) := by rw [← neg_sub a b, map_neg_eq_map]
  · rw [sub_le_iff_le_add]
    calc q a = q (b + (a - b)) := by simp
      _ ≤ q b + q (a - b) := map_add_le_add q b (a - b)
      _ = q (a - b) + q b := add_comm _ _

/-- For any nonempty finite `F ⊆ ι` and `s ∈ X`, the map `x ↦ ∑ i ∈ F, p i (x - s)` is
uniformly continuous from `X` into `ℝ`. -/
theorem uniformContinuous_sum_seminorm_sub (p : SeminormFamily 𝕜 X ι) (F : Finset ι)
    (hF : F.Nonempty) (s : X) :
    IsUniformlyContinuousOn p (unitNormFamily ℝ ℝ) (fun x ↦ ∑ i ∈ F, p i (x - s)) Set.univ := by
  intro G hG ε hε
  have hGcard : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG.card_pos
  refine ⟨F, hF, ε / (G.card : ℝ), div_pos hε hGcard, fun x _ y _ hxy ↦ ?_⟩
  have hmain : |∑ i ∈ F, p i (x - s) - ∑ i ∈ F, p i (y - s)| ≤ ∑ i ∈ F, p i (x - y) := by
    calc |∑ i ∈ F, p i (x - s) - ∑ i ∈ F, p i (y - s)|
        = |∑ i ∈ F, (p i (x - s) - p i (y - s))| := by rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ F, |p i (x - s) - p i (y - s)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ F, p i ((x - s) - (y - s)) :=
          Finset.sum_le_sum fun i _ ↦ abs_sub_apply_le (p i) (x - s) (y - s)
      _ = ∑ i ∈ F, p i (x - y) := by simp [sub_sub_sub_cancel_right]
  calc ∑ j ∈ G, unitNormFamily ℝ ℝ j (∑ i ∈ F, p i (x - s) - ∑ i ∈ F, p i (y - s))
      = (G.card : ℝ) * |∑ i ∈ F, p i (x - s) - ∑ i ∈ F, p i (y - s)| := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (G.card : ℝ) * ∑ i ∈ F, p i (x - y) := mul_le_mul_of_nonneg_left hmain hGcard.le
    _ < (G.card : ℝ) * (ε / (G.card : ℝ)) := mul_lt_mul_of_pos_left hxy hGcard
    _ = ε := mul_div_cancel₀ ε hGcard.ne'

/-- Uniform continuity of `x ↦ ∑ i ∈ F, p i (x - s)` in the `UniformSpace` induced by `p`. -/
theorem uniformContinuous_sum_seminorm_sub_uniform [UniformSpace X] [IsUniformAddGroup X]
    [Nonempty ι] {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p) (F : Finset ι)
    (hF : F.Nonempty) (s : X) :
    UniformContinuous (fun x ↦ ∑ i ∈ F, p i (x - s)) := by
  rw [← uniformContinuousOn_univ, ← isUniformlyContinuousOn_iff_uniformContinuousOn hp
    (withSeminorms_unitNormFamily ℝ ℝ)]
  exact uniformContinuous_sum_seminorm_sub p F hF s

/-- Each defining seminorm `p i` is uniformly continuous on `X`. -/
theorem uniformContinuous_seminorm (p : SeminormFamily 𝕜 X ι) (i : ι) :
    IsUniformlyContinuousOn p (unitNormFamily ℝ ℝ) (fun x ↦ p i x) Set.univ := by
  simpa using uniformContinuous_sum_seminorm_sub p {i} (Finset.singleton_nonempty i) 0

/-- Equivalence of continuity at `0`, continuity on `X`, uniform continuity on `X`, and
finite-sum seminorm domination for a linear map `u : X →ₗ[𝕜] Y`. -/
theorem linearMap_continuous_tfae [TopologicalSpace X] [TopologicalSpace Y] [Nonempty ι]
    {p : SeminormFamily 𝕜 X ι} {q : SeminormFamily 𝕜 Y ι'}
    (hp : WithSeminorms p) (hq : WithSeminorms q) (u : X →ₗ[𝕜] Y) :
    List.TFAE
      [ ContinuousAt u 0,
        Continuous u,
        IsUniformlyContinuousOn p q u Set.univ,
        ∀ G : Finset ι', G.Nonempty →
          ∃ C > (0 : ℝ), ∃ F : Finset ι, F.Nonempty ∧
            ∀ x : X, ∑ j ∈ G, q j (u x) ≤ C * ∑ i ∈ F, p i x ] := by
  have hX : IsTopologicalAddGroup X := hp.isTopologicalAddGroup
  have hY : IsTopologicalAddGroup Y := hq.isTopologicalAddGroup
  tfae_have 4 → 3
  | h => by
    intro G hG ε hε
    obtain ⟨C, hC, F, hF, hbound⟩ := h G hG
    refine ⟨F, hF, ε / C, div_pos hε hC, fun x _ y _ hxy ↦ ?_⟩
    calc ∑ j ∈ G, q j (u x - u y)
        = ∑ j ∈ G, q j (u (x - y)) := by simp [map_sub]
      _ ≤ C * ∑ i ∈ F, p i (x - y) := hbound (x - y)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hxy hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  tfae_have 3 → 2
  | h => by
    rw [continuous_iff_continuousAt]
    intro a
    rw [← continuousWithinAt_univ,
      ← isContinuousWithinAt_iff_continuousWithinAt hp hq u Set.univ a]
    exact h.isContinuousWithinAt (Set.mem_univ a)
  tfae_have 2 → 1 := fun h ↦ h.continuousAt
  tfae_have 1 → 4
  | h => by
    intro G hG
    have : Nonempty ι' := ⟨hG.choose⟩
    have hV : u ⁻¹' openFBall q G 0 1 ∈ 𝓝 (0 : X) := by
      refine h ((mem_nhds_iff_openFBall hq (u 0) (openFBall q G 0 1)).mpr ?_)
      refine ⟨G, hG, 1, one_pos, ?_⟩
      simp
    obtain ⟨F, hF, r, hr, hsub⟩ := (mem_nhds_iff_openFBall hp 0 _).mp hV
    refine ⟨r⁻¹, inv_pos.mpr hr, F, hF, fun x ↦ ?_⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let denom : ℝ := r * ε + ∑ i ∈ F, p i x
    have hdenom_pos : 0 < denom :=
      add_pos_of_pos_of_nonneg (mul_pos hr hε) (Finset.sum_nonneg fun i _ ↦ apply_nonneg _ _)
    let scale : 𝕜 := ((r / denom : ℝ) : 𝕜)
    have hscale_pos : 0 < r / denom := div_pos hr hdenom_pos
    have hmem : scale • x ∈ openFBall p F 0 r := by
      rw [mem_openFBall_iff, sub_zero]
      have hsum : ∑ i ∈ F, p i (scale • x) = (r / denom) * ∑ i ∈ F, p i x := by
        calc ∑ i ∈ F, p i (scale • x)
            = ∑ i ∈ F, (r / denom) * p i x := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hscale_pos]
          _ = (r / denom) * ∑ i ∈ F, p i x := (Finset.mul_sum ..).symm
      rw [hsum]
      calc (r / denom) * ∑ i ∈ F, p i x
          < (r / denom) * denom := by
            gcongr
            linarith [mul_pos hr hε]
        _ = r := div_mul_cancel₀ r hdenom_pos.ne'
    have hu_lt : ∑ j ∈ G, q j (u (scale • x)) < 1 := by
      simpa [mem_openFBall_iff, sub_zero] using hsub hmem
    have hscaled : ∑ j ∈ G, q j (u (scale • x)) = (r / denom) * ∑ j ∈ G, q j (u x) := by
      calc ∑ j ∈ G, q j (u (scale • x))
          = ∑ j ∈ G, q j (scale • u x) := by simp [map_smul]
        _ = ∑ j ∈ G, (r / denom) * q j (u x) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hscale_pos]
        _ = (r / denom) * ∑ j ∈ G, q j (u x) := (Finset.mul_sum ..).symm
    rw [hscaled, div_mul_eq_mul_div, div_lt_one hdenom_pos] at hu_lt
    calc ∑ j ∈ G, q j (u x)
        = r⁻¹ * (r * ∑ j ∈ G, q j (u x)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
      _ ≤ r⁻¹ * denom := mul_le_mul_of_nonneg_left hu_lt.le (inv_nonneg.mpr hr.le)
      _ = r⁻¹ * ∑ i ∈ F, p i x + ε := by
          dsimp [denom]
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul, add_comm]
  tfae_finish

/-- Uniform continuity on `X` is equivalent to continuity at `0` for a linear map
`u : X →ₗ[𝕜] Y`. -/
theorem linearMap_uniformContinuous_iff_continuousAt_zero [UniformSpace X] [IsUniformAddGroup X]
    [UniformSpace Y] [IsUniformAddGroup Y] [Nonempty ι]
    {p : SeminormFamily 𝕜 X ι} {q : SeminormFamily 𝕜 Y ι'}
    (hp : WithSeminorms p) (hq : WithSeminorms q) (u : X →ₗ[𝕜] Y) :
    UniformContinuous u ↔ ContinuousAt u 0 := by
  rw [← uniformContinuousOn_univ, ← isUniformlyContinuousOn_iff_uniformContinuousOn hp hq]
  exact (linearMap_continuous_tfae hp hq u).out 3 1

/-- Continuity of a linear functional `u : X →ₗ[𝕜] 𝕜` is equivalent to domination by a finite
sum of defining seminorms. -/
theorem linearFunctional_continuous_iff [TopologicalSpace X] [Nonempty ι]
    {p : SeminormFamily 𝕜 X ι} (hp : WithSeminorms p) (u : X →ₗ[𝕜] 𝕜) :
    Continuous u ↔ ∃ C > (0 : ℝ), ∃ F : Finset ι, F.Nonempty ∧
      ∀ x : X, ‖u x‖ ≤ C * ∑ i ∈ F, p i x := by
  have h24 := (linearMap_continuous_tfae hp (withSeminorms_unitNormFamily 𝕜 𝕜) u).out 2 4
  rw [h24]
  refine ⟨fun h ↦ ?_, fun ⟨C, hC, F, hF, hbound⟩ G hG ↦ ?_⟩
  · obtain ⟨C, hC, F, hF, hbound⟩ := h {()} (Finset.singleton_nonempty ())
    exact ⟨C, hC, F, hF, fun x ↦ by simpa using hbound x⟩
  · refine ⟨(G.card : ℝ) * C, mul_pos (Nat.cast_pos.mpr hG.card_pos) hC,
      F, hF, fun x ↦ ?_⟩
    calc ∑ j ∈ G, unitNormFamily 𝕜 𝕜 j (u x)
        = (G.card : ℝ) * ‖u x‖ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (G.card : ℝ) * (C * ∑ i ∈ F, p i x) :=
          mul_le_mul_of_nonneg_left (hbound x) (Nat.cast_nonneg _)
      _ = ((G.card : ℝ) * C) * ∑ i ∈ F, p i x := by ring

end Section2Propositions

end Papers.arxiv_2606_12746.LocallyConvex
