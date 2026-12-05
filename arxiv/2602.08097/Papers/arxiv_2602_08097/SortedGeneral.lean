module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian Zhang, Ashwin Padaki, Jiaming Liang,
   Zack Ives, Erik Waingarten, "Prune, Don't Rebuild: Efficiently Tuning $α$-Reachable Graphs
   for Nearest Neighbor Search", arXiv:2602.08097, https://arxiv.org/abs/2602.08097. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08097.Defs

import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (General Metrics): Sorted Reachability Bounds for RP-Tuning

This module formalizes the general-metric half of Section 3.2 of *Prune, Don't Rebuild:
Efficiently Tuning α-Reachable Graphs for Nearest Neighbor Search* (`arXiv:2602.08097`):

* Lemma 3.6 (`lem:reducesorted`, `main.tex:408-421`, repaired): reduction of sorted `RP-Tuning`
  from a **sorted** `α₁`-reachable graph `G` to the four-point optimization problem with
  `dist p x ≤ dist p y ≤ dist p z = 1`.
* Lemma 3.7 (`lem:sorted-general-example`, `main.tex:424-445`): explicit four-point metric space
  achieving `dist x z = (α₁ + α₂) / (α₁ * α₂)` (fixing the swapped `1/α₁` and `1/α₂` entries in
  the source distance matrix at `main.tex:439-440`).
* Theorem 3.2, Part 1 (`thm:sorted`, `main.tex:269-279`, repaired): for a **sorted**
  `α₁`-reachable graph `G` in any metric space, sorted `RP-Tuning` produces a sorted
  `1 / (1 / α₁ + 1 / α₂)`-reachable graph `G'`, and this bound is exact on a four-point metric
  space.
* Counterexample to the literal unsorted-input hypothesis of Theorem 3.2 Part 1
  (`main.tex:271, 279`): for every `α₁ ≥ α₂ > 1`, there exists a four-point metric space and an
  unsorted `α₁`-reachable graph `G` such that **every** sorted `RP-Tuning` output `G'` fails to
  be `1 / (1 / α₁ + 1 / α₂)`-reachable.
-/

public section

namespace Papers.arxiv_2602_08097

section SortedOptimization

variable {X : Type*} [MetricSpace X]

/-- Repaired feasibility constraints of the normalized four-point optimization problem in
Lemma 3.6 (`lem:reducesorted`, `main.tex:412-420`), using the distance ordering
`dist p x ≤ dist p y ≤ dist p z = 1` from `main.tex:404-405` and Lemma 3.8 (`main.tex:547`). -/
def SortedFeasible (α₁ α₂ : ℝ) (p x y z : X) : Prop :=
  dist y z ≤ 1 / α₁ ∧ dist x y ≤ dist p y / α₂ ∧
    dist p x ≤ dist p y ∧ dist p y ≤ dist p z ∧ dist p z = 1

/-- Characterization of `SortedFeasible`. -/
theorem sortedFeasible_iff {α₁ α₂ : ℝ} {p x y z : X} :
    SortedFeasible α₁ α₂ p x y z ↔
      dist y z ≤ 1 / α₁ ∧ dist x y ≤ dist p y / α₂ ∧
        dist p x ≤ dist p y ∧ dist p y ≤ dist p z ∧ dist p z = 1 := by
  rfl

/-- Scale-invariant feasibility constraints for sorted `RP-Tuning`. -/
def SortedRatioFeasible (α₁ α₂ : ℝ) (p x y z : X) : Prop :=
  p ≠ z ∧ dist y z ≤ dist p z / α₁ ∧ dist x y ≤ dist p y / α₂ ∧
    dist p x ≤ dist p y ∧ dist p y ≤ dist p z

/-- Characterization of `SortedRatioFeasible`. -/
theorem sortedRatioFeasible_iff {α₁ α₂ : ℝ} {p x y z : X} :
    SortedRatioFeasible α₁ α₂ p x y z ↔
      p ≠ z ∧ dist y z ≤ dist p z / α₁ ∧ dist x y ≤ dist p y / α₂ ∧
        dist p x ≤ dist p y ∧ dist p y ≤ dist p z := by
  rfl

/-- Triangle-inequality upper bound (`main.tex:423`) for the scale-invariant sorted optimization
problem in any metric space. -/
theorem sortedRatioFeasible_div_le {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {p x y z : X} (h : SortedRatioFeasible α₁ α₂ p x y z) :
    dist x z / dist p z ≤ (α₁ + α₂) / (α₁ * α₂) := by
  rcases h with ⟨hpz, hyz, hxy, -, hpyz⟩
  have hdpz : 0 < dist p z := dist_pos.mpr hpz
  have htri : dist x z ≤ dist x y + dist y z := dist_triangle x y z
  have hxy' : dist x y ≤ dist p z / α₂ :=
    le_trans hxy (div_le_div_of_nonneg_right hpyz hα₂.le)
  have hsum : dist x z ≤ dist p z / α₂ + dist p z / α₁ := by linarith
  have halg : dist p z / α₂ + dist p z / α₁ = dist p z * ((α₁ + α₂) / (α₁ * α₂)) := by
    field_simp
  rw [halg] at hsum
  exact (div_le_iff₀ hdpz).mpr (by linarith)

/-- Triangle-inequality upper bound (`main.tex:423`) for the normalized sorted optimization
problem in any metric space: `dist x z ≤ (α₁ + α₂) / (α₁ * α₂)`. -/
theorem sortedFeasible_dist_le {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {p x y z : X} (h : SortedFeasible α₁ α₂ p x y z) :
    dist x z ≤ (α₁ + α₂) / (α₁ * α₂) := by
  rcases h with ⟨hyz, hxy, hpxy, hpyz, hpz⟩
  have hne : p ≠ z := by
    intro heq
    rw [heq, dist_self] at hpz
    linarith
  have hrat : SortedRatioFeasible α₁ α₂ p x y z :=
    ⟨hne, by simpa [hpz] using hyz, hxy, hpxy, hpyz⟩
  have hle := sortedRatioFeasible_div_le hα₁ hα₂ hrat
  simpa [hpz] using hle

end SortedOptimization

section FourPointMetrics

/-- Four-vertex carrier `{p, x, y, z}` for explicit four-point metric spaces. -/
inductive FourPt : Type
  | p
  | x
  | y
  | z
  deriving DecidableEq

/-- `Fintype` instance on `FourPt`. -/
instance : Fintype FourPt where
  elems := {FourPt.p, FourPt.x, FourPt.y, FourPt.z}
  complete u := by cases u <;> simp

/-- A valid metric specification on the four points `{p, x, y, z}` given six positive pairwise
distances satisfying all twelve triangle inequalities. -/
structure FourPtMetric where
  /-- Distance `D(p, x)`. -/
  dpx : ℝ
  /-- Distance `D(p, y)`. -/
  dpy : ℝ
  /-- Distance `D(p, z)`. -/
  dpz : ℝ
  /-- Distance `D(x, y)`. -/
  dxy : ℝ
  /-- Distance `D(y, z)`. -/
  dyz : ℝ
  /-- Distance `D(x, z)`. -/
  dxz : ℝ
  /-- Positivity of `D(p, x)`. -/
  dpx_pos : 0 < dpx
  /-- Positivity of `D(p, y)`. -/
  dpy_pos : 0 < dpy
  /-- Positivity of `D(p, z)`. -/
  dpz_pos : 0 < dpz
  /-- Positivity of `D(x, y)`. -/
  dxy_pos : 0 < dxy
  /-- Positivity of `D(y, z)`. -/
  dyz_pos : 0 < dyz
  /-- Positivity of `D(x, z)`. -/
  dxz_pos : 0 < dxz
  /-- Triangle inequality `D(p, x) ≤ D(p, y) + D(x, y)`. -/
  tri_pxy₁ : dpx ≤ dpy + dxy
  /-- Triangle inequality `D(p, y) ≤ D(p, x) + D(x, y)`. -/
  tri_pxy₂ : dpy ≤ dpx + dxy
  /-- Triangle inequality `D(x, y) ≤ D(p, x) + D(p, y)`. -/
  tri_pxy₃ : dxy ≤ dpx + dpy
  /-- Triangle inequality `D(p, x) ≤ D(p, z) + D(x, z)`. -/
  tri_pxz₁ : dpx ≤ dpz + dxz
  /-- Triangle inequality `D(p, z) ≤ D(p, x) + D(x, z)`. -/
  tri_pxz₂ : dpz ≤ dpx + dxz
  /-- Triangle inequality `D(x, z) ≤ D(p, x) + D(p, z)`. -/
  tri_pxz₃ : dxz ≤ dpx + dpz
  /-- Triangle inequality `D(p, y) ≤ D(p, z) + D(y, z)`. -/
  tri_pyz₁ : dpy ≤ dpz + dyz
  /-- Triangle inequality `D(p, z) ≤ D(p, y) + D(y, z)`. -/
  tri_pyz₂ : dpz ≤ dpy + dyz
  /-- Triangle inequality `D(y, z) ≤ D(p, y) + D(p, z)`. -/
  tri_pyz₃ : dyz ≤ dpy + dpz
  /-- Triangle inequality `D(x, y) ≤ D(y, z) + D(x, z)`. -/
  tri_xyz₁ : dxy ≤ dyz + dxz
  /-- Triangle inequality `D(y, z) ≤ D(x, y) + D(x, z)`. -/
  tri_xyz₂ : dyz ≤ dxy + dxz
  /-- Triangle inequality `D(x, z) ≤ D(x, y) + D(y, z)`. -/
  tri_xyz₃ : dxz ≤ dxy + dyz

/-- The four-point metric space induced by a `FourPtMetric`. -/
@[ext]
structure FourPtSpace (M : FourPtMetric) : Type where
  /-- Underlying vertex label in `FourPt`. -/
  pt : FourPt
  deriving DecidableEq

/-- `Fintype` instance on `FourPtSpace M`. -/
instance (M : FourPtMetric) : Fintype (FourPtSpace M) :=
  Fintype.ofEquiv FourPt
    { toFun := FourPtSpace.mk
      invFun := FourPtSpace.pt
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Pairwise distance function on `FourPtSpace M`. -/
def fourPtDist (M : FourPtMetric) (u v : FourPtSpace M) : ℝ :=
  match u.pt, v.pt with
  | .p, .p | .x, .x | .y, .y | .z, .z => 0
  | .p, .x | .x, .p => M.dpx
  | .p, .y | .y, .p => M.dpy
  | .p, .z | .z, .p => M.dpz
  | .x, .y | .y, .x => M.dxy
  | .y, .z | .z, .y => M.dyz
  | .x, .z | .z, .x => M.dxz

/-- `MetricSpace` instance on `FourPtSpace M`. -/
noncomputable instance (M : FourPtMetric) : MetricSpace (FourPtSpace M) where
  dist := fourPtDist M
  dist_self := by rintro ⟨u⟩; cases u <;> rfl
  dist_comm := by rintro ⟨u⟩ ⟨v⟩; cases u <;> cases v <;> rfl
  dist_triangle := by
    rintro ⟨u⟩ ⟨v⟩ ⟨w⟩
    have h1 := M.dpx_pos.le
    have h2 := M.dpy_pos.le
    have h3 := M.dpz_pos.le
    have h4 := M.dxy_pos.le
    have h5 := M.dyz_pos.le
    have h6 := M.dxz_pos.le
    cases u <;> cases v <;> cases w <;> simp only [fourPtDist]
    all_goals
      linarith [M.tri_pxy₁, M.tri_pxy₂, M.tri_pxy₃, M.tri_pxz₁, M.tri_pxz₂, M.tri_pxz₃,
        M.tri_pyz₁, M.tri_pyz₂, M.tri_pyz₃, M.tri_xyz₁, M.tri_xyz₂, M.tri_xyz₃]
  eq_of_dist_eq_zero := by
    rintro ⟨u⟩ ⟨v⟩ h
    cases u <;> cases v <;> simp only [fourPtDist] at h
    all_goals
      first
      | rfl
      | exact absurd h (ne_of_gt M.dpx_pos)
      | exact absurd h (ne_of_gt M.dpy_pos)
      | exact absurd h (ne_of_gt M.dpz_pos)
      | exact absurd h (ne_of_gt M.dxy_pos)
      | exact absurd h (ne_of_gt M.dyz_pos)
      | exact absurd h (ne_of_gt M.dxz_pos)

/-- Distance `D(p, x)` in `FourPtSpace M`. -/
theorem fourPtSpace_dist_px (M : FourPtMetric) :
    dist (⟨.p⟩ : FourPtSpace M) ⟨.x⟩ = M.dpx := by rfl

/-- Distance `D(p, y)` in `FourPtSpace M`. -/
theorem fourPtSpace_dist_py (M : FourPtMetric) :
    dist (⟨.p⟩ : FourPtSpace M) ⟨.y⟩ = M.dpy := by rfl

/-- Distance `D(p, z)` in `FourPtSpace M`. -/
theorem fourPtSpace_dist_pz (M : FourPtMetric) :
    dist (⟨.p⟩ : FourPtSpace M) ⟨.z⟩ = M.dpz := by rfl

/-- Distance `D(x, y)` in `FourPtSpace M`. -/
theorem fourPtSpace_dist_xy (M : FourPtMetric) :
    dist (⟨.x⟩ : FourPtSpace M) ⟨.y⟩ = M.dxy := by rfl

/-- Distance `D(y, z)` in `FourPtSpace M`. -/
theorem fourPtSpace_dist_yz (M : FourPtMetric) :
    dist (⟨.y⟩ : FourPtSpace M) ⟨.z⟩ = M.dyz := by rfl

/-- Distance `D(x, z)` in `FourPtSpace M`. -/
theorem fourPtSpace_dist_xz (M : FourPtMetric) :
    dist (⟨.x⟩ : FourPtSpace M) ⟨.z⟩ = M.dxz := by rfl

/-- The four-point metric of Lemma 3.7 (`lem:sorted-general-example`, `main.tex:424-445`) with
corrected off-diagonal entries `D(x, y) = 1 / α₂` and `D(y, z) = 1 / α₁`. -/
noncomputable def sortedGeneralMetric {α₁ α₂ : ℝ} (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) :
    FourPtMetric where
  dpx := 1
  dpy := 1
  dpz := 1
  dxy := 1 / α₂
  dyz := 1 / α₁
  dxz := (α₁ + α₂) / (α₁ * α₂)
  dpx_pos := by norm_num
  dpy_pos := by norm_num
  dpz_pos := by norm_num
  dxy_pos := by positivity
  dyz_pos := by positivity
  dxz_pos := by positivity
  tri_pxy₁ := by
    have : 0 ≤ 1 / α₂ := by positivity
    linarith
  tri_pxy₂ := by
    have : 0 ≤ 1 / α₂ := by positivity
    linarith
  tri_pxy₃ := by
    have : 1 / α₂ ≤ 1 := div_le_one_of_le₀ hα₂ (by linarith)
    linarith
  tri_pxz₁ := by
    have : 0 ≤ (α₁ + α₂) / (α₁ * α₂) := by positivity
    linarith
  tri_pxz₂ := by
    have : 0 ≤ (α₁ + α₂) / (α₁ * α₂) := by positivity
    linarith
  tri_pxz₃ := by
    have h1 : 1 / α₁ ≤ 1 := div_le_one_of_le₀ hα₁ (by linarith)
    have h2 : 1 / α₂ ≤ 1 := div_le_one_of_le₀ hα₂ (by linarith)
    have halg : (α₁ + α₂) / (α₁ * α₂) = 1 / α₁ + 1 / α₂ := by
      field_simp
      ring
    linarith
  tri_pyz₁ := by
    have : 0 ≤ 1 / α₁ := by positivity
    linarith
  tri_pyz₂ := by
    have : 0 ≤ 1 / α₁ := by positivity
    linarith
  tri_pyz₃ := by
    have : 1 / α₁ ≤ 1 := div_le_one_of_le₀ hα₁ (by linarith)
    linarith
  tri_xyz₁ := by
    have h1 : 0 ≤ 1 / α₁ := by positivity
    have halg : (α₁ + α₂) / (α₁ * α₂) = 1 / α₁ + 1 / α₂ := by
      field_simp
      ring
    linarith
  tri_xyz₂ := by
    have h2 : 0 ≤ 1 / α₂ := by positivity
    have halg : (α₁ + α₂) / (α₁ * α₂) = 1 / α₁ + 1 / α₂ := by
      field_simp
      ring
    linarith
  tri_xyz₃ := by
    have halg : (α₁ + α₂) / (α₁ * α₂) = 1 / α₁ + 1 / α₂ := by
      field_simp
      ring
    linarith

/-- Lemma 3.7 (`lem:sorted-general-example`, `main.tex:424-445`): for any `α₁ ≥ 1, α₂ ≥ 1`,
there exists a finite metric space `(X, D)` and four points `p, x, y, z ∈ X` satisfying
`SortedFeasible α₁ α₂ p x y z` and `dist x z = (α₁ + α₂) / (α₁ * α₂)`. -/
theorem sorted_general_example {α₁ α₂ : ℝ} (hα₁ : 1 ≤ α₁) (hα₂ : 1 ≤ α₂) :
    ∃ (X : Type) (_ : MetricSpace X) (p x y z : X),
      SortedFeasible α₁ α₂ p x y z ∧ dist x z = (α₁ + α₂) / (α₁ * α₂) := by
  let M := sortedGeneralMetric hα₁ hα₂
  refine ⟨FourPtSpace M, inferInstance, ⟨.p⟩, ⟨.x⟩, ⟨.y⟩, ⟨.z⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [fourPtSpace_dist_yz]
      exact le_rfl
    · rw [fourPtSpace_dist_xy, fourPtSpace_dist_py]
      simp [M, sortedGeneralMetric]
    · rw [fourPtSpace_dist_px, fourPtSpace_dist_py]
      exact le_rfl
    · rw [fourPtSpace_dist_py, fourPtSpace_dist_pz]
      exact le_rfl
    · rw [fourPtSpace_dist_pz]
      rfl
  · rw [fourPtSpace_dist_xz]
    rfl

end FourPointMetrics

section SortedGeneralReachability

/-- Lemma 3.6 (`lem:reducesorted`, `main.tex:408-421`, repaired with `IsSortedAlphaReachable G α₁`
and `dist p x ≤ dist p y ≤ dist p z`): if `opt > 0` upper-bounds `dist x z / dist p z` over all
`SortedRatioFeasible` quadruples in `P`, then applying sorted `RobustPrune(p, N_out(p), α₂, ∞)`
to a **sorted** `α₁`-reachable graph `G` yields a **sorted** `min α₂ (1 / opt)`-reachable graph
`G'`. -/
theorem sorted_rpTuning_isSortedAlphaReachable_of_opt {P : Type*} [MetricSpace P] [Fintype P]
    {α₁ α₂ opt : ℝ} (hα₁ : 1 < α₁) (hα₂_pos : 0 < α₂) (hα₂ : α₂ ≤ α₁) (hopt : 0 < opt)
    (hbound : ∀ p x y z : P, SortedRatioFeasible α₁ α₂ p x y z →
      dist x z / dist p z ≤ opt)
    {G G' : Digraph P} (hG : IsSortedAlphaReachable G α₁)
    (hRP : IsRPTuning true G G' α₂ ⊤) :
    IsSortedAlphaReachable G' (min α₂ (1 / opt)) := by
  have hα₁_pos : 0 < α₁ := by linarith
  rw [isSortedAlphaReachable_iff]
  intro p z hpz
  rw [isSortedAlphaReachableFrom_iff]
  by_cases hadj' : G'.Adj p z
  · exact Or.inl hadj'
  · right
    obtain ⟨V₀, hV₀, hrun⟩ := isRobustPruneOut_iff.mp ((isRPTuning_iff.mp hRP) p)
    have hV₀_iff : ∀ q, q ∈ V₀ ↔ G.Adj p q ∧ q ≠ p := by
      intro q
      simpa using hV₀ q
    by_cases hadj : G.Adj p z
    · have hzV₀ : z ∈ V₀ := (hV₀_iff z).mpr ⟨hadj, hpz.symm⟩
      rcases hrun.pruning_spec z hzV₀ with hz_out | ⟨x, hx_out, hxz, hord⟩
      · exact absurd (mem_outNeighborFinset.mp hz_out) hadj'
      · refine ⟨x, mem_outNeighborFinset.mp hx_out, hord rfl, ?_⟩
        exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg) hxz
    · rcases isSortedAlphaReachableFrom_iff.mp (isSortedAlphaReachable_iff.mp hG p z hpz) with
          hpz_adj | ⟨y, hpy_adj, hpy_ord, hyz⟩
      · exact absurd hpz_adj hadj
      · have hyp : y ≠ p := by
          intro heq
          subst heq
          have hpos : 0 < dist y z := dist_pos.mpr hpz
          nlinarith
        have hyV₀ : y ∈ V₀ := (hV₀_iff y).mpr ⟨hpy_adj, hyp⟩
        rcases hrun.pruning_spec y hyV₀ with hy_out | ⟨x, hx_out, hxy, hpx_ord⟩
        · refine ⟨y, mem_outNeighborFinset.mp hy_out, hpy_ord, ?_⟩
          have hmin : min α₂ (1 / opt) ≤ α₁ := le_trans (min_le_left _ _) hα₂
          exact le_trans (mul_le_mul_of_nonneg_right hmin dist_nonneg) hyz
        · have hpxy : dist p x ≤ dist p y := hpx_ord rfl
          refine ⟨x, mem_outNeighborFinset.mp hx_out, le_trans hpxy hpy_ord, ?_⟩
          have hfeas : SortedRatioFeasible α₁ α₂ p x y z :=
            ⟨hpz, (le_div_iff₀ hα₁_pos).mpr (by linarith),
              (le_div_iff₀ hα₂_pos).mpr (by linarith), hpxy, hpy_ord⟩
          have hrat := hbound p x y z hfeas
          have hdpz : 0 < dist p z := dist_pos.mpr hpz
          have hdxz : dist x z ≤ opt * dist p z := (div_le_iff₀ hdpz).mp hrat
          have hinv : (1 / opt) * dist x z ≤ dist p z := by
            rw [one_div, inv_mul_le_iff₀ hopt]
            exact hdxz
          exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg) hinv

/-- Algebraic identity `1 / (1 / α₁ + 1 / α₂) = (α₁ * α₂) / (α₁ + α₂)`. -/
theorem sortedGeneralBound_eq {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    1 / (1 / α₁ + 1 / α₂) = (α₁ * α₂) / (α₁ + α₂) := by
  have hden : α₁ + α₂ ≠ 0 := by linarith
  field_simp
  ring

/-- Theorem 3.2, Part 1 (`thm:sorted`, `main.tex:269-279`, repaired): for any finite metric space
`P`, `α₁ ≥ α₂ > 1`, any **sorted** `α₁`-reachable graph `G`, and any sorted `RP-Tuning` output
`G'`, `G'` is sorted `1 / (1 / α₁ + 1 / α₂)`-reachable (and hence `1 / (1 / α₁ + 1 / α₂)`-
reachable). -/
theorem sorted_rpTuning_general_isSortedAlphaReachable {P : Type*} [MetricSpace P] [Fintype P]
    {α₁ α₂ : ℝ} (hα₂ : 1 < α₂) (hα₁₂ : α₂ ≤ α₁)
    {G G' : Digraph P} (hG : IsSortedAlphaReachable G α₁)
    (hRP : IsRPTuning true G G' α₂ ⊤) :
    IsSortedAlphaReachable G' (1 / (1 / α₁ + 1 / α₂)) := by
  have hα₁ : 1 < α₁ := lt_of_lt_of_le hα₂ hα₁₂
  have hα₁_pos : 0 < α₁ := by linarith
  have hα₂_pos : 0 < α₂ := by linarith
  have hopt_pos : 0 < (α₁ + α₂) / (α₁ * α₂) := by positivity
  have hmin_reach := sorted_rpTuning_isSortedAlphaReachable_of_opt hα₁ hα₂_pos hα₁₂ hopt_pos
    (fun _ _ _ _ h ↦ sortedRatioFeasible_div_le hα₁_pos hα₂_pos h) hG hRP
  have hinv_eq : 1 / ((α₁ + α₂) / (α₁ * α₂)) = 1 / (1 / α₁ + 1 / α₂) := by
    rw [sortedGeneralBound_eq hα₁_pos hα₂_pos]
    field_simp
  have hle : 1 / (1 / α₁ + 1 / α₂) ≤ α₂ := by
    rw [sortedGeneralBound_eq hα₁_pos hα₂_pos, div_le_iff₀ (by linarith)]
    nlinarith
  have hmin_eq : min α₂ (1 / ((α₁ + α₂) / (α₁ * α₂))) = 1 / (1 / α₁ + 1 / α₂) := by
    rw [hinv_eq, min_eq_right hle]
  rwa [hmin_eq] at hmin_reach

/-- Theorem 3.2, Part 1 (`thm:sorted`, `main.tex:269-279`), tightness in general metric spaces:
for every `α₁ ≥ α₂ > 1`, there exists a four-point metric space, a sorted `α₁`-reachable graph
`G`, and a sorted `RP-Tuning` output `G'` with exact reachability `1 / (1 / α₁ + 1 / α₂)`. -/
theorem sorted_rpTuning_general_tight {α₁ α₂ : ℝ} (hα₂ : 1 < α₂) (hα₁₂ : α₂ ≤ α₁) :
    ∃ (P : Type) (_ : MetricSpace P) (_ : Fintype P) (G G' : Digraph P),
      IsSortedAlphaReachable G α₁ ∧
      IsRPTuning true G G' α₂ ⊤ ∧
      reachability G' = ((1 / (1 / α₁ + 1 / α₂) : ℝ) : EReal) := by
  classical
  have hα₁ : 1 < α₁ := lt_of_lt_of_le hα₂ hα₁₂
  have hα₁_pos : 0 < α₁ := by linarith
  have hα₂_pos : 0 < α₂ := by linarith
  let M := sortedGeneralMetric hα₁.le hα₂.le
  let hp : FourPtSpace M := ⟨.p⟩
  let hx : FourPtSpace M := ⟨.x⟩
  let hy : FourPtSpace M := ⟨.y⟩
  let hz : FourPtSpace M := ⟨.z⟩
  let G : Digraph (FourPtSpace M) :=
    ⟨fun u v ↦ (u = hp ∧ (v = hx ∨ v = hy)) ∨ (u ≠ hp ∧ u ≠ v)⟩
  have hG : IsSortedAlphaReachable G α₁ := by
    rw [isSortedAlphaReachable_iff]
    rintro ⟨u⟩ ⟨v⟩ huv
    rw [isSortedAlphaReachableFrom_iff]
    cases u with
    | p =>
        cases v with
        | p => exact absurd rfl huv
        | x => exact Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)
        | y => exact Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩)
        | z =>
            refine Or.inr ⟨hy, Or.inl ⟨rfl, Or.inr rfl⟩, ?_, ?_⟩
            · rw [fourPtSpace_dist_py, fourPtSpace_dist_pz]
              exact le_rfl
            · rw [fourPtSpace_dist_yz, fourPtSpace_dist_pz]
              change α₁ * (1 / α₁) ≤ 1
              rw [mul_one_div_cancel (ne_of_gt hα₁_pos)]
    | x => exact Or.inl (Or.inr ⟨fun h ↦ FourPt.noConfusion (congrArg FourPtSpace.pt h), huv⟩)
    | y => exact Or.inl (Or.inr ⟨fun h ↦ FourPt.noConfusion (congrArg FourPtSpace.pt h), huv⟩)
    | z => exact Or.inl (Or.inr ⟨fun h ↦ FourPt.noConfusion (congrArg FourPtSpace.pt h), huv⟩)
  have hrow : ∀ u : FourPtSpace M, ∃ out : Finset (FourPtSpace M),
      IsRobustPruneOut true G u (outNeighborFinset G u) α₂ ⊤ out ∧
      (u = hp → out = {hx}) := by
    intro u
    by_cases hup : u = hp
    · subst hup
      let V₀ : Finset (FourPtSpace M) := {hx, hy}
      have hV₀ : ∀ q : FourPtSpace M, q ∈ V₀ ↔
          (q ∈ outNeighborFinset G hp ∨ G.Adj hp q) ∧ q ≠ hp := by
        rintro ⟨q⟩
        cases q <;> simp [V₀, G, hp, hx, hy]
      have hrun : RobustPruneRun true hp α₂ ⊤ V₀ ∅ {hx} := by
        refine RobustPruneRun.step_cont V₀ ∅ hx {hx} ∅ {hx}
          (by simp [V₀]) ?_ (fun q ↦ by simp) (ENat.natCast_ne_top _) ?_
          (RobustPruneRun.done {hx})
        · intro _ q hq
          simp only [V₀, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact le_rfl
          · rw [fourPtSpace_dist_px, fourPtSpace_dist_py]
            exact le_rfl
        · intro q
          simp only [V₀, Finset.notMem_empty, Finset.mem_insert, Finset.mem_singleton, false_iff,
            not_and, not_not]
          rintro (rfl | rfl)
          · simp [dist_self, dist_nonneg]
          · rw [fourPtSpace_dist_xy, fourPtSpace_dist_py]
            change α₂ * (1 / α₂) ≤ 1
            rw [mul_one_div_cancel (ne_of_gt hα₂_pos)]
      exact ⟨{hx}, isRobustPruneOut_iff.mpr ⟨V₀, hV₀, hrun⟩, fun _ ↦ rfl⟩
    · let V₀ : Finset (FourPtSpace M) := Finset.univ.filter (fun q ↦ G.Adj u q ∧ q ≠ u)
      obtain ⟨out, hout⟩ := robustPruneRun_exists_top true u α₂ V₀ ∅
      refine ⟨out, isRobustPruneOut_iff.mpr ⟨V₀, ?_, hout⟩, fun h ↦ absurd h hup⟩
      intro q
      simp [V₀]
  choose f hf hfp using hrow
  let G' : Digraph (FourPtSpace M) := ⟨fun u v ↦ v ∈ f u⟩
  have hG'out : ∀ u, outNeighborFinset G' u = f u := fun u ↦ by ext q; simp [G']
  have hRP : IsRPTuning true G G' α₂ ⊤ := by
    rw [isRPTuning_iff]
    intro u
    rw [hG'out u]
    exact hf u
  have hge : ((1 / (1 / α₁ + 1 / α₂) : ℝ) : EReal) ≤ reachability G' :=
    coe_le_reachability
      (sorted_rpTuning_general_isSortedAlphaReachable hα₂ hα₁₂ hG hRP).toIsAlphaReachable
  have hle : reachability G' ≤ ((1 / (1 / α₁ + 1 / α₂) : ℝ) : EReal) := by
    refine reachability_le_coe fun β hβ ↦ ?_
    have hnadj : ¬ G'.Adj hp hz := by
      change hz ∉ f hp
      rw [hfp hp rfl]
      simp [hx, hz]
    have huniq : ∀ u, G'.Adj hp u → u = hx := by
      intro u hu
      change u ∈ f hp at hu
      rw [hfp hp rfl] at hu
      exact Finset.mem_singleton.mp hu
    have hpz_ne : hp ≠ hz := fun h ↦ FourPt.noConfusion (congrArg FourPtSpace.pt h)
    have hxz_ne : hx ≠ hz := fun h ↦ FourPt.noConfusion (congrArg FourPtSpace.pt h)
    have hbound := le_div_of_isAlphaReachable_of_unique_outNeighbor hpz_ne hnadj hxz_ne huniq hβ
    have hval : dist hp hz / dist hx hz = 1 / (1 / α₁ + 1 / α₂) := by
      rw [fourPtSpace_dist_pz, fourPtSpace_dist_xz]
      change 1 / ((α₁ + α₂) / (α₁ * α₂)) = 1 / (1 / α₁ + 1 / α₂)
      rw [sortedGeneralBound_eq hα₁_pos hα₂_pos]
      field_simp
    rwa [hval] at hbound
  exact ⟨FourPtSpace M, inferInstance, inferInstance, G, G', hG, hRP, le_antisymm hle hge⟩

/-- Four-point metric counterexample to the literal unsorted-input statement of Theorem 3.2 Part 1
(`main.tex:271, 279`): `D(p, x) < D(p, y)` strictly, yet `D(p, y) = 1 + 1/α₁ > 1 = D(p, z)`
and `D(x, z) = (α₁ + α₂ + 1) / (α₁ * α₂)`. -/
noncomputable def unsortedInputCounterexampleMetric {α₁ α₂ : ℝ} (hα₂ : 1 < α₂) (hα₁₂ : α₂ ≤ α₁) :
    FourPtMetric := by
  have hα₁ : 1 < α₁ := lt_of_lt_of_le hα₂ hα₁₂
  have hα₁_pos : 0 < α₁ := by linarith
  have hα₂_pos : 0 < α₂ := by linarith
  let a : ℝ := 1 / α₁
  let b : ℝ := 1 / α₂
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hab : a ≤ b := one_div_le_one_div_of_le hα₂_pos hα₁₂
  have hb_lt_one : b < 1 := (div_lt_one hα₂_pos).mpr hα₂
  have ha_lt_one : a < 1 := lt_of_le_of_lt hab hb_lt_one
  let ε : ℝ := min (a / 2) ((1 - b) / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_le_a : ε ≤ a / 2 := min_le_left _ _
  have hε_le_b : ε ≤ (1 - b) / 2 := min_le_right _ _
  exact
    { dpx := 1 + a - ε
      dpy := 1 + a
      dpz := 1
      dxy := b * (1 + a)
      dyz := a
      dxz := a + b * (1 + a)
      dpx_pos := by linarith
      dpy_pos := by linarith
      dpz_pos := by norm_num
      dxy_pos := by positivity
      dyz_pos := ha_pos
      dxz_pos := by positivity
      tri_pxy₁ := by nlinarith
      tri_pxy₂ := by nlinarith
      tri_pxy₃ := by nlinarith
      tri_pxz₁ := by nlinarith
      tri_pxz₂ := by nlinarith
      tri_pxz₃ := by nlinarith
      tri_pyz₁ := by linarith
      tri_pyz₂ := by linarith
      tri_pyz₃ := by linarith
      tri_xyz₁ := by linarith
      tri_xyz₂ := by nlinarith
      tri_xyz₃ := by linarith }

/-- Counterexample disproving the literal unsorted-input hypothesis of Theorem 3.2 Part 1
(`main.tex:271, 279`): for every `α₁ ≥ α₂ > 1`, there exists a four-point metric space `P` and
an (unsorted) `α₁`-reachable graph `G` such that **every** sorted `RP-Tuning` output `G'` fails
to be `1 / (1 / α₁ + 1 / α₂)`-reachable. -/
theorem sorted_rpTuning_general_counterexample_without_sorted_input
    {α₁ α₂ : ℝ} (hα₂ : 1 < α₂) (hα₁₂ : α₂ ≤ α₁) :
    ∃ (P : Type) (_ : MetricSpace P) (_ : Fintype P) (G : Digraph P),
      IsAlphaReachable G α₁ ∧
      ∀ G' : Digraph P, IsRPTuning true G G' α₂ ⊤ →
        ¬ IsAlphaReachable G' (1 / (1 / α₁ + 1 / α₂)) := by
  have hα₁ : 1 < α₁ := lt_of_lt_of_le hα₂ hα₁₂
  have hα₁_pos : 0 < α₁ := by linarith
  have hα₂_pos : 0 < α₂ := by linarith
  let M := unsortedInputCounterexampleMetric hα₂ hα₁₂
  let hp : FourPtSpace M := ⟨.p⟩
  let hx : FourPtSpace M := ⟨.x⟩
  let hy : FourPtSpace M := ⟨.y⟩
  let hz : FourPtSpace M := ⟨.z⟩
  let G : Digraph (FourPtSpace M) :=
    ⟨fun u v ↦ (u = hp ∧ (v = hx ∨ v = hy)) ∨ (u ≠ hp ∧ u ≠ v)⟩
  have hG : IsAlphaReachable G α₁ := by
    rw [isAlphaReachable_iff]
    rintro ⟨u⟩ ⟨v⟩ huv
    rw [isAlphaReachableFrom_iff]
    cases u with
    | p =>
        cases v with
        | p => exact absurd rfl huv
        | x => exact Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)
        | y => exact Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩)
        | z =>
            refine Or.inr ⟨hy, Or.inl ⟨rfl, Or.inr rfl⟩, ?_⟩
            rw [fourPtSpace_dist_yz, fourPtSpace_dist_pz]
            change α₁ * (1 / α₁) ≤ 1
            rw [mul_one_div_cancel (ne_of_gt hα₁_pos)]
    | x => exact Or.inl (Or.inr ⟨fun h ↦ FourPt.noConfusion (congrArg FourPtSpace.pt h), huv⟩)
    | y => exact Or.inl (Or.inr ⟨fun h ↦ FourPt.noConfusion (congrArg FourPtSpace.pt h), huv⟩)
    | z => exact Or.inl (Or.inr ⟨fun h ↦ FourPt.noConfusion (congrArg FourPtSpace.pt h), huv⟩)
  have hdpx_lt_dpy : dist hp hx < dist hp hy := by
    rw [fourPtSpace_dist_px, fourPtSpace_dist_py]
    have hε_pos : 0 < min (1 / α₁ / 2) ((1 - 1 / α₂) / 2) := by
      refine lt_min (by positivity) ?_
      have hb : 1 / α₂ < 1 := (div_lt_one hα₂_pos).mpr hα₂
      linarith
    change 1 + 1 / α₁ - min (1 / α₁ / 2) ((1 - 1 / α₂) / 2) < 1 + 1 / α₁
    linarith
  refine ⟨FourPtSpace M, inferInstance, inferInstance, G, hG, ?_⟩
  intro G' hRP hreach
  obtain ⟨V₀, hV₀, hrun⟩ := isRobustPruneOut_iff.mp ((isRPTuning_iff.mp hRP) hp)
  have hV₀_eq : ∀ q : FourPtSpace M, q ∈ V₀ ↔ q = hx ∨ q = hy := by
    rintro ⟨q⟩
    cases q <;> simp [hV₀, G, hp, hx, hy]
  have hout_eq : outNeighborFinset G' hp = {hx} := by
    generalize hN0 : (∅ : Finset (FourPtSpace M)) = N0 at hrun
    cases hrun with
    | done =>
        have hmem : hx ∈ (∅ : Finset (FourPtSpace M)) := (hV₀_eq hx).mpr (Or.inl rfl)
        exact absurd hmem (Finset.notMem_empty hx)
    | step_break _ _ _ _ _ _ _ hR =>
        exact absurd hR (ENat.natCast_ne_top _)
    | step_cont V N pStar N' V' out hpStar hmin hN' _ hV' hnext =>
        have hpStar_x : pStar = hx := by
          rcases (hV₀_eq pStar).mp hpStar with rfl | rfl
          · rfl
          · have hle := hmin rfl hx ((hV₀_eq hx).mpr (Or.inl rfl))
            linarith
        subst hpStar_x
        have hN'_eq : N' = {hx} := by
          ext q
          simp [hN', ← hN0]
        have hV'_eq : V' = ∅ := by
          ext q
          simp only [hV', hV₀_eq, Finset.notMem_empty, iff_false, not_and, not_not]
          rintro (rfl | rfl)
          · simp [dist_self, dist_nonneg]
          · rw [fourPtSpace_dist_xy, fourPtSpace_dist_py]
            change α₂ * ((1 / α₂) * (1 + 1 / α₁)) ≤ 1 + 1 / α₁
            have : α₂ * ((1 / α₂) * (1 + 1 / α₁)) = 1 + 1 / α₁ := by
              field_simp
            linarith
        subst hV'_eq
        cases hnext with
        | done => exact hN'_eq
        | step_break _ _ q _ hq _ _ _ => exact absurd hq (Finset.notMem_empty q)
        | step_cont _ _ q _ _ _ hq _ _ _ _ _ => exact absurd hq (Finset.notMem_empty q)
  have hnadj : ¬ G'.Adj hp hz := by
    intro hadj
    have hmem : hz ∈ outNeighborFinset G' hp := mem_outNeighborFinset.mpr hadj
    rw [hout_eq] at hmem
    simp [hx, hz] at hmem
  have huniq : ∀ u, G'.Adj hp u → u = hx := by
    intro u hu
    have hmem : u ∈ outNeighborFinset G' hp := mem_outNeighborFinset.mpr hu
    rw [hout_eq] at hmem
    exact Finset.mem_singleton.mp hmem
  have hpz_ne : hp ≠ hz := fun h ↦ FourPt.noConfusion (congrArg FourPtSpace.pt h)
  have hxz_ne : hx ≠ hz := fun h ↦ FourPt.noConfusion (congrArg FourPtSpace.pt h)
  have hle := le_div_of_isAlphaReachable_of_unique_outNeighbor hpz_ne hnadj hxz_ne huniq hreach
  have hstrict : dist hp hz / dist hx hz < 1 / (1 / α₁ + 1 / α₂) := by
    rw [fourPtSpace_dist_pz, fourPtSpace_dist_xz]
    change 1 / (1 / α₁ + 1 / α₂ * (1 + 1 / α₁)) < 1 / (1 / α₁ + 1 / α₂)
    have hpos : 0 < 1 / α₁ + 1 / α₂ := by positivity
    have hlt : 1 / α₁ + 1 / α₂ < 1 / α₁ + 1 / α₂ * (1 + 1 / α₁) := by
      have : 0 < (1 / α₂) * (1 / α₁) := by positivity
      linarith
    exact one_div_lt_one_div_of_lt hpos hlt
  linarith

end SortedGeneralReachability

end Papers.arxiv_2602_08097
