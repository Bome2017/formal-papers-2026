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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2602_08097.Defs

import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Unsorted Reachability Bounds for RP-Tuning

This module formalizes Section 3.1 of *Prune, Don't Rebuild: Efficiently Tuning α-Reachable Graphs
for Nearest Neighbor Search* (`arXiv:2602.08097`), proving:

* Lemma 3.4 (`lem:reduceunsorted`, `main.tex:319-332`): reduction of the worst-case reachability
  of `UnsortedRobustPrune` to a four-point metric optimization problem.
* Lemma 3.5 (`lem:unsorted-example`, `main.tex:343-350`): exact optimality of
  `(α₁ + α₂ + 1) / (α₁ * α₂)` in `ℝ` and in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`).
* Theorem 3.1 (`thm:unsorted`, `main.tex:262-265`): the exact worst-case reachability
  `α₁ * α₂ / (α₁ + α₂ + 1) = 1 / (1 / α₁ + 1 / α₂ + 1 / (α₁ * α₂))`, together with a proof
  that the literal formula `1 / (1 / α₁ + 1 / α₂ + 1)` in Table 1 (`main.tex:243`) and
  Theorem 3.1 (`main.tex:264`) is strictly smaller than the true worst-case reachability for all
  `α₁ ≥ α₂ > 1`.
-/

public section

namespace Papers.arxiv_2602_08097

section UnsortedOptimization

variable {X : Type*} [MetricSpace X]

/-- Feasibility constraints of the normalized four-point optimization problem in Lemma 3.4
(`lem:reduceunsorted`, `main.tex:322-331`). -/
def UnsortedFeasible (α₁ α₂ : ℝ) (p x y z : X) : Prop :=
  dist y z ≤ 1 / α₁ ∧ dist x y ≤ dist p y / α₂ ∧ dist p z = 1

/-- Scale-invariant feasibility constraints of the four-point optimization problem in Section 3.1
(`main.tex:309-315`). -/
def UnsortedRatioFeasible (α₁ α₂ : ℝ) (p x y z : X) : Prop :=
  p ≠ z ∧ dist y z ≤ dist p z / α₁ ∧ dist x y ≤ dist p y / α₂

/-- Triangle-inequality upper bound for the scale-invariant unsorted optimization problem
(`main.tex:335-341`). -/
theorem unsortedRatioFeasible_div_le {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {p x y z : X} (h : UnsortedRatioFeasible α₁ α₂ p x y z) :
    dist x z / dist p z ≤ (α₁ + α₂ + 1) / (α₁ * α₂) := by
  rcases h with ⟨hpz, hyz, hxy⟩
  have hdpz : 0 < dist p z := dist_pos.mpr hpz
  have hpy : dist p y ≤ dist p z + dist y z := by
    simpa [dist_comm z y] using dist_triangle p z y
  have hstep1 : dist x z ≤ dist x y + dist y z := dist_triangle x y z
  have hstep2 : dist x y ≤ (dist p z + dist y z) / α₂ :=
    le_trans hxy (div_le_div_of_nonneg_right hpy hα₂.le)
  have hstep3 : dist p z + dist y z ≤ dist p z + dist p z / α₁ := by linarith
  have hstep4 : dist x z ≤ (dist p z + dist p z / α₁) / α₂ + dist p z / α₁ := by
    have hdiv := div_le_div_of_nonneg_right hstep3 hα₂.le
    linarith
  have halg : (dist p z + dist p z / α₁) / α₂ + dist p z / α₁ =
      dist p z * ((α₁ + α₂ + 1) / (α₁ * α₂)) := by
    field_simp
    ring
  rw [halg] at hstep4
  exact (div_le_iff₀ hdpz).mpr (by linarith)

/-- Triangle-inequality upper bound for the normalized unsorted optimization problem
(`main.tex:335-341`): `dist x z ≤ (α₁ + α₂ + 1) / (α₁ * α₂)`. -/
theorem unsortedFeasible_dist_le {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {p x y z : X} (h : UnsortedFeasible α₁ α₂ p x y z) :
    dist x z ≤ (α₁ + α₂ + 1) / (α₁ * α₂) := by
  rcases h with ⟨hyz, hxy, hpz⟩
  have hne : p ≠ z := by
    intro heq
    rw [heq, dist_self] at hpz
    linarith
  have hrat : UnsortedRatioFeasible α₁ α₂ p x y z :=
    ⟨hne, by simpa [hpz] using hyz, hxy⟩
  have hle := unsortedRatioFeasible_div_le hα₁ hα₂ hrat
  simpa [hpz] using hle

/-- Lemma 3.5 (`lem:unsorted-example`, `main.tex:343-350`) in `ℝ`: four collinear points achieving
equality `dist x z = (α₁ + α₂ + 1) / (α₁ * α₂)`. -/
theorem unsorted_example_real {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ∃ p x y z : ℝ, UnsortedFeasible α₁ α₂ p x y z ∧
      dist x z = (α₁ + α₂ + 1) / (α₁ * α₂) := by
  let p : ℝ := 0
  let z : ℝ := 1
  let y : ℝ := 1 + 1 / α₁
  let x : ℝ := 1 + 1 / α₁ + (1 + 1 / α₁) / α₂
  refine ⟨p, x, y, z, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hpos : 0 ≤ 1 / α₁ := by positivity
    rw [Real.dist_eq]
    have hsub : y - z = 1 / α₁ := by simp [y, z]
    rw [hsub, abs_of_nonneg hpos]
  · have hpos1 : 0 ≤ (1 + 1 / α₁) / α₂ := by positivity
    have hpos2 : 0 ≤ 1 + 1 / α₁ := by positivity
    rw [Real.dist_eq, Real.dist_eq]
    have hsub1 : x - y = (1 + 1 / α₁) / α₂ := by simp [x, y]
    have hsub2 : p - y = -(1 + 1 / α₁) := by simp [p, y]
    rw [hsub1, abs_of_nonneg hpos1, hsub2, abs_neg, abs_of_nonneg hpos2]
  · simp [p, z, Real.dist_eq]
  · have hpos : 0 ≤ 1 / α₁ + (1 + 1 / α₁) / α₂ := by positivity
    rw [Real.dist_eq]
    have hsub : x - z = 1 / α₁ + (1 + 1 / α₁) / α₂ := by
      simp only [x, z]
      ring
    rw [hsub, abs_of_nonneg hpos]
    field_simp
    ring

/-- Lemma 3.5 (`lem:unsorted-example`, `main.tex:343-350`) in `EuclideanSpace ℝ (Fin d)` for any
dimension `d ≥ 1`. -/
theorem unsorted_example_euclidean {d : ℕ} (hd : 1 ≤ d) {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    ∃ p x y z : EuclideanSpace ℝ (Fin d), UnsortedFeasible α₁ α₂ p x y z ∧
      dist x z = (α₁ + α₂ + 1) / (α₁ * α₂) := by
  let i0 : Fin d := ⟨0, hd⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hdist_smul : ∀ a b : ℝ, dist (a • e0) (b • e0) = |a - b| := by
    intro a b
    rw [dist_eq_norm, ← sub_smul, norm_smul, he0, mul_one, Real.norm_eq_abs]
  obtain ⟨p, x, y, z, ⟨hyz, hxy, hpz⟩, hxz⟩ := unsorted_example_real hα₁ hα₂
  refine ⟨p • e0, x • e0, y • e0, z • e0, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [hdist_smul, Real.dist_eq] using hyz
  · simpa [hdist_smul, Real.dist_eq] using hxy
  · simpa [hdist_smul, Real.dist_eq] using hpz
  · simpa [hdist_smul, Real.dist_eq] using hxz

/-- Exact optimum of the unsorted optimization problem in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`):
`OPT = (α₁ + α₂ + 1) / (α₁ * α₂)`. -/
theorem unsortedOpt_isGreatest_euclidean {d : ℕ} (hd : 1 ≤ d) {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    IsGreatest
      {r : ℝ | ∃ p x y z : EuclideanSpace ℝ (Fin d),
        UnsortedFeasible α₁ α₂ p x y z ∧ r = dist x z}
      ((α₁ + α₂ + 1) / (α₁ * α₂)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, x, y, z, hfeas, hval⟩ := unsorted_example_euclidean hd hα₁ hα₂
    exact ⟨p, x, y, z, hfeas, hval.symm⟩
  · rintro r ⟨p, x, y, z, hfeas, rfl⟩
    exact unsortedFeasible_dist_le hα₁ hα₂ hfeas

end UnsortedOptimization

section UnsortedReachability

/-- Lemma 3.4 (`lem:reduceunsorted`, `main.tex:319-332`), lower-bound direction: if `opt > 0`
upper-bounds `dist x z / dist p z` over all `UnsortedRatioFeasible` quadruples in `P`, then
applying `UnsortedRobustPrune(p, N_out(p), α₂, ∞)` to an `α₁`-reachable graph `G` yields a
`min α₂ (1 / opt)`-reachable graph `G'`. -/
theorem unsorted_rpTuning_isAlphaReachable_of_opt {P : Type*} [MetricSpace P] [Fintype P]
    {α₁ α₂ opt : ℝ} (hα₁ : 1 < α₁) (hα₂_pos : 0 < α₂) (hα₂ : α₂ ≤ α₁) (hopt : 0 < opt)
    (hbound : ∀ p x y z : P, UnsortedRatioFeasible α₁ α₂ p x y z →
      dist x z / dist p z ≤ opt)
    {G G' : Digraph P} (hG : IsAlphaReachable G α₁)
    (hRP : IsRPTuning false G G' α₂ ⊤) :
    IsAlphaReachable G' (min α₂ (1 / opt)) := by
  have hα₁_pos : 0 < α₁ := by linarith
  rw [isAlphaReachable_iff]
  intro p z hpz
  rw [isAlphaReachableFrom_iff]
  by_cases hadj' : G'.Adj p z
  · exact Or.inl hadj'
  · right
    obtain ⟨V₀, hV₀, hrun⟩ := isRobustPruneOut_iff.mp ((isRPTuning_iff.mp hRP) p)
    have hV₀_iff : ∀ q, q ∈ V₀ ↔ G.Adj p q ∧ q ≠ p := by
      intro q
      simpa using hV₀ q
    by_cases hadj : G.Adj p z
    · have hzV₀ : z ∈ V₀ := (hV₀_iff z).mpr ⟨hadj, hpz.symm⟩
      rcases hrun.pruning_spec z hzV₀ with hz_out | ⟨x, hx_out, hxz, -⟩
      · exact absurd (mem_outNeighborFinset.mp hz_out) hadj'
      · refine ⟨x, mem_outNeighborFinset.mp hx_out, ?_⟩
        exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg) hxz
    · rcases isAlphaReachableFrom_iff.mp (isAlphaReachable_iff.mp hG p z hpz) with
          hpz_adj | ⟨y, hpy_adj, hyz⟩
      · exact absurd hpz_adj hadj
      · have hyp : y ≠ p := by
          intro heq
          subst heq
          have hpos : 0 < dist y z := dist_pos.mpr hpz
          nlinarith
        have hyV₀ : y ∈ V₀ := (hV₀_iff y).mpr ⟨hpy_adj, hyp⟩
        rcases hrun.pruning_spec y hyV₀ with hy_out | ⟨x, hx_out, hxy, -⟩
        · refine ⟨y, mem_outNeighborFinset.mp hy_out, ?_⟩
          have hmin : min α₂ (1 / opt) ≤ α₁ := le_trans (min_le_left _ _) hα₂
          exact le_trans (mul_le_mul_of_nonneg_right hmin dist_nonneg) hyz
        · refine ⟨x, mem_outNeighborFinset.mp hx_out, ?_⟩
          have hfeas : UnsortedRatioFeasible α₁ α₂ p x y z :=
            ⟨hpz, (le_div_iff₀ hα₁_pos).mpr (by linarith),
              (le_div_iff₀ hα₂_pos).mpr (by linarith)⟩
          have hrat := hbound p x y z hfeas
          have hdpz : 0 < dist p z := dist_pos.mpr hpz
          have hdxz : dist x z ≤ opt * dist p z := (div_le_iff₀ hdpz).mp hrat
          have hinv : (1 / opt) * dist x z ≤ dist p z := by
            rw [one_div, inv_mul_le_iff₀ hopt]
            exact hdxz
          exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg) hinv

/-- Lemma 3.4 (`lem:reduceunsorted`, `main.tex:319-332`), upper-bound (tightness) direction:
any four distinct points `(p, x, y, z)` in a metric space `X` satisfying `UnsortedRatioFeasible`
induce an `α₁`-reachable four-point graph `G` and an `UnsortedRobustPrune` output `G'` with
`reachability G' ≤ (dist p z / dist x z : EReal)`. -/
theorem unsorted_rpTuning_tight_of_four_points {X : Type*} [MetricSpace X]
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    {p x y z : X} (hpx : p ≠ x) (hpy : p ≠ y) (hpz : p ≠ z)
    (hxz_ne : x ≠ z)
    (hfeas : UnsortedRatioFeasible α₁ α₂ p x y z) :
    ∃ (P : Finset X) (G G' : Digraph P),
      IsAlphaReachable G α₁ ∧
      IsRPTuning false G G' α₂ ⊤ ∧
      reachability G' ≤ ((dist p z / dist x z : ℝ) : EReal) := by
  classical
  let P : Finset X := {p, x, y, z}
  let hpP : P := ⟨p, by simp [P]⟩
  let hxP : P := ⟨x, by simp [P]⟩
  let hyP : P := ⟨y, by simp [P]⟩
  let hzP : P := ⟨z, by simp [P]⟩
  let G : Digraph P :=
    ⟨fun u v ↦ (u = hpP ∧ (v = hxP ∨ v = hyP)) ∨ (u ≠ hpP ∧ u ≠ v)⟩
  have hG : IsAlphaReachable G α₁ := by
    rw [isAlphaReachable_iff]
    intro u v huv
    rw [isAlphaReachableFrom_iff]
    by_cases hup : u = hpP
    · subst hup
      have hv_cases : v = hpP ∨ v = hxP ∨ v = hyP ∨ v = hzP := by
        have hmem : v.1 ∈ P := v.2
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2 | h3 | h4 <;>
          [left; (right; left); (right; right; left); (right; right; right)] <;>
          exact Subtype.ext ‹_›
      rcases hv_cases with rfl | rfl | rfl | rfl
      · exact absurd rfl huv
      · exact Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩)
      · refine Or.inr ⟨hyP, Or.inl ⟨rfl, Or.inr rfl⟩, ?_⟩
        have hyz := hfeas.2.1
        have hmul := (le_div_iff₀ hα₁).mp hyz
        change α₁ * dist y z ≤ dist p z
        linarith
    · exact Or.inl (Or.inr ⟨hup, huv⟩)
  have hrow : ∀ u : P, ∃ out : Finset P,
      IsRobustPruneOut false G u (outNeighborFinset G u) α₂ ⊤ out ∧
      (u = hpP → out = {hxP}) := by
    intro u
    by_cases hup : u = hpP
    · subst hup
      let V₀ : Finset P := {hxP, hyP}
      have hV₀ : ∀ q : P, q ∈ V₀ ↔ (q ∈ outNeighborFinset G hpP ∨ G.Adj hpP q) ∧ q ≠ hpP := by
        intro q
        simp only [V₀, Finset.mem_insert, Finset.mem_singleton, mem_outNeighborFinset, or_self,
          G, true_and, ne_eq, not_true_eq_false, false_and, or_false]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, fun h ↦ hpx (congrArg Subtype.val h).symm⟩
          · exact ⟨Or.inr rfl, fun h ↦ hpy (congrArg Subtype.val h).symm⟩
        · exact fun h ↦ h.1
      have hrun : RobustPruneRun false hpP α₂ ⊤ V₀ ∅ {hxP} := by
        refine RobustPruneRun.step_cont V₀ ∅ hxP {hxP} ∅ {hxP}
          (by simp [V₀]) (fun h ↦ by cases h) (fun q ↦ by simp) (ENat.natCast_ne_top _) ?_
          (RobustPruneRun.done {hxP})
        intro q
        simp only [V₀, Finset.notMem_empty, Finset.mem_insert, Finset.mem_singleton, false_iff,
          not_and, not_not]
        rintro (rfl | rfl)
        · simp [dist_self, dist_nonneg]
        · have hxy := hfeas.2.2
          have hmul := (le_div_iff₀ hα₂).mp hxy
          change α₂ * dist x y ≤ dist p y
          linarith
      exact ⟨{hxP}, isRobustPruneOut_iff.mpr ⟨V₀, hV₀, hrun⟩, fun _ ↦ rfl⟩
    · let V₀ : Finset P := Finset.univ.filter (fun q ↦ G.Adj u q ∧ q ≠ u)
      obtain ⟨out, hout⟩ := robustPruneRun_exists_top false u α₂ V₀ ∅
      refine ⟨out, isRobustPruneOut_iff.mpr ⟨V₀, ?_, hout⟩, fun h ↦ absurd h hup⟩
      intro q
      simp [V₀]
  choose f hf hfp using hrow
  let G' : Digraph P := ⟨fun u v ↦ v ∈ f u⟩
  have hG'out : ∀ u : P, outNeighborFinset G' u = f u := by
    intro u
    ext q
    simp [G']
  have hRP : IsRPTuning false G G' α₂ ⊤ := by
    rw [isRPTuning_iff]
    intro u
    rw [hG'out u]
    exact hf u
  have hreach : reachability G' ≤ ((dist p z / dist x z : ℝ) : EReal) := by
    refine reachability_le_coe fun β hβ ↦ ?_
    have hpzP : hpP ≠ hzP := fun h ↦ hpz (congrArg Subtype.val h)
    have hxzP : hxP ≠ hzP := fun h ↦ hxz_ne (congrArg Subtype.val h)
    have hnadj : ¬ G'.Adj hpP hzP := by
      change hzP ∉ f hpP
      rw [hfp hpP rfl]
      simp [hxzP.symm]
    have huniq : ∀ u : P, G'.Adj hpP u → u = hxP := by
      intro u hu
      change u ∈ f hpP at hu
      rw [hfp hpP rfl] at hu
      exact Finset.mem_singleton.mp hu
    have hle := le_div_of_isAlphaReachable_of_unique_outNeighbor hpzP hnadj hxzP huniq hβ
    exact hle
  exact ⟨P, G, G', hG, hRP, hreach⟩

/-- Algebraic equivalence between `(α₁ * α₂) / (α₁ + α₂ + 1)` and
`1 / (1 / α₁ + 1 / α₂ + 1 / (α₁ * α₂))`. -/
theorem unsortedBound_eq {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    (α₁ * α₂) / (α₁ + α₂ + 1) = 1 / (1 / α₁ + 1 / α₂ + 1 / (α₁ * α₂)) := by
  have hden : α₁ + α₂ + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Theorem 3.1 (`thm:unsorted`, `main.tex:262-265`), lower bound (sharp repaired formula matching
the proof at `main.tex:387`): for any finite metric space `P`, `α₁ ≥ α₂ > 1`, `α₁`-reachable graph
`G`, and `UnsortedRobustPrune` output `G'`, `G'` is `(α₁ * α₂) / (α₁ + α₂ + 1)`-reachable. -/
theorem unsorted_rpTuning_isAlphaReachable {P : Type*} [MetricSpace P] [Fintype P]
    {α₁ α₂ : ℝ} (hα₂ : 1 < α₂) (hα₁₂ : α₂ ≤ α₁)
    {G G' : Digraph P} (hG : IsAlphaReachable G α₁)
    (hRP : IsRPTuning false G G' α₂ ⊤) :
    IsAlphaReachable G' ((α₁ * α₂) / (α₁ + α₂ + 1)) := by
  have hα₁ : 1 < α₁ := lt_of_lt_of_le hα₂ hα₁₂
  have hα₁_pos : 0 < α₁ := by linarith
  have hα₂_pos : 0 < α₂ := by linarith
  have hopt_pos : 0 < (α₁ + α₂ + 1) / (α₁ * α₂) := by positivity
  have hmin_reach := unsorted_rpTuning_isAlphaReachable_of_opt hα₁ hα₂_pos hα₁₂ hopt_pos
    (fun _ _ _ _ h ↦ unsortedRatioFeasible_div_le hα₁_pos hα₂_pos h) hG hRP
  have hinv_eq : 1 / ((α₁ + α₂ + 1) / (α₁ * α₂)) = (α₁ * α₂) / (α₁ + α₂ + 1) := by
    field_simp
  have hle : (α₁ * α₂) / (α₁ + α₂ + 1) ≤ α₂ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hmin_eq : min α₂ (1 / ((α₁ + α₂ + 1) / (α₁ * α₂))) = (α₁ * α₂) / (α₁ + α₂ + 1) := by
    rw [hinv_eq, min_eq_right hle]
  rwa [hmin_eq] at hmin_reach

/-- Theorem 3.1 (`thm:unsorted`, `main.tex:262-265`), tightness in Euclidean (and hence general)
metric spaces: for any `d ≥ 1` and `α₁ ≥ α₂ > 1`, there exists a four-point dataset `P` in
`EuclideanSpace ℝ (Fin d)`, an `α₁`-reachable graph `G`, and an `UnsortedRobustPrune` output `G'`
whose exact reachability equals `(α₁ * α₂) / (α₁ + α₂ + 1)`. -/
theorem unsorted_rpTuning_tight_euclidean {d : ℕ} (hd : 1 ≤ d)
    {α₁ α₂ : ℝ} (hα₂ : 1 < α₂) (hα₁₂ : α₂ ≤ α₁) :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin d))) (G G' : Digraph P),
      IsAlphaReachable G α₁ ∧
      IsRPTuning false G G' α₂ ⊤ ∧
      reachability G' = (((α₁ * α₂) / (α₁ + α₂ + 1) : ℝ) : EReal) := by
  have hα₁ : 1 < α₁ := lt_of_lt_of_le hα₂ hα₁₂
  have hα₁_pos : 0 < α₁ := by linarith
  have hα₂_pos : 0 < α₂ := by linarith
  let i0 : Fin d := ⟨0, hd⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hdist_smul : ∀ a b : ℝ, dist (a • e0) (b • e0) = |a - b| := by
    intro a b
    rw [dist_eq_norm, ← sub_smul, norm_smul, he0, mul_one, Real.norm_eq_abs]
  have hne_smul : ∀ {a b : ℝ}, a ≠ b → a • e0 ≠ b • e0 := by
    intro a b hab heq
    have h0 : dist (a • e0) (b • e0) = 0 := by rw [heq, dist_self]
    rw [hdist_smul, abs_eq_zero, sub_eq_zero] at h0
    exact hab h0
  let pR : ℝ := 0
  let zR : ℝ := 1
  let yR : ℝ := 1 + 1 / α₁
  let xR : ℝ := 1 + 1 / α₁ + (1 + 1 / α₁) / α₂
  have hpz_lt : pR < zR := by simp [pR, zR]
  have hzy_lt : zR < yR := by
    simp only [zR, yR]
    have : 0 < 1 / α₁ := by positivity
    linarith
  have hyx_lt : yR < xR := by
    simp only [yR, xR]
    have : 0 < (1 + 1 / α₁) / α₂ := by positivity
    linarith
  have hfeas : UnsortedRatioFeasible α₁ α₂ (pR • e0) (xR • e0) (yR • e0) (zR • e0) := by
    refine ⟨hne_smul (ne_of_lt hpz_lt), ?_, ?_⟩
    · rw [hdist_smul, hdist_smul]
      have h1 : yR - zR = 1 / α₁ := by simp [yR, zR]
      have h2 : pR - zR = -1 := by simp [pR, zR]
      rw [h1, h2, abs_neg, abs_one, abs_of_nonneg (by positivity)]
    · rw [hdist_smul, hdist_smul]
      have h1 : xR - yR = (1 + 1 / α₁) / α₂ := by simp [xR, yR]
      have h2 : pR - yR = -(1 + 1 / α₁) := by simp [pR, yR]
      rw [h1, h2, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  obtain ⟨P, G, G', hG, hRP, hle⟩ := unsorted_rpTuning_tight_of_four_points hα₁_pos hα₂_pos
    (hne_smul (ne_of_lt (lt_trans (lt_trans hpz_lt hzy_lt) hyx_lt)))
    (hne_smul (ne_of_lt (lt_trans hpz_lt hzy_lt)))
    (hne_smul (ne_of_lt hpz_lt))
    (hne_smul (ne_of_gt (lt_trans hzy_lt hyx_lt)))
    hfeas
  have hratio : dist (pR • e0) (zR • e0) / dist (xR • e0) (zR • e0) =
      (α₁ * α₂) / (α₁ + α₂ + 1) := by
    rw [hdist_smul, hdist_smul]
    have h1 : pR - zR = -1 := by simp [pR, zR]
    have h2 : xR - zR = 1 / α₁ + (1 + 1 / α₁) / α₂ := by
      simp only [xR, zR]
      ring
    rw [h1, abs_neg, abs_one, h2, abs_of_nonneg (by positivity)]
    have hden : α₁ + α₂ + 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hratio] at hle
  have hge : (((α₁ * α₂) / (α₁ + α₂ + 1) : ℝ) : EReal) ≤ reachability G' :=
    coe_le_reachability (unsorted_rpTuning_isAlphaReachable hα₂ hα₁₂ hG hRP)
  exact ⟨P, G, G', hG, hRP, le_antisymm hle hge⟩

/-- Disproof of the literal unsorted formula `1 / (1 / α₁ + 1 / α₂ + 1)` in Table 1 (`main.tex:243`)
and Theorem 3.1 (`main.tex:264`): for every `α₁ ≥ α₂ > 1`, the literal formula is strictly smaller
than the true worst-case reachability `(α₁ * α₂) / (α₁ + α₂ + 1)`, so every `UnsortedRobustPrune`
output `G'` has reachability strictly exceeding `1 / (1 / α₁ + 1 / α₂ + 1)`. -/
theorem unsorted_literal_formula_strictly_lt_reachability {P : Type*} [MetricSpace P] [Fintype P]
    {α₁ α₂ : ℝ} (hα₂ : 1 < α₂) (hα₁₂ : α₂ ≤ α₁)
    {G G' : Digraph P} (hG : IsAlphaReachable G α₁)
    (hRP : IsRPTuning false G G' α₂ ⊤) :
    ((1 / (1 / α₁ + 1 / α₂ + 1) : ℝ) : EReal) < reachability G' := by
  have hα₁ : 1 < α₁ := lt_of_lt_of_le hα₂ hα₁₂
  have hα₁_pos : 0 < α₁ := by linarith
  have hα₂_pos : 0 < α₂ := by linarith
  have hstrict : 1 / (1 / α₁ + 1 / α₂ + 1) < (α₁ * α₂) / (α₁ + α₂ + 1) := by
    rw [unsortedBound_eq hα₁_pos hα₂_pos]
    have hpos1 : 0 < 1 / α₁ + 1 / α₂ + 1 / (α₁ * α₂) := by positivity
    have hlt_den : 1 / α₁ + 1 / α₂ + 1 / (α₁ * α₂) < 1 / α₁ + 1 / α₂ + 1 := by
      have hprod : 1 < α₁ * α₂ := by nlinarith
      have hinv : 1 / (α₁ * α₂) < 1 := (div_lt_one (by positivity)).mpr hprod
      linarith
    exact one_div_lt_one_div_of_lt hpos1 hlt_den
  have hge : (((α₁ * α₂) / (α₁ + α₂ + 1) : ℝ) : EReal) ≤ reachability G' :=
    coe_le_reachability (unsorted_rpTuning_isAlphaReachable hα₂ hα₁₂ hG hRP)
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hstrict) hge

end UnsortedReachability

end Papers.arxiv_2602_08097
