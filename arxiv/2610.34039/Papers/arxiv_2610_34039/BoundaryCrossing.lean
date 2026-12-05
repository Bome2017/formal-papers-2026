module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Uniform Continuity of
   Boundary Crossing for Convex Sets", arXiv:2610.34039, https://arxiv.org/abs/2610.34039.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Author: Douglas S. Bridges
- Title: "Uniform Continuity of Boundary Crossing for Convex Sets"
- Source: arXiv:2610.34039 (v1), https://arxiv.org/abs/2610.34039
- Copyright © 2026 Douglas S. Bridges, licensed under Creative Commons Attribution 4.0
  International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: provided without warranties per Section 5 of CC BY 4.0.
- Adaptation notice: this Lean 4 module is an AI-generated formalization adapted from the
  source preprint. No endorsement by the author or licensor is implied.
-/

public import PaperLib.Topology.MetricSpace.WellContained

/-!
# Boundary Crossing Time and Boundary Crossing Map for Open Convex Sets

This module formalizes the boundary crossing functional $\gamma_{\xi, z}$
(`Convex.boundaryCrossingTime`) and boundary crossing map $\varphi_C(\xi, z)$
(`Convex.boundaryCrossing`) for open convex subsets $C$ of real normed vector spaces, together with
Theorem 1, Lemma 3, and Lemma 4 of Douglas S. Bridges, *Uniform Continuity of Boundary Crossing for
Convex Sets* (`arXiv:2610.34039v1`).

Given a subset $C$ of a real vector space $X$ and points $\xi, z \in X$, we define
$$\gamma_{\xi, z} := \inf\bigl\{t \in [0, 1] \;\big|\; t \xi + (1 - t) z \in C\bigr\}, \qquad
  \varphi_C(\xi, z) := \gamma_{\xi, z} \xi + (1 - \gamma_{\xi, z}) z.$$
When $X$ is a real normed space, $C \subseteq X$ is open and convex, $\xi \in C$, and $z$ belongs to
the metric complement $-C$ (`Metric.metricCompl C`), we prove under standard Lean axioms that:

- $0 < \gamma_{\xi, z} < 1$, and $\varphi_C(\xi, z)$ is the unique point where the closed segment
  $[\xi, z] = \{t \xi + (1 - t) z : 0 \le t \le 1\}$ meets the boundary $\partial C$ (`frontier C`);
- $t \xi + (1 - t) z \in C$ whenever $\gamma_{\xi, z} < t \le 1$, and $t \xi + (1 - t) z \in -C$
  for every $t < \gamma_{\xi, z}$ (including $t < 0$);
- if $t < s \le 1$ satisfy $t \xi + (1 - t) z \in -C$ and $s \xi + (1 - s) z \in C$, then
  $t < \gamma_{\xi, z} < s$;
- $(\xi, z) \mapsto \gamma_{\xi, z}$ is continuous on $C \times (-C)$ (onto $(0, 1)$ when $C$ and
  $-C$ are nonempty), and $(\xi, z) \mapsto \varphi_C(\xi, z)$ is continuous on $C \times (-C)$
  onto $\partial C$.

Under standard Lean axioms, completeness of $X$ and the constructive locatedness hypothesis that
$C \cup (-C)$ be dense in $X$ are not needed in theorem signatures (`Metric.dense_union_metricCompl`
establishes `Dense (C ∪ Metric.metricCompl C)` unconditionally on every pseudometric space), so all
results hold on arbitrary real normed spaces `X`.

## Main declarations

- `Convex.boundaryCrossingTime`, `Convex.boundaryCrossing`, `Convex.boundaryCrossing_eq_lineMap`,
  `Convex.boundaryCrossingTime_of_mem_right`, `Convex.boundaryCrossing_of_mem_right`,
  `Convex.boundaryCrossing_self`, `Convex.boundaryCrossingTime_mem_Icc`,
  `Convex.boundaryCrossing_mem_segment`, `Convex.boundaryCrossingTime_preimage_add_left`,
  `Convex.boundaryCrossing_preimage_add_left`,
  `ContinuousLinearEquiv.boundaryCrossingTime_preimage`,
  `ContinuousLinearEquiv.boundaryCrossing_preimage`:
  boundary crossing parameter and map, degenerate values, segment membership, and affine/linear
  equivariance.
- `Convex.boundaryCrossingTime_pos`, `Convex.boundaryCrossingTime_lt_one`,
  `Convex.boundaryCrossingTime_mem_Ioo`, `Convex.combo_mem_of_boundaryCrossingTime_lt`,
  `Convex.boundaryCrossing_mem_frontier`,
  `Convex.combo_mem_metricCompl_of_nonneg_of_lt_boundaryCrossingTime`,
  `Convex.combo_mem_metricCompl_of_lt_boundaryCrossingTime`,
  `Convex.eq_boundaryCrossingTime_of_combo_mem_frontier`,
  `Convex.segment_inter_frontier_eq_singleton`,
  `Convex.paramSegment_inter_frontier_eq_singleton`,
  `Convex.existsUnique_mem_segment_and_mem_frontier`,
  `Convex.lt_boundaryCrossingTime_and_lt_of_combo_mem`:
  pointwise characterization of $\gamma_{\xi, z}$ and $\varphi_C(\xi, z)$, exterior ray extension,
  unique frontier intersection, and two-sided parameter bracketing.
- `Convex.mapsTo_boundaryCrossingTime`, `Convex.surjOn_boundaryCrossingTime`,
  `Convex.mapsTo_boundaryCrossing`, `Convex.surjOn_boundaryCrossing`,
  `Convex.continuousOn_boundaryCrossingTime`, `Convex.continuousOn_boundaryCrossing`,
  `Convex.boundaryCrossingTime_and_boundaryCrossing_spec`,
  `Convex.exists_continuousOn_boundaryCrossingTime`:
  surjectivity and pointwise continuity on $C \times (-C)$ and full packaged statements.
- `Convex.boundaryCrossingTime_ball_zero_one_real`,
  `Convex.boundaryCrossing_ball_zero_one_real`:
  explicit evaluation on the unit interval $(-1, 1) \subseteq \mathbb{R}$.

## Source correspondence

- `Boundary_crossing_final_251026.tex` (`arXiv:2610.34039v1`):
  -  (Theorem 1): `Convex.boundaryCrossingTime_mem_Ioo`,
    `Convex.segment_inter_frontier_eq_singleton`,
    `Convex.paramSegment_inter_frontier_eq_singleton`,
    `Convex.existsUnique_mem_segment_and_mem_frontier`,
    `Convex.combo_mem_of_boundaryCrossingTime_lt`,
    `Convex.combo_mem_metricCompl_of_nonneg_of_lt_boundaryCrossingTime`,
    `Convex.mapsTo_boundaryCrossingTime`, `Convex.surjOn_boundaryCrossingTime`,
    `Convex.mapsTo_boundaryCrossing`, `Convex.surjOn_boundaryCrossing`,
    `Convex.continuousOn_boundaryCrossingTime`, `Convex.continuousOn_boundaryCrossing`,
    `Convex.boundaryCrossingTime_and_boundaryCrossing_spec`,
    `Convex.exists_continuousOn_boundaryCrossingTime`.
  -  (Lemma 3): `Convex.combo_mem_metricCompl_of_lt_boundaryCrossingTime`.
  -  (Lemma 4): `Convex.lt_boundaryCrossingTime_and_lt_of_combo_mem`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Convex

/-! ### Core Definitions, Segment Membership, and Affine/Linear Equivariance -/

section AlgebraicAPI

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- For a subset `C` of a real vector space `X` and points `ξ, z : X`, the boundary crossing
parameter `γ_{ξ, z} = inf {t ∈ [0, 1] : t • ξ + (1 - t) • z ∈ C}`. -/
noncomputable def boundaryCrossingTime (C : Set X) (ξ z : X) : ℝ :=
  sInf {t ∈ Set.Icc (0 : ℝ) 1 | t • ξ + (1 - t) • z ∈ C}

/-- Equational unfolding of `Convex.boundaryCrossingTime`. -/
theorem boundaryCrossingTime_def (C : Set X) (ξ z : X) :
    boundaryCrossingTime C ξ z = sInf {t ∈ Set.Icc (0 : ℝ) 1 | t • ξ + (1 - t) • z ∈ C} := by
  rfl

/-- The boundary crossing map `φ_C(ξ, z) = γ_{ξ, z} • ξ + (1 - γ_{ξ, z}) • z`, which sends a
pair `(ξ, z) ∈ C × -C` to the unique intersection point of the segment `[ξ, z]` with `∂C`. -/
noncomputable def boundaryCrossing (C : Set X) (ξ z : X) : X :=
  boundaryCrossingTime C ξ z • ξ + (1 - boundaryCrossingTime C ξ z) • z

/-- Equational unfolding of `Convex.boundaryCrossing`. -/
theorem boundaryCrossing_def (C : Set X) (ξ z : X) :
    boundaryCrossing C ξ z =
      boundaryCrossingTime C ξ z • ξ + (1 - boundaryCrossingTime C ξ z) • z := by
  rfl

/-- Representation of `Convex.boundaryCrossing` via `AffineMap.lineMap z ξ`. -/
theorem boundaryCrossing_eq_lineMap (C : Set X) (ξ z : X) :
    boundaryCrossing C ξ z = AffineMap.lineMap z ξ (boundaryCrossingTime C ξ z) := by
  rw [boundaryCrossing_def, AffineMap.lineMap_apply_module, add_comm]

private theorem bddBelow_crossingSet (C : Set X) (ξ z : X) :
    BddBelow {t ∈ Set.Icc (0 : ℝ) 1 | t • ξ + (1 - t) • z ∈ C} :=
  ⟨0, fun _ ht ↦ ht.1.1⟩

private theorem one_mem_crossingSet {C : Set X} {ξ : X} (hξ : ξ ∈ C) (z : X) :
    (1 : ℝ) ∈ {t ∈ Set.Icc (0 : ℝ) 1 | t • ξ + (1 - t) • z ∈ C} := by
  refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [one_smul, sub_self, zero_smul, add_zero]
  exact hξ

/-- When the second endpoint `z` already lies in `C`, the boundary crossing parameter vanishes. -/
@[simp, grind =]
theorem boundaryCrossingTime_of_mem_right {C : Set X} {ξ z : X} (hz : z ∈ C) :
    boundaryCrossingTime C ξ z = 0 := by
  have h0 : (0 : ℝ) ∈ {t ∈ Set.Icc (0 : ℝ) 1 | t • ξ + (1 - t) • z ∈ C} := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [zero_smul, sub_zero, one_smul, zero_add]
    exact hz
  exact le_antisymm (csInf_le (bddBelow_crossingSet C ξ z) h0)
    (le_csInf ⟨0, h0⟩ fun _ ht ↦ ht.1.1)

/-- When the second endpoint `z` already lies in `C`, the boundary crossing point equals `z`. -/
@[simp, grind =]
theorem boundaryCrossing_of_mem_right {C : Set X} {ξ z : X} (hz : z ∈ C) :
    boundaryCrossing C ξ z = z := by
  rw [boundaryCrossing_def, boundaryCrossingTime_of_mem_right hz, zero_smul, sub_zero, one_smul,
    zero_add]

/-- On the diagonal `(x, x)`, `boundaryCrossing C x x = x` for every set `C` and point `x`. -/
@[simp, grind =]
theorem boundaryCrossing_self (C : Set X) (x : X) :
    boundaryCrossing C x x = x := by
  rw [boundaryCrossing_def, ← add_smul, add_sub_cancel, one_smul]

/-- Whenever `ξ ∈ C`, the boundary crossing parameter `boundaryCrossingTime C ξ z` lies in
`[0, 1]`. -/
theorem boundaryCrossingTime_mem_Icc {C : Set X} {ξ : X} (hξ : ξ ∈ C) (z : X) :
    boundaryCrossingTime C ξ z ∈ Set.Icc 0 1 := by
  have h1 := one_mem_crossingSet hξ z
  exact ⟨le_csInf ⟨1, h1⟩ fun _ ht ↦ ht.1.1, csInf_le (bddBelow_crossingSet C ξ z) h1⟩

/-- Whenever `ξ ∈ C`, the boundary crossing point `boundaryCrossing C ξ z` lies on the closed
segment `segment ℝ ξ z`. -/
theorem boundaryCrossing_mem_segment {C : Set X} {ξ : X} (hξ : ξ ∈ C) (z : X) :
    boundaryCrossing C ξ z ∈ segment ℝ ξ z := by
  obtain ⟨h0, h1⟩ := boundaryCrossingTime_mem_Icc hξ z
  exact ⟨boundaryCrossingTime C ξ z, 1 - boundaryCrossingTime C ξ z, h0, sub_nonneg.mpr h1,
    add_sub_cancel _ _, (boundaryCrossing_def C ξ z).symm⟩

/-- Translation invariance of `Convex.boundaryCrossingTime` under preimages along `x ↦ v + x`. -/
theorem boundaryCrossingTime_preimage_add_left (C : Set X) (v ξ z : X) :
    boundaryCrossingTime ((v + ·) ⁻¹' C) ξ z = boundaryCrossingTime C (v + ξ) (v + z) := by
  rw [boundaryCrossingTime_def, boundaryCrossingTime_def]
  congr 1
  ext t
  simp only [mem_ofPred_eq, mem_preimage]
  have h_aff : v + (t • ξ + (1 - t) • z) = t • (v + ξ) + (1 - t) • (v + z) := by
    calc
      v + (t • ξ + (1 - t) • z)
          = (t + (1 - t)) • v + (t • ξ + (1 - t) • z) := by rw [add_sub_cancel, one_smul]
      _ = t • (v + ξ) + (1 - t) • (v + z) := by
            rw [add_smul, smul_add, smul_add]
            abel
  rw [h_aff]

/-- Translation equivariance of `Convex.boundaryCrossing` under preimages along `x ↦ v + x`. -/
theorem boundaryCrossing_preimage_add_left (C : Set X) (v ξ z : X) :
    boundaryCrossing ((v + ·) ⁻¹' C) ξ z = -v + boundaryCrossing C (v + ξ) (v + z) := by
  rw [boundaryCrossing_def, boundaryCrossingTime_preimage_add_left, boundaryCrossing_def]
  set γ := boundaryCrossingTime C (v + ξ) (v + z)
  calc
    γ • ξ + (1 - γ) • z
        = -v + ((γ + (1 - γ)) • v + (γ • ξ + (1 - γ) • z)) := by
            rw [add_sub_cancel, one_smul, neg_add_cancel_left]
    _ = -v + (γ • (v + ξ) + (1 - γ) • (v + z)) := by
          rw [add_smul, smul_add, smul_add]
          abel

end AlgebraicAPI

end Convex

/-- Continuous linear equivalence invariance of `Convex.boundaryCrossingTime`. -/
theorem ContinuousLinearEquiv.boundaryCrossingTime_preimage {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (e : X ≃L[ℝ] Y) (C : Set Y) (ξ z : X) :
    Convex.boundaryCrossingTime (e ⁻¹' C) ξ z = Convex.boundaryCrossingTime C (e ξ) (e z) := by
  rw [Convex.boundaryCrossingTime_def, Convex.boundaryCrossingTime_def]
  congr 1
  ext t
  simp only [mem_ofPred_eq, mem_preimage, map_add, map_smul]

/-- Continuous linear equivalence equivariance of `Convex.boundaryCrossing`. -/
theorem ContinuousLinearEquiv.boundaryCrossing_preimage {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (e : X ≃L[ℝ] Y) (C : Set Y) (ξ z : X) :
    Convex.boundaryCrossing (e ⁻¹' C) ξ z = e.symm (Convex.boundaryCrossing C (e ξ) (e z)) := by
  apply e.injective
  rw [e.apply_symm_apply, Convex.boundaryCrossing_def, e.boundaryCrossingTime_preimage,
    Convex.boundaryCrossing_def, map_add, map_smul, map_smul]

namespace Convex

/-! ### Pointwise Boundary Crossing Calculus on Real Normed Spaces -/

section NormedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem continuous_affineCombo (ξ z : X) :
    Continuous (fun t : ℝ ↦ t • ξ + (1 - t) • z) :=
  (continuous_id.smul continuous_const).add
    ((continuous_const.sub continuous_id).smul continuous_const)

/-- If `ξ ∈ C` and `z ∈ Metric.metricCompl C`, then the boundary crossing parameter satisfies
`0 < boundaryCrossingTime C ξ z`. -/
theorem boundaryCrossingTime_pos {C : Set X} {ξ z : X} (hξ : ξ ∈ C)
    (hz : z ∈ Metric.metricCompl C) :
    0 < boundaryCrossingTime C ξ z := by
  have hopen : IsOpen ((fun t : ℝ ↦ t • ξ + (1 - t) • z) ⁻¹' Metric.metricCompl C) :=
    (Metric.isOpen_metricCompl C).preimage (continuous_affineCombo ξ z)
  have h0_mem : (0 : ℝ) ∈ (fun t : ℝ ↦ t • ξ + (1 - t) • z) ⁻¹' Metric.metricCompl C := by
    simpa using hz
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
  have hle : min (δ / 2) (1 / 2) ≤ boundaryCrossingTime C ξ z := by
    refine le_csInf ⟨1, one_mem_crossingSet hξ z⟩ fun t ht ↦ ?_
    have ht_not_ball : t ∉ Metric.ball (0 : ℝ) δ := fun htb ↦
      Metric.notMem_of_mem_metricCompl (hball htb) ht.2
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1.1, not_lt] at ht_not_ball
    exact (min_le_left _ _).trans ((half_le_self hδ_pos.le).trans ht_not_ball)
  exact (lt_min (half_pos hδ_pos) (by norm_num)).trans_le hle

/-- If `C` is open and `ξ ∈ C`, then `boundaryCrossingTime C ξ z < 1` for every `z : X`. -/
theorem boundaryCrossingTime_lt_one {C : Set X} (hC_open : IsOpen C) {ξ z : X} (hξ : ξ ∈ C) :
    boundaryCrossingTime C ξ z < 1 := by
  have hopen : IsOpen ((fun t : ℝ ↦ t • ξ + (1 - t) • z) ⁻¹' C) :=
    hC_open.preimage (continuous_affineCombo ξ z)
  have h1_mem : (1 : ℝ) ∈ (fun t : ℝ ↦ t • ξ + (1 - t) • z) ⁻¹' C := by
    simpa using hξ
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 1 h1_mem
  set t₀ : ℝ := max (1 - δ / 2) (1 / 2)
  have ht₀_lt : t₀ < 1 := max_lt (by linarith) (by norm_num)
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [le_max_right (1 - δ / 2) (1 / 2)], ht₀_lt.le⟩
  have ht₀_ball : t₀ ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht₀_lt)]
    linarith [le_max_left (1 - δ / 2) (1 / 2)]
  exact (csInf_le (bddBelow_crossingSet C ξ z) ⟨ht₀_Icc, hball ht₀_ball⟩).trans_lt ht₀_lt

/-- If `C` is open, `ξ ∈ C`, and `z ∈ Metric.metricCompl C`, then
`boundaryCrossingTime C ξ z ∈ Set.Ioo 0 1`. -/
theorem boundaryCrossingTime_mem_Ioo {C : Set X} (hC_open : IsOpen C) {ξ z : X} (hξ : ξ ∈ C)
    (hz : z ∈ Metric.metricCompl C) :
    boundaryCrossingTime C ξ z ∈ Set.Ioo 0 1 :=
  ⟨boundaryCrossingTime_pos hξ hz, boundaryCrossingTime_lt_one hC_open hξ⟩

/-- If `C` is convex, `ξ ∈ C`, and `boundaryCrossingTime C ξ z < t ≤ 1`, then
`t • ξ + (1 - t) • z ∈ C`. -/
theorem combo_mem_of_boundaryCrossingTime_lt {C : Set X} (hC_conv : Convex ℝ C) {ξ z : X}
    (hξ : ξ ∈ C) {t : ℝ} (ht : boundaryCrossingTime C ξ z < t) (ht1 : t ≤ 1) :
    t • ξ + (1 - t) • z ∈ C := by
  obtain ⟨u, ⟨⟨_, _⟩, huC⟩, hut⟩ :=
    (csInf_lt_iff (bddBelow_crossingSet C ξ z) ⟨1, one_mem_crossingSet hξ z⟩).mp ht
  have h1u : 0 < 1 - u := by linarith
  have ha : 0 ≤ (t - u) / (1 - u) := div_nonneg (by linarith) h1u.le
  have hb : 0 ≤ (1 - t) / (1 - u) := div_nonneg (by linarith) h1u.le
  have hab : (t - u) / (1 - u) + (1 - t) / (1 - u) = 1 := by
    rw [← add_div, sub_add_sub_cancel', div_self h1u.ne']
  have hmem := hC_conv hξ huC ha hb hab
  have h_eq :
      ((t - u) / (1 - u)) • ξ + ((1 - t) / (1 - u)) • (u • ξ + (1 - u) • z) =
        t • ξ + (1 - t) • z := by
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    congr 1
    · congr 1
      field_simp [h1u.ne']
      ring
    · congr 1
      field_simp [h1u.ne']
  rwa [h_eq] at hmem

private theorem boundaryCrossing_mem_closure {C : Set X} {ξ : X} (hξ : ξ ∈ C) (z : X) :
    boundaryCrossing C ξ z ∈ closure C := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hcont : ContinuousAt (fun t : ℝ ↦ t • ξ + (1 - t) • z) (boundaryCrossingTime C ξ z) :=
    (continuous_affineCombo ξ z).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
  have hlt : boundaryCrossingTime C ξ z < boundaryCrossingTime C ξ z + δ := by linarith
  obtain ⟨u, huS, hu_lt⟩ :=
    (csInf_lt_iff (bddBelow_crossingSet C ξ z) ⟨1, one_mem_crossingSet hξ z⟩).mp hlt
  have hu_ge : boundaryCrossingTime C ξ z ≤ u := csInf_le (bddBelow_crossingSet C ξ z) huS
  have hu_dist : dist u (boundaryCrossingTime C ξ z) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu_ge)]
    linarith
  refine ⟨u • ξ + (1 - u) • z, huS.2, ?_⟩
  rw [dist_comm, boundaryCrossing_def]
  exact hδ hu_dist

private theorem boundaryCrossing_notMem_of_isOpen {C : Set X} (hC_open : IsOpen C) {ξ z : X}
    (hξ : ξ ∈ C) (hz : z ∈ Metric.metricCompl C) :
    boundaryCrossing C ξ z ∉ C := by
  intro hmem
  have hγ_pos : 0 < boundaryCrossingTime C ξ z := boundaryCrossingTime_pos hξ hz
  have hγ_le : boundaryCrossingTime C ξ z ≤ 1 := (boundaryCrossingTime_mem_Icc hξ z).2
  have hopen : IsOpen ((fun t : ℝ ↦ t • ξ + (1 - t) • z) ⁻¹' C) :=
    hC_open.preimage (continuous_affineCombo ξ z)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen (boundaryCrossingTime C ξ z) hmem
  set t₁ : ℝ := max (boundaryCrossingTime C ξ z - δ / 2) (boundaryCrossingTime C ξ z / 2)
  have ht₁_lt : t₁ < boundaryCrossingTime C ξ z := max_lt (by linarith) (half_lt_self hγ_pos)
  have ht₁_Icc : t₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(half_pos hγ_pos).le.trans (le_max_right _ _), ht₁_lt.le.trans hγ_le⟩
  have ht₁_ball : t₁ ∈ Metric.ball (boundaryCrossingTime C ξ z) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt)]
    linarith [le_max_left (boundaryCrossingTime C ξ z - δ / 2) (boundaryCrossingTime C ξ z / 2)]
  have hle : boundaryCrossingTime C ξ z ≤ t₁ :=
    csInf_le (bddBelow_crossingSet C ξ z) ⟨ht₁_Icc, hball ht₁_ball⟩
  linarith

/-- If `C` is open, `ξ ∈ C`, and `z ∈ Metric.metricCompl C`, then the boundary crossing point
`boundaryCrossing C ξ z` belongs to `frontier C`. -/
theorem boundaryCrossing_mem_frontier {C : Set X} (hC_open : IsOpen C) {ξ z : X} (hξ : ξ ∈ C)
    (hz : z ∈ Metric.metricCompl C) :
    boundaryCrossing C ξ z ∈ frontier C := by
  refine ⟨boundaryCrossing_mem_closure hξ z, ?_⟩
  rw [hC_open.interior_eq]
  exact boundaryCrossing_notMem_of_isOpen hC_open hξ hz

/-- Exterior ray lemma at a boundary point: if `C` is open and convex, `ξ ∈ C`, `ζ ∈ frontier C`,
and `t < 0`, then `t • ξ + (1 - t) • ζ ∈ Metric.metricCompl C`. -/
theorem combo_frontier_mem_metricCompl_of_neg {C : Set X} (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) {ξ ζ : X} (hξ : ξ ∈ C) (hζ : ζ ∈ frontier C) {t : ℝ} (ht : t < 0) :
    t • ξ + (1 - t) • ζ ∈ Metric.metricCompl C := by
  rw [Metric.mem_metricCompl_iff_notMem_closure]
  intro hcl
  have h1t : 0 < 1 - t := by linarith
  have ha : 0 < -t / (1 - t) := div_pos (neg_pos.mpr ht) h1t
  have hb : 0 ≤ 1 / (1 - t) := div_nonneg zero_le_one h1t.le
  have hab : -t / (1 - t) + 1 / (1 - t) = 1 := by
    rw [← add_div, neg_add_eq_sub, div_self h1t.ne']
  have hξ_int : ξ ∈ interior C := hC_open.interior_eq.symm ▸ hξ
  have h_int := hC_conv.combo_interior_closure_mem_interior hξ_int hcl ha hb hab
  have h_eq :
      (-t / (1 - t)) • ξ + (1 / (1 - t)) • (t • ξ + (1 - t) • ζ) = ζ := by
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    have hcoeff1 : -t / (1 - t) + 1 / (1 - t) * t = 0 := by
      field_simp [h1t.ne']
      ring
    have hcoeff2 : 1 / (1 - t) * (1 - t) = 1 := one_div_mul_cancel h1t.ne'
    rw [hcoeff1, hcoeff2, zero_smul, one_smul, zero_add]
  rw [h_eq] at h_int
  exact hζ.2 h_int

/-- For an open convex set `C` and `ξ ∈ C`, every parameter `t` satisfying
`0 ≤ t < boundaryCrossingTime C ξ z` yields `t • ξ + (1 - t) • z ∈ Metric.metricCompl C`. -/
theorem combo_mem_metricCompl_of_nonneg_of_lt_boundaryCrossingTime {C : Set X}
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C) {ξ z : X} (hξ : ξ ∈ C) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < boundaryCrossingTime C ξ z) :
    t • ξ + (1 - t) • z ∈ Metric.metricCompl C := by
  rw [Metric.mem_metricCompl_iff_notMem_closure]
  intro hcl
  set γ := boundaryCrossingTime C ξ z
  have hγ1 : γ ≤ 1 := (boundaryCrossingTime_mem_Icc hξ z).2
  set s : ℝ := (t + γ) / 2
  have hts : t < s := by dsimp [s]; linarith
  have hsγ : s < γ := by dsimp [s]; linarith
  have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.trans hts.le, hsγ.le.trans hγ1⟩
  have h1t : 0 < 1 - t := by linarith
  have ha : 0 < (s - t) / (1 - t) := div_pos (sub_pos.mpr hts) h1t
  have hb : 0 ≤ (1 - s) / (1 - t) := div_nonneg (sub_nonneg.mpr hs_Icc.2) h1t.le
  have hab : (s - t) / (1 - t) + (1 - s) / (1 - t) = 1 := by
    rw [← add_div, sub_add_sub_cancel', div_self h1t.ne']
  have hξ_int : ξ ∈ interior C := hC_open.interior_eq.symm ▸ hξ
  have hs_int := hC_conv.combo_interior_closure_mem_interior hξ_int hcl ha hb hab
  have h_eq :
      ((s - t) / (1 - t)) • ξ + ((1 - s) / (1 - t)) • (t • ξ + (1 - t) • z) =
        s • ξ + (1 - s) • z := by
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    congr 1
    · congr 1
      field_simp [h1t.ne']
      ring
    · congr 1
      field_simp [h1t.ne']
  rw [h_eq] at hs_int
  have hs_le : γ ≤ s := csInf_le (bddBelow_crossingSet C ξ z) ⟨hs_Icc, interior_subset hs_int⟩
  linarith

/-- For an open convex set `C`, `ξ ∈ C`, and `z ∈ Metric.metricCompl C`, every real parameter
`t < boundaryCrossingTime C ξ z` (including `t < 0`) satisfies
`t • ξ + (1 - t) • z ∈ Metric.metricCompl C`. -/
theorem combo_mem_metricCompl_of_lt_boundaryCrossingTime {C : Set X} (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) {ξ z : X} (hξ : ξ ∈ C) (hz : z ∈ Metric.metricCompl C) {t : ℝ}
    (ht : t < boundaryCrossingTime C ξ z) :
    t • ξ + (1 - t) • z ∈ Metric.metricCompl C := by
  set γ := boundaryCrossingTime C ξ z
  set ζ := boundaryCrossing C ξ z
  have hγ1 : γ < 1 := boundaryCrossingTime_lt_one hC_open hξ
  have hζ : ζ ∈ frontier C := boundaryCrossing_mem_frontier hC_open hξ hz
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set s : ℝ := (t - γ) / (1 - γ)
  have hs_neg : s < 0 := div_neg_of_neg_of_pos (sub_neg.mpr ht) h1γ
  have hmem := combo_frontier_mem_metricCompl_of_neg hC_open hC_conv hξ hζ hs_neg
  have h_eq : s • ξ + (1 - s) • ζ = t • ξ + (1 - t) • z := by
    dsimp only [ζ]
    rw [boundaryCrossing_def, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    congr 1
    · congr 1
      dsimp only [s]
      field_simp [h1γ.ne']
      ring
    · congr 1
      dsimp only [s]
      field_simp [h1γ.ne']
      ring
  rwa [h_eq] at hmem

/-- Uniqueness of the boundary crossing parameter: if `C` is open and convex, `ξ ∈ C`,
`t ∈ [0, 1]`, and `t • ξ + (1 - t) • z ∈ frontier C`, then `t = boundaryCrossingTime C ξ z`. -/
theorem eq_boundaryCrossingTime_of_combo_mem_frontier {C : Set X} (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) {ξ z : X} (hξ : ξ ∈ C) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hmem : t • ξ + (1 - t) • z ∈ frontier C) :
    t = boundaryCrossingTime C ξ z := by
  rcases lt_trichotomy t (boundaryCrossingTime C ξ z) with hlt | heq | hgt
  · exfalso
    have hmC := combo_mem_metricCompl_of_nonneg_of_lt_boundaryCrossingTime
      hC_open hC_conv hξ ht.1 hlt
    exact Set.disjoint_left.mp (Metric.disjoint_frontier_metricCompl C) hmem hmC
  · exact heq
  · exfalso
    have hC := combo_mem_of_boundaryCrossingTime_lt hC_conv hξ hgt ht.2
    exact hmem.2 (hC_open.interior_eq.symm ▸ hC)

/-- For an open convex set `C`, `ξ ∈ C`, and `z ∈ Metric.metricCompl C`, the closed segment
`segment ℝ ξ z` intersects `frontier C` in the singleton `{boundaryCrossing C ξ z}`. -/
theorem segment_inter_frontier_eq_singleton {C : Set X} (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) {ξ z : X} (hξ : ξ ∈ C) (hz : z ∈ Metric.metricCompl C) :
    segment ℝ ξ z ∩ frontier C = {boundaryCrossing C ξ z} := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨⟨a, b, ha, hb, hab, rfl⟩, hxf⟩
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    have ha_Icc : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    have ha_eq := eq_boundaryCrossingTime_of_combo_mem_frontier hC_open hC_conv hξ ha_Icc hxf
    rw [mem_singleton_iff, boundaryCrossing_def, ha_eq]
  · rw [singleton_subset_iff]
    exact ⟨boundaryCrossing_mem_segment hξ z, boundaryCrossing_mem_frontier hC_open hξ hz⟩

/-- Parameterized-segment form of unique frontier intersection:
`{t • ξ + (1 - t) • z | 0 ≤ t ≤ 1} ∩ frontier C = {boundaryCrossing C ξ z}`. -/
theorem paramSegment_inter_frontier_eq_singleton {C : Set X} (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) {ξ z : X} (hξ : ξ ∈ C) (hz : z ∈ Metric.metricCompl C) :
    {x : X | ∃ t ∈ Set.Icc (0 : ℝ) 1, t • ξ + (1 - t) • z = x} ∩ frontier C =
      {boundaryCrossing C ξ z} := by
  have hseg : {x : X | ∃ t ∈ Set.Icc (0 : ℝ) 1, t • ξ + (1 - t) • z = x} = segment ℝ ξ z := by
    ext x
    simp only [mem_ofPred_eq, segment]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨t, 1 - t, ht0, sub_nonneg.mpr ht1, add_sub_cancel _ _, rfl⟩
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      have hb_eq : b = 1 - a := by linarith
      exact ⟨a, ⟨ha, by linarith⟩, by rw [hb_eq]⟩
  rw [hseg, segment_inter_frontier_eq_singleton hC_open hC_conv hξ hz]

/-- Unique intersection of `segment ℝ ξ z` and `frontier C` (`∃!` formulation). -/
theorem existsUnique_mem_segment_and_mem_frontier {C : Set X} (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) {ξ z : X} (hξ : ξ ∈ C) (hz : z ∈ Metric.metricCompl C) :
    ∃! x, x ∈ segment ℝ ξ z ∧ x ∈ frontier C := by
  have h := segment_inter_frontier_eq_singleton hC_open hC_conv hξ hz
  refine ⟨boundaryCrossing C ξ z, ?_, fun x hx ↦ ?_⟩
  · exact h.symm.subset rfl
  · exact mem_singleton_iff.mp (h.subset hx)

/-- Two-sided parameter bracketing: if `C` is open and convex, `ξ ∈ C`,
`z ∈ Metric.metricCompl C`, `t < s ≤ 1`, `t • ξ + (1 - t) • z ∈ Metric.metricCompl C`, and
`s • ξ + (1 - s) • z ∈ C`, then `t < boundaryCrossingTime C ξ z` and
`boundaryCrossingTime C ξ z < s`. -/
theorem lt_boundaryCrossingTime_and_lt_of_combo_mem {C : Set X} (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) {ξ z : X} (hξ : ξ ∈ C) (hz : z ∈ Metric.metricCompl C) {t s : ℝ}
    (hts : t < s) (hs1 : s ≤ 1) (ha : t • ξ + (1 - t) • z ∈ Metric.metricCompl C)
    (hb : s • ξ + (1 - s) • z ∈ C) :
    t < boundaryCrossingTime C ξ z ∧ boundaryCrossingTime C ξ z < s := by
  have hζf : boundaryCrossing C ξ z ∈ frontier C := boundaryCrossing_mem_frontier hC_open hξ hz
  constructor
  · rcases lt_trichotomy (boundaryCrossingTime C ξ z) t with hlt | heq | hgt
    · exfalso
      have ht1 : t ≤ 1 := (hts.trans_le hs1).le
      have haC := combo_mem_of_boundaryCrossingTime_lt hC_conv hξ hlt ht1
      exact Metric.notMem_of_mem_metricCompl ha haC
    · exfalso
      have h_eq : boundaryCrossing C ξ z = t • ξ + (1 - t) • z := by
        rw [boundaryCrossing_def, heq]
      exact Set.disjoint_left.mp (Metric.disjoint_frontier_metricCompl C) hζf (h_eq ▸ ha)
    · exact hgt
  · rcases lt_trichotomy s (boundaryCrossingTime C ξ z) with hlt | heq | hgt
    · exfalso
      have hbmC := combo_mem_metricCompl_of_lt_boundaryCrossingTime hC_open hC_conv hξ hz hlt
      exact Metric.notMem_of_mem_metricCompl hbmC hb
    · exfalso
      have h_eq : boundaryCrossing C ξ z = s • ξ + (1 - s) • z := by
        rw [boundaryCrossing_def, heq]
      exact hζf.2 (hC_open.interior_eq.symm ▸ (h_eq.symm ▸ hb))
    · exact hgt

/-! ### Global Mapping, Surjectivity, and Pointwise Continuity on `C ×ˢ -C` -/

/-- For an open subset `C`, `boundaryCrossingTime C` maps `C ×ˢ Metric.metricCompl C` into
`Set.Ioo 0 1`. -/
theorem mapsTo_boundaryCrossingTime {C : Set X} (hC_open : IsOpen C) :
    Set.MapsTo (Function.uncurry (boundaryCrossingTime C))
      (C ×ˢ Metric.metricCompl C) (Set.Ioo 0 1) :=
  fun ⟨_, _⟩ ⟨hξ, hz⟩ ↦ boundaryCrossingTime_mem_Ioo hC_open hξ hz

/-- If `C` is open, convex, and nonempty with nonempty metric complement `Metric.metricCompl C`,
then `boundaryCrossingTime C` maps `C ×ˢ Metric.metricCompl C` onto `Set.Ioo 0 1`. -/
theorem surjOn_boundaryCrossingTime {C : Set X} (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    (hC_ne : C.Nonempty) (hmC_ne : (Metric.metricCompl C).Nonempty) :
    Set.SurjOn (Function.uncurry (boundaryCrossingTime C))
      (C ×ˢ Metric.metricCompl C) (Set.Ioo 0 1) := by
  intro s hs
  obtain ⟨ξ₀, hξ₀⟩ := hC_ne
  obtain ⟨z₀, hz₀⟩ := hmC_ne
  set ζ₀ := boundaryCrossing C ξ₀ z₀
  have hζ₀ : ζ₀ ∈ frontier C := boundaryCrossing_mem_frontier hC_open hξ₀ hz₀
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  set b : ℝ := -s / (1 - s)
  have hb_neg : b < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hs.1) h1s
  set z' : X := b • ξ₀ + (1 - b) • ζ₀
  have hz' : z' ∈ Metric.metricCompl C :=
    combo_frontier_mem_metricCompl_of_neg hC_open hC_conv hξ₀ hζ₀ hb_neg
  refine ⟨(ξ₀, z'), ⟨hξ₀, hz'⟩, ?_⟩
  have h_combo : s • ξ₀ + (1 - s) • z' = ζ₀ := by
    dsimp only [z', b]
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    have hcoeff1 : s + (1 - s) * (-s / (1 - s)) = 0 := by
      field_simp [h1s.ne']
      ring
    have hcoeff2 : (1 - s) * (1 - -s / (1 - s)) = 1 := by
      field_simp [h1s.ne']
      ring
    rw [hcoeff1, hcoeff2, zero_smul, one_smul, zero_add]
  exact (eq_boundaryCrossingTime_of_combo_mem_frontier hC_open hC_conv hξ₀
    ⟨hs.1.le, hs.2.le⟩ (h_combo.symm ▸ hζ₀)).symm

/-- For an open subset `C`, `boundaryCrossing C` maps `C ×ˢ Metric.metricCompl C` into
`frontier C`. -/
theorem mapsTo_boundaryCrossing {C : Set X} (hC_open : IsOpen C) :
    Set.MapsTo (Function.uncurry (boundaryCrossing C))
      (C ×ˢ Metric.metricCompl C) (frontier C) :=
  fun ⟨_, _⟩ ⟨hξ, hz⟩ ↦ boundaryCrossing_mem_frontier hC_open hξ hz

/-- For any open convex subset `C`, `boundaryCrossing C` maps `C ×ˢ Metric.metricCompl C` onto
`frontier C`. -/
theorem surjOn_boundaryCrossing {C : Set X} (hC_open : IsOpen C) (hC_conv : Convex ℝ C) :
    Set.SurjOn (Function.uncurry (boundaryCrossing C))
      (C ×ˢ Metric.metricCompl C) (frontier C) := by
  intro ζ hζ
  obtain ⟨ξ, hξ⟩ : C.Nonempty := closure_nonempty_iff.mp ⟨ζ, hζ.1⟩
  set z : X := (-1 : ℝ) • ξ + (1 - (-1 : ℝ)) • ζ
  have hz : z ∈ Metric.metricCompl C :=
    combo_frontier_mem_metricCompl_of_neg hC_open hC_conv hξ hζ neg_one_lt_zero
  refine ⟨(ξ, z), ⟨hξ, hz⟩, ?_⟩
  have h_half : (1 / 2 : ℝ) • ξ + (1 - 1 / 2 : ℝ) • z = ζ := by
    dsimp only [z]
    module
  have hγ : boundaryCrossingTime C ξ z = 1 / 2 :=
    (eq_boundaryCrossingTime_of_combo_mem_frontier hC_open hC_conv hξ
      ⟨by norm_num, by norm_num⟩ (h_half.symm ▸ hζ)).symm
  dsimp only [Function.uncurry]
  rw [boundaryCrossing_def, hγ, h_half]

/-- Pointwise continuity of `(ξ, z) ↦ boundaryCrossingTime C ξ z` on `C ×ˢ Metric.metricCompl C`
for any open convex subset `C` of a real normed space. -/
theorem continuousOn_boundaryCrossingTime {C : Set X} (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) :
    ContinuousOn (Function.uncurry (boundaryCrossingTime C)) (C ×ˢ Metric.metricCompl C) := by
  have hdom_open : IsOpen (C ×ˢ Metric.metricCompl C) :=
    hC_open.prod (Metric.isOpen_metricCompl C)
  rw [Metric.continuousOn_iff]
  rintro ⟨ξ, z⟩ ⟨hξ, hz⟩ ε hε
  set γ := boundaryCrossingTime C ξ z
  obtain ⟨hγ0, hγ1⟩ := boundaryCrossingTime_mem_Ioo hC_open hξ hz
  set δ₁ : ℝ := min (ε / 2) (γ / 2)
  set δ₂ : ℝ := min (ε / 2) ((1 - γ) / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hε) (half_pos hγ0)
  have hδ₂_pos : 0 < δ₂ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hγ1))
  set t : ℝ := γ - δ₁
  set s : ℝ := γ + δ₂
  have ht_lt : t < γ := sub_lt_self γ hδ₁_pos
  have hs_gt : γ < s := lt_add_of_pos_right γ hδ₂_pos
  have hs1 : s ≤ 1 := by
    have hle : δ₂ ≤ (1 - γ) / 2 := min_le_right _ _
    dsimp only [s]
    linarith
  have hts : t < s := ht_lt.trans hs_gt
  have ha : t • ξ + (1 - t) • z ∈ Metric.metricCompl C :=
    combo_mem_metricCompl_of_lt_boundaryCrossingTime hC_open hC_conv hξ hz ht_lt
  have hb : s • ξ + (1 - s) • z ∈ C :=
    combo_mem_of_boundaryCrossingTime_lt hC_conv hξ hs_gt hs1
  have hcont_u : ∀ u : ℝ, Continuous (fun p : X × X ↦ u • p.1 + (1 - u) • p.2) := fun u ↦
    (continuous_fst.const_smul u).add (continuous_snd.const_smul (1 - u))
  have hV_open : IsOpen
      (((fun p : X × X ↦ t • p.1 + (1 - t) • p.2) ⁻¹' Metric.metricCompl C) ∩
        ((fun p : X × X ↦ s • p.1 + (1 - s) • p.2) ⁻¹' C)) :=
    ((Metric.isOpen_metricCompl C).preimage (hcont_u t)).inter (hC_open.preimage (hcont_u s))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hdom_open.inter hV_open) (ξ, z)
    ⟨⟨hξ, hz⟩, ha, hb⟩
  refine ⟨r, hr_pos, fun ⟨ξ', z'⟩ hp_dom hp_dist ↦ ?_⟩
  obtain ⟨_, ha', hb'⟩ := hr_sub hp_dist
  obtain ⟨ht_γ', hγ'_s⟩ := lt_boundaryCrossingTime_and_lt_of_combo_mem
    hC_open hC_conv hp_dom.1 hp_dom.2 hts hs1 ha' hb'
  have hδ₁_le : δ₁ ≤ ε / 2 := min_le_left _ _
  have hδ₂_le : δ₂ ≤ ε / 2 := min_le_left _ _
  rw [Real.dist_eq, abs_lt]
  dsimp only [Function.uncurry]
  constructor <;> linarith

/-- Pointwise continuity of the boundary crossing map `(ξ, z) ↦ boundaryCrossing C ξ z` on
`C ×ˢ Metric.metricCompl C` for any open convex subset `C` of a real normed space. -/
theorem continuousOn_boundaryCrossing {C : Set X} (hC_open : IsOpen C) (hC_conv : Convex ℝ C) :
    ContinuousOn (Function.uncurry (boundaryCrossing C)) (C ×ˢ Metric.metricCompl C) := by
  have hγ := continuousOn_boundaryCrossingTime hC_open hC_conv
  exact (hγ.smul continuousOn_fst).add ((continuousOn_const.sub hγ).smul continuousOn_snd)

/-- Complete packaged specification of `Convex.boundaryCrossingTime` and `Convex.boundaryCrossing`
for a nonempty open convex subset `C` of a real normed space with nonempty metric complement:
continuity and surjectivity of `(ξ, z) ↦ γ_{ξ, z}` onto `(0, 1)`, unique segment-boundary
intersection, interior/exterior ray separation, and continuity and surjectivity of `φ_C` onto
`frontier C`. -/
theorem boundaryCrossingTime_and_boundaryCrossing_spec {C : Set X} (hC_ne : C.Nonempty)
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C) (hmC_ne : (Metric.metricCompl C).Nonempty) :
    ContinuousOn (Function.uncurry (boundaryCrossingTime C)) (C ×ˢ Metric.metricCompl C) ∧
      Set.MapsTo (Function.uncurry (boundaryCrossingTime C))
        (C ×ˢ Metric.metricCompl C) (Set.Ioo 0 1) ∧
      Set.SurjOn (Function.uncurry (boundaryCrossingTime C))
        (C ×ˢ Metric.metricCompl C) (Set.Ioo 0 1) ∧
      (∀ ξ ∈ C, ∀ z ∈ Metric.metricCompl C,
        boundaryCrossingTime C ξ z ∈ Set.Ioo 0 1 ∧
          {x : X | ∃ t ∈ Set.Icc (0 : ℝ) 1, t • ξ + (1 - t) • z = x} ∩ frontier C =
            {boundaryCrossing C ξ z} ∧
          (∀ t, boundaryCrossingTime C ξ z < t → t ≤ 1 → t • ξ + (1 - t) • z ∈ C) ∧
          (∀ t, 0 ≤ t → t < boundaryCrossingTime C ξ z →
            t • ξ + (1 - t) • z ∈ Metric.metricCompl C)) ∧
      ContinuousOn (Function.uncurry (boundaryCrossing C)) (C ×ˢ Metric.metricCompl C) ∧
      Set.MapsTo (Function.uncurry (boundaryCrossing C))
        (C ×ˢ Metric.metricCompl C) (frontier C) ∧
      Set.SurjOn (Function.uncurry (boundaryCrossing C))
        (C ×ˢ Metric.metricCompl C) (frontier C) :=
  ⟨continuousOn_boundaryCrossingTime hC_open hC_conv,
    mapsTo_boundaryCrossingTime hC_open,
    surjOn_boundaryCrossingTime hC_open hC_conv hC_ne hmC_ne,
    fun _ hξ _ hz ↦
      ⟨boundaryCrossingTime_mem_Ioo hC_open hξ hz,
        paramSegment_inter_frontier_eq_singleton hC_open hC_conv hξ hz,
        fun _ ht ht1 ↦ combo_mem_of_boundaryCrossingTime_lt hC_conv hξ ht ht1,
        fun _ ht0 ht ↦
          combo_mem_metricCompl_of_nonneg_of_lt_boundaryCrossingTime
            hC_open hC_conv hξ ht0 ht⟩,
    continuousOn_boundaryCrossing hC_open hC_conv,
    mapsTo_boundaryCrossing hC_open,
    surjOn_boundaryCrossing hC_open hC_conv⟩

/-- Existential boundary-crossing theorem for a nonempty open convex subset `C` of a real normed
space with nonempty metric complement: there exists a pointwise continuous mapping
`(ξ, z) ↦ γ ξ z` from `C ×ˢ Metric.metricCompl C` onto `(0, 1)` given by
`inf {t ∈ [0, 1] : t • ξ + (1 - t) • z ∈ C}` whose induced boundary crossing map
`(ξ, z) ↦ γ ξ z • ξ + (1 - γ ξ z) • z` maps `C ×ˢ Metric.metricCompl C` continuously onto
`frontier C` and picks out the unique intersection of `[ξ, z]` with `frontier C`. -/
theorem exists_continuousOn_boundaryCrossingTime {C : Set X} (hC_ne : C.Nonempty)
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C) (hmC_ne : (Metric.metricCompl C).Nonempty) :
    ∃ γ : X → X → ℝ,
      ContinuousOn (Function.uncurry γ) (C ×ˢ Metric.metricCompl C) ∧
      Set.MapsTo (Function.uncurry γ) (C ×ˢ Metric.metricCompl C) (Set.Ioo 0 1) ∧
      Set.SurjOn (Function.uncurry γ) (C ×ˢ Metric.metricCompl C) (Set.Ioo 0 1) ∧
      (∀ ξ ∈ C, ∀ z ∈ Metric.metricCompl C,
        0 < γ ξ z ∧
        γ ξ z = sInf {t ∈ Set.Icc (0 : ℝ) 1 | t • ξ + (1 - t) • z ∈ C} ∧
        γ ξ z < 1 ∧
        {x : X | ∃ t ∈ Set.Icc (0 : ℝ) 1, t • ξ + (1 - t) • z = x} ∩ frontier C =
          {γ ξ z • ξ + (1 - γ ξ z) • z} ∧
        (∀ t, γ ξ z < t → t ≤ 1 → t • ξ + (1 - t) • z ∈ C) ∧
        (∀ t, 0 ≤ t → t < γ ξ z → t • ξ + (1 - t) • z ∈ Metric.metricCompl C)) ∧
      ContinuousOn (fun p : X × X ↦ γ p.1 p.2 • p.1 + (1 - γ p.1 p.2) • p.2)
        (C ×ˢ Metric.metricCompl C) ∧
      Set.MapsTo (fun p : X × X ↦ γ p.1 p.2 • p.1 + (1 - γ p.1 p.2) • p.2)
        (C ×ˢ Metric.metricCompl C) (frontier C) ∧
      Set.SurjOn (fun p : X × X ↦ γ p.1 p.2 • p.1 + (1 - γ p.1 p.2) • p.2)
        (C ×ˢ Metric.metricCompl C) (frontier C) := by
  have h_fn :
      (fun p : X × X ↦ boundaryCrossingTime C p.1 p.2 • p.1 +
        (1 - boundaryCrossingTime C p.1 p.2) • p.2) =
        Function.uncurry (boundaryCrossing C) :=
    funext fun p ↦ (boundaryCrossing_def C p.1 p.2).symm
  refine ⟨boundaryCrossingTime C,
    continuousOn_boundaryCrossingTime hC_open hC_conv,
    mapsTo_boundaryCrossingTime hC_open,
    surjOn_boundaryCrossingTime hC_open hC_conv hC_ne hmC_ne,
    fun ξ hξ z hz ↦
      ⟨boundaryCrossingTime_pos hξ hz,
        boundaryCrossingTime_def C ξ z,
        boundaryCrossingTime_lt_one hC_open hξ,
        by simpa only [boundaryCrossing_def] using
          paramSegment_inter_frontier_eq_singleton hC_open hC_conv hξ hz,
        fun _ ht ht1 ↦ combo_mem_of_boundaryCrossingTime_lt hC_conv hξ ht ht1,
        fun _ ht0 ht ↦
          combo_mem_metricCompl_of_nonneg_of_lt_boundaryCrossingTime
            hC_open hC_conv hξ ht0 ht⟩,
    h_fn ▸ continuousOn_boundaryCrossing hC_open hC_conv,
    h_fn ▸ mapsTo_boundaryCrossing hC_open,
    h_fn ▸ surjOn_boundaryCrossing hC_open hC_conv⟩

end NormedSpace

/-! ### Concrete Evaluation on the Unit Open Ball in `ℝ` -/

section RealBenchmark

/-- On the open unit interval `Metric.ball (0 : ℝ) 1 = (-1, 1)` with interior point `0` and
exterior point `2 ∈ Metric.metricCompl (Metric.ball 0 1)`, the boundary crossing parameter equals
`1 / 2`. -/
theorem boundaryCrossingTime_ball_zero_one_real :
    boundaryCrossingTime (Metric.ball (0 : ℝ) 1) 0 2 = 1 / 2 := by
  symm
  apply eq_boundaryCrossingTime_of_combo_mem_frontier Metric.isOpen_ball (convex_ball 0 1)
    (Metric.mem_ball_self one_pos) ⟨by norm_num, by norm_num⟩
  have hval : (1 / 2 : ℝ) • (0 : ℝ) + (1 - 1 / 2 : ℝ) • (2 : ℝ) = 1 := by norm_num
  rw [hval, Real.ball_eq_Ioo, zero_sub, zero_add, frontier_Ioo (by norm_num : (-1 : ℝ) < 1)]
  exact Or.inr rfl

/-- On `Metric.ball (0 : ℝ) 1 = (-1, 1)` from `0` to `2`, the boundary crossing map hits the right
boundary endpoint `1 ∈ frontier (Metric.ball 0 1)`. -/
theorem boundaryCrossing_ball_zero_one_real :
    boundaryCrossing (Metric.ball (0 : ℝ) 1) 0 2 = 1 := by
  rw [boundaryCrossing_def, boundaryCrossingTime_ball_zero_one_real]
  norm_num

end RealBenchmark

end Convex
