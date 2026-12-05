module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hector Andres Granada Diaz, Simeon Casanova
   Trujillo, Fredy E. Hoyos, "Derivative for Functions $f : G \to H$, Where $G$ Is a Metric
   Divisible Group", arXiv:2601.06130 (v1), https://arxiv.org/abs/2601.06130, DOI:
   https://doi.org/10.3390/math10193559. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2601_06130.Defs

import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# Convergence Lemmas, Uniqueness, and Differentiation Rules on Metric Divisible Groups

Formalization of Sections 2, 3, and 4 of Granada Díaz, Casanova Trujillo, and Hoyos
(`arXiv:2601.06130v1`) under standard Lean axioms:

1. **Convergence in `boundedSupDist` / `boundedSupAddDist` (repaired Theorem 2.7 /
   `\label{thm1}`)**: `tendsto_of_tendstoUniformly`, `tendsto_add_of_tendstoUniformly`,
   `tendsto_of_equicontinuous_of_compactSpace`, `tendsto_add_of_equicontinuous_of_compactSpace`.
2. **Divisible metric groups and uniqueness (Section 3, `\label{prop4}`, `\label{thm2}`)**:
   `tendsto_root_mul_right`, `tendsto_div_add_right`, `HasGroupDerivAt.unique`,
   `HasGroupDerivAt.groupDeriv_eq`, `HasAddGroupDerivAt.unique`,
   `HasAddGroupDerivAt.addGroupDeriv_eq`.
3. **Slope limit lemmas (Section 3, `\label{prop5}`–`\label{thm5}`)**: left-translation
   continuity, joint evaluation continuity, pointwise and uniform continuity of sums/products and
   compositions of slope functions.
4. **Basic differentiation theorems (Section 4, `\label{thm6}`–`\label{thm9}`)**: continuity of
   differentiable maps, additivity/linearity, homogeneity, and the chain rule, together with
   `DifferentiableAt` and `groupDeriv`/`addGroupDeriv` corollaries.

## Formalization Notes

Theorem 2.7 (`\label{thm1}`, `template.tex:232-238`) does not hold as stated for the global
supremum metric on non-compact locally compact groups such as `ℝ` (see
`Papers/arxiv-2601.06130/README.md` and `Papers/arxiv-2601.06130/Counterexamples.lean`). We prove
the repaired uniform and compact-equicontinuous convergence theorems and prove Theorems 4.2–4.4
under right-invariance / uniform continuity / bounded scalar multiplication hypotheses.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped NNReal Pointwise Uniformity

namespace Papers.arxiv_2601_06130

open scoped GroupDerivMetric

/-! ### 1. Convergence in the Bounded Supremum Metric (Repaired Theorem 2.7 / `\label{thm1}`) -/

section BoundedSupConvergence

private lemma tendsto_iSup_boundedRatio_of_tendstoUniformly {X G H : Type*} [TopologicalSpace X]
    [Nonempty G] [MetricSpace H] {f : X → G → H} {g : G → H} {a : X}
    (hu : TendstoUniformly f g (𝓝 a)) :
    Tendsto (fun x ↦ ⨆ t : G, boundedRatio (dist (f x t) (g t))) (𝓝 a) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendstoUniformly_iff] at hu
  filter_upwards [hu (ε / 2) (by positivity)] with x hx
  obtain ⟨t₀⟩ := ‹Nonempty G›
  have hnonneg : 0 ≤ ⨆ t : G, boundedRatio (dist (f x t) (g t)) :=
    le_ciSup_of_le ⟨1, by rintro _ ⟨t, rfl⟩; exact boundedRatio_le_one dist_nonneg⟩ t₀
      (boundedRatio_nonneg dist_nonneg)
  have hsup : (⨆ t : G, boundedRatio (dist (f x t) (g t))) ≤ ε / 2 := by
    refine ciSup_le fun t ↦ ?_
    have hlt : dist (f x t) (g t) ≤ ε / 2 := by rw [dist_comm]; exact (hx t).le
    calc boundedRatio (dist (f x t) (g t))
        ≤ boundedRatio (ε / 2) := boundedRatio_mono dist_nonneg hlt
      _ ≤ ε / 2 := div_le_self (by positivity) (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]; linarith

private lemma tendsto_iSup_boundedRatio_of_equicontinuous {X G H : Type*} [TopologicalSpace X]
    [PseudoMetricSpace G] [CompactSpace G] [Nonempty G] [MetricSpace H]
    {f : X → G → H} {g : G → H} {a : X}
    (hpt : ∀ t : G, Tendsto (fun x ↦ f x t) (𝓝 a) (𝓝 (g t)))
    (heq : UniformEquicontinuous f) :
    Tendsto (fun x ↦ ⨆ t : G, boundedRatio (dist (f x t) (g t))) (𝓝 a) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.uniformEquicontinuous_iff] at heq
  rcases heq (ε / 6) (by positivity) with ⟨δ, hδ_pos, hδ⟩
  rcases isCompact_univ.elim_nhds_subcover (fun t : G ↦ Metric.ball t δ)
    (fun t _ ↦ Metric.ball_mem_nhds t hδ_pos) with ⟨s, hcov⟩
  have hfin : ∀ᶠ x in 𝓝 a, ∀ tᵢ ∈ s, dist (f x tᵢ) (g tᵢ) < ε / 6 :=
    Filter.eventually_all_finset s |>.mpr fun tᵢ _ ↦
      Metric.tendsto_nhds.mp (hpt tᵢ) (ε / 6) (by positivity)
  filter_upwards [hfin] with x hx
  obtain ⟨t₀⟩ := ‹Nonempty G›
  have hnonneg : 0 ≤ ⨆ t : G, boundedRatio (dist (f x t) (g t)) :=
    le_ciSup_of_le ⟨1, by rintro _ ⟨t, rfl⟩; exact boundedRatio_le_one dist_nonneg⟩ t₀
      (boundedRatio_nonneg dist_nonneg)
  have hsup : (⨆ t : G, boundedRatio (dist (f x t) (g t))) ≤ ε / 2 := by
    refine ciSup_le fun t ↦ ?_
    have ht_cov : t ∈ ⋃ tᵢ ∈ s, Metric.ball tᵢ δ := hcov.2 (mem_univ t)
    simp only [mem_iUnion, exists_prop] at ht_cov
    rcases ht_cov with ⟨tᵢ, htᵢs, ht_ball⟩
    have d1 : dist (f x t) (f x tᵢ) < ε / 6 := hδ t tᵢ ht_ball x
    have d2 : dist (f x tᵢ) (g tᵢ) < ε / 6 := hx tᵢ htᵢs
    have d3 : dist (g tᵢ) (g t) ≤ ε / 6 :=
      le_of_tendsto' ((hpt tᵢ).dist (hpt t)) fun y ↦ (hδ tᵢ t (Metric.mem_ball'.mp ht_ball) y).le
    have htri : dist (f x t) (g t) ≤ ε / 2 := by
      linarith [dist_triangle4 (f x t) (f x tᵢ) (g tᵢ) (g t)]
    calc boundedRatio (dist (f x t) (g t))
        ≤ boundedRatio (ε / 2) := boundedRatio_mono dist_nonneg htri
      _ ≤ ε / 2 := div_le_self (by positivity) (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]; linarith

/-- Uniform convergence `φ x → φ a` on `G` implies convergence in `boundedSupDist`. -/
theorem tendsto_of_tendstoUniformly {X G H : Type*} [TopologicalSpace X] [Monoid G]
    [TopologicalSpace G] [Monoid H] [MetricSpace H] {φ : X → G →ₜ* H} {a : X}
    (hu : TendstoUniformly (fun x t ↦ φ x t) (φ a) (𝓝 a)) : Tendsto φ (𝓝 a) (𝓝 (φ a)) := by
  rw [tendsto_iff_dist_tendsto_zero]; exact tendsto_iSup_boundedRatio_of_tendstoUniformly hu

/-- Additive uniform convergence `φ x → φ a` on `G` implies convergence in `boundedSupAddDist`. -/
theorem tendsto_add_of_tendstoUniformly {X G H : Type*} [TopologicalSpace X] [AddMonoid G]
    [TopologicalSpace G] [AddMonoid H] [MetricSpace H] {φ : X → G →ₜ+ H} {a : X}
    (hu : TendstoUniformly (fun x t ↦ φ x t) (φ a) (𝓝 a)) : Tendsto φ (𝓝 a) (𝓝 (φ a)) := by
  rw [tendsto_iff_dist_tendsto_zero]; exact tendsto_iSup_boundedRatio_of_tendstoUniformly hu

/-- Pointwise convergence at `a` together with uniform equicontinuity on a compact metric group `G`
implies convergence in `boundedSupDist`. -/
theorem tendsto_of_equicontinuous_of_compactSpace {X G H : Type*} [TopologicalSpace X]
    [Monoid G] [MetricSpace G] [CompactSpace G] [Monoid H] [MetricSpace H]
    {φ : X → G →ₜ* H} {a : X} (hpt : ∀ t : G, Tendsto (fun x ↦ φ x t) (𝓝 a) (𝓝 (φ a t)))
    (heq : UniformEquicontinuous (fun x : X ↦ (φ x : G → H))) : Tendsto φ (𝓝 a) (𝓝 (φ a)) := by
  rw [tendsto_iff_dist_tendsto_zero]; exact tendsto_iSup_boundedRatio_of_equicontinuous hpt heq

/-- Pointwise convergence at `a` together with uniform equicontinuity on a compact metric additive
group `G` implies convergence in `boundedSupAddDist`. -/
theorem tendsto_add_of_equicontinuous_of_compactSpace {X G H : Type*} [TopologicalSpace X]
    [AddMonoid G] [MetricSpace G] [CompactSpace G] [AddMonoid H] [MetricSpace H]
    {φ : X → G →ₜ+ H} {a : X} (hpt : ∀ t : G, Tendsto (fun x ↦ φ x t) (𝓝 a) (𝓝 (φ a t)))
    (heq : UniformEquicontinuous (fun x : X ↦ (φ x : G → H))) : Tendsto φ (𝓝 a) (𝓝 (φ a)) := by
  rw [tendsto_iff_dist_tendsto_zero]; exact tendsto_iSup_boundedRatio_of_equicontinuous hpt heq

end BoundedSupConvergence

/-! ### 2. Divisible Metric Groups & Uniqueness of the Derivative (Section 3, `\label{prop4}`,
`\label{thm2}`) -/

section Uniqueness

/-- Continuity of `φ` at `a` on a divisible metric group implies
`Tendsto (fun n ↦ φ (RootableBy.root z n * a)) atTop (𝓝 (φ a))`. -/
theorem tendsto_root_mul_right {G H : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [IsDivisibleMetricGroup G] [Monoid H] [MetricSpace H]
    {φ : G → G →ₜ* H} {a : G} (hφ : ContinuousAt φ a) (z : G) :
    Tendsto (fun n : ℕ ↦ φ (RootableBy.root z n * a)) atTop (𝓝 (φ a)) := by
  have hmul : Tendsto (fun n : ℕ ↦ RootableBy.root z n * a) atTop (𝓝 (1 * a)) :=
    (IsDivisibleMetricGroup.tendsto_root_one z).mul_const a
  rw [one_mul] at hmul; exact hφ.tendsto.comp hmul

/-- Continuity of `φ` at `a` on an additive divisible metric group implies
`Tendsto (fun n ↦ φ (DivisibleBy.div z n + a)) atTop (𝓝 (φ a))`. -/
theorem tendsto_div_add_right {G H : Type*} [AddGroup G] [MetricSpace G] [IsTopologicalAddGroup G]
    [IsAddDivisibleMetricGroup G] [AddMonoid H] [MetricSpace H]
    {φ : G → G →ₜ+ H} {a : G} (hφ : ContinuousAt φ a) (z : G) :
    Tendsto (fun n : ℕ ↦ φ (DivisibleBy.div z n + a)) atTop (𝓝 (φ a)) := by
  have hadd : Tendsto (fun n : ℕ ↦ DivisibleBy.div z n + a) atTop (𝓝 (0 + a)) :=
    (IsAddDivisibleMetricGroup.tendsto_div_zero z).add_const a
  rw [zero_add] at hadd; exact hφ.tendsto.comp hadd

/-- Uniqueness of the Carathéodory derivative on a divisible metric group. -/
theorem HasGroupDerivAt.unique {G H : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [IsDivisibleMetricGroup G] [Group H] [MetricSpace H]
    {f : G → H} {φ₁' φ₂' : G →ₜ* H} {a : G}
    (h₁ : HasGroupDerivAt f φ₁' a) (h₂ : HasGroupDerivAt f φ₂' a) : φ₁' = φ₂' := by
  rcases h₁ with ⟨V₁, φ₁, hV₁, hφ₁_cont, rfl, hφ₁_eq⟩
  rcases h₂ with ⟨V₂, φ₂, hV₂, hφ₂_cont, rfl, hφ₂_eq⟩
  ext z
  have hseq₁ : Tendsto (fun n : ℕ ↦ φ₁ (RootableBy.root z n * a) z) atTop (𝓝 (φ₁ a z)) :=
    ((continuous_eval_boundedSupDist z).tendsto (φ₁ a)).comp (tendsto_root_mul_right hφ₁_cont z)
  have hseq₂ : Tendsto (fun n : ℕ ↦ φ₂ (RootableBy.root z n * a) z) atTop (𝓝 (φ₂ a z)) :=
    ((continuous_eval_boundedSupDist z).tendsto (φ₂ a)).comp (tendsto_root_mul_right hφ₂_cont z)
  have ht1 : Tendsto (fun n : ℕ ↦ RootableBy.root z n * a) atTop (𝓝 a) := by
    simpa using (IsDivisibleMetricGroup.tendsto_root_one z).mul_const a
  refine tendsto_nhds_unique (hseq₁.congr' ?_) hseq₂
  filter_upwards [ht1.eventually hV₁, ht1.eventually hV₂, eventually_ne_atTop 0] with
    n hn₁ hn₂ hn0
  have heq : φ₁ (RootableBy.root z n * a) (RootableBy.root z n) =
      φ₂ (RootableBy.root z n * a) (RootableBy.root z n) := by
    have h1 := hφ₁_eq (RootableBy.root z n * a) hn₁
    have h2 := hφ₂_eq (RootableBy.root z n * a) hn₂
    rw [mul_inv_cancel_right] at h1 h2; rw [← h1, ← h2]
  calc φ₁ (RootableBy.root z n * a) z
      = φ₁ (RootableBy.root z n * a) (RootableBy.root z n ^ n) := by
        rw [RootableBy.root_cancel z hn0]
    _ = (φ₁ (RootableBy.root z n * a) (RootableBy.root z n)) ^ n := map_pow _ _ _
    _ = (φ₂ (RootableBy.root z n * a) (RootableBy.root z n)) ^ n := by rw [heq]
    _ = φ₂ (RootableBy.root z n * a) (RootableBy.root z n ^ n) := (map_pow _ _ _).symm
    _ = φ₂ (RootableBy.root z n * a) z := by rw [RootableBy.root_cancel z hn0]

/-- Uniqueness of `groupDeriv` on a divisible metric group. -/
theorem HasGroupDerivAt.groupDeriv_eq {G H : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [IsDivisibleMetricGroup G] [Group H] [MetricSpace H]
    {f : G → H} {φ' : G →ₜ* H} {a : G} (hf : HasGroupDerivAt f φ' a) : groupDeriv f a = φ' :=
  hf.differentiableAt.hasGroupDerivAt.unique hf

/-- Uniqueness of the additive Carathéodory derivative on an additive divisible metric group. -/
theorem HasAddGroupDerivAt.unique {G H : Type*} [AddGroup G] [MetricSpace G]
    [IsTopologicalAddGroup G] [IsAddDivisibleMetricGroup G] [AddGroup H] [MetricSpace H]
    {f : G → H} {φ₁' φ₂' : G →ₜ+ H} {a : G}
    (h₁ : HasAddGroupDerivAt f φ₁' a) (h₂ : HasAddGroupDerivAt f φ₂' a) : φ₁' = φ₂' := by
  rcases h₁ with ⟨V₁, φ₁, hV₁, hφ₁_cont, rfl, hφ₁_eq⟩
  rcases h₂ with ⟨V₂, φ₂, hV₂, hφ₂_cont, rfl, hφ₂_eq⟩
  ext z
  have hseq₁ : Tendsto (fun n : ℕ ↦ φ₁ (DivisibleBy.div z n + a) z) atTop (𝓝 (φ₁ a z)) :=
    ((continuous_eval_boundedSupAddDist z).tendsto (φ₁ a)).comp (tendsto_div_add_right hφ₁_cont z)
  have hseq₂ : Tendsto (fun n : ℕ ↦ φ₂ (DivisibleBy.div z n + a) z) atTop (𝓝 (φ₂ a z)) :=
    ((continuous_eval_boundedSupAddDist z).tendsto (φ₂ a)).comp (tendsto_div_add_right hφ₂_cont z)
  have ht1 : Tendsto (fun n : ℕ ↦ DivisibleBy.div z n + a) atTop (𝓝 a) := by
    simpa using (IsAddDivisibleMetricGroup.tendsto_div_zero z).add_const a
  refine tendsto_nhds_unique (hseq₁.congr' ?_) hseq₂
  filter_upwards [ht1.eventually hV₁, ht1.eventually hV₂, eventually_ne_atTop 0] with
    n hn₁ hn₂ hn0
  have heq : φ₁ (DivisibleBy.div z n + a) (DivisibleBy.div z n) =
      φ₂ (DivisibleBy.div z n + a) (DivisibleBy.div z n) := by
    have h1 := hφ₁_eq (DivisibleBy.div z n + a) hn₁
    have h2 := hφ₂_eq (DivisibleBy.div z n + a) hn₂
    rw [add_sub_cancel_right] at h1 h2; rw [← h1, ← h2]
  calc φ₁ (DivisibleBy.div z n + a) z
      = φ₁ (DivisibleBy.div z n + a) (n • DivisibleBy.div z n) := by
        rw [DivisibleBy.div_cancel z hn0]
    _ = n • (φ₁ (DivisibleBy.div z n + a) (DivisibleBy.div z n)) := map_nsmul _ _ _
    _ = n • (φ₂ (DivisibleBy.div z n + a) (DivisibleBy.div z n)) := by rw [heq]
    _ = φ₂ (DivisibleBy.div z n + a) (n • DivisibleBy.div z n) := (map_nsmul _ _ _).symm
    _ = φ₂ (DivisibleBy.div z n + a) z := by rw [DivisibleBy.div_cancel z hn0]

/-- Uniqueness of `addGroupDeriv` on an additive divisible metric group. -/
theorem HasAddGroupDerivAt.addGroupDeriv_eq {G H : Type*} [AddGroup G] [MetricSpace G]
    [IsTopologicalAddGroup G] [IsAddDivisibleMetricGroup G] [AddGroup H] [MetricSpace H]
    {f : G → H} {φ' : G →ₜ+ H} {a : G} (hf : HasAddGroupDerivAt f φ' a) : addGroupDeriv f a = φ' :=
  hf.differentiableAt.hasAddGroupDerivAt.unique hf

end Uniqueness

/-! ### 3. Limit Lemmas for Slope Functions (Section 3, `\label{prop5}`, `\label{thm3}`,
`\label{thm4}`, `\label{thm5}`) -/

section SlopeLimits

/-- Left translation continuity in a commutative group metric space. -/
theorem tendsto_const_mul_of_isGroupMetric {G H : Type*} [TopologicalSpace G]
    [CommGroup H] [MetricSpace H] [IsGroupMetric H]
    {ψ : G → H} {a : G} (hψ : ContinuousAt ψ a) (k : H) :
    Tendsto (fun x ↦ k * ψ x) (𝓝 a) (𝓝 (k * ψ a)) := by
  rw [ContinuousAt, Metric.tendsto_nhds] at hψ
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases IsGroupMetric.exists_right_mul_lipschitz k with ⟨c, hc_pos, hc⟩
  filter_upwards [hψ (ε / c) (div_pos hε hc_pos)] with x hx
  calc dist (k * ψ x) (k * ψ a)
      = dist (ψ x * k) (ψ a * k) := by rw [mul_comm k (ψ x), mul_comm k (ψ a)]
    _ ≤ c * dist (ψ x) (ψ a) := hc (ψ x) (ψ a)
    _ < c * (ε / c) := mul_lt_mul_of_pos_left hx hc_pos
    _ = ε := mul_div_cancel₀ ε hc_pos.ne'

/-- Left translation continuity in a commutative additive group metric space. -/
theorem tendsto_const_add_of_isAddGroupMetric {G H : Type*} [TopologicalSpace G]
    [AddCommGroup H] [MetricSpace H] [IsAddGroupMetric H]
    {ψ : G → H} {a : G} (hψ : ContinuousAt ψ a) (k : H) :
    Tendsto (fun x ↦ k + ψ x) (𝓝 a) (𝓝 (k + ψ a)) := by
  rw [ContinuousAt, Metric.tendsto_nhds] at hψ
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases IsAddGroupMetric.exists_right_add_lipschitz k with ⟨c, hc_pos, hc⟩
  filter_upwards [hψ (ε / c) (div_pos hε hc_pos)] with x hx
  calc dist (k + ψ x) (k + ψ a)
      = dist (ψ x + k) (ψ a + k) := by rw [add_comm k (ψ x), add_comm k (ψ a)]
    _ ≤ c * dist (ψ x) (ψ a) := hc (ψ x) (ψ a)
    _ < c * (ε / c) := mul_lt_mul_of_pos_left hx hc_pos
    _ = ε := mul_div_cancel₀ ε hc_pos.ne'

/-- Joint evaluation limit `Tendsto (fun x ↦ φ x (h x)) (𝓝 a) (𝓝 (φ a (h a)))` when `φ` and
`h` are continuous at `a`. -/
theorem tendsto_eval_comp {G K H : Type*} [TopologicalSpace G] [Monoid K] [TopologicalSpace K]
    [Monoid H] [MetricSpace H] {φ : G → K →ₜ* H} {h : G → K} {a : G}
    (hφ : ContinuousAt φ a) (hh : ContinuousAt h a) :
    Tendsto (fun x ↦ φ x (h x)) (𝓝 a) (𝓝 (φ a (h a))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ x in 𝓝 a, boundedSupDist (φ x) (φ a) < (ε / 2) / (1 + ε / 2) :=
    Metric.tendsto_nhds.mp hφ.tendsto ((ε / 2) / (1 + ε / 2)) (by positivity)
  have h2 : ∀ᶠ x in 𝓝 a, dist (φ a (h x)) (φ a (h a)) < ε / 2 :=
    Metric.tendsto_nhds.mp (((φ a).continuous.tendsto (h a)).comp hh) (ε / 2) (by positivity)
  filter_upwards [h1, h2] with x hx₁ hx₂
  calc dist (φ x (h x)) (φ a (h a))
      ≤ dist (φ x (h x)) (φ a (h x)) + dist (φ a (h x)) (φ a (h a)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (dist_lt_of_boundedSupDist_lt (by positivity) hx₁ (h x)) hx₂
    _ = ε := add_halves ε

/-- Joint additive evaluation limit `Tendsto (fun x ↦ φ x (h x)) (𝓝 a) (𝓝 (φ a (h a)))` when
`φ` and `h` are continuous at `a`. -/
theorem tendsto_addEval_comp {G K H : Type*} [TopologicalSpace G] [AddMonoid K] [TopologicalSpace K]
    [AddMonoid H] [MetricSpace H] {φ : G → K →ₜ+ H} {h : G → K} {a : G}
    (hφ : ContinuousAt φ a) (hh : ContinuousAt h a) :
    Tendsto (fun x ↦ φ x (h x)) (𝓝 a) (𝓝 (φ a (h a))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ x in 𝓝 a, boundedSupAddDist (φ x) (φ a) < (ε / 2) / (1 + ε / 2) :=
    Metric.tendsto_nhds.mp hφ.tendsto ((ε / 2) / (1 + ε / 2)) (by positivity)
  have h2 : ∀ᶠ x in 𝓝 a, dist (φ a (h x)) (φ a (h a)) < ε / 2 :=
    Metric.tendsto_nhds.mp (((φ a).continuous.tendsto (h a)).comp hh) (ε / 2) (by positivity)
  filter_upwards [h1, h2] with x hx₁ hx₂
  calc dist (φ x (h x)) (φ a (h a))
      ≤ dist (φ x (h x)) (φ a (h x)) + dist (φ a (h x)) (φ a (h a)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (dist_lt_of_boundedSupAddDist_lt (by positivity) hx₁ (h x)) hx₂
    _ = ε := add_halves ε

/-- Pointwise limit of products of continuous homomorphism families. -/
theorem tendsto_mul_apply {G H : Type*} [TopologicalSpace G] [Monoid G]
    [CommGroup H] [MetricSpace H] [IsTopologicalGroup H]
    {φ ψ : G → G →ₜ* H} {a : G} (hφ : ContinuousAt φ a) (hψ : ContinuousAt ψ a) (m : G) :
    Tendsto (fun x ↦ (φ x * ψ x) m) (𝓝 a) (𝓝 ((φ a * ψ a) m)) := by
  have h1 : Tendsto (fun x ↦ φ x m) (𝓝 a) (𝓝 (φ a m)) :=
    ((continuous_eval_boundedSupDist m).tendsto (φ a)).comp hφ.tendsto
  have h2 : Tendsto (fun x ↦ ψ x m) (𝓝 a) (𝓝 (ψ a m)) :=
    ((continuous_eval_boundedSupDist m).tendsto (ψ a)).comp hψ.tendsto
  simpa only [ContinuousMonoidHom.mul_apply] using h1.mul h2

/-- Pointwise limit of sums of continuous additive homomorphism families. -/
theorem tendsto_add_apply {G H : Type*} [TopologicalSpace G] [AddMonoid G]
    [AddCommGroup H] [MetricSpace H] [IsTopologicalAddGroup H]
    {φ ψ : G → G →ₜ+ H} {a : G} (hφ : ContinuousAt φ a) (hψ : ContinuousAt ψ a) (m : G) :
    Tendsto (fun x ↦ (φ x + ψ x) m) (𝓝 a) (𝓝 ((φ a + ψ a) m)) := by
  have h1 : Tendsto (fun x ↦ φ x m) (𝓝 a) (𝓝 (φ a m)) :=
    ((continuous_eval_boundedSupAddDist m).tendsto (φ a)).comp hφ.tendsto
  have h2 : Tendsto (fun x ↦ ψ x m) (𝓝 a) (𝓝 (ψ a m)) :=
    ((continuous_eval_boundedSupAddDist m).tendsto (ψ a)).comp hψ.tendsto
  simpa only [ContinuousAddMonoidHom.add_apply] using h1.add h2

private lemma iSup_boundedRatio_op_lt {G H : Type*} [Nonempty G] [MetricSpace H] (op : H → H → H)
    (hop : ∀ u₁ u₂ v₁ v₂ : H, dist (op u₁ v₁) (op u₂ v₂) ≤ dist u₁ u₂ + dist v₁ v₂)
    {φ₁ φ₀ ψ₁ ψ₀ : G → H} {ε : ℝ}
    (h1 : (⨆ s : G, boundedRatio (dist (φ₁ s) (φ₀ s))) < ε / 2)
    (h2 : (⨆ s : G, boundedRatio (dist (ψ₁ s) (ψ₀ s))) < ε / 2) :
    (⨆ t : G, boundedRatio (dist (op (φ₁ t) (ψ₁ t)) (op (φ₀ t) (ψ₀ t)))) < ε := by
  have hle : (⨆ t : G, boundedRatio (dist (op (φ₁ t) (ψ₁ t)) (op (φ₀ t) (ψ₀ t)))) ≤
      (⨆ s : G, boundedRatio (dist (φ₁ s) (φ₀ s))) +
        (⨆ s : G, boundedRatio (dist (ψ₁ s) (ψ₀ s))) := by
    refine ciSup_le fun t ↦ ?_
    have hb₁ : BddAbove (range fun s : G ↦ boundedRatio (dist (φ₁ s) (φ₀ s))) :=
      ⟨1, by rintro _ ⟨s, rfl⟩; exact boundedRatio_le_one dist_nonneg⟩
    have hb₂ : BddAbove (range fun s : G ↦ boundedRatio (dist (ψ₁ s) (ψ₀ s))) :=
      ⟨1, by rintro _ ⟨s, rfl⟩; exact boundedRatio_le_one dist_nonneg⟩
    calc boundedRatio (dist (op (φ₁ t) (ψ₁ t)) (op (φ₀ t) (ψ₀ t)))
        ≤ boundedRatio (dist (φ₁ t) (φ₀ t) + dist (ψ₁ t) (ψ₀ t)) :=
          boundedRatio_mono dist_nonneg (hop _ _ _ _)
      _ ≤ boundedRatio (dist (φ₁ t) (φ₀ t)) + boundedRatio (dist (ψ₁ t) (ψ₀ t)) :=
          boundedRatio_add_le dist_nonneg dist_nonneg
      _ ≤ (⨆ s : G, boundedRatio (dist (φ₁ s) (φ₀ s))) +
            (⨆ s : G, boundedRatio (dist (ψ₁ s) (ψ₀ s))) :=
          add_le_add (le_ciSup hb₁ t) (le_ciSup hb₂ t)
  linarith

/-- Uniform continuity in `boundedSupDist` of `x ↦ φ x * ψ x` for right-invariant `dist`. -/
theorem tendsto_mul_of_isRightInvariantDist {G H : Type*} [TopologicalSpace G] [Monoid G]
    [CommGroup H] [MetricSpace H] [IsTopologicalGroup H]
    (hd : TopologicalGroup.IsRightInvariantDist (dist : H → H → ℝ))
    {φ ψ : G → G →ₜ* H} {a : G} (hφ : ContinuousAt φ a) (hψ : ContinuousAt ψ a) :
    ContinuousAt (fun x ↦ φ x * ψ x) a := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hφ.tendsto (ε / 2) (by positivity),
    Metric.tendsto_nhds.mp hψ.tendsto (ε / 2) (by positivity)] with x hx₁ hx₂
  exact iSup_boundedRatio_op_lt (· * ·) (fun u₁ u₂ v₁ v₂ ↦ by
    calc dist (u₁ * v₁) (u₂ * v₂) ≤ dist (u₁ * v₁) (u₂ * v₁) + dist (u₂ * v₁) (u₂ * v₂) :=
          dist_triangle _ _ _
      _ = dist u₁ u₂ + dist v₁ v₂ := by
          rw [hd _ _ v₁, mul_comm u₂, mul_comm u₂, hd _ _ u₂]) hx₁ hx₂

/-- Additive uniform continuity in `boundedSupAddDist` of `x ↦ φ x + ψ x` for right-invariant
`dist`. -/
theorem tendsto_add_of_isRightInvariantDist {G H : Type*} [TopologicalSpace G] [AddMonoid G]
    [AddCommGroup H] [MetricSpace H] [IsTopologicalAddGroup H]
    (hd : TopologicalAddGroup.IsRightInvariantDist (dist : H → H → ℝ))
    {φ ψ : G → G →ₜ+ H} {a : G} (hφ : ContinuousAt φ a) (hψ : ContinuousAt ψ a) :
    ContinuousAt (fun x ↦ φ x + ψ x) a := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hφ.tendsto (ε / 2) (by positivity),
    Metric.tendsto_nhds.mp hψ.tendsto (ε / 2) (by positivity)] with x hx₁ hx₂
  exact iSup_boundedRatio_op_lt (· + ·) (fun u₁ u₂ v₁ v₂ ↦ by
    calc dist (u₁ + v₁) (u₂ + v₂) ≤ dist (u₁ + v₁) (u₂ + v₁) + dist (u₂ + v₁) (u₂ + v₂) :=
          dist_triangle _ _ _
      _ = dist u₁ u₂ + dist v₁ v₂ := by
          rw [hd _ _ v₁, add_comm u₂, add_comm u₂, hd _ _ u₂]) hx₁ hx₂

/-- Pointwise evaluation limit for compositions of continuous homomorphism families. -/
theorem tendsto_comp_eval {G H M : Type*} [TopologicalSpace G] [Monoid G]
    [Monoid H] [MetricSpace H] [Monoid M] [MetricSpace M]
    {f : G → H} {φ_g : H → H →ₜ* M} {φ_f : G → G →ₜ* H} {a : G}
    (hf : ContinuousAt f a) (hφ_g : ContinuousAt φ_g (f a)) (hφ_f : ContinuousAt φ_f a) (m : G) :
    Tendsto (fun x ↦ φ_g (f x) (φ_f x m)) (𝓝 a) (𝓝 (φ_g (f a) (φ_f a m))) :=
  tendsto_eval_comp (hφ_g.comp hf) (((continuous_eval_boundedSupDist m).continuousAt).comp hφ_f)

/-- Pointwise evaluation limit for compositions of continuous additive homomorphism families. -/
theorem tendsto_addComp_eval {G H M : Type*} [TopologicalSpace G] [AddMonoid G]
    [AddMonoid H] [MetricSpace H] [AddMonoid M] [MetricSpace M]
    {f : G → H} {φ_g : H → H →ₜ+ M} {φ_f : G → G →ₜ+ H} {a : G}
    (hf : ContinuousAt f a) (hφ_g : ContinuousAt φ_g (f a)) (hφ_f : ContinuousAt φ_f a) (m : G) :
    Tendsto (fun x ↦ φ_g (f x) (φ_f x m)) (𝓝 a) (𝓝 (φ_g (f a) (φ_f a m))) :=
  tendsto_addEval_comp (hφ_g.comp hf)
    (((continuous_eval_boundedSupAddDist m).continuousAt).comp hφ_f)

/-- Continuous group homomorphisms between groups with right-invariant metrics are uniformly
continuous. -/
theorem uniformContinuous_of_isRightInvariantDist {H M : Type*} [Group H] [MetricSpace H]
    [Group M] [MetricSpace M]
    (hdH : TopologicalGroup.IsRightInvariantDist (dist : H → H → ℝ))
    (hdM : TopologicalGroup.IsRightInvariantDist (dist : M → M → ℝ))
    (φ : H →ₜ* M) : UniformContinuous φ := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have h1 : ContinuousAt φ 1 := φ.continuous.continuousAt
  rw [ContinuousAt, map_one, Metric.tendsto_nhds] at h1
  rcases Metric.nhds_basis_ball.eventually_iff.mp (h1 ε hε) with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun {x y} hxy ↦ ?_⟩
  have hx : dist (x * y⁻¹) 1 < δ := by rw [← hdH.dist_eq_one_right]; exact hxy
  rw [hdM.dist_eq_one_right, ← map_inv, ← map_mul]; exact hδ hx

/-- Continuous additive group homomorphisms between groups with right-invariant metrics are
uniformly continuous. -/
theorem uniformContinuous_add_of_isRightInvariantDist {H M : Type*} [AddGroup H] [MetricSpace H]
    [AddGroup M] [MetricSpace M]
    (hdH : TopologicalAddGroup.IsRightInvariantDist (dist : H → H → ℝ))
    (hdM : TopologicalAddGroup.IsRightInvariantDist (dist : M → M → ℝ))
    (φ : H →ₜ+ M) : UniformContinuous φ := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have h0 : ContinuousAt φ 0 := φ.continuous.continuousAt
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds] at h0
  rcases Metric.nhds_basis_ball.eventually_iff.mp (h0 ε hε) with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun {x y} hxy ↦ ?_⟩
  have hx : dist (x + -y) 0 < δ := by
    have h1 : dist (x + -y + y) (0 + y) = dist (x + -y) 0 := hdH _ _ _
    simp only [neg_add_cancel_right, zero_add] at h1; rw [← h1]; exact hxy
  have h2 : dist (φ (x + -y) + φ y) (0 + φ y) = dist (φ (x + -y)) 0 := hdM _ _ _
  simp only [← map_add, neg_add_cancel_right, zero_add] at h2; rw [h2]; exact hδ hx

private lemma iSup_boundedRatio_comp_lt {G H M : Type*} [Nonempty G] [MetricSpace M]
    {g₁ g₀ : H → M} {f₁ f₀ : G → H} {ε : ℝ} (hε : 0 < ε)
    (hg : (⨆ y : H, boundedRatio (dist (g₁ y) (g₀ y))) < ε / 2)
    (hclose : ∀ t : G, dist (g₀ (f₁ t)) (g₀ (f₀ t)) < ε / 2) :
    (⨆ t : G, boundedRatio (dist (g₁ (f₁ t)) (g₀ (f₀ t)))) < ε := by
  have hle : (⨆ t : G, boundedRatio (dist (g₁ (f₁ t)) (g₀ (f₀ t)))) ≤
      (⨆ y : H, boundedRatio (dist (g₁ y) (g₀ y))) + ε / 2 := by
    refine ciSup_le fun t ↦ ?_
    have htri : dist (g₁ (f₁ t)) (g₀ (f₀ t)) ≤ dist (g₁ (f₁ t)) (g₀ (f₁ t)) + ε / 2 := by
      linarith [dist_triangle (g₁ (f₁ t)) (g₀ (f₁ t)) (g₀ (f₀ t)), hclose t]
    have hb : BddAbove (range fun y : H ↦ boundedRatio (dist (g₁ y) (g₀ y))) :=
      ⟨1, by rintro _ ⟨y, rfl⟩; exact boundedRatio_le_one dist_nonneg⟩
    calc boundedRatio (dist (g₁ (f₁ t)) (g₀ (f₀ t)))
        ≤ boundedRatio (dist (g₁ (f₁ t)) (g₀ (f₁ t)) + ε / 2) :=
          boundedRatio_mono dist_nonneg htri
      _ ≤ boundedRatio (dist (g₁ (f₁ t)) (g₀ (f₁ t))) + boundedRatio (ε / 2) :=
          boundedRatio_add_le dist_nonneg (by positivity)
      _ ≤ (⨆ y : H, boundedRatio (dist (g₁ y) (g₀ y))) + ε / 2 :=
          add_le_add (le_ciSup hb (f₁ t)) (div_le_self (by positivity) (by linarith))
  linarith

/-- Continuity in `boundedSupDist` of `x ↦ (φ_g (f x)).comp (φ_f x)` when `φ_g (f a)` is
uniformly continuous. -/
theorem tendsto_comp_of_uniformContinuous {G H M : Type*} [TopologicalSpace G] [Monoid G]
    [Monoid H] [MetricSpace H] [Monoid M] [MetricSpace M]
    {f : G → H} {φ_g : H → H →ₜ* M} {φ_f : G → G →ₜ* H} {a : G}
    (hf : ContinuousAt f a) (hφ_g : ContinuousAt φ_g (f a)) (hφ_f : ContinuousAt φ_f a)
    (huc : UniformContinuous (φ_g (f a))) :
    ContinuousAt (fun x ↦ (φ_g (f x)).comp (φ_f x)) a := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  rcases Metric.uniformContinuous_iff.mp huc (ε / 2) (by positivity) with ⟨δ, hδ_pos, hδ⟩
  have h1 : ∀ᶠ x in 𝓝 a, boundedSupDist (φ_g (f x)) (φ_g (f a)) < ε / 2 :=
    Metric.tendsto_nhds.mp (hφ_g.comp hf).tendsto (ε / 2) (by positivity)
  have h2 : ∀ᶠ x in 𝓝 a, boundedSupDist (φ_f x) (φ_f a) < δ / (1 + δ) :=
    Metric.tendsto_nhds.mp hφ_f.tendsto (δ / (1 + δ)) (by positivity)
  filter_upwards [h1, h2] with x hx₁ hx₂
  exact iSup_boundedRatio_comp_lt (g₁ := φ_g (f x)) (g₀ := φ_g (f a)) (f₁ := φ_f x)
    (f₀ := φ_f a) hε hx₁ fun t ↦ hδ (dist_lt_of_boundedSupDist_lt hδ_pos hx₂ t)

/-- Additive continuity in `boundedSupAddDist` of `x ↦ (φ_g (f x)).comp (φ_f x)` when
`φ_g (f a)` is uniformly continuous. -/
theorem tendsto_addComp_of_uniformContinuous {G H M : Type*} [TopologicalSpace G] [AddMonoid G]
    [AddMonoid H] [MetricSpace H] [AddMonoid M] [MetricSpace M]
    {f : G → H} {φ_g : H → H →ₜ+ M} {φ_f : G → G →ₜ+ H} {a : G}
    (hf : ContinuousAt f a) (hφ_g : ContinuousAt φ_g (f a)) (hφ_f : ContinuousAt φ_f a)
    (huc : UniformContinuous (φ_g (f a))) :
    ContinuousAt (fun x ↦ (φ_g (f x)).comp (φ_f x)) a := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  rcases Metric.uniformContinuous_iff.mp huc (ε / 2) (by positivity) with ⟨δ, hδ_pos, hδ⟩
  have h1 : ∀ᶠ x in 𝓝 a, boundedSupAddDist (φ_g (f x)) (φ_g (f a)) < ε / 2 :=
    Metric.tendsto_nhds.mp (hφ_g.comp hf).tendsto (ε / 2) (by positivity)
  have h2 : ∀ᶠ x in 𝓝 a, boundedSupAddDist (φ_f x) (φ_f a) < δ / (1 + δ) :=
    Metric.tendsto_nhds.mp hφ_f.tendsto (δ / (1 + δ)) (by positivity)
  filter_upwards [h1, h2] with x hx₁ hx₂
  exact iSup_boundedRatio_comp_lt (g₁ := φ_g (f x)) (g₀ := φ_g (f a)) (f₁ := φ_f x)
    (f₀ := φ_f a) hε hx₁ fun t ↦ hδ (dist_lt_of_boundedSupAddDist_lt hδ_pos hx₂ t)

/-- Uniform continuity in `boundedSupDist` of `x ↦ (φ_g (f x)).comp (φ_f x)` when `H` and `M`
carry right-invariant metrics. -/
theorem tendsto_comp_of_isRightInvariantDist {G H M : Type*} [TopologicalSpace G] [Monoid G]
    [Group H] [MetricSpace H] [Group M] [MetricSpace M]
    (hdH : TopologicalGroup.IsRightInvariantDist (dist : H → H → ℝ))
    (hdM : TopologicalGroup.IsRightInvariantDist (dist : M → M → ℝ))
    {f : G → H} {φ_g : H → H →ₜ* M} {φ_f : G → G →ₜ* H} {a : G}
    (hf : ContinuousAt f a) (hφ_g : ContinuousAt φ_g (f a)) (hφ_f : ContinuousAt φ_f a) :
    ContinuousAt (fun x ↦ (φ_g (f x)).comp (φ_f x)) a :=
  tendsto_comp_of_uniformContinuous hf hφ_g hφ_f
    (uniformContinuous_of_isRightInvariantDist hdH hdM (φ_g (f a)))

/-- Additive uniform continuity in `boundedSupAddDist` of `x ↦ (φ_g (f x)).comp (φ_f x)`
when `H` and `M` carry right-invariant metrics. -/
theorem tendsto_addComp_of_isRightInvariantDist {G H M : Type*} [TopologicalSpace G] [AddMonoid G]
    [AddGroup H] [MetricSpace H] [AddGroup M] [MetricSpace M]
    (hdH : TopologicalAddGroup.IsRightInvariantDist (dist : H → H → ℝ))
    (hdM : TopologicalAddGroup.IsRightInvariantDist (dist : M → M → ℝ))
    {f : G → H} {φ_g : H → H →ₜ+ M} {φ_f : G → G →ₜ+ H} {a : G}
    (hf : ContinuousAt f a) (hφ_g : ContinuousAt φ_g (f a)) (hφ_f : ContinuousAt φ_f a) :
    ContinuousAt (fun x ↦ (φ_g (f x)).comp (φ_f x)) a :=
  tendsto_addComp_of_uniformContinuous hf hφ_g hφ_f
    (uniformContinuous_add_of_isRightInvariantDist hdH hdM (φ_g (f a)))

end SlopeLimits

/-! ### 4. Basic Theorems of Differentiation (Section 4, `\label{thm6}`, `\label{thm7}`,
`\label{thm8}`, `\label{thm9}`) -/

section BasicDiffTheorems

/-- Carathéodory differentiability at `a` implies continuity at `a`. -/
theorem HasGroupDerivAt.continuousAt {G H : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [Group H] [MetricSpace H] [IsTopologicalGroup H]
    {f : G → H} {φ' : G →ₜ* H} {a : G} (hf : HasGroupDerivAt f φ' a) : ContinuousAt f a := by
  rcases hf with ⟨V, φ, hV, hφ_cont, -, hφ_eq⟩
  have hshift : ContinuousAt (fun x : G ↦ x * a⁻¹) a := continuous_id.continuousAt.mul_const a⁻¹
  have heval := tendsto_eval_comp hφ_cont hshift
  rw [mul_inv_cancel, map_one] at heval
  have hprod : Tendsto (fun x ↦ φ x (x * a⁻¹) * f a) (𝓝 a) (𝓝 (f a)) := by
    simpa using heval.mul_const (f a)
  refine hprod.congr' ?_
  filter_upwards [hV] with x hx
  rw [← hφ_eq x hx, inv_mul_cancel_right]

/-- If `f` is Carathéodory differentiable at `a`, then `f` is continuous at `a`. -/
theorem GroupDifferentiableAt.continuousAt {G H : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [Group H] [MetricSpace H] [IsTopologicalGroup H]
    {f : G → H} {a : G} (hf : GroupDifferentiableAt f a) : ContinuousAt f a :=
  hf.hasGroupDerivAt.continuousAt

/-- Carathéodory differentiability at `a` implies continuity at `a` into a commutative group
metric space without assuming `[IsTopologicalGroup H]`. -/
theorem HasGroupDerivAt.continuousAt_of_isGroupMetric {G H : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [CommGroup H] [MetricSpace H] [IsGroupMetric H]
    {f : G → H} {φ' : G →ₜ* H} {a : G} (hf : HasGroupDerivAt f φ' a) : ContinuousAt f a := by
  rcases hf with ⟨V, φ, hV, hφ_cont, -, hφ_eq⟩
  have hshift : ContinuousAt (fun x : G ↦ x * a⁻¹) a := continuous_id.continuousAt.mul_const a⁻¹
  have heval : ContinuousAt (fun x ↦ φ x (x * a⁻¹)) a := tendsto_eval_comp hφ_cont hshift
  have hprod := tendsto_const_mul_of_isGroupMetric heval (f a)
  rw [mul_inv_cancel, map_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hV] with x hx
  rw [← hφ_eq x hx, mul_comm, inv_mul_cancel_right]

/-- Additive Carathéodory differentiability at `a` implies continuity at `a`. -/
theorem HasAddGroupDerivAt.continuousAt {G H : Type*} [AddGroup G] [MetricSpace G]
    [IsTopologicalAddGroup G] [AddGroup H] [MetricSpace H] [IsTopologicalAddGroup H]
    {f : G → H} {φ' : G →ₜ+ H} {a : G} (hf : HasAddGroupDerivAt f φ' a) : ContinuousAt f a := by
  rcases hf with ⟨V, φ, hV, hφ_cont, -, hφ_eq⟩
  have hshift : ContinuousAt (fun x : G ↦ x - a) a := continuous_id.continuousAt.sub_const a
  have heval := tendsto_addEval_comp hφ_cont hshift
  rw [sub_self, map_zero] at heval
  have hsum : Tendsto (fun x ↦ φ x (x - a) + f a) (𝓝 a) (𝓝 (f a)) := by
    simpa using heval.add_const (f a)
  refine hsum.congr' ?_
  filter_upwards [hV] with x hx
  rw [← hφ_eq x hx, sub_add_cancel]

/-- If `f` is additively Carathéodory differentiable at `a`, then `f` is continuous at `a`. -/
theorem AddGroupDifferentiableAt.continuousAt {G H : Type*} [AddGroup G] [MetricSpace G]
    [IsTopologicalAddGroup G] [AddGroup H] [MetricSpace H] [IsTopologicalAddGroup H]
    {f : G → H} {a : G} (hf : AddGroupDifferentiableAt f a) : ContinuousAt f a :=
  hf.hasAddGroupDerivAt.continuousAt

/-- Additive Carathéodory differentiability at `a` implies continuity at `a` into a commutative
additive group metric space without assuming `[IsTopologicalAddGroup H]`. -/
theorem HasAddGroupDerivAt.continuousAt_of_isAddGroupMetric {G H : Type*} [AddGroup G]
    [MetricSpace G] [IsTopologicalAddGroup G] [AddCommGroup H] [MetricSpace H] [IsAddGroupMetric H]
    {f : G → H} {φ' : G →ₜ+ H} {a : G} (hf : HasAddGroupDerivAt f φ' a) : ContinuousAt f a := by
  rcases hf with ⟨V, φ, hV, hφ_cont, -, hφ_eq⟩
  have hshift : ContinuousAt (fun x : G ↦ x - a) a := continuous_id.continuousAt.sub_const a
  have heval : ContinuousAt (fun x ↦ φ x (x - a)) a := tendsto_addEval_comp hφ_cont hshift
  have hsum := tendsto_const_add_of_isAddGroupMetric heval (f a)
  rw [sub_self, map_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hV] with x hx
  rw [← hφ_eq x hx, add_comm, sub_add_cancel]

/-- Product rule for Carathéodory derivatives into a commutative group with right-invariant
metric. -/
theorem HasGroupDerivAt.mul {G H : Type*} [Group G] [MetricSpace G]
    [CommGroup H] [MetricSpace H] [IsTopologicalGroup H]
    (hd : TopologicalGroup.IsRightInvariantDist (dist : H → H → ℝ))
    {f g : G → H} {φ_f' φ_g' : G →ₜ* H} {a : G}
    (hf : HasGroupDerivAt f φ_f' a) (hg : HasGroupDerivAt g φ_g' a) :
    HasGroupDerivAt (fun x ↦ f x * g x) (φ_f' * φ_g') a := by
  rcases hf with ⟨V₁, φ₁, hV₁, hφ₁_cont, rfl, hφ₁_eq⟩
  rcases hg with ⟨V₂, φ₂, hV₂, hφ₂_cont, rfl, hφ₂_eq⟩
  refine ⟨V₁ ∩ V₂, fun x ↦ φ₁ x * φ₂ x, inter_mem hV₁ hV₂,
    tendsto_mul_of_isRightInvariantDist hd hφ₁_cont hφ₂_cont, rfl, fun x hx ↦ ?_⟩
  rw [ContinuousMonoidHom.mul_apply, ← hφ₁_eq x hx.1, ← hφ₂_eq x hx.2]
  simp only [mul_inv_rev]; ac_rfl

/-- Pointwise product of Carathéodory differentiable maps into a commutative group with
right-invariant metric is Carathéodory differentiable. -/
theorem GroupDifferentiableAt.mul {G H : Type*} [Group G] [MetricSpace G]
    [CommGroup H] [MetricSpace H] [IsTopologicalGroup H]
    (hd : TopologicalGroup.IsRightInvariantDist (dist : H → H → ℝ))
    {f g : G → H} {a : G} (hf : GroupDifferentiableAt f a) (hg : GroupDifferentiableAt g a) :
    GroupDifferentiableAt (fun x ↦ f x * g x) a :=
  (hf.hasGroupDerivAt.mul hd hg.hasGroupDerivAt).differentiableAt

/-- Carathéodory derivative of a pointwise product into a commutative group with right-invariant
metric. -/
theorem groupDeriv_mul {G H : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [IsDivisibleMetricGroup G]
    [CommGroup H] [MetricSpace H] [IsTopologicalGroup H]
    (hd : TopologicalGroup.IsRightInvariantDist (dist : H → H → ℝ))
    {f g : G → H} {a : G} (hf : GroupDifferentiableAt f a) (hg : GroupDifferentiableAt g a) :
    groupDeriv (fun x ↦ f x * g x) a = groupDeriv f a * groupDeriv g a :=
  (hf.hasGroupDerivAt.mul hd hg.hasGroupDerivAt).groupDeriv_eq

/-- Sum rule for additive Carathéodory derivatives into a commutative additive group with
right-invariant metric. -/
theorem HasAddGroupDerivAt.add {G H : Type*} [AddGroup G] [MetricSpace G]
    [AddCommGroup H] [MetricSpace H] [IsTopologicalAddGroup H]
    (hd : TopologicalAddGroup.IsRightInvariantDist (dist : H → H → ℝ))
    {f g : G → H} {φ_f' φ_g' : G →ₜ+ H} {a : G}
    (hf : HasAddGroupDerivAt f φ_f' a) (hg : HasAddGroupDerivAt g φ_g' a) :
    HasAddGroupDerivAt (fun x ↦ f x + g x) (φ_f' + φ_g') a := by
  rcases hf with ⟨V₁, φ₁, hV₁, hφ₁_cont, rfl, hφ₁_eq⟩
  rcases hg with ⟨V₂, φ₂, hV₂, hφ₂_cont, rfl, hφ₂_eq⟩
  refine ⟨V₁ ∩ V₂, fun x ↦ φ₁ x + φ₂ x, inter_mem hV₁ hV₂,
    tendsto_add_of_isRightInvariantDist hd hφ₁_cont hφ₂_cont, rfl, fun x hx ↦ ?_⟩
  rw [ContinuousAddMonoidHom.add_apply, ← hφ₁_eq x hx.1, ← hφ₂_eq x hx.2]
  simp only [sub_eq_add_neg, neg_add_rev]; abel

/-- Pointwise sum of additively Carathéodory differentiable maps into a commutative additive group
with right-invariant metric is additively Carathéodory differentiable. -/
theorem AddGroupDifferentiableAt.add {G H : Type*} [AddGroup G] [MetricSpace G]
    [AddCommGroup H] [MetricSpace H] [IsTopologicalAddGroup H]
    (hd : TopologicalAddGroup.IsRightInvariantDist (dist : H → H → ℝ))
    {f g : G → H} {a : G} (hf : AddGroupDifferentiableAt f a) (hg : AddGroupDifferentiableAt g a) :
    AddGroupDifferentiableAt (fun x ↦ f x + g x) a :=
  (hf.hasAddGroupDerivAt.add hd hg.hasAddGroupDerivAt).differentiableAt

/-- Additive Carathéodory derivative of a pointwise sum into a commutative additive group with
right-invariant metric. -/
theorem addGroupDeriv_add {G H : Type*} [AddGroup G] [MetricSpace G]
    [IsTopologicalAddGroup G] [IsAddDivisibleMetricGroup G]
    [AddCommGroup H] [MetricSpace H] [IsTopologicalAddGroup H]
    (hd : TopologicalAddGroup.IsRightInvariantDist (dist : H → H → ℝ))
    {f g : G → H} {a : G} (hf : AddGroupDifferentiableAt f a) (hg : AddGroupDifferentiableAt g a) :
    addGroupDeriv (fun x ↦ f x + g x) a = addGroupDeriv f a + addGroupDeriv g a :=
  (hf.hasAddGroupDerivAt.add hd hg.hasAddGroupDerivAt).addGroupDeriv_eq

/-- Scalar multiple `α • φ : G →ₜ+ H` of a continuous additive homomorphism. -/
def smulAddMonoidHom {G H K : Type*} [AddMonoid G] [TopologicalSpace G]
    [AddCommGroup H] [TopologicalSpace H] [Semiring K] [Module K H] [ContinuousConstSMul K H]
    (α : K) (φ : G →ₜ+ H) : G →ₜ+ H where
  toFun t := α • φ t
  map_zero' := by simp
  map_add' x y := by simp [smul_add]
  continuous_toFun := φ.continuous.const_smul α

@[simp]
lemma smulAddMonoidHom_apply {G H K : Type*} [AddMonoid G] [TopologicalSpace G]
    [AddCommGroup H] [TopologicalSpace H] [Semiring K] [Module K H] [ContinuousConstSMul K H]
    (α : K) (φ : G →ₜ+ H) (t : G) : smulAddMonoidHom α φ t = α • φ t := rfl

private lemma hasAddGroupDerivAt_const_smul_aux {G H K : Type*} [AddGroup G] [MetricSpace G]
    [AddCommGroup H] [MetricSpace H] [Semiring K] [Module K H] [ContinuousConstSMul K H]
    {f : G → H} {φ' : G →ₜ+ H} {a : G} (hf : HasAddGroupDerivAt f φ' a) {α : K}
    (huc : UniformContinuous (fun y : H ↦ α • y)) :
    HasAddGroupDerivAt (fun x ↦ α • f x) (smulAddMonoidHom α φ') a := by
  rcases hf with ⟨V, φ, hV, hφ_cont, rfl, hφ_eq⟩
  refine ⟨V, fun x ↦ smulAddMonoidHom α (φ x), hV, ?_, rfl, fun x hx ↦ ?_⟩
  · rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    rcases Metric.uniformContinuous_iff.mp huc (ε / 2) (by positivity) with ⟨δ, hδ_pos, hδ⟩
    filter_upwards [Metric.tendsto_nhds.mp hφ_cont.tendsto (δ / (1 + δ))
      (by positivity)] with x hx
    have hsup : boundedSupAddDist (smulAddMonoidHom α (φ x)) (smulAddMonoidHom α (φ a)) ≤
        ε / 2 := by
      refine ciSup_le fun t ↦ ?_
      have hlt := hδ (dist_lt_of_boundedSupAddDist_lt hδ_pos hx t)
      calc boundedRatio (dist (smulAddMonoidHom α (φ x) t) (smulAddMonoidHom α (φ a) t))
          ≤ boundedRatio (ε / 2) := boundedRatio_mono dist_nonneg hlt.le
        _ ≤ ε / 2 := div_le_self (by positivity) (by linarith)
    exact lt_of_le_of_lt hsup (by linarith)
  · rw [smulAddMonoidHom_apply, ← hφ_eq x hx, smul_sub]

/-- Scalar homogeneity of additive Carathéodory derivatives when `y ↦ α • y` is uniformly
continuous. -/
theorem HasAddGroupDerivAt.const_smul_of_uniformContinuous {G H K : Type*}
    [AddGroup G] [MetricSpace G] [AddCommGroup H] [MetricSpace H]
    [Ring K] [Module K H] [ContinuousConstSMul K H]
    {f : G → H} {φ' : G →ₜ+ H} {a : G} (hf : HasAddGroupDerivAt f φ' a) {α : K}
    (huc : UniformContinuous (fun y : H ↦ α • y)) :
    HasAddGroupDerivAt (fun x ↦ α • f x) (smulAddMonoidHom α φ') a :=
  hasAddGroupDerivAt_const_smul_aux hf huc

/-- Scalar multiple of an additively Carathéodory differentiable map is additively Carathéodory
differentiable when `y ↦ α • y` is uniformly continuous. -/
theorem AddGroupDifferentiableAt.const_smul_of_uniformContinuous {G H K : Type*}
    [AddGroup G] [MetricSpace G] [AddCommGroup H] [MetricSpace H]
    [Ring K] [Module K H] [ContinuousConstSMul K H]
    {f : G → H} {a : G} (hf : AddGroupDifferentiableAt f a) {α : K}
    (huc : UniformContinuous (fun y : H ↦ α • y)) : AddGroupDifferentiableAt (fun x ↦ α • f x) a :=
  (hf.hasAddGroupDerivAt.const_smul_of_uniformContinuous huc).differentiableAt

/-- Additive Carathéodory derivative of a scalar multiple when `y ↦ α • y` is uniformly
continuous. -/
theorem addGroupDeriv_const_smul_of_uniformContinuous {G H K : Type*}
    [AddGroup G] [MetricSpace G] [IsTopologicalAddGroup G] [IsAddDivisibleMetricGroup G]
    [AddCommGroup H] [MetricSpace H] [Ring K] [Module K H] [ContinuousConstSMul K H]
    {f : G → H} {a : G} (hf : AddGroupDifferentiableAt f a) {α : K}
    (huc : UniformContinuous (fun y : H ↦ α • y)) :
    addGroupDeriv (fun x ↦ α • f x) a = smulAddMonoidHom α (addGroupDeriv f a) :=
  (hf.hasAddGroupDerivAt.const_smul_of_uniformContinuous huc).addGroupDeriv_eq

/-- Scalar homogeneity of additive Carathéodory derivatives when `H` carries a right-invariant
metric. -/
theorem HasAddGroupDerivAt.const_smul_of_isRightInvariantDist {G H K : Type*}
    [AddGroup G] [MetricSpace G] [AddCommGroup H] [MetricSpace H]
    [Ring K] [Module K H] [ContinuousConstSMul K H]
    (hd : TopologicalAddGroup.IsRightInvariantDist (dist : H → H → ℝ))
    {f : G → H} {φ' : G →ₜ+ H} {a : G} (hf : HasAddGroupDerivAt f φ' a) (α : K) :
    HasAddGroupDerivAt (fun x ↦ α • f x) (smulAddMonoidHom α φ') a := by
  have huc : UniformContinuous (fun y : H ↦ α • y) := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    have h0 : ContinuousAt (fun y : H ↦ α • y) 0 := (continuous_const_smul α).continuousAt
    rw [ContinuousAt, smul_zero, Metric.tendsto_nhds] at h0
    rcases Metric.nhds_basis_ball.eventually_iff.mp (h0 ε hε) with ⟨δ, hδ_pos, hδ⟩
    refine ⟨δ, hδ_pos, fun {x y} hxy ↦ ?_⟩
    have hx : dist (x + -y) 0 < δ := by
      have h1 : dist (x + -y + y) (0 + y) = dist (x + -y) 0 := hd _ _ _
      simp only [neg_add_cancel_right, zero_add] at h1; rw [← h1]; exact hxy
    have h2 : dist (α • (x + -y) + α • y) (0 + α • y) = dist (α • (x + -y)) 0 := hd _ _ _
    simp only [← smul_add, neg_add_cancel_right, zero_add] at h2; rw [h2]; exact hδ hx
  exact hf.const_smul_of_uniformContinuous huc

/-- Scalar multiple of an additively Carathéodory differentiable map into a right-invariant metric
group is additively Carathéodory differentiable. -/
theorem AddGroupDifferentiableAt.const_smul_of_isRightInvariantDist {G H K : Type*}
    [AddGroup G] [MetricSpace G] [AddCommGroup H] [MetricSpace H]
    [Ring K] [Module K H] [ContinuousConstSMul K H]
    (hd : TopologicalAddGroup.IsRightInvariantDist (dist : H → H → ℝ))
    {f : G → H} {a : G} (hf : AddGroupDifferentiableAt f a) (α : K) :
    AddGroupDifferentiableAt (fun x ↦ α • f x) a :=
  (hf.hasAddGroupDerivAt.const_smul_of_isRightInvariantDist hd α).differentiableAt

/-- Additive Carathéodory derivative of a scalar multiple when `H` carries a right-invariant
metric. -/
theorem addGroupDeriv_const_smul_of_isRightInvariantDist {G H K : Type*}
    [AddGroup G] [MetricSpace G] [IsTopologicalAddGroup G] [IsAddDivisibleMetricGroup G]
    [AddCommGroup H] [MetricSpace H] [Ring K] [Module K H] [ContinuousConstSMul K H]
    (hd : TopologicalAddGroup.IsRightInvariantDist (dist : H → H → ℝ))
    {f : G → H} {a : G} (hf : AddGroupDifferentiableAt f a) (α : K) :
    addGroupDeriv (fun x ↦ α • f x) a = smulAddMonoidHom α (addGroupDeriv f a) :=
  (hf.hasAddGroupDerivAt.const_smul_of_isRightInvariantDist hd α).addGroupDeriv_eq

/-- Scalar homogeneity of additive Carathéodory derivatives over a semiring `K` with
`IsBoundedSMul K H`. -/
theorem HasAddGroupDerivAt.const_smul {G H K : Type*} [AddGroup G] [MetricSpace G]
    [Semiring K] [PseudoMetricSpace K]
    [AddCommGroup H] [MetricSpace H] [Module K H] [IsBoundedSMul K H]
    {f : G → H} {φ' : G →ₜ+ H} {a : G} (hf : HasAddGroupDerivAt f φ' a) (α : K) :
    HasAddGroupDerivAt (fun x ↦ α • f x) (smulAddMonoidHom α φ') a := by
  have huc : UniformContinuous (fun y : H ↦ α • y) := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    let c : ℝ := max (dist α 0) 1
    have hc : 0 < c := by positivity
    refine ⟨ε / c, div_pos hε hc, fun {x y} hxy ↦ ?_⟩
    calc dist (α • x) (α • y) ≤ dist α 0 * dist x y := dist_smul_pair α x y
      _ ≤ c * dist x y := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
      _ < c * (ε / c) := mul_lt_mul_of_pos_left hxy hc
      _ = ε := mul_div_cancel₀ ε hc.ne'
  exact hasAddGroupDerivAt_const_smul_aux hf huc

/-- Scalar multiple of an additively Carathéodory differentiable map over a semiring `K` with
`IsBoundedSMul K H` is additively Carathéodory differentiable. -/
theorem AddGroupDifferentiableAt.const_smul {G H K : Type*} [AddGroup G] [MetricSpace G]
    [Semiring K] [PseudoMetricSpace K]
    [AddCommGroup H] [MetricSpace H] [Module K H] [IsBoundedSMul K H]
    {f : G → H} {a : G} (hf : AddGroupDifferentiableAt f a) (α : K) :
    AddGroupDifferentiableAt (fun x ↦ α • f x) a :=
  (hf.hasAddGroupDerivAt.const_smul α).differentiableAt

/-- Additive Carathéodory derivative of a scalar multiple over a semiring `K` with
`IsBoundedSMul K H`. -/
theorem addGroupDeriv_const_smul {G H K : Type*} [AddGroup G] [MetricSpace G]
    [IsTopologicalAddGroup G] [IsAddDivisibleMetricGroup G]
    [Semiring K] [PseudoMetricSpace K]
    [AddCommGroup H] [MetricSpace H] [Module K H] [IsBoundedSMul K H]
    {f : G → H} {a : G} (hf : AddGroupDifferentiableAt f a) (α : K) :
    addGroupDeriv (fun x ↦ α • f x) a = smulAddMonoidHom α (addGroupDeriv f a) :=
  (hf.hasAddGroupDerivAt.const_smul α).addGroupDeriv_eq

/-- Chain rule for Carathéodory derivatives when `φ_g'` is uniformly continuous. -/
theorem HasGroupDerivAt.comp_of_uniformContinuous {G H M : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [Group M] [MetricSpace M]
    {f : G → H} {g : H → M} {φ_f' : G →ₜ* H} {φ_g' : H →ₜ* M} {a : G}
    (hg : HasGroupDerivAt g φ_g' (f a)) (hf : HasGroupDerivAt f φ_f' a)
    (huc : UniformContinuous φ_g') :
    HasGroupDerivAt (g ∘ f) (φ_g'.comp φ_f') a := by
  have hf_cont : ContinuousAt f a := hf.continuousAt
  rcases hf with ⟨V_f, φ_f, hV_f, hφ_f_cont, rfl, hφ_f_eq⟩
  rcases hg with ⟨V_g, φ_g, hV_g, hφ_g_cont, rfl, hφ_g_eq⟩
  refine ⟨V_f ∩ f ⁻¹' V_g, fun x ↦ (φ_g (f x)).comp (φ_f x),
    inter_mem hV_f (hf_cont hV_g),
    tendsto_comp_of_uniformContinuous hf_cont hφ_g_cont hφ_f_cont huc, rfl, fun x hx ↦ ?_⟩
  simp only [Function.comp_apply, ContinuousMonoidHom.coe_comp]
  rw [hφ_g_eq (f x) hx.2, hφ_f_eq x hx.1]

/-- Chain rule for Carathéodory derivatives between groups with right-invariant metrics. -/
theorem HasGroupDerivAt.comp {G H M : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [Group H] [MetricSpace H] [IsTopologicalGroup H] [Group M] [MetricSpace M]
    (hdH : TopologicalGroup.IsRightInvariantDist (dist : H → H → ℝ))
    (hdM : TopologicalGroup.IsRightInvariantDist (dist : M → M → ℝ))
    {f : G → H} {g : H → M} {φ_f' : G →ₜ* H} {φ_g' : H →ₜ* M} {a : G}
    (hg : HasGroupDerivAt g φ_g' (f a)) (hf : HasGroupDerivAt f φ_f' a) :
    HasGroupDerivAt (g ∘ f) (φ_g'.comp φ_f') a :=
  hg.comp_of_uniformContinuous hf (uniformContinuous_of_isRightInvariantDist hdH hdM φ_g')

/-- Composition of Carathéodory differentiable maps between groups with right-invariant metrics is
Carathéodory differentiable. -/
theorem GroupDifferentiableAt.comp {G H M : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [Group H] [MetricSpace H] [IsTopologicalGroup H]
    [Group M] [MetricSpace M]
    (hdH : TopologicalGroup.IsRightInvariantDist (dist : H → H → ℝ))
    (hdM : TopologicalGroup.IsRightInvariantDist (dist : M → M → ℝ))
    {f : G → H} {g : H → M} {a : G}
    (hg : GroupDifferentiableAt g (f a)) (hf : GroupDifferentiableAt f a) :
    GroupDifferentiableAt (g ∘ f) a :=
  (hg.hasGroupDerivAt.comp hdH hdM hf.hasGroupDerivAt).differentiableAt

/-- Carathéodory derivative of a composition between groups with right-invariant metrics. -/
theorem groupDeriv_comp {G H M : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [IsDivisibleMetricGroup G]
    [Group H] [MetricSpace H] [IsTopologicalGroup H] [Group M] [MetricSpace M]
    (hdH : TopologicalGroup.IsRightInvariantDist (dist : H → H → ℝ))
    (hdM : TopologicalGroup.IsRightInvariantDist (dist : M → M → ℝ))
    {f : G → H} {g : H → M} {a : G}
    (hg : GroupDifferentiableAt g (f a)) (hf : GroupDifferentiableAt f a) :
    groupDeriv (g ∘ f) a = (groupDeriv g (f a)).comp (groupDeriv f a) :=
  (hg.hasGroupDerivAt.comp hdH hdM hf.hasGroupDerivAt).groupDeriv_eq

/-- Chain rule for additive Carathéodory derivatives when `φ_g'` is uniformly continuous. -/
theorem HasAddGroupDerivAt.comp_of_uniformContinuous {G H M : Type*} [AddGroup G] [MetricSpace G]
    [IsTopologicalAddGroup G] [AddGroup H] [MetricSpace H] [IsTopologicalAddGroup H]
    [AddGroup M] [MetricSpace M]
    {f : G → H} {g : H → M} {φ_f' : G →ₜ+ H} {φ_g' : H →ₜ+ M} {a : G}
    (hg : HasAddGroupDerivAt g φ_g' (f a)) (hf : HasAddGroupDerivAt f φ_f' a)
    (huc : UniformContinuous φ_g') :
    HasAddGroupDerivAt (g ∘ f) (φ_g'.comp φ_f') a := by
  have hf_cont : ContinuousAt f a := hf.continuousAt
  rcases hf with ⟨V_f, φ_f, hV_f, hφ_f_cont, rfl, hφ_f_eq⟩
  rcases hg with ⟨V_g, φ_g, hV_g, hφ_g_cont, rfl, hφ_g_eq⟩
  refine ⟨V_f ∩ f ⁻¹' V_g, fun x ↦ (φ_g (f x)).comp (φ_f x),
    inter_mem hV_f (hf_cont hV_g),
    tendsto_addComp_of_uniformContinuous hf_cont hφ_g_cont hφ_f_cont huc, rfl, fun x hx ↦ ?_⟩
  simp only [Function.comp_apply, ContinuousAddMonoidHom.coe_comp]
  rw [hφ_g_eq (f x) hx.2, hφ_f_eq x hx.1]

/-- Chain rule for additive Carathéodory derivatives between groups with right-invariant
metrics. -/
theorem HasAddGroupDerivAt.comp {G H M : Type*} [AddGroup G] [MetricSpace G]
    [IsTopologicalAddGroup G] [AddGroup H] [MetricSpace H] [IsTopologicalAddGroup H]
    [AddGroup M] [MetricSpace M]
    (hdH : TopologicalAddGroup.IsRightInvariantDist (dist : H → H → ℝ))
    (hdM : TopologicalAddGroup.IsRightInvariantDist (dist : M → M → ℝ))
    {f : G → H} {g : H → M} {φ_f' : G →ₜ+ H} {φ_g' : H →ₜ+ M} {a : G}
    (hg : HasAddGroupDerivAt g φ_g' (f a)) (hf : HasAddGroupDerivAt f φ_f' a) :
    HasAddGroupDerivAt (g ∘ f) (φ_g'.comp φ_f') a :=
  hg.comp_of_uniformContinuous hf (uniformContinuous_add_of_isRightInvariantDist hdH hdM φ_g')

/-- Composition of additively Carathéodory differentiable maps between groups with right-invariant
metrics is additively Carathéodory differentiable. -/
theorem AddGroupDifferentiableAt.comp {G H M : Type*} [AddGroup G] [MetricSpace G]
    [IsTopologicalAddGroup G] [AddGroup H] [MetricSpace H] [IsTopologicalAddGroup H]
    [AddGroup M] [MetricSpace M]
    (hdH : TopologicalAddGroup.IsRightInvariantDist (dist : H → H → ℝ))
    (hdM : TopologicalAddGroup.IsRightInvariantDist (dist : M → M → ℝ))
    {f : G → H} {g : H → M} {a : G}
    (hg : AddGroupDifferentiableAt g (f a)) (hf : AddGroupDifferentiableAt f a) :
    AddGroupDifferentiableAt (g ∘ f) a :=
  (hg.hasAddGroupDerivAt.comp hdH hdM hf.hasAddGroupDerivAt).differentiableAt

/-- Additive Carathéodory derivative of a composition between groups with right-invariant
metrics. -/
theorem addGroupDeriv_comp {G H M : Type*} [AddGroup G] [MetricSpace G]
    [IsTopologicalAddGroup G] [IsAddDivisibleMetricGroup G]
    [AddGroup H] [MetricSpace H] [IsTopologicalAddGroup H] [AddGroup M] [MetricSpace M]
    (hdH : TopologicalAddGroup.IsRightInvariantDist (dist : H → H → ℝ))
    (hdM : TopologicalAddGroup.IsRightInvariantDist (dist : M → M → ℝ))
    {f : G → H} {g : H → M} {a : G}
    (hg : AddGroupDifferentiableAt g (f a)) (hf : AddGroupDifferentiableAt f a) :
    addGroupDeriv (g ∘ f) a = (addGroupDeriv g (f a)).comp (addGroupDeriv f a) :=
  (hg.hasAddGroupDerivAt.comp hdH hdM hf.hasAddGroupDerivAt).addGroupDeriv_eq

end BasicDiffTheorems

end Papers.arxiv_2601_06130
