module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Canel, "A Metric Extension Theorem",
   arXiv:2610.00344, https://arxiv.org/abs/2610.00344. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00344.PathMetricExtension

public import Mathlib.Topology.UnitInterval

/-!
# Hausdorff's Corollary and Intended-Domain Witnesses

This module deduces Hausdorff's 1930 metric extension theorem as a corollary of
`Papers.arxiv_2610_00344.metric_extension_of_isClosed_equivalence` and provides a
non-degenerate intended-domain inhabitation witness on `unitInterval × unitInterval`:

- `Papers.arxiv_2610_00344.closedSubsetEquivRel`,
  `Papers.arxiv_2610_00344.hausdorff_metric_extension`, and
  `Papers.arxiv_2610_00344.hausdorff_metricSpace_extension`: Hausdorff's metric extension
  theorem for closed subsets of compact metrizable spaces, deduced from the main theorem via
  `R = Δ_X ∪ (A × A)`.
- `Papers.arxiv_2610_00344.unitInterval_fiberwiseMetric_extension_witness`: non-degenerate
  intended-domain witness on `unitInterval × unitInterval` with vertical fibers and continuously
  varying fiberwise scale `(1 + t)`.

## Main declarations

- `Papers.arxiv_2610_00344.closedSubsetEquivRel` and
  `Papers.arxiv_2610_00344.hausdorff_metric_extension`: Hausdorff's metric extension theorem for
  closed subsets.
- `Papers.arxiv_2610_00344.hausdorff_metricSpace_extension`: `MetricSpace` formulation of
  Hausdorff's metric extension theorem.
- `Papers.arxiv_2610_00344.unitInterval_fiberwiseMetric_extension_witness`: non-degenerate
  intended-domain inhabitation witness.

## Source correspondence

- Preprint: `main.tex` (`arXiv:2610.00344`).
- Section 1 (`\begin{thm}[Hausdorff]`, lines 161–166):
  `Papers.arxiv_2610_00344.closedSubsetEquivRel`,
  `Papers.arxiv_2610_00344.hausdorff_metric_extension`,
  `Papers.arxiv_2610_00344.hausdorff_metricSpace_extension`.

## Formalization Notes

None in Hausdorff's theorem (`main.tex`, lines 161–166). See
`Papers.arxiv_2610_00344.Counterexamples` and `README.md#formalization-notes` for
Section 2 proof/formula discrepancies.
-/

@[expose] public section

open Filter Set Topology PaperLib

namespace Papers.arxiv_2610_00344

section HausdorffCorollary

/-- Equivalence relation `Δ_X ∪ (A × A)` on `X` collapsing a subset `A ⊆ X` to a single class
while keeping points outside `A` isolated. -/
def closedSubsetEquivRel {X : Type*} (A : Set X) : Set (X × X) :=
  {p | p.1 = p.2 ∨ (p.1 ∈ A ∧ p.2 ∈ A)}

/-- Membership characterization of `closedSubsetEquivRel`. -/
@[simp]
lemma mem_closedSubsetEquivRel {X : Type*} (A : Set X) {x y : X} :
    (x, y) ∈ closedSubsetEquivRel A ↔ x = y ∨ (x ∈ A ∧ y ∈ A) :=
  Iff.rfl

/-- `closedSubsetEquivRel A` is an equivalence relation on `X`. -/
lemma closedSubsetEquivRel_equiv {X : Type*} (A : Set X) :
    Equivalence (fun x y ↦ (x, y) ∈ closedSubsetEquivRel A) where
  refl x := Or.inl rfl
  symm := by
    intro x y hxy
    rw [mem_closedSubsetEquivRel] at hxy ⊢
    rcases hxy with rfl | ⟨hx, hy⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hy, hx⟩
  trans := by
    intro x y z hxy hyz
    rw [mem_closedSubsetEquivRel] at hxy hyz ⊢
    rcases hxy with rfl | ⟨hx, hy⟩
    · exact hyz
    · rcases hyz with rfl | ⟨_, hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩

/-- For a closed subset `A` of a `T2Space`, `closedSubsetEquivRel A` is closed in `X × X`. -/
lemma isClosed_closedSubsetEquivRel {X : Type*} [TopologicalSpace X] [T2Space X]
    {A : Set X} (hA : IsClosed A) :
    IsClosed (closedSubsetEquivRel A) := by
  have heq : closedSubsetEquivRel A = diagonal X ∪ (A ×ˢ A) := by
    ext ⟨x, y⟩
    simp [closedSubsetEquivRel, mem_diagonal_iff]
  rw [heq]
  exact isClosed_diagonal.union (hA.prod hA)

private noncomputable def closedSubsetFiberwiseDist {X : Type*} [TopologicalSpace X]
    {A : Set X} (dA : TopologicalSpace.CompatibleMetric A)
    (p : closedSubsetEquivRel A) : ℝ :=
  @dite ℝ (p.1.1 ∈ A ∧ p.1.2 ∈ A) (Classical.propDecidable _)
    (fun h ↦ dA ⟨p.1.1, h.1⟩ ⟨p.1.2, h.2⟩)
    (fun _ ↦ 0)

private lemma closedSubsetFiberwiseDist_of_mem {X : Type*} [TopologicalSpace X]
    {A : Set X} (dA : TopologicalSpace.CompatibleMetric A)
    {p : closedSubsetEquivRel A} (hx : p.1.1 ∈ A) (hy : p.1.2 ∈ A) :
    closedSubsetFiberwiseDist dA p = dA ⟨p.1.1, hx⟩ ⟨p.1.2, hy⟩ := by
  simp [closedSubsetFiberwiseDist, hx, hy]

private lemma closedSubsetFiberwiseDist_of_eq {X : Type*} [TopologicalSpace X]
    {A : Set X} (dA : TopologicalSpace.CompatibleMetric A)
    {p : closedSubsetEquivRel A} (heq : p.1.1 = p.1.2) :
    closedSubsetFiberwiseDist dA p = 0 := by
  by_cases h : p.1.1 ∈ A ∧ p.1.2 ∈ A
  · rw [closedSubsetFiberwiseDist_of_mem dA h.1 h.2]
    have hsub : (⟨p.1.1, h.1⟩ : A) = ⟨p.1.2, h.2⟩ := Subtype.ext heq
    rw [hsub, dA.dist_self]
  · simp [closedSubsetFiberwiseDist, h]

private lemma closedSubsetFiberwiseDist_self {X : Type*} [TopologicalSpace X]
    {A : Set X} (dA : TopologicalSpace.CompatibleMetric A) (x : X)
    (hxx : (x, x) ∈ closedSubsetEquivRel A) :
    closedSubsetFiberwiseDist dA ⟨(x, x), hxx⟩ = 0 :=
  closedSubsetFiberwiseDist_of_eq dA rfl

private lemma isContinuousFiberwiseMetric_closedSubsetFiberwiseDist {X : Type*}
    [TopologicalSpace X] [T2Space X] {A : Set X} (hA : IsClosed A)
    (dA : TopologicalSpace.CompatibleMetric A) :
    IsContinuousFiberwiseMetric (closedSubsetEquivRel_equiv A)
      (closedSubsetFiberwiseDist dA) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_iff_isClosed.mpr fun F hF ↦ ?_
    let S₁ : Set (closedSubsetEquivRel A) := Subtype.val ⁻¹' diagonal X
    let S₂ : Set (closedSubsetEquivRel A) := Subtype.val ⁻¹' (A ×ˢ A)
    have hS₁ : IsClosed S₁ := isClosed_diagonal.preimage continuous_subtype_val
    have hS₂ : IsClosed S₂ := (hA.prod hA).preimage continuous_subtype_val
    have hcov : S₁ ∪ S₂ = univ := by
      ext ⟨⟨x, y⟩, hxy⟩
      simpa [S₁, S₂, mem_diagonal_iff] using hxy
    have hpre : closedSubsetFiberwiseDist dA ⁻¹' F =
        (S₁ ∩ closedSubsetFiberwiseDist dA ⁻¹' F) ∪
          (S₂ ∩ closedSubsetFiberwiseDist dA ⁻¹' F) := by
      rw [← Set.union_inter_distrib_right, hcov, Set.univ_inter]
    rw [hpre]
    refine IsClosed.union ?_ ?_
    · by_cases h0 : (0 : ℝ) ∈ F
      · have heq : S₁ ∩ closedSubsetFiberwiseDist dA ⁻¹' F = S₁ := by
          refine Set.inter_eq_left.mpr fun p hp ↦ ?_
          change closedSubsetFiberwiseDist dA p ∈ F
          rw [closedSubsetFiberwiseDist_of_eq dA hp]
          exact h0
        rw [heq]
        exact hS₁
      · have heq : S₁ ∩ closedSubsetFiberwiseDist dA ⁻¹' F = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.mpr fun p ⟨hp1, hp2⟩ ↦ ?_
          change closedSubsetFiberwiseDist dA p ∈ F at hp2
          rw [closedSubsetFiberwiseDist_of_eq dA hp1] at hp2
          exact h0 hp2
        rw [heq]
        exact isClosed_empty
    · let g : S₂ → ℝ := fun p ↦ dA ⟨p.1.1.1, p.2.1⟩ ⟨p.1.1.2, p.2.2⟩
      have hg_cont : Continuous g := by
        let _ : MetricSpace A := dA.toMetricSpace
        have hmA : Continuous (fun q : A × A ↦ dA q.1 q.2) :=
          @continuous_dist _ dA.toMetricSpace.toPseudoMetricSpace
        have hmap : Continuous (fun p : S₂ ↦ ((⟨p.1.1.1, p.2.1⟩ : A), (⟨p.1.1.2, p.2.2⟩ : A))) :=
          ((continuous_fst.comp continuous_subtype_val.subtype_val).subtype_mk _).prodMk
            ((continuous_snd.comp continuous_subtype_val.subtype_val).subtype_mk _)
        exact hmA.comp hmap
      have heq : S₂ ∩ closedSubsetFiberwiseDist dA ⁻¹' F = Subtype.val '' (g ⁻¹' F) := by
        ext p
        constructor
        · rintro ⟨hpS₂, hpF⟩
          refine ⟨⟨p, hpS₂⟩, ?_, rfl⟩
          change g ⟨p, hpS₂⟩ ∈ F
          have hf : closedSubsetFiberwiseDist dA p = g ⟨p, hpS₂⟩ :=
            closedSubsetFiberwiseDist_of_mem dA hpS₂.1 hpS₂.2
          exact hf ▸ hpF
        · rintro ⟨⟨q, hqS₂⟩, hqF, rfl⟩
          refine ⟨hqS₂, ?_⟩
          change closedSubsetFiberwiseDist dA q ∈ F
          have hf : closedSubsetFiberwiseDist dA q = g ⟨q, hqS₂⟩ :=
            closedSubsetFiberwiseDist_of_mem dA hqS₂.1 hqS₂.2
          exact hf ▸ hqF
      rw [heq]
      exact hS₂.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp (hF.preimage hg_cont)
  · intro x
    exact closedSubsetFiberwiseDist_self dA x _
  · intro x y hxy h0
    rw [mem_closedSubsetEquivRel] at hxy
    rcases hxy with rfl | ⟨hx, hy⟩
    · rfl
    · rw [closedSubsetFiberwiseDist_of_mem dA hx hy] at h0
      exact congrArg Subtype.val (dA.eq_of_dist_eq_zero h0)
  · intro x y hxy
    rw [mem_closedSubsetEquivRel] at hxy
    rcases hxy with rfl | ⟨hx, hy⟩
    · simp [closedSubsetFiberwiseDist_self dA x _]
    · rw [closedSubsetFiberwiseDist_of_mem dA hx hy, closedSubsetFiberwiseDist_of_mem dA hy hx]
      exact dA.dist_comm ⟨x, hx⟩ ⟨y, hy⟩
  · intro x y z hxy hyz
    rw [mem_closedSubsetEquivRel] at hxy hyz
    rcases hxy with rfl | ⟨hx, hy⟩
    · rw [closedSubsetFiberwiseDist_self dA x _, zero_add]
    · rcases hyz with rfl | ⟨_, hz⟩
      · rw [closedSubsetFiberwiseDist_self dA y _, add_zero]
      · rw [closedSubsetFiberwiseDist_of_mem dA hx hz,
          closedSubsetFiberwiseDist_of_mem dA hx hy,
          closedSubsetFiberwiseDist_of_mem dA hy hz]
        exact dA.dist_triangle ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩

/-- Hausdorff's metric extension theorem: any compatible metric `dA` on a closed subset `A` of a
compact metrizable space `X` extends to a compatible metric on `X`. -/
theorem hausdorff_metric_extension {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] {A : Set X} (hA : IsClosed A)
    (dA : TopologicalSpace.CompatibleMetric A) :
    ∃ dHat : TopologicalSpace.CompatibleMetric X,
      ∀ (x y : X) (hx : x ∈ A) (hy : y ∈ A), dHat x y = dA ⟨x, hx⟩ ⟨y, hy⟩ := by
  have _ : T2Space X := inferInstance
  have hRc : IsClosed (closedSubsetEquivRel A) := isClosed_closedSubsetEquivRel hA
  have hRe := closedSubsetEquivRel_equiv A
  have hd := isContinuousFiberwiseMetric_closedSubsetFiberwiseDist hA dA
  obtain ⟨dHat, hdHat⟩ := metric_extension_of_isClosed_equivalence hRc hRe hd
  refine ⟨dHat, fun x y hx hy ↦ ?_⟩
  have hxy : (x, y) ∈ closedSubsetEquivRel A := Or.inr ⟨hx, hy⟩
  exact (hdHat x y hxy).trans (closedSubsetFiberwiseDist_of_mem dA hx hy)

/-- `MetricSpace` formulation of Hausdorff's metric extension theorem for a closed subset `A` of
a compact metric space `X`. -/
theorem hausdorff_metricSpace_extension {X : Type*} [mX : MetricSpace X] [CompactSpace X]
    {A : Set X} (hA : IsClosed A) (mA : MetricSpace A)
    (hmA : mA.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace A)) :
    ∃ m : MetricSpace X,
      m.toUniformSpace.toTopologicalSpace = mX.toUniformSpace.toTopologicalSpace ∧
      ∀ (x y : X) (hx : x ∈ A) (hy : y ∈ A),
        @Dist.dist X m.toDist x y = @Dist.dist A mA.toDist ⟨x, hx⟩ ⟨y, hy⟩ := by
  let dA : TopologicalSpace.CompatibleMetric A :=
    TopologicalSpace.CompatibleMetric.ofMetricSpace mA hmA
  obtain ⟨dHat, hdHat⟩ := hausdorff_metric_extension hA dA
  refine ⟨dHat.toMetricSpace, dHat.toMetricSpace_toTopologicalSpace, fun x y hx hy ↦ ?_⟩
  simpa [dA] using hdHat x y hx hy

end HausdorffCorollary

section IntendedDomainWitness

/-- Non-degenerate intended-domain inhabitation witness: on `unitInterval × unitInterval` with
vertical equivalence relation `(x₁, y₁) ~ (x₂, y₂) ↔ x₁ = x₂`, the continuously varying
fiberwise metric `d((x, y₁), (x, y₂)) = (1 + x) * |y₁ - y₂|` satisfies all hypotheses of
`metric_extension_of_isClosed_equivalence` and admits an extending `CompatibleMetric`. -/
theorem unitInterval_fiberwiseMetric_extension_witness :
    ∃ (R : Set ((unitInterval × unitInterval) × (unitInterval × unitInterval)))
      (hRe : Equivalence (fun p q ↦ (p, q) ∈ R)) (d : R → ℝ),
      IsClosed R ∧ IsContinuousFiberwiseMetric hRe d ∧
      (∀ p : R, d p = (1 + (p.1.1.1 : ℝ)) * |((p.1.1.2 : ℝ) - (p.1.2.2 : ℝ))|) ∧
      ∃ dHat : TopologicalSpace.CompatibleMetric (unitInterval × unitInterval),
        ∀ (x y : unitInterval × unitInterval) (hxy : (x, y) ∈ R), dHat x y = d ⟨(x, y), hxy⟩ := by
  let R : Set ((unitInterval × unitInterval) × (unitInterval × unitInterval)) :=
    {p | p.1.1 = p.2.1}
  have hRc : IsClosed R :=
    isClosed_eq (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)
  have hRe : Equivalence (fun p q ↦ (p, q) ∈ R) :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := fun h1 h2 ↦ h1.trans h2 }
  let d : R → ℝ := fun p ↦ (1 + (p.1.1.1 : ℝ)) * |((p.1.1.2 : ℝ) - (p.1.2.2 : ℝ))|
  have hd_cont : Continuous d := by
    have h1 : Continuous (fun p : R ↦ (p.1.1.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
    have h2 : Continuous (fun p : R ↦ (p.1.1.2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
    have h3 : Continuous (fun p : R ↦ (p.1.2.2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    exact (continuous_const.add h1).mul (h2.sub h3).abs
  have hd : IsContinuousFiberwiseMetric hRe d := by
    refine ⟨hd_cont, ?_, ?_, ?_, ?_⟩
    · intro x
      simp [d]
    · intro x y hxy h0
      have hpos : 0 < 1 + (x.1 : ℝ) := by linarith [x.1.2.1]
      have habs : |(x.2 : ℝ) - (y.2 : ℝ)| = 0 := (mul_eq_zero.mp h0).resolve_left hpos.ne'
      have hy2 : x.2 = y.2 := Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp habs))
      exact Prod.ext hxy hy2
    · intro x y hxy
      dsimp only [d]
      have hx1 : (x.1 : ℝ) = (y.1 : ℝ) := congrArg Subtype.val hxy
      rw [hx1, abs_sub_comm]
    · intro x y z hxy hyz
      dsimp only [d]
      have hnonneg : 0 ≤ 1 + (x.1 : ℝ) := by linarith [x.1.2.1]
      have hx1 : (x.1 : ℝ) = (y.1 : ℝ) := congrArg Subtype.val hxy
      rw [← hx1, ← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) hnonneg
  exact ⟨R, hRe, d, hRc, hd, fun _ ↦ rfl, metric_extension_of_isClosed_equivalence hRc hRe hd⟩

end IntendedDomainWitness

end Papers.arxiv_2610_00344
