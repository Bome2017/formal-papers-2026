module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Jens
Agerberg, Wojciech Chachólski, and Christina Kapatsori, "Choosing the Geometry: valuations, norms,
and contours.", arXiv:2608.14915 (v1), https://arxiv.org/abs/2608.14915v1. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_14915.ContourTopology

import Mathlib.Tactic.Positivity

/-!
# Presentation Cones and Manhattan Product Metrics

This module formalizes the topological and metric foundations of Section 10 of
Agerberg–Chachólski–Kapatsori (`arXiv:2608.14915v1`): compactness equivalences for separation
quotients of extended pseudometric spaces, Manhattan product metrics $d_N$ and $d_\infty$ on
$([0, \infty)^\ell)^m$ and $([0, \infty)^\ell)^m \times ([0, \infty)^\ell)^n$, the presentation
cone $\mathcal{S}_P$, its exact interior characterization, lattice closure, restricted metric
structures, and compactness of bounded slices $\mathcal{S}_{P, D}$.

## Main declarations

- `Persistence.isCompact_iff_isCompact_separationQuotient`,
  `Persistence.isCompact_separationQuotient_iff_isSeqCompact`,
  `Persistence.isCompact_iff_isCompact_edist_zero_closure`: compactness equivalences between a
  subset of an extended pseudometric space, its `SeparationQuotient` image, sequential compactness,
  and its zero-distance saturation.
- `Persistence.ParamTuple`: `m`-fold parameter tuple space `Fin m → ParamPoset ℓ` inheriting the
  coordinatewise distributive lattice order and standard product topology.
- `Persistence.Contour.tupleDist`, `Persistence.Contour.tuplePseudoEMetricSpace`,
  `Persistence.Contour.tupleEMetricSpace`, `Persistence.Contour.tupleTopology`,
  `Persistence.Contour.tupleTopology_eq_pi`,
  `Persistence.Contour.IsContinuous.continuous_id_tuple`,
  `Persistence.Contour.pairTupleDist`, `Persistence.Contour.pairTuplePseudoEMetricSpace`,
  `Persistence.Contour.pairTupleEMetricSpace`, `Persistence.Contour.pairTupleTopology`,
  `Persistence.Contour.pairTupleTopology_eq_prod`,
  `Persistence.Contour.IsContinuous.continuous_id_pairTuple`: Manhattan $d_N$ spaces on
  `ParamTuple ℓ m` and `ParamTuple ℓ m × ParamTuple ℓ n` and continuity of `id` for continuous
  contours.
- `Persistence.ParamTuple.distInf`, `Persistence.ParamTuple.metricSpaceInf`,
  `Persistence.ParamTuple.metricSpaceInf_toTopologicalSpace_eq`,
  `Persistence.ParamTuple.pairDistInf`, `Persistence.ParamTuple.pairMetricSpaceInf`,
  `Persistence.ParamTuple.pairMetricSpaceInf_toTopologicalSpace_eq`: Manhattan $d_\infty$ metric
  spaces inducing the standard product topology.
- `Persistence.presentationCone`, `Persistence.presentationCone_zero`,
  `Persistence.presentationCone_smul_mem`, `Persistence.presentationCone_add_mem`,
  `Persistence.presentationCone_convex_comb_mem`, `Persistence.isClosed_presentationCone`,
  `Persistence.interior_presentationCone`,
  `Persistence.mem_interior_presentationCone_of_forall_lt`,
  `Persistence.interior_presentationCone_nonempty`,
  `Persistence.presentationCone_inf_mem`, `Persistence.presentationCone_sup_mem`: presentation cone
  $\mathcal{S}_P$, cone/convexity/closedness, exact interior, witness, nonemptiness, and lattice
  closure.
- `Persistence.Contour.presentationConePseudoEMetricSpace`,
  `Persistence.Contour.presentationConeEMetricSpace`,
  `Persistence.Contour.presentationConeTopology`,
  `Persistence.Contour.IsContinuous.continuous_id_presentationCone`,
  `Persistence.presentationConeMetricSpaceInf`,
  `Persistence.presentationConeMetricSpaceInf_toTopologicalSpace_eq`: restricted $d_N$ and
  $d_\infty$ structures on `↥(presentationCone ℓ P)`.
- `Persistence.presentationConeIn`, `Persistence.isCompact_presentationConeIn`,
  `Persistence.isClosed_presentationConeIn`, `Persistence.isBounded_presentationConeIn`,
  `Persistence.isBounded_presentationConeIn_pairMetricSpaceInf`,
  `Persistence.isComplete_presentationConeIn`, `Persistence.totallyBounded_presentationConeIn`:
  compact slices $\mathcal{S}_{P, D}$ for compact $D \subseteq [0, \infty)^\ell$.

## Source correspondence

* Source file: `arxiv.tex` (`arXiv:2608.14915v1`):
  - Section 10 preamble: `Persistence.isCompact_iff_isCompact_separationQuotient`,
    `Persistence.isCompact_separationQuotient_iff_isSeqCompact`,
    `Persistence.isCompact_iff_isCompact_edist_zero_closure`.
  - `\label{sadgdghjf}` (Section 10.1): `Persistence.ParamTuple`,
    `Persistence.Contour.tupleDist`, `Persistence.Contour.tuplePseudoEMetricSpace`,
    `Persistence.Contour.tupleEMetricSpace`, `Persistence.Contour.tupleTopology`,
    `Persistence.Contour.tupleTopology_eq_pi`,
    `Persistence.Contour.IsContinuous.continuous_id_tuple`, `Persistence.ParamTuple.distInf`,
    `Persistence.ParamTuple.metricSpaceInf`,
    `Persistence.ParamTuple.metricSpaceInf_toTopologicalSpace_eq`,
    `Persistence.Contour.pairTupleDist`, `Persistence.Contour.pairTuplePseudoEMetricSpace`,
    `Persistence.Contour.pairTupleEMetricSpace`, `Persistence.Contour.pairTupleTopology`,
    `Persistence.Contour.pairTupleTopology_eq_prod`,
    `Persistence.Contour.IsContinuous.continuous_id_pairTuple`,
    `Persistence.ParamTuple.pairDistInf`, `Persistence.ParamTuple.pairMetricSpaceInf`,
    `Persistence.ParamTuple.pairMetricSpaceInf_toTopologicalSpace_eq`.
  - `\label{sdgdfhgh}` (Section 10.2): `Persistence.presentationCone`,
    `Persistence.presentationCone_zero`, `Persistence.presentationCone_smul_mem`,
    `Persistence.presentationCone_add_mem`, `Persistence.presentationCone_convex_comb_mem`,
    `Persistence.isClosed_presentationCone`, `Persistence.interior_presentationCone`,
    `Persistence.mem_interior_presentationCone_of_forall_lt`,
    `Persistence.interior_presentationCone_nonempty`, `Persistence.presentationCone_inf_mem`,
    `Persistence.presentationCone_sup_mem`,
    `Persistence.Contour.presentationConePseudoEMetricSpace`,
    `Persistence.Contour.presentationConeEMetricSpace`,
    `Persistence.Contour.presentationConeTopology`,
    `Persistence.Contour.IsContinuous.continuous_id_presentationCone`,
    `Persistence.presentationConeMetricSpaceInf`,
    `Persistence.presentationConeMetricSpaceInf_toTopologicalSpace_eq`.
  - `\label{sadfhfggjh}` (compactness of $\mathcal{S}_{P, D}$): `Persistence.presentationConeIn`,
    `Persistence.isCompact_presentationConeIn`, `Persistence.isClosed_presentationConeIn`,
    `Persistence.isBounded_presentationConeIn`,
    `Persistence.isBounded_presentationConeIn_pairMetricSpaceInf`,
    `Persistence.isComplete_presentationConeIn`, `Persistence.totallyBounded_presentationConeIn`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2608_14915.Persistence

/-! ### Compactness in extended pseudometric spaces via separation quotients -/

section PseudoEMetricCompactness

variable {α : Type*} [PseudoEMetricSpace α]

/-- A subset of an extended pseudometric space is compact if and only if its image in the
separation quotient is compact. -/
theorem isCompact_iff_isCompact_separationQuotient (X : Set α) :
    IsCompact X ↔ IsCompact (SeparationQuotient.mk '' X) :=
  SeparationQuotient.isInducing_mk.isCompact_iff

/-- The image of a subset of an extended pseudometric space in the separation quotient is compact
if and only if it is sequentially compact. -/
theorem isCompact_separationQuotient_iff_isSeqCompact (X : Set α) :
    IsCompact (SeparationQuotient.mk '' X) ↔ IsSeqCompact (SeparationQuotient.mk '' X) :=
  isCompact_iff_isSeqCompact

/-- A subset `X` of an extended pseudometric space is compact if and only if its zero-distance
saturation `{y | ∃ x ∈ X, edist x y = 0}` is compact. -/
theorem isCompact_iff_isCompact_edist_zero_closure (X : Set α) :
    IsCompact X ↔ IsCompact {y : α | ∃ x ∈ X, edist x y = 0} := by
  have hpre : SeparationQuotient.mk ⁻¹' (SeparationQuotient.mk '' X) =
      {y : α | ∃ x ∈ X, edist x y = 0} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq,
      SeparationQuotient.mk_eq_mk, EMetric.inseparable_iff]
  rw [← hpre, SeparationQuotient.isInducing_mk.isCompact_preimage_iff
    (Set.image_subset_range SeparationQuotient.mk X),
    ← isCompact_iff_isCompact_separationQuotient]

end PseudoEMetricCompactness

/-! ### Tuple spaces `([0, ∞)^ℓ)^m` and Manhattan product metrics -/

/-- The `m`-fold parameter tuple space `([0, ∞)^ℓ)^m = Fin m → ParamPoset ℓ`, inheriting the
coordinatewise distributive lattice order and standard product topology. -/
abbrev ParamTuple (ℓ m : ℕ) : Type := Fin m → ParamPoset ℓ

namespace Contour

variable {ℓ m n : ℕ}

/-- Manhattan extension `d_N(v, w) = ∑ i, d_N(v i, w i)` of a contour symmetrized distance to
`ParamTuple ℓ m`. -/
noncomputable def tupleDist (c : Contour ℓ) (v w : ParamTuple ℓ m) : ℝ≥0∞ :=
  ∑ i : Fin m, c.symmDist (v i : ExtParamPoset ℓ) (w i : ExtParamPoset ℓ)

lemma tupleDist_def (c : Contour ℓ) (v w : ParamTuple ℓ m) :
    c.tupleDist v w =
      ∑ i : Fin m, c.symmDist (v i : ExtParamPoset ℓ) (w i : ExtParamPoset ℓ) := rfl

@[simp]
lemma tupleDist_self (c : Contour ℓ) (v : ParamTuple ℓ m) : c.tupleDist v v = 0 := by
  simp [tupleDist]

lemma tupleDist_comm (c : Contour ℓ) (v w : ParamTuple ℓ m) :
    c.tupleDist v w = c.tupleDist w v :=
  Finset.sum_congr rfl fun i _ ↦ c.symmDist_comm ↑(v i) ↑(w i)

/-- Triangle inequality for the Manhattan contour distance `tupleDist`. -/
theorem tupleDist_triangle (c : Contour ℓ) (u v w : ParamTuple ℓ m) :
    c.tupleDist u w ≤ c.tupleDist u v + c.tupleDist v w := by
  rw [tupleDist_def, tupleDist_def, tupleDist_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ c.symmDist_triangle ↑(u i) ↑(v i) ↑(w i)

lemma symmDist_le_tupleDist (c : Contour ℓ) (v w : ParamTuple ℓ m) (i : Fin m) :
    c.symmDist (v i : ExtParamPoset ℓ) (w i : ExtParamPoset ℓ) ≤ c.tupleDist v w :=
  Finset.single_le_sum (f := fun j : Fin m ↦ c.symmDist ↑(v j) ↑(w j))
    (fun _ _ ↦ bot_le) (Finset.mem_univ i)

/-- Extended pseudometric space structure on `ParamTuple ℓ m` induced by `c.tupleDist`. -/
@[instance_reducible]
noncomputable def tuplePseudoEMetricSpace (c : Contour ℓ) (m : ℕ) :
    PseudoEMetricSpace (ParamTuple ℓ m) where
  edist := c.tupleDist
  edist_self := c.tupleDist_self
  edist_comm := c.tupleDist_comm
  edist_triangle := c.tupleDist_triangle

lemma tuplePseudoEMetricSpace_edist (c : Contour ℓ) (v w : ParamTuple ℓ m) :
    @edist (ParamTuple ℓ m) (c.tuplePseudoEMetricSpace m).toEDist v w = c.tupleDist v w := rfl

/-- When `c` is unital, `c.tupleDist` defines an `EMetricSpace` on `ParamTuple ℓ m`. -/
@[instance_reducible]
noncomputable def tupleEMetricSpace {c : Contour ℓ} (hc : c.IsUnital) (m : ℕ) :
    EMetricSpace (ParamTuple ℓ m) where
  toPseudoEMetricSpace := c.tuplePseudoEMetricSpace m
  eq_of_edist_eq_zero {v w} h := by
    have hsum : ∑ i : Fin m, c.symmDist (v i : ExtParamPoset ℓ) (w i : ExtParamPoset ℓ) = 0 := h
    funext i
    have hi : c.symmDist (v i : ExtParamPoset ℓ) (w i : ExtParamPoset ℓ) = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
    exact WithTop.coe_inj.mp ((c.symmDist_eq_zero_iff_of_isUnital hc _ _).mp hi)

/-- Topology on `ParamTuple ℓ m` induced by `c.tuplePseudoEMetricSpace m`. -/
@[instance_reducible]
noncomputable def tupleTopology (c : Contour ℓ) (m : ℕ) : TopologicalSpace (ParamTuple ℓ m) :=
  (c.tuplePseudoEMetricSpace m).toUniformSpace.toTopologicalSpace

lemma tupleTopology_def (c : Contour ℓ) (m : ℕ) :
    c.tupleTopology m = (c.tuplePseudoEMetricSpace m).toUniformSpace.toTopologicalSpace := rfl

/-- The Manhattan `d_N`-topology on `ParamTuple ℓ m` coincides with the `m`-fold product of
`c.paramTopology`. -/
theorem tupleTopology_eq_pi (c : Contour ℓ) (m : ℕ) :
    c.tupleTopology m =
      @Pi.topologicalSpace (Fin m) (fun _ ↦ ParamPoset ℓ) (fun _ ↦ c.paramTopology) := by
  let τpi : TopologicalSpace (ParamTuple ℓ m) :=
    @Pi.topologicalSpace (Fin m) (fun _ ↦ ParamPoset ℓ) (fun _ ↦ c.paramTopology)
  refine le_antisymm ?_ ?_
  · rw [← continuous_id_iff_le]
    refine @continuous_pi _ _ _ (c.tupleTopology m) (fun _ ↦ c.paramTopology) id fun i ↦ ?_
    have hlip : @LipschitzWith (ParamTuple ℓ m) (ParamPoset ℓ)
        (c.tuplePseudoEMetricSpace m) c.paramPseudoEMetricSpace 1 (fun v ↦ v i) := by
      intro v w
      simpa only [ENNReal.coe_one, one_mul, tuplePseudoEMetricSpace_edist,
        paramPseudoEMetricSpace_edist] using c.symmDist_le_tupleDist v w i
    exact @LipschitzWith.continuous _ _ (c.tuplePseudoEMetricSpace m)
      c.paramPseudoEMetricSpace 1 (fun v ↦ v i) hlip
  · rw [TopologicalSpace.le_def]
    intro s hs
    rw [tupleTopology_def, @EMetric.isOpen_iff _ s (c.tuplePseudoEMetricSpace m)] at hs
    rw [@isOpen_iff_forall_mem_open _ τpi]
    intro v hv
    obtain ⟨ε, hε, hsub⟩ := hs v hv
    obtain ⟨t, ht0, htε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    let δ : ℝ≥0 := t / ((m : ℝ≥0) + 1)
    have hδ : 0 < δ := div_pos (ENNReal.coe_pos.mp ht0) (by positivity)
    refine ⟨⋂ i : Fin m, (fun w : ParamTuple ℓ m ↦ w i) ⁻¹' c.openBall (v i) (δ : ℝ≥0∞),
      ?_, ?_, ?_⟩
    · intro w hw
      refine hsub ?_
      change c.tupleDist w v < ε
      rw [c.tupleDist_comm]
      have hle : c.tupleDist v w ≤ ∑ _i : Fin m, (δ : ℝ≥0∞) :=
        Finset.sum_le_sum fun i _ ↦
          le_of_lt ((c.mem_openBall_iff (v i) (w i) (δ : ℝ≥0∞)).mp (Set.mem_iInter.mp hw i))
      have hmul : (m : ℝ≥0) * δ < t := calc
        (m : ℝ≥0) * δ < ((m : ℝ≥0) + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
        _ = t := mul_div_cancel₀ t (by positivity)
      calc c.tupleDist v w ≤ ((m : ℝ≥0) * δ : ℝ≥0) := by simpa using hle
        _ < (t : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr hmul
        _ < ε := htε
    · exact @isOpen_iInter_of_finite _ _ τpi _ _ fun i ↦
        @IsOpen.preimage _ _ τpi c.paramTopology (fun w : ParamTuple ℓ m ↦ w i)
          (@continuous_apply (Fin m) (fun _ ↦ ParamPoset ℓ) (fun _ ↦ c.paramTopology) i)
          _ (c.isOpen_openBall (v i) (δ : ℝ≥0∞))
    · simp [ENNReal.coe_pos.mpr hδ]

/-- If a contour `c` is continuous, then `id` from `ParamTuple ℓ m` with the standard topology to
`(ParamTuple ℓ m, c.tupleTopology m)` is continuous. -/
theorem IsContinuous.continuous_id_tuple {c : Contour ℓ} (hc : c.IsContinuous) (m : ℕ) :
    @Continuous (ParamTuple ℓ m) (ParamTuple ℓ m) inferInstance (c.tupleTopology m) id := by
  rw [tupleTopology_eq_pi]
  exact @continuous_pi _ _ _ inferInstance (fun _ ↦ c.paramTopology) id fun i ↦
    @Continuous.comp (ParamTuple ℓ m) (ParamPoset ℓ) (ParamPoset ℓ)
      inferInstance inferInstance c.paramTopology (fun v : ParamTuple ℓ m ↦ v i) id
      hc (continuous_apply i)

/-- Manhattan extension `d_N((v, w), (v', w')) = d_N(v, v') + d_N(w, w')` on
`ParamTuple ℓ m × ParamTuple ℓ n`. -/
noncomputable def pairTupleDist (c : Contour ℓ) (p q : ParamTuple ℓ m × ParamTuple ℓ n) : ℝ≥0∞ :=
  c.tupleDist p.1 q.1 + c.tupleDist p.2 q.2

lemma pairTupleDist_def (c : Contour ℓ) (p q : ParamTuple ℓ m × ParamTuple ℓ n) :
    c.pairTupleDist p q = c.tupleDist p.1 q.1 + c.tupleDist p.2 q.2 := rfl

@[simp]
lemma pairTupleDist_self (c : Contour ℓ) (p : ParamTuple ℓ m × ParamTuple ℓ n) :
    c.pairTupleDist p p = 0 := by
  simp [pairTupleDist]

lemma pairTupleDist_comm (c : Contour ℓ) (p q : ParamTuple ℓ m × ParamTuple ℓ n) :
    c.pairTupleDist p q = c.pairTupleDist q p := by
  rw [pairTupleDist_def, pairTupleDist_def, c.tupleDist_comm p.1 q.1, c.tupleDist_comm p.2 q.2]

/-- Triangle inequality for `pairTupleDist`. -/
theorem pairTupleDist_triangle (c : Contour ℓ) (p q r : ParamTuple ℓ m × ParamTuple ℓ n) :
    c.pairTupleDist p r ≤ c.pairTupleDist p q + c.pairTupleDist q r := by
  calc c.pairTupleDist p r = c.tupleDist p.1 r.1 + c.tupleDist p.2 r.2 := rfl
    _ ≤ (c.tupleDist p.1 q.1 + c.tupleDist q.1 r.1) +
        (c.tupleDist p.2 q.2 + c.tupleDist q.2 r.2) :=
      add_le_add (c.tupleDist_triangle p.1 q.1 r.1) (c.tupleDist_triangle p.2 q.2 r.2)
    _ = c.pairTupleDist p q + c.pairTupleDist q r := by
      simp only [pairTupleDist_def]; ac_rfl

/-- Extended pseudometric space structure on `ParamTuple ℓ m × ParamTuple ℓ n` induced by
`c.pairTupleDist`. -/
@[instance_reducible]
noncomputable def pairTuplePseudoEMetricSpace (c : Contour ℓ) (m n : ℕ) :
    PseudoEMetricSpace (ParamTuple ℓ m × ParamTuple ℓ n) where
  edist := c.pairTupleDist
  edist_self := c.pairTupleDist_self
  edist_comm := c.pairTupleDist_comm
  edist_triangle := c.pairTupleDist_triangle

lemma pairTuplePseudoEMetricSpace_edist (c : Contour ℓ) (p q : ParamTuple ℓ m × ParamTuple ℓ n) :
    @edist (ParamTuple ℓ m × ParamTuple ℓ n) (c.pairTuplePseudoEMetricSpace m n).toEDist p q =
      c.pairTupleDist p q := rfl

/-- When `c` is unital, `c.pairTupleDist` defines an `EMetricSpace` on
`ParamTuple ℓ m × ParamTuple ℓ n`. -/
@[instance_reducible]
noncomputable def pairTupleEMetricSpace {c : Contour ℓ} (hc : c.IsUnital) (m n : ℕ) :
    EMetricSpace (ParamTuple ℓ m × ParamTuple ℓ n) where
  toPseudoEMetricSpace := c.pairTuplePseudoEMetricSpace m n
  eq_of_edist_eq_zero {p q} h := by
    have hsum : c.tupleDist p.1 q.1 + c.tupleDist p.2 q.2 = 0 := h
    obtain ⟨h1, h2⟩ := add_eq_zero.mp hsum
    exact Prod.ext
      ((c.tupleEMetricSpace hc m).eq_of_edist_eq_zero h1)
      ((c.tupleEMetricSpace hc n).eq_of_edist_eq_zero h2)

/-- Topology on `ParamTuple ℓ m × ParamTuple ℓ n` induced by
`c.pairTuplePseudoEMetricSpace m n`. -/
@[instance_reducible]
noncomputable def pairTupleTopology (c : Contour ℓ) (m n : ℕ) :
    TopologicalSpace (ParamTuple ℓ m × ParamTuple ℓ n) :=
  (c.pairTuplePseudoEMetricSpace m n).toUniformSpace.toTopologicalSpace

lemma pairTupleTopology_def (c : Contour ℓ) (m n : ℕ) :
    c.pairTupleTopology m n =
      (c.pairTuplePseudoEMetricSpace m n).toUniformSpace.toTopologicalSpace := rfl

/-- The Manhattan `d_N`-topology on `ParamTuple ℓ m × ParamTuple ℓ n` coincides with the product
of `c.tupleTopology m` and `c.tupleTopology n`. -/
theorem pairTupleTopology_eq_prod (c : Contour ℓ) (m n : ℕ) :
    c.pairTupleTopology m n =
      @instTopologicalSpaceProd _ _ (c.tupleTopology m) (c.tupleTopology n) := by
  let τprod : TopologicalSpace (ParamTuple ℓ m × ParamTuple ℓ n) :=
    @instTopologicalSpaceProd _ _ (c.tupleTopology m) (c.tupleTopology n)
  refine le_antisymm ?_ ?_
  · rw [← continuous_id_iff_le]
    have hfst : @LipschitzWith (ParamTuple ℓ m × ParamTuple ℓ n) (ParamTuple ℓ m)
        (c.pairTuplePseudoEMetricSpace m n) (c.tuplePseudoEMetricSpace m) 1 Prod.fst := by
      intro p q
      simpa only [ENNReal.coe_one, one_mul, pairTuplePseudoEMetricSpace_edist,
        tuplePseudoEMetricSpace_edist, pairTupleDist_def] using le_self_add
    have hsnd : @LipschitzWith (ParamTuple ℓ m × ParamTuple ℓ n) (ParamTuple ℓ n)
        (c.pairTuplePseudoEMetricSpace m n) (c.tuplePseudoEMetricSpace n) 1 Prod.snd := by
      intro p q
      simpa only [ENNReal.coe_one, one_mul, pairTuplePseudoEMetricSpace_edist,
        tuplePseudoEMetricSpace_edist, pairTupleDist_def] using le_add_self
    exact @Continuous.prodMk (ParamTuple ℓ m) (ParamTuple ℓ n) (ParamTuple ℓ m × ParamTuple ℓ n)
      (c.tupleTopology m) (c.tupleTopology n) (c.pairTupleTopology m n) Prod.fst Prod.snd
      (@LipschitzWith.continuous _ _ (c.pairTuplePseudoEMetricSpace m n)
        (c.tuplePseudoEMetricSpace m) 1 Prod.fst hfst)
      (@LipschitzWith.continuous _ _ (c.pairTuplePseudoEMetricSpace m n)
        (c.tuplePseudoEMetricSpace n) 1 Prod.snd hsnd)
  · rw [TopologicalSpace.le_def]
    intro s hs
    rw [pairTupleTopology_def, @EMetric.isOpen_iff _ s (c.pairTuplePseudoEMetricSpace m n)] at hs
    rw [@isOpen_iff_forall_mem_open _ τprod]
    intro p hp
    obtain ⟨ε, hε, hsub⟩ := hs p hp
    obtain ⟨t, ht0, htε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    let δ : ℝ≥0 := t / 2
    have hδ : 0 < δ := half_pos (ENNReal.coe_pos.mp ht0)
    let U₁ : Set (ParamTuple ℓ m) :=
      @Metric.eball (ParamTuple ℓ m) (c.tuplePseudoEMetricSpace m).toEDist p.1 (δ : ℝ≥0∞)
    let U₂ : Set (ParamTuple ℓ n) :=
      @Metric.eball (ParamTuple ℓ n) (c.tuplePseudoEMetricSpace n).toEDist p.2 (δ : ℝ≥0∞)
    refine ⟨U₁ ×ˢ U₂, ?_, ?_, ?_⟩
    · rintro q ⟨hq1, hq2⟩
      refine hsub ?_
      change c.tupleDist q.1 p.1 + c.tupleDist q.2 p.2 < ε
      calc c.tupleDist q.1 p.1 + c.tupleDist q.2 p.2
          ≤ (δ : ℝ≥0∞) + (δ : ℝ≥0∞) := add_le_add (le_of_lt hq1) (le_of_lt hq2)
        _ = (t : ℝ≥0∞) := by rw [← ENNReal.coe_add, add_halves]
        _ < ε := htε
    · exact @IsOpen.prod _ _ (c.tupleTopology m) (c.tupleTopology n) U₁ U₂
        (@Metric.isOpen_eball (ParamTuple ℓ m) p.1 (c.tuplePseudoEMetricSpace m) (δ : ℝ≥0∞))
        (@Metric.isOpen_eball (ParamTuple ℓ n) p.2 (c.tuplePseudoEMetricSpace n) (δ : ℝ≥0∞))
    · exact ⟨by simpa [U₁, tuplePseudoEMetricSpace_edist] using ENNReal.coe_pos.mpr hδ,
        by simpa [U₂, tuplePseudoEMetricSpace_edist] using ENNReal.coe_pos.mpr hδ⟩

/-- If a contour `c` is continuous, then `id` from `ParamTuple ℓ m × ParamTuple ℓ n` with the
standard topology to `(ParamTuple ℓ m × ParamTuple ℓ n, c.pairTupleTopology m n)` is continuous. -/
theorem IsContinuous.continuous_id_pairTuple {c : Contour ℓ} (hc : c.IsContinuous) (m n : ℕ) :
    @Continuous (ParamTuple ℓ m × ParamTuple ℓ n) (ParamTuple ℓ m × ParamTuple ℓ n)
      inferInstance (c.pairTupleTopology m n) id := by
  rw [pairTupleTopology_eq_prod]
  exact @Continuous.prodMk (ParamTuple ℓ m) (ParamTuple ℓ n) (ParamTuple ℓ m × ParamTuple ℓ n)
    (c.tupleTopology m) (c.tupleTopology n) inferInstance Prod.fst Prod.snd
    (@Continuous.comp (ParamTuple ℓ m × ParamTuple ℓ n) (ParamTuple ℓ m) (ParamTuple ℓ m)
      inferInstance inferInstance (c.tupleTopology m) Prod.fst id
      (hc.continuous_id_tuple m) continuous_fst)
    (@Continuous.comp (ParamTuple ℓ m × ParamTuple ℓ n) (ParamTuple ℓ n) (ParamTuple ℓ n)
      inferInstance inferInstance (c.tupleTopology n) Prod.snd id
      (hc.continuous_id_tuple n) continuous_snd)

end Contour

namespace ParamTuple

variable {ℓ m n : ℕ}

/-- Manhattan extension `d_∞(v, w) = ∑ i, d_∞(v i, w i)` of the supremum distance on `[0, ∞)^ℓ`
to `ParamTuple ℓ m`. -/
noncomputable def distInf (v w : ParamTuple ℓ m) : ℝ :=
  ∑ i : Fin m, ParamPoset.distInf (v i) (w i)

lemma distInf_def (v w : ParamTuple ℓ m) :
    distInf v w = ∑ i : Fin m, ParamPoset.distInf (v i) (w i) := rfl

lemma distInf_eq_piLp_dist (v w : ParamTuple ℓ m) :
    distInf v w = dist (WithLp.toLp 1 v) (WithLp.toLp 1 w) := by
  have hp : 0 < (1 : ℝ≥0∞).toReal := by simp
  rw [PiLp.dist_eq_sum hp]
  simp [distInf, ParamPoset.distInf_def]

/-- Metric space structure on `ParamTuple ℓ m` given by the Manhattan `d_∞` distance, whose
uniformity and topology coincide definitionally with the standard product structures. -/
@[instance_reducible]
noncomputable def metricSpaceInf (ℓ m : ℕ) : MetricSpace (ParamTuple ℓ m) :=
  (PiLp.uniformEquiv 1 (fun _ : Fin m ↦ ParamPoset ℓ)).symm.isUniformEmbedding.comapMetricSpace
    (WithLp.toLp 1)

lemma metricSpaceInf_dist (v w : ParamTuple ℓ m) :
    @dist (ParamTuple ℓ m) (metricSpaceInf ℓ m).toDist v w = distInf v w :=
  (distInf_eq_piLp_dist v w).symm

lemma metricSpaceInf_toUniformSpace_eq (ℓ m : ℕ) :
    (metricSpaceInf ℓ m).toUniformSpace = (inferInstance : UniformSpace (ParamTuple ℓ m)) := rfl

/-- The topology induced by `ParamTuple.metricSpaceInf ℓ m` coincides with the standard product
topology on `ParamTuple ℓ m`. -/
theorem metricSpaceInf_toTopologicalSpace_eq (ℓ m : ℕ) :
    (metricSpaceInf ℓ m).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ParamTuple ℓ m)) := rfl

/-- Manhattan `d_∞` distance on `ParamTuple ℓ m × ParamTuple ℓ n`. -/
noncomputable def pairDistInf (p q : ParamTuple ℓ m × ParamTuple ℓ n) : ℝ :=
  distInf p.1 q.1 + distInf p.2 q.2

lemma pairDistInf_def (p q : ParamTuple ℓ m × ParamTuple ℓ n) :
    pairDistInf p q = distInf p.1 q.1 + distInf p.2 q.2 := rfl

lemma pairDistInf_eq_piLp_dist (p q : ParamTuple ℓ m × ParamTuple ℓ n) :
    pairDistInf p q =
      dist (WithLp.toLp 1 (Sum.elim p.1 p.2)) (WithLp.toLp 1 (Sum.elim q.1 q.2)) := by
  have hp : 0 < (1 : ℝ≥0∞).toReal := by simp
  rw [PiLp.dist_eq_sum hp]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr]
  simp [pairDistInf, distInf, ParamPoset.distInf_def]

/-- Metric space structure on `ParamTuple ℓ m × ParamTuple ℓ n` given by the Manhattan `d_∞`
distance `pairDistInf`, whose uniformity and topology coincide definitionally with the standard
product structures. -/
@[instance_reducible]
noncomputable def pairMetricSpaceInf (ℓ m n : ℕ) :
    MetricSpace (ParamTuple ℓ m × ParamTuple ℓ n) :=
  IsUniformEmbedding.comapMetricSpace
    (fun p : ParamTuple ℓ m × ParamTuple ℓ n ↦
      (WithLp.toLp 1 (Sum.elim p.1 p.2) : PiLp 1 (fun _ : Fin m ⊕ Fin n ↦ ParamPoset ℓ)))
    (by
      let e₁ : (ParamTuple ℓ m × ParamTuple ℓ n) ≃ᵤ (Fin m ⊕ Fin n → ParamPoset ℓ) :=
        { toFun := fun p ↦ Sum.elim p.1 p.2
          invFun := fun f ↦ (fun j ↦ f (Sum.inl j), fun i ↦ f (Sum.inr i))
          left_inv := fun p ↦ by ext <;> rfl
          right_inv := fun f ↦ by ext s; cases s <;> rfl
          uniformContinuous_toFun := uniformContinuous_pi.mpr fun s ↦ by
            cases s with
            | inl j => exact (Pi.uniformContinuous_proj _ j).comp uniformContinuous_fst
            | inr i => exact (Pi.uniformContinuous_proj _ i).comp uniformContinuous_snd
          uniformContinuous_invFun :=
            (uniformContinuous_pi.mpr fun j ↦ Pi.uniformContinuous_proj _ (Sum.inl j)).prodMk
              (uniformContinuous_pi.mpr fun i ↦ Pi.uniformContinuous_proj _ (Sum.inr i)) }
      exact (e₁.trans
        (PiLp.uniformEquiv 1 (fun _ : Fin m ⊕ Fin n ↦ ParamPoset ℓ)).symm).isUniformEmbedding)

lemma pairMetricSpaceInf_dist (p q : ParamTuple ℓ m × ParamTuple ℓ n) :
    @dist (ParamTuple ℓ m × ParamTuple ℓ n) (pairMetricSpaceInf ℓ m n).toDist p q =
      pairDistInf p q :=
  (pairDistInf_eq_piLp_dist p q).symm

lemma pairMetricSpaceInf_toUniformSpace_eq (ℓ m n : ℕ) :
    (pairMetricSpaceInf ℓ m n).toUniformSpace =
      (inferInstance : UniformSpace (ParamTuple ℓ m × ParamTuple ℓ n)) := rfl

/-- The topology induced by `ParamTuple.pairMetricSpaceInf ℓ m n` coincides with the standard
product topology on `ParamTuple ℓ m × ParamTuple ℓ n`. -/
theorem pairMetricSpaceInf_toTopologicalSpace_eq (ℓ m n : ℕ) :
    (pairMetricSpaceInf ℓ m n).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ParamTuple ℓ m × ParamTuple ℓ n)) := rfl

end ParamTuple

/-! ### Presentation cones `S_P` and compact slices `S_{P, D}` -/

section PresentationCone

universe u

variable {K : Type u} [Zero K] {ℓ m n : ℕ}

/-- The presentation cone `S_P ⊆ ([0, ∞)^ℓ)^m × ([0, ∞)^ℓ)^n` associated with an `n × m` matrix
`P`: pairs `(v, w)` such that `w i ≤ v j` whenever `P i j ≠ 0`. -/
def presentationCone (ℓ : ℕ) (P : Matrix (Fin n) (Fin m) K) :
    Set (ParamTuple ℓ m × ParamTuple ℓ n) :=
  {p | ∀ i j, P i j ≠ 0 → p.2 i ≤ p.1 j}

lemma presentationCone_def (ℓ : ℕ) (P : Matrix (Fin n) (Fin m) K) :
    presentationCone ℓ P = {p | ∀ i j, P i j ≠ 0 → p.2 i ≤ p.1 j} := rfl

@[simp]
lemma mem_presentationCone_iff (ℓ : ℕ) (P : Matrix (Fin n) (Fin m) K)
    (p : ParamTuple ℓ m × ParamTuple ℓ n) :
    p ∈ presentationCone ℓ P ↔ ∀ i j, P i j ≠ 0 → p.2 i ≤ p.1 j := Iff.rfl

/-- For the zero matrix, the presentation cone is the whole space. -/
@[simp]
theorem presentationCone_zero (ℓ : ℕ) :
    presentationCone ℓ (0 : Matrix (Fin n) (Fin m) K) = Set.univ := by
  ext p; simp

/-- The presentation cone `S_P` is closed under scaling by `a : ℝ≥0`. -/
theorem presentationCone_smul_mem {P : Matrix (Fin n) (Fin m) K}
    {p : ParamTuple ℓ m × ParamTuple ℓ n} (hp : p ∈ presentationCone ℓ P) (a : ℝ≥0) :
    a • p ∈ presentationCone ℓ P :=
  fun i j hP k ↦ mul_le_mul_of_nonneg_left (hp i j hP k) bot_le

/-- The presentation cone `S_P` is closed under addition. -/
theorem presentationCone_add_mem {P : Matrix (Fin n) (Fin m) K}
    {p q : ParamTuple ℓ m × ParamTuple ℓ n} (hp : p ∈ presentationCone ℓ P)
    (hq : q ∈ presentationCone ℓ P) :
    p + q ∈ presentationCone ℓ P :=
  fun i j hP k ↦ add_le_add (hp i j hP k) (hq i j hP k)

/-- The presentation cone `S_P` is closed under non-negative linear (and in particular convex)
combinations `a • p + b • q` with `a, b : ℝ≥0`. -/
theorem presentationCone_convex_comb_mem {P : Matrix (Fin n) (Fin m) K}
    {p q : ParamTuple ℓ m × ParamTuple ℓ n} (hp : p ∈ presentationCone ℓ P)
    (hq : q ∈ presentationCone ℓ P) (a b : ℝ≥0) :
    a • p + b • q ∈ presentationCone ℓ P :=
  presentationCone_add_mem (presentationCone_smul_mem hp a) (presentationCone_smul_mem hq b)

/-- The presentation cone `S_P` is closed in the standard product topology. -/
theorem isClosed_presentationCone (ℓ : ℕ) (P : Matrix (Fin n) (Fin m) K) :
    IsClosed (presentationCone ℓ P) := by
  have heq : presentationCone ℓ P =
      ⋂ (i : Fin n) (j : Fin m) (_ : P i j ≠ 0) (k : Fin ℓ),
        {p : ParamTuple ℓ m × ParamTuple ℓ n | p.2 i k ≤ p.1 j k} := by
    ext p
    simp only [mem_presentationCone_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun k ↦ isClosed_le ?_ ?_
  · exact (continuous_apply k).comp ((continuous_apply i).comp continuous_snd)
  · exact (continuous_apply k).comp ((continuous_apply j).comp continuous_fst)

/-- Exact characterization of the interior of `presentationCone ℓ P` in the standard product
topology: pairs `(v, w)` satisfying strict coordinatewise inequalities `w i k < v j k` whenever
`P i j ≠ 0`. -/
theorem interior_presentationCone (ℓ : ℕ) (P : Matrix (Fin n) (Fin m) K) :
    interior (presentationCone ℓ P) =
      {p : ParamTuple ℓ m × ParamTuple ℓ n | ∀ i j, P i j ≠ 0 → ∀ k, p.2 i k < p.1 j k} := by
  let U : Set (ParamTuple ℓ m × ParamTuple ℓ n) :=
    {p | ∀ i j, P i j ≠ 0 → ∀ k, p.2 i k < p.1 j k}
  have hU_open : IsOpen U := by
    have heq : U =
        ⋂ (i : Fin n) (j : Fin m) (_ : P i j ≠ 0) (k : Fin ℓ),
          {p : ParamTuple ℓ m × ParamTuple ℓ n | p.2 i k < p.1 j k} := by
      ext p
      simp only [U, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [heq]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun k ↦ isOpen_lt ?_ ?_
    · exact (continuous_apply k).comp ((continuous_apply i).comp continuous_snd)
    · exact (continuous_apply k).comp ((continuous_apply j).comp continuous_fst)
  have hU_sub : U ⊆ presentationCone ℓ P := fun p hp i j hP k ↦ (hp i j hP k).le
  refine le_antisymm ?_ (interior_maximal hU_sub hU_open)
  intro p hp i j hP k
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let δ : ℝ≥0 := ⟨ε / 2, by positivity⟩
  have hδ_pos : 0 < δ := NNReal.coe_pos.mp (half_pos hε)
  let w' : ParamTuple ℓ n :=
    Function.update p.2 i (Function.update (p.2 i) k (p.2 i k + δ))
  have hq_ball : (p.1, w') ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa using hε, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro i'
    by_cases hi : i' = i
    · subst hi
      rw [dist_pi_lt_iff hε]
      intro k'
      by_cases hk : k' = k
      · subst hk
        simp only [w', Function.update_self, NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left]
        rw [abs_of_nonneg δ.coe_nonneg]
        exact half_lt_self hε
      · simp [w', hk, hε]
    · simp [w', hi, hε]
  have hq_mem : (p.1, w') ∈ presentationCone ℓ P := interior_subset (hball hq_ball)
  have hle : p.2 i k + δ ≤ p.1 j k := by
    simpa [w'] using hq_mem i j hP k
  exact lt_of_lt_of_le (lt_add_of_pos_right (p.2 i k) hδ_pos) hle

/-- Explicit interior witness: if every coordinate of `v` strictly dominates every coordinate of
`w`, then `(v, w)` lies in `interior (presentationCone ℓ P)`. -/
theorem mem_interior_presentationCone_of_forall_lt (ℓ : ℕ) (P : Matrix (Fin n) (Fin m) K)
    {v : ParamTuple ℓ m} {w : ParamTuple ℓ n} (h : ∀ j k i s, w i s < v j k) :
    (v, w) ∈ interior (presentationCone ℓ P) := by
  rw [interior_presentationCone]
  exact fun i j _ k ↦ h j k i k

/-- The interior of `presentationCone ℓ P` in the standard product topology is always nonempty. -/
theorem interior_presentationCone_nonempty (ℓ : ℕ) (P : Matrix (Fin n) (Fin m) K) :
    (interior (presentationCone ℓ P)).Nonempty :=
  ⟨(fun _ ↦ ParamPoset.diag ℓ 1, fun _ ↦ 0),
    mem_interior_presentationCone_of_forall_lt ℓ P fun _ _ _ _ ↦ zero_lt_one⟩

/-- The presentation cone `S_P` is closed under coordinatewise meets `⊓`. -/
theorem presentationCone_inf_mem {P : Matrix (Fin n) (Fin m) K}
    {p q : ParamTuple ℓ m × ParamTuple ℓ n} (hp : p ∈ presentationCone ℓ P)
    (hq : q ∈ presentationCone ℓ P) :
    p ⊓ q ∈ presentationCone ℓ P :=
  fun i j hP ↦ inf_le_inf (hp i j hP) (hq i j hP)

/-- The presentation cone `S_P` is closed under coordinatewise joins `⊔`. -/
theorem presentationCone_sup_mem {P : Matrix (Fin n) (Fin m) K}
    {p q : ParamTuple ℓ m × ParamTuple ℓ n} (hp : p ∈ presentationCone ℓ P)
    (hq : q ∈ presentationCone ℓ P) :
    p ⊔ q ∈ presentationCone ℓ P :=
  fun i j hP ↦ sup_le_sup (hp i j hP) (hq i j hP)

/-- Restricted Manhattan `d_∞` metric space on `↥(presentationCone ℓ P)`, whose uniformity and
topology coincide definitionally with the subspace structures from the standard product space. -/
@[instance_reducible]
noncomputable def presentationConeMetricSpaceInf (ℓ : ℕ) (P : Matrix (Fin n) (Fin m) K) :
    MetricSpace ↥(presentationCone ℓ P) :=
  MetricSpace.induced Subtype.val Subtype.coe_injective (ParamTuple.pairMetricSpaceInf ℓ m n)

lemma presentationConeMetricSpaceInf_dist (ℓ : ℕ) (P : Matrix (Fin n) (Fin m) K)
    (p q : ↥(presentationCone ℓ P)) :
    @dist ↥(presentationCone ℓ P) (presentationConeMetricSpaceInf ℓ P).toDist p q =
      ParamTuple.pairDistInf p.1 q.1 :=
  ParamTuple.pairMetricSpaceInf_dist p.1 q.1

lemma presentationConeMetricSpaceInf_toUniformSpace_eq (ℓ : ℕ) (P : Matrix (Fin n) (Fin m) K) :
    (presentationConeMetricSpaceInf ℓ P).toUniformSpace =
      (inferInstance : UniformSpace ↥(presentationCone ℓ P)) := rfl

/-- The topology induced by `presentationConeMetricSpaceInf ℓ P` coincides with the standard
subspace topology on `↥(presentationCone ℓ P)`. -/
theorem presentationConeMetricSpaceInf_toTopologicalSpace_eq (ℓ : ℕ)
    (P : Matrix (Fin n) (Fin m) K) :
    (presentationConeMetricSpaceInf ℓ P).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace ↥(presentationCone ℓ P)) := rfl

namespace Contour

/-- Restricted extended pseudometric space structure on `↥(presentationCone ℓ P)` induced by
`c.pairTupleDist`. -/
@[instance_reducible]
noncomputable def presentationConePseudoEMetricSpace (c : Contour ℓ)
    (P : Matrix (Fin n) (Fin m) K) : PseudoEMetricSpace ↥(presentationCone ℓ P) :=
  PseudoEMetricSpace.induced Subtype.val (c.pairTuplePseudoEMetricSpace m n)

lemma presentationConePseudoEMetricSpace_edist (c : Contour ℓ) (P : Matrix (Fin n) (Fin m) K)
    (p q : ↥(presentationCone ℓ P)) :
    @edist ↥(presentationCone ℓ P) (c.presentationConePseudoEMetricSpace P).toEDist p q =
      c.pairTupleDist p.1 q.1 := rfl

/-- When `c` is unital, `c.pairTupleDist` restricts to an `EMetricSpace` on
`↥(presentationCone ℓ P)`. -/
@[instance_reducible]
noncomputable def presentationConeEMetricSpace {c : Contour ℓ} (hc : c.IsUnital)
    (P : Matrix (Fin n) (Fin m) K) : EMetricSpace ↥(presentationCone ℓ P) :=
  EMetricSpace.induced Subtype.val Subtype.coe_injective (c.pairTupleEMetricSpace hc m n)

/-- Topology on `↥(presentationCone ℓ P)` induced by `c.presentationConePseudoEMetricSpace P`. -/
@[instance_reducible]
noncomputable def presentationConeTopology (c : Contour ℓ) (P : Matrix (Fin n) (Fin m) K) :
    TopologicalSpace ↥(presentationCone ℓ P) :=
  (c.presentationConePseudoEMetricSpace P).toUniformSpace.toTopologicalSpace

lemma presentationConeTopology_def (c : Contour ℓ) (P : Matrix (Fin n) (Fin m) K) :
    c.presentationConeTopology P =
      (c.presentationConePseudoEMetricSpace P).toUniformSpace.toTopologicalSpace := rfl

/-- If a contour `c` is continuous, then `id` from `↥(presentationCone ℓ P)` with the standard
subspace topology to `(↥(presentationCone ℓ P), c.presentationConeTopology P)` is continuous. -/
theorem IsContinuous.continuous_id_presentationCone {c : Contour ℓ} (hc : c.IsContinuous)
    (P : Matrix (Fin n) (Fin m) K) :
    @Continuous ↥(presentationCone ℓ P) ↥(presentationCone ℓ P)
      inferInstance (c.presentationConeTopology P) id := by
  change @Continuous ↥(presentationCone ℓ P) ↥(presentationCone ℓ P)
    inferInstance (TopologicalSpace.induced Subtype.val (c.pairTupleTopology m n)) id
  exact continuous_induced_rng.mpr <|
    @Continuous.comp ↥(presentationCone ℓ P) (ParamTuple ℓ m × ParamTuple ℓ n)
      (ParamTuple ℓ m × ParamTuple ℓ n) inferInstance inferInstance (c.pairTupleTopology m n)
      Subtype.val id (hc.continuous_id_pairTuple m n) continuous_subtype_val

end Contour

/-! ### Compact slices `S_{P, D}` -/

/-- The slice `S_{P, D} = {(v, w) ∈ S_P | ∀ j, v j ∈ D ∧ ∀ i, w i ∈ D}` of a presentation cone
whose tuple entries all lie in `D ⊆ [0, ∞)^ℓ`. -/
def presentationConeIn (D : Set (ParamPoset ℓ)) (P : Matrix (Fin n) (Fin m) K) :
    Set (ParamTuple ℓ m × ParamTuple ℓ n) :=
  {p ∈ presentationCone ℓ P | (∀ j, p.1 j ∈ D) ∧ (∀ i, p.2 i ∈ D)}

lemma presentationConeIn_def (D : Set (ParamPoset ℓ)) (P : Matrix (Fin n) (Fin m) K) :
    presentationConeIn D P =
      {p ∈ presentationCone ℓ P | (∀ j, p.1 j ∈ D) ∧ (∀ i, p.2 i ∈ D)} := rfl

@[simp]
lemma mem_presentationConeIn_iff (D : Set (ParamPoset ℓ)) (P : Matrix (Fin n) (Fin m) K)
    (p : ParamTuple ℓ m × ParamTuple ℓ n) :
    p ∈ presentationConeIn D P ↔
      p ∈ presentationCone ℓ P ∧ (∀ j, p.1 j ∈ D) ∧ (∀ i, p.2 i ∈ D) := Iff.rfl

lemma presentationConeIn_subset_presentationCone (D : Set (ParamPoset ℓ))
    (P : Matrix (Fin n) (Fin m) K) :
    presentationConeIn D P ⊆ presentationCone ℓ P :=
  fun _ hp ↦ hp.1

lemma presentationConeIn_eq_inter (D : Set (ParamPoset ℓ)) (P : Matrix (Fin n) (Fin m) K) :
    presentationConeIn D P =
      presentationCone ℓ P ∩
        ((Set.univ.pi fun _ : Fin m ↦ D) ×ˢ (Set.univ.pi fun _ : Fin n ↦ D)) := by
  ext p; simp [presentationConeIn]

/-- If `D ⊆ [0, ∞)^ℓ` is compact in the standard topology, then `presentationConeIn D P` is
compact. -/
theorem isCompact_presentationConeIn {D : Set (ParamPoset ℓ)} (hD : IsCompact D)
    (P : Matrix (Fin n) (Fin m) K) : IsCompact (presentationConeIn D P) := by
  rw [presentationConeIn_eq_inter]
  exact ((isCompact_univ_pi fun _ : Fin m ↦ hD).prod
    (isCompact_univ_pi fun _ : Fin n ↦ hD)).inter_left (isClosed_presentationCone ℓ P)

/-- If `D ⊆ [0, ∞)^ℓ` is compact in the standard topology, then `presentationConeIn D P` is
closed. -/
theorem isClosed_presentationConeIn {D : Set (ParamPoset ℓ)} (hD : IsCompact D)
    (P : Matrix (Fin n) (Fin m) K) : IsClosed (presentationConeIn D P) :=
  (isCompact_presentationConeIn hD P).isClosed

/-- If `D ⊆ [0, ∞)^ℓ` is compact in the standard topology, then `presentationConeIn D P` is
bounded in the standard product metric. -/
theorem isBounded_presentationConeIn {D : Set (ParamPoset ℓ)} (hD : IsCompact D)
    (P : Matrix (Fin n) (Fin m) K) : Bornology.IsBounded (presentationConeIn D P) :=
  (isCompact_presentationConeIn hD P).isBounded

/-- If `D ⊆ [0, ∞)^ℓ` is compact in the standard topology, then `presentationConeIn D P` is
bounded in the Manhattan `d_∞` metric `ParamTuple.pairMetricSpaceInf ℓ m n`. -/
theorem isBounded_presentationConeIn_pairMetricSpaceInf {D : Set (ParamPoset ℓ)} (hD : IsCompact D)
    (P : Matrix (Fin n) (Fin m) K) :
    @Bornology.IsBounded (ParamTuple ℓ m × ParamTuple ℓ n)
      (ParamTuple.pairMetricSpaceInf ℓ m n).toBornology (presentationConeIn D P) :=
  @IsCompact.isBounded _ (ParamTuple.pairMetricSpaceInf ℓ m n).toPseudoMetricSpace _
    (isCompact_presentationConeIn hD P)

/-- If `D ⊆ [0, ∞)^ℓ` is compact in the standard topology, then `presentationConeIn D P` is
complete. -/
theorem isComplete_presentationConeIn {D : Set (ParamPoset ℓ)} (hD : IsCompact D)
    (P : Matrix (Fin n) (Fin m) K) : IsComplete (presentationConeIn D P) :=
  (isCompact_presentationConeIn hD P).isComplete

/-- If `D ⊆ [0, ∞)^ℓ` is compact in the standard topology, then `presentationConeIn D P` is
totally bounded. -/
theorem totallyBounded_presentationConeIn {D : Set (ParamPoset ℓ)} (hD : IsCompact D)
    (P : Matrix (Fin n) (Fin m) K) : TotallyBounded (presentationConeIn D P) :=
  (isCompact_presentationConeIn hD P).totallyBounded

end PresentationCone

end Papers.arxiv_2608_14915.Persistence
