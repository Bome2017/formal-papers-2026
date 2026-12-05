module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykhailo Koreshkov, Maryna Nesterenko,
   "Interactive Torus Parametrization of the One-Dimensional Fibonacci Quasicrystal",
   arXiv:2609.33863, https://arxiv.org/abs/2609.33863. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33863.TorusParametrization

/-!
# Fibonacci Torus Parametrization, Fundamental Cell, and Singular Fiber

This module instantiates the torus parametrization on the 1D Fibonacci quasicrystal and proves
the concrete geometric results of Sections 3–4 of Koreshkov and Nesterenko (`arXiv:2609.33863`):

- **Integer lattice local hull (`main.tex` lines 316–319)**: `intGridTorusHomeomorph` proves
  `ℝ^d / ℤ^d ≃ₜ localHull (intGridDelone d)`.
- **Fundamental cell identification (`main.tex` lines 334–335, 374–393)**:
  `fibFundamentalCellEquiv` identifies `[0, 1)^2` with `CapTorus fibCutAndProject` via
  coordinate reduction modulo `1`.
- **Fibonacci torus parametrization (`main.tex` lines 346–356, 395–401)**:
  `fibTorusParam` specializes `torusParam` to `fibCutAndProject` and `fibWindow1D`, inheriting
  continuity, surjectivity, Haar-almost-everywhere injectivity, and translation equivariance.
- **Singular fiber at `(1/2, 1/2)` (`main.tex` lines 359–362, 450–464)**:
  `fib_half_half_singular_fiber` constructs two distinct configurations `Λ₁ ≠ Λ₂` in
  `localHull fibBaseDelone` that both project to the singular torus point `(1/2, 1/2)_L`
  (corresponding to including vs. excluding boundary lattice points of the acceptance strip).
-/

open MeasureTheory Set TopologicalSpace
open scoped Pointwise Topology ENNReal

namespace Papers.arxiv_2609_33863

@[expose] public section

/-! ### 1. Integer Lattice Local Hull Homeomorphism `ℝ^d / ℤ^d ≃ₜ X(ℤ^d)` (`main.tex` 316–319) -/

section IntegerLatticeHull

variable (d : ℕ)

/-- The integer grid `ℤ^d` as an additive subgroup of `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def intGridAddSubgroup : AddSubgroup (EuclideanSpace ℝ (Fin d)) where
  carrier := intGridSet d
  zero_mem' := ⟨0, by ext i; simp⟩
  add_mem' := by
    rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
    refine ⟨k₁ + k₂, ?_⟩
    ext i; simp [Int.cast_add]
  neg_mem' := by
    rintro _ ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    ext i; simp [Int.cast_neg]

/-- The `d`-torus `ℝ^d / ℤ^d`. -/
abbrev intGridTorus : Type :=
  EuclideanSpace ℝ (Fin d) ⧸ intGridAddSubgroup d

theorem vadd_intGridSet_eq_iff (s t : EuclideanSpace ℝ (Fin d)) :
    s +ᵥ intGridSet d = t +ᵥ intGridSet d ↔ -s + t ∈ intGridAddSubgroup d := by
  constructor
  · intro heq
    have hmem : t ∈ s +ᵥ intGridSet d := by
      rw [heq]; exact ⟨0, ⟨0, by ext i; simp⟩, by simp⟩
    obtain ⟨z, ⟨k, rfl⟩, hzt⟩ := hmem
    refine ⟨k, ?_⟩
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hzt
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.neg_apply] at hi ⊢
    linarith
  · rintro ⟨k, hk⟩
    have hdiff : t - s = (WithLp.toLp 2 fun i ↦ (k i : ℝ)) := by
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hk
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply] at hi ⊢
      linarith
    ext x
    simp only [Set.mem_vadd_set, vadd_eq_add, mem_intGridSet_iff]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      refine ⟨_, ⟨m - k, rfl⟩, ?_⟩
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hdiff
      simp only [PiLp.add_apply, PiLp.sub_apply, Pi.sub_apply, Int.cast_sub] at hi ⊢
      linarith
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      refine ⟨_, ⟨m + k, rfl⟩, ?_⟩
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hdiff
      simp only [PiLp.add_apply, PiLp.sub_apply, Pi.add_apply, Int.cast_add] at hi ⊢
      linarith

/-- Homeomorphism `ℝ^d / ℤ^d ≃ₜ X(ℤ^d)` (`main.tex` lines 316–319). -/
noncomputable def intGridTorusHomeomorph :
    intGridTorus d ≃ₜ localHull (intGridDelone d) := by
  have hclosed : IsClosed (intGridAddSubgroup d : Set (EuclideanSpace ℝ (Fin d))) :=
    (isDeloneWith_intGridSet d).1.isClosed
  have : IsClosed (intGridAddSubgroup d : Set (EuclideanSpace ℝ (Fin d))) := hclosed
  let f : EuclideanSpace ℝ (Fin d) → localHull (intGridDelone d) :=
    fun t ↦ ⟨t +ᵥ intGridDelone d, vadd_mem_localHull (subset_closure ⟨0, zero_vadd _ _⟩) t⟩
  have hf_cont : Continuous f :=
    (continuous_vadd_deloneSpace.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  let q : intGridTorus d → localHull (intGridDelone d) :=
    Quotient.lift f fun s t hrel ↦
      Subtype.ext (Subtype.ext ((vadd_intGridSet_eq_iff d s t).mpr
        (QuotientAddGroup.leftRel_apply.mp hrel)))
  have hq_cont : Continuous q := hf_cont.quotient_lift _
  have hq_bij : Function.Bijective q := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨s, rfl⟩ := Quotient.exists_rep x
      obtain ⟨t, rfl⟩ := Quotient.exists_rep y
      rw [Quotient.eq, QuotientAddGroup.leftRel_apply, ← vadd_intGridSet_eq_iff]
      exact congrArg (fun u : localHull (intGridDelone d) ↦ u.1.1) hxy
    · rintro ⟨Λ', hΛ'⟩
      rw [localHull_intGridDelone] at hΛ'
      obtain ⟨t, ht⟩ := hΛ'
      exact ⟨QuotientAddGroup.mk t, Subtype.ext ht⟩
  let e : intGridTorus d ≃ localHull (intGridDelone d) := Equiv.ofBijective q hq_bij
  have hcpt : CompactSpace (intGridTorus d) := by
    have hrange : Set.range (QuotientAddGroup.mk : EuclideanSpace ℝ (Fin d) → intGridTorus d) =
        Set.univ := (QuotientAddGroup.mk'_surjective _).range_eq
    let box : Set (EuclideanSpace ℝ (Fin d)) :=
      {x | ∀ i, x.ofLp i ∈ Set.Icc (0 : ℝ) 1}
    have hbox_eq : box = (EuclideanSpace.equiv (Fin d) ℝ).symm ''
        (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
      ext x
      simp only [box, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
        forall_true_left]
      exact ⟨fun h ↦ ⟨x.ofLp, h, (EuclideanSpace.equiv (Fin d) ℝ).symm_apply_apply x⟩,
        fun ⟨u, hu, hux⟩ ↦ hux ▸ hu⟩
    have hbox_cpt : IsCompact box :=
      hbox_eq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
        (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
    have hbox_surj : Set.range (QuotientAddGroup.mk : EuclideanSpace ℝ (Fin d) → intGridTorus d) ⊆
        QuotientAddGroup.mk '' box := by
      rintro _ ⟨x, rfl⟩
      let y : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun i ↦ Int.fract (x.ofLp i)
      refine ⟨y, fun i ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      rw [Quotient.eq, QuotientAddGroup.leftRel_apply]
      refine ⟨fun i ↦ ⌊x.ofLp i⌋, ?_⟩
      ext i
      simp only [y, PiLp.add_apply, PiLp.neg_apply, Int.fract]
      ring
    have hrange_eq : Set.range (QuotientAddGroup.mk : EuclideanSpace ℝ (Fin d) → intGridTorus d) =
        QuotientAddGroup.mk '' box :=
      Set.Subset.antisymm hbox_surj (Set.image_subset_range _ _)
    have huniv_cpt : IsCompact (Set.univ : Set (intGridTorus d)) :=
      hrange ▸ hrange_eq ▸ (hbox_cpt.image QuotientAddGroup.isOpenQuotientMap_mk.continuous)
    exact ⟨huniv_cpt⟩
  have : CompactSpace (intGridTorus d) := hcpt
  have : T2Space (localHull (intGridDelone d)) := inferInstance
  exact hq_cont.homeoOfEquivCompactToT2 (f := e)

end IntegerLatticeHull

/-! ### 2. Fundamental Cell `[0, 1)^2` Identification (`main.tex` lines 334–335, 374–393) -/

section FundamentalCell

/-- The half-open fundamental unit square `[0, 1)^2` in `EuclideanSpace ℝ (Fin 2)`
(`main.tex` line 335). -/
def fibFundamentalCell : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p.ofLp 0 ∈ Set.Ico (0 : ℝ) 1 ∧ p.ofLp 1 ∈ Set.Ico (0 : ℝ) 1}

/-- Reduction of a point in `ℝ²` modulo `ℤ²` into the fundamental cell `[0, 1)²`. -/
noncomputable def fractCellPt (p : EuclideanSpace ℝ (Fin 2)) : fibFundamentalCell :=
  ⟨WithLp.toLp 2 ![Int.fract (p.ofLp 0), Int.fract (p.ofLp 1)],
    ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩⟩

theorem fractCellPt_eq_of_sub_mem_fibLattice {p q : EuclideanSpace ℝ (Fin 2)}
    (hpq : -p + q ∈ fibLattice) : fractCellPt p = fractCellPt q := by
  obtain ⟨m, n, hk⟩ := (mem_fibLattice_iff (-p + q)).mp hpq
  have h0 : q.ofLp 0 - p.ofLp 0 = (m : ℝ) := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hk
    simp at this
    linarith
  have h1 : q.ofLp 1 - p.ofLp 1 = (n : ℝ) := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hk
    simp at this
    linarith
  ext i; fin_cases i
  · dsimp only [fractCellPt]
    exact (Int.fract_eq_fract.mpr ⟨m, by linarith⟩).symm
  · dsimp only [fractCellPt]
    exact (Int.fract_eq_fract.mpr ⟨n, by linarith⟩).symm

/-- Explicit bijection between the fundamental cell `[0, 1)^2` and the quotient torus
`CapTorus fibCutAndProject` (`main.tex` lines 334–335). -/
noncomputable def fibFundamentalCellEquiv :
    fibFundamentalCell ≃ CapTorus fibCutAndProject where
  toFun p := torusMk fibCutAndProject (fibAmbEquiv.symm p.1)
  invFun := Quotient.lift (fun q ↦ fractCellPt (fibAmbEquiv q)) fun q₁ q₂ hrel ↦ by
    have hsub : -q₁ + q₂ ∈ fibProdLattice := QuotientAddGroup.leftRel_apply.mp hrel
    have hmem : fibAmbEquiv (-q₁ + q₂) ∈ fibLattice := hsub
    exact fractCellPt_eq_of_sub_mem_fibLattice (by simpa [map_add, map_neg] using hmem)
  left_inv p := by
    change fractCellPt (fibAmbEquiv (fibAmbEquiv.symm p.1)) = p
    rw [fibAmbEquiv.apply_symm_apply]
    ext i; fin_cases i
    · dsimp only [fractCellPt]
      exact Int.fract_eq_self.mpr p.2.1
    · dsimp only [fractCellPt]
      exact Int.fract_eq_self.mpr p.2.2
  right_inv ξ := by
    obtain ⟨q, rfl⟩ := surjective_torusMk fibCutAndProject ξ
    change torusMk fibCutAndProject (fibAmbEquiv.symm (fractCellPt (fibAmbEquiv q)).1) =
      torusMk fibCutAndProject q
    rw [torusMk_eq_iff]
    change fibAmbEquiv (-fibAmbEquiv.symm (fractCellPt (fibAmbEquiv q)).1 + q) ∈ fibLattice
    rw [map_add, map_neg, fibAmbEquiv.apply_symm_apply, mem_fibLattice_iff]
    refine ⟨⌊(fibAmbEquiv q).ofLp 0⌋, ⌊(fibAmbEquiv q).ofLp 1⌋, ?_⟩
    ext i; fin_cases i
    · change -((fibAmbEquiv q).ofLp 0 - ↑⌊(fibAmbEquiv q).ofLp 0⌋) + (fibAmbEquiv q).ofLp 0 =
        ↑⌊(fibAmbEquiv q).ofLp 0⌋
      ring
    · change -((fibAmbEquiv q).ofLp 1 - ↑⌊(fibAmbEquiv q).ofLp 1⌋) + (fibAmbEquiv q).ofLp 1 =
        ↑⌊(fibAmbEquiv q).ofLp 1⌋
      ring

end FundamentalCell

/-! ### 3. Fibonacci Torus Parametrization & Singular Fiber at `(1/2, 1/2)` -/

section FibonacciTorusParam

/-- `fibWindow1D` is open in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isOpen_fibWindow1D : IsOpen fibWindow1D := by
  have heq : fibWindow1D = euclidOneHomeomorph ⁻¹'
      Set.Ioo (-((1 + Real.goldenRatio⁻¹) / 2)) ((1 + Real.goldenRatio⁻¹) / 2) := by
    ext v; simp [abs_lt]
  rw [heq]
  exact isOpen_Ioo.preimage euclidOneHomeomorph.continuous

/-- `fibWindow1D` satisfies `closure (interior W) = closure W`. -/
theorem fibWindow1D_closure_interior :
    closure (interior fibWindow1D) = closure fibWindow1D := by
  rw [isOpen_fibWindow1D.interior_eq]

/-- Base point `Λ(W)` for the 1D Fibonacci quasicrystal. -/
noncomputable def fibBaseDelone :
    DeloneSpace 1
      (Classical.choose (exists_isDeloneWith_shiftedModelSet fibCutAndProject
        isRegularWindow_fibWindow1D))
      (Classical.choose (Classical.choose_spec
        (exists_isDeloneWith_shiftedModelSet fibCutAndProject isRegularWindow_fibWindow1D))) :=
  baseModelSetDelone fibCutAndProject isRegularWindow_fibWindow1D

/-- Torus parametrization `β_Fib : X(Λ_Fib) → CapTorus fibCutAndProject` (`main.tex` line 348). -/
noncomputable def fibTorusParam (Λ' : localHull fibBaseDelone) : CapTorus fibCutAndProject :=
  torusParam fibCutAndProject isRegularWindow_fibWindow1D Λ'

theorem continuous_fibTorusParam : Continuous fibTorusParam :=
  continuous_torusParam fibCutAndProject isRegularWindow_fibWindow1D fibWindow1D_closure_interior

theorem surjective_fibTorusParam : Function.Surjective fibTorusParam :=
  surjective_torusParam fibCutAndProject isRegularWindow_fibWindow1D fibWindow1D_closure_interior

theorem ae_subsingleton_preimage_fibTorusParam :
    ∀ᵐ ξ ∂(torusHaarMeasure fibCutAndProject), (fibTorusParam ⁻¹' {ξ}).Subsingleton :=
  ae_subsingleton_preimage_torusParam fibCutAndProject isRegularWindow_fibWindow1D

theorem fibTorusParam_vadd (t : EuclideanSpace ℝ (Fin 1)) (Λ' : localHull fibBaseDelone) :
    fibTorusParam ⟨t +ᵥ Λ'.1, vadd_mem_localHull Λ'.2 t⟩ =
      fibTorusParam Λ' + torusMk fibCutAndProject (t, 0) :=
  torusParam_vadd fibCutAndProject isRegularWindow_fibWindow1D fibWindow1D_closure_interior t Λ'

theorem fibTorusParam_vadd_base (t : EuclideanSpace ℝ (Fin 1)) :
    fibTorusParam ⟨t +ᵥ fibBaseDelone, vadd_mem_localHull (subset_closure ⟨0, zero_vadd _ _⟩) t⟩ =
      torusMk fibCutAndProject (t, 0) :=
  torusParam_vadd_base fibCutAndProject isRegularWindow_fibWindow1D fibWindow1D_closure_interior t

/-- The singular parameter point `(x, y) = (1/2, 1/2)` in `EuclideanSpace ℝ (Fin 2)`
(`main.tex` lines 362, 450–464). -/
noncomputable def fibHalfHalfXY : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2, 1 / 2]

/-- The singular torus point `(1/2, 1/2)_L ∈ CapTorus fibCutAndProject`. -/
noncomputable def fibHalfHalfTorusPt : CapTorus fibCutAndProject :=
  torusMk fibCutAndProject (fibAmbEquiv.symm fibHalfHalfXY)

private lemma frontier_fibWindow1D_eq :
    frontier fibWindow1D = euclidOneHomeomorph ⁻¹'
      {-((1 + Real.goldenRatio⁻¹) / 2), (1 + Real.goldenRatio⁻¹) / 2} := by
  have heq : fibWindow1D = euclidOneHomeomorph ⁻¹'
      Set.Ioo (-((1 + Real.goldenRatio⁻¹) / 2)) ((1 + Real.goldenRatio⁻¹) / 2) := by
    ext v; simp [abs_lt]
  rw [heq, ← euclidOneHomeomorph.preimage_frontier,
    frontier_Ioo (by linarith [inv_goldenRatio_pos])]

private lemma fibAmbEquiv_symm_snd_zero (p : EuclideanSpace ℝ (Fin 2)) :
    (fibAmbEquiv.symm p).2.ofLp 0 = (xyToUV p).2 := by
  have happ := congrArg xyToUV (fibAmbEquiv.apply_symm_apply p)
  rw [fibAmbEquiv_apply, xyToUV_uvToXY] at happ
  exact congrArg Prod.snd happ

private lemma xyToUV_fibHalfHalfXY_snd :
    (xyToUV fibHalfHalfXY).2 = (1 - Real.goldenRatio⁻¹) / 2 := by
  rw [xyToUV_snd]
  simp only [fibHalfHalfXY, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

private noncomputable def fibNegStepLatticePt : fibCutAndProject.lattice :=
  ⟨fibAmbEquiv.symm (WithLp.toLp 2 ![(0 : ℝ), -1]), by
    change fibAmbEquiv (fibAmbEquiv.symm (WithLp.toLp 2 ![(0 : ℝ), -1])) ∈ fibLattice
    rw [fibAmbEquiv.apply_symm_apply, mem_fibLattice_iff]
    exact ⟨0, -1, by simp⟩⟩

private lemma fibNegStepLatticePt_snd_zero :
    fibNegStepLatticePt.1.2.ofLp 0 = -1 := by
  change (fibAmbEquiv.symm (WithLp.toLp 2 ![(0 : ℝ), -1])).2.ofLp 0 = -1
  rw [fibAmbEquiv_symm_snd_zero, xyToUV_snd]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- `(1/2, 1/2)_L` lies in the singular locus `torusSingularSet fibCutAndProject fibWindow1D`
(`main.tex` lines 359–362, 450–464), witnessed by the lattice point `(0, -1) ∈ ℤ²`. -/
theorem fibHalfHalfTorusPt_mem_torusSingularSet :
    fibHalfHalfTorusPt ∈ torusSingularSet fibCutAndProject fibWindow1D := by
  refine ⟨(fibAmbEquiv.symm fibHalfHalfXY).1, (fibAmbEquiv.symm fibHalfHalfXY).2,
    fibNegStepLatticePt, rfl, ?_⟩
  rw [frontier_fibWindow1D_eq, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
  left
  simp only [euclidOneHomeomorph_apply, PiLp.add_apply]
  rw [fibNegStepLatticePt_snd_zero, fibAmbEquiv_symm_snd_zero, xyToUV_fibHalfHalfXY_snd]
  ring

/-- **Explicit singular fiber at `(1/2, 1/2)`** (`main.tex` lines 359–362, 450–464): there exist
two distinct configurations `Λ₁ ≠ Λ₂` in `localHull fibBaseDelone` (arising from open vs. closed
boundary conventions on the acceptance strip) that both project to `fibHalfHalfTorusPt`. -/
theorem fib_half_half_singular_fiber :
    ∃ Λ₁ Λ₂ : localHull fibBaseDelone,
      Λ₁ ≠ Λ₂ ∧ fibTorusParam Λ₁ = fibHalfHalfTorusPt ∧ fibTorusParam Λ₂ = fibHalfHalfTorusPt := by
  have : DiscreteTopology fibCutAndProject.lattice := fibCutAndProject.discrete
  have : IsZLattice ℝ fibCutAndProject.lattice := fibCutAndProject.zlattice
  have : Countable fibCutAndProject.lattice :=
    instCountable_of_discrete_submodule fibCutAndProject.lattice
  let u₀ : ℝ := (xyToUV fibHalfHalfXY).1
  let v₀ : ℝ := (xyToUV fibHalfHalfXY).2
  have hv₀_eq : v₀ = (1 - Real.goldenRatio⁻¹) / 2 := xyToUV_fibHalfHalfXY_snd
  let badB : Set ℝ := ⋃ z : fibCutAndProject.lattice,
    ({-((1 + Real.goldenRatio⁻¹) / 2) - z.1.2.ofLp 0} ∪
      {(1 + Real.goldenRatio⁻¹) / 2 - z.1.2.ofLp 0})
  have hbad_cnt : badB.Countable := by
    refine Set.countable_iUnion fun z ↦ ?_
    exact ((Set.finite_singleton _).union (Set.finite_singleton _)).countable
  have h_ex_pos : ∀ n : ℕ, ∃ b : ℝ,
      b ∈ Set.Ioo v₀ (v₀ + 1 / ((n : ℝ) + 1)) ∧ b ∉ badB := by
    intro n
    have hunc : ¬ (Set.Ioo v₀ (v₀ + 1 / ((n : ℝ) + 1))).Countable := by
      intro hcnt
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hvol : volume (Set.Ioo v₀ (v₀ + 1 / ((n : ℝ) + 1))) ≠ 0 := by
        rw [Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      exact hvol (hcnt.measure_zero volume)
    by_contra hall
    push Not at hall
    exact hunc (hbad_cnt.mono hall)
  have h_ex_neg : ∀ n : ℕ, ∃ b : ℝ,
      b ∈ Set.Ioo (v₀ - 1 / ((n : ℝ) + 1)) v₀ ∧ b ∉ badB := by
    intro n
    have hunc : ¬ (Set.Ioo (v₀ - 1 / ((n : ℝ) + 1)) v₀).Countable := by
      intro hcnt
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hvol : volume (Set.Ioo (v₀ - 1 / ((n : ℝ) + 1)) v₀) ≠ 0 := by
        rw [Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      exact hvol (hcnt.measure_zero volume)
    by_contra hall
    push Not at hall
    exact hunc (hbad_cnt.mono hall)
  choose bpos hbpos_mem hbpos_good using h_ex_pos
  choose bneg hbneg_mem hbneg_good using h_ex_neg
  have h_nsing : ∀ b : ℝ, b ∉ badB →
      torusMk fibCutAndProject (euclidOneHomeomorph.symm u₀, euclidOneHomeomorph.symm b) ∉
        torusSingularSet fibCutAndProject fibWindow1D := by
    intro b hb_good ⟨a, b', z, hab_eq, hfr⟩
    have hsub : -(a, b') + (euclidOneHomeomorph.symm u₀, euclidOneHomeomorph.symm b) ∈
        fibCutAndProject.lattice := (torusMk_eq_iff _ _ _).mp hab_eq
    let w : fibCutAndProject.lattice :=
      ⟨z.1 - (-(a, b') + (euclidOneHomeomorph.symm u₀, euclidOneHomeomorph.symm b)),
        fibCutAndProject.lattice.sub_mem z.2 hsub⟩
    apply hb_good
    refine Set.mem_iUnion.mpr ⟨w, ?_⟩
    rw [frontier_fibWindow1D_eq] at hfr
    have hw2 : w.1.2.ofLp 0 + b = z.1.2.ofLp 0 + b'.ofLp 0 := by
      change (z.1.2.ofLp 0 - (-b'.ofLp 0 + b)) + b = z.1.2.ofLp 0 + b'.ofLp 0
      ring
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff,
      euclidOneHomeomorph_apply, PiLp.add_apply] at hfr
    rcases hfr with hfr1 | hfr2
    · left; simp only [Set.mem_singleton_iff]; linarith
    · right; simp only [Set.mem_singleton_iff]; linarith
  let ξpos : ℕ → CapTorus fibCutAndProject := fun n ↦
    torusMk fibCutAndProject (euclidOneHomeomorph.symm u₀, euclidOneHomeomorph.symm (bpos n))
  let ξneg : ℕ → CapTorus fibCutAndProject := fun n ↦
    torusMk fibCutAndProject (euclidOneHomeomorph.symm u₀, euclidOneHomeomorph.symm (bneg n))
  have h_lift_pos : ∀ n : ℕ, ∃ Λ : localHull fibBaseDelone,
      fibTorusParam Λ = ξpos n ∧
        Λ.1.1 = shiftedModelSet fibCutAndProject fibWindow1D
          (euclidOneHomeomorph.symm u₀) (euclidOneHomeomorph.symm (bpos n)) := by
    intro n
    obtain ⟨Λ, hΛ⟩ := surjective_fibTorusParam (ξpos n)
    refine ⟨Λ, hΛ, ?_⟩
    have hs := torusParam_spec fibCutAndProject isRegularWindow_fibWindow1D Λ
      (euclidOneHomeomorph.symm u₀) (euclidOneHomeomorph.symm (bpos n)) hΛ.symm
    have hio : outerModelSet fibCutAndProject fibWindow1D
        (euclidOneHomeomorph.symm u₀) (euclidOneHomeomorph.symm (bpos n)) ⊆
        innerModelSet fibCutAndProject fibWindow1D
          (euclidOneHomeomorph.symm u₀) (euclidOneHomeomorph.symm (bpos n)) := by
      intro x hx
      obtain ⟨z, hzL, rfl, hz_cl⟩ := mem_shiftedModelSet_iff.mp hx
      refine mem_shiftedModelSet_iff.mpr ⟨z, hzL, rfl, ?_⟩
      by_contra hz_nint
      exact h_nsing (bpos n) (hbpos_good n)
        ⟨euclidOneHomeomorph.symm u₀, euclidOneHomeomorph.symm (bpos n), ⟨z, hzL⟩, rfl,
          ⟨hz_cl, hz_nint⟩⟩
    have hsub1 := innerModelSet_subset_shiftedModelSet fibCutAndProject fibWindow1D
      (euclidOneHomeomorph.symm u₀) (euclidOneHomeomorph.symm (bpos n))
    exact le_antisymm (hs.2.trans (hio.trans hsub1))
      (((shiftedModelSet_subset_outerModelSet _ _ _ _).trans hio).trans hs.1)
  have h_lift_neg : ∀ n : ℕ, ∃ Λ : localHull fibBaseDelone,
      fibTorusParam Λ = ξneg n ∧
        Λ.1.1 = shiftedModelSet fibCutAndProject fibWindow1D
          (euclidOneHomeomorph.symm u₀) (euclidOneHomeomorph.symm (bneg n)) := by
    intro n
    obtain ⟨Λ, hΛ⟩ := surjective_fibTorusParam (ξneg n)
    refine ⟨Λ, hΛ, ?_⟩
    have hs := torusParam_spec fibCutAndProject isRegularWindow_fibWindow1D Λ
      (euclidOneHomeomorph.symm u₀) (euclidOneHomeomorph.symm (bneg n)) hΛ.symm
    have hio : outerModelSet fibCutAndProject fibWindow1D
        (euclidOneHomeomorph.symm u₀) (euclidOneHomeomorph.symm (bneg n)) ⊆
        innerModelSet fibCutAndProject fibWindow1D
          (euclidOneHomeomorph.symm u₀) (euclidOneHomeomorph.symm (bneg n)) := by
      intro x hx
      obtain ⟨z, hzL, rfl, hz_cl⟩ := mem_shiftedModelSet_iff.mp hx
      refine mem_shiftedModelSet_iff.mpr ⟨z, hzL, rfl, ?_⟩
      by_contra hz_nint
      exact h_nsing (bneg n) (hbneg_good n)
        ⟨euclidOneHomeomorph.symm u₀, euclidOneHomeomorph.symm (bneg n), ⟨z, hzL⟩, rfl,
          ⟨hz_cl, hz_nint⟩⟩
    have hsub1 := innerModelSet_subset_shiftedModelSet fibCutAndProject fibWindow1D
      (euclidOneHomeomorph.symm u₀) (euclidOneHomeomorph.symm (bneg n))
    exact le_antisymm (hs.2.trans (hio.trans hsub1))
      (((shiftedModelSet_subset_outerModelSet _ _ _ _).trans hio).trans hs.1)
  choose Λpos hΛpos_β hΛpos_set using h_lift_pos
  choose Λneg hΛneg_β hΛneg_set using h_lift_neg
  have : CompactSpace (localHull fibBaseDelone) :=
    isCompact_iff_compactSpace.mp (isCompact_localHull _)
  have : FirstCountableTopology
      (DeloneSpace 1
        (Classical.choose (exists_isDeloneWith_shiftedModelSet fibCutAndProject
          isRegularWindow_fibWindow1D))
        (Classical.choose (Classical.choose_spec
          (exists_isDeloneWith_shiftedModelSet fibCutAndProject isRegularWindow_fibWindow1D)))) :=
    (isClosedEmbedding_deloneEmbed.isInducing).firstCountableTopology
  have : FirstCountableTopology (localHull fibBaseDelone) :=
    Subtype.firstCountableTopology _
  obtain ⟨Λ₁, _, φ, hφ_mono, hφ_tendsto⟩ :=
    isCompact_univ.tendsto_subseq (x := Λpos) (fun _ ↦ Set.mem_univ _)
  obtain ⟨Λ₂, _, ψ, hψ_mono, hψ_tendsto⟩ :=
    isCompact_univ.tendsto_subseq (x := Λneg) (fun _ ↦ Set.mem_univ _)
  have hξ_lim : fibHalfHalfTorusPt =
      torusMk fibCutAndProject (euclidOneHomeomorph.symm u₀, euclidOneHomeomorph.symm v₀) := rfl
  have hβ₁ : fibTorusParam Λ₁ = fibHalfHalfTorusPt := by
    have ht1 : Filter.Tendsto (fun k ↦ fibTorusParam (Λpos (φ k))) Filter.atTop
        (𝓝 (fibTorusParam Λ₁)) :=
      (continuous_fibTorusParam.tendsto Λ₁).comp hφ_tendsto
    have ht2 : Filter.Tendsto (fun k ↦ ξpos (φ k)) Filter.atTop (𝓝 fibHalfHalfTorusPt) := by
      rw [hξ_lim]
      refine (continuous_torusMk fibCutAndProject).continuousAt.tendsto.comp ?_
      refine Filter.Tendsto.prodMk_nhds tendsto_const_nhds ?_
      refine euclidOneHomeomorph.symm.continuous.continuousAt.tendsto.comp ?_
      have hlim_hi : Filter.Tendsto (fun k ↦ v₀ + 1 / ((φ k : ℝ) + 1)) Filter.atTop (𝓝 v₀) := by
        simpa only [add_zero, Function.comp_apply] using (tendsto_const_nhds (x := v₀)).add
          ((tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_hi
        (fun k ↦ (hbpos_mem (φ k)).1.le) (fun k ↦ (hbpos_mem (φ k)).2.le)
    have hfun : (fun k ↦ fibTorusParam (Λpos (φ k))) = (fun k ↦ ξpos (φ k)) :=
      funext fun k ↦ hΛpos_β (φ k)
    rw [hfun] at ht1
    exact tendsto_nhds_unique ht1 ht2
  have hβ₂ : fibTorusParam Λ₂ = fibHalfHalfTorusPt := by
    have ht1 : Filter.Tendsto (fun k ↦ fibTorusParam (Λneg (ψ k))) Filter.atTop
        (𝓝 (fibTorusParam Λ₂)) :=
      (continuous_fibTorusParam.tendsto Λ₂).comp hψ_tendsto
    have ht2 : Filter.Tendsto (fun k ↦ ξneg (ψ k)) Filter.atTop (𝓝 fibHalfHalfTorusPt) := by
      rw [hξ_lim]
      refine (continuous_torusMk fibCutAndProject).continuousAt.tendsto.comp ?_
      refine Filter.Tendsto.prodMk_nhds tendsto_const_nhds ?_
      refine euclidOneHomeomorph.symm.continuous.continuousAt.tendsto.comp ?_
      have hlim_lo : Filter.Tendsto (fun k ↦ v₀ - 1 / ((ψ k : ℝ) + 1)) Filter.atTop (𝓝 v₀) := by
        simpa only [sub_zero, Function.comp_apply] using (tendsto_const_nhds (x := v₀)).sub
          ((tendsto_one_div_add_atTop_nhds_zero_nat).comp hψ_mono.tendsto_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo tendsto_const_nhds
        (fun k ↦ (hbneg_mem (ψ k)).1.le) (fun k ↦ (hbneg_mem (ψ k)).2.le)
    have hfun : (fun k ↦ fibTorusParam (Λneg (ψ k))) = (fun k ↦ ξneg (ψ k)) :=
      funext fun k ↦ hΛneg_β (ψ k)
    rw [hfun] at ht1
    exact tendsto_nhds_unique ht1 ht2
  let x₀ : EuclideanSpace ℝ (Fin 1) := fibNegStepLatticePt.1.1 + euclidOneHomeomorph.symm u₀
  have hx₀_pos : ∀ k ≥ 1, x₀ ∈ (Λpos k).1.1 := by
    intro k hk1
    rw [hΛpos_set k, mem_shiftedModelSet_iff]
    refine ⟨fibNegStepLatticePt.1, fibNegStepLatticePt.2, rfl, ?_⟩
    simp only [mem_fibWindow1D_iff, PiLp.add_apply,
      euclidOneHomeomorph_symm_apply, Matrix.cons_val_zero, abs_lt]
    rw [fibNegStepLatticePt_snd_zero]
    have h1k : 1 / ((k : ℝ) + 1) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      linarith
    have hb1 := (hbpos_mem k).1
    have hb2 := (hbpos_mem k).2
    have htau := inv_goldenRatio_pos
    constructor <;> linarith
  have hx₀_neg : ∀ k : ℕ, x₀ ∉ (Λneg k).1.1 := by
    intro k hx
    rw [hΛneg_set k, mem_shiftedModelSet_iff] at hx
    obtain ⟨z, hzL, hz1, hz2⟩ := hx
    have hz_eq : (⟨z, hzL⟩ : fibCutAndProject.lattice) = fibNegStepLatticePt := by
      apply fibCutAndProject.injPhys
      exact add_right_cancel hz1
    have hz_snd : z.2 = fibNegStepLatticePt.1.2 :=
      congrArg (fun u : fibCutAndProject.lattice ↦ u.1.2) hz_eq
    simp only [mem_fibWindow1D_iff, hz_snd, PiLp.add_apply,
      euclidOneHomeomorph_symm_apply, Matrix.cons_val_zero, abs_lt] at hz2
    rw [fibNegStepLatticePt_snd_zero] at hz2
    linarith [(hbneg_mem k).2]
  have hx₀_in_Λ₁ : x₀ ∈ Λ₁.1.1 := by
    have hΛ₁_closed : IsClosed Λ₁.1.1 := Λ₁.1.2.1.isClosed
    rw [← hΛ₁_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have htend := (continuous_subtype_val.continuousAt.tendsto (x := Λ₁)).comp hφ_tendsto
    have hnbhd : {B | localClose (‖x₀‖ + 1) ε Λ₁.1.1 B.1} ∈ 𝓝 Λ₁.1 :=
      mem_nhds_localClose Λ₁.1 (by positivity) hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually hnbhd)
    let k := max 1 N
    have hk_ge : N ≤ k := le_max_right 1 N
    have hφk_ge : 1 ≤ φ k := (le_max_left 1 N).trans (hφ_mono.id_le k)
    have hclose := hN k hk_ge
    have hx₀_ball : x₀ ∈ Metric.ball 0 (‖x₀‖ + 1) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    obtain ⟨y, hyΛ₁, hdist⟩ := mem_add_ball_zero_iff.mp (hclose.1 ⟨hx₀_pos (φ k) hφk_ge, hx₀_ball⟩)
    exact ⟨y, hyΛ₁, hdist⟩
  have hx₀_not_Λ₂ : x₀ ∉ Λ₂.1.1 := by
    intro hx₀_mem
    let K0 : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 (2 * ((1 + Real.goldenRatio⁻¹) / 2) + 3)
    have hK0_cpt : IsCompact K0 :=
      (isCompact_closedBall 0 _).prod (isCompact_closedBall 0 _)
    have hL_closed : IsClosed
        (fibCutAndProject.lattice.toAddSubgroup :
          Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :=
      isClosed_cutAndProject_lattice fibCutAndProject
    have : DiscreteTopology fibCutAndProject.lattice := fibCutAndProject.discrete
    have hF_fin : ((Subtype.val : fibCutAndProject.lattice → _) ⁻¹' K0).Finite :=
      ((hL_closed.isClosedEmbedding_subtypeVal).isCompact_preimage hK0_cpt).finite_of_discrete
    let Fpos : Finset ℝ :=
      (hF_fin.toFinset.image (fun z : fibCutAndProject.lattice ↦ ‖z.1.1‖)).erase 0
    let ρ : ℝ := min 1 (if hne : Fpos.Nonempty then Fpos.min' hne else 1)
    have hρ_pos : 0 < ρ := by
      refine lt_min zero_lt_one ?_
      split_ifs with hne
      · have hmem := Finset.min'_mem Fpos hne
        rw [Finset.mem_erase] at hmem
        obtain ⟨z, _, hzeq⟩ := Finset.mem_image.mp hmem.2
        rw [← hzeq] at hmem ⊢
        exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hmem.1)
      · exact zero_lt_one
    have hρ_sep : ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin 1)),
        y ∈ (Λneg k).1.1 → ρ ≤ dist x₀ y := by
      intro k y hy
      by_cases hlt : dist x₀ y < 1
      · rw [hΛneg_set k, mem_shiftedModelSet_iff] at hy
        obtain ⟨z, hzL, rfl, hzW⟩ := hy
        let w : fibCutAndProject.lattice :=
          ⟨z - fibNegStepLatticePt.1,
            fibCutAndProject.lattice.sub_mem hzL fibNegStepLatticePt.2⟩
        have hw_ne : w ≠ 0 := by
          intro hw0
          have hzeq : z = fibNegStepLatticePt.1 :=
            sub_eq_zero.mp (congrArg Subtype.val hw0)
          exact hx₀_neg k (by
            rw [hΛneg_set k, mem_shiftedModelSet_iff]
            exact ⟨z, hzL, by simp [x₀, hzeq], hzW⟩)
        have hw1_norm : ‖w.1.1‖ ≠ 0 := by
          intro hn0
          apply hw_ne
          apply fibCutAndProject.injPhys
          exact norm_eq_zero.mp hn0
        have hw_in_K0 : w ∈ (Subtype.val : fibCutAndProject.lattice → _) ⁻¹' K0 := by
          refine ⟨?_, ?_⟩
          · rw [Metric.mem_closedBall, dist_zero_right]
            have heq : w.1.1 = (z.1 + euclidOneHomeomorph.symm u₀) - x₀ := by
              dsimp only [w, x₀, Prod.fst_sub]; abel
            rw [heq, ← dist_eq_norm, dist_comm]
            exact hlt.le
          · rw [Metric.mem_closedBall, dist_zero_right]
            simp only [mem_fibWindow1D_iff, PiLp.add_apply,
              euclidOneHomeomorph_symm_apply, Matrix.cons_val_zero] at hzW
            have hnorm_z2 : ‖z.2‖ = |z.2.ofLp 0| := by
              rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero,
                Finset.sum_singleton, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
            have hb_le : |bneg k| ≤ (1 + Real.goldenRatio⁻¹) / 2 + 1 := by
              have h1 := (hbneg_mem k).1
              have h2 := (hbneg_mem k).2
              have h1k : 1 / ((k : ℝ) + 1) ≤ 1 :=
                div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
              have htau := inv_goldenRatio_pos
              rw [abs_le]
              constructor <;> linarith
            have htri_abs : |z.2.ofLp 0| ≤ |z.2.ofLp 0 + bneg k| + |bneg k| := by
              have := abs_add_le (z.2.ofLp 0 + bneg k) (-bneg k)
              simpa [abs_neg] using this
            have hz2_le : ‖z.2‖ ≤ 2 * ((1 + Real.goldenRatio⁻¹) / 2) + 1 := by
              rw [hnorm_z2]; linarith [abs_lt.mp hzW]
            have hneg_norm : ‖fibNegStepLatticePt.1.2‖ = 1 := by
              rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero,
                Finset.sum_singleton, fibNegStepLatticePt_snd_zero, Real.norm_eq_abs,
                Real.sqrt_sq (abs_nonneg _)]
              norm_num
            have hsub_le : ‖w.1.2‖ ≤ ‖z.2‖ + ‖fibNegStepLatticePt.1.2‖ := by
              change ‖z.2 - fibNegStepLatticePt.1.2‖ ≤ _
              exact norm_sub_le _ _
            linarith
        have hmem_Fpos : ‖w.1.1‖ ∈ Fpos := by
          rw [Finset.mem_erase]
          exact ⟨hw1_norm, Finset.mem_image.mpr
            ⟨w, hF_fin.mem_toFinset.mpr hw_in_K0, rfl⟩⟩
        have hne_Fpos : Fpos.Nonempty := ⟨‖w.1.1‖, hmem_Fpos⟩
        have hle_min : Fpos.min' hne_Fpos ≤ ‖w.1.1‖ := Finset.min'_le Fpos _ hmem_Fpos
        have hdist_eq : dist x₀ (z.1 + euclidOneHomeomorph.symm u₀) = ‖w.1.1‖ := by
          rw [dist_eq_norm, show x₀ - (z.1 + euclidOneHomeomorph.symm u₀) = -w.1.1 by
            dsimp only [w, x₀, Prod.fst_sub]; abel, norm_neg]
        rw [hdist_eq]
        refine (min_le_right _ _).trans ?_
        split_ifs
        exact hle_min
      · exact (min_le_left _ _).trans (not_lt.mp hlt)
    have htend := (continuous_subtype_val.continuousAt.tendsto (x := Λ₂)).comp hψ_tendsto
    have hnbhd : {B | localClose (‖x₀‖ + 1) (ρ / 2) Λ₂.1.1 B.1} ∈ 𝓝 Λ₂.1 :=
      mem_nhds_localClose Λ₂.1 (by positivity) (half_pos hρ_pos)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually hnbhd)
    have hclose := hN N le_rfl
    have hx₀_ball : x₀ ∈ Metric.ball 0 (‖x₀‖ + 1) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    obtain ⟨y, hy_neg, hdist⟩ := mem_add_ball_zero_iff.mp (hclose.2 ⟨hx₀_mem, hx₀_ball⟩)
    linarith [hρ_sep (ψ N) y hy_neg]
  refine ⟨Λ₁, Λ₂, fun h12 ↦ hx₀_not_Λ₂ (h12 ▸ hx₀_in_Λ₁), hβ₁, hβ₂⟩

end FibonacciTorusParam

end

end Papers.arxiv_2609_33863
