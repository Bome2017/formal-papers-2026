module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Dirichlet problems and exit distributions for the telegraph process and its planar
   extensions", arXiv:2605.05430, https://arxiv.org/abs/2605.05430. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05430.PlanarOrthogonalProcess

/-!
# Planar Strip Law Transfers and Equiprobable `Fin 4` Unconditional Model

Transfers lower-boundary exit probabilities, lower-boundary exit-point expectations, and mean
exit times from the canonical `planarWalkProb` strip process to arbitrary
`IsPlanarOrthogonalProcess` realizations, and constructs the equiprobable `Fin 4` unconditional
planar orthogonal process on `Fin 4 × PlanarWalkSpace` (`L439, L608–610, L662–668` of
`arXiv:2605.05430`).

## Main declarations

* `IsPlanarOrthogonalProcess.probReal_strip_lower_eq`,
  `IsPlanarOrthogonalProcess.probReal_strip_exitPos_mem_eq`,
  `IsPlanarOrthogonalProcess.integral_strip_lower_comp_eq`,
  `IsPlanarOrthogonalProcess.integral_strip_exitTime_eq`.
* `equiprobFin4Prob`, `uncondPlanarProb`, `canonicalUncondPlanarPos`, `canonicalUncondPlanarX`,
  `canonicalUncondPlanarY`, `canonicalUncondPlanarDir`, `canonicalUncondPlanarCount`,
  `canonicalUncondPlanarStripExitTime`, `isPlanarOrthogonalProcess_cond_fin4`,
  `probReal_uncondPlanar_strip_lower_eq`, `integral_uncondPlanar_strip_exitTime_eq`.

## Source correspondence

Formalizes Section 4 (`L439`, `L608–610`, `L662–668`) of `arXiv:2605.05430`:
* Process law invariance: `IsPlanarOrthogonalProcess.probReal_strip_lower_eq`,
  `IsPlanarOrthogonalProcess.integral_strip_lower_comp_eq`,
  `IsPlanarOrthogonalProcess.integral_strip_exitTime_eq`.
* Equiprobable initial direction unconditional strip model: `equiprobFin4Prob`,
  `uncondPlanarProb`, `isPlanarOrthogonalProcess_cond_fin4`,
  `probReal_uncondPlanar_strip_lower_eq`, `integral_uncondPlanar_strip_exitTime_eq`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_05430

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Strip Exit Law Transfers for Arbitrary `IsPlanarOrthogonalProcess` Realizations -/

section PlanarProcessTransfers

private lemma stripExit_ae_eq_canonical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y : ℝ} {j₀ : Fin 4} {c lam : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y j₀ c lam) (L : ℝ) :
    ∃ Φ : Ω → PlanarWalkSpace, MeasurePreserving Φ P planarWalkProb ∧
      (∀ᵐ ω ∂P, ∀ t, (X t ω, Y t ω) = planarOrthoPos x y c lam j₀ t (Φ ω)) ∧
      (strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) =ᵐ[P]
        canonicalPlanarStripExitTime L c lam x y j₀ ∘ Φ) ∧
      (∀ᵐ ω ∂P,
        (X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω,
         Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω) =
          planarStripExitPos L c lam x y j₀ (Φ ω)) := by
  obtain ⟨Φ, hΦ, hae, hτ⟩ := h.exists_canonical_coupling (horizontalStrip L)
  refine ⟨Φ, hΦ, hae, hτ, ?_⟩
  filter_upwards [hae, hτ] with ω hω hτω
  simp only [Function.comp_apply] at hτω
  simpa only [planarStripExitPos_apply, hτω, canonicalPlanarStripExitTime_apply] using hω _

/-- Invariance of the lower-boundary strip exit probability across all `IsPlanarOrthogonalProcess`
realizations (`\label{nikol}`). -/
theorem IsPlanarOrthogonalProcess.probReal_strip_lower_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y : ℝ} {j₀ : Fin 4} {c lam : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y j₀ c lam) (L : ℝ) :
    P.real {ω | Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
      (horizontalStrip L) ω).untopD 0) ω = 0} =
      planarStripLowerProb L c lam j₀ x y := by
  obtain ⟨Φ, hΦ, _, _, hpos⟩ := stripExit_ae_eq_canonical h L
  have hcongr :
      {ω | Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
        (horizontalStrip L) ω).untopD 0) ω = 0} =ᵐ[P]
        Φ ⁻¹' {z | (planarStripExitPos L c lam x y j₀ z).2 = 0} := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [hpos] with ω hω
    have hy : Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
        (horizontalStrip L) ω).untopD 0) ω =
        (planarStripExitPos L c lam x y j₀ (Φ ω)).2 := congrArg Prod.snd hω
    simp only [mem_preimage, mem_ofPred_eq]
    rw [hy]
  have hS : MeasurableSet {z : PlanarWalkSpace | (planarStripExitPos L c lam x y j₀ z).2 = 0} :=
    (measurable_snd.comp (measurable_planarStripExitPos L c lam x y j₀)) (measurableSet_singleton 0)
  rw [measureReal_congr hcongr, ← map_measureReal_apply hΦ.measurable hS, hΦ.map_eq,
    planarStripLowerProb_apply]

/-- Invariance of strip exit-position event probabilities across all
`IsPlanarOrthogonalProcess` realizations. -/
theorem IsPlanarOrthogonalProcess.probReal_strip_exitPos_mem_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y : ℝ} {j₀ : Fin 4} {c lam : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y j₀ c lam) (L : ℝ)
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    P.real {ω |
      (X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω,
       Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω) ∈
        A} =
      planarWalkProb.real {z | planarStripExitPos L c lam x y j₀ z ∈ A} := by
  obtain ⟨Φ, hΦ, _, _, hpos⟩ := stripExit_ae_eq_canonical h L
  have hcongr :
      {ω |
        (X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω,
         Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) (horizontalStrip L) ω).untopD 0) ω) ∈
          A} =ᵐ[P]
        Φ ⁻¹' {z | planarStripExitPos L c lam x y j₀ z ∈ A} := by
    refine eventuallyEqSet_iff.mpr ?_
    filter_upwards [hpos] with ω hω
    simp only [mem_preimage, mem_ofPred_eq]
    rw [hω]
  have hS : MeasurableSet {z : PlanarWalkSpace | planarStripExitPos L c lam x y j₀ z ∈ A} :=
    (measurable_planarStripExitPos L c lam x y j₀) hA
  rw [measureReal_congr hcongr, ← map_measureReal_apply hΦ.measurable hS, hΦ.map_eq]

/-- Invariance of lower-boundary exit expectations `𝔼[f(X(τ)) 1_{Y(τ)=0}]` across all
`IsPlanarOrthogonalProcess` realizations. -/
theorem IsPlanarOrthogonalProcess.integral_strip_lower_comp_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y : ℝ} {j₀ : Fin 4} {c lam : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y j₀ c lam) (L : ℝ)
    {f : ℝ → ℂ} (hf : Measurable f) :
    ∫ ω,
        (if Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
            (horizontalStrip L) ω).untopD 0) ω = 0
          then f (X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
            (horizontalStrip L) ω).untopD 0) ω)
          else 0) ∂P =
      ∫ z,
        (if (planarStripExitPos L c lam x y j₀ z).2 = 0
          then f (planarStripExitPos L c lam x y j₀ z).1
          else 0) ∂planarWalkProb := by
  obtain ⟨Φ, hΦ, _, _, hpos⟩ := stripExit_ae_eq_canonical h L
  let g : PlanarWalkSpace → ℂ := fun z ↦
    if (planarStripExitPos L c lam x y j₀ z).2 = 0
    then f (planarStripExitPos L c lam x y j₀ z).1
    else 0
  have hg_meas : Measurable g :=
    Measurable.ite
      ((measurable_snd.comp (measurable_planarStripExitPos L c lam x y j₀))
        (measurableSet_singleton 0))
      (hf.comp (measurable_fst.comp (measurable_planarStripExitPos L c lam x y j₀)))
      measurable_const
  have hcongr :
      (fun ω ↦
        if Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
            (horizontalStrip L) ω).untopD 0) ω = 0
        then f (X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
            (horizontalStrip L) ω).untopD 0) ω)
        else 0) =ᵐ[P] fun ω ↦ g (Φ ω) := by
    filter_upwards [hpos] with ω hω
    have hx : X ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
        (horizontalStrip L) ω).untopD 0) ω =
        (planarStripExitPos L c lam x y j₀ (Φ ω)).1 := congrArg Prod.fst hω
    have hy : Y ((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
        (horizontalStrip L) ω).untopD 0) ω =
        (planarStripExitPos L c lam x y j₀ (Φ ω)).2 := congrArg Prod.snd hω
    simp only [g, hx, hy]
  rw [integral_congr_ae hcongr, ← hΦ.map_eq,
    integral_map hΦ.measurable.aemeasurable hg_meas.aestronglyMeasurable]

/-- Invariance of the mean strip exit time across all `IsPlanarOrthogonalProcess` realizations
(`\label{bbhb}`). -/
theorem IsPlanarOrthogonalProcess.integral_strip_exitTime_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y : ℝ} {j₀ : Fin 4} {c lam : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y j₀ c lam) (L : ℝ) :
    ∫ ω, (((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
      (horizontalStrip L) ω).untopD 0 : ℝ≥0) : ℝ) ∂P =
      planarStripMeanExitTime L c lam j₀ x y := by
  obtain ⟨Φ, hΦ, _, hτ, _⟩ := stripExit_ae_eq_canonical h L
  have hcongr :
      (fun ω ↦ (((strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω))
        (horizontalStrip L) ω).untopD 0 : ℝ≥0) : ℝ)) =ᵐ[P]
      fun ω ↦ (((canonicalPlanarStripExitTime L c lam x y j₀ (Φ ω)).untopD 0 : ℝ≥0) : ℝ) := by
    filter_upwards [hτ] with ω hω
    rw [hω, Function.comp_apply, canonicalPlanarStripExitTime_apply]
  rw [integral_congr_ae hcongr, planarStripMeanExitTime_apply, ← hΦ.map_eq,
    integral_map hΦ.measurable.aemeasurable]
  exact (((measurable_canonicalPlanarStripExitTime L c lam x y j₀).untopD
    0).coe_nnreal_real).aestronglyMeasurable

end PlanarProcessTransfers

/-! ### 2. Equiprobable `Fin 4` Unconditional Planar Strip Space -/

section EquiprobableFin4Uncond

/-- Equiprobable probability measure on `Fin 4` (`1/4` on each initial direction `d_j`, `L439`). -/
noncomputable def equiprobFin4Prob : Measure (Fin 4) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)

theorem equiprobFin4Prob_def :
    equiprobFin4Prob =
      (1 / 4 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3) :=
  rfl

instance instIsProbabilityMeasureEquiprobFin4Prob : IsProbabilityMeasure equiprobFin4Prob where
  measure_univ := by
    rw [equiprobFin4Prob_def, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, FunLike.coe_add,
      FunLike.coe_add]
    simp only [Pi.add_apply, measure_univ, smul_eq_mul, one_div]
    norm_num [← one_add_one_eq_two, add_assoc]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- Equiprobable initial-direction product measure on `Fin 4 × PlanarWalkSpace`. -/
noncomputable def uncondPlanarProb : Measure (Fin 4 × PlanarWalkSpace) :=
  equiprobFin4Prob.prod planarWalkProb

theorem uncondPlanarProb_def :
    uncondPlanarProb = equiprobFin4Prob.prod planarWalkProb := rfl

instance instIsProbabilityMeasureUncondPlanarProb : IsProbabilityMeasure uncondPlanarProb := by
  rw [uncondPlanarProb_def]; infer_instance

/-- Canonical unconditional planar position process `(X(t), Y(t))` on `Fin 4 × PlanarWalkSpace`. -/
noncomputable def canonicalUncondPlanarPos (x y c lam : ℝ) (t : ℝ≥0)
    (q : Fin 4 × PlanarWalkSpace) : ℝ × ℝ :=
  planarOrthoPos x y c lam q.1 t q.2

/-- Canonical unconditional first coordinate `X(t)` on `Fin 4 × PlanarWalkSpace`. -/
noncomputable def canonicalUncondPlanarX (x y c lam : ℝ) (t : ℝ≥0)
    (q : Fin 4 × PlanarWalkSpace) : ℝ :=
  (canonicalUncondPlanarPos x y c lam t q).1

/-- Canonical unconditional second coordinate `Y(t)` on `Fin 4 × PlanarWalkSpace`. -/
noncomputable def canonicalUncondPlanarY (x y c lam : ℝ) (t : ℝ≥0)
    (q : Fin 4 × PlanarWalkSpace) : ℝ :=
  (canonicalUncondPlanarPos x y c lam t q).2

/-- Canonical unconditional direction process `D(t)` on `Fin 4 × PlanarWalkSpace`. -/
noncomputable def canonicalUncondPlanarDir (lam : ℝ) (t : ℝ≥0)
    (q : Fin 4 × PlanarWalkSpace) : Fin 4 :=
  canonicalPlanarDir lam q.1 t q.2

/-- Canonical unconditional direction-change count process `N(t)` on `Fin 4 × PlanarWalkSpace`. -/
noncomputable def canonicalUncondPlanarCount (lam : ℝ) (t : ℝ≥0)
    (q : Fin 4 × PlanarWalkSpace) : ℕ :=
  canonicalPlanarCount lam t q.2

/-- Canonical unconditional strip exit time on `Fin 4 × PlanarWalkSpace`. -/
noncomputable def canonicalUncondPlanarStripExitTime (L c lam x y : ℝ) :
    Fin 4 × PlanarWalkSpace → WithTop ℝ≥0 :=
  strictFirstExitTime (canonicalUncondPlanarPos x y c lam) (horizontalStrip L)

private lemma equiprobFin4Prob_singleton (j₀ : Fin 4) : equiprobFin4Prob {j₀} = 1 / 4 := by
  rw [equiprobFin4Prob_def, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, FunLike.coe_add,
    FunLike.coe_add]
  fin_cases j₀ <;> simp [Measure.dirac_apply']

private lemma uncondPlanarProb_fst_eq (j₀ : Fin 4) :
    uncondPlanarProb {q : Fin 4 × PlanarWalkSpace | q.1 = j₀} = 1 / 4 := by
  rw [uncondPlanarProb_def, show {q : Fin 4 × PlanarWalkSpace | q.1 = j₀} = {j₀} ×ˢ univ by
    ext q; simp, Measure.prod_prod, measure_univ, mul_one, equiprobFin4Prob_singleton]

private lemma map_snd_cond_equiprobFin4 {j₀ : Fin 4} :
    (cond uncondPlanarProb {q : Fin 4 × PlanarWalkSpace | q.1 = j₀}).map Prod.snd =
      planarWalkProb := by
  have hj_meas : MeasurableSet {q : Fin 4 × PlanarWalkSpace | q.1 = j₀} :=
    measurable_fst (measurableSet_singleton j₀)
  ext s hs
  rw [Measure.map_apply measurable_snd hs, cond_apply hj_meas, uncondPlanarProb_fst_eq j₀,
    show {q : Fin 4 × PlanarWalkSpace | q.1 = j₀} ∩ Prod.snd ⁻¹' s = {j₀} ×ˢ s by
      ext q; simp,
    uncondPlanarProb_def, Measure.prod_prod, equiprobFin4Prob_singleton,
    ENNReal.inv_mul_cancel_left (by simp) (by simp)]

/-- Conditioning `uncondPlanarProb` on initial direction `q.1 = j₀` yields an
`IsPlanarOrthogonalProcess` starting in direction `d_{j₀}` (`L439, L609, L665`). -/
theorem isPlanarOrthogonalProcess_cond_fin4 (x y : ℝ) (j₀ : Fin 4) {c lam : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) :
    IsPlanarOrthogonalProcess
      (cond uncondPlanarProb {q : Fin 4 × PlanarWalkSpace | q.1 = j₀})
      (canonicalUncondPlanarX x y c lam)
      (canonicalUncondPlanarY x y c lam)
      (canonicalUncondPlanarDir lam)
      (canonicalUncondPlanarCount lam)
      x y j₀ c lam := by
  let P := cond uncondPlanarProb {q : Fin 4 × PlanarWalkSpace | q.1 = j₀}
  have hj_meas : MeasurableSet {q : Fin 4 × PlanarWalkSpace | q.1 = j₀} :=
    measurable_fst (measurableSet_singleton j₀)
  have hpos : uncondPlanarProb {q : Fin 4 × PlanarWalkSpace | q.1 = j₀} ≠ 0 := by
    rw [uncondPlanarProb_fst_eq]; simp
  have : IsProbabilityMeasure P := cond_isProbabilityMeasure hpos
  rcases isPlanarOrthogonalProcess_canonical x y j₀ hc hlam with
    ⟨_, _, _, T, B, hT, hB, hindepT, hindepB, hindepTB, hlawT, hlawB, hae⟩
  have hmp : MeasurePreserving Prod.snd P planarWalkProb :=
    ⟨measurable_snd, map_snd_cond_equiprobFin4⟩
  refine ⟨inferInstance, hc, hlam, fun n q ↦ T n q.2, fun n q ↦ B n q.2,
    fun n ↦ (hT n).comp measurable_snd, fun n ↦ (hB n).comp measurable_snd, ?_, ?_, ?_,
    fun n ↦ (hlawT n).comp hmp.hasLaw, fun n ↦ (hlawB n).comp hmp.hasLaw, ?_⟩
  · change iIndepFun (fun n ↦ T n ∘ Prod.snd) P
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun n ↦ (hT n).comp measurable_snd),
      show (fun (q : Fin 4 × PlanarWalkSpace) (n : ℕ) ↦ (T n ∘ Prod.snd) q) =
        (fun z n ↦ T n z) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_iff.mpr hT) measurable_snd, hmp.map_eq,
      (iIndepFun_iff_map_fun_eq_infinitePi_map hT).mp hindepT]
    congr 1; funext n; simp [← Measure.map_map (hT n) measurable_snd, hmp.map_eq]
  · change iIndepFun (fun n ↦ B n ∘ Prod.snd) P
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun n ↦ (hB n).comp measurable_snd),
      show (fun (q : Fin 4 × PlanarWalkSpace) (n : ℕ) ↦ (B n ∘ Prod.snd) q) =
        (fun z n ↦ B n z) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_iff.mpr hB) measurable_snd, hmp.map_eq,
      (iIndepFun_iff_map_fun_eq_infinitePi_map hB).mp hindepB]
    congr 1; funext n; simp [← Measure.map_map (hB n) measurable_snd, hmp.map_eq]
  · have hmT : Measurable (fun z n ↦ T n z) := measurable_pi_iff.mpr hT
    have hmB : Measurable (fun z n ↦ B n z) := measurable_pi_iff.mpr hB
    change ((fun z n ↦ T n z) ∘ Prod.snd) ⟂ᵢ[P] ((fun z n ↦ B n z) ∘ Prod.snd)
    rw [indepFun_iff_map_prod_eq_prod_map_map (hmT.comp measurable_snd).aemeasurable
      (hmB.comp measurable_snd).aemeasurable]
    change P.map ((fun z ↦ (fun n ↦ T n z, fun n ↦ B n z)) ∘ Prod.snd) =
      (P.map ((fun z n ↦ T n z) ∘ Prod.snd)).prod (P.map ((fun z n ↦ B n z) ∘ Prod.snd))
    rw [← Measure.map_map (hmT.prodMk hmB) measurable_snd,
      ← Measure.map_map hmT measurable_snd, ← Measure.map_map hmB measurable_snd, hmp.map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hmT.aemeasurable hmB.aemeasurable).mp hindepTB
  · filter_upwards [ae_cond_mem hj_meas, hmp.quasiMeasurePreserving.ae hae] with q hq hqt t
    have hqj : q.1 = j₀ := hq
    simp only [canonicalUncondPlanarX, canonicalUncondPlanarY, canonicalUncondPlanarPos,
      canonicalUncondPlanarDir, canonicalUncondPlanarCount, hqj]
    rcases hqt t with ⟨hxy, hD, hN⟩
    refine ⟨?_, hD, hN⟩
    rwa [← planarOrthoX_apply, ← planarOrthoY_apply]

private lemma measurable_canonicalUncondPlanarStripExitTime (L c lam x y : ℝ) :
    Measurable (canonicalUncondPlanarStripExitTime L c lam x y) := by
  refine measurable_strictFirstExitTime_of_isClosed (isClosed_horizontalStrip L)
    (fun q ↦ continuous_planarOrthoPos x y c lam q.1 q.2) fun t ↦ ?_
  have heq : canonicalUncondPlanarPos x y c lam t = fun q ↦
      if q.1 = 0 then planarOrthoPos x y c lam 0 t q.2
      else if q.1 = 1 then planarOrthoPos x y c lam 1 t q.2
      else if q.1 = 2 then planarOrthoPos x y c lam 2 t q.2
      else planarOrthoPos x y c lam 3 t q.2 := by
    ext ⟨j, z⟩ <;> fin_cases j <;> rfl
  rw [heq]
  have hm (j : Fin 4) : Measurable fun q : Fin 4 × PlanarWalkSpace ↦
      planarOrthoPos x y c lam j t q.2 :=
    ((measurable_planarOrthoPos_uncurry c lam j t).comp
      ((measurable_const : Measurable fun _ : PlanarWalkSpace ↦ (x, y)).prodMk
        measurable_id)).comp measurable_snd
  exact Measurable.ite (measurable_fst (measurableSet_singleton 0)) (hm 0)
    (Measurable.ite (measurable_fst (measurableSet_singleton 1)) (hm 1)
      (Measurable.ite (measurable_fst (measurableSet_singleton 2)) (hm 2) (hm 3)))

/-- Under `uncondPlanarProb`, the probability of exiting `horizontalStrip L` through the lower
boundary `{y = 0}` equals `planarStripLowerProbUncond L c lam x y` (`L609`). -/
theorem probReal_uncondPlanar_strip_lower_eq (L c lam x y : ℝ) :
    uncondPlanarProb.real {q | (canonicalUncondPlanarPos x y c lam
      ((canonicalUncondPlanarStripExitTime L c lam x y q).untopD 0) q).2 = 0} =
      planarStripLowerProbUncond L c lam x y := by
  let S : Set (Fin 4 × PlanarWalkSpace) := {q | (canonicalUncondPlanarPos x y c lam
    ((canonicalUncondPlanarStripExitTime L c lam x y q).untopD 0) q).2 = 0}
  have hS : MeasurableSet S := by
    let exitY : Fin 4 × PlanarWalkSpace → ℝ := fun q ↦
      (canonicalUncondPlanarPos x y c lam
        ((canonicalUncondPlanarStripExitTime L c lam x y q).untopD 0) q).2
    have hm (j : Fin 4) : Measurable fun q : Fin 4 × PlanarWalkSpace ↦
        (planarStripExitPos L c lam x y j q.2).2 :=
      (measurable_snd.comp (measurable_planarStripExitPos L c lam x y j)).comp measurable_snd
    have heq : exitY = fun q ↦
        if q.1 = 0 then (planarStripExitPos L c lam x y 0 q.2).2
        else if q.1 = 1 then (planarStripExitPos L c lam x y 1 q.2).2
        else if q.1 = 2 then (planarStripExitPos L c lam x y 2 q.2).2
        else (planarStripExitPos L c lam x y 3 q.2).2 := by
      ext ⟨j, z⟩; fin_cases j <;> simp [exitY, canonicalUncondPlanarStripExitTime,
        canonicalUncondPlanarPos, planarStripExitPos_apply, strictFirstExitTime_apply,
        canonicalPlanarStripExitTime_apply]
    have hexitY : Measurable exitY := by
      rw [heq]
      exact Measurable.ite (measurable_fst (measurableSet_singleton 0)) (hm 0)
        (Measurable.ite (measurable_fst (measurableSet_singleton 1)) (hm 1)
          (Measurable.ite (measurable_fst (measurableSet_singleton 2)) (hm 2) (hm 3)))
    exact hexitY (measurableSet_singleton 0)
  rw [measureReal_def, uncondPlanarProb_def, Measure.prod_apply hS, equiprobFin4Prob_def,
    lintegral_smul_measure, lintegral_add_measure, lintegral_add_measure, lintegral_add_measure]
  simp only [lintegral_dirac, smul_eq_mul]
  have hpre (j : Fin 4) : Prod.mk j ⁻¹' S =
      {z : PlanarWalkSpace | (planarStripExitPos L c lam x y j z).2 = 0} := by
    ext z; simp [S, canonicalUncondPlanarStripExitTime, canonicalUncondPlanarPos,
      planarStripExitPos_apply, strictFirstExitTime_apply, canonicalPlanarStripExitTime_apply]
  rw [hpre 0, hpre 1, hpre 2, hpre 3, ENNReal.toReal_mul, ENNReal.toReal_add
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩,
        measure_ne_top _ _⟩) (measure_ne_top _ _),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  simp only [planarStripLowerProbUncond_apply, planarStripLowerProb_apply, measureReal_def]
  ring

/-- Under `uncondPlanarProb`, the expected strip exit time equals
`planarStripMeanExitTimeUncond L c lam x y` (`\label{unchg}`). -/
theorem integral_uncondPlanar_strip_exitTime_eq (L c lam x y : ℝ)
    (hint : ∀ j₀ : Fin 4, Integrable (fun z ↦
      (((canonicalPlanarStripExitTime L c lam x y j₀ z).untopD 0 : ℝ≥0) : ℝ)) planarWalkProb) :
    ∫ q, (((canonicalUncondPlanarStripExitTime L c lam x y q).untopD 0 : ℝ≥0) : ℝ)
      ∂uncondPlanarProb = planarStripMeanExitTimeUncond L c lam x y := by
  let F : Fin 4 × PlanarWalkSpace → ℝ := fun q ↦
    (((canonicalUncondPlanarStripExitTime L c lam x y q).untopD 0 : ℝ≥0) : ℝ)
  have hF_meas : Measurable F :=
    ((measurable_canonicalUncondPlanarStripExitTime L c lam x y).untopD 0).coe_nnreal_real
  have hF_int : Integrable F uncondPlanarProb := by
    rw [uncondPlanarProb_def, integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun j ↦ ?_, Integrable.of_finite⟩
    have hj : (fun z ↦ F (j, z)) = fun z ↦
        (((canonicalPlanarStripExitTime L c lam x y j z).untopD 0 : ℝ≥0) : ℝ) := by
      ext z; simp [F, canonicalUncondPlanarStripExitTime, canonicalUncondPlanarPos,
        strictFirstExitTime_apply, canonicalPlanarStripExitTime_apply]
    exact hj ▸ hint j
  rw [uncondPlanarProb_def, integral_prod F hF_int, equiprobFin4Prob_def, integral_smul_measure,
    integral_add_measure (((integrable_dirac (by simp)).add_measure
      (integrable_dirac (by simp))).add_measure (integrable_dirac (by simp)))
      (integrable_dirac (by simp)),
    integral_add_measure ((integrable_dirac (by simp)).add_measure
      (integrable_dirac (by simp))) (integrable_dirac (by simp)),
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp only [integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    smul_eq_mul, planarStripMeanExitTimeUncond_apply, planarStripMeanExitTime_apply]
  have hslice (j : Fin 4) : (∫ z, F (j, z) ∂planarWalkProb) =
      ∫ z, (((canonicalPlanarStripExitTime L c lam x y j z).untopD 0 : ℝ≥0) : ℝ)
        ∂planarWalkProb := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp [F, canonicalUncondPlanarStripExitTime, canonicalUncondPlanarPos,
      strictFirstExitTime_apply, canonicalPlanarStripExitTime_apply]
  rw [hslice 0, hslice 1, hslice 2, hslice 3]
  ring

end EquiprobableFin4Uncond

end Papers.arxiv_2605_05430

end
