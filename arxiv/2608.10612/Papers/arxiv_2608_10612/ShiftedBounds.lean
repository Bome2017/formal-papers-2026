module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.SmearedObservables

import PaperLib.Probability.PointProcess.PoissonConfigMeasure

/-!
# Shifted Spatial Moment Bounds and Parameterized Measurability on `PhaseConfig`

Joint measurability of spatially shifted empirical 1-body and 2-body observables and uniform
spatial-shift `L²` particle-count / kinetic-energy domination on `PhaseConfig`, preparing
`SmearedConvergence.lean` and `EulerClosureWitness.lean` (`arXiv:2608.10612v1`, Section 1.2) under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.10612».measurable_phaseConfigShift_prod`:
  joint measurability of `(y, ω) ↦ phaseConfigShift y ω`.
* `Papers.«arxiv-2608.10612».aesm_oneBody_shifted_param`,
  `Papers.«arxiv-2608.10612».aesm_twoBody_shifted_param`:
  joint `volume.prod μ`-measurability of shifted 1-body and 2-body smeared integrands.
* `Papers.«arxiv-2608.10612».unif_shifted_oneBody_integrable_and_bound`,
  `Papers.«arxiv-2608.10612».unif_shifted_twoBody_integrable_and_bound`:
  shift-uniform `L¹(μ)` integrability and domination by `(1 + 729² max C_bd 0)` for 1-body
  cubic-velocity kernels and short-range 2-body linear-velocity kernels.

## Source correspondence

* `main.tex` (`arXiv:2608.10612v1`, Section 1.2, lines 284–378):
  uniform local-moment domination `(1.11)`–`(1.12)` under spatial translations for Theorem 1.1.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2608_10612

private lemma abs_coord3_le_sb (v : Space3) (α : Fin 3) : |v α| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v α

private lemma fin2_cases_sb (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma measurable_tsum_pts_prod_enn {X : Type*} [MeasurableSpace X]
    {g : X × (Space3 × Space3) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : X × PhaseConfig ↦ ∑' q : p.2.pts, g (p.1, q.1) := by
  let D (n : ℕ) : Set (Space3 × Space3) := Metric.closedBall 0 n
  have hm (n : ℕ) : Measurable fun p : X × PhaseConfig ↦
      ∑' q : p.2.pts, (D n).indicator (fun y ↦ g (p.1, y)) q.1 := by
    have hm0 := ProbabilityTheory.measurable_tsum_window_prod (X := X) (D := D n)
      Metric.isBounded_closedBall measurableSet_closedBall hg
    have heq : (fun p : X × PhaseConfig ↦
          ∑' q : p.2.pts, (D n).indicator (fun y ↦ g (p.1, y)) q.1) =
        fun p ↦ ∑' y : ↑(p.2.pts ∩ D n), g (p.1, y.1) := funext fun p ↦ by
      let e : ↑(p.2.pts ∩ D n) ≃ ↑{q : p.2.pts | q.1 ∈ D n} :=
        ⟨fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun q ↦ ⟨q.1.1, q.1.2, q.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hind : (fun q : p.2.pts ↦ (D n).indicator (fun y ↦ g (p.1, y)) q.1) =
          {q : p.2.pts | q.1 ∈ D n}.indicator fun q ↦ g (p.1, q.1) := by
        ext q; by_cases hq : q.1 ∈ D n <;> simp [Set.indicator, hq]
      rw [hind, ← tsum_subtype {q : p.2.pts | q.1 ∈ D n} fun q ↦ g (p.1, q.1), ← e.tsum_eq]
      rfl
    rw [heq]; exact hm0
  have heq : (fun p : X × PhaseConfig ↦ ∑' q : p.2.pts, g (p.1, q.1)) =
      fun p ↦ ⨆ n : ℕ, ∑' q : p.2.pts, (D n).indicator (fun y ↦ g (p.1, y)) q.1 := by
    ext ⟨a, ω⟩
    let _ : MeasurableSpace ω.pts := ⊤
    have hmon : Monotone fun n (q : ω.pts) ↦ (D n).indicator (fun y ↦ g (a, y)) q.1 :=
      fun m n hmn q ↦ Set.indicator_le_indicator_of_subset
        (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn)) (fun _ ↦ bot_le) q.1
    have hsup (q : ω.pts) : (⨆ n : ℕ, (D n).indicator (fun y ↦ g (a, y)) q.1) = g (a, q.1) := by
      refine le_antisymm (iSup_le fun n ↦ Set.indicator_le_self (D n) (fun y ↦ g (a, y)) q.1) ?_
      obtain ⟨n, hn⟩ := exists_nat_ge ‖q.1‖
      exact le_iSup_of_le n (by rw [indicator_of_mem (Metric.mem_closedBall.mpr
        (by simpa [dist_zero_right] using hn))])
    simp_rw [← MeasureTheory.lintegral_count]
    rw [← MeasureTheory.lintegral_iSup (fun _ ↦ Measurable.of_discrete) hmon]
    congr 1; ext q; exact (hsup q).symm
  rw [heq]; exact Measurable.iSup hm

private lemma measurable_oneBody_enn_sb {g : Space3 × Space3 → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun ω : PhaseConfig ↦ ∑' q : ω.pts, g q.1 :=
  (measurable_tsum_pts_prod_enn (X := Unit) (hg.comp measurable_snd)).comp
    ((measurable_const : Measurable fun _ : PhaseConfig ↦ ()).prodMk measurable_id)

/-- Joint measurability of `(y, ω) ↦ phaseConfigShift y ω` on `Space3 × PhaseConfig`. -/
@[fun_prop]
theorem measurable_phaseConfigShift_prod :
    Measurable fun p : Space3 × PhaseConfig ↦ phaseConfigShift p.1 p.2 := by
  classical
  rw [measurable_pointConfig_iff]; intro Λ hΛb hΛm
  let g : Space3 × (Space3 × Space3) → ℝ≥0∞ :=
    fun q ↦ if (q.2.1 - q.1, q.2.2) ∈ Λ then 1 else 0
  have hg : Measurable g := by
    have hs : MeasurableSet {q : Space3 × (Space3 × Space3) | (q.2.1 - q.1, q.2.2) ∈ Λ} :=
      hΛm.preimage (((measurable_fst.comp measurable_snd).sub measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))
    exact measurable_const.ite hs measurable_const
  have hm_tsum := measurable_tsum_pts_prod_enn hg
  have hts_eq : ∀ y : Space3, ∀ ω : PhaseConfig,
      (∑' q : ω.pts, g (y, q.1)) = (((phaseConfigShift y ω).pts ∩ Λ).ncard : ℝ≥0∞) := by
    intro y ω
    let S : Set ω.pts := {q : ω.pts | (q.1.1 - y, q.1.2) ∈ Λ}
    have hfin0 : ((phaseConfigShift y ω).pts ∩ Λ).Finite := (phaseConfigShift y ω).finite_inter hΛb
    have : Finite ↑((phaseConfigShift y ω).pts ∩ Λ) := hfin0.to_subtype
    have hfinS : S.Finite := by
      let f_emb : ↑((phaseConfigShift y ω).pts ∩ Λ) → S := fun r ↦
        ⟨⟨(r.1.1 + y, r.1.2), mem_pts_phaseConfigShift.mp r.2.1⟩, by
          change (r.1.1 + y - y, r.1.2) ∈ Λ
          rw [add_sub_cancel_right]; exact r.2.2⟩
      have hf_surj : Function.Surjective f_emb := fun q ↦
        ⟨⟨(q.1.1.1 - y, q.1.1.2), mem_pts_phaseConfigShift.mpr
          (by change (q.1.1.1 - y + y, q.1.1.2) ∈ ω.pts
              rw [sub_add_cancel]; exact q.1.2), q.2⟩,
         Subtype.ext (Subtype.ext (Prod.ext (sub_add_cancel _ _) rfl))⟩
      exact Set.finite_coe_iff.mp (Finite.of_surjective f_emb hf_surj)
    have hS_eq : ((phaseConfigShift y ω).pts ∩ Λ).ncard = hfinS.toFinset.card := by
      let e : hfinS.toFinset ≃ hfin0.toFinset :=
        ⟨fun q ↦ ⟨(q.1.1.1 - y, q.1.1.2), hfin0.mem_toFinset.mpr ⟨mem_pts_phaseConfigShift.mpr
            (by change (q.1.1.1 - y + y, q.1.1.2) ∈ ω.pts
                rw [sub_add_cancel]; exact q.1.2), hfinS.mem_toFinset.mp q.2⟩⟩,
         fun r ↦ ⟨⟨(r.1.1 + y, r.1.2), mem_pts_phaseConfigShift.mp (hfin0.mem_toFinset.mp r.2).1⟩,
            hfinS.mem_toFinset.mpr (by
              change (r.1.1 + y - y, r.1.2) ∈ Λ
              rw [add_sub_cancel_right]; exact (hfin0.mem_toFinset.mp r.2).2)⟩,
         fun q ↦ Subtype.ext (Subtype.ext (Prod.ext (sub_add_cancel _ _) rfl)),
         fun r ↦ Subtype.ext (Prod.ext (add_sub_cancel_right _ _) rfl)⟩
      rw [Set.ncard_eq_toFinset_card _ hfin0, ← Fintype.card_coe, ← Fintype.card_coe]
      exact (Fintype.card_congr e).symm
    have hts : (∑' q : ω.pts, g (y, q.1)) = (hfinS.toFinset.card : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := hfinS.toFinset) fun q hq ↦ by
        dsimp only [g]; split_ifs with h
        · exact absurd (hfinS.mem_toFinset.mpr h) hq
        · rfl]
      calc ∑ q ∈ hfinS.toFinset, g (y, q.1)
          = ∑ _q ∈ hfinS.toFinset, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun q hq ↦ by
              dsimp only [g]; split_ifs with h
              · rfl
              · exact absurd (hfinS.mem_toFinset.mp hq) h
        _ = (hfinS.toFinset.card : ℝ≥0∞) := by simp
    rw [hts, hS_eq]
  intro s _
  have hpre : (fun p : Space3 × PhaseConfig ↦ ((phaseConfigShift p.1 p.2).pts ∩ Λ).ncard) ⁻¹' s =
      ⋃ k ∈ s, (fun p : Space3 × PhaseConfig ↦ ∑' q : p.2.pts, g (p.1, q.1)) ⁻¹' {(k : ℝ≥0∞)} := by
    ext ⟨y, ω⟩
    simp only [mem_preimage, mem_iUnion, mem_singleton_iff, exists_prop, hts_eq, Nat.cast_inj]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨k, hk, hEq⟩; exact hEq ▸ hk
  rw [hpre]
  exact MeasurableSet.biUnion s.to_countable fun k _ ↦ hm_tsum (measurableSet_singleton (k : ℝ≥0∞))

private def sigmaErase2SB (ω : PhaseConfig) :
    (Σ p : ω.pts, (ω.erasePt p.1).pts) ≃ distinctTuples 2 ω.pts where
  toFun z := ⟨pairTuple z.1.1 z.2.1, mem_distinctTuples_iff.mpr
    ⟨fun i j hij ↦ by
      have hz : z.2.1 ∈ ω.pts \ {z.1.1} := by simpa [PointConfig.pts_erasePt] using z.2.2
      rcases fin2_cases_sb i with rfl | rfl <;> rcases fin2_cases_sb j with rfl | rfl
      · rfl
      · rw [pairTuple_zero, pairTuple_one] at hij; exact absurd hij.symm hz.2
      · rw [pairTuple_zero, pairTuple_one] at hij; exact absurd hij hz.2
      · rfl,
     by
      have hz : z.2.1 ∈ ω.pts \ {z.1.1} := by simpa [PointConfig.pts_erasePt] using z.2.2
      rintro _ ⟨i, rfl⟩; rcases fin2_cases_sb i with rfl | rfl
      · rw [pairTuple_zero]; exact z.1.2
      · rw [pairTuple_one]; exact hz.1⟩⟩
  invFun u := ⟨⟨u.1 0, (mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩⟩,
    ⟨u.1 1, by rw [PointConfig.pts_erasePt]; exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨1, rfl⟩,
      fun h ↦ absurd ((mem_distinctTuples_iff.mp u.2).1 h) (by decide)⟩⟩⟩
  left_inv z := by
    rcases z with ⟨p, q⟩
    have h0 : pairTuple p.1 q.1 0 = p.1 := pairTuple_zero p.1 q.1
    refine Sigma.ext (Subtype.ext h0) ?_
    rw [Subtype.heq_iff_coe_eq]
    · exact pairTuple_one p.1 q.1
    · intro x; dsimp only; rw [h0]
  right_inv u := Subtype.ext (funext fun i ↦ by
    rcases fin2_cases_sb i with rfl | rfl
    · exact pairTuple_zero _ _
    · exact pairTuple_one _ _)

private lemma measurable_twoBody_param_enn {X : Type*} [MeasurableSpace X]
    {g : X × (Space3 × Space3) × (Space3 × Space3) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : X × PhaseConfig ↦
      ∑' u : distinctTuples 2 p.2.pts, g (p.1, u.1 0, u.1 1) := by
  let row : (X × (Space3 × Space3)) × PhaseConfig → ℝ≥0∞ :=
    fun q ↦ ∑' b : q.2.pts, g (q.1.1, q.1.2, b.1)
  have hrow : Measurable row := measurable_tsum_pts_prod_enn
    (hg.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  let row' : (X × PhaseConfig) × (Space3 × Space3) → ℝ≥0∞ :=
    fun q ↦ row ((q.1.1, q.2), q.1.2.erasePt q.2)
  have hrow' : Measurable row' := hrow.comp
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (ProbabilityTheory.measurable_erasePt_pair.comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  have heq : (fun p : X × PhaseConfig ↦
        ∑' u : distinctTuples 2 p.2.pts, g (p.1, u.1 0, u.1 1)) =
      fun p ↦ ∑' a : p.2.pts, row' (p, a.1) := funext fun ⟨x, ω⟩ ↦ by
    rw [← (sigmaErase2SB ω).tsum_eq fun u ↦ g (x, u.1 0, u.1 1), tsum_sigma']
    refine tsum_congr fun a ↦ tsum_congr fun b ↦ ?_
    have hto : (sigmaErase2SB ω ⟨a, b⟩).1 = pairTuple a.1 b.1 := rfl
    dsimp only [row', row]; rw [hto, pairTuple_zero, pairTuple_one]
  rw [heq]
  exact (measurable_tsum_pts_prod_enn hrow').comp (measurable_id.prodMk measurable_snd)

/-- Product-space `AEStronglyMeasurable` for parameterized shifted 1-body empirical observables. -/
theorem aesm_oneBody_shifted_param {μ : Measure PhaseConfig}
    {T₀ : PhaseConfig → PhaseConfig} (hT_meas : AEMeasurable T₀ μ)
    (hT_locFin : ∀ᵐ ω ∂μ, IsSpatiallyLocallyFinite (T₀ ω)) (ε : ℝ)
    {f : Space3 × (Space3 × Space3) → ℝ} (hf : Measurable f)
    (hsum : ∀ x ω, IsSpatiallyLocallyFinite ω → Summable fun p : ω.pts ↦ f (x, p.1)) :
    AEStronglyMeasurable (fun q : Space3 × PhaseConfig ↦
      oneBodyObs (fun p ↦ f (q.1, p)) (phaseConfigShift (ε⁻¹ • q.1) (T₀ q.2)))
      (volume.prod μ) := by
  have hm_pos := (measurable_tsum_pts_prod_enn (ENNReal.measurable_ofReal.comp
    ((measurable_const (a := (0 : ℝ))).max hf))).ennreal_toReal
  have hm_neg := (measurable_tsum_pts_prod_enn (ENNReal.measurable_ofReal.comp
    ((measurable_const (a := (0 : ℝ))).max hf.neg))).ennreal_toReal
  have hF : Measurable fun r : Space3 × PhaseConfig ↦
      (∑' q : r.2.pts, ENNReal.ofReal (max (0 : ℝ) (f (r.1, q.1)))).toReal -
        (∑' q : r.2.pts, ENNReal.ofReal (max (0 : ℝ) (-f (r.1, q.1)))).toReal :=
    hm_pos.sub hm_neg
  have hS_meas : AEMeasurable (fun q : Space3 × PhaseConfig ↦
      (q.1, phaseConfigShift (ε⁻¹ • q.1) (T₀ q.2))) (volume.prod μ) :=
    measurable_fst.aemeasurable.prodMk (measurable_phaseConfigShift_prod.comp_aemeasurable
      ((measurable_fst.const_smul ε⁻¹).aemeasurable.prodMk
        (hT_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)))
  refine (hF.comp_aemeasurable hS_meas).aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hT_locFin] with ⟨x, ω⟩ hω
  have hω' := isSpatiallyLocallyFinite_phaseConfigShift hω (ε⁻¹ • x)
  have hs := hsum x (phaseConfigShift (ε⁻¹ • x) (T₀ ω)) hω'
  have hsp : Summable fun q : (phaseConfigShift (ε⁻¹ • x) (T₀ ω)).pts ↦ max (0 : ℝ) (f (x, q.1)) :=
    hs.abs.of_nonneg_of_le (fun _ ↦ le_max_left _ _) fun q ↦ max_le (abs_nonneg _) (le_abs_self _)
  have hsn : Summable fun q : (phaseConfigShift (ε⁻¹ • x) (T₀ ω)).pts ↦
      max (0 : ℝ) (-f (x, q.1)) :=
    hs.abs.of_nonneg_of_le (fun _ ↦ le_max_left _ _) fun q ↦ max_le (abs_nonneg _) (neg_le_abs _)
  dsimp only [Function.comp_apply]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_left _ _) hsp,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ le_max_left _ _),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_left _ _) hsn,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ le_max_left _ _), ← hsp.tsum_sub hsn, oneBodyObs_def]
  exact tsum_congr fun q ↦ by rcases le_total 0 (f (x, q.1)) with h | h <;> simp [h]

/-- Product-space `AEStronglyMeasurable` for parameterized shifted 2-body empirical observables. -/
theorem aesm_twoBody_shifted_param {μ : Measure PhaseConfig}
    {T₀ : PhaseConfig → PhaseConfig} (hT_meas : AEMeasurable T₀ μ)
    (hT_locFin : ∀ᵐ ω ∂μ, IsSpatiallyLocallyFinite (T₀ ω)) (ε : ℝ)
    {f₂ : Space3 × (Fin 2 → Space3 × Space3) → ℝ} (hf₂ : Measurable f₂)
    (hsum : ∀ x ω, IsSpatiallyLocallyFinite ω →
      Summable fun u : distinctTuples 2 ω.pts ↦ f₂ (x, u.1)) :
    AEStronglyMeasurable (fun q : Space3 × PhaseConfig ↦
      twoBodyObs (fun u ↦ f₂ (q.1, u)) (phaseConfigShift (ε⁻¹ • q.1) (T₀ q.2)))
      (volume.prod μ) := by
  let g : Space3 × (Space3 × Space3) × (Space3 × Space3) → ℝ :=
    fun r ↦ f₂ (r.1, pairTuple r.2.1 r.2.2)
  have hg : Measurable g := hf₂.comp (measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦ by
    rcases fin2_cases_sb i with rfl | rfl
    · rw [show (fun x : Space3 × (Space3 × Space3) × Space3 × Space3 ↦ pairTuple x.2.1 x.2.2 0) =
        fun x ↦ x.2.1 from funext fun x ↦ pairTuple_zero _ _]
      exact measurable_fst.comp measurable_snd
    · rw [show (fun x : Space3 × (Space3 × Space3) × Space3 × Space3 ↦ pairTuple x.2.1 x.2.2 1) =
        fun x ↦ x.2.2 from funext fun x ↦ pairTuple_one _ _]
      exact measurable_snd.comp measurable_snd))
  have hm_pos := (measurable_twoBody_param_enn (ENNReal.measurable_ofReal.comp
    ((measurable_const (a := (0 : ℝ))).max hg))).ennreal_toReal
  have hm_neg := (measurable_twoBody_param_enn (ENNReal.measurable_ofReal.comp
    ((measurable_const (a := (0 : ℝ))).max hg.neg))).ennreal_toReal
  have hF : Measurable fun r : Space3 × PhaseConfig ↦ (1 / 2 : ℝ) *
      ((∑' u : distinctTuples 2 r.2.pts,
          ENNReal.ofReal (max (0 : ℝ) (g (r.1, u.1 0, u.1 1)))).toReal -
        (∑' u : distinctTuples 2 r.2.pts,
          ENNReal.ofReal (max (0 : ℝ) (-g (r.1, u.1 0, u.1 1)))).toReal) :=
    measurable_const.mul (hm_pos.sub hm_neg)
  have hS_meas : AEMeasurable (fun q : Space3 × PhaseConfig ↦
      (q.1, phaseConfigShift (ε⁻¹ • q.1) (T₀ q.2))) (volume.prod μ) :=
    measurable_fst.aemeasurable.prodMk (measurable_phaseConfigShift_prod.comp_aemeasurable
      ((measurable_fst.const_smul ε⁻¹).aemeasurable.prodMk
        (hT_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)))
  refine (hF.comp_aemeasurable hS_meas).aestronglyMeasurable.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hT_locFin] with ⟨x, ω⟩ hω
  have hω' := isSpatiallyLocallyFinite_phaseConfigShift hω (ε⁻¹ • x)
  have hu_eq : ∀ u : distinctTuples 2 (phaseConfigShift (ε⁻¹ • x) (T₀ ω)).pts,
      g (x, u.1 0, u.1 1) = f₂ (x, u.1) := fun u ↦ by
    dsimp only [g]; congr 2; refine funext fun i ↦ ?_
    rcases fin2_cases_sb i with rfl | rfl <;> simp
  have hs := (hsum x _ hω').congr fun u ↦ (hu_eq u).symm
  have hsp : Summable fun u : distinctTuples 2 (phaseConfigShift (ε⁻¹ • x) (T₀ ω)).pts ↦
      max (0 : ℝ) (g (x, u.1 0, u.1 1)) :=
    hs.abs.of_nonneg_of_le (fun _ ↦ le_max_left _ _) fun u ↦ max_le (abs_nonneg _) (le_abs_self _)
  have hsn : Summable fun u : distinctTuples 2 (phaseConfigShift (ε⁻¹ • x) (T₀ ω)).pts ↦
      max (0 : ℝ) (-g (x, u.1 0, u.1 1)) :=
    hs.abs.of_nonneg_of_le (fun _ ↦ le_max_left _ _) fun u ↦ max_le (abs_nonneg _) (neg_le_abs _)
  dsimp only [Function.comp_apply]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_left _ _) hsp,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ le_max_left _ _),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_left _ _) hsn,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ le_max_left _ _), ← hsp.tsum_sub hsn, twoBodyObs_def]
  congr 1; refine tsum_congr fun u ↦ ?_
  rw [← hu_eq u]; rcases le_total 0 (g (x, u.1 0, u.1 1)) with h | h <;> simp [h]

private def shiftedBallBox (y : Space3) : Finset (Fin 3 → ℤ) :=
  (latticeBallCover 0 2).image (fun δ ↦ nearestLattice3 y + δ)

private lemma shiftedBallBox_card_le (y : Space3) : (shiftedBallBox y).card ≤ 729 := by
  calc (shiftedBallBox y).card ≤ (latticeBallCover 0 2).card := Finset.card_image_le
    _ = (2 * ⌈‖(0 : Space3)‖ + 2 + 1⌉₊ + 1) ^ 3 := card_latticeBallCover_eq 0 2
    _ ≤ 729 := by norm_num

private lemma ball_unit_subset_shiftedBallBox (y : Space3) :
    Metric.ball y 1 ⊆ ⋃ w ∈ shiftedBallBox y, Metric.ball (latticePt3 w) 1 := by
  intro q hq; rw [Metric.mem_ball, dist_eq_norm] at hq
  refine mem_biUnion ?_ ?_ (x := nearestLattice3 q)
  · rw [Finset.mem_coe, shiftedBallBox, Finset.mem_image]
    refine ⟨nearestLattice3 q - nearestLattice3 y, ?_, add_sub_cancel _ _⟩
    rw [latticeBallCover_def, Fintype.mem_piFinset]; intro α; rw [Finset.mem_Icc]
    have htri : ‖q - latticePt3 (nearestLattice3 y)‖ ≤ 2 := by
      have h0 := norm_add_le (q - y) (y - latticePt3 (nearestLattice3 y))
      rw [sub_add_sub_cancel] at h0
      linarith [(norm_sub_nearestLattice3_le y).1, (norm_sub_nearestLattice3_le y).2]
    have h1 := abs_coord3_le_sb (q - latticePt3 (nearestLattice3 y)) α
    rw [PiLp.sub_apply, latticePt3_apply] at h1
    have hax : |(nearestLattice3 q α : ℝ) - q α| ≤ 1 / 2 := by
      have hfl := Int.floor_le (q α + 1 / 2)
      have hfl1 := Int.lt_floor_add_one (q α + 1 / 2)
      rw [nearestLattice3_apply, abs_le]; constructor <;> linarith
    have ht := abs_add_le ((nearestLattice3 q α : ℝ) - q α) (q α - (nearestLattice3 y α : ℝ))
    rw [show ((nearestLattice3 q α : ℝ) - q α) + (q α - (nearestLattice3 y α : ℝ)) =
      (nearestLattice3 q α : ℝ) - (nearestLattice3 y α : ℝ) by ring] at ht
    have hz : |((nearestLattice3 q - nearestLattice3 y) α : ℝ)| ≤
        (⌈‖(0 : Space3)‖ + 2 + 1⌉₊ : ℝ) := by
      rw [Pi.sub_apply, Int.cast_sub, norm_zero, zero_add]; linarith [Nat.le_ceil (2 + 1 : ℝ)]
    rw [abs_le] at hz; exact ⟨by exact_mod_cast hz.1, by exact_mod_cast hz.2⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_sub_nearestLattice3_le q).1.trans_lt (norm_sub_nearestLattice3_le q).2

private lemma shifted_ball_particle_and_energy_le {ω : PhaseConfig}
    (hω : IsSpatiallyLocallyFinite ω) (y z : Space3) :
    (ballParticleCount z (phaseConfigShift y ω)).toReal ≤
        ∑ w ∈ shiftedBallBox (z + y), (ballParticleCount (latticePt3 w) ω).toReal ∧
      (ballKineticEnergy z (phaseConfigShift y ω)).toReal ≤
        ∑ w ∈ shiftedBallBox (z + y), (ballKineticEnergy (latticePt3 w) ω).toReal := by
  classical
  have hω' := isSpatiallyLocallyFinite_phaseConfigShift hω y
  let e : (phaseConfigShift y ω).pts ≃ ω.pts :=
    ⟨fun p ↦ ⟨(p.1.1 + y, p.1.2), mem_pts_phaseConfigShift.mp p.2⟩,
     fun q ↦ ⟨(q.1.1 - y, q.1.2), mem_pts_phaseConfigShift.mpr
       (by change (q.1.1 - y + y, q.1.2) ∈ ω.pts; rw [sub_add_cancel]; exact q.2)⟩,
     fun p ↦ Subtype.ext (Prod.ext (add_sub_cancel_right _ _) rfl),
     fun q ↦ Subtype.ext (Prod.ext (sub_add_cancel _ _) rfl)⟩
  have hcov := ball_unit_subset_shiftedBallBox (z + y)
  have heqN : (ballParticleCount z (phaseConfigShift y ω)).toReal =
      ∑' q : ω.pts, (Metric.ball (z + y) 1).indicator (fun _ ↦ (1 : ℝ)) q.1.1 := by
    rw [ballParticleCount_toReal_eq_tsum hω' z, ← e.tsum_eq]
    refine tsum_congr fun q ↦ ?_
    have he1 : (e q).1.1 = q.1.1 + y := rfl
    rw [he1]
    by_cases h : q.1.1 ∈ Metric.ball z 1
    · have h' : q.1.1 + y ∈ Metric.ball (z + y) 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at h ⊢
        rwa [show q.1.1 + y - (z + y) = q.1.1 - z by abel]
      rw [indicator_of_mem h, indicator_of_mem h']
    · have h' : q.1.1 + y ∉ Metric.ball (z + y) 1 := fun hm ↦ h (by
        rw [Metric.mem_ball, dist_eq_norm] at hm ⊢
        rwa [show q.1.1 - z = q.1.1 + y - (z + y) by abel])
      rw [indicator_of_notMem h, indicator_of_notMem h']
  have heqI : (ballKineticEnergy z (phaseConfigShift y ω)).toReal =
      (1 / 2 : ℝ) * ∑' q : ω.pts,
        (Metric.ball (z + y) 1).indicator (fun _ ↦ ‖q.1.2‖ ^ 2) q.1.1 := by
    rw [ballKineticEnergy_toReal_eq_tsum hω' z, ← e.tsum_eq]; congr 1
    refine tsum_congr fun q ↦ ?_
    have he1 : (e q).1.1 = q.1.1 + y := rfl
    have he2 : (e q).1.2 = q.1.2 := rfl
    rw [he1, he2]
    by_cases h : q.1.1 ∈ Metric.ball z 1
    · have h' : q.1.1 + y ∈ Metric.ball (z + y) 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at h ⊢
        rwa [show q.1.1 + y - (z + y) = q.1.1 - z by abel]
      rw [indicator_of_mem h, indicator_of_mem h']
    · have h' : q.1.1 + y ∉ Metric.ball (z + y) 1 := fun hm ↦ h (by
        rw [Metric.mem_ball, dist_eq_norm] at hm ⊢
        rwa [show q.1.1 - z = q.1.1 + y - (z + y) by abel])
      rw [indicator_of_notMem h, indicator_of_notMem h']
  have hsum_le : ∀ g : Space3 × Space3 → ℝ, (∀ p, 0 ≤ g p) →
      (∑' q : ω.pts, (Metric.ball (z + y) 1).indicator (fun _ ↦ g q.1) q.1.1) ≤
        ∑ w ∈ shiftedBallBox (z + y),
          ∑' q : ω.pts, (Metric.ball (latticePt3 w) 1).indicator (fun _ ↦ g q.1) q.1.1 := by
    intro g hg
    let S0 := (Set.Finite.of_finite_image (s := {q : ω.pts | q.1.1 ∈ Metric.ball (z + y) 1})
      (f := Subtype.val) (((isSpatiallyLocallyFinite_iff.mp hω) Metric.isBounded_ball).subset
        (by rintro _ ⟨q, hq, rfl⟩; exact ⟨q.2, hq, trivial⟩)) Subtype.val_injective.injOn).toFinset
    have hs1 : ∀ q : ω.pts, (Metric.ball (z + y) 1).indicator (fun _ ↦ g q.1) q.1.1 ≤
        ∑ w ∈ shiftedBallBox (z + y),
          (Metric.ball (latticePt3 w) 1).indicator (fun _ ↦ g q.1) q.1.1 := fun q ↦ by
      by_cases hq : q.1.1 ∈ Metric.ball (z + y) 1
      · rw [indicator_of_mem hq]
        rcases mem_iUnion₂.mp (hcov hq) with ⟨w₀, hw₀, hqw⟩
        calc g q.1 = (Metric.ball (latticePt3 w₀) 1).indicator (fun _ ↦ g q.1) q.1.1 :=
              (indicator_of_mem hqw (fun _ ↦ g q.1)).symm
          _ ≤ ∑ w ∈ shiftedBallBox (z + y),
                (Metric.ball (latticePt3 w) 1).indicator (fun _ ↦ g q.1) q.1.1 :=
              Finset.single_le_sum
                (f := fun w ↦ (Metric.ball (latticePt3 w) 1).indicator (fun _ ↦ g q.1) q.1.1)
                (fun w _ ↦ indicator_nonneg (fun _ _ ↦ hg _) _) (Finset.mem_coe.mp hw₀)
      · rw [indicator_of_notMem hq]
        exact Finset.sum_nonneg fun w _ ↦ indicator_nonneg (fun _ _ ↦ hg _) _
    have hsum0 : ∀ w, Summable fun q : ω.pts ↦
        (Metric.ball (latticePt3 w) 1).indicator (fun _ ↦ g q.1) q.1.1 := fun w ↦ by
      let Sw := (Set.Finite.of_finite_image
        (s := {q : ω.pts | q.1.1 ∈ Metric.ball (latticePt3 w) 1}) (f := Subtype.val)
        (((isSpatiallyLocallyFinite_iff.mp hω) Metric.isBounded_ball).subset
          (by rintro _ ⟨q, hq, rfl⟩; exact ⟨q.2, hq, trivial⟩))
        Subtype.val_injective.injOn).toFinset
      exact summable_of_ne_finset_zero (s := Sw) fun q hq ↦ by
        rw [indicator_of_notMem]; simpa [Sw] using hq
    have hsum_L : Summable fun q : ω.pts ↦
        (Metric.ball (z + y) 1).indicator (fun _ ↦ g q.1) q.1.1 :=
      summable_of_ne_finset_zero (s := S0) fun q hq ↦ by
        rw [indicator_of_notMem]; simpa [S0] using hq
    rw [← Summable.tsum_finsetSum (fun w _ ↦ hsum0 w)]
    exact hsum_L.tsum_le_tsum hs1 (summable_sum fun w _ ↦ hsum0 w)
  refine ⟨?_, ?_⟩
  · rw [heqN]
    simpa [ballParticleCount_toReal_eq_tsum hω] using
      hsum_le (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
  · rw [heqI]
    calc (1 / 2 : ℝ) * ∑' q : ω.pts,
          (Metric.ball (z + y) 1).indicator (fun _ ↦ ‖q.1.2‖ ^ 2) q.1.1
        ≤ (1 / 2 : ℝ) * ∑ w ∈ shiftedBallBox (z + y), ∑' q : ω.pts,
            (Metric.ball (latticePt3 w) 1).indicator (fun _ ↦ ‖q.1.2‖ ^ 2) q.1.1 :=
          mul_le_mul_of_nonneg_left (hsum_le (fun p ↦ ‖p.2‖ ^ 2) (fun _ ↦ sq_nonneg _))
            (by positivity)
      _ = ∑ w ∈ shiftedBallBox (z + y), (ballKineticEnergy (latticePt3 w) ω).toReal := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ ↦ (ballKineticEnergy_toReal_eq_tsum hω _).symm

private lemma aesm_ballParticleCount_sq_add_kinetic_sq {μ : Measure PhaseConfig}
    {T' : PhaseConfig → PhaseConfig} (hT' : AEMeasurable T' μ) (z : Space3) :
    AEStronglyMeasurable (fun ω ↦
      (ballParticleCount z (T' ω)).toReal ^ 2 +
        (ballKineticEnergy z (T' ω)).toReal ^ 2) μ :=
  ((((measurable_ballParticleCount z).ennreal_toReal.pow_const 2).add
    ((measurable_ballKineticEnergy z).ennreal_toReal.pow_const 2)).comp_aemeasurable
    hT').aestronglyMeasurable

private lemma shifted_L2_integrable_and_bound {μ : Measure PhaseConfig}
    {T : PhaseConfig → PhaseConfig} (hT_meas : AEMeasurable T μ)
    (hT_locFin : ∀ᵐ ω ∂μ, IsSpatiallyLocallyFinite (T ω)) {C_bd : ℝ}
    (hL2_int : ∀ z : Fin 3 → ℤ, Integrable (fun ω ↦
      (ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) μ)
    (hL2_bd : ∀ z : Fin 3 → ℤ, ∫ ω,
      ((ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) ∂μ ≤ C_bd)
    (y : Space3) :
    (∀ z : Fin 3 → ℤ, Integrable (fun ω ↦
      (ballParticleCount (latticePt3 z) (phaseConfigShift y (T ω))).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (phaseConfigShift y (T ω))).toReal ^ 2) μ) ∧
      ∀ z : Fin 3 → ℤ, ∫ ω,
        ((ballParticleCount (latticePt3 z) (phaseConfigShift y (T ω))).toReal ^ 2 +
          (ballKineticEnergy (latticePt3 z) (phaseConfigShift y (T ω))).toReal ^ 2) ∂μ ≤
        729 ^ 2 * max C_bd 0 := by
  have hT' : AEMeasurable (fun ω ↦ phaseConfigShift y (T ω)) μ :=
    (measurable_phaseConfigShift y).comp_aemeasurable hT_meas
  have hdom : ∀ z : Fin 3 → ℤ,
      let G := shiftedBallBox (latticePt3 z + y)
      Integrable (fun ω ↦ 729 * ∑ w ∈ G, ((ballParticleCount (latticePt3 w) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 w) (T ω)).toReal ^ 2)) μ := fun z ↦
    (integrable_finsetSum (shiftedBallBox (latticePt3 z + y)) fun w _ ↦ hL2_int w).const_mul 729
  have hpt : ∀ z : Fin 3 → ℤ, ∀ᵐ ω ∂μ,
      ‖(ballParticleCount (latticePt3 z) (phaseConfigShift y (T ω))).toReal ^ 2 +
          (ballKineticEnergy (latticePt3 z) (phaseConfigShift y (T ω))).toReal ^ 2‖ ≤
        729 * ∑ w ∈ shiftedBallBox (latticePt3 z + y),
          ((ballParticleCount (latticePt3 w) (T ω)).toReal ^ 2 +
            (ballKineticEnergy (latticePt3 w) (T ω)).toReal ^ 2) := fun z ↦ by
    filter_upwards [hT_locFin] with ω hω
    let G := shiftedBallBox (latticePt3 z + y)
    have hnn : 0 ≤ (ballParticleCount (latticePt3 z) (phaseConfigShift y (T ω))).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (phaseConfigShift y (T ω))).toReal ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    obtain ⟨hN, hI⟩ := shifted_ball_particle_and_energy_le hω y (latticePt3 z)
    have hN2 : (ballParticleCount (latticePt3 z) (phaseConfigShift y (T ω))).toReal ^ 2 ≤
        729 * ∑ w ∈ G, (ballParticleCount (latticePt3 w) (T ω)).toReal ^ 2 := by
      have h1 := pow_le_pow_left₀ ENNReal.toReal_nonneg hN 2
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq G (fun _ ↦ (1 : ℝ))
        (fun w ↦ (ballParticleCount (latticePt3 w) (T ω)).toReal)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
      have hG : (G.card : ℝ) ≤ 729 := by exact_mod_cast shiftedBallBox_card_le (latticePt3 z + y)
      calc _ ≤ (∑ w ∈ G, (ballParticleCount (latticePt3 w) (T ω)).toReal) ^ 2 := h1
        _ ≤ (G.card : ℝ) * ∑ w ∈ G, (ballParticleCount (latticePt3 w) (T ω)).toReal ^ 2 := h2
        _ ≤ 729 * ∑ w ∈ G, (ballParticleCount (latticePt3 w) (T ω)).toReal ^ 2 :=
          mul_le_mul_of_nonneg_right hG (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hI2 : (ballKineticEnergy (latticePt3 z) (phaseConfigShift y (T ω))).toReal ^ 2 ≤
        729 * ∑ w ∈ G, (ballKineticEnergy (latticePt3 w) (T ω)).toReal ^ 2 := by
      have h1 := pow_le_pow_left₀ ENNReal.toReal_nonneg hI 2
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq G (fun _ ↦ (1 : ℝ))
        (fun w ↦ (ballKineticEnergy (latticePt3 w) (T ω)).toReal)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
      have hG : (G.card : ℝ) ≤ 729 := by exact_mod_cast shiftedBallBox_card_le (latticePt3 z + y)
      calc _ ≤ (∑ w ∈ G, (ballKineticEnergy (latticePt3 w) (T ω)).toReal) ^ 2 := h1
        _ ≤ (G.card : ℝ) * ∑ w ∈ G, (ballKineticEnergy (latticePt3 w) (T ω)).toReal ^ 2 := h2
        _ ≤ 729 * ∑ w ∈ G, (ballKineticEnergy (latticePt3 w) (T ω)).toReal ^ 2 :=
          mul_le_mul_of_nonneg_right hG (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc _ ≤ 729 * ∑ w ∈ G, (ballParticleCount (latticePt3 w) (T ω)).toReal ^ 2 +
          729 * ∑ w ∈ G, (ballKineticEnergy (latticePt3 w) (T ω)).toReal ^ 2 := add_le_add hN2 hI2
      _ = 729 * ∑ w ∈ G, ((ballParticleCount (latticePt3 w) (T ω)).toReal ^ 2 +
            (ballKineticEnergy (latticePt3 w) (T ω)).toReal ^ 2) := by
          simp_rw [Finset.sum_add_distrib, mul_add]
  refine ⟨fun z ↦ (hdom z).mono' (aesm_ballParticleCount_sq_add_kinetic_sq hT' _) (hpt z),
    fun z ↦ ?_⟩
  let G := shiftedBallBox (latticePt3 z + y)
  have hint_z := (hdom z).mono' (aesm_ballParticleCount_sq_add_kinetic_sq hT' _) (hpt z)
  have h1 := integral_mono_ae hint_z (hdom z) ((hpt z).mono fun _ h ↦
    (le_abs_self _).trans (Real.norm_eq_abs _ ▸ h))
  rw [integral_const_mul, integral_finsetSum G fun w _ ↦ hL2_int w] at h1
  have hsum : ∑ w ∈ G, ∫ ω, ((ballParticleCount (latticePt3 w) (T ω)).toReal ^ 2 +
      (ballKineticEnergy (latticePt3 w) (T ω)).toReal ^ 2) ∂μ ≤ 729 * max C_bd 0 := by
    calc ∑ w ∈ G, ∫ ω, ((ballParticleCount (latticePt3 w) (T ω)).toReal ^ 2 +
          (ballKineticEnergy (latticePt3 w) (T ω)).toReal ^ 2) ∂μ
        ≤ ∑ _w ∈ G, max C_bd 0 :=
          Finset.sum_le_sum fun w _ ↦ (hL2_bd w).trans (le_max_left _ _)
      _ = (G.card : ℝ) * max C_bd 0 := by simp
      _ ≤ 729 * max C_bd 0 := mul_le_mul_of_nonneg_right
          (by exact_mod_cast shiftedBallBox_card_le _) (le_max_right _ _)
  calc _ ≤ 729 * (729 * max C_bd 0) :=
        h1.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = 729 ^ 2 * max C_bd 0 := by ring

/-- Shift-uniform `L¹(μ)` integrability and bound for 1-body empirical observables. -/
theorem unif_shifted_oneBody_integrable_and_bound {μ : Measure PhaseConfig}
    [IsProbabilityMeasure μ] {T : PhaseConfig → PhaseConfig} (hT_meas : AEMeasurable T μ)
    (hT_locFin : ∀ᵐ ω ∂μ, IsSpatiallyLocallyFinite (T ω)) {C_bd : ℝ}
    (hL2_int : ∀ z : Fin 3 → ℤ, Integrable (fun ω ↦
      (ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) μ)
    (hL2_bd : ∀ z : Fin 3 → ℤ, ∫ ω,
      ((ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) ∂μ ≤ C_bd)
    {R C : ℝ} (_hR : 0 < R) (hC : 0 ≤ C) {f : Space3 × Space3 → ℝ} (hf : Measurable f)
    (hf_supp : ∀ q v, R ≤ ‖q‖ → f (q, v) = 0)
    (hf_bd : ∀ q v, |f (q, v)| ≤ C * (1 + ‖v‖ ^ 3)) (y : Space3) :
    let T' : PhaseConfig → PhaseConfig := fun ω ↦ phaseConfigShift y (T ω)
    Integrable (fun ω ↦ oneBodyObs f (T' ω)) μ ∧
      ∫ ω, ‖oneBodyObs f (T' ω)‖ ∂μ ≤
        C * (8 * ((2 * ⌈R + 2⌉₊ + 1 : ℝ) ^ 3) * (1 + 729 ^ 2 * max C_bd 0)) := by
  intro T'
  have hT' : AEMeasurable T' μ := (measurable_phaseConfigShift y).comp_aemeasurable hT_meas
  have hlf' : ∀ᵐ ω ∂μ, IsSpatiallyLocallyFinite (T' ω) :=
    hT_locFin.mono fun _ hω ↦ isSpatiallyLocallyFinite_phaseConfigShift hω y
  obtain ⟨hL2'_int, hL2'_bd⟩ := shifted_L2_integrable_and_bound hT_meas hT_locFin hL2_int hL2_bd y
  obtain ⟨hdom_int, hdom_bd⟩ := integrable_ball_one_plus_cube hT' hlf' hL2'_int hL2'_bd 0 R
  have haesm : AEStronglyMeasurable (fun ω ↦ oneBodyObs f (T' ω)) μ := by
    have hloc := (measurable_oneBody_enn_sb (ENNReal.measurable_ofReal.comp
      ((measurable_const (a := (0 : ℝ))).max hf))).ennreal_toReal
    have hloc2 := (measurable_oneBody_enn_sb (ENNReal.measurable_ofReal.comp
      ((measurable_const (a := (0 : ℝ))).max hf.neg))).ennreal_toReal
    refine ((hloc.sub hloc2).comp_aemeasurable hT').aestronglyMeasurable.congr ?_
    filter_upwards [hlf'] with ω hω
    let S := (Set.Finite.of_finite_image (s := {q : (T' ω).pts | q.1.1 ∈ Metric.ball 0 R})
      (f := Subtype.val) (((isSpatiallyLocallyFinite_iff.mp hω) Metric.isBounded_ball).subset
        (by rintro _ ⟨q, hq, rfl⟩; exact ⟨q.2, hq, trivial⟩)) Subtype.val_injective.injOn).toFinset
    have hs : Summable fun q : (T' ω).pts ↦ f q.1 :=
      summable_of_ne_finset_zero (s := S) fun q hq ↦ hf_supp q.1.1 q.1.2
        (by simpa [S, Metric.mem_ball, dist_zero_right, not_lt] using hq)
    have hsp : Summable fun q : (T' ω).pts ↦ max (0 : ℝ) (f q.1) :=
      hs.abs.of_nonneg_of_le (fun _ ↦ le_max_left _ _) fun q ↦ max_le (abs_nonneg _) (le_abs_self _)
    have hsn : Summable fun q : (T' ω).pts ↦ max (0 : ℝ) (-f q.1) :=
      hs.abs.of_nonneg_of_le (fun _ ↦ le_max_left _ _) fun q ↦ max_le (abs_nonneg _) (neg_le_abs _)
    dsimp only [Function.comp_apply, Pi.sub_apply, Pi.neg_apply]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_left _ _) hsp,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ le_max_left _ _),
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_left _ _) hsn,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ le_max_left _ _), ← hsp.tsum_sub hsn,
      oneBodyObs_def]
    exact tsum_congr fun q ↦ by rcases le_total 0 (f q.1) with h | h <;> simp [h]
  have hle : ∀ᵐ ω ∂μ, ‖oneBodyObs f (T' ω)‖ ≤
      C * ∑' p : (T' ω).pts, (Metric.ball 0 R).indicator (fun _ ↦ 1 + ‖p.1.2‖ ^ 3) p.1.1 := by
    filter_upwards [hlf'] with ω hω
    let S := (Set.Finite.of_finite_image (s := {q : (T' ω).pts | q.1.1 ∈ Metric.ball 0 R})
      (f := Subtype.val) (((isSpatiallyLocallyFinite_iff.mp hω) Metric.isBounded_ball).subset
        (by rintro _ ⟨q, hq, rfl⟩; exact ⟨q.2, hq, trivial⟩)) Subtype.val_injective.injOn).toFinset
    have hs : Summable fun q : (T' ω).pts ↦ f q.1 :=
      summable_of_ne_finset_zero (s := S) fun q hq ↦ hf_supp q.1.1 q.1.2
        (by simpa [S, Metric.mem_ball, dist_zero_right, not_lt] using hq)
    have hsi : Summable fun q : (T' ω).pts ↦
        (Metric.ball 0 R).indicator (fun _ ↦ 1 + ‖q.1.2‖ ^ 3) q.1.1 :=
      summable_of_ne_finset_zero (s := S) fun q hq ↦ by
        rw [indicator_of_notMem]; simpa [S] using hq
    rw [oneBodyObs_def, Real.norm_eq_abs]
    calc |∑' p : (T' ω).pts, f p.1| ≤ ∑' p : (T' ω).pts, |f p.1| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
      _ ≤ ∑' p : (T' ω).pts, C * (Metric.ball 0 R).indicator (fun _ ↦ 1 + ‖p.1.2‖ ^ 3) p.1.1 := by
          refine hs.abs.tsum_le_tsum (fun p ↦ ?_) (hsi.mul_left C)
          by_cases hp : p.1.1 ∈ Metric.ball 0 R
          · rw [indicator_of_mem hp]; exact hf_bd p.1.1 p.1.2
          · rw [indicator_of_notMem hp, mul_zero,
              hf_supp p.1.1 p.1.2 (by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hp),
              abs_zero]
      _ = C * ∑' p : (T' ω).pts,
            (Metric.ball 0 R).indicator (fun _ ↦ 1 + ‖p.1.2‖ ^ 3) p.1.1 := tsum_mul_left
  have hint := (hdom_int.const_mul C).mono' haesm hle
  refine ⟨hint, ?_⟩
  have hm := integral_mono_ae hint.norm (hdom_int.const_mul C) hle
  rw [integral_const_mul] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hdom_bd hC)

/-- Shift-uniform `L¹(μ)` integrability and bound for short-range 2-body empirical observables. -/
theorem unif_shifted_twoBody_integrable_and_bound {μ : Measure PhaseConfig}
    [IsProbabilityMeasure μ] {T : PhaseConfig → PhaseConfig} (hT_meas : AEMeasurable T μ)
    (hT_locFin : ∀ᵐ ω ∂μ, IsSpatiallyLocallyFinite (T ω)) {C_bd : ℝ}
    (hL2_int : ∀ z : Fin 3 → ℤ, Integrable (fun ω ↦
      (ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) μ)
    (hL2_bd : ∀ z : Fin 3 → ℤ, ∫ ω,
      ((ballParticleCount (latticePt3 z) (T ω)).toReal ^ 2 +
        (ballKineticEnergy (latticePt3 z) (T ω)).toReal ^ 2) ∂μ ≤ C_bd)
    {R R₀ C : ℝ} (_hR : 0 < R) (hR₀ : 0 < R₀) (hC : 0 ≤ C) {f₂ : (Fin 2 → Space3 × Space3) → ℝ}
    (hf₂ : Measurable f₂)
    (hf₂_supp : ∀ u : Fin 2 → Space3 × Space3,
      R ≤ ‖(u 0).1‖ ∨ R₀ ≤ ‖(u 0).1 - (u 1).1‖ → f₂ u = 0)
    (hf₂_bd : ∀ u : Fin 2 → Space3 × Space3, |f₂ u| ≤ C * (1 + ‖(u 0).2‖ + ‖(u 1).2‖))
    (y : Space3) :
    let T' : PhaseConfig → PhaseConfig := fun ω ↦ phaseConfigShift y (T ω)
    Integrable (fun ω ↦ twoBodyObs f₂ (T' ω)) μ ∧
      ∫ ω, ‖twoBodyObs f₂ (T' ω)‖ ∂μ ≤
        (1 / 2 : ℝ) * C * (6 * ((2 * ⌈R₀ + 3⌉₊ + 1 : ℝ) ^ 3) ^ 2 *
          ((2 * ⌈R + 2⌉₊ + 1 : ℝ) ^ 3) * (1 + 729 ^ 2 * max C_bd 0)) := by
  classical
  intro T'
  have hT' : AEMeasurable T' μ := (measurable_phaseConfigShift y).comp_aemeasurable hT_meas
  have hlf' : ∀ᵐ ω ∂μ, IsSpatiallyLocallyFinite (T' ω) :=
    hT_locFin.mono fun _ hω ↦ isSpatiallyLocallyFinite_phaseConfigShift hω y
  obtain ⟨hL2'_int, hL2'_bd⟩ := shifted_L2_integrable_and_bound hT_meas hT_locFin hL2_int hL2_bd y
  obtain ⟨hdom_int, hdom_bd⟩ := integrable_twoBody_shortRange hT' hlf' hL2'_int hL2'_bd 0 R hR₀
  have hs_two : ∀ ω : PhaseConfig, IsSpatiallyLocallyFinite ω →
      Summable fun u : distinctTuples 2 ω.pts ↦ f₂ u.1 := fun ω hω ↦ by
    have hfin := finite_distinctTuples 2 (isSpatiallyLocallyFinite_iff.mp hω
      (Metric.isBounded_ball (x := (0 : Space3)) (r := R + R₀ + 1)))
    have hsub : {u : distinctTuples 2 ω.pts | f₂ u.1 ≠ 0}.Finite :=
      Set.Finite.of_finite_image (f := Subtype.val) (hfin.subset (by
        rintro _ ⟨u, hu, rfl⟩
        have h0 : ‖(u.1 0).1‖ < R := by by_contra h; exact hu (hf₂_supp _ (Or.inl (not_lt.mp h)))
        have hd : ‖(u.1 0).1 - (u.1 1).1‖ < R₀ := by
          by_contra h; exact hu (hf₂_supp _ (Or.inr (not_lt.mp h)))
        have h1 : ‖(u.1 1).1‖ < R + R₀ + 1 := by
          have ht := norm_add_le ((u.1 1).1 - (u.1 0).1) (u.1 0).1
          rw [sub_add_cancel, norm_sub_rev] at ht; linarith
        refine mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp u.2).1, ?_⟩
        rintro _ ⟨i, rfl⟩; rcases fin2_cases_sb i with rfl | rfl
        · exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩,
            Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith), trivial⟩
        · exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨1, rfl⟩,
            Metric.mem_ball.mpr (by rw [dist_zero_right]; exact h1), trivial⟩))
        Subtype.val_injective.injOn
    exact summable_of_ne_finset_zero (s := hsub.toFinset) fun u hu ↦ by
      by_contra hne; exact hu (hsub.mem_toFinset.mpr hne)
  have haesm : AEStronglyMeasurable (fun ω ↦ twoBodyObs f₂ (T' ω)) μ := by
    let g : (Space3 × Space3) × (Space3 × Space3) → ℝ := fun p ↦ f₂ (pairTuple p.1 p.2)
    have hg : Measurable g := hf₂.comp (measurable_pi_iff.mpr fun i ↦ by
      rcases fin2_cases_sb i with rfl | rfl
      · rw [show (fun x : (Space3 × Space3) × (Space3 × Space3) ↦ pairTuple x.1 x.2 0) =
          Prod.fst from funext fun _ ↦ pairTuple_zero _ _]; exact measurable_fst
      · rw [show (fun x : (Space3 × Space3) × (Space3 × Space3) ↦ pairTuple x.1 x.2 1) =
          Prod.snd from funext fun _ ↦ pairTuple_one _ _]; exact measurable_snd)
    have hp_m := measurable_twoBody_param_enn (X := Unit)
      (ENNReal.measurable_ofReal.comp ((measurable_const (a := (0 : ℝ))).max
        (hg.comp measurable_snd)))
    have hn_m := measurable_twoBody_param_enn (X := Unit)
      (ENNReal.measurable_ofReal.comp ((measurable_const (a := (0 : ℝ))).max
        (hg.neg.comp measurable_snd)))
    have hm_pos : Measurable fun ω : PhaseConfig ↦ (∑' u : distinctTuples 2 ω.pts,
        ENNReal.ofReal (max (0 : ℝ) (g (u.1 0, u.1 1)))).toReal :=
      (hp_m.comp ((measurable_const : Measurable fun _ : PhaseConfig ↦ ()).prodMk
        measurable_id)).ennreal_toReal
    have hm_neg : Measurable fun ω : PhaseConfig ↦ (∑' u : distinctTuples 2 ω.pts,
        ENNReal.ofReal (max (0 : ℝ) (-g (u.1 0, u.1 1)))).toReal :=
      (hn_m.comp ((measurable_const : Measurable fun _ : PhaseConfig ↦ ()).prodMk
        measurable_id)).ennreal_toReal
    have hF : Measurable fun ω : PhaseConfig ↦ (1 / 2 : ℝ) *
        ((∑' u : distinctTuples 2 ω.pts, ENNReal.ofReal (max (0 : ℝ) (g (u.1 0, u.1 1)))).toReal -
          (∑' u : distinctTuples 2 ω.pts,
            ENNReal.ofReal (max (0 : ℝ) (-g (u.1 0, u.1 1)))).toReal) :=
      measurable_const.mul (hm_pos.sub hm_neg)
    refine (hF.comp_aemeasurable hT').aestronglyMeasurable.congr ?_
    filter_upwards [hlf'] with ω hω
    have hu_eq : ∀ u : distinctTuples 2 (T' ω).pts, g (u.1 0, u.1 1) = f₂ u.1 := fun u ↦ by
      dsimp only [g]; congr 1; refine funext fun i ↦ ?_
      rcases fin2_cases_sb i with rfl | rfl <;> simp
    have hs := (hs_two _ hω).congr fun u ↦ (hu_eq u).symm
    have hsp : Summable fun u : distinctTuples 2 (T' ω).pts ↦ max (0 : ℝ) (g (u.1 0, u.1 1)) :=
      hs.abs.of_nonneg_of_le (fun _ ↦ le_max_left _ _) fun u ↦ max_le (abs_nonneg _) (le_abs_self _)
    have hsn : Summable fun u : distinctTuples 2 (T' ω).pts ↦ max (0 : ℝ) (-g (u.1 0, u.1 1)) :=
      hs.abs.of_nonneg_of_le (fun _ ↦ le_max_left _ _) fun u ↦ max_le (abs_nonneg _) (neg_le_abs _)
    dsimp only [Function.comp_apply]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_left _ _) hsp,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ le_max_left _ _),
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ le_max_left _ _) hsn,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ le_max_left _ _), ← hsp.tsum_sub hsn,
      twoBodyObs_def]
    congr 1; refine tsum_congr fun u ↦ ?_
    rw [← hu_eq u]; rcases le_total 0 (g (u.1 0, u.1 1)) with h | h <;> simp [h]
  have hle : ∀ᵐ ω ∂μ, ‖twoBodyObs f₂ (T' ω)‖ ≤
      ((1 / 2 : ℝ) * C) * ∑' u : distinctTuples 2 (T' ω).pts, shortRangePairBound 0 R R₀ u.1 := by
    filter_upwards [hlf'] with ω hω
    have hs2 := hs_two (T' ω) hω
    have hss : Summable fun u : distinctTuples 2 (T' ω).pts ↦ shortRangePairBound 0 R R₀ u.1 := by
      have hfin := finite_distinctTuples 2 (isSpatiallyLocallyFinite_iff.mp hω
        (Metric.isBounded_ball (x := (0 : Space3)) (r := R + R₀ + 1)))
      have hsub : {u : distinctTuples 2 (T' ω).pts | shortRangePairBound 0 R R₀ u.1 ≠ 0}.Finite :=
        Set.Finite.of_finite_image (f := Subtype.val) (hfin.subset (by
          rintro _ ⟨u, hu, rfl⟩
          have hcond : (u.1 0).1 ∈ Metric.ball 0 R ∧ ‖(u.1 0).1 - (u.1 1).1‖ < R₀ := by
            by_contra hc; apply hu; rw [shortRangePairBound_def]; split_ifs; rfl
          have h0 : ‖(u.1 0).1‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hcond.1
          have h1 : ‖(u.1 1).1‖ < R + R₀ + 1 := by
            have ht := norm_add_le ((u.1 1).1 - (u.1 0).1) (u.1 0).1
            rw [sub_add_cancel, norm_sub_rev] at ht; linarith [hcond.2]
          refine mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp u.2).1, ?_⟩
          rintro _ ⟨i, rfl⟩; rcases fin2_cases_sb i with rfl | rfl
          · exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨0, rfl⟩,
              Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith), trivial⟩
          · exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨1, rfl⟩,
              Metric.mem_ball.mpr (by rw [dist_zero_right]; exact h1), trivial⟩))
          Subtype.val_injective.injOn
      exact summable_of_ne_finset_zero (s := hsub.toFinset) fun u hu ↦ by
        by_contra hne; exact hu (hsub.mem_toFinset.mpr hne)
    rw [twoBodyObs_def, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    have hts : |∑' u : distinctTuples 2 (T' ω).pts, f₂ u.1| ≤
        C * ∑' u : distinctTuples 2 (T' ω).pts, shortRangePairBound 0 R R₀ u.1 := by
      calc |∑' u : distinctTuples 2 (T' ω).pts, f₂ u.1|
          ≤ ∑' u : distinctTuples 2 (T' ω).pts, |f₂ u.1| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs2.norm
        _ ≤ ∑' u : distinctTuples 2 (T' ω).pts, C * shortRangePairBound 0 R R₀ u.1 := by
            refine hs2.abs.tsum_le_tsum (fun u ↦ ?_) (hss.mul_left C)
            by_cases hc : (u.1 0).1 ∈ Metric.ball 0 R ∧ ‖(u.1 0).1 - (u.1 1).1‖ < R₀
            · rw [shortRangePairBound_def]; split_ifs; exact hf₂_bd u.1
            · have hc' : R ≤ ‖(u.1 0).1‖ ∨ R₀ ≤ ‖(u.1 0).1 - (u.1 1).1‖ := by
                rwa [not_and_or, Metric.mem_ball, dist_zero_right, not_lt, not_lt] at hc
              rw [hf₂_supp u.1 hc', abs_zero, shortRangePairBound_def]; split_ifs; rw [mul_zero]
        _ = C * _ := tsum_mul_left
    calc (1 / 2 : ℝ) * |∑' u : distinctTuples 2 (T' ω).pts, f₂ u.1|
        ≤ (1 / 2 : ℝ) * (C * _) := mul_le_mul_of_nonneg_left hts (by positivity)
      _ = ((1 / 2 : ℝ) * C) * _ := by ring
  have hint := (hdom_int.const_mul ((1 / 2 : ℝ) * C)).mono' haesm hle
  refine ⟨hint, ?_⟩
  have hm := integral_mono_ae hint.norm (hdom_int.const_mul ((1 / 2 : ℝ) * C)) hle
  rw [integral_const_mul] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hdom_bd (by positivity))

end Papers.arxiv_2608_10612
