module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, Daniel Stiebel, "When does
   admission control reduce congestion? A stochastic ordering approach", arXiv:2607.29439,
   https://arxiv.org/abs/2607.29439. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29439.CouplingServiceValidity

/-!
# Coupling Validity and Theorem 3

Completes Section 6.2 and Section 5.2 (Theorem 3) of `arXiv:2607.29439` (`SyS.tex`, lines
1359–1364, 1546–1826) under standard Lean axioms on arbitrary measurable sample spaces and Borel
customer-type spaces (pathwise stopped-workload dominance is proved in
`Papers.arxiv_2607_29439.CouplingDominance`):

1. Verification of **(Â1)** (`cplA1`), **(Â4)** (`cplA4`), **(Â5)** (`cplA5`), and **(Â3)**
   (`cplA3`) and construction of `coupledControlledModel`.
2. Verification of the identical arrival-epoch law, policy agreement, and a.s. stopped-workload
   dominance of `coupledControlledModel`.
3. Theorem 3 (`isInitiallyBusyPeriodEffective_of_typeIndep`) and its expected busy-period
   corollary (`lintegral_hitZero_le_of_typeIndep`).

## Main declarations

- `coupledControlledModel`, `coupledControlledModel_hasSameArrivalLaw`,
  `coupledControlledModel_policy_eq`, `coupledControlledModel_stoppedWorkload_le_ae`.
- `isInitiallyBusyPeriodEffective_of_typeIndep`, `lintegral_hitZero_le_of_typeIndep`.

## Source correspondence

References point to `SyS.tex` (`arXiv:2607.29439v1`):
- Section 6.2 coupling validity **(Â0)**–**(Â5)** (`SyS.tex`, lines 1546–1826):
  `coupledControlledModel`, `coupledControlledModel_hasSameArrivalLaw`,
  `coupledControlledModel_policy_eq`.
- Section 5.2 Theorem 3 (`SyS.tex`, lines 1359–1364): `isInitiallyBusyPeriodEffective_of_typeIndep`,
  `lintegral_hitZero_le_of_typeIndep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_29439

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

section CouplingValidity

variable {Ω : Type*} [MeasurableSpace Ω]
  {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
  {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
  {Φ : YType → ℝ≥0 → Bool} {x : ℝ}

private lemma cplA1 (B : BaselineModel Ω YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ k, Measurable (g k))
    {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀) (n : ℕ)
    ⦃E : Set (CouplingSpace Ω YType)⦄
    (hE : MeasurableSet[ctrlTypePastSigma (fun k ωc ↦ B.T k ωc.1) (cplY B g) (cplS B g) hatZ n] E)
    ⦃M : Set YType⦄ (hM : MeasurableSet M) :
    couplingMeasure B Ψ₀ (E ∩ cplY B g n ⁻¹' M) = couplingMeasure B Ψ₀ E * H M := by
  classical
  have := B.isProb; have := B.hH
  have hprobΨ₀ := isProbabilityMeasure_psi0 B hΨ₀
  have := isProbabilityMeasure_couplingMeasure B Ψ₀
  rcases nonEmpty_of_prob_H B with ⟨y₀⟩
  let DomQ1 := (ℕ → ℝ≥0) × (Fin n → ℝ) × (Fin n → YType)
  let Q₁ : Ω → DomQ1 :=
    fun ω ↦ (fun k ↦ B.T k ω, fun j : Fin n ↦ B.S j.1 ω, fun j : Fin n ↦ B.Y j.1 ω)
  have hQ₁_meas : Measurable Q₁ :=
    (measurable_pi_iff.mpr B.hT_meas).prodMk ((measurable_pi_iff.mpr fun j : Fin n ↦
      B.hS_meas j.1).prodMk (measurable_pi_iff.mpr fun j : Fin n ↦ B.hY_meas j.1))
  have hQ₁_le : MeasurableSpace.comap Q₁ inferInstance ≤
      baselineTypePastSigma B.T B.Y B.S n := comap_Q_type_le B.T B.Y B.S n
  let Dom1 := DomQ1 × (Fin n → YType × ℝ × ℝ) × ℝ
  let obs1 : CouplingSpace Ω YType → Dom1 :=
    fun ωc ↦ (Q₁ ωc.1, (fun k : Fin n ↦ ωc.2 k.1), hatZ n ωc)
  let τ1 : Dom1 → ℕ → ℝ≥0 := fun q k ↦ q.1.1 k
  let yB1 : ℕ → Dom1 → YType := fun j q ↦ if hj : j < n then q.1.2.2 ⟨j, hj⟩ else y₀
  let sB1 : ℕ → Dom1 → ℝ := fun j q ↦ if hj : j < n then q.1.2.1 ⟨j, hj⟩ else 0
  let unc1 : ℕ → Dom1 → ℕ := fun r q ↦
    ((Finset.range r).filter fun j ↦ baselineJoinRec x Φ (τ1 q) (yB1 · q) (sB1 · q) j).card
  let bKth1 : ℕ → Dom1 → ℕ := fun k q ↦ boundedKth unc1 n k q
  let tY1 : ℕ → Dom1 → YType := fun j q ↦ if hj : j < n then (q.2.1 ⟨j, hj⟩).1 else y₀
  let tS1 : ℕ → Dom1 → ℝ := fun j q ↦ if hj : j < n then (q.2.1 ⟨j, hj⟩).2.1 else 0
  let hZ1 : ℕ → Dom1 → ℝ := fun j q ↦ if hj : j < n then (q.2.1 ⟨j, hj⟩).2.2 else q.2.2
  let simHist1 : Dom1 → Fin n → YType × ℝ × Bool × Bool × ℝ := fun q ↦
    cplSimHist x Φ g (τ1 q) (yB1 · q) (sB1 · q) (unc1 · q) (bKth1 · q)
      (tY1 · q) (tS1 · q) (hZ1 · q) n
  have hτ1 : Measurable τ1 := measurable_fst.comp measurable_fst
  have hyB1 : ∀ j, Measurable (yB1 j) := fun j ↦ by
    by_cases hj : j < n
    · simp only [yB1, hj, ↓reduceDIte]
      exact (measurable_pi_apply (⟨j, hj⟩ : Fin n)).comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst))
    · simp only [yB1, hj, ↓reduceDIte, measurable_const]
  have hsB1 : ∀ j, Measurable (sB1 j) := fun j ↦ by
    by_cases hj : j < n
    · simp only [sB1, hj, ↓reduceDIte]
      exact (measurable_pi_apply (⟨j, hj⟩ : Fin n)).comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst))
    · simp only [sB1, hj, ↓reduceDIte, measurable_const]
  have hdec1 : ∀ j, Measurable (fun q : Dom1 ↦
      baselineJoinRec x Φ (τ1 q) (yB1 · q) (sB1 · q) j) := fun j ↦
    measurable_baselineJoinRec_of_prefix x B.hΦ (fun k _ ↦ (measurable_pi_apply k).comp hτ1)
      (fun k _ ↦ hyB1 k) (fun k _ ↦ hsB1 k)
  have hunc1 : ∀ r, Measurable (unc1 r) := fun r ↦ by
    simp only [unc1, Finset.card_filter]
    exact Finset.measurable_sum _ fun j _ ↦ Measurable.ite
      ((hdec1 j) (MeasurableSet.singleton true)) measurable_const measurable_const
  have hsK1 : ∀ j < n, ∀ k < j, Measurable (fun q : Dom1 ↦ sB1 (bKth1 k q) q) := fun _ _ k _ ↦
    (measurable_from_prod_countable_right (f := fun p : ℕ × Dom1 ↦ sB1 p.1 p.2) hsB1).comp
      ((measurable_boundedKth unc1 n (fun r _ ↦ hunc1 r) k).prodMk measurable_id)
  have htY1 : ∀ j < n, Measurable (tY1 j) := fun j hj ↦ by
    simp only [tY1, hj, ↓reduceDIte]
    exact measurable_fst.comp
      ((measurable_pi_apply (⟨j, hj⟩ : Fin n)).comp (measurable_fst.comp measurable_snd))
  have htS1 : ∀ j < n, Measurable (tS1 j) := fun j hj ↦ by
    simp only [tS1, hj, ↓reduceDIte]
    exact measurable_fst.comp (measurable_snd.comp
      ((measurable_pi_apply (⟨j, hj⟩ : Fin n)).comp (measurable_fst.comp measurable_snd)))
  have hhZ1 : ∀ j ≤ n, Measurable (hZ1 j) := fun j hj ↦ by
    rcases lt_or_eq_of_le hj with hlt | rfl
    · simp only [hZ1, hlt, ↓reduceDIte]
      exact measurable_snd.comp (measurable_snd.comp
        ((measurable_pi_apply (⟨j, hlt⟩ : Fin n)).comp (measurable_fst.comp measurable_snd)))
    · simp only [hZ1, lt_irrefl, ↓reduceDIte]; exact measurable_snd.comp measurable_snd
  have hsim1_m : Measurable simHist1 := measurable_cplSimHist B.hΦ hg hτ1 n
    (fun j _ ↦ hyB1 j) (fun j _ ↦ hsB1 j) (fun j _ ↦ hunc1 j) hsK1 htY1 htS1
    (fun j hj ↦ hhZ1 j hj.le)
  rcases measurable_simCnt_uPad_alive x hτ1 hsim1_m with ⟨hcnt1_m, -, halive1_m⟩
  have hunc1_eq : ∀ ωc (r : ℕ), r ≤ n →
      unc1 r (obs1 ωc) = uncontrolledJoinCount B ωc.1 r := fun ωc r hr ↦ by
    simp only [unc1, uncontrolledJoinCount_apply]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hjr ↦ ?_
    have hjn : j < n := hjr.trans_le hr
    have hb := baselineJoinRec_congr x Φ (τ₁ := τ1 (obs1 ωc)) (τ₂ := fun k ↦ B.T k ωc.1)
      (y₁ := fun k ↦ yB1 k (obs1 ωc)) (y₂ := fun k ↦ B.Y k ωc.1)
      (s₁ := fun k ↦ sB1 k (obs1 ωc)) (s₂ := fun k ↦ B.S k ωc.1) (n := j) (fun _ _ ↦ rfl)
      (fun k hk ↦ by dsimp only [obs1, yB1, Q₁]; rw [dite_eq_left (hk.trans_lt hjn)])
      (fun k hk ↦ by dsimp only [obs1, sB1, Q₁]; rw [dite_eq_left (hk.trans hjn)])
    rw [BaselineModel.joinDec_apply, hb]
  have hsim1_eq : ∀ ωc, simHist1 (obs1 ωc) = fun k : Fin n ↦
      (cplY B g k.1 ωc, cplS B g k.1 ωc, cplJ B g k.1 ωc, cplI B g k.1 ωc, cplJump B g k.1 ωc) :=
    fun ωc ↦ cplSimHist_eq_of_eq B g ωc n rfl
      (fun j hj _ ↦ by simp [obs1, yB1, Q₁, hj])
      (fun j hj _ ↦ by simp [obs1, sB1, Q₁, hj])
      (fun j hj hcond ↦ by
        have hlt : kthUncontrolledJoinIdx B ωc.1 (cplJoinCount B g ωc j) < n :=
          (kthUncontrolledJoinIdx_lt B ωc.1 hcond.2.2).trans hj
        have hbk : bKth1 (cplJoinCount B g ωc j) (obs1 ωc) =
            kthUncontrolledJoinIdx B ωc.1 (cplJoinCount B g ωc j) :=
          boundedKth_eq unc1 n B (obs1 ωc) ωc.1 (hunc1_eq ωc) hj.le hcond.2.2
        simp only [bKth1] at hbk ⊢; rw [hbk]; simp [obs1, sB1, Q₁, hlt])
      (fun j hj ↦ by rw [hunc1_eq ωc j hj.le])
      (fun j hj ↦ by rw [hunc1_eq ωc j hj.le])
      (fun j hj ↦ by simp [obs1, tY1, hj, tildeY_apply])
      (fun j hj ↦ by simp [obs1, tS1, hj, tildeS_apply])
      (fun j hj ↦ by simp [obs1, hZ1, hj, hatZ_apply])
  have hle_obs1 : ctrlTypePastSigma (fun k ωc ↦ B.T k ωc.1) (cplY B g) (cplS B g) hatZ n ≤
      MeasurableSpace.comap obs1 inferInstance := by
    rw [ctrlTypePastSigma_def]; refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · rw [arrivalSigma_eq_comap_pi, show (fun ωc : CouplingSpace Ω YType ↦ fun k ↦ B.T k ωc.1) =
        τ1 ∘ obs1 from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hτ1.comap_le
    · refine iSup_le fun j ↦ ?_
      rw [show cplS B g j.1 = (fun q ↦ (simHist1 q j).2.1) ∘ obs1 from
        funext fun ωc ↦ by simp [hsim1_eq], ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply j).comp hsim1_m))).comap_le
    · refine iSup_le fun j ↦ ?_
      rw [show cplY B g j.1 = (fun q ↦ (simHist1 q j).1) ∘ obs1 from
        funext fun ωc ↦ by simp [hsim1_eq], ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_fst.comp ((measurable_pi_apply j).comp hsim1_m)).comap_le
    · refine iSup_le fun j ↦ ?_
      have heq_z : hatZ j.1 = hZ1 j.1 ∘ obs1 := funext fun ωc ↦ by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hlt | hlt <;>
          simp [obs1, hZ1, hlt, hatZ_apply]
      rw [heq_z, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (hhZ1 j.1 (Nat.lt_succ_iff.mp j.2)).comap_le
  let G : Set (CouplingSpace Ω YType) :=
    {ωc | cplAlive B g n ωc ∧ uncontrolledJoinCount B ωc.1 n = cplJoinCount B g ωc n}
  have hG_obs1 : MeasurableSet[MeasurableSpace.comap obs1 inferInstance] G := by
    refine ⟨{q | simAliveOf x (τ1 q) (simHist1 q) ∧ unc1 n q = simCntOf (simHist1 q)},
      halive1_m.inter (measurableSet_eq_fun (hunc1 n) hcnt1_m), ?_⟩
    ext ωc; simp only [Set.mem_preimage, Set.mem_ofPred_eq, G]
    have hc1 : simCntOf (simHist1 (obs1 ωc)) = cplJoinCount B g ωc n := by
      rw [simCntOf_def, hsim1_eq]; exact card_fin_filter_eq_cplJoinCount B g ωc n
    rw [hunc1_eq ωc n le_rfl, hc1]
    exact and_congr_left' (simAliveOf_iff_cplAlive B g (hsim1_eq ωc))
  have hEG_obs1 : MeasurableSet[MeasurableSpace.comap obs1 inferInstance] (E ∩ G) :=
    (hle_obs1 E hE).inter hG_obs1
  have hEGc_obs1 : MeasurableSet[MeasurableSpace.comap obs1 inferInstance] (E ∩ Gᶜ) :=
    (hle_obs1 E hE).inter hG_obs1.compl
  have hEG_prod : MeasurableSet[MeasurableSpace.comap
      (fun ωc : CouplingSpace Ω YType ↦ (Q₁ ωc.1, ωc.2)) inferInstance] (E ∩ G) := by
    let ψ : DomQ1 × CouplingAux YType → Dom1 :=
      fun p ↦ (p.1, (fun k : Fin n ↦ p.2 k.1), (p.2 n).2.2)
    have hψ : Measurable ψ := measurable_fst.prodMk
      ((measurable_pi_iff.mpr fun k : Fin n ↦ (measurable_pi_apply k.1).comp measurable_snd).prodMk
        (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply n).comp measurable_snd))))
    have hobs1_eq : obs1 = ψ ∘ fun ωc ↦ (Q₁ ωc.1, ωc.2) :=
      funext fun ωc ↦ by simp [obs1, ψ, hatZ_apply]
    rw [hobs1_eq, ← MeasurableSpace.comap_comp] at hEG_obs1
    exact MeasurableSpace.comap_mono hψ.comap_le _ hEG_obs1
  have hEGc_tY : MeasurableSet[MeasurableSpace.comap
      (fun ωc : CouplingSpace Ω YType ↦
        (ωc.1, (fun j : Fin n ↦ ωc.2 j.1), (ωc.2 n).2)) inferInstance] (E ∩ Gᶜ) := by
    let ψ : Ω × (Fin n → YType × ℝ × ℝ) × (ℝ × ℝ) → Dom1 :=
      fun p ↦ (Q₁ p.1, p.2.1, p.2.2.2)
    have hψ : Measurable ψ := (hQ₁_meas.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp (measurable_snd.comp
        measurable_snd)))
    have hobs1_eq : obs1 =
        ψ ∘ fun ωc ↦ (ωc.1, (fun j : Fin n ↦ ωc.2 j.1), (ωc.2 n).2) :=
      funext fun ωc ↦ by simp [obs1, ψ, hatZ_apply]
    rw [hobs1_eq, ← MeasurableSpace.comap_comp] at hEGc_obs1
    exact MeasurableSpace.comap_mono hψ.comap_le _ hEGc_obs1
  have hobs1_m : Measurable obs1 := (hQ₁_meas.comp measurable_fst).prodMk
    ((measurable_pi_iff.mpr fun k : Fin n ↦ (measurable_pi_apply k.1).comp measurable_snd).prodMk
      (measurable_hatZ n))
  have hEG_m : MeasurableSet (E ∩ G) := hobs1_m.comap_le _ hEG_obs1
  have hEGc_m : MeasurableSet (E ∩ Gᶜ) := hobs1_m.comap_le _ hEGc_obs1
  have hY_m : MeasurableSet (cplY B g n ⁻¹' M) := (measurable_cplY B hg n) hM
  have hfac1 : couplingMeasure B Ψ₀ ((E ∩ G) ∩ cplY B g n ⁻¹' M) =
      couplingMeasure B Ψ₀ (E ∩ G) * H M := by
    rw [show (E ∩ G) ∩ cplY B g n ⁻¹' M = (E ∩ G) ∩ (fun ωc ↦ B.Y n ωc.1) ⁻¹' M by
      ext ωc; simp only [Set.mem_inter_iff, Set.mem_preimage]
      exact and_congr_right fun h ↦ by rw [cplY_eq, ite_eq_left (by exact h.2)]]
    exact couplingMeasure_inter_fst_eq_mul B Ψ₀ hQ₁_meas (B.hY_meas n) hM
      (fun _ hE₁ ↦ B.hA1 n (hQ₁_le _ hE₁) hM) hEG_prod
  have hfac2 : couplingMeasure B Ψ₀ ((E ∩ Gᶜ) ∩ cplY B g n ⁻¹' M) =
      couplingMeasure B Ψ₀ (E ∩ Gᶜ) * H M := by
    rw [show (E ∩ Gᶜ) ∩ cplY B g n ⁻¹' M = (E ∩ Gᶜ) ∩ tildeY n ⁻¹' M by
      ext ωc; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage]
      exact and_congr_right fun h ↦ by rw [cplY_eq, ite_eq_right (by exact h.2)]]
    exact couplingMeasure_inter_tildeY_eq_mul B Ψ₀ n hEGc_tY hM
  have hsplit1 : E ∩ cplY B g n ⁻¹' M =
      ((E ∩ G) ∩ cplY B g n ⁻¹' M) ∪ ((E ∩ Gᶜ) ∩ cplY B g n ⁻¹' M) := by
    ext ωc; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]; tauto
  have hdisj1 : Disjoint ((E ∩ G) ∩ cplY B g n ⁻¹' M) ((E ∩ Gᶜ) ∩ cplY B g n ⁻¹' M) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1.1.2
  have hsplit2 : E = (E ∩ G) ∪ (E ∩ Gᶜ) := by
    ext ωc; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  have hdisj2 : Disjoint (E ∩ G) (E ∩ Gᶜ) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  rw [hsplit1, measure_union hdisj1 (hEGc_m.inter hY_m), hfac1, hfac2, ← add_mul,
    ← measure_union hdisj2 hEGc_m, ← hsplit2]

private lemma cplA4 (B : BaselineModel Ω YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ k, Measurable (g k))
    {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀) (n : ℕ)
    ⦃E : Set (CouplingSpace Ω YType)⦄
    (hE : MeasurableSet[ctrlRandPastSigma x Φ (fun k ωc ↦ B.T k ωc.1) (cplY B g) (cplS B g)
      (cplJ B g) hatZ n] E)
    ⦃M : Set ℝ⦄ (hM : MeasurableSet M) :
    couplingMeasure B Ψ₀ (E ∩ hatZ n ⁻¹' M) =
      couplingMeasure B Ψ₀ E * TauCeti.Probability.uniformMeasure 0 1 M := by
  classical
  have := B.isProb; have := B.hH
  have hprobΨ₀ := isProbabilityMeasure_psi0 B hΨ₀
  have := isProbabilityMeasure_couplingMeasure B Ψ₀
  rcases obs_sim_helper B hg n false with
    ⟨hτ4, _, _, _, hhZ4, _, _, _, htup4_m, hsim_eq, hmatch⟩
  have hle : ctrlRandPastSigma x Φ (fun k ωc ↦ B.T k ωc.1) (cplY B g) (cplS B g)
      (cplJ B g) hatZ n ≤ MeasurableSpace.comap (simObs4 n false) inferInstance := by
    rw [ctrlRandPastSigma_def]; refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · rw [arrivalSigma_eq_comap_pi, show (fun ωc : CouplingSpace Ω YType ↦ fun k ↦ B.T k ωc.1) =
        (fun q : SimDom4 Ω YType n ↦ fun k ↦ B.T k q.1) ∘ simObs4 n false from
          funext fun ωc ↦ by rw [Function.comp_apply, simObs4_fst],
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hτ4.comap_le
    · have heq : (fun ωc : CouplingSpace Ω YType ↦ truncateBefore (B.T n ωc.1)
          (workloadPath x (fun k ↦ B.T k ωc.1) (ctrlJumpRec x Φ (fun k ↦ B.T k ωc.1)
            (fun k ↦ cplY B g k ωc) (fun k ↦ cplS B g k ωc) (fun k ↦ cplJ B g k ωc)))) =
          (fun q ↦ (simTuple4 B g n false q).2.1) ∘ simObs4 n false := funext fun ωc ↦ by
        have hj : ctrlJumpRec x Φ (fun k ↦ B.T k ωc.1) (fun k ↦ cplY B g k ωc)
            (fun k ↦ cplS B g k ωc) (fun k ↦ cplJ B g k ωc) = fun k ↦ cplJump B g k ωc :=
          funext fun k ↦ (cplJump_eq_ctrlJumpRec B g k ωc).symm
        rw [Function.comp_apply, simTuple4_apply, simObs4_fst, hj,
          truncateBefore_workloadPath_eq_truncatedWorkloadFromPrefix x
            (fun k ↦ B.T k ωc.1) (fun k ↦ cplJump_nonneg B g k ωc) n]
        exact congrArg (fun u : Fin n → ℝ ↦
          truncatedWorkloadFromPrefix x n ((fun k ↦ B.T k ωc.1), u))
          (funext fun k ↦ (congrArg (·.2.2.2.2) (congrFun (hsim_eq ωc) k)).symm)
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_fst.comp (measurable_snd.comp htup4_m)).comap_le
    · refine iSup_le fun j ↦ ?_
      have heq : cplY B g j.1 = (fun q ↦ (simTuple4 B g n false q).2.2.1 j) ∘
          simObs4 n false := funext fun ωc ↦ by
        rw [Function.comp_apply, simTuple4_apply]
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hlt | hlt
        · simp only [hlt, ↓reduceDIte]; rw [hsim_eq]
        · have hj_eq : j.1 = n := hlt
          simp only [hj_eq, lt_irrefl, ↓reduceDIte]
          exact (hmatch ωc).2.1.symm
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono ((measurable_pi_apply j).comp
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp htup4_m)))).comap_le
    · refine iSup_le fun j ↦ ?_
      have heq : hatZ j.1 = simHZ4 (Ω := Ω) (YType := YType) n false j.1 ∘
          simObs4 n false := funext fun ωc ↦ by
        simp [simHZ4_apply, simObs4_apply, j.2, hatZ_apply]
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (hhZ4 j.1 j.2.le).comap_le
  rw [simObs4_def] at hle; simp only [Bool.false_eq_true, ↓reduceIte] at hle
  exact couplingMeasure_inter_hatZ_eq_mul B Ψ₀ n (hle E hE) hM

private lemma cplA5 (B : BaselineModel Ω YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ k, Measurable (g k))
    (n : ℕ) :
    Measurable[ctrlPolicySigma x Φ (fun k ωc ↦ B.T k ωc.1) (cplY B g) (cplS B g) (cplJ B g)
      hatZ n] (cplJ B g n) := by
  refine measurable_ctrlPolicySigma_of_eq_policyFun x Φ _ (cplY B g) (cplS B g) (cplJ B g)
    hatZ n (hg n) fun ωc ↦ ?_
  rw [cplJ_eq_truncateBefore B g n ωc,
    show ctrlJumpRec x Φ (fun k ↦ B.T k ωc.1) (fun k ↦ cplY B g k ωc) (fun k ↦ cplS B g k ωc)
      (fun k ↦ cplJ B g k ωc) = fun k ↦ cplJump B g k ωc from
      funext fun k ↦ (cplJump_eq_ctrlJumpRec B g k ωc).symm]

private lemma cplA3 (B : BaselineModel Ω YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ k, Measurable (g k))
    {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀) (n : ℕ)
    ⦃E : Set (CouplingSpace Ω YType)⦄
    (hE : MeasurableSet[ctrlServicePastSigma x Φ (fun k ωc ↦ B.T k ωc.1)
      (cplY B g) (cplS B g) (cplJ B g) hatZ n] E)
    ⦃M : Set ℝ⦄ (hM : MeasurableSet M) :
    couplingMeasure B Ψ₀ (E ∩ cplS B g n ⁻¹' M) =
      ∫⁻ ωc in E, Ψ (cplY B g n ωc) M ∂couplingMeasure B Ψ₀ := by
  classical
  have := B.isProb; have := B.hH
  have hprobΨ₀ := isProbabilityMeasure_psi0 B hΨ₀
  have := isProbabilityMeasure_couplingMeasure B Ψ₀
  rcases obs_sim_helper B hg n true with
    ⟨_, _, _, halive_m, _, _, hjN_m, hiN_m, htup4_m, hsim_eq, hmatch⟩
  let cplObsS : CouplingSpace Ω YType →
      (ℕ → ℝ≥0) × SkorokhodSpace ℝ × (Fin (n + 1) → YType) × (Fin (n + 1) → ℝ) := fun ωc ↦
    (fun k ↦ B.T k ωc.1, truncatedWorkloadFromPrefix x n
      (fun k ↦ B.T k ωc.1, fun j : Fin n ↦ cplJump B g j.1 ωc),
      fun j : Fin (n + 1) ↦ cplY B g j.1 ωc, fun j : Fin (n + 1) ↦ hatZ j.1 ωc)
  have hcplObsS_m : Measurable cplObsS :=
    (measurable_pi_iff.mpr fun k ↦ (B.hT_meas k).comp measurable_fst).prodMk
      (((measurable_truncatedWorkloadFromPrefix x n).comp
        ((measurable_pi_iff.mpr fun k ↦ (B.hT_meas k).comp measurable_fst).prodMk
          (measurable_pi_iff.mpr fun j : Fin n ↦ measurable_cplJump B hg j.1))).prodMk
        ((measurable_pi_iff.mpr fun j : Fin (n + 1) ↦ measurable_cplY B hg j.1).prodMk
          (measurable_pi_iff.mpr fun j : Fin (n + 1) ↦ measurable_hatZ j.1)))
  have hle_cplObsS : ctrlServicePastSigma x Φ (fun k ωc ↦ B.T k ωc.1)
      (cplY B g) (cplS B g) (cplJ B g) hatZ n ≤ MeasurableSpace.comap cplObsS inferInstance := by
    rw [ctrlServicePastSigma_def]; refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · rw [arrivalSigma_eq_comap_pi,
        show (fun ωc : CouplingSpace Ω YType ↦ fun k ↦ B.T k ωc.1) = Prod.fst ∘ cplObsS from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
    · have heq : (fun ωc : CouplingSpace Ω YType ↦ truncateBefore (B.T n ωc.1)
          (workloadPath x (fun k ↦ B.T k ωc.1) (ctrlJumpRec x Φ (fun k ↦ B.T k ωc.1)
            (fun k ↦ cplY B g k ωc) (fun k ↦ cplS B g k ωc) (fun k ↦ cplJ B g k ωc)))) =
          (fun p : (ℕ → ℝ≥0) × SkorokhodSpace ℝ × (Fin (n + 1) → YType) ×
            (Fin (n + 1) → ℝ) ↦ p.2.1) ∘ cplObsS := funext fun ωc ↦ by
        have hj : ctrlJumpRec x Φ (fun k ↦ B.T k ωc.1) (fun k ↦ cplY B g k ωc)
            (fun k ↦ cplS B g k ωc) (fun k ↦ cplJ B g k ωc) = fun k ↦ cplJump B g k ωc :=
          funext fun k ↦ (cplJump_eq_ctrlJumpRec B g k ωc).symm
        rw [Function.comp_apply, hj, truncateBefore_workloadPath_eq_truncatedWorkloadFromPrefix x
          (fun k ↦ B.T k ωc.1) (fun k ↦ cplJump_nonneg B g k ωc) n]
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_fst.comp measurable_snd).comap_le
    · refine iSup_le fun j ↦ ?_
      rw [show cplY B g j.1 = (fun p : (ℕ → ℝ≥0) × SkorokhodSpace ℝ × (Fin (n + 1) → YType) ×
            (Fin (n + 1) → ℝ) ↦ p.2.2.1 j) ∘ cplObsS from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp
          measurable_snd))).comap_le
    · refine iSup_le fun j ↦ ?_
      rw [show hatZ j.1 = (fun p : (ℕ → ℝ≥0) × SkorokhodSpace ℝ × (Fin (n + 1) → YType) ×
            (Fin (n + 1) → ℝ) ↦ p.2.2.2 j) ∘ cplObsS from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp
          measurable_snd))).comap_le
  rcases hle_cplObsS E hE with ⟨S_E, hSE, hE_pre⟩
  subst hE_pre
  let E_set := cplObsS ⁻¹' S_E
  have hE_m : MeasurableSet E_set := hcplObsS_m hSE
  have hobs_eq_cplObsS : simTuple4 B g n true ∘ simObs4 n true = cplObsS := by
    refine funext fun ωc ↦ ?_
    dsimp only [Function.comp_apply, cplObsS]
    rw [simTuple4_apply, simObs4_fst]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact congrArg (fun u : Fin n → ℝ ↦
          truncatedWorkloadFromPrefix x n ((fun k ↦ B.T k ωc.1), u))
        (funext fun k ↦ congrArg (·.2.2.2.2) (congrFun (hsim_eq ωc) k))
    · ext k
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp k.2) with hlt | hlt
      · simp only [hlt, ↓reduceDIte]; rw [hsim_eq]
      · have hk : k.1 = n := hlt; simp only [hk, lt_irrefl, ↓reduceDIte]; exact (hmatch ωc).2.1
    · ext k
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp k.2) with hlt | hlt
      · simp [simHZ4_apply, simObs4_apply, hlt, hatZ_apply]
      · simp [simHZ4_apply, simObs4_apply, hlt, hatZ_apply]
  have hE_obs : MeasurableSet[MeasurableSpace.comap (simObs4 n true) inferInstance] E_set := by
    rw [show E_set = simObs4 n true ⁻¹' (simTuple4 B g n true ⁻¹' S_E) by
      rw [← Set.preimage_comp, hobs_eq_cplObsS]]
    exact ⟨_, htup4_m hSE, rfl⟩
  let G_active : Set (CouplingSpace Ω YType) :=
    {ωc | cplAlive B g n ωc ∧ (cplI B g n ωc && cplJ B g n ωc) = true}
  have hGa_obs : MeasurableSet[MeasurableSpace.comap (simObs4 n true) inferInstance] G_active := by
    refine ⟨_, halive_m.inter (((measurable_of_countable (fun b : Bool × Bool ↦ b.1 && b.2)).comp
      (hiN_m.prodMk hjN_m)) (MeasurableSet.singleton true)), ?_⟩
    ext ωc; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, G_active]
    have hji := (hmatch ωc).2.2 rfl
    refine and_congr (hmatch ωc).1 ?_
    dsimp only [Function.comp_apply]
    rw [Set.mem_singleton_iff, hji.2, hji.1]
  let G_else : Set (CouplingSpace Ω YType) := G_activeᶜ
  let G_eq : Set (CouplingSpace Ω YType) := G_active ∩
    {ωc | uncontrolledJoinCount B ωc.1 n = cplJoinCount B g ωc n}
  let G_kl : Fin n × Fin n → Set (CouplingSpace Ω YType) := fun p ↦ G_active ∩
    {ωc | cplJoinCount B g ωc n = p.1.1 ∧ p.1.1 < uncontrolledJoinCount B ωc.1 n ∧
      kthUncontrolledJoinIdx B ωc.1 p.1.1 = p.2.1}
  have hobs_m : Measurable (simObs4 (Ω := Ω) (YType := YType) n true) := by
    rw [simObs4_def]; simp only [ite_true]
    exact measurable_fst.prodMk
      ((measurable_pi_iff.mpr fun k : Fin n ↦ (measurable_pi_apply k.1).comp measurable_snd).prodMk
        ((measurable_tildeY n).prodMk (measurable_hatZ n)))
  have hGa_m : MeasurableSet G_active := hobs_m.comap_le _ hGa_obs
  have hcplCnt_m : Measurable (fun ωc ↦ cplJoinCount B g ωc n) := by
    rw [show (fun ωc ↦ cplJoinCount B g ωc n) = fun ωc ↦ ((Finset.univ : Finset (Fin n)).filter
        fun r : Fin n ↦ cplI B g r.1 ωc && cplJ B g r.1 ωc).card from
      funext fun ωc ↦ (card_fin_filter_eq_cplJoinCount B g ωc n).symm]
    simp only [Finset.card_filter]
    exact Finset.measurable_sum _ fun r _ ↦ Measurable.ite
      (((measurable_of_countable (fun b : Bool × Bool ↦ b.1 && b.2)).comp
        ((measurable_cplI B hg r.1).prodMk (measurable_cplJ B hg r.1)))
        (MeasurableSet.singleton true)) measurable_const measurable_const
  have hGeq_m : MeasurableSet G_eq := hGa_m.inter
    (measurableSet_eq_fun ((measurable_uncontrolledJoinCount B n).comp measurable_fst) hcplCnt_m)
  have hGkl_m : ∀ p, MeasurableSet (G_kl p) := fun ⟨k, l⟩ ↦ by
    have heq : {ωc : CouplingSpace Ω YType | cplJoinCount B g ωc n = k.1 ∧
          k.1 < uncontrolledJoinCount B ωc.1 n ∧ kthUncontrolledJoinIdx B ωc.1 k.1 = l.1} =
        {ωc | cplJoinCount B g ωc n = k.1} ∩ {ωc | uncontrolledJoinCount B ωc.1 l.1 = k.1} ∩
          {ωc | B.joinDec l.1 ωc.1 = true} := by
      ext ωc; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [show (k.1 < uncontrolledJoinCount B ωc.1 n ∧ kthUncontrolledJoinIdx B ωc.1 k.1 = l.1) ↔
        (kthUncontrolledJoinIdx B ωc.1 k.1 = l.1 ∧ k.1 < uncontrolledJoinCount B ωc.1 n) from
          and_comm, kthUncontrolledJoinIdx_eq_iff_of_lt B ωc.1 l.2, and_assoc]
    rw [show G_kl (k, l) = G_active ∩ _ from rfl, heq]
    exact hGa_m.inter (((hcplCnt_m (MeasurableSet.singleton k.1)).inter
      (((measurable_uncontrolledJoinCount B l.1).comp measurable_fst)
        (MeasurableSet.singleton k.1))).inter
      (((B.measurable_joinDec l.1).comp measurable_fst) (MeasurableSet.singleton true)))
  have hfac_else : couplingMeasure B Ψ₀ ((E_set ∩ G_else) ∩ cplS B g n ⁻¹' M) =
      couplingMeasure B Ψ₀ (E_set ∩ G_else) * Ψ₀ M := by
    rw [show (E_set ∩ G_else) ∩ cplS B g n ⁻¹' M = (E_set ∩ G_else) ∩ tildeS n ⁻¹' M by
      ext ωc; simp only [Set.mem_inter_iff, Set.mem_preimage]
      exact and_congr_right fun h ↦ by
        rw [cplS_eq, ite_eq_right
          (show ¬ (cplAlive B g n ωc ∧ (cplI B g n ωc && cplJ B g n ωc) = true) from h.2)]]
    have hE' := hE_obs.inter hGa_obs.compl
    rw [simObs4_def] at hE'
    change MeasurableSet[MeasurableSpace.comap (fun ωc : CouplingSpace Ω YType ↦
      (ωc.1, (fun k : Fin n ↦ ωc.2 k.1), tildeY n ωc, hatZ n ωc)) inferInstance]
      (E_set ∩ G_else) at hE'
    exact couplingMeasure_inter_tildeS_eq_mul B Ψ₀ n hE' hM
  have hfac_eq : couplingMeasure B Ψ₀ ((E_set ∩ G_eq) ∩ cplS B g n ⁻¹' M) =
      couplingMeasure B Ψ₀ (E_set ∩ G_eq) * Ψ₀ M :=
    cplA3_ge B hg hΨ₀ n hSE M hM
  have hfac_kl : ∀ p : Fin n × Fin n,
      couplingMeasure B Ψ₀ ((E_set ∩ G_kl p) ∩ cplS B g n ⁻¹' M) =
        couplingMeasure B Ψ₀ (E_set ∩ G_kl p) * Ψ₀ M := fun ⟨k, l⟩ ↦
    cplA3_kl B hg hΨ₀ n hSE M hM k l
  have hpart_ae : (Set.univ : Set (CouplingSpace Ω YType)) =ᵐ[couplingMeasure B Ψ₀]
      (G_else ∪ G_eq ∪ ⋃ p : Fin n × Fin n, G_kl p) :=
    (ae_valid_and_pos_couplingMeasure B hΨ₀).mono fun ωc ⟨hτv, hSv, _⟩ ↦ by
      refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
      by_cases hga : ωc ∈ G_active
      · have hle_cnt := (cpl_invariant B g hτv hSv hga.1).1
        rcases eq_or_lt_of_le hle_cnt with heq | hlt
        · exact Or.inl (Or.inr ⟨hga, heq.symm⟩)
        · have hk_lt : cplJoinCount B g ωc n < n :=
            hlt.trans_le (uncontrolledJoinCount_le B ωc.1 n)
          have hl_lt : kthUncontrolledJoinIdx B ωc.1 (cplJoinCount B g ωc n) < n :=
            kthUncontrolledJoinIdx_lt B ωc.1 hlt
          exact Or.inr (Set.mem_iUnion.mpr ⟨(⟨_, hk_lt⟩, ⟨_, hl_lt⟩), ⟨hga, rfl, hlt, rfl⟩⟩)
      · exact Or.inl (Or.inl hga)
  have hdisj_else_eq : Disjoint G_else G_eq := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2.1
  have hdisj_else_kl : ∀ p, Disjoint G_else (G_kl p) := fun _ ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2.1
  have hdisj_eq_kl : ∀ p, Disjoint G_eq (G_kl p) := fun p ↦
    Set.disjoint_left.mpr fun ωc h1 h2 ↦ by
      have heq_cnt : uncontrolledJoinCount B ωc.1 n = cplJoinCount B g ωc n := h1.2
      have hcnt_p : cplJoinCount B g ωc n = p.1.1 := h2.2.1
      have hlt_p : p.1.1 < uncontrolledJoinCount B ωc.1 n := h2.2.2.1
      omega
  have hdisj_kl : Pairwise fun p₁ p₂ : Fin n × Fin n ↦ Disjoint (G_kl p₁) (G_kl p₂) :=
    fun ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      by_cases hk : k₁ = k₂
      · exact hne (Prod.ext hk (Fin.ext (h1.2.2.2.symm.trans ((congrArg Fin.val hk) ▸ h2.2.2.2))))
      · exact hk (Fin.ext (h1.2.1.symm.trans h2.2.1))
  have hSM : MeasurableSet (cplS B g n ⁻¹' M) := (measurable_cplS B hg n) hM
  have hE_eq_ae : E_set =ᵐ[couplingMeasure B Ψ₀]
      ((E_set ∩ G_else) ∪ (E_set ∩ G_eq) ∪ ⋃ p : Fin n × Fin n, (E_set ∩ G_kl p)) :=
    hpart_ae.mono fun ωc hω ↦ ⟨fun hE' ↦ by
      rcases hω.mp trivial with (h1 | h2) | h3
      · exact Or.inl (Or.inl ⟨hE', h1⟩)
      · exact Or.inl (Or.inr ⟨hE', h2⟩)
      · rcases Set.mem_iUnion.mp h3 with ⟨p, hp⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨p, ⟨hE', hp⟩⟩),
      fun h ↦ by rcases h with (⟨hE', _⟩ | ⟨hE', _⟩) | h3; exacts [hE', hE',
        (Set.mem_iUnion.mp h3).choose_spec.1]⟩
  have hEM_eq_ae : (E_set ∩ cplS B g n ⁻¹' M : Set (CouplingSpace Ω YType)) =ᵐ[
      couplingMeasure B Ψ₀]
      (((E_set ∩ G_else) ∩ cplS B g n ⁻¹' M) ∪ ((E_set ∩ G_eq) ∩ cplS B g n ⁻¹' M) ∪
        ⋃ p : Fin n × Fin n, ((E_set ∩ G_kl p) ∩ cplS B g n ⁻¹' M)) :=
    hE_eq_ae.mono fun ωc hω ↦ ⟨fun ⟨hE', hM'⟩ ↦ by
      rcases hω.mp hE' with (h1 | h2) | h3
      · exact Or.inl (Or.inl ⟨h1, hM'⟩)
      · exact Or.inl (Or.inr ⟨h2, hM'⟩)
      · rcases Set.mem_iUnion.mp h3 with ⟨p, hp⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨p, ⟨hp, hM'⟩⟩),
      fun h ↦ by rcases h with (⟨h1, hM'⟩ | ⟨h2, hM'⟩) | h3
                 · exact ⟨hω.mpr (Or.inl (Or.inl h1)), hM'⟩
                 · exact ⟨hω.mpr (Or.inl (Or.inr h2)), hM'⟩
                 · rcases Set.mem_iUnion.mp h3 with ⟨p, hp, hM'⟩
                   exact ⟨hω.mpr (Or.inr (Set.mem_iUnion.mpr ⟨p, hp⟩)), hM'⟩⟩
  have hLHS : couplingMeasure B Ψ₀ (E_set ∩ cplS B g n ⁻¹' M) =
      couplingMeasure B Ψ₀ E_set * Ψ₀ M := by
    have hd1 : Disjoint (((E_set ∩ G_else) ∩ cplS B g n ⁻¹' M) ∪
          ((E_set ∩ G_eq) ∩ cplS B g n ⁻¹' M))
        (⋃ p : Fin n × Fin n, (E_set ∩ G_kl p) ∩ cplS B g n ⁻¹' M) :=
      Set.disjoint_left.mpr fun ωc h1 h2 ↦ by
        rcases Set.mem_iUnion.mp h2 with ⟨p, hp⟩
        rcases h1 with h1 | h1
        · exact Set.disjoint_left.mp (hdisj_else_kl p) h1.1.2 hp.1.2
        · exact Set.disjoint_left.mp (hdisj_eq_kl p) h1.1.2 hp.1.2
    have hd2 : Disjoint ((E_set ∩ G_else) ∩ cplS B g n ⁻¹' M)
        ((E_set ∩ G_eq) ∩ cplS B g n ⁻¹' M) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hdisj_else_eq h1.1.2 h2.1.2
    have hd3 : Pairwise fun p₁ p₂ : Fin n × Fin n ↦
        Disjoint ((E_set ∩ G_kl p₁) ∩ cplS B g n ⁻¹' M) ((E_set ∩ G_kl p₂) ∩ cplS B g n ⁻¹' M) :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        Set.disjoint_left.mp (hdisj_kl hne) h1.1.2 h2.1.2
    have hdE1 : Disjoint ((E_set ∩ G_else) ∪ (E_set ∩ G_eq))
        (⋃ p : Fin n × Fin n, E_set ∩ G_kl p) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rcases Set.mem_iUnion.mp h2 with ⟨p, hp⟩
        rcases h1 with h1 | h1
        · exact Set.disjoint_left.mp (hdisj_else_kl p) h1.2 hp.2
        · exact Set.disjoint_left.mp (hdisj_eq_kl p) h1.2 hp.2
    have hdE2 : Disjoint (E_set ∩ G_else) (E_set ∩ G_eq) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hdisj_else_eq h1.2 h2.2
    have hdE3 : Pairwise fun p₁ p₂ : Fin n × Fin n ↦
        Disjoint (E_set ∩ G_kl p₁) (E_set ∩ G_kl p₂) :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        Set.disjoint_left.mp (hdisj_kl hne) h1.2 h2.2
    rw [measure_congr hEM_eq_ae,
      measure_union hd1 (MeasurableSet.iUnion fun p ↦ (hE_m.inter (hGkl_m p)).inter hSM),
      measure_union hd2 ((hE_m.inter hGeq_m).inter hSM),
      measure_iUnion hd3 fun p ↦ (hE_m.inter (hGkl_m p)).inter hSM,
      hfac_else, hfac_eq,
      show (∑' p : Fin n × Fin n, couplingMeasure B Ψ₀ ((E_set ∩ G_kl p) ∩ cplS B g n ⁻¹' M)) =
          (∑' p : Fin n × Fin n, couplingMeasure B Ψ₀ (E_set ∩ G_kl p)) * Ψ₀ M by
        simp_rw [hfac_kl, ENNReal.tsum_mul_right]]
    rw [← add_mul, ← add_mul,
      ← measure_iUnion hdE3 fun p ↦ hE_m.inter (hGkl_m p),
      ← measure_union hdE2 (hE_m.inter hGeq_m),
      ← measure_union hdE1 (MeasurableSet.iUnion fun p ↦ hE_m.inter (hGkl_m p)),
      ← measure_congr hE_eq_ae]
  have hRHS : ∫⁻ ωc in E_set, Ψ (cplY B g n ωc) M ∂couplingMeasure B Ψ₀ =
      couplingMeasure B Ψ₀ E_set * Ψ₀ M := by
    simp_rw [hΨ₀]; rw [setLIntegral_const, mul_comm]
  exact hLHS.trans hRHS.symm

/-- Coupled admission-controlled model `(Ω × CouplingAux YType, ...)` realizing policy `g` under
`couplingMeasure B Ψ₀` and satisfying **(Â1)**–**(Â5)** (`SyS.tex`, lines 1546–1826). -/
noncomputable def coupledControlledModel (B : BaselineModel Ω YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n))
    {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀) :
    ControlledModel (CouplingSpace Ω YType) YType H Ψ Φ x where
  P := couplingMeasure B Ψ₀
  isProb := by
    have := isProbabilityMeasure_psi0 B hΨ₀
    exact isProbabilityMeasure_couplingMeasure B Ψ₀
  hx := B.hx
  hH := B.hH
  hΨ := B.hΨ
  hΨ_pos := B.hΨ_pos
  hΦ := B.hΦ
  T k ωc := B.T k ωc.1
  Y := cplY B g
  S := cplS B g
  Z := hatZ
  J := cplJ B g
  hT_meas k := (B.hT_meas k).comp measurable_fst
  hY_meas k := measurable_cplY B hg k
  hS_meas k := measurable_cplS B hg k
  hZ_meas k := measurable_hatZ k
  hJ_meas k := measurable_cplJ B hg k
  hT_valid := (ae_valid_and_pos_couplingMeasure B hΨ₀).mono fun _ h ↦ h.1
  hA1 := cplA1 B hg hΨ₀
  hA3 := cplA3 B hg hΨ₀
  hA4 := cplA4 B hg hΨ₀
  hA5 := cplA5 B hg

theorem coupledControlledModel_hasSameArrivalLaw (B : BaselineModel Ω YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n))
    {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀) :
    HasSameArrivalLaw B (coupledControlledModel B hg hΨ₀) := by
  have := isProbabilityMeasure_psi0 B hΨ₀
  rw [hasSameArrivalLaw_iff]
  change (couplingMeasure B Ψ₀).map ((fun ω n ↦ B.T n ω) ∘ Prod.fst) = B.P.map (fun ω n ↦ B.T n ω)
  rw [← Measure.map_map (measurable_pi_iff.mpr B.hT_meas) measurable_fst,
    couplingMeasure_map_fst B Ψ₀]

theorem coupledControlledModel_policy_eq (B : BaselineModel Ω YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n))
    {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀) (n : ℕ) (ωc : CouplingSpace Ω YType) :
    (coupledControlledModel B hg hΨ₀).J n ωc =
      g n ((fun k ↦ (coupledControlledModel B hg hΨ₀).T k ωc),
        truncateBefore ((coupledControlledModel B hg hΨ₀).T n ωc)
          ((coupledControlledModel B hg hΨ₀).workload ωc),
        (coupledControlledModel B hg hΨ₀).Z n ωc) := by
  have hj : (fun k ↦ (coupledControlledModel B hg hΨ₀).jump k ωc) =
      fun k ↦ cplJump B g k ωc :=
    funext fun k ↦ by rw [ControlledModel.jump_def]; exact (cplJump_eq_ctrlJumpRec B g k ωc).symm
  rw [ControlledModel.workload_apply, hj]
  exact cplJ_eq_truncateBefore B g n ωc

theorem coupledControlledModel_stoppedWorkload_le_ae (B : BaselineModel Ω YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n))
    {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀) :
    ∀ᵐ ωc ∂(coupledControlledModel B hg hΨ₀).P,
      (coupledControlledModel B hg hΨ₀).stoppedWorkload ωc ≤ B.stoppedWorkload ωc.1 := by
  have heq : (coupledControlledModel B hg hΨ₀).stoppedWorkload = cplStoppedWorkload B g := by
    ext1 ωc
    have hj : (fun k ↦ (coupledControlledModel B hg hΨ₀).jump k ωc) =
        fun k ↦ cplJump B g k ωc :=
      funext fun k ↦ by rw [ControlledModel.jump_def]; exact (cplJump_eq_ctrlJumpRec B g k ωc).symm
    rw [ControlledModel.stoppedWorkload_eq, cplStoppedWorkload_eq, ControlledModel.workload_apply,
      cplWorkload_apply, hj]
    rfl
  rw [heq]
  exact stoppedWorkload_coupled_le_ae B g hΨ₀

end CouplingValidity

section Theorem3

/-- **Section 5.2 Theorem 3 (`SyS.tex`, lines 1359–1364)**: under Property **(P2)**
(`IsTypeIndepKernel Ψ`), every admission-controlled model `C` with the same arrival-epoch law as
baseline `B` is initially busy-period effective ($\hat{V}^x \preceq_{\mathrm{st}} V^x$). -/
theorem isInitiallyBusyPeriodEffective_of_typeIndep
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
    {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
    {Φ : YType → ℝ≥0 → Bool} {x : ℝ}
    (B : BaselineModel Ω YType H Ψ Φ x) (C : ControlledModel Ω' YType H Ψ Φ x)
    (hT : HasSameArrivalLaw B C) (hP2 : IsTypeIndepKernel Ψ) :
    IsInitiallyBusyPeriodEffective B C := by
  rcases C.exists_policyFun with ⟨g, hg, hpol⟩
  rcases isTypeIndepKernel_iff.mp hP2 with ⟨Ψ₀, hΨ₀⟩
  have hprobΨ₀ := isProbabilityMeasure_psi0 B hΨ₀
  let C_cpl := coupledControlledModel B hg hΨ₀
  have hT_cpl : C.P.map (fun ω n ↦ C.T n ω) = C_cpl.P.map (fun ωc n ↦ C_cpl.T n ωc) := by
    rw [hasSameArrivalLaw_iff.mp hT, hasSameArrivalLaw_iff.mp
      (coupledControlledModel_hasSameArrivalLaw B hg hΨ₀)]
  have hlaw : C.P.map C.stoppedWorkload = C_cpl.P.map C_cpl.stoppedWorkload :=
    C.map_stoppedWorkload_eq_of_samePolicy C_cpl hP2 hT_cpl hg hpol
      (coupledControlledModel_policy_eq B hg hΨ₀)
  have hB : B.P.map B.stoppedWorkload = C_cpl.P.map (fun ωc ↦ B.stoppedWorkload ωc.1) := by
    change B.P.map B.stoppedWorkload = (couplingMeasure B Ψ₀).map (B.stoppedWorkload ∘ Prod.fst)
    rw [← Measure.map_map B.measurable_stoppedWorkload measurable_fst, couplingMeasure_map_fst B Ψ₀]
  rw [isInitiallyBusyPeriodEffective_iff, hlaw, hB]
  exact stochasticLe_map_of_ae_le C_cpl.measurable_stoppedWorkload
    (B.measurable_stoppedWorkload.comp measurable_fst)
    (coupledControlledModel_stoppedWorkload_le_ae B hg hΨ₀)

/-- Corollary of Theorem 3 (`SyS.tex`, lines 1333–1338, 1359–1364): under Property **(P2)**,
every admission-controlled model `C` with the same arrival law as `B` has expected initial busy
period $\mathbb{E}[\hat{\tau}_x] \le \mathbb{E}[\tau_x]$. -/
theorem lintegral_hitZero_le_of_typeIndep
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
    {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
    {Φ : YType → ℝ≥0 → Bool} {x : ℝ}
    (B : BaselineModel Ω YType H Ψ Φ x) (C : ControlledModel Ω' YType H Ψ Φ x)
    (hT : HasSameArrivalLaw B C) (hP2 : IsTypeIndepKernel Ψ) :
    ∫⁻ ω, C.hitZero ω ∂C.P ≤ ∫⁻ ω, B.hitZero ω ∂B.P :=
  (isInitiallyBusyPeriodEffective_of_typeIndep B C hT hP2).lintegral_hitZero_le

end Theorem3

end Papers.arxiv_2607_29439
