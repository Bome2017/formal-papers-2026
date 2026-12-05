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

public import Papers.arxiv_2607_29439.CouplingMeasurability

/-!
# Coupled Service-Time Conditional Law Factorization Cases

Case-wise conditional service-time independence proofs (`cplA3_ge` and `cplA3_kl`) for verifying
Assumption **(Â3)** of Section 6.2 in `arXiv:2607.29439` (`SyS.tex`, lines 1546–1826) under standard
Lean axioms.

## Main declarations

- `cplA3_ge`: conditional distribution of `cplS B g n` given the causal past on the event where the
  uncontrolled join count matches the coupled controlled join count at arrival `n`.
- `cplA3_kl`: conditional distribution of `cplS B g n` given the causal past on the cell where the
  coupled controlled join count equals `k` (`<` uncontrolled count) and `k`-th uncontrolled join
  occurred at index `l < n`.

## Source correspondence

References point to `SyS.tex` (`arXiv:2607.29439v1`):
- Section 6.2 verification of **(Â3)** when $\hat{S}_n = S_n$ (`SyS.tex`, lines 1571–1785):
  `cplA3_ge`.
- Section 6.2 verification of **(Â3)** when $\hat{S}_n = S_{n_k}$ on $n_k = l < n$ (`SyS.tex`,
  lines 1571–1785): `cplA3_kl`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_29439

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

section CouplingServiceValidity

private lemma ite_eq_then' {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : p) :
    ite p a b = a := ite_eq_left hp

private lemma ite_eq_else' {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : ¬ p) :
    ite p a b = b := ite_eq_right hp

variable {Ω : Type*} [MeasurableSpace Ω]
  {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
  {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
  {Φ : YType → ℝ≥0 → Bool} {x : ℝ}

/-- Verification of **(Â3)** on the matching-join-count event `G_eq`, where `cplS B g n` equals
`B.S n`. -/
theorem cplA3_ge (B : BaselineModel Ω YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ k, Measurable (g k))
    {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀) (n : ℕ)
    {S_E : Set ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × (Fin (n + 1) → YType) × (Fin (n + 1) → ℝ))}
    (hSE : MeasurableSet S_E) (M : Set ℝ) (hM : MeasurableSet M) :
    let cplObsS : CouplingSpace Ω YType →
        (ℕ → ℝ≥0) × SkorokhodSpace ℝ × (Fin (n + 1) → YType) × (Fin (n + 1) → ℝ) := fun ωc ↦
      (fun k ↦ B.T k ωc.1, truncatedWorkloadFromPrefix x n
        (fun k ↦ B.T k ωc.1, fun j : Fin n ↦ cplJump B g j.1 ωc),
        fun j : Fin (n + 1) ↦ cplY B g j.1 ωc, fun j : Fin (n + 1) ↦ hatZ j.1 ωc)
    let E := cplObsS ⁻¹' S_E
    let G_eq := {ωc : CouplingSpace Ω YType |
      (cplAlive B g n ωc ∧ (cplI B g n ωc && cplJ B g n ωc) = true) ∧
        uncontrolledJoinCount B ωc.1 n = cplJoinCount B g ωc n}
    couplingMeasure B Ψ₀ ((E ∩ G_eq) ∩ cplS B g n ⁻¹' M) =
      couplingMeasure B Ψ₀ (E ∩ G_eq) * Ψ₀ M := by
  classical
  intro cplObsS E G_eq
  have := B.isProb; have := B.hH
  have hprobΨ₀ := isProbabilityMeasure_psi0 B hΨ₀
  rcases nonEmpty_of_prob_H B with ⟨y₀⟩
  let Qn : Ω → (ℕ → ℝ≥0) × SkorokhodSpace ℝ × (Fin (n + 1) → YType) := fun ω ↦
    (fun k ↦ B.T k ω, truncateBefore (B.T n ω) (B.workload ω), fun j : Fin (n + 1) ↦ B.Y j.1 ω)
  rcases Q_base_meas_and_le B n with ⟨hQn_m, hQn_le⟩
  let Dom := ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × (Fin (n + 1) → YType)) × CouplingAux YType
  let obs : CouplingSpace Ω YType → Dom := fun ωc ↦ (Qn ωc.1, ωc.2)
  let uB : Dom → ℕ → ℝ := fun q j ↦ recoverJumpFromTruncated q.1.1 q.1.2.1 j
  let decB : Dom → ℕ → Bool := fun q j ↦ Φ (if hj : j < n + 1 then q.1.2.2 ⟨j, hj⟩ else y₀)
    (Real.toNNReal (preJumpWorkload x q.1.1 (uB q) j))
  let uncB : ℕ → Dom → ℕ := fun r q ↦ ((Finset.range r).filter fun j ↦ decB q j).card
  rcases measurable_baseSimPrimitives x B.hΦ n y₀ with ⟨huB, -, huncB⟩
  let bKth : ℕ → Dom → ℕ := fun k q ↦ boundedKth uncB n k q
  let yB : ℕ → Dom → YType := fun j q ↦ if hj : j < n + 1 then q.1.2.2 ⟨j, hj⟩ else y₀
  let sB : ℕ → Dom → ℝ := fun j q ↦ uB q j
  let tY : ℕ → Dom → YType := fun j q ↦ (q.2 j).1
  let tS : ℕ → Dom → ℝ := fun j q ↦ (q.2 j).2.1
  let hZ : ℕ → Dom → ℝ := fun j q ↦ (q.2 j).2.2
  have hτ : Measurable (fun q : Dom ↦ q.1.1) := measurable_fst.comp measurable_fst
  have hyB : ∀ j, Measurable (yB j) := fun j ↦ by
    by_cases hj : j < n + 1
    · simp only [yB, hj, ↓reduceDIte]
      exact (measurable_pi_apply (⟨j, hj⟩ : Fin (n + 1))).comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst))
    · simp only [yB, hj, ↓reduceDIte, measurable_const]
  have hsK : ∀ j < n, ∀ k < j, Measurable (fun q : Dom ↦ sB (bKth k q) q) := fun _ _ k _ ↦
    (measurable_from_prod_countable_right (f := fun p : ℕ × Dom ↦ sB p.1 p.2)
      (fun l ↦ huB l)).comp
      ((measurable_boundedKth uncB n (fun r _ ↦ huncB r) k).prodMk measurable_id)
  have htY : ∀ j, Measurable (tY j) := fun j ↦
    measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)
  have htS : ∀ j, Measurable (tS j) := fun j ↦
    measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))
  have hhZ : ∀ j, Measurable (hZ j) := fun j ↦
    measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))
  let simHist : Dom → Fin n → YType × ℝ × Bool × Bool × ℝ := fun q ↦
    cplSimHist x Φ g q.1.1 (yB · q) (sB · q) (uncB · q) (bKth · q) (tY · q) (tS · q) (hZ · q) n
  have hsim_m : Measurable simHist := measurable_cplSimHist B.hΦ hg hτ n
    (fun j _ ↦ hyB j) (fun j _ ↦ huB j) (fun j _ ↦ huncB j) hsK (fun j _ ↦ htY j)
    (fun j _ ↦ htS j) (fun j _ ↦ hhZ j)
  rcases measurable_simCnt_uPad_alive x hτ hsim_m with ⟨hcnt_m, huPad_m, halive_m⟩
  let yN : Dom → YType := fun q ↦
    if simAliveOf x q.1.1 (simHist q) ∧ uncB n q = simCntOf (simHist q) then yB n q else tY n q
  let jN : Dom → Bool := fun q ↦ g n (q.1.1, truncatedWorkloadFromPrefix x n
    (q.1.1, fun k : Fin n ↦ (simHist q k).2.2.2.2), hZ n q)
  let iN : Dom → Bool := fun q ↦
    Φ (yN q) (Real.toNNReal (preJumpWorkload x q.1.1 (simUPadOf (simHist q)) n))
  let simObs : Dom →
      (ℕ → ℝ≥0) × SkorokhodSpace ℝ × (Fin (n + 1) → YType) × (Fin (n + 1) → ℝ) := fun q ↦
    (q.1.1, truncatedWorkloadFromPrefix x n (q.1.1, fun k : Fin n ↦ (simHist q k).2.2.2.2),
      (fun k : Fin (n + 1) ↦ if hk : k.1 < n then (simHist q ⟨k.1, hk⟩).1 else yN q),
      (fun k : Fin (n + 1) ↦ hZ k.1 q))
  have hyN_m : Measurable yN := Measurable.ite
    (halive_m.inter (measurableSet_eq_fun (huncB n) hcnt_m)) (hyB n) (htY n)
  have hjN_m : Measurable jN := (hg n).comp (hτ.prodMk
    (((measurable_truncatedWorkloadFromPrefix x n).comp
      (hτ.prodMk (measurable_pi_iff.mpr fun k ↦ measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply k).comp hsim_m))))))).prodMk
      (hhZ n)))
  have hiN_m : Measurable iN := B.hΦ.comp (hyN_m.prodMk (measurable_real_toNNReal.comp
    ((measurable_preJumpWorkload x n).comp (hτ.prodMk huPad_m))))
  have hsimObs_m : Measurable simObs := hτ.prodMk
    (((measurable_truncatedWorkloadFromPrefix x n).comp (hτ.prodMk (measurable_pi_iff.mpr fun k ↦
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        ((measurable_pi_apply k).comp hsim_m))))))).prodMk
      ((measurable_pi_iff.mpr fun k : Fin (n + 1) ↦ by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp k.2) with hlt | hlt
        · simp only [hlt, ↓reduceDIte]
          exact measurable_fst.comp ((measurable_pi_apply (⟨k.1, hlt⟩ : Fin n)).comp hsim_m)
        · simp only [hlt, lt_irrefl, ↓reduceDIte]; exact hyN_m).prodMk
        (measurable_pi_iff.mpr fun k : Fin (n + 1) ↦ hhZ k.1)))
  let A_S : Set Dom := {q | simObs q ∈ S_E ∧ (simAliveOf x q.1.1 (simHist q) ∧
    (iN q && jN q) = true) ∧ uncB n q = simCntOf (simHist q)}
  have hAS_m : MeasurableSet A_S := (hsimObs_m hSE).inter ((halive_m.inter
    (((measurable_of_countable (fun b : Bool × Bool ↦ b.1 && b.2)).comp
      (hiN_m.prodMk hjN_m)) (MeasurableSet.singleton true))).inter
    (measurableSet_eq_fun (huncB n) hcnt_m))
  let A := obs ⁻¹' A_S
  have hA_comap : MeasurableSet[MeasurableSpace.comap obs inferInstance] A := ⟨A_S, hAS_m, rfl⟩
  have hgood_eq : ∀ {ωc : CouplingSpace Ω YType},
      IsValidArrivalSeq (fun k ↦ B.T k ωc.1) → (∀ k, 0 < B.S k ωc.1) →
      simHist (obs ωc) = (fun k : Fin n ↦
        (cplY B g k.1 ωc, cplS B g k.1 ωc, cplJ B g k.1 ωc, cplI B g k.1 ωc, cplJump B g k.1 ωc)) ∧
      (uncB n (obs ωc) = uncontrolledJoinCount B ωc.1 n) ∧
      ((ωc ∈ A ↔ ωc ∈ E ∩ G_eq) ∧ (ωc ∈ G_eq → cplS B g n ωc = B.S n ωc.1)) := by
    intro ωc hτv hSv
    have hu_eq : ∀ j < n, uB (obs ωc) j = B.jump j ωc.1 := fun j hj ↦ by
      simp only [uB, obs, Qn, recoverJumpFromTruncated_apply, B.workload_apply]
      exact truncateBefore_workloadPath_jump_at_arrival B.hx.le hτv
        (fun i ↦ B.jump_nonneg i ωc.1) hj
    have hdec_eq : ∀ j ≤ n, decB (obs ωc) j = B.joinDec j ωc.1 := fun j hj ↦ by
      simp only [decB, obs, Qn, Nat.lt_succ_of_le hj, ↓reduceDIte]
      rw [B.joinDec_apply, baselineJoinRec_eq,
        show baselineJumpRec x Φ (fun k ↦ B.T k ωc.1) (fun k ↦ B.Y k ωc.1)
          (fun k ↦ B.S k ωc.1) = fun k ↦ B.jump k ωc.1 from funext fun k ↦ (B.jump_def k ωc.1).symm]
      congr 2; exact preJumpWorkload_congr x (fun _ _ ↦ rfl) fun i hi ↦ hu_eq i (hi.trans_le hj)
    have hunc_eq : ∀ r ≤ n, uncB r (obs ωc) = uncontrolledJoinCount B ωc.1 r := fun r hr ↦ by
      simp only [uncB, uncontrolledJoinCount_apply]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      exact and_congr_right fun hjr ↦ by rw [hdec_eq j (hjr.le.trans hr)]
    have hsim_eq : simHist (obs ωc) = fun k : Fin n ↦ (cplY B g k.1 ωc, cplS B g k.1 ωc,
        cplJ B g k.1 ωc, cplI B g k.1 ωc, cplJump B g k.1 ωc) :=
      cplSimHist_eq_of_eq B g ωc n rfl (fun j hj _ ↦ by simp [yB, obs, Qn, hj.le])
        (fun j hj ⟨hal_j, hij_j, hcnt_j⟩ ↦ by
          have hsum_j : ∀ r ≤ j,
              ∑ i ∈ Finset.range r, cplJump B g i ωc ≤ ∑ i ∈ Finset.range r, B.jump i ωc.1 :=
            fun r hr ↦ (cpl_invariant B g hτv hSv
              (cplAlive_mono_index B g hτv hr hal_j)).2.2.1 ▸
              (cpl_invariant B g hτv hSv (cplAlive_mono_index B g hτv hr hal_j)).2.2.2.1
          have heq_j : ∑ i ∈ Finset.range j, cplJump B g i ωc =
              ∑ i ∈ Finset.range j, B.jump i ωc.1 :=
            (cpl_invariant B g hτv hSv hal_j).2.2.2.2.mpr hcnt_j
          have hI_eq := cplI_eq_joinDec_of_alive B g hτv hal_j hcnt_j hsum_j heq_j
          have hBj : B.joinDec j ωc.1 = true := hI_eq ▸ ((Bool.and_eq_true _ _).mp hij_j).1
          simp only [sB, hu_eq j hj, BaselineModel.jump_apply, hBj, ↓reduceIte,
            max_eq_left (hSv j).le])
        (fun j hj hcond ↦ by
          have hbk : bKth (cplJoinCount B g ωc j) (obs ωc) =
              kthUncontrolledJoinIdx B ωc.1 (cplJoinCount B g ωc j) :=
            boundedKth_eq uncB n B (obs ωc) ωc.1 hunc_eq hj.le hcond.2.2
          have hlt : kthUncontrolledJoinIdx B ωc.1 (cplJoinCount B g ωc j) < n :=
            (kthUncontrolledJoinIdx_lt B ωc.1 hcond.2.2).trans hj
          have hBdec := joinDec_kthUncontrolledJoinIdx B ωc.1 hcond.2.2
          simp only [bKth] at hbk ⊢
          rw [hbk, show sB _ (obs ωc) = uB (obs ωc) _ from rfl, hu_eq _ hlt,
            BaselineModel.jump_apply, hBdec, ite_eq_then' rfl, max_eq_left (hSv _).le])
        (fun j hj ↦ by rw [hunc_eq j hj.le]) (fun j hj ↦ by rw [hunc_eq j hj.le])
        (fun j _ ↦ by simp [tY, obs, tildeY_apply]) (fun j _ ↦ by simp [tS, obs, tildeS_apply])
        (fun j _ ↦ by simp [hZ, obs, hatZ_apply])
    have ha1 := simAliveOf_iff_cplAlive B g hsim_eq
    have hc1 : simCntOf (simHist (obs ωc)) = cplJoinCount B g ωc n := by
      rw [simCntOf_def, hsim_eq]; exact card_fin_filter_eq_cplJoinCount B g ωc n
    have hy_eq : yN (obs ωc) = cplY B g n ωc := by
      dsimp only [yN]; rw [cplY_eq, hunc_eq n le_rfl, hc1]
      by_cases hc : cplAlive B g n ωc ∧ uncontrolledJoinCount B ωc.1 n = cplJoinCount B g ωc n
      · rw [ite_eq_then' ⟨ha1.mpr hc.1, hc.2⟩, ite_eq_then' hc]; simp [yB, obs, Qn]
      · have hc' : ¬ (simAliveOf x (obs ωc).1.1 (simHist (obs ωc)) ∧
            uncontrolledJoinCount B ωc.1 n = cplJoinCount B g ωc n) := fun h ↦ hc ⟨ha1.mp h.1, h.2⟩
        rw [ite_eq_else' hc', ite_eq_else' hc]; simp [tY, obs, tildeY_apply]
    have hj_eq : jN (obs ωc) = cplJ B g n ωc :=
      simJ_of_eq B g hsim_eq (by simp [hZ, obs, hatZ_apply])
    have hi_eq : iN (obs ωc) = cplI B g n ωc := simI_of_eq B g hsim_eq hy_eq
    have hobs_eq : simObs (obs ωc) = cplObsS ωc := by
      dsimp only [simObs, cplObsS]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
      · exact congrArg (fun u : Fin n → ℝ ↦
            truncatedWorkloadFromPrefix x n ((fun k ↦ B.T k ωc.1), u))
          (funext fun r ↦ congrArg (·.2.2.2.2) (congrFun hsim_eq r))
      · ext k; dsimp only
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp k.2) with hlt | hlt
        · simp [hlt, hsim_eq]
        · have hk : k.1 = n := hlt; simp [hk, hy_eq]
      · ext _; simp [hZ, obs, hatZ_apply]
    refine ⟨hsim_eq, hunc_eq n le_rfl, ⟨?_, fun hG ↦ ?_⟩⟩
    · simp only [A, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, A_S, E, G_eq,
        hobs_eq, hunc_eq n le_rfl, hc1, hi_eq, hj_eq]
      exact ⟨fun ⟨hE', ha, hcnt⟩ ↦ ⟨hE', ⟨ha1.mp ha.1, ha.2⟩, hcnt⟩,
        fun ⟨hE', ha, hcnt⟩ ↦ ⟨hE', ⟨ha1.mpr ha.1, ha.2⟩, hcnt⟩⟩
    · rw [cplS_eq, ite_eq_then' hG.1, ite_eq_then' hG.2]
  have hfac := couplingMeasure_inter_fst_eq_mul B Ψ₀ hQn_m (B.hS_meas n) hM
    (fun _ hE₁ ↦ by
      rw [B.hA3 n (hQn_le _ hE₁) hM]; simp_rw [hΨ₀]; rw [setLIntegral_const, mul_comm]) hA_comap
  have hA_ae1 : ((A ∩ (fun ωc ↦ B.S n ωc.1) ⁻¹' M) : Set (CouplingSpace Ω YType)) =ᵐ[
      couplingMeasure B Ψ₀] ((E ∩ G_eq) ∩ cplS B g n ⁻¹' M) :=
    (ae_valid_and_pos_couplingMeasure B hΨ₀).mono fun ωc ⟨hτv, hSv, _⟩ ↦ by
      have hg := hgood_eq hτv hSv
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨hA, hBM⟩ ↦ let hEG := hg.2.2.1.mp hA; ⟨hEG, by rwa [hg.2.2.2 hEG.2]⟩,
        fun ⟨hEG, hSM⟩ ↦ ⟨hg.2.2.1.mpr hEG, by rwa [← hg.2.2.2 hEG.2]⟩⟩
  have hA_ae2 : (A : Set (CouplingSpace Ω YType)) =ᵐ[couplingMeasure B Ψ₀] (E ∩ G_eq) :=
    (ae_valid_and_pos_couplingMeasure B hΨ₀).mono fun ωc ⟨hτv, hSv, _⟩ ↦
      (hgood_eq hτv hSv).2.2.1
  rwa [← measure_congr hA_ae1, ← measure_congr hA_ae2]

/-- Verification of **(Â3)** on the strictly-smaller-join-count cell `G_kl` where
`cplJoinCount B g ωc n = k` and `kthUncontrolledJoinIdx B ωc.1 k = l < n`, so `cplS B g n` equals
`B.S l`. -/
theorem cplA3_kl (B : BaselineModel Ω YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ k, Measurable (g k))
    {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀) (n : ℕ)
    {S_E : Set ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × (Fin (n + 1) → YType) × (Fin (n + 1) → ℝ))}
    (hSE : MeasurableSet S_E) (M : Set ℝ) (hM : MeasurableSet M) (k l : Fin n) :
    let cplObsS : CouplingSpace Ω YType →
        (ℕ → ℝ≥0) × SkorokhodSpace ℝ × (Fin (n + 1) → YType) × (Fin (n + 1) → ℝ) := fun ωc ↦
      (fun k ↦ B.T k ωc.1, truncatedWorkloadFromPrefix x n
        (fun k ↦ B.T k ωc.1, fun j : Fin n ↦ cplJump B g j.1 ωc),
        fun j : Fin (n + 1) ↦ cplY B g j.1 ωc, fun j : Fin (n + 1) ↦ hatZ j.1 ωc)
    let E := cplObsS ⁻¹' S_E
    let G_kl := {ωc : CouplingSpace Ω YType |
      (cplAlive B g n ωc ∧ (cplI B g n ωc && cplJ B g n ωc) = true) ∧
        cplJoinCount B g ωc n = k.1 ∧ k.1 < uncontrolledJoinCount B ωc.1 n ∧
        kthUncontrolledJoinIdx B ωc.1 k.1 = l.1}
    couplingMeasure B Ψ₀ ((E ∩ G_kl) ∩ cplS B g n ⁻¹' M) =
      couplingMeasure B Ψ₀ (E ∩ G_kl) * Ψ₀ M := by
  classical
  intro cplObsS E G_kl
  have := B.isProb; have := B.hH
  have hprobΨ₀ := isProbabilityMeasure_psi0 B hΨ₀
  rcases nonEmpty_of_prob_H B with ⟨y₀⟩
  let Ql : Ω → (ℕ → ℝ≥0) × SkorokhodSpace ℝ × (Fin (l.1 + 1) → YType) := fun ω ↦
    (fun k ↦ B.T k ω, truncateBefore (B.T l.1 ω) (B.workload ω),
      fun j : Fin (l.1 + 1) ↦ B.Y j.1 ω)
  rcases Q_base_meas_and_le B l.1 with ⟨hQl_m, hQl_le⟩
  let Dom := ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × (Fin (l.1 + 1) → YType)) × CouplingAux YType
  let obs : CouplingSpace Ω YType → Dom := fun ωc ↦ (Ql ωc.1, ωc.2)
  let uB : Dom → ℕ → ℝ := fun q j ↦ recoverJumpFromTruncated q.1.1 q.1.2.1 j
  let decB : Dom → ℕ → Bool := fun q j ↦ Φ (if hj : j < l.1 + 1 then q.1.2.2 ⟨j, hj⟩ else y₀)
    (Real.toNNReal (preJumpWorkload x q.1.1 (uB q) j))
  let uncB : ℕ → Dom → ℕ := fun r q ↦ ((Finset.range r).filter fun j ↦ decB q j).card
  rcases measurable_baseSimPrimitives x B.hΦ l.1 y₀ with ⟨huB, hdecB, huncB⟩
  let uncSim : ℕ → Dom → ℕ := fun j q ↦ if j ≤ l.1 then uncB j q else k.1 + 1
  let bKth : ℕ → Dom → ℕ := fun r q ↦ boundedKth uncB l.1 r q
  let yB : ℕ → Dom → YType := fun j q ↦ if hj : j < l.1 + 1 then q.1.2.2 ⟨j, hj⟩ else y₀
  let sB : ℕ → Dom → ℝ := fun j q ↦ uB q j
  let tY : ℕ → Dom → YType := fun j q ↦ (q.2 j).1
  let tS : ℕ → Dom → ℝ := fun j q ↦ (q.2 j).2.1
  let hZ : ℕ → Dom → ℝ := fun j q ↦ (q.2 j).2.2
  have hτ : Measurable (fun q : Dom ↦ q.1.1) := measurable_fst.comp measurable_fst
  have hyB : ∀ j, Measurable (yB j) := fun j ↦ by
    by_cases hj : j < l.1 + 1
    · simp only [yB, hj, ↓reduceDIte]
      exact (measurable_pi_apply (⟨j, hj⟩ : Fin (l.1 + 1))).comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst))
    · simp only [yB, hj, ↓reduceDIte, measurable_const]
  have huncSim : ∀ j, Measurable (uncSim j) := fun j ↦ by
    by_cases hj : j ≤ l.1
    · simp only [uncSim, hj, ↓reduceIte]; exact huncB j
    · simp only [uncSim, hj, ↓reduceIte, measurable_const]
  have hsK : ∀ j < n, ∀ r < j, Measurable (fun q : Dom ↦ sB (bKth r q) q) := fun _ _ r _ ↦
    (measurable_from_prod_countable_right (f := fun p : ℕ × Dom ↦ sB p.1 p.2)
      (fun m ↦ huB m)).comp
      ((measurable_boundedKth uncB l.1 (fun i _ ↦ huncB i) r).prodMk measurable_id)
  have htY : ∀ j, Measurable (tY j) := fun j ↦
    measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)
  have htS : ∀ j, Measurable (tS j) := fun j ↦
    measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))
  have hhZ : ∀ j, Measurable (hZ j) := fun j ↦
    measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))
  let simHist : Dom → Fin n → YType × ℝ × Bool × Bool × ℝ := fun q ↦
    cplSimHist x Φ g q.1.1 (yB · q) (sB · q) (uncSim · q) (bKth · q) (tY · q) (tS · q) (hZ · q) n
  have hsim_m : Measurable simHist := measurable_cplSimHist B.hΦ hg hτ n
    (fun j _ ↦ hyB j) (fun j _ ↦ huB j) (fun j _ ↦ huncSim j) hsK (fun j _ ↦ htY j)
    (fun j _ ↦ htS j) (fun j _ ↦ hhZ j)
  rcases measurable_simCnt_uPad_alive x hτ hsim_m with ⟨hcnt_m, huPad_m, halive_m⟩
  let jN : Dom → Bool := fun q ↦ g n (q.1.1, truncatedWorkloadFromPrefix x n
    (q.1.1, fun r : Fin n ↦ (simHist q r).2.2.2.2), hZ n q)
  let iN : Dom → Bool := fun q ↦
    Φ (tY n q) (Real.toNNReal (preJumpWorkload x q.1.1 (simUPadOf (simHist q)) n))
  let simObs : Dom →
      (ℕ → ℝ≥0) × SkorokhodSpace ℝ × (Fin (n + 1) → YType) × (Fin (n + 1) → ℝ) := fun q ↦
    (q.1.1, truncatedWorkloadFromPrefix x n (q.1.1, fun r : Fin n ↦ (simHist q r).2.2.2.2),
      (fun r : Fin (n + 1) ↦ if hr : r.1 < n then (simHist q ⟨r.1, hr⟩).1 else tY n q),
      (fun r : Fin (n + 1) ↦ hZ r.1 q))
  have hjN_m : Measurable jN := (hg n).comp (hτ.prodMk
    (((measurable_truncatedWorkloadFromPrefix x n).comp
      (hτ.prodMk (measurable_pi_iff.mpr fun r ↦ measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply r).comp hsim_m))))))).prodMk
      (hhZ n)))
  have hiN_m : Measurable iN := B.hΦ.comp ((htY n).prodMk (measurable_real_toNNReal.comp
    ((measurable_preJumpWorkload x n).comp (hτ.prodMk huPad_m))))
  have hsimObs_m : Measurable simObs := hτ.prodMk
    (((measurable_truncatedWorkloadFromPrefix x n).comp (hτ.prodMk (measurable_pi_iff.mpr fun r ↦
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        ((measurable_pi_apply r).comp hsim_m))))))).prodMk
      ((measurable_pi_iff.mpr fun r : Fin (n + 1) ↦ by
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp r.2) with hlt | hlt
        · simp only [hlt, ↓reduceDIte]
          exact measurable_fst.comp ((measurable_pi_apply (⟨r.1, hlt⟩ : Fin n)).comp hsim_m)
        · simp only [hlt, lt_irrefl, ↓reduceDIte]; exact htY n).prodMk
        (measurable_pi_iff.mpr fun r : Fin (n + 1) ↦ hhZ r.1)))
  let A_S : Set Dom := {q | uncB l.1 q = k.1 ∧ decB q l.1 = true ∧
    simAliveOf x q.1.1 (simHist q) ∧ simCntOf (simHist q) = k.1 ∧ (iN q && jN q) = true ∧
    simObs q ∈ S_E}
  have hAS_m : MeasurableSet A_S := (measurableSet_eq_fun (huncB l.1) measurable_const).inter
    (((hdecB l.1) (MeasurableSet.singleton true)).inter (halive_m.inter
      ((measurableSet_eq_fun hcnt_m measurable_const).inter
        ((((measurable_of_countable (fun b : Bool × Bool ↦ b.1 && b.2)).comp
          (hiN_m.prodMk hjN_m)) (MeasurableSet.singleton true)).inter (hsimObs_m hSE)))))
  let A := obs ⁻¹' A_S
  have hA_comap : MeasurableSet[MeasurableSpace.comap obs inferInstance] A := ⟨A_S, hAS_m, rfl⟩
  have hgood_eq : ∀ {ωc : CouplingSpace Ω YType},
      IsValidArrivalSeq (fun i ↦ B.T i ωc.1) → (∀ i, 0 < B.S i ωc.1) →
      ((ωc ∈ A ↔ ωc ∈ E ∩ G_kl) ∧ (ωc ∈ G_kl → cplS B g n ωc = B.S l.1 ωc.1)) := by
    intro ωc hτv hSv
    have hu_eq : ∀ j < l.1, uB (obs ωc) j = B.jump j ωc.1 := fun j hj ↦ by
      simp only [uB, obs, Ql, recoverJumpFromTruncated_apply, B.workload_apply]
      exact truncateBefore_workloadPath_jump_at_arrival B.hx.le hτv
        (fun i ↦ B.jump_nonneg i ωc.1) hj
    have hdec_eq : ∀ j ≤ l.1, decB (obs ωc) j = B.joinDec j ωc.1 := fun j hj ↦ by
      simp only [decB, obs, Ql, Nat.lt_succ_of_le hj, ↓reduceDIte]
      rw [B.joinDec_apply, baselineJoinRec_eq,
        show baselineJumpRec x Φ (fun i ↦ B.T i ωc.1) (fun i ↦ B.Y i ωc.1)
          (fun i ↦ B.S i ωc.1) = fun i ↦ B.jump i ωc.1 from funext fun i ↦ (B.jump_def i ωc.1).symm]
      congr 2; exact preJumpWorkload_congr x (fun _ _ ↦ rfl) fun i hi ↦ hu_eq i (hi.trans_le hj)
    have hunc_eq : ∀ r ≤ l.1 + 1, uncB r (obs ωc) = uncontrolledJoinCount B ωc.1 r := fun r hr ↦ by
      simp only [uncB, uncontrolledJoinCount_apply]; congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      exact and_congr_right fun hjr ↦ by rw [hdec_eq j (Nat.lt_succ_iff.mp (hjr.trans_le hr))]
    have hcpl_agree :
        cplJoinCount B g ωc n < uncontrolledJoinCount B ωc.1 n →
        simHist (obs ωc) = (fun r : Fin n ↦
          (cplY B g r.1 ωc, cplS B g r.1 ωc, cplJ B g r.1 ωc, cplI B g r.1 ωc,
            cplJump B g r.1 ωc)) →
        (simAliveOf x (obs ωc).1.1 (simHist (obs ωc)) ↔ cplAlive B g n ωc) ∧
        simCntOf (simHist (obs ωc)) = cplJoinCount B g ωc n ∧
        iN (obs ωc) = cplI B g n ωc ∧ jN (obs ωc) = cplJ B g n ωc ∧
        simObs (obs ωc) = cplObsS ωc := fun hcpl_lt hsim_eq ↦ by
      have hy_eq : tY n (obs ωc) = cplY B g n ωc := by
        rw [cplY_eq, ite_eq_else' fun h ↦ absurd (h.2 ▸ hcpl_lt) (lt_irrefl _)]
        simp [tY, obs, tildeY_apply]
      have hj_eq : jN (obs ωc) = cplJ B g n ωc :=
        simJ_of_eq B g hsim_eq (by simp [hZ, obs, hatZ_apply])
      have hi_eq : iN (obs ωc) = cplI B g n ωc := simI_of_eq B g hsim_eq hy_eq
      have hobs_eq : simObs (obs ωc) = cplObsS ωc := by
        dsimp only [simObs, cplObsS]
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
        · exact congrArg (fun u : Fin n → ℝ ↦
              truncatedWorkloadFromPrefix x n ((fun k ↦ B.T k ωc.1), u))
            (funext fun r ↦ congrArg (·.2.2.2.2) (congrFun hsim_eq r))
        · ext r; dsimp only
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp r.2) with hlt | hlt
          · simp [hlt, hsim_eq]
          · simp [hlt, hy_eq]
        · ext _; simp [hZ, obs, hatZ_apply]
      have hc1 : simCntOf (simHist (obs ωc)) = cplJoinCount B g ωc n := by
        rw [simCntOf_def, hsim_eq]; exact card_fin_filter_eq_cplJoinCount B g ωc n
      exact ⟨simAliveOf_iff_cplAlive B g hsim_eq, hc1, hi_eq, hj_eq, hobs_eq⟩
    refine ⟨⟨fun hA ↦ ?_, fun hEG ↦ ?_⟩, fun hG ↦ ?_⟩
    · rcases hA with ⟨huncL, hdecL, hal_sim, hcnt_sim, hij_sim, hE_sim⟩
      have hidx_pair : kthUncontrolledJoinIdx B ωc.1 k.1 = l.1 ∧
          k.1 < uncontrolledJoinCount B ωc.1 n :=
        (kthUncontrolledJoinIdx_eq_iff_of_lt B ωc.1 l.2).mpr
          ⟨(hunc_eq l.1 (Nat.le_succ l.1)).symm.trans huncL,
            (hdec_eq l.1 le_rfl).symm.trans hdecL⟩
      have hl_cnt : uncontrolledJoinCount B ωc.1 l.1 = k.1 :=
        (kthUncontrolledJoinIdx_eq_iff_of_lt B ωc.1 l.2).mp hidx_pair |>.1
      have hl_dec : B.joinDec l.1 ωc.1 = true :=
        (kthUncontrolledJoinIdx_eq_iff_of_lt B ωc.1 l.2).mp hidx_pair |>.2
      have hunc_gt : ∀ j, l.1 < j → k.1 + 1 ≤ uncontrolledJoinCount B ωc.1 j := fun j hj ↦ by
        have h1 : uncontrolledJoinCount B ωc.1 (l.1 + 1) = k.1 + 1 := by
          rw [uncontrolledJoinCount_succ, hl_cnt, hl_dec]; simp
        exact h1 ▸ monotone_uncontrolledJoinCount B ωc.1 hj
      have hprefix_eq : ∀ m ≤ n, cplSimHist x Φ g (obs ωc).1.1 (yB · (obs ωc)) (sB · (obs ωc))
            (uncSim · (obs ωc)) (bKth · (obs ωc)) (tY · (obs ωc)) (tS · (obs ωc))
            (hZ · (obs ωc)) m =
          fun r : Fin m ↦ (cplY B g r.1 ωc, cplS B g r.1 ωc, cplJ B g r.1 ωc,
            cplI B g r.1 ωc, cplJump B g r.1 ωc) := fun m hm ↦ by
        induction m with
        | zero => rw [cplSimHist_zero]; exact funext fun r ↦ r.elim0
        | succ j ih =>
          have hj_lt : j < n := Nat.lt_of_succ_le hm
          have hprev := ih hj_lt.le
          let prev := fun r : Fin j ↦ (cplY B g r.1 ωc, cplS B g r.1 ωc, cplJ B g r.1 ωc,
            cplI B g r.1 ωc, cplJump B g r.1 ωc)
          let st := cplSimStep x Φ g (obs ωc).1.1 (yB · (obs ωc)) (sB · (obs ωc))
            (uncSim · (obs ωc)) (bKth · (obs ωc)) (tY · (obs ωc)) (tS · (obs ωc))
            (hZ · (obs ωc)) j prev
          have hst_sim : simHist (obs ωc) ⟨j, hj_lt⟩ = st := by
            have hpre := cplSimHist_prefix x Φ g (obs ωc).1.1 (yB · (obs ωc)) (sB · (obs ωc))
              (uncSim · (obs ωc)) (bKth · (obs ωc)) (tY · (obs ωc)) (tS · (obs ωc))
              (hZ · (obs ωc)) hm (Fin.last j)
            rw [cplSimHist_succ, Fin.snoc_last] at hpre
            change simHist (obs ωc) ⟨j, hj_lt⟩ = st
            dsimp only [simHist, st]; rw [hprev] at hpre; exact hpre.symm
          have hpref_sim : ∀ r : Fin j, simHist (obs ωc) ⟨r.1, r.2.trans hj_lt⟩ = prev r :=
            fun r ↦ by
              have hpre := cplSimHist_prefix x Φ g (obs ωc).1.1 (yB · (obs ωc)) (sB · (obs ωc))
                (uncSim · (obs ωc)) (bKth · (obs ωc)) (tY · (obs ωc)) (tS · (obs ωc))
                (hZ · (obs ωc)) hj_lt.le r
              change simHist (obs ωc) ⟨r.1, r.2.trans hj_lt⟩ = prev r
              dsimp only [simHist]; exact hpre.symm.trans (congrFun hprev r)
          have hcnt_j : simCntOf prev = cplJoinCount B g ωc j := by
            rw [simCntOf_def]; exact card_fin_filter_eq_cplJoinCount B g ωc j
          have hkj_le : cplJoinCount B g ωc j ≤ k.1 := by
            rw [← hcnt_j, ← hcnt_sim, simCntOf_def, simCntOf_def]
            exact card_filter_le_of_prefix hj_lt.le _ _ fun r ↦ by rw [hpref_sim r]
          have halive := simAliveOf_iff_cplAlive B g (rfl : prev = prev)
          have hy_eq : st.1 = cplY B g j ωc := by
            dsimp only [st]; rw [cplSimStep_fst, hcnt_j, cplY_eq]
            by_cases hjl : j ≤ l.1
            · have hunc_val : uncSim j (obs ωc) = uncontrolledJoinCount B ωc.1 j := by
                simp [uncSim, hjl, hunc_eq j (hjl.trans (Nat.le_succ l.1))]
              by_cases hc : cplAlive B g j ωc ∧
                  uncontrolledJoinCount B ωc.1 j = cplJoinCount B g ωc j
              · rw [@ite_eq_then' _ _ (Classical.propDecidable _) _ _
                    ⟨halive.mpr hc.1, hunc_val.trans hc.2⟩,
                  ite_eq_then' hc]
                simp [yB, obs, Ql, hjl]
              · have hc' : ¬ (simAliveOf x (obs ωc).1.1 prev ∧
                    uncSim j (obs ωc) = cplJoinCount B g ωc j) :=
                  fun h ↦ hc ⟨halive.mp h.1, hunc_val.symm.trans h.2⟩
                rw [@ite_eq_else' _ _ (Classical.propDecidable _) _ _ hc',
                  ite_eq_else' hc]; simp [tY, obs, tildeY_apply]
            · have hlj : l.1 < j := Nat.lt_of_not_ge hjl
              have hunc_val : uncSim j (obs ωc) = k.1 + 1 := by simp [uncSim, hjl]
              have hc1 : ¬ (simAliveOf x (obs ωc).1.1 prev ∧
                  uncSim j (obs ωc) = cplJoinCount B g ωc j) := fun h ↦ by
                have := h.2; omega
              have hc2 : ¬ (cplAlive B g j ωc ∧
                  uncontrolledJoinCount B ωc.1 j = cplJoinCount B g ωc j) := fun h ↦ by
                have := hunc_gt j hlj; have := h.2; omega
              rw [@ite_eq_else' _ _ (Classical.propDecidable _) _ _ hc1,
                ite_eq_else' hc2]; simp [tY, obs, tildeY_apply]
          have hj_eq : st.2.2.1 = cplJ B g j ωc := by
            dsimp only [st]; rw [cplSimStep_snd_snd_fst]
            exact simJ_of_eq B g (rfl : prev = prev) (by simp [hZ, obs, hatZ_apply])
          have hi_eq : st.2.2.2.1 = cplI B g j ωc := by
            dsimp only [st]; rw [cplSimStep_snd_snd_snd_fst]
            exact simI_of_eq B g (rfl : prev = prev) hy_eq
          have hs_eq : st.2.1 = cplS B g j ωc := by
            dsimp only [st]; rw [cplSimStep_snd_fst]; dsimp only
            have hij : ((cplSimStep x Φ g (obs ωc).1.1 (yB · (obs ωc)) (sB · (obs ωc))
                (uncSim · (obs ωc)) (bKth · (obs ωc)) (tY · (obs ωc)) (tS · (obs ωc))
                (hZ · (obs ωc)) j prev).2.2.2.1 &&
                (cplSimStep x Φ g (obs ωc).1.1 (yB · (obs ωc)) (sB · (obs ωc))
                (uncSim · (obs ωc)) (bKth · (obs ωc)) (tY · (obs ωc)) (tS · (obs ωc))
                (hZ · (obs ωc)) j prev).2.2.1) = (cplI B g j ωc && cplJ B g j ωc) :=
              congrArg₂ (· && ·) hi_eq hj_eq
            rw [hij, hcnt_j, cplS_eq]
            by_cases h1 : cplAlive B g j ωc ∧ (cplI B g j ωc && cplJ B g j ωc) = true
            · rw [@ite_eq_then' _ _ (Classical.propDecidable _) _ _ ⟨halive.mpr h1.1, h1.2⟩,
                ite_eq_then' h1]
              have hand_st : ((simHist (obs ωc) ⟨j, hj_lt⟩).2.2.2.1 &&
                  (simHist (obs ωc) ⟨j, hj_lt⟩).2.2.1) = true := by
                rw [hst_sim]; change st.2.2.2.1 && st.2.2.1 = true
                simpa only [hi_eq, hj_eq, Bool.decide_eq_true] using h1.2
              have hkj_lt : cplJoinCount B g ωc j < k.1 := by
                rw [← hcnt_j, ← hcnt_sim, simCntOf_def, simCntOf_def]
                exact card_filter_lt_of_prefix_and_last hj_lt _ _ (fun r ↦ by rw [hpref_sim r])
                  hand_st
              have hinv_j := cpl_invariant B g hτv hSv h1.1
              rcases eq_or_lt_of_le hinv_j.1 with heq2 | hlt2
              · have hjl : j < l.1 := by
                  by_contra! hlj
                  have := monotone_uncontrolledJoinCount B ωc.1 hlj; omega
                have hunc_j : uncSim j (obs ωc) = cplJoinCount B g ωc j := by
                  simp [uncSim, hjl.le, hunc_eq j (hjl.le.trans (Nat.le_succ l.1)), heq2]
                rw [ite_eq_then' hunc_j, ite_eq_then' heq2.symm]
                have hsum_j : ∀ r ≤ j, ∑ i ∈ Finset.range r, cplJump B g i ωc ≤
                    ∑ i ∈ Finset.range r, B.jump i ωc.1 := fun r hr ↦
                  (cpl_invariant B g hτv hSv (cplAlive_mono_index B g hτv hr h1.1)).2.2.1 ▸
                    (cpl_invariant B g hτv hSv (cplAlive_mono_index B g hτv hr h1.1)).2.2.2.1
                have hI_eq := cplI_eq_joinDec_of_alive B g hτv h1.1 heq2.symm hsum_j
                  (hinv_j.2.2.2.2.mpr heq2.symm)
                have hBj : B.joinDec j ωc.1 = true := hI_eq ▸ ((Bool.and_eq_true _ _).mp h1.2).1
                change uB (obs ωc) j = B.S j ωc.1
                rw [hu_eq j hjl, BaselineModel.jump_apply, hBj, ite_eq_then' rfl,
                  max_eq_left (hSv j).le]
              · have hlt2' : cplJoinCount B g ωc j < uncSim j (obs ωc) := by
                  by_cases hjl : j ≤ l.1
                  · simpa [uncSim, hjl, hunc_eq j (hjl.trans (Nat.le_succ l.1))] using hlt2
                  · simp only [uncSim, hjl, ↓reduceIte]; omega
                have hkj_lt_j : cplJoinCount B g ωc j < j :=
                  hlt2.trans_le (uncontrolledJoinCount_le B ωc.1 j)
                rw [ite_eq_else' hlt2'.ne',
                  ite_eq_else' hlt2.ne',
                  @ite_eq_then' _ _ (Classical.propDecidable _) _ _ ⟨hlt2', hkj_lt_j⟩,
                  ite_eq_then' hlt2]
                have hbk : bKth (cplJoinCount B g ωc j) (obs ωc) =
                    kthUncontrolledJoinIdx B ωc.1 (cplJoinCount B g ωc j) :=
                  boundedKth_eq uncB l.1 B (obs ωc) ωc.1
                    (fun r hr ↦ hunc_eq r (hr.trans (Nat.le_succ l.1))) le_rfl (hl_cnt ▸ hkj_lt)
                have hkth_lt : kthUncontrolledJoinIdx B ωc.1 (cplJoinCount B g ωc j) < l.1 :=
                  hidx_pair.1 ▸ (strictMonoOn_kthUncontrolledJoinIdx B ωc.1 n
                    (hkj_lt.trans hidx_pair.2) hidx_pair.2 hkj_lt)
                have hBdec := joinDec_kthUncontrolledJoinIdx B ωc.1 (hl_cnt ▸ hkj_lt)
                change sB (bKth (cplJoinCount B g ωc j) (obs ωc)) (obs ωc) = _
                rw [hbk, show sB _ (obs ωc) = uB (obs ωc) _ from rfl, hu_eq _ hkth_lt,
                  BaselineModel.jump_apply, hBdec, ite_eq_then' rfl, max_eq_left (hSv _).le]
            · rw [@ite_eq_else' _ _ (Classical.propDecidable _) _ _ fun h ↦ h1 ⟨halive.mp h.1, h.2⟩,
                ite_eq_else' h1]
              simp [tS, obs, tildeS_apply]
          have hu_eq' : st.2.2.2.2 = cplJump B g j ωc := by
            dsimp only [st]; rw [cplSimStep_snd_snd_snd_snd]
            change (if _ && _ then max _ 0 else 0) = _
            have h1 : (cplSimStep x Φ g (obs ωc).1.1 (yB · (obs ωc)) (sB · (obs ωc))
                (uncSim · (obs ωc)) (bKth · (obs ωc)) (tY · (obs ωc)) (tS · (obs ωc))
                (hZ · (obs ωc)) j prev).1 = st.1 := rfl
            change (if st.2.2.2.1 && st.2.2.1 then max st.2.1 0 else 0) = _
            rw [hi_eq, hj_eq, hs_eq, cplJump_eq_step]
          refine funext fun r ↦ ?_
          rcases Fin.eq_castSucc_or_eq_last r with ⟨i, rfl⟩ | rfl
          · rw [cplSimHist_succ, Fin.snoc_castSucc]; exact congrFun hprev i
          · rw [cplSimHist_succ, Fin.snoc_last, hprev]
            exact Prod.ext hy_eq (Prod.ext hs_eq (Prod.ext hj_eq (Prod.ext hi_eq hu_eq')))
      have hcpl_eq_k : cplJoinCount B g ωc n = k.1 := by
        have hpref := hprefix_eq n le_rfl
        have hc_eq : simCntOf (simHist (obs ωc)) = cplJoinCount B g ωc n := by
          dsimp only [simHist]; rw [hpref, simCntOf_def]
          exact card_fin_filter_eq_cplJoinCount B g ωc n
        exact hc_eq.symm.trans hcnt_sim
      rcases hcpl_agree (hcpl_eq_k.symm ▸ hidx_pair.2) (hprefix_eq n le_rfl) with
        ⟨ha, hcnt, hi, hj, hobs⟩
      refine ⟨by rw [show E = cplObsS ⁻¹' S_E from rfl, Set.mem_preimage, ← hobs]; exact hE_sim,
        ⟨ha.mp hal_sim, ?_⟩, hcnt.symm.trans hcnt_sim, hidx_pair.2, hidx_pair.1⟩
      rwa [← hi, ← hj]
    · rcases hEG with ⟨hE', ⟨hal_cpl, hij_cpl⟩, hcnt_cpl, hlt_cnt, hidx_eq⟩
      have hidx_pair := (kthUncontrolledJoinIdx_eq_iff_of_lt B ωc.1 l.2).mp ⟨hidx_eq, hlt_cnt⟩
      have hunc_gt : ∀ j, l.1 < j → k.1 + 1 ≤ uncontrolledJoinCount B ωc.1 j := fun j hj ↦ by
        have h1 : uncontrolledJoinCount B ωc.1 (l.1 + 1) = k.1 + 1 := by
          rw [uncontrolledJoinCount_succ, hidx_pair.1, hidx_pair.2]; simp
        exact h1 ▸ monotone_uncontrolledJoinCount B ωc.1 hj
      have hsim_eq : simHist (obs ωc) = fun r : Fin n ↦ (cplY B g r.1 ωc, cplS B g r.1 ωc,
          cplJ B g r.1 ωc, cplI B g r.1 ωc, cplJump B g r.1 ωc) :=
        cplSimHist_eq_of_eq B g ωc n rfl
          (fun j hj ⟨_, hcnt_j⟩ ↦ by
            have hjl : j ≤ l.1 := by
              by_contra! hlj
              have := hunc_gt j hlj; have := (monotone_cplJoinCount B g ωc hj.le).trans_eq hcnt_cpl
              omega
            simp [yB, obs, Ql, hjl])
          (fun j hj ⟨hal_j, hij_j, hcnt_j⟩ ↦ by
            have hcpl_lt : cplJoinCount B g ωc j < k.1 := by
              have h1 : cplJoinCount B g ωc j + 1 = cplJoinCount B g ωc (j + 1) := by
                rw [cplJoinCount_succ, hij_j]; simp
              have h2 := (monotone_cplJoinCount B g ωc hj).trans_eq hcnt_cpl
              rw [Nat.succ_eq_add_one] at h2; omega
            have hjl : j < l.1 := by
              by_contra! hlj
              have := monotone_uncontrolledJoinCount B ωc.1 hlj; omega
            have hsum_j : ∀ r ≤ j, ∑ i ∈ Finset.range r, cplJump B g i ωc ≤
                ∑ i ∈ Finset.range r, B.jump i ωc.1 := fun r hr ↦
              (cpl_invariant B g hτv hSv (cplAlive_mono_index B g hτv hr hal_j)).2.2.1 ▸
                (cpl_invariant B g hτv hSv (cplAlive_mono_index B g hτv hr hal_j)).2.2.2.1
            have hI_eq := cplI_eq_joinDec_of_alive B g hτv hal_j hcnt_j hsum_j
              ((cpl_invariant B g hτv hSv hal_j).2.2.2.2.mpr hcnt_j)
            have hBj : B.joinDec j ωc.1 = true := hI_eq ▸ ((Bool.and_eq_true _ _).mp hij_j).1
            simp only [sB, hu_eq j hjl, BaselineModel.jump_apply, hBj, ↓reduceIte,
              max_eq_left (hSv j).le])
          (fun j hj hcond ↦ by
            have hcpl_lt : cplJoinCount B g ωc j < k.1 := by
              have h1 : cplJoinCount B g ωc j + 1 = cplJoinCount B g ωc (j + 1) := by
                rw [cplJoinCount_succ, hcond.2.1]; simp
              have h2 := (monotone_cplJoinCount B g ωc hj).trans_eq hcnt_cpl
              rw [Nat.succ_eq_add_one] at h2; omega
            have hbk : bKth (cplJoinCount B g ωc j) (obs ωc) =
                kthUncontrolledJoinIdx B ωc.1 (cplJoinCount B g ωc j) :=
              boundedKth_eq uncB l.1 B (obs ωc) ωc.1
                (fun r hr ↦ hunc_eq r (hr.trans (Nat.le_succ l.1))) le_rfl (hidx_pair.1 ▸ hcpl_lt)
            have hkth_lt : kthUncontrolledJoinIdx B ωc.1 (cplJoinCount B g ωc j) < l.1 :=
              hidx_eq ▸ (strictMonoOn_kthUncontrolledJoinIdx B ωc.1 n
                (hcpl_lt.trans hlt_cnt) hlt_cnt hcpl_lt)
            have hBdec := joinDec_kthUncontrolledJoinIdx B ωc.1 (hidx_pair.1 ▸ hcpl_lt)
            simp only [bKth] at hbk ⊢
            rw [hbk, show sB _ (obs ωc) = uB (obs ωc) _ from rfl, hu_eq _ hkth_lt,
              BaselineModel.jump_apply, hBdec, ite_eq_then' rfl, max_eq_left (hSv _).le])
          (fun j hj ↦ by
            by_cases hjl : j ≤ l.1
            · simp [uncSim, hjl, hunc_eq j (hjl.trans (Nat.le_succ l.1))]
            · have hlj := Nat.lt_of_not_ge hjl
              have hle := (monotone_cplJoinCount B g ωc hj.le).trans_eq hcnt_cpl
              have hgt := hunc_gt j hlj
              simp only [uncSim, hjl, ↓reduceIte]; constructor <;> intro h <;> omega)
          (fun j hj ↦ by
            by_cases hjl : j ≤ l.1
            · simp [uncSim, hjl, hunc_eq j (hjl.trans (Nat.le_succ l.1))]
            · have hlj := Nat.lt_of_not_ge hjl
              have hle := (monotone_cplJoinCount B g ωc hj.le).trans_eq hcnt_cpl
              have hgt := hunc_gt j hlj
              simp only [uncSim, hjl, ↓reduceIte]; exact iff_of_true (by omega) (by omega))
          (fun j _ ↦ by simp [tY, obs, tildeY_apply]) (fun j _ ↦ by simp [tS, obs, tildeS_apply])
          (fun j _ ↦ by simp [hZ, obs, hatZ_apply])
      rcases hcpl_agree (hcnt_cpl.symm ▸ hlt_cnt) hsim_eq with ⟨ha, hcnt, hi, hj, hobs⟩
      refine ⟨(hunc_eq l.1 (Nat.le_succ l.1)).trans hidx_pair.1,
        (hdec_eq l.1 le_rfl).trans hidx_pair.2, ha.mpr hal_cpl, hcnt.trans hcnt_cpl, ?_, ?_⟩
      · rwa [hi, hj]
      · exact hobs.symm ▸ hE'
    · rw [cplS_eq, ite_eq_then' hG.1, ite_eq_else' (fun h ↦ by
          have := hG.2.1; have := hG.2.2.1; omega),
        ite_eq_then' (hG.2.1.symm ▸ hG.2.2.1), hG.2.1, hG.2.2.2]
  have hfac := couplingMeasure_inter_fst_eq_mul B Ψ₀ hQl_m (B.hS_meas l.1) hM
    (fun _ hE₁ ↦ by
      rw [B.hA3 l.1 (hQl_le _ hE₁) hM]; simp_rw [hΨ₀]; rw [setLIntegral_const, mul_comm]) hA_comap
  have hA_ae1 : ((A ∩ (fun ωc ↦ B.S l.1 ωc.1) ⁻¹' M) : Set (CouplingSpace Ω YType)) =ᵐ[
      couplingMeasure B Ψ₀] ((E ∩ G_kl) ∩ cplS B g n ⁻¹' M) :=
    (ae_valid_and_pos_couplingMeasure B hΨ₀).mono fun ωc ⟨hτv, hSv, _⟩ ↦ by
      have hg := hgood_eq hτv hSv
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨hA, hBM⟩ ↦ let hEG := hg.1.mp hA; ⟨hEG, by rwa [hg.2 hEG.2]⟩,
        fun ⟨hEG, hSM⟩ ↦ ⟨hg.1.mpr hEG, by rwa [← hg.2 hEG.2]⟩⟩
  have hA_ae2 : (A : Set (CouplingSpace Ω YType)) =ᵐ[couplingMeasure B Ψ₀] (E ∩ G_kl) :=
    (ae_valid_and_pos_couplingMeasure B hΨ₀).mono fun ωc ⟨hτv, hSv, _⟩ ↦
      (hgood_eq hτv hSv).1
  rwa [← measure_congr hA_ae1, ← measure_congr hA_ae2]

end CouplingServiceValidity

end Papers.arxiv_2607_29439
