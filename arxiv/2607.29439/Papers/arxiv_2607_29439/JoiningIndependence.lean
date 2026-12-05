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

public import Papers.arxiv_2607_29439.Coupling
public import Papers.arxiv_2607_29439.Examples
public import Papers.arxiv_2607_29439.Uniqueness

/-!
# Joining-Service Independence and Remark 3 Erratum Witness

Formalization of Remark 3 (`SyS.tex`, lines 576–579) for `arXiv:2607.29439` under standard Lean
axioms: an explicit counterexample showing that Assumptions **(A1)**–**(A3)** alone do not make
successive joining customers' service requirements independent when $\Psi$ depends on $Y$ and
$\Phi$ depends on $W$ (`exists_baselineModel_not_indepFun_joiningService`), together with the sharp
repair under Property **(P2)** (`hasLaw_and_iIndepFun_joiningService_of_typeIndep`,
`iIndepFun_joiningService_of_typeIndep`).

## Main declarations

- `exists_baselineModel_not_indepFun_joiningService`
- `measurable_kthUncontrolledJoinIdx`
- `hasLaw_and_iIndepFun_joiningService_of_typeIndep`, `iIndepFun_joiningService_of_typeIndep`

## Source correspondence

References point to `SyS.tex` (`arXiv:2607.29439`):
- Remark 3 (`SyS.tex`, lines 576–579): `exists_baselineModel_not_indepFun_joiningService`,
  `hasLaw_and_iIndepFun_joiningService_of_typeIndep`, `iIndepFun_joiningService_of_typeIndep`.

## Formalization Notes

In `SyS.tex` (Remark 3, lines 576–579), the authors state that **(A1)**–**(A3)** jointly imply
mutual independence of the service requirements of customers who join the system. When $\Psi$
depends on $Y$ and $\Phi$ depends on $W$, the service requirement of the first joining customer can
alter the workload enough to gate which subsequent customer joins next and hence correlate
successive joining service requirements (`exists_baselineModel_not_indepFun_joiningService`). The
claim holds sharply under Property **(P2)** (`iIndepFun_joiningService_of_typeIndep`).
-/

public section

namespace Papers.arxiv_2607_29439

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Part 1: Remark 3 Joining-Service Independence & Erratum Witness -/

private lemma isValidArrivalSeq_natAddOne' : IsValidArrivalSeq (fun n : ℕ ↦ (n : ℝ≥0) + 1) := by
  rw [isValidArrivalSeq_iff]
  refine ⟨fun n ↦ by positivity, strictMono_nat_of_lt_succ fun n ↦ ?_,
    tendsto_atTop_atTop.mpr fun b ↦ ?_⟩
  · exact_mod_cast (by omega : n + 1 < n + 1 + 1)
  · rcases exists_nat_ge b with ⟨M, hM⟩
    exact ⟨M, fun n hn ↦ hM.trans ((Nat.cast_le.mpr hn).trans le_self_add)⟩

/-- **Remark 3 counterexample (`SyS.tex`, lines 576–579)**: Assumptions **(A1)**–**(A3)** alone do
not imply that the service requirements of joining customers are mutually independent, even when
infinitely many customers join almost surely. -/
theorem exists_baselineModel_not_indepFun_joiningService :
    let H : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
    let φ : Bool → ℝ := fun b ↦ if b then 4 else 1
    let Ψ : ProbabilityTheory.Kernel Bool ℝ :=
      ProbabilityTheory.Kernel.deterministic φ (measurable_of_countable φ)
    let Φ : Bool → ℝ≥0 → Bool := fun b w ↦ b || decide ((w : ℝ) ≤ 1)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (B : BaselineModel Ω Bool H Ψ Φ 2),
      (∀ᵐ ω ∂B.P, ∀ k, ∃ n, k < uncontrolledJoinCount B ω n) ∧
      ¬ ProbabilityTheory.IndepFun
        (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω 0) ω)
        (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω 1) ω) B.P := by
  let H : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  let φ : Bool → ℝ := fun b ↦ if b then 4 else 1
  let Ψ : ProbabilityTheory.Kernel Bool ℝ :=
    ProbabilityTheory.Kernel.deterministic φ (measurable_of_countable φ)
  let Φ : Bool → ℝ≥0 → Bool := fun b w ↦ b || decide ((w : ℝ) ≤ 1)
  have hH_prob : IsProbabilityMeasure H := ⟨by simp [H, ENNReal.inv_two_add_inv_two]⟩
  have hΨ_markov : IsMarkovKernel Ψ := inferInstance
  have hΨ_pos : ∀ b : Bool, Ψ b (Set.Iic 0) = 0 := fun b ↦ by
    rw [Kernel.deterministic_apply' _ _ measurableSet_Iic]
    cases b <;> simp [φ]
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    have hset : MeasurableSet {p : Bool × ℝ≥0 | (p.2 : ℝ) ≤ 1} :=
      measurableSet_le (NNReal.continuous_coe.measurable.comp measurable_snd) measurable_const
    have heq : Function.uncurry Φ = fun p : Bool × ℝ≥0 ↦
        if p.1 = true then true else {p : Bool × ℝ≥0 | (p.2 : ℝ) ≤ 1}.piecewise
          (fun _ ↦ true) (fun _ ↦ false) p := by
      ext ⟨b, w⟩
      cases b <;> by_cases hw : (w : ℝ) ≤ 1 <;> simp [Φ, Set.piecewise]
    rw [heq]
    exact Measurable.ite ((MeasurableSet.singleton true).preimage measurable_fst) measurable_const
      (Measurable.piecewise hset measurable_const measurable_const)
  let τ₀ : ℕ → ℝ≥0 := fun m ↦ (m : ℝ≥0) + 1
  let μ_T : Measure (ℕ → ℝ≥0) := Measure.dirac τ₀
  have hμ_valid : ∀ᵐ τ ∂μ_T, IsValidArrivalSeq τ :=
    (ae_dirac_iff measurableSet_isValidArrivalSeq).mpr isValidArrivalSeq_natAddOne'
  let B := BaselineModel.canonicalOfArrivalLaw (H := H) (Ψ := Ψ) (Φ := Φ) (x := 2)
    μ_T zero_lt_two hΨ_pos hΦ_meas hμ_valid
  have hT_ae : ∀ᵐ ω ∂B.P, ∀ n, B.T n ω = τ₀ n := by
    have h : ∀ᵐ ω ∂B.P, (fun n ↦ B.T n ω) = τ₀ := by
      have hmeas : Measurable (fun ω : (ℕ → ℝ≥0) × (ℕ → Bool × ℝ) ↦ fun n ↦ B.T n ω) :=
        measurable_pi_iff.mpr B.hT_meas
      have hmap : B.P.map (fun ω n ↦ B.T n ω) = μ_T :=
        BaselineModel.map_arrival_canonicalOfArrivalLaw μ_T zero_lt_two hΨ_pos hΦ_meas hμ_valid
      have hdir : ∀ᵐ τ ∂(B.P.map (fun ω n ↦ B.T n ω)), τ = τ₀ := by
        rw [hmap]
        exact (ae_dirac_iff (measurableSet_eq_fun measurable_id measurable_const)).mpr rfl
      exact (ae_map_iff hmeas.aemeasurable
        (measurableSet_eq_fun measurable_id measurable_const)).mp hdir
    exact h.mono fun ω hω n ↦ congrFun hω n
  have hS_ae : ∀ᵐ ω ∂B.P, ∀ n, B.S n ω = φ (B.Y n ω) := by
    rw [ae_all_iff]; intro n
    rw [ae_iff]
    have hpre : {ω | ¬ B.S n ω = φ (B.Y n ω)} =
        (fun ω ↦ (B.Y n ω, B.S n ω)) ⁻¹' {p : Bool × ℝ | p.2 ≠ φ p.1} := rfl
    have hYS : HasLaw (fun ω ↦ (B.Y n ω, B.S n ω)) (H.compProd Ψ) B.P := by
      refine ⟨((B.hY_meas n).prodMk (B.hS_meas n)).aemeasurable, ?_⟩
      have hpi_eq : (fun ω : (ℕ → ℝ≥0) × (ℕ → Bool × ℝ) ↦ (B.Y n ω, B.S n ω)) =
          (fun f : ℕ → Bool × ℝ ↦ f n) ∘ Prod.snd := by
        ext ω <;> simp [B]
      let μYS : Measure (ℕ → Bool × ℝ) := Measure.infinitePi fun _ : ℕ ↦ H.compProd Ψ
      have hB_P : B.P = μ_T.prod μYS := by simp [B, μYS]
      have hsnd : (μ_T.prod μYS).map Prod.snd = μYS := by
        have hswap : μYS.prod μ_T = (μ_T.prod μYS).map Prod.swap := Measure.prod_swap.symm
        have hfst : (μYS.prod μ_T).map Prod.fst = μYS := Measure.fst_prod
        rwa [hswap, Measure.map_map measurable_fst measurable_swap] at hfst
      rw [hpi_eq, ← Measure.map_map (measurable_pi_apply n) measurable_snd, hB_P, hsnd,
        Measure.infinitePi_map_eval]
    have hp_meas : MeasurableSet {p : Bool × ℝ | p.2 ≠ φ p.1} :=
      (measurableSet_eq_fun measurable_snd ((measurable_of_countable φ).comp measurable_fst)).compl
    rw [hpre, ← Measure.map_apply ((B.hY_meas n).prodMk (B.hS_meas n)) hp_meas, hYS.map_eq,
      Measure.compProd_apply hp_meas]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all H fun b ↦ ?_)
    have hdet := Kernel.deterministic_apply' (measurable_of_countable φ) b
      (measurable_prodMk_left (x := b) hp_meas)
    change (Ψ b) (Prod.mk b ⁻¹' {p | p.2 ≠ φ p.1}) = 0
    rw [show Ψ = Kernel.deterministic φ (measurable_of_countable φ) from rfl, hdet]
    simp
  have hY_inf : ∀ᵐ ω ∂B.P, ∀ k, ∃ m ≥ k, B.Y m ω = true := by
    rw [ae_all_iff]; intro k
    have hcompl : B.P {ω | ∀ m ≥ k, B.Y m ω = false} = 0 := by
      let A : ℕ → Set _ := fun M ↦ ⋂ j : Fin M, B.Y (k + j.1) ⁻¹' {false}
      have hA_meas : ∀ M, NullMeasurableSet (A M) B.P := fun M ↦
        (MeasurableSet.iInter fun j : Fin M ↦
          (B.hY_meas (k + j.1)) (MeasurableSet.singleton false)).nullMeasurableSet
      have hA_anti : Antitone A := fun m₁ m₂ hm ↦
        Set.iInter_mono' fun j ↦ ⟨⟨j.1, j.2.trans_le hm⟩, Set.Subset.rfl⟩
      have hA_val : ∀ M, B.P (A M) = (2⁻¹ : ℝ≥0∞) ^ M := fun M ↦ by
        have hAi : A M = ⋂ i ∈ Finset.image (k + ·) (Finset.range M), B.Y i ⁻¹' {false} := by
          ext ω; simp [A, Fin.forall_iff]
        rw [hAi,
          B.iIndepFun_Y.meas_biInter (fun i _ ↦ ⟨{false}, MeasurableSet.singleton false, rfl⟩),
          Finset.prod_image (fun a _ b _ h ↦ by omega)]
        simp_rw [← Measure.map_apply (B.hY_meas _) (MeasurableSet.singleton false),
          (B.hasLaw_Y _).map_eq]
        have hH_false : H {false} = 2⁻¹ := by
          simp [H, Measure.dirac_apply' _ (MeasurableSet.singleton false)]
        simp [hH_false]
      have h_sub : {ω | ∀ m ≥ k, B.Y m ω = false} ⊆ ⋂ M : ℕ, A M := fun ω hω ↦
        Set.mem_iInter.mpr fun M ↦ Set.mem_iInter.mpr fun j ↦
          hω (k + j.1) (Nat.le_add_right k j.1)
      refine measure_mono_null h_sub ?_
      have htend : Tendsto (fun M ↦ B.P (A M)) atTop (𝓝 (B.P (⋂ M : ℕ, A M))) :=
        tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top B.P _⟩
      simp_rw [hA_val] at htend
      exact tendsto_nhds_unique htend
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
    rw [ae_iff]
    convert hcompl using 2
    ext ω; simp [not_exists, Bool.not_eq_true]
  have hgood : ∀ᵐ ω ∂B.P,
      (∀ n, B.T n ω = τ₀ n) ∧ (∀ n, B.S n ω = φ (B.Y n ω)) ∧ (∀ k, ∃ m ≥ k, B.Y m ω = true) :=
    hT_ae.and (hS_ae.and hY_inf)
  refine ⟨_, inferInstance, B, ?_, ?_⟩
  · refine hgood.mono fun ω ⟨_, _, hinf⟩ k ↦ ?_
    induction k with
    | zero =>
      rcases hinf 0 with ⟨m, _, hm⟩
      refine ⟨m + 1, ?_⟩
      have hjoin : B.joinDec m ω = true := by
        rw [BaselineModel.joinDec_apply, baselineJoinRec_eq, hm]; rfl
      have hpos : 0 < uncontrolledJoinCount B ω (m + 1) := by
        rw [uncontrolledJoinCount_succ, hjoin]; simp
      exact hpos
    | succ k ih =>
      rcases ih with ⟨n, hn⟩
      rcases hinf n with ⟨m, hnm, hm⟩
      refine ⟨m + 1, ?_⟩
      have hjoin : B.joinDec m ω = true := by
        rw [BaselineModel.joinDec_apply, baselineJoinRec_eq, hm]; rfl
      have h1 : uncontrolledJoinCount B ω n ≤ uncontrolledJoinCount B ω m :=
        monotone_uncontrolledJoinCount B ω hnm
      rw [uncontrolledJoinCount_succ, hjoin]
      simp only [↓reduceIte]
      omega
  · intro hind
    have hP_join0 : B.P {ω | B.Y 0 ω = true} = 2⁻¹ := by
      rw [show {ω | B.Y 0 ω = true} = B.Y 0 ⁻¹' {true} from rfl,
        ← Measure.map_apply (B.hY_meas 0) (MeasurableSet.singleton true), (B.hasLaw_Y 0).map_eq]
      simp [H, Measure.dirac_apply' _ (MeasurableSet.singleton true)]
    have hpre0 : ∀ ω, (∀ n, B.T n ω = τ₀ n) → B.joinDec 0 ω = true := fun ω hT ↦ by
      rw [BaselineModel.joinDec_apply, baselineJoinRec_eq, preJumpWorkload_zero, hT 0]
      simp only [τ₀, Nat.cast_zero, zero_add, NNReal.coe_one, Φ]
      norm_num
    have hidx0 : ∀ ω, (∀ n, B.T n ω = τ₀ n) → kthUncontrolledJoinIdx B ω 0 = 0 := fun ω hT ↦ by
      have h0 : B.joinDec 0 ω = true := hpre0 ω hT
      exact ((kthUncontrolledJoinIdx_eq_iff_of_lt B ω (Nat.zero_lt_one)).mpr
        ⟨uncontrolledJoinCount_zero B ω, h0⟩).1
    have hS_n0_eq : ∀ᵐ ω ∂B.P, B.S (kthUncontrolledJoinIdx B ω 0) ω = 4 ↔ B.Y 0 ω = true :=
      hgood.mono fun ω ⟨hT, hS, _⟩ ↦ by
        rw [hidx0 ω hT, hS 0]
        cases h0 : B.Y 0 ω <;> simp [φ]
    have hP_sn0 : B.P ((fun ω ↦ B.S (kthUncontrolledJoinIdx B ω 0) ω) ⁻¹' {4}) = 2⁻¹ := by
      have heq : (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω 0) ω) ⁻¹' {4} =ᵐ[B.P]
          {ω | B.Y 0 ω = true} := hS_n0_eq.mono fun ω hω ↦ hω
      rw [measure_congr heq]
      exact hP_join0
    have hY01_sub : ({ω | B.Y 0 ω = false} ∩ {ω | B.Y 1 ω = false}) ∩
        {ω | (∀ n, B.T n ω = τ₀ n) ∧ (∀ n, B.S n ω = φ (B.Y n ω))} ⊆
        (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω 1) ω) ⁻¹' {1} := by
      rintro ω ⟨⟨hy0, hy1⟩, ⟨hT, hS⟩⟩
      have hj0 : B.joinDec 0 ω = true := hpre0 ω hT
      have hs0 : B.S 0 ω = 1 := by rw [hS 0, hy0]; simp [φ]
      have hu0 : B.jump 0 ω = 1 := by
        rw [BaselineModel.jump_apply, hj0, hs0]; norm_num
      have hpre1 : preJumpWorkload 2 (fun k ↦ B.T k ω) (fun k ↦ B.jump k ω) 1 = 1 := by
        rw [preJumpWorkload_succ, preJumpWorkload_zero, hu0, hT 0, hT 1]
        norm_num [τ₀]
      have hj1 : B.joinDec 1 ω = true := by
        rw [BaselineModel.joinDec_apply, baselineJoinRec_eq,
          show baselineJumpRec 2 Φ (fun k ↦ B.T k ω) (fun k ↦ B.Y k ω) (fun k ↦ B.S k ω) =
            fun k ↦ B.jump k ω from funext fun k ↦ (B.jump_def k ω).symm,
          hpre1, hy1]
        simp only [Φ]
        norm_num
      have hcnt1 : uncontrolledJoinCount B ω 1 = 1 := by
        rw [uncontrolledJoinCount_succ, uncontrolledJoinCount_zero, hj0]; simp
      have hidx1 : kthUncontrolledJoinIdx B ω 1 = 1 :=
        ((kthUncontrolledJoinIdx_eq_iff_of_lt B ω (by omega : 1 < 2)).mpr ⟨hcnt1, hj1⟩).1
      change B.S (kthUncontrolledJoinIdx B ω 1) ω = 1
      rw [hidx1, hS 1, hy1]; simp [φ]
    have hP_Y01 : B.P ({ω | B.Y 0 ω = false} ∩ {ω | B.Y 1 ω = false}) = 4⁻¹ := by
      rw [show {ω | B.Y 0 ω = false} ∩ {ω | B.Y 1 ω = false} =
        B.Y 0 ⁻¹' {false} ∩ B.Y 1 ⁻¹' {false} from rfl,
        (B.iIndepFun_Y.indepFun (by omega : (0 : ℕ) ≠ 1)).meas_inter
          ⟨{false}, MeasurableSet.singleton false, rfl⟩
          ⟨{false}, MeasurableSet.singleton false, rfl⟩]
      have hHf : H {false} = 2⁻¹ := by
        simp [H, Measure.dirac_apply' _ (MeasurableSet.singleton false)]
      rw [← Measure.map_apply (B.hY_meas 0) (MeasurableSet.singleton false), (B.hasLaw_Y 0).map_eq,
        ← Measure.map_apply (B.hY_meas 1) (MeasurableSet.singleton false), (B.hasLaw_Y 1).map_eq,
        hHf, ← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
      norm_num
    have hP_sn1_ge : (4⁻¹ : ℝ≥0∞) ≤
        B.P ((fun ω ↦ B.S (kthUncontrolledJoinIdx B ω 1) ω) ⁻¹' {1}) := by
      have hae : ({ω | B.Y 0 ω = false} ∩ {ω | B.Y 1 ω = false}) ∩
          {ω | (∀ n, B.T n ω = τ₀ n) ∧ (∀ n, B.S n ω = φ (B.Y n ω))} =ᵐ[B.P]
          ({ω | B.Y 0 ω = false} ∩ {ω | B.Y 1 ω = false}) := by
        filter_upwards [hT_ae, hS_ae] with ω hT hS
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hT, hS⟩⟩
      calc (4⁻¹ : ℝ≥0∞)
          = B.P ({ω | B.Y 0 ω = false} ∩ {ω | B.Y 1 ω = false}) := hP_Y01.symm
        _ = B.P (({ω | B.Y 0 ω = false} ∩ {ω | B.Y 1 ω = false}) ∩
            {ω | (∀ n, B.T n ω = τ₀ n) ∧ (∀ n, B.S n ω = φ (B.Y n ω))}) :=
          (measure_congr hae).symm
        _ ≤ B.P ((fun ω ↦ B.S (kthUncontrolledJoinIdx B ω 1) ω) ⁻¹' {1}) :=
          measure_mono hY01_sub
    have hinter_sub : ((fun ω ↦ B.S (kthUncontrolledJoinIdx B ω 0) ω) ⁻¹' {4} ∩
        (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω 1) ω) ⁻¹' {1}) ∩
        {ω | (∀ n, B.T n ω = τ₀ n) ∧ (∀ n, B.S n ω = φ (B.Y n ω)) ∧
          (∀ k, ∃ m ≥ k, B.Y m ω = true)} ⊆
        (B.Y 0 ⁻¹' {true} ∩ B.Y 1 ⁻¹' {false} ∩ B.Y 2 ⁻¹' {false} ∩ B.Y 3 ⁻¹' {false}) := by
      rintro ω ⟨⟨hsn0, hsn1⟩, ⟨hT, hS, hinf⟩⟩
      change B.S (kthUncontrolledJoinIdx B ω 0) ω = 4 at hsn0
      change B.S (kthUncontrolledJoinIdx B ω 1) ω = 1 at hsn1
      have hy0 : B.Y 0 ω = true := by
        rw [hidx0 ω hT, hS 0] at hsn0
        cases h0 : B.Y 0 ω <;> simp [φ, h0] at hsn0 ⊢
      have hj0 : B.joinDec 0 ω = true := hpre0 ω hT
      have hs0 : B.S 0 ω = 4 := by rw [hS 0, hy0]; simp [φ]
      have hu0 : B.jump 0 ω = 4 := by rw [BaselineModel.jump_apply, hj0, hs0]; norm_num
      have hcnt1 : uncontrolledJoinCount B ω 1 = 1 := by
        rw [uncontrolledJoinCount_succ, uncontrolledJoinCount_zero, hj0]; simp
      have step_false : ∀ (m : ℕ), uncontrolledJoinCount B ω m = 1 →
          1 < preJumpWorkload 2 (fun k ↦ B.T k ω) (fun k ↦ B.jump k ω) m →
          B.Y m ω = false ∧ B.joinDec m ω = false ∧ uncontrolledJoinCount B ω (m + 1) = 1 := by
        intro m hm hpre
        have hnot : B.Y m ω ≠ true := by
          intro hyt
          have hjm : B.joinDec m ω = true := by
            rw [BaselineModel.joinDec_apply, baselineJoinRec_eq, hyt]; rfl
          have hidx1 : kthUncontrolledJoinIdx B ω 1 = m :=
            ((kthUncontrolledJoinIdx_eq_iff_of_lt B ω (lt_add_one m)).mpr ⟨hm, hjm⟩).1
          rw [hidx1, hS m, hyt] at hsn1
          norm_num [φ] at hsn1
        have hyf : B.Y m ω = false := Bool.eq_false_iff.mpr hnot
        have hjm : B.joinDec m ω = false := by
          rw [BaselineModel.joinDec_apply, baselineJoinRec_eq,
            show baselineJumpRec 2 Φ (fun k ↦ B.T k ω) (fun k ↦ B.Y k ω) (fun k ↦ B.S k ω) =
              fun k ↦ B.jump k ω from funext fun k ↦ (B.jump_def k ω).symm, hyf]
          simp only [Φ, Bool.false_or, decide_eq_false_iff_not, not_le]
          rw [Real.coe_toNNReal _ (preJumpWorkload_nonneg _ _ _ _)]
          exact hpre
        have hcntm : uncontrolledJoinCount B ω (m + 1) = 1 := by
          rw [uncontrolledJoinCount_succ, hm, hjm]; simp
        exact ⟨hyf, hjm, hcntm⟩
      have hpre1 : 1 < preJumpWorkload 2 (fun k ↦ B.T k ω) (fun k ↦ B.jump k ω) 1 := by
        rw [preJumpWorkload_succ, preJumpWorkload_zero, hu0, hT 0, hT 1]; norm_num [τ₀]
      have hpre1_eq : preJumpWorkload 2 (fun k ↦ B.T k ω) (fun k ↦ B.jump k ω) 1 = 4 := by
        rw [preJumpWorkload_succ, preJumpWorkload_zero, hu0, hT 0, hT 1]; norm_num [τ₀]
      rcases step_false 1 hcnt1 hpre1 with ⟨hy1, hj1, hcnt2⟩
      have hu1 : B.jump 1 ω = 0 := by rw [BaselineModel.jump_apply, hj1]; simp
      have hpre2_eq : preJumpWorkload 2 (fun k ↦ B.T k ω) (fun k ↦ B.jump k ω) 2 = 3 := by
        rw [preJumpWorkload_succ, hpre1_eq, hu1, hT 1, hT 2]; norm_num [τ₀]
      rcases step_false 2 hcnt2 (by linarith) with ⟨hy2, hj2, hcnt3⟩
      have hu2 : B.jump 2 ω = 0 := by rw [BaselineModel.jump_apply, hj2]; simp
      have hpre3_eq : preJumpWorkload 2 (fun k ↦ B.T k ω) (fun k ↦ B.jump k ω) 3 = 2 := by
        rw [preJumpWorkload_succ, hpre2_eq, hu2, hT 2, hT 3]; norm_num [τ₀]
      rcases step_false 3 hcnt3 (by linarith) with ⟨hy3, _, _⟩
      exact ⟨⟨⟨hy0, hy1⟩, hy2⟩, hy3⟩
    have hP_four : B.P (B.Y 0 ⁻¹' {true} ∩ B.Y 1 ⁻¹' {false} ∩ B.Y 2 ⁻¹' {false} ∩
        B.Y 3 ⁻¹' {false}) = 16⁻¹ := by
      let S4 : Fin 4 → Set Bool := fun i ↦ if i = 0 then {true} else {false}
      have hpi : B.Y 0 ⁻¹' {true} ∩ B.Y 1 ⁻¹' {false} ∩ B.Y 2 ⁻¹' {false} ∩ B.Y 3 ⁻¹' {false} =
          ⋂ i : Fin 4, B.Y i.1 ⁻¹' S4 i := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
          S4, Fin.forall_iff]
        exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i hi ↦ by
          interval_cases i <;> simp [h0, h1, h2, h3],
          fun h ↦ ⟨⟨⟨by simpa using h 0 (by decide), by simpa using h 1 (by decide)⟩,
            by simpa using h 2 (by decide)⟩, by simpa using h 3 (by decide)⟩⟩
      have hsub : iIndepFun (fun i : Fin 4 ↦ B.Y i.1) B.P :=
        B.iIndepFun_Y.precomp Fin.val_injective
      rw [hpi, hsub.meas_iInter (fun i ↦ ⟨S4 i, by fin_cases i <;> simp [S4], rfl⟩)]
      have hHt : H {true} = 2⁻¹ := by
        simp [H, Measure.dirac_apply' _ (MeasurableSet.singleton true)]
      have hHf : H {false} = 2⁻¹ := by
        simp [H, Measure.dirac_apply' _ (MeasurableSet.singleton false)]
      have hcoord : ∀ i : Fin 4, B.P (B.Y i.1 ⁻¹' S4 i) = 2⁻¹ := fun i ↦ by
        rw [← Measure.map_apply (B.hY_meas i.1) (by fin_cases i <;> simp [S4]),
          (B.hasLaw_Y i.1).map_eq]
        fin_cases i <;> simp [S4, hHt, hHf]
      simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num [← ENNReal.inv_pow]
    have hle16 : B.P ((fun ω ↦ B.S (kthUncontrolledJoinIdx B ω 0) ω) ⁻¹' {4} ∩
        (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω 1) ω) ⁻¹' {1}) ≤ 16⁻¹ := by
      have hae : ((fun ω ↦ B.S (kthUncontrolledJoinIdx B ω 0) ω) ⁻¹' {4} ∩
          (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω 1) ω) ⁻¹' {1}) ∩
          {ω | (∀ n, B.T n ω = τ₀ n) ∧ (∀ n, B.S n ω = φ (B.Y n ω)) ∧
            (∀ k, ∃ m ≥ k, B.Y m ω = true)} =ᵐ[B.P]
          ((fun ω ↦ B.S (kthUncontrolledJoinIdx B ω 0) ω) ⁻¹' {4} ∩
            (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω 1) ω) ⁻¹' {1}) := by
        filter_upwards [hgood] with ω h
        exact ⟨fun x ↦ x.1, fun x ↦ ⟨x, h⟩⟩
      rw [← measure_congr hae]
      exact (measure_mono hinter_sub).trans_eq hP_four
    have hind_eq := hind.meas_inter ⟨{4}, MeasurableSet.singleton 4, rfl⟩
      ⟨{1}, MeasurableSet.singleton 1, rfl⟩
    have hge8 : (8⁻¹ : ℝ≥0∞) ≤ B.P ((fun ω ↦ B.S (kthUncontrolledJoinIdx B ω 0) ω) ⁻¹' {4} ∩
        (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω 1) ω) ⁻¹' {1}) := by
      rw [hind_eq, hP_sn0]
      calc (8⁻¹ : ℝ≥0∞) = 2⁻¹ * 4⁻¹ := by
            rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]; norm_num
        _ ≤ 2⁻¹ * B.P ((fun ω ↦ B.S (kthUncontrolledJoinIdx B ω 1) ω) ⁻¹' {1}) := by
            gcongr
    have hbad : (8⁻¹ : ℝ≥0∞) ≤ 16⁻¹ := hge8.trans hle16
    have hbadR := ENNReal.toReal_mono (by norm_num) hbad
    norm_num at hbadR

@[fun_prop] theorem measurable_kthUncontrolledJoinIdx {Ω : Type*} [MeasurableSpace Ω]
    {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
    {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ} {Φ : YType → ℝ≥0 → Bool} {x : ℝ}
    (B : BaselineModel Ω YType H Ψ Φ x) (k : ℕ) :
    Measurable (fun ω ↦ kthUncontrolledJoinIdx B ω k) := by
  refine measurable_to_countable fun ω₀ ↦ ?_
  generalize hk_val : kthUncontrolledJoinIdx B ω₀ k = l
  cases l with
  | zero =>
    have hpre : (fun ω ↦ kthUncontrolledJoinIdx B ω k) ⁻¹' {0} =
        {ω | k + 1 ≤ uncontrolledJoinCount B ω 1} ∪
          ⋂ m : ℕ, {ω | uncontrolledJoinCount B ω (m + 1) ≤ k} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_ofPred_eq, Set.mem_iInter, kthUncontrolledJoinIdx_apply]
      constructor
      · intro h0
        by_cases hne : ({m : ℕ | k + 1 ≤ uncontrolledJoinCount B ω (m + 1)}).Nonempty
        · left; exact Nat.sInf_mem hne |> fun hm ↦ by
            change sInf {l | k + 1 ≤ uncontrolledJoinCount B ω (l + 1)} = 0 at h0
            rwa [h0] at hm
        · right; intro m; by_contra! hgt; exact hne ⟨m, hgt⟩
      · rintro (h | h)
        · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h)
        · rw [show {m : ℕ | k + 1 ≤ uncontrolledJoinCount B ω (m + 1)} = ∅ by
            ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
            exact Nat.lt_succ_of_le (h m), Nat.sInf_empty]
    rw [hpre]
    exact (measurableSet_le measurable_const (measurable_uncontrolledJoinCount B 1)).union
      (MeasurableSet.iInter fun m ↦
        measurableSet_le (measurable_uncontrolledJoinCount B (m + 1)) measurable_const)
  | succ r =>
    have hpre : (fun ω ↦ kthUncontrolledJoinIdx B ω k) ⁻¹' {r + 1} =
        {ω | uncontrolledJoinCount B ω (r + 1) = k ∧ B.joinDec (r + 1) ω = true} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      rw [← kthUncontrolledJoinIdx_eq_iff_of_lt B ω (lt_add_one (r + 1))]
      refine ⟨fun heq ↦ ⟨heq, ?_⟩, fun ⟨heq, _⟩ ↦ heq⟩
      have hne : ({m : ℕ | k + 1 ≤ uncontrolledJoinCount B ω (m + 1)}).Nonempty := by
        by_contra! hemp
        have h0 : kthUncontrolledJoinIdx B ω k = 0 := by
          rw [kthUncontrolledJoinIdx_apply, hemp, Nat.sInf_empty]
        omega
      have hmem : kthUncontrolledJoinIdx B ω k ∈
          {m : ℕ | k + 1 ≤ uncontrolledJoinCount B ω (m + 1)} := by
        rw [kthUncontrolledJoinIdx_apply]; exact Nat.sInf_mem hne
      rw [heq] at hmem
      exact Nat.lt_of_succ_le hmem
    rw [hpre]
    exact ((measurable_uncontrolledJoinCount B (r + 1)) (MeasurableSet.singleton k)).inter
      ((B.measurable_joinDec (r + 1)) (MeasurableSet.singleton true))

private lemma measurable_joiningService {Ω : Type*} [MeasurableSpace Ω]
    {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
    {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ} {Φ : YType → ℝ≥0 → Bool} {x : ℝ}
    (B : BaselineModel Ω YType H Ψ Φ x) (k : ℕ) :
    Measurable (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω k) ω) := by
  intro E hE
  have hpre : (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω k) ω) ⁻¹' E =
      ⋃ l : ℕ, {ω | kthUncontrolledJoinIdx B ω k = l} ∩ B.S l ⁻¹' E := by
    ext ω; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun l ↦
    ((measurable_kthUncontrolledJoinIdx B k) (MeasurableSet.singleton l)).inter
      ((B.hS_meas l) hE)

private lemma kthUncontrolledJoinIdx_eq_iff_of_inf {Ω : Type*} [MeasurableSpace Ω]
    {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
    {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ} {Φ : YType → ℝ≥0 → Bool} {x : ℝ}
    (B : BaselineModel Ω YType H Ψ Φ x) {ω : Ω}
    (hInf : ∀ r, ∃ n, r < uncontrolledJoinCount B ω n) (k l : ℕ) :
    kthUncontrolledJoinIdx B ω k = l ↔
      (uncontrolledJoinCount B ω l = k ∧ B.joinDec l ω = true) := by
  constructor
  · intro heq
    rcases hInf k with ⟨n, hn⟩
    have hl : l < n := heq ▸ kthUncontrolledJoinIdx_lt B ω hn
    exact (kthUncontrolledJoinIdx_eq_iff_of_lt B ω hl).mp ⟨heq, hn⟩
  · intro h
    exact ((kthUncontrolledJoinIdx_eq_iff_of_lt B ω (lt_add_one l)).mpr h).1

private lemma measurableSet_joiningPrefixEvent {Ω : Type*} {YType : Type*} [MeasurableSpace YType]
    (x : ℝ) (Φ : YType → ℝ≥0 → Bool) (hΦ : Measurable (Function.uncurry Φ))
    (T : ℕ → Ω → ℝ≥0) (Y : ℕ → Ω → YType) (S : ℕ → Ω → ℝ)
    (k l : ℕ) (sets : Fin k → Set ℝ) (hsets : ∀ r, MeasurableSet (sets r)) :
    let uRec : ℕ → Ω → ℝ := fun j ω ↦
      recoverJumpFromTruncated (fun i ↦ T i ω)
        (truncateBefore (T l ω) (workloadPath x (fun i ↦ T i ω)
          (baselineJumpRec x Φ (fun i ↦ T i ω) (fun i ↦ Y i ω) (fun i ↦ S i ω)))) j
    let decRec : ℕ → Ω → Bool := fun j ω ↦
      Φ (Y j ω) (Real.toNNReal (preJumpWorkload x (fun i ↦ T i ω) (fun m ↦ uRec m ω) j))
    let cntRec : ℕ → Ω → ℕ := fun m ω ↦ ((Finset.range m).filter fun j ↦ decRec j ω).card
    MeasurableSet[baselineServicePastSigma x Φ T Y S l]
      (({ω | IsValidArrivalSeq (fun i ↦ T i ω)} ∩
        ({ω | cntRec l ω = k} ∩ {ω | decRec l ω = true})) ∩
        ⋂ r : Fin k, ⋃ j ∈ Finset.range l,
          ({ω | cntRec j ω = r.1} ∩ {ω | decRec j ω = true} ∩ uRec j ⁻¹' sets r)) := by
  intro uRec decRec cntRec
  rw [baselineServicePastSigma_def]
  let : MeasurableSpace Ω :=
    arrivalSigma T ⊔
      MeasurableSpace.comap (fun ω ↦ truncateBefore (T l ω) (workloadPath x (fun i ↦ T i ω)
        (baselineJumpRec x Φ (fun i ↦ T i ω) (fun i ↦ Y i ω) (fun i ↦ S i ω)))) inferInstance ⊔
      (⨆ j : Fin (l + 1), MeasurableSpace.comap (Y j.1) inferInstance)
  have hT_pi : Measurable (fun ω i ↦ T i ω) :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_apply_arrivalSigma T i).mono (le_sup_left.trans le_sup_left) le_rfl
  have hwTrunc : Measurable (fun ω ↦ truncateBefore (T l ω) (workloadPath x (fun i ↦ T i ω)
      (baselineJumpRec x Φ (fun i ↦ T i ω) (fun i ↦ Y i ω) (fun i ↦ S i ω)))) :=
    Measurable.of_comap_le (le_sup_right.trans le_sup_left)
  have huRec : ∀ j : ℕ, Measurable (uRec j) := fun j ↦
    (measurable_recoverJumpFromTruncated j).comp (hT_pi.prodMk hwTrunc)
  have hY_le : ∀ j ≤ l, Measurable (Y j) := fun j hj ↦
    Measurable.of_comap_le
      ((le_iSup (fun i : Fin (l + 1) ↦
        MeasurableSpace.comap (Y i.1) inferInstance) ⟨j, Nat.lt_succ_of_le hj⟩).trans
        le_sup_right)
  have hdec : ∀ j ≤ l, Measurable (decRec j) := fun j hj ↦
    hΦ.comp ((hY_le j hj).prodMk (measurable_real_toNNReal.comp
      ((measurable_preJumpWorkload x j).comp (hT_pi.prodMk (measurable_pi_iff.mpr huRec)))))
  have hcnt : ∀ m ≤ l, Measurable (cntRec m) := fun m hm ↦ by
    induction m with
    | zero =>
      simp only [cntRec, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
      exact measurable_const
    | succ m' ih =>
      have hstep_cnt : cntRec (m' + 1) =
          fun ω ↦ cntRec m' ω + if decRec m' ω then 1 else 0 := by
        ext ω
        simp only [cntRec, Finset.range_add_one, Finset.filter_insert]
        split_ifs <;> simp
      rw [hstep_cnt]
      exact (ih (Nat.le_of_succ_le hm)).add (Measurable.ite
        ((hdec m' (Nat.lt_of_lt_of_le (lt_add_one m') hm).le) (MeasurableSet.singleton true))
        measurable_const measurable_const)
  have hV : MeasurableSet {ω | IsValidArrivalSeq (fun i ↦ T i ω)} :=
    (le_sup_left.trans le_sup_left : arrivalSigma T ≤ _) _
      (measurableSet_isValidArrivalSeq_arrivalSigma T)
  refine (hV.inter (((hcnt l le_rfl) (MeasurableSet.singleton k)).inter
    ((hdec l le_rfl) (MeasurableSet.singleton true)))).inter ?_
  refine MeasurableSet.iInter fun r ↦ MeasurableSet.biUnion (Set.to_countable _)
    fun j hj ↦ ?_
  have hj_le : j ≤ l := (Finset.mem_range.mp hj).le
  exact (((hcnt j hj_le) (MeasurableSet.singleton r.1)).inter
    ((hdec j hj_le) (MeasurableSet.singleton true))).inter ((huRec j) (hsets r))

private lemma joiningService_step_factor {Ω : Type*} [MeasurableSpace Ω]
    {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
    {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ} {Φ : YType → ℝ≥0 → Bool} {x : ℝ}
    (B : BaselineModel Ω YType H Ψ Φ x) {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀)
    (hInf : ∀ᵐ ω ∂B.P, ∀ k, ∃ n, k < uncontrolledJoinCount B ω n)
    (k : ℕ) (sets : Fin k → Set ℝ) (hsets : ∀ r, MeasurableSet (sets r))
    {E_k : Set ℝ} (hEk : MeasurableSet E_k) :
    B.P ((⋂ r : Fin k, (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω r.1) ω) ⁻¹' sets r) ∩
        (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω k) ω) ⁻¹' E_k) =
      B.P (⋂ r : Fin k, (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω r.1) ω) ⁻¹' sets r) * Ψ₀ E_k := by
  have := B.isProb
  have hgood : ∀ᵐ ω ∂B.P, IsValidArrivalSeq (fun i ↦ B.T i ω) ∧ (∀ i, 0 < B.S i ω) ∧
      (∀ r, ∃ n, r < uncontrolledJoinCount B ω n) :=
    B.hT_valid.and (B.ae_pos_S.and hInf)
  let A_pref : Set Ω := ⋂ r : Fin k, (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω r.1) ω) ⁻¹' sets r
  let F : ℕ → Set Ω := fun l ↦ {ω | kthUncontrolledJoinIdx B ω k = l} ∩ A_pref
  have hF_meas : ∀ l, MeasurableSet (F l) := fun l ↦
    ((measurable_kthUncontrolledJoinIdx B k) (MeasurableSet.singleton l)).inter
      (MeasurableSet.iInter fun r ↦ (measurable_joiningService B r.1) (hsets r))
  have hF_disj : Pairwise fun l₁ l₂ ↦ Disjoint (F l₁) (F l₂) := fun l₁ l₂ hne ↦
    Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  have hF_union : (⋃ l : ℕ, F l) = A_pref := by
    ext ω; simp [F, A_pref]
  have hstep : ∀ l : ℕ, B.P (F l ∩ (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω k) ω) ⁻¹' E_k) =
      B.P (F l) * Ψ₀ E_k := fun l ↦ by
    let uRec : ℕ → Ω → ℝ := fun j ω ↦
      recoverJumpFromTruncated (fun i ↦ B.T i ω)
        (truncateBefore (B.T l ω) (workloadPath x (fun i ↦ B.T i ω)
          (baselineJumpRec x Φ (fun i ↦ B.T i ω) (fun i ↦ B.Y i ω) (fun i ↦ B.S i ω)))) j
    let decRec : ℕ → Ω → Bool := fun j ω ↦
      Φ (B.Y j ω) (Real.toNNReal (preJumpWorkload x (fun i ↦ B.T i ω) (fun m ↦ uRec m ω) j))
    let cntRec : ℕ → Ω → ℕ := fun m ω ↦ ((Finset.range m).filter fun j ↦ decRec j ω).card
    let E_l : Set Ω :=
      ({ω | IsValidArrivalSeq (fun i ↦ B.T i ω)} ∩
        ({ω | cntRec l ω = k} ∩ {ω | decRec l ω = true})) ∩
        ⋂ r : Fin k, ⋃ j ∈ Finset.range l,
          ({ω | cntRec j ω = r.1} ∩ {ω | decRec j ω = true} ∩ uRec j ⁻¹' sets r)
    have hEl_meas : MeasurableSet[baselineServicePastSigma x Φ B.T B.Y B.S l] E_l :=
      measurableSet_joiningPrefixEvent x Φ B.hΦ B.T B.Y B.S k l sets hsets
    have h_good_agree : ∀ {ω : Ω}, IsValidArrivalSeq (fun i ↦ B.T i ω) →
        (∀ i, 0 < B.S i ω) → (∀ r, ∃ n, r < uncontrolledJoinCount B ω n) →
        ((ω ∈ E_l ↔ ω ∈ F l) ∧ (ω ∈ E_l → B.S (kthUncontrolledJoinIdx B ω k) ω = B.S l ω)) :=
      fun {ω} hτ hS hinf ↦ by
        have hu_eq : ∀ j < l, uRec j ω = B.jump j ω := fun j hj ↦ by
          dsimp only [uRec]
          rw [show baselineJumpRec x Φ (fun i ↦ B.T i ω) (fun i ↦ B.Y i ω) (fun i ↦ B.S i ω) =
              fun i ↦ B.jump i ω from funext fun i ↦ (B.jump_def i ω).symm,
            recoverJumpFromTruncated_apply]
          exact truncateBefore_workloadPath_jump_at_arrival B.hx.le hτ
            (fun i ↦ B.jump_nonneg i ω) hj
        have hdec_eq : ∀ j ≤ l, decRec j ω = B.joinDec j ω := fun j hj ↦ by
          change Φ (B.Y j ω) (Real.toNNReal (preJumpWorkload x (fun i ↦ B.T i ω)
            (fun m ↦ uRec m ω) j)) = B.joinDec j ω
          rw [BaselineModel.joinDec_apply, baselineJoinRec_eq,
            show baselineJumpRec x Φ (fun i ↦ B.T i ω) (fun i ↦ B.Y i ω) (fun i ↦ B.S i ω) =
              fun i ↦ B.jump i ω from funext fun i ↦ (B.jump_def i ω).symm]
          congr 2
          exact preJumpWorkload_congr x (fun _ _ ↦ rfl) fun m hm ↦ hu_eq m (hm.trans_le hj)
        have hcnt_eq : ∀ m ≤ l, cntRec m ω = uncontrolledJoinCount B ω m := fun m hm ↦ by
          simp only [cntRec, uncontrolledJoinCount_apply]
          congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          exact and_congr_right fun hj ↦ by rw [hdec_eq j (hj.le.trans hm)]
        have hpref_iff : (cntRec l ω = k ∧ decRec l ω = true) →
            (∀ r : Fin k, (∃ j ∈ Finset.range l,
              cntRec j ω = r.1 ∧ decRec j ω = true ∧ uRec j ω ∈ sets r) ↔
              B.S (kthUncontrolledJoinIdx B ω r.1) ω ∈ sets r) := by
          intro ⟨hcntL, _⟩ r
          rw [hcnt_eq l le_rfl] at hcntL
          have hr_lt : r.1 < uncontrolledJoinCount B ω l := hcntL ▸ r.2
          let j₀ := kthUncontrolledJoinIdx B ω r.1
          have hj₀_lt : j₀ < l := kthUncontrolledJoinIdx_lt B ω hr_lt
          have hj₀_cnt : uncontrolledJoinCount B ω j₀ = r.1 :=
            uncontrolledJoinCount_kthUncontrolledJoinIdx B ω hr_lt
          have hj₀_dec : B.joinDec j₀ ω = true := joinDec_kthUncontrolledJoinIdx B ω hr_lt
          have hj₀_S : uRec j₀ ω = B.S j₀ ω := by
            rw [hu_eq j₀ hj₀_lt, BaselineModel.jump_apply, hj₀_dec]
            simp [max_eq_left (hS j₀).le]
          constructor
          · rintro ⟨j, hj_mem, hj_cnt, hj_dec, hj_set⟩
            have hj_lt : j < l := Finset.mem_range.mp hj_mem
            rw [hcnt_eq j hj_lt.le] at hj_cnt
            rw [hdec_eq j hj_lt.le] at hj_dec
            have hj_eq : j₀ = j :=
              ((kthUncontrolledJoinIdx_eq_iff_of_lt B ω hj_lt).mpr ⟨hj_cnt, hj_dec⟩).1
            change B.S j₀ ω ∈ sets r
            rw [hu_eq j hj_lt, BaselineModel.jump_apply, hj_dec] at hj_set
            simp only [↓reduceIte, max_eq_left (hS j).le] at hj_set
            rwa [hj_eq]
          · intro hSr
            refine ⟨j₀, Finset.mem_range.mpr hj₀_lt, ?_, ?_, ?_⟩
            · rwa [hcnt_eq j₀ hj₀_lt.le]
            · rwa [hdec_eq j₀ hj₀_lt.le]
            · rw [hj₀_S]; exact hSr
        constructor
        · constructor
          · rintro ⟨⟨_, hcntL, hdecL⟩, hrest⟩
            have hidxL : kthUncontrolledJoinIdx B ω k = l := by
              rw [kthUncontrolledJoinIdx_eq_iff_of_inf B hinf k l]
              exact ⟨hcnt_eq l le_rfl ▸ hcntL, hdec_eq l le_rfl ▸ hdecL⟩
            refine ⟨hidxL, Set.mem_iInter.mpr fun r ↦ ?_⟩
            have hmem := Set.mem_iInter.mp hrest r
            simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
              Set.mem_preimage, exists_prop] at hmem
            rcases hmem with ⟨j, hj, ⟨hcj, hdj⟩, hsj⟩
            exact (hpref_iff ⟨hcntL, hdecL⟩ r).mp ⟨j, hj, hcj, hdj, hsj⟩
          · rintro ⟨hidxL, hrest⟩
            have hpair := (kthUncontrolledJoinIdx_eq_iff_of_inf B hinf k l).mp hidxL
            have hcntL : cntRec l ω = k := (hcnt_eq l le_rfl).trans hpair.1
            have hdecL : decRec l ω = true := (hdec_eq l le_rfl).trans hpair.2
            refine ⟨⟨hτ, hcntL, hdecL⟩, Set.mem_iInter.mpr fun r ↦ ?_⟩
            rcases (hpref_iff ⟨hcntL, hdecL⟩ r).mpr (Set.mem_iInter.mp hrest r) with
              ⟨j, hj, hcj, hdj, hsj⟩
            simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
              Set.mem_preimage, exists_prop]
            exact ⟨j, hj, ⟨hcj, hdj⟩, hsj⟩
        · rintro ⟨⟨_, hcntL, hdecL⟩, _⟩
          have hidxL : kthUncontrolledJoinIdx B ω k = l := by
            rw [kthUncontrolledJoinIdx_eq_iff_of_inf B hinf k l]
            exact ⟨hcnt_eq l le_rfl ▸ hcntL, hdec_eq l le_rfl ▸ hdecL⟩
          rw [hidxL]
    have h_eq1 : (F l ∩ (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω k) ω) ⁻¹' E_k) =ᵐ[B.P]
        (E_l ∩ B.S l ⁻¹' E_k) := by
      filter_upwards [hgood] with ω ⟨hτ, hS, hinf⟩
      have ha := h_good_agree hτ hS hinf
      exact ⟨fun ⟨hF, hSk⟩ ↦
        let hE := ha.1.mpr hF
        ⟨hE, by simpa [ha.2 hE] using hSk⟩,
        fun ⟨hE, hSl⟩ ↦ ⟨ha.1.mp hE, by simpa [ha.2 hE] using hSl⟩⟩
    have h_eq2 : F l =ᵐ[B.P] E_l := by
      filter_upwards [hgood] with ω ⟨hτ, hS, hinf⟩
      exact (h_good_agree hτ hS hinf).1.symm
    rw [measure_congr h_eq1, B.hA3 l hEl_meas hEk]
    simp_rw [hΨ₀]
    rw [setLIntegral_const, mul_comm, measure_congr h_eq2]
  have hinter_eq : (A_pref ∩ (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω k) ω) ⁻¹' E_k) =
      ⋃ l : ℕ, (F l ∩ (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω k) ω) ⁻¹' E_k) := by
    rw [← hF_union, Set.iUnion_inter]
  have hF_inter_disj : Pairwise fun l₁ l₂ ↦
      Disjoint (F l₁ ∩ (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω k) ω) ⁻¹' E_k)
        (F l₂ ∩ (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω k) ω) ⁻¹' E_k) :=
    fun l₁ l₂ hne ↦ (hF_disj hne).mono Set.inter_subset_left Set.inter_subset_left
  have hF_inter_meas : ∀ l, MeasurableSet
      (F l ∩ (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω k) ω) ⁻¹' E_k) := fun l ↦
    (hF_meas l).inter ((measurable_joiningService B k) hEk)
  rw [hinter_eq, measure_iUnion hF_inter_disj hF_inter_meas]
  simp_rw [hstep]
  rw [ENNReal.tsum_mul_right, ← measure_iUnion hF_disj hF_meas, hF_union]

/-- **Sharp Remark 3 repair (`SyS.tex`, lines 576–579)**: Under Property **(P2)** (`Ψ y = Ψ₀`),
whenever infinitely many customers join almost surely, the service requirements of the joining
customers form an i.i.d. sequence with common distribution `Ψ₀`. -/
theorem hasLaw_and_iIndepFun_joiningService_of_typeIndep {Ω : Type*} [MeasurableSpace Ω]
    {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
    {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ} {Φ : YType → ℝ≥0 → Bool} {x : ℝ}
    (B : BaselineModel Ω YType H Ψ Φ x) {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀)
    (hInf : ∀ᵐ ω ∂B.P, ∀ k, ∃ n, k < uncontrolledJoinCount B ω n) :
    (∀ k, HasLaw (fun ω ↦ B.S (kthUncontrolledJoinIdx B ω k) ω) Ψ₀ B.P) ∧
      ProbabilityTheory.iIndepFun (fun k ω ↦ B.S (kthUncontrolledJoinIdx B ω k) ω) B.P := by
  have := B.isProb
  let X : ℕ → Ω → ℝ := fun k ω ↦ B.S (kthUncontrolledJoinIdx B ω k) ω
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ measurable_joiningService B k
  have hlaw : ∀ k, HasLaw (X k) Ψ₀ B.P := fun k ↦
    { aemeasurable := (hX_meas k).aemeasurable
      map_eq := Measure.ext fun E hE ↦ by
        rw [Measure.map_apply (hX_meas k) hE]
        have hfac := joiningService_step_factor B hΨ₀ hInf k (fun _ ↦ Set.univ)
          (fun _ ↦ MeasurableSet.univ) hE
        simpa using hfac }
  refine ⟨hlaw, ?_⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  suffices h : ∀ (m : ℕ) (F : Finset ℕ), (∀ i ∈ F, i < m) →
      ∀ {sets : ℕ → Set ℝ}, (∀ i ∈ F, MeasurableSet (sets i)) →
      B.P (⋂ i ∈ F, X i ⁻¹' sets i) = ∏ i ∈ F, B.P (X i ⁻¹' sets i) by
    intro F sets hsets
    exact h (F.sup id + 1) F (fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) hsets
  intro m
  induction m with
  | zero =>
    intro F hF _ _
    have hF0 : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
      (Nat.not_lt_zero i) (hF i hi)
    subst hF0; simp
  | succ m ih =>
    intro F hF sets hsets
    by_cases hm : m ∈ F
    · let F' := F.erase m
      have hF_eq : F = insert m F' := (Finset.insert_erase hm).symm
      have hm' : m ∉ F' := Finset.notMem_erase m F
      have hF' : ∀ i ∈ F', i < m := fun i hi ↦
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hF i (Finset.mem_of_mem_erase hi)))
          (Finset.ne_of_mem_erase hi)
      let sets' : Fin m → Set ℝ := fun r ↦ if r.1 ∈ F' then sets r.1 else Set.univ
      have hsets' : ∀ r : Fin m, MeasurableSet (sets' r) := fun r ↦ by
        by_cases hr : r.1 ∈ F'
        · simpa [sets', hr] using hsets r.1 (Finset.mem_of_mem_erase hr)
        · simp [sets', hr]
      have hinter' : (⋂ j ∈ F', X j ⁻¹' sets j) = ⋂ r : Fin m, X r.1 ⁻¹' sets' r := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, sets']
        exact ⟨fun h r ↦ by by_cases hr : r.1 ∈ F' <;> simp [hr, h],
          fun h j hj ↦ by simpa [hj] using h ⟨j, hF' j hj⟩⟩
      have hins : (⋂ i ∈ insert m F', X i ⁻¹' sets i) =
          (⋂ r : Fin m, X r.1 ⁻¹' sets' r) ∩ X m ⁻¹' sets m := by
        rw [← hinter']
        ext ω; simp [and_comm]
      have hXm : B.P (X m ⁻¹' sets m) = Ψ₀ (sets m) := by
        rw [← Measure.map_apply (hX_meas m) (hsets m hm), (hlaw m).map_eq]
      rw [hF_eq, hins, joiningService_step_factor B hΨ₀ hInf m sets' hsets' (hsets m hm),
        ← hXm, ← hinter', ih F' hF' (fun j hj ↦ hsets j (Finset.mem_of_mem_erase hj)),
        Finset.prod_insert hm', mul_comm]
    · exact ih F (fun i hi ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hF i hi))
        fun h ↦ hm (h ▸ hi)) hsets

/-- Convenience corollary of `hasLaw_and_iIndepFun_joiningService_of_typeIndep` stated directly
with `IsTypeIndepKernel Ψ`. -/
theorem iIndepFun_joiningService_of_typeIndep {Ω : Type*} [MeasurableSpace Ω]
    {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
    {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ} {Φ : YType → ℝ≥0 → Bool} {x : ℝ}
    (B : BaselineModel Ω YType H Ψ Φ x) (hP2 : IsTypeIndepKernel Ψ)
    (hInf : ∀ᵐ ω ∂B.P, ∀ k, ∃ n, k < uncontrolledJoinCount B ω n) :
    ProbabilityTheory.iIndepFun (fun k ω ↦ B.S (kthUncontrolledJoinIdx B ω k) ω) B.P := by
  rcases isTypeIndepKernel_iff.mp hP2 with ⟨Ψ₀, hΨ₀⟩
  exact (hasLaw_and_iIndepFun_joiningService_of_typeIndep B hΨ₀ hInf).2

end Papers.arxiv_2607_29439
