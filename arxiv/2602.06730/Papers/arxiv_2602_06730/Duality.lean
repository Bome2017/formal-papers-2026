module

public import Papers.arxiv_2602_06730.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Wasserstein DRO Duality and Scaled Kantorovich–Rubinstein Duality (`arXiv:2602.06730v2`)

Primal DRO non-coincidence of stability and optimality, coupling-to-Wasserstein transport cost
bridges, primal-to-Lagrangian weak duality, Wasserstein Lagrangian strong duality via robust
surrogates, and scaled Kantorovich–Rubinstein duality for Siyi Wang, Zifan Wang, and Karl H.
Johansson, *Wasserstein Robust Performative Prediction via Lagrangian Relaxation*
(`arXiv:2602.06730v2`).

## Main declarations

- **Primal DRO non-coincidence of stability and optimality**:
  `Papers.arxiv_2602_06730.exists_primalDroStable_not_optimal_and_optimal_not_stable`.
- **Transport cost and quadratic Wasserstein bridges**:
  `Papers.arxiv_2602_06730.realTransportCost_nonneg`,
  `Papers.arxiv_2602_06730.transportCost_ofReal_ne_top`,
  `Papers.arxiv_2602_06730.ofReal_realTransportCost_eq_transportCost`,
  `Papers.arxiv_2602_06730.realTransportCost_eq_toReal_transportCost`,
  `Papers.arxiv_2602_06730.wassersteinEDist_two_ne_top_of_mem_supportedProbMeasures`,
  `Papers.arxiv_2602_06730.realTransportCost_sqDistCost_eq_sq_wassersteinEDist_two`.
- **Primal-to-Lagrangian weak duality**:
  `Papers.arxiv_2602_06730.bddAbove_primalDroRisk_set`,
  `Papers.arxiv_2602_06730.bddAbove_lagrangianDroObj_set`,
  `Papers.arxiv_2602_06730.primalDroRisk_le_add_lagrangianDroObj_of_nonempty`,
  `Papers.arxiv_2602_06730.primalDroRisk_le_add_lagrangianDroObj`,
  `Papers.arxiv_2602_06730.primalDroRisk_sqDistCost_le_add_lagrangianDroObj`.
- **Wasserstein Lagrangian strong duality**:
  `Papers.arxiv_2602_06730.lagrangianDroObj_eq_integral_sup_flipped_of_measurableSet`,
  `Papers.arxiv_2602_06730.lagrangianDroObj_eq_integral_sup_flipped`,
  `Papers.arxiv_2602_06730.lagrangianDroObj_eq_decoupledRisk_of_measurableSet`,
  `Papers.arxiv_2602_06730.lagrangianDroObj_eq_decoupledRisk`,
  `Papers.arxiv_2602_06730.lagrangianDroObj_sqDistCost_eq_decoupledRisk`,
  `Papers.arxiv_2602_06730.isMinOn_lagrangianDroObj_iff_isRobustPerformativeOptimum`,
  `Papers.arxiv_2602_06730.isMinOn_lagrangianDroObj_sqDistCost_iff_isRobustPerformativeOptimum`,
  `Papers.arxiv_2602_06730.counterexample_lemma_dro_asymmetric_cost`.
- **Scaled Kantorovich–Rubinstein duality**:
  `Papers.arxiv_2602_06730.nonempty_lipschitz_integral_sub`,
  `Papers.arxiv_2602_06730.wassersteinEDist_one_ne_top_of_compactSpace`,
  `Papers.arxiv_2602_06730.bddAbove_lipschitz_integral_sub_of_compactSpace`,
  `Papers.arxiv_2602_06730.toReal_wassersteinEDist_one_eq_inv_mul_sSup_of_compactSpace`,
  `Papers.arxiv_2602_06730.bddAbove_lipschitz_integral_sub`,
  `Papers.arxiv_2602_06730.toReal_wassersteinEDist_one_eq_inv_mul_sSup`,
  `Papers.arxiv_2602_06730.bddAbove_lipschitz_integral_sub_of_supported`,
  `Papers.arxiv_2602_06730.toReal_wassersteinEDist_one_eq_inv_mul_sSup_of_supported`.

## Source correspondence

Anchored to `{2prelim,3algorithm}.tex`:

- `2prelim.tex` (`\label{eq:amb set}`,
  line 121): `exists_primalDroStable_not_optimal_and_optimal_not_stable`,
  `bddAbove_primalDroRisk_set`, and (bridging `\label{eq:primal DRO}` with `\label{eq:Lagrangian}`
  in `3algorithm.tex`) `primalDroRisk_le_add_lagrangianDroObj_of_nonempty`,
  `primalDroRisk_le_add_lagrangianDroObj`, `primalDroRisk_sqDistCost_le_add_lagrangianDroObj`.
- `3algorithm.tex`:
  `realTransportCost_nonneg`, `transportCost_ofReal_ne_top`,
  `ofReal_realTransportCost_eq_transportCost`, `realTransportCost_eq_toReal_transportCost`,
  `wassersteinEDist_two_ne_top_of_mem_supportedProbMeasures`,
  `realTransportCost_sqDistCost_eq_sq_wassersteinEDist_two`, `bddAbove_lagrangianDroObj_set`,
  `primalDroRisk_le_add_lagrangianDroObj_of_nonempty`, `primalDroRisk_le_add_lagrangianDroObj`,
  `primalDroRisk_sqDistCost_le_add_lagrangianDroObj`.
- `3algorithm.tex`:
  `lagrangianDroObj_eq_integral_sup_flipped_of_measurableSet`,
  `lagrangianDroObj_eq_integral_sup_flipped`,
  `lagrangianDroObj_eq_decoupledRisk_of_measurableSet`, `lagrangianDroObj_eq_decoupledRisk`,
  `lagrangianDroObj_sqDistCost_eq_decoupledRisk`,
  `isMinOn_lagrangianDroObj_iff_isRobustPerformativeOptimum`,
  `isMinOn_lagrangianDroObj_sqDistCost_iff_isRobustPerformativeOptimum`, and the asymmetric-cost
  counterexample `counterexample_lemma_dro_asymmetric_cost`.
- `3algorithm.tex`:
  `nonempty_lipschitz_integral_sub`, `wassersteinEDist_one_ne_top_of_compactSpace`,
  `bddAbove_lipschitz_integral_sub_of_compactSpace`,
  `toReal_wassersteinEDist_one_eq_inv_mul_sSup_of_compactSpace`,
  `bddAbove_lipschitz_integral_sub`, `toReal_wassersteinEDist_one_eq_inv_mul_sSup`,
  `bddAbove_lipschitz_integral_sub_of_supported`,
  `toReal_wassersteinEDist_one_eq_inv_mul_sSup_of_supported`.
-/

public section

namespace Papers.arxiv_2602_06730

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Non-coincidence of primal DRO stability and optimality -/

section PrimalDroNonCoincidence

private lemma integral_eq_of_mem_ambiguityBall_sqDistCost_zero_dirac {F : Type*}
    [NormedAddCommGroup F] [MeasurableSpace F] [OpensMeasurableSpace F] [T2Space F]
    [MeasurableEq F]
    {Ξ : Set F} {x : F} {P : Measure F} (hΞ : IsCompact Ξ)
    (hx : Measure.dirac x ∈ supportedProbMeasures Ξ)
    (hP : P ∈ ambiguityBall Ξ sqDistCost 0 (Measure.dirac x)) (g : F → ℝ) :
    ∫ ξ, g ξ ∂P = g x := by
  obtain ⟨hP_supp, hW⟩ := mem_ambiguityBall_iff.mp hP
  have hprobP : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_supportedProbMeasures hP_supp
  have hcost_cont : Continuous (fun ξ : F ↦ sqDistCost ξ x) :=
    continuous_sqDistCost.comp (continuous_id.prodMk continuous_const)
  have hcost_int : Integrable (fun ξ : F ↦ sqDistCost ξ x) P :=
    integrable_of_continuousOn_of_mem_supportedProbMeasures hΞ hcost_cont.continuousOn hP_supp
  have hae_dirac : ∀ᵐ y ∂(Measure.dirac x), y = x := by
    rw [ae_iff]
    have hset : {y : F | ¬ y = x} = ({x} : Set F)ᶜ := by
      ext y
      simp
    rw [hset, Measure.dirac_apply' x (measurableSet_singleton x).compl]
    simp
  have hle_cost : ∫ ξ, sqDistCost ξ x ∂P ≤ realTransportCost sqDistCost P (Measure.dirac x) := by
    rw [le_realTransportCost_iff hΞ hP_supp hx continuous_sqDistCost.continuousOn]
    intro π hπ
    have hae_snd : ∀ᵐ z ∂π, z.2 = x :=
      hπ.measurePreserving_snd.quasiMeasurePreserving.ae hae_dirac
    have hcongr :
        (fun z : F × F ↦ sqDistCost z.1 z.2) =ᵐ[π] (fun z : F × F ↦ sqDistCost z.1 x) :=
      hae_snd.mono fun z hz ↦ by simp only [hz]
    rw [← hπ.integral_comp_fst hcost_int.aestronglyMeasurable, integral_congr_ae hcongr]
  have hint_eq : ∫ ξ, sqDistCost ξ x ∂P = 0 :=
    le_antisymm (hle_cost.trans hW) (integral_nonneg fun ξ ↦ sqDistCost_nonneg ξ x)
  have hae_sq : (fun ξ ↦ sqDistCost ξ x) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all P fun ξ ↦ sqDistCost_nonneg ξ x)
      hcost_int).mp hint_eq
  have hae_eq : ∀ᵐ ξ ∂P, ξ = x := hae_sq.mono fun ξ hξ ↦ by
    dsimp only [Pi.zero_apply] at hξ
    rwa [sqDistCost_apply, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hξ
  have hg : g =ᵐ[P] fun _ ↦ g x := hae_eq.mono fun ξ hξ ↦ by simp only [hξ]
  calc
    ∫ ξ, g ξ ∂P = ∫ _, g x ∂P := integral_congr_ae hg
    _ = g x := by rw [integral_const, probReal_univ, one_smul]

private lemma sSup_ambiguityBall_sqDistCost_zero_dirac {F : Type*}
    [NormedAddCommGroup F] [MeasurableSpace F] [OpensMeasurableSpace F] [T2Space F]
    [MeasurableEq F]
    {Ξ : Set F} {x : F} (hΞ : IsCompact Ξ)
    (hx : Measure.dirac x ∈ supportedProbMeasures Ξ) (g : F → ℝ) :
    sSup ((fun P : Measure F ↦ ∫ ξ, g ξ ∂P) ''
      ambiguityBall Ξ sqDistCost 0 (Measure.dirac x)) = g x := by
  have hmem_ball : Measure.dirac x ∈ ambiguityBall Ξ sqDistCost 0 (Measure.dirac x) :=
    center_mem_ambiguityBall hx (fun ξ _ ζ _ ↦ sqDistCost_nonneg ξ ζ)
      (fun ξ _ ↦ sqDistCost_self ξ) le_rfl
  refine IsGreatest.csSup_eq ⟨⟨Measure.dirac x, hmem_ball,
    integral_eq_of_mem_ambiguityBall_sqDistCost_zero_dirac hΞ hx hmem_ball g⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact (integral_eq_of_mem_ambiguityBall_sqDistCost_zero_dirac hΞ hx hP g).le

/-- **Non-coincidence of primal DRO performative stability and optimality**: there exist nonempty
compact convex sets `Θ, Ξ ⊆ ℝ`, nonnegative radius `ρ`, empirical distribution map `P_hat`
supported on `Ξ`, and smooth loss `l : ℝ → ℝ → ℝ` together with points `θ_ps, θ_po ∈ Θ` such
that `θ_ps` is primal DRO performatively stable (`IsPrimalDroStable`) but not primal DRO
performatively optimal (`IsPrimalDroOptimal`), and `θ_po` is primal DRO performatively optimal
but not primal DRO performatively stable. -/
theorem exists_primalDroStable_not_optimal_and_optimal_not_stable :
    ∃ (Θ Ξ : Set ℝ) (ρ : ℝ → ℝ) (P_hat : ℝ → Measure ℝ) (l : ℝ → ℝ → ℝ) (θ_ps θ_po : ℝ),
      Θ.Nonempty ∧ IsCompact Θ ∧ Convex ℝ Θ ∧
      Ξ.Nonempty ∧ IsCompact Ξ ∧ Convex ℝ Ξ ∧
      (∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ) ∧
      (∀ θ ∈ Θ, 0 ≤ ρ θ) ∧
      ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ l p.1 p.2) ∧
      IsPrimalDroStable Θ Ξ sqDistCost ρ P_hat l θ_ps ∧
      ¬ IsPrimalDroOptimal Θ Ξ sqDistCost ρ P_hat l θ_ps ∧
      IsPrimalDroOptimal Θ Ξ sqDistCost ρ P_hat l θ_po ∧
      ¬ IsPrimalDroStable Θ Ξ sqDistCost ρ P_hat l θ_po := by
  let Θ : Set ℝ := Set.Icc (-1 : ℝ) 3
  let Ξ : Set ℝ := Set.Icc (-1 : ℝ) 4
  let ρ : ℝ → ℝ := fun _ ↦ 0
  let P_hat : ℝ → Measure ℝ := fun θ ↦ Measure.dirac θ
  let l : ℝ → ℝ → ℝ := fun θ ξ ↦ (θ - (1 / 2 : ℝ) * ξ - 1) ^ 2 + 4 * ξ ^ 2
  have hΘ_ne : Θ.Nonempty := ⟨0, by norm_num [Θ]⟩
  have hΞ_ne : Ξ.Nonempty := ⟨0, by norm_num [Ξ]⟩
  have hΞ_comp : IsCompact Ξ := isCompact_Icc
  have hP_hat : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ := fun θ hθ ↦
    dirac_mem_supportedProbMeasures isClosed_Icc.measurableSet
      (Set.Icc_subset_Icc_right (by norm_num) hθ)
  have hsSup_eq : ∀ x ∈ Θ, ∀ g : ℝ → ℝ,
      sSup ((fun P : Measure ℝ ↦ ∫ ξ, g ξ ∂P) '' ambiguityBall Ξ sqDistCost (ρ x) (P_hat x)) =
        g x :=
    fun x hx g ↦ sSup_ambiguityBall_sqDistCost_zero_dirac hΞ_comp (hP_hat x hx) g
  have hprimal_eq : ∀ θ ∈ Θ, primalDroRisk Ξ sqDistCost ρ P_hat l θ = l θ θ := fun θ hθ ↦ by
    rw [primalDroRisk_def]
    exact hsSup_eq θ hθ (l θ)
  have hθ_ps_mem : (2 : ℝ) ∈ Θ := by norm_num [Θ]
  have hθ_po_mem : (2 / 17 : ℝ) ∈ Θ := by norm_num [Θ]
  have hθ_alt_mem : (18 / 17 : ℝ) ∈ Θ := by norm_num [Θ]
  refine ⟨Θ, Ξ, ρ, P_hat, l, 2, 2 / 17, hΘ_ne, isCompact_Icc, convex_Icc _ _,
    hΞ_ne, hΞ_comp, convex_Icc _ _, hP_hat, fun _ _ ↦ le_rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((contDiff_fst.sub (contDiff_const.mul contDiff_snd)).sub contDiff_const).pow 2).add
      (contDiff_const.mul (contDiff_snd.pow 2))
  · rw [isPrimalDroStable_iff]
    refine ⟨hθ_ps_mem, isMinOn_iff.mpr fun θ _ ↦ ?_⟩
    rw [hsSup_eq 2 hθ_ps_mem (l 2), hsSup_eq 2 hθ_ps_mem (l θ)]
    dsimp only [l]
    nlinarith [sq_nonneg (θ - 2)]
  · intro hopt
    rw [isPrimalDroOptimal_iff] at hopt
    have hle := isMinOn_iff.mp hopt.2 (2 / 17 : ℝ) hθ_po_mem
    rw [hprimal_eq 2 hθ_ps_mem, hprimal_eq (2 / 17) hθ_po_mem] at hle
    dsimp only [l] at hle
    norm_num at hle
  · rw [isPrimalDroOptimal_iff]
    refine ⟨hθ_po_mem, isMinOn_iff.mpr fun θ hθ ↦ ?_⟩
    rw [hprimal_eq (2 / 17) hθ_po_mem, hprimal_eq θ hθ]
    dsimp only [l]
    nlinarith [sq_nonneg ((17 : ℝ) * θ - 2)]
  · intro hstab
    rw [isPrimalDroStable_iff] at hstab
    have hle := isMinOn_iff.mp hstab.2 (18 / 17 : ℝ) hθ_alt_mem
    rw [hsSup_eq (2 / 17) hθ_po_mem (l (2 / 17)),
      hsSup_eq (2 / 17) hθ_po_mem (l (18 / 17))] at hle
    dsimp only [l] at hle
    norm_num at hle

end PrimalDroNonCoincidence

/-! ### Bridges between `realTransportCost`, `TauCeti.transportCost`, and `W_2` -/

section TransportCostBridge

private lemma integrable_of_continuousOn_compact_supported {X E : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E]
    {K : Set X} {μ : Measure X} {g : X → E}
    (hK : IsCompact K) (hg : ContinuousOn g K) (hμ : μ ∈ supportedProbMeasures K) :
    Integrable g μ := by
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_of_mem_supportedProbMeasures hμ
  have hcompl : μ Kᶜ = 0 := compl_measure_eq_zero_of_mem_supportedProbMeasures hμ
  let s : Set X := (toMeasurable μ Kᶜ)ᶜ
  have hs_meas : MeasurableSet s := (measurableSet_toMeasurable μ Kᶜ).compl
  have hs_sub : s ⊆ K := compl_subset_comm.mp (subset_toMeasurable μ Kᶜ)
  have hs_compl : μ sᶜ = 0 := by
    simp only [s, compl_compl, measure_toMeasurable, hcompl]
  have hint : IntegrableOn g s μ :=
    hg.integrableOn_of_subset_isCompact hK hs_meas hs_sub (measure_ne_top μ s)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hs_compl)] at hint

/-- When `Ξ` is compact and `c` is continuous and nonnegative on `Ξ ×ˢ Ξ`, the real transport cost
`realTransportCost c P Q` between any `P, Q ∈ supportedProbMeasures Ξ` is nonnegative. -/
theorem realTransportCost_nonneg {F : Type*} [TopologicalSpace F] [MeasurableSpace F]
    {Ξ : Set F} {c : F → F → ℝ} {P Q : Measure F}
    (hΞ : IsCompact Ξ) (hP : P ∈ supportedProbMeasures Ξ) (hQ : Q ∈ supportedProbMeasures Ξ)
    (hc : ContinuousOn (fun z : F × F ↦ c z.1 z.2) (Ξ ×ˢ Ξ))
    (hc_nonneg : ∀ ξ ∈ Ξ, ∀ ζ ∈ Ξ, 0 ≤ c ξ ζ) :
    0 ≤ realTransportCost c P Q := by
  rw [le_realTransportCost_iff hΞ hP hQ hc]
  intro π hπ
  exact integral_nonneg_of_ae <|
    (ae_mem_prod_of_isCoupling hP hQ hπ).mono fun z hz ↦ hc_nonneg z.1 hz.1 z.2 hz.2

/-- On a second-countable space with measurable open sets, the extended-real Kantorovich transport
cost of `ENNReal.ofReal (c z.1 z.2)` between `P, Q ∈ supportedProbMeasures Ξ` is finite when `Ξ`
is compact and `c` is continuous and nonnegative on `Ξ ×ˢ Ξ`. -/
theorem transportCost_ofReal_ne_top {F : Type*} [TopologicalSpace F] [MeasurableSpace F]
    [OpensMeasurableSpace F] [SecondCountableTopology F]
    {Ξ : Set F} {c : F → F → ℝ} {P Q : Measure F}
    (hΞ : IsCompact Ξ) (hP : P ∈ supportedProbMeasures Ξ) (hQ : Q ∈ supportedProbMeasures Ξ)
    (hc : ContinuousOn (fun z : F × F ↦ c z.1 z.2) (Ξ ×ˢ Ξ))
    (hc_nonneg : ∀ ξ ∈ Ξ, ∀ ζ ∈ Ξ, 0 ≤ c ξ ζ) :
    TauCeti.transportCost (fun z : F × F ↦ ENNReal.ofReal (c z.1 z.2)) P Q ≠ ⊤ := by
  have hprobP : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_supportedProbMeasures hP
  have hprobQ : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_supportedProbMeasures hQ
  have hπ₀ : TauCeti.IsCoupling (P.prod Q) P Q := TauCeti.isCoupling_prod P Q
  have hint : Integrable (fun z : F × F ↦ c z.1 z.2) (P.prod Q) :=
    integrable_of_continuousOn_compact_supported (hΞ.prod hΞ) hc
      (coupling_mem_supportedProbMeasures_prod hP hQ hπ₀)
  have hae : 0 ≤ᵐ[P.prod Q] fun z : F × F ↦ c z.1 z.2 :=
    (ae_mem_prod_of_isCoupling hP hQ hπ₀).mono fun z hz ↦ hc_nonneg z.1 hz.1 z.2 hz.2
  have hlint :
      ∫⁻ z, ENNReal.ofReal (c z.1 z.2) ∂(P.prod Q) =
        ENNReal.ofReal (∫ z, c z.1 z.2 ∂(P.prod Q)) :=
    (ofReal_integral_eq_lintegral_ofReal hint hae).symm
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((TauCeti.transportCost_le_lintegral hπ₀ _).trans_eq hlint)

/-- Extended-real bridge between `realTransportCost` and `TauCeti.transportCost`: on a
second-countable space with measurable open sets, for `P, Q ∈ supportedProbMeasures Ξ` on compact
`Ξ` and `c` continuous and nonnegative on `Ξ ×ˢ Ξ`, `ENNReal.ofReal (realTransportCost c P Q)`
coincides with `TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z.1 z.2)) P Q`. -/
theorem ofReal_realTransportCost_eq_transportCost {F : Type*} [TopologicalSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]
    {Ξ : Set F} {c : F → F → ℝ} {P Q : Measure F}
    (hΞ : IsCompact Ξ) (hP : P ∈ supportedProbMeasures Ξ) (hQ : Q ∈ supportedProbMeasures Ξ)
    (hc : ContinuousOn (fun z : F × F ↦ c z.1 z.2) (Ξ ×ˢ Ξ))
    (hc_nonneg : ∀ ξ ∈ Ξ, ∀ ζ ∈ Ξ, 0 ≤ c ξ ζ) :
    ENNReal.ofReal (realTransportCost c P Q) =
      TauCeti.transportCost (fun z : F × F ↦ ENNReal.ofReal (c z.1 z.2)) P Q := by
  have hkey : ∀ π : Measure (F × F), TauCeti.IsCoupling π P Q →
      ∫⁻ z, ENNReal.ofReal (c z.1 z.2) ∂π = ENNReal.ofReal (∫ z, c z.1 z.2 ∂π) := by
    intro π hπ
    have hint : Integrable (fun z : F × F ↦ c z.1 z.2) π :=
      integrable_of_continuousOn_compact_supported (hΞ.prod hΞ) hc
        (coupling_mem_supportedProbMeasures_prod hP hQ hπ)
    have hae : 0 ≤ᵐ[π] fun z : F × F ↦ c z.1 z.2 :=
      (ae_mem_prod_of_isCoupling hP hQ hπ).mono fun z hz ↦ hc_nonneg z.1 hz.1 z.2 hz.2
    exact (ofReal_integral_eq_lintegral_ofReal hint hae).symm
  refine le_antisymm ?_ ?_
  · refine TauCeti.le_transportCost fun π hπ ↦ ?_
    rw [hkey π hπ]
    exact ENNReal.ofReal_le_ofReal (realTransportCost_le_integral_of_isCoupling hΞ hP hQ hc hπ)
  · have hne_top := transportCost_ofReal_ne_top hΞ hP hQ hc hc_nonneg
    rw [← ENNReal.ofReal_toReal hne_top]
    refine ENNReal.ofReal_le_ofReal ((le_realTransportCost_iff hΞ hP hQ hc).mpr fun π hπ ↦ ?_)
    have hle := (TauCeti.transportCost_le_lintegral hπ
      (fun z : F × F ↦ ENNReal.ofReal (c z.1 z.2))).trans_eq (hkey π hπ)
    have hint_nn : 0 ≤ ∫ z, c z.1 z.2 ∂π :=
      integral_nonneg_of_ae <|
        (ae_mem_prod_of_isCoupling hP hQ hπ).mono fun z hz ↦ hc_nonneg z.1 hz.1 z.2 hz.2
    exact ENNReal.toReal_le_of_le_ofReal hint_nn hle

/-- Real-valued bridge between `realTransportCost` and `TauCeti.transportCost`: on a
second-countable space with measurable open sets, for `P, Q ∈ supportedProbMeasures Ξ` on compact
`Ξ` and `c` continuous and nonnegative on `Ξ ×ˢ Ξ`, `realTransportCost c P Q` equals the real part
of `TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z.1 z.2)) P Q`. -/
theorem realTransportCost_eq_toReal_transportCost {F : Type*} [TopologicalSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]
    {Ξ : Set F} {c : F → F → ℝ} {P Q : Measure F}
    (hΞ : IsCompact Ξ) (hP : P ∈ supportedProbMeasures Ξ) (hQ : Q ∈ supportedProbMeasures Ξ)
    (hc : ContinuousOn (fun z : F × F ↦ c z.1 z.2) (Ξ ×ˢ Ξ))
    (hc_nonneg : ∀ ξ ∈ Ξ, ∀ ζ ∈ Ξ, 0 ≤ c ξ ζ) :
    realTransportCost c P Q =
      (TauCeti.transportCost (fun z : F × F ↦ ENNReal.ofReal (c z.1 z.2)) P Q).toReal := by
  rw [← ofReal_realTransportCost_eq_transportCost hΞ hP hQ hc hc_nonneg,
    ENNReal.toReal_ofReal (realTransportCost_nonneg hΞ hP hQ hc hc_nonneg)]

/-- On a second-countable pseudometric space with measurable open sets, any two measures
`P, Q ∈ supportedProbMeasures Ξ` on a bounded set `Ξ` lie at finite `2`-Wasserstein distance. -/
theorem wassersteinEDist_two_ne_top_of_mem_supportedProbMeasures {F : Type*}
    [PseudoMetricSpace F] [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]
    {Ξ : Set F} {P Q : Measure F} (hΞ : Bornology.IsBounded Ξ)
    (hP : P ∈ supportedProbMeasures Ξ) (hQ : Q ∈ supportedProbMeasures Ξ) :
    TauCeti.wassersteinEDist 2 P Q ≠ ⊤ := by
  obtain ⟨x₀, _⟩ := nonempty_of_mem_supportedProbMeasures hP
  have hprobP : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_supportedProbMeasures hP
  have hprobQ : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_supportedProbMeasures hQ
  have hmomP : TauCeti.HasFiniteMoment 2 P :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hΞ (ae_mem_of_mem_supportedProbMeasures hP)
  have hmomQ : TauCeti.HasFiniteMoment 2 Q :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hΞ (ae_mem_of_mem_supportedProbMeasures hQ)
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hmomP).mp hmomQ

/-- **Quadratic transport cost equals squared `2`-Wasserstein distance**: on a second-countable
seminormed additive group with measurable open sets, for `P, Q ∈ supportedProbMeasures Ξ` on a
compact set `Ξ`, `realTransportCost sqDistCost P Q = (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2`.
-/
theorem realTransportCost_sqDistCost_eq_sq_wassersteinEDist_two {F : Type*}
    [SeminormedAddCommGroup F] [MeasurableSpace F] [OpensMeasurableSpace F]
    [SecondCountableTopology F] {Ξ : Set F} {P Q : Measure F}
    (hΞ : IsCompact Ξ) (hP : P ∈ supportedProbMeasures Ξ) (hQ : Q ∈ supportedProbMeasures Ξ) :
    realTransportCost sqDistCost P Q = (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 := by
  rw [realTransportCost_eq_toReal_transportCost hΞ hP hQ continuous_sqDistCost.continuousOn
    (fun ξ _ ζ _ ↦ sqDistCost_nonneg ξ ζ)]
  have hcost : (fun z : F × F ↦ ENNReal.ofReal (sqDistCost z.1 z.2)) =
      (fun z : F × F ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal) := by
    funext z
    rw [sqDistCost_apply, edist_dist, dist_eq_norm, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat,
      ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hcost, ← TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat, Real.rpow_two]

end TransportCostBridge

/-! ### Primal-to-Lagrangian weak duality -/

section PrimalLagrangianWeakDuality

private lemma exists_upper_bound_integral_supportedProbMeasures {F : Type*}
    [TopologicalSpace F] [MeasurableSpace F] {Ξ : Set F} {g : F → ℝ}
    (hΞ : IsCompact Ξ) (hg : ContinuousOn g Ξ) :
    ∃ M : ℝ, ∀ P ∈ supportedProbMeasures Ξ, ∫ ξ, g ξ ∂P ≤ M := by
  rcases Ξ.eq_empty_or_nonempty with rfl | hΞne
  · refine ⟨0, fun P hP ↦ ?_⟩
    exact False.elim (Set.not_nonempty_empty (nonempty_of_mem_supportedProbMeasures hP))
  · obtain ⟨ξ₀, _, hmax⟩ := hΞ.exists_isMaxOn hΞne hg
    refine ⟨max (g ξ₀) 0, fun P hP ↦ ?_⟩
    by_cases hint : Integrable g P
    · have hprob : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_supportedProbMeasures hP
      have hae : ∀ᵐ ξ ∂P, g ξ ≤ max (g ξ₀) 0 :=
        (ae_mem_of_mem_supportedProbMeasures hP).mono fun ξ hξ ↦
          (isMaxOn_iff.mp hmax ξ hξ).trans (le_max_left _ _)
      calc
        ∫ ξ, g ξ ∂P ≤ ∫ _, max (g ξ₀) 0 ∂P := integral_mono_ae hint (integrable_const _) hae
        _ = max (g ξ₀) 0 := by rw [integral_const, probReal_univ, one_smul]
    · rw [integral_undef hint]
      exact le_max_right _ _

/-- When `Ξ` is compact and `l θ` is continuous on `Ξ`, the set of expected losses
`(fun P ↦ ∫ ξ, l θ ξ ∂P) '' ambiguityBall Ξ c (ρ θ) (P_hat θ)` is bounded above. -/
theorem bddAbove_primalDroRisk_set {E F : Type*} [TopologicalSpace F] [MeasurableSpace F]
    {Ξ : Set F} {c : F → F → ℝ} {ρ : E → ℝ} {P_hat : E → Measure F} {l : E → F → ℝ} {θ : E}
    (hΞ : IsCompact Ξ) (hl : ContinuousOn (l θ) Ξ) :
    BddAbove ((fun P : Measure F ↦ ∫ ξ, l θ ξ ∂P) '' ambiguityBall Ξ c (ρ θ) (P_hat θ)) := by
  obtain ⟨M, hM⟩ := exists_upper_bound_integral_supportedProbMeasures hΞ hl
  refine ⟨M, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact hM P (mem_ambiguityBall_iff.mp hP).1

/-- When `Ξ` is compact, `P_hat θ ∈ supportedProbMeasures Ξ`, `l θ` is continuous on `Ξ`, `c` is
continuous on `Ξ ×ˢ Ξ`, and `0 ≤ lam θ`, the set of Lagrangian objective values over
`supportedProbMeasures Ξ` is bounded above. -/
theorem bddAbove_lagrangianDroObj_set {E F : Type*} [TopologicalSpace F] [MeasurableSpace F]
    {Ξ : Set F} {c : F → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F} {l : E → F → ℝ} {θ : E}
    (hΞ : IsCompact Ξ) (hP_hat : P_hat θ ∈ supportedProbMeasures Ξ)
    (hl : ContinuousOn (l θ) Ξ) (hc : ContinuousOn (fun z : F × F ↦ c z.1 z.2) (Ξ ×ˢ Ξ))
    (hlam : 0 ≤ lam θ) :
    BddAbove ((fun P : Measure F ↦ (∫ ξ, l θ ξ ∂P) - lam θ * realTransportCost c P (P_hat θ)) ''
      supportedProbMeasures Ξ) := by
  obtain ⟨M, hM⟩ := exists_upper_bound_integral_supportedProbMeasures hΞ hl
  obtain ⟨ξ₀, hξ₀⟩ := nonempty_of_mem_supportedProbMeasures hP_hat
  obtain ⟨z₀, _, hmin⟩ := (hΞ.prod hΞ).exists_isMinOn ⟨(ξ₀, ξ₀), hξ₀, hξ₀⟩ hc
  let m : ℝ := min (c z₀.1 z₀.2) 0
  refine ⟨M - lam θ * m, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  have hm_le : m ≤ realTransportCost c P (P_hat θ) := by
    rw [le_realTransportCost_iff hΞ hP hP_hat hc]
    intro π hπ
    by_cases hint : Integrable (fun z : F × F ↦ c z.1 z.2) π
    · have hprobπ : IsProbabilityMeasure π := (coupling_compl_prod_eq_zero hP hP_hat hπ).1
      have hae : ∀ᵐ z ∂π, m ≤ c z.1 z.2 :=
        (ae_mem_prod_of_isCoupling hP hP_hat hπ).mono fun z hz ↦
          (min_le_left _ _).trans (isMinOn_iff.mp hmin z hz)
      calc
        m = ∫ _, m ∂π := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ z, c z.1 z.2 ∂π := integral_mono_ae (integrable_const _) hint hae
    · rw [integral_undef hint]
      exact min_le_right _ _
  have hmul : lam θ * m ≤ lam θ * realTransportCost c P (P_hat θ) :=
    mul_le_mul_of_nonneg_left hm_le hlam
  linarith [hM P hP]

/-- **Primal-to-Lagrangian weak duality** under explicit nonemptiness of the ambiguity ball: when
`Ξ` is compact, `P_hat θ ∈ supportedProbMeasures Ξ`, `l θ` is continuous on `Ξ`, `c` is continuous
on `Ξ ×ˢ Ξ`, `0 ≤ lam θ`, and `ambiguityBall Ξ c (ρ θ) (P_hat θ)` is nonempty,
`primalDroRisk Ξ c ρ P_hat l θ ≤ lam θ * ρ θ + lagrangianDroObj Ξ c lam P_hat l θ`. -/
theorem primalDroRisk_le_add_lagrangianDroObj_of_nonempty {E F : Type*} [TopologicalSpace F]
    [MeasurableSpace F] {Ξ : Set F} {c : F → F → ℝ} {ρ lam : E → ℝ} {P_hat : E → Measure F}
    {l : E → F → ℝ} {θ : E}
    (hΞ : IsCompact Ξ) (hP_hat : P_hat θ ∈ supportedProbMeasures Ξ)
    (hl : ContinuousOn (l θ) Ξ) (hc : ContinuousOn (fun z : F × F ↦ c z.1 z.2) (Ξ ×ˢ Ξ))
    (hlam : 0 ≤ lam θ) (hne : (ambiguityBall Ξ c (ρ θ) (P_hat θ)).Nonempty) :
    primalDroRisk Ξ c ρ P_hat l θ ≤ lam θ * ρ θ + lagrangianDroObj Ξ c lam P_hat l θ := by
  rw [primalDroRisk_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨P, hPball, rfl⟩
  obtain ⟨hP, hW⟩ := mem_ambiguityBall_iff.mp hPball
  have hle_sup :
      (∫ ξ, l θ ξ ∂P) - lam θ * realTransportCost c P (P_hat θ) ≤
        lagrangianDroObj Ξ c lam P_hat l θ := by
    rw [lagrangianDroObj_def]
    exact le_csSup (bddAbove_lagrangianDroObj_set hΞ hP_hat hl hc hlam) ⟨P, hP, rfl⟩
  have hmul : lam θ * realTransportCost c P (P_hat θ) ≤ lam θ * ρ θ :=
    mul_le_mul_of_nonneg_left hW hlam
  linarith

/-- **Primal-to-Lagrangian weak duality**: for `0 ≤ lam θ` and `0 ≤ ρ θ`, when `Ξ` is compact,
`P_hat θ ∈ supportedProbMeasures Ξ`, `l θ` is continuous on `Ξ`, and `c` is continuous,
nonnegative, and vanishes on the diagonal of `Ξ` on a space with measurable diagonal,
`primalDroRisk Ξ c ρ P_hat l θ ≤ lam θ * ρ θ + lagrangianDroObj Ξ c lam P_hat l θ`. -/
theorem primalDroRisk_le_add_lagrangianDroObj {E F : Type*} [TopologicalSpace F]
    [MeasurableSpace F] [MeasurableEq F]
    {Ξ : Set F} {c : F → F → ℝ} {ρ lam : E → ℝ} {P_hat : E → Measure F} {l : E → F → ℝ} {θ : E}
    (hΞ : IsCompact Ξ) (hP_hat : P_hat θ ∈ supportedProbMeasures Ξ)
    (hl : ContinuousOn (l θ) Ξ) (hc : ContinuousOn (fun z : F × F ↦ c z.1 z.2) (Ξ ×ˢ Ξ))
    (hc_nonneg : ∀ ξ ∈ Ξ, ∀ ζ ∈ Ξ, 0 ≤ c ξ ζ) (hc_diag : ∀ ξ ∈ Ξ, c ξ ξ = 0)
    (hlam : 0 ≤ lam θ) (hρ : 0 ≤ ρ θ) :
    primalDroRisk Ξ c ρ P_hat l θ ≤ lam θ * ρ θ + lagrangianDroObj Ξ c lam P_hat l θ :=
  primalDroRisk_le_add_lagrangianDroObj_of_nonempty hΞ hP_hat hl hc hlam
    ⟨P_hat θ, center_mem_ambiguityBall hP_hat hc_nonneg hc_diag hρ⟩

/-- Specialization of `primalDroRisk_le_add_lagrangianDroObj` to the quadratic transport cost
`sqDistCost`. -/
theorem primalDroRisk_sqDistCost_le_add_lagrangianDroObj {E F : Type*}
    [SeminormedAddCommGroup F] [MeasurableSpace F] [MeasurableEq F]
    {Ξ : Set F} {ρ lam : E → ℝ} {P_hat : E → Measure F} {l : E → F → ℝ} {θ : E}
    (hΞ : IsCompact Ξ) (hP_hat : P_hat θ ∈ supportedProbMeasures Ξ)
    (hl : ContinuousOn (l θ) Ξ) (hlam : 0 ≤ lam θ) (hρ : 0 ≤ ρ θ) :
    primalDroRisk Ξ sqDistCost ρ P_hat l θ ≤
      lam θ * ρ θ + lagrangianDroObj Ξ sqDistCost lam P_hat l θ :=
  primalDroRisk_le_add_lagrangianDroObj hΞ hP_hat hl continuous_sqDistCost.continuousOn
    (fun ξ _ ζ _ ↦ sqDistCost_nonneg ξ ζ) (fun ξ _ ↦ sqDistCost_self ξ) hlam hρ

end PrimalLagrangianWeakDuality

/-! ### Wasserstein Lagrangian strong duality -/

section LagrangianStrongDuality

private lemma continuousOn_sSup_of_continuousOn_compact {F : Type*} [PseudoMetricSpace F]
    {Ξ : Set F} {ψ : F × F → ℝ} (hΞne : Ξ.Nonempty) (hΞ : IsCompact Ξ)
    (hψ : ContinuousOn ψ (Ξ ×ˢ Ξ)) :
    ContinuousOn (fun ξ ↦ sSup ((fun ζ ↦ ψ (ζ, ξ)) '' Ξ)) Ξ := by
  have hunif := (hΞ.prod hΞ).uniformContinuousOn_of_continuous hψ
  rw [Metric.continuousOn_iff]
  intro ξ hξ ε hε
  obtain ⟨r, hr, hdist⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  refine ⟨r, hr, fun ξ' hξ' hξξ' ↦ ?_⟩
  have hslice (x : F) (hx : x ∈ Ξ) : BddAbove ((fun ζ ↦ ψ (ζ, x)) '' Ξ) := by
    have hcx : ContinuousOn (fun ζ ↦ ψ (ζ, x)) Ξ :=
      hψ.comp (continuous_id.prodMk continuous_const).continuousOn (fun ζ hζ ↦ ⟨hζ, hx⟩)
    exact (hΞ.image_of_continuousOn hcx).bddAbove
  have hpt : ∀ ζ ∈ Ξ, |ψ (ζ, ξ') - ψ (ζ, ξ)| ≤ ε / 2 := by
    intro ζ hζ
    have hd : dist (ζ, ξ') (ζ, ξ) < r := by
      simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hξξ'
    exact (Real.dist_eq (ψ (ζ, ξ')) (ψ (ζ, ξ)) ▸ hdist (ζ, ξ') ⟨hζ, hξ'⟩ (ζ, ξ) ⟨hζ, hξ⟩ hd).le
  have hle₁ : sSup ((fun ζ ↦ ψ (ζ, ξ')) '' Ξ) ≤ sSup ((fun ζ ↦ ψ (ζ, ξ)) '' Ξ) + ε / 2 := by
    refine csSup_le (hΞne.image _) ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    have h1 := (abs_le.mp (hpt ζ hζ)).2
    have h2 : ψ (ζ, ξ) ≤ sSup ((fun ζ ↦ ψ (ζ, ξ)) '' Ξ) :=
      le_csSup (hslice ξ hξ) ⟨ζ, hζ, rfl⟩
    linarith
  have hle₂ : sSup ((fun ζ ↦ ψ (ζ, ξ)) '' Ξ) ≤ sSup ((fun ζ ↦ ψ (ζ, ξ')) '' Ξ) + ε / 2 := by
    refine csSup_le (hΞne.image _) ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    have h1 := (abs_le.mp (hpt ζ hζ)).1
    have h2 : ψ (ζ, ξ') ≤ sSup ((fun ζ ↦ ψ (ζ, ξ')) '' Ξ) :=
      le_csSup (hslice ξ' hξ') ⟨ζ, hζ, rfl⟩
    linarith
  rw [Real.dist_eq]
  have habs : |sSup ((fun ζ ↦ ψ (ζ, ξ')) '' Ξ) - sSup ((fun ζ ↦ ψ (ζ, ξ)) '' Ξ)| ≤ ε / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma exists_measurable_selector_on_partition {F : Type*} [MeasurableSpace F]
    {Ξ : Set F} (hΞm : MeasurableSet Ξ) {n : ℕ} {A : Fin n → Set F}
    (hAm : ∀ i, MeasurableSet (A i)) (hAdisj : Pairwise (Disjoint on A))
    (hAunion : ⋃ i, A i = Ξ) {ξ₀ : F} (hξ₀ : ξ₀ ∈ Ξ)
    {ζ : Fin n → F} (hζ : ∀ i, ζ i ∈ Ξ) :
    ∃ T : F → F, Measurable T ∧ (∀ ξ, T ξ ∈ Ξ) ∧ ∀ i : Fin n, ∀ ξ ∈ A i, T ξ = ζ i := by
  classical
  let idx : F → Fin (n + 1) := fun ξ ↦
    if h : ∃ i : Fin n, ξ ∈ A i then h.choose.castSucc else Fin.last n
  have hidx_cast : ∀ i : Fin n, ∀ ξ, idx ξ = i.castSucc ↔ ξ ∈ A i := by
    intro i ξ
    constructor
    · intro h
      by_cases hex : ∃ k : Fin n, ξ ∈ A k
      · simp only [idx, hex, ↓reduceDIte, Fin.castSucc_inj] at h
        exact h ▸ hex.choose_spec
      · simp only [idx, hex, ↓reduceDIte] at h
        exact False.elim (Fin.castSucc_ne_last i h.symm)
    · intro hξ
      have hex : ∃ k : Fin n, ξ ∈ A k := ⟨i, hξ⟩
      simp only [idx, hex, ↓reduceDIte, Fin.castSucc_inj]
      by_contra hne
      exact (Set.disjoint_left.mp (hAdisj hne) hex.choose_spec) hξ
  have hidx_last : ∀ ξ, idx ξ = Fin.last n ↔ ξ ∈ Ξᶜ := by
    intro ξ
    have hnot : (¬ ∃ k : Fin n, ξ ∈ A k) ↔ ξ ∈ Ξᶜ := by
      rw [← hAunion, Set.mem_compl_iff, Set.mem_iUnion]
    by_cases hex : ∃ k : Fin n, ξ ∈ A k
    · simp only [idx, hex, ↓reduceDIte, Fin.castSucc_ne_last, false_iff]
      exact fun hc ↦ (hnot.mpr hc) hex
    · simp only [idx, hex, ↓reduceDIte, true_iff]
      exact hnot.mp hex
  have hidx_meas : Measurable idx := by
    refine measurable_to_countable' fun o ↦ ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) o
    · have heq : idx ⁻¹' {Fin.last n} = Ξᶜ :=
        Set.ext fun ξ ↦ (Set.mem_preimage.trans Set.mem_singleton_iff).trans (hidx_last ξ)
      rw [heq]
      exact hΞm.compl
    · have heq : idx ⁻¹' {i.castSucc} = A i :=
        Set.ext fun ξ ↦ (Set.mem_preimage.trans Set.mem_singleton_iff).trans (hidx_cast i ξ)
      rw [heq]
      exact hAm i
  let val : Fin (n + 1) → F := Fin.lastCases ξ₀ ζ
  refine ⟨val ∘ idx, (measurable_of_countable val).comp hidx_meas, fun ξ ↦ ?_, fun i ξ hξ ↦ ?_⟩
  · dsimp only [Function.comp_apply]
    refine Fin.lastCases ?_ (fun j ↦ ?_) (idx ξ)
    · simpa only [val, Fin.lastCases_last] using hξ₀
    · simpa only [val, Fin.lastCases_castSucc] using hζ j
  · simp only [Function.comp_apply, val, (hidx_cast i ξ).mpr hξ, Fin.lastCases_castSucc]

/-- **Wasserstein Lagrangian strong duality (general cost on a compact measurable set)**: on a
second-countable pseudometric space with measurable open sets, if `Ξ` is compact and measurable,
`P_hat θ ∈ supportedProbMeasures Ξ`, `0 ≤ lam θ`, `l θ` is continuous on `Ξ`, and `c` is continuous
on `Ξ ×ˢ Ξ`, then `lagrangianDroObj Ξ c lam P_hat l θ` equals the expected pointwise worst-case
penalized loss `∫ ξ, sSup ((fun ζ ↦ l θ ζ - lam θ * c ζ ξ) '' Ξ) ∂(P_hat θ)`. -/
theorem lagrangianDroObj_eq_integral_sup_flipped_of_measurableSet {E F : Type*}
    [PseudoMetricSpace F] [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]
    {Ξ : Set F} {c : F → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F} {l : E → F → ℝ} {θ : E}
    (hΞ : IsCompact Ξ) (hΞm : MeasurableSet Ξ) (hP_hat : P_hat θ ∈ supportedProbMeasures Ξ)
    (hlam : 0 ≤ lam θ) (hl : ContinuousOn (l θ) Ξ)
    (hc : ContinuousOn (fun z : F × F ↦ c z.1 z.2) (Ξ ×ˢ Ξ)) :
    lagrangianDroObj Ξ c lam P_hat l θ =
      ∫ ξ, sSup ((fun ζ ↦ l θ ζ - lam θ * c ζ ξ) '' Ξ) ∂(P_hat θ) := by
  have hΞne : Ξ.Nonempty := nonempty_of_mem_supportedProbMeasures hP_hat
  have hprob_hat : IsProbabilityMeasure (P_hat θ) :=
    isProbabilityMeasure_of_mem_supportedProbMeasures hP_hat
  let ψ : F × F → ℝ := fun z ↦ l θ z.1 - lam θ * c z.1 z.2
  let g : F → ℝ := fun ξ ↦ sSup ((fun ζ ↦ ψ (ζ, ξ)) '' Ξ)
  have hψ_cont : ContinuousOn ψ (Ξ ×ˢ Ξ) :=
    (hl.comp continuousOn_fst (fun _ hz ↦ (Set.mem_prod.mp hz).1)).sub
      (continuousOn_const.mul hc)
  have hψ_slice (ξ : F) (hξ : ξ ∈ Ξ) : ContinuousOn (fun ζ ↦ ψ (ζ, ξ)) Ξ :=
    hψ_cont.comp (continuous_id.prodMk continuous_const).continuousOn (fun ζ hζ ↦ ⟨hζ, hξ⟩)
  have hg_bdd (ξ : F) (hξ : ξ ∈ Ξ) : BddAbove ((fun ζ ↦ ψ (ζ, ξ)) '' Ξ) :=
    (hΞ.image_of_continuousOn (hψ_slice ξ hξ)).bddAbove
  have hg_cont : ContinuousOn g Ξ := continuousOn_sSup_of_continuousOn_compact hΞne hΞ hψ_cont
  have hg_int : Integrable g (P_hat θ) :=
    integrable_of_continuousOn_of_mem_supportedProbMeasures' hΞ hΞm hg_cont hP_hat
  have hcoup_eq : ∀ {P : Measure F} {π : Measure (F × F)},
      P ∈ supportedProbMeasures Ξ → TauCeti.IsCoupling π P (P_hat θ) →
      (∫ ζ, l θ ζ ∂P) - lam θ * (∫ z, c z.1 z.2 ∂π) = ∫ z, ψ z ∂π := by
    intro P π hP hπ
    have hl_int : Integrable (l θ) P :=
      integrable_of_continuousOn_of_mem_supportedProbMeasures' hΞ hΞm hl hP
    have hc_int : Integrable (fun z : F × F ↦ c z.1 z.2) π :=
      integrable_of_continuousOn_of_mem_supportedProbMeasures' (hΞ.prod hΞ) (hΞm.prod hΞm) hc
        (coupling_mem_supportedProbMeasures_prod hP hP_hat hπ)
    rw [← hπ.integral_comp_fst hl_int.aestronglyMeasurable, ← integral_const_mul,
      ← integral_sub (hπ.integrable_comp_fst hl_int) (hc_int.const_mul (lam θ))]
  refine le_antisymm ?_ ?_
  · rw [lagrangianDroObj_def]
    refine csSup_le ⟨_, P_hat θ, hP_hat, rfl⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    have hcoup_le : ∀ π : Measure (F × F), TauCeti.IsCoupling π P (P_hat θ) →
        (∫ ζ, l θ ζ ∂P) - lam θ * (∫ z, c z.1 z.2 ∂π) ≤ ∫ ξ, g ξ ∂(P_hat θ) := by
      intro π hπ
      have hψ_int : Integrable ψ π :=
        integrable_of_continuousOn_of_mem_supportedProbMeasures' (hΞ.prod hΞ) (hΞm.prod hΞm)
          hψ_cont (coupling_mem_supportedProbMeasures_prod hP hP_hat hπ)
      have hae : ∀ᵐ z ∂π, ψ z ≤ g z.2 :=
        (ae_mem_prod_of_isCoupling hP hP_hat hπ).mono fun z hz ↦
          le_csSup (hg_bdd z.2 hz.2) ⟨z.1, hz.1, rfl⟩
      rw [hcoup_eq hP hπ, ← hπ.integral_comp_snd hg_int.aestronglyMeasurable]
      exact integral_mono_ae hψ_int (hπ.integrable_comp_snd hg_int) hae
    rcases hlam.eq_or_lt with hlam0 | hlam_pos
    · have hprobP : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_supportedProbMeasures hP
      have h := hcoup_le (P.prod (P_hat θ)) (TauCeti.isCoupling_prod P (P_hat θ))
      dsimp only
      linarith [h, mul_eq_zero_of_left hlam0.symm (realTransportCost c P (P_hat θ)),
        mul_eq_zero_of_left hlam0.symm (∫ z, c z.1 z.2 ∂P.prod (P_hat θ))]
    · have hcost_lb :
          ((∫ ζ, l θ ζ ∂P) - ∫ ξ, g ξ ∂(P_hat θ)) / lam θ ≤ realTransportCost c P (P_hat θ) := by
        rw [le_realTransportCost_iff hΞ hP hP_hat hc]
        intro π hπ
        rw [div_le_iff₀ hlam_pos]
        linarith [hcoup_le π hπ]
      have hmul := (div_le_iff₀ hlam_pos).mp hcost_lb
      linarith
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have ⟨ξ₀, hξ₀⟩ := hΞne
    obtain ⟨r, hr, hunif⟩ := Metric.uniformContinuousOn_iff.mp
      ((hΞ.prod hΞ).uniformContinuousOn_of_continuous hψ_cont) (δ / 2) (half_pos hδ)
    obtain ⟨n, x, A, hxΞ, hAm, hAsub, hAdisj, hAunion⟩ :=
      hΞ.totallyBounded.exists_measurable_partition_ball hΞm hr
    have hex_max : ∀ i : Fin n, ∃ z ∈ Ξ, IsMaxOn (fun ζ ↦ ψ (ζ, x i)) Ξ z :=
      fun i ↦ hΞ.exists_isMaxOn hΞne (hψ_slice (x i) (hxΞ i))
    choose ζ hζΞ hζmax using hex_max
    obtain ⟨T, hT_meas, hT_mem, hT_cell⟩ :=
      exists_measurable_selector_on_partition hΞm hAm hAdisj hAunion hξ₀ hζΞ
    let P_δ : Measure F := (P_hat θ).map T
    let π_δ : Measure (F × F) := (P_hat θ).map (fun ξ ↦ (T ξ, ξ))
    have hP_δ : P_δ ∈ supportedProbMeasures Ξ :=
      map_mem_supportedProbMeasures hΞm hT_meas (fun ξ _ ↦ hT_mem ξ) hP_hat
    have hπ_δ : TauCeti.IsCoupling π_δ P_δ (P_hat θ) :=
      TauCeti.isCoupling_map_prodMk_of_aemeasurable hT_meas.aemeasurable aemeasurable_id
        rfl Measure.map_id
    have hψ_π_int : Integrable ψ π_δ :=
      integrable_of_continuousOn_of_mem_supportedProbMeasures' (hΞ.prod hΞ) (hΞm.prod hΞm)
        hψ_cont (coupling_mem_supportedProbMeasures_prod hP_δ hP_hat hπ_δ)
    have hgraph_meas : Measurable (fun ξ : F ↦ (T ξ, ξ)) := hT_meas.prodMk measurable_id
    have hψT_int : Integrable (fun ξ ↦ ψ (T ξ, ξ)) (P_hat θ) :=
      (integrable_map_measure hψ_π_int.aestronglyMeasurable hgraph_meas.aemeasurable).mp hψ_π_int
    have hae_approx : ∀ᵐ ξ ∂(P_hat θ), g ξ - δ ≤ ψ (T ξ, ξ) := by
      filter_upwards [ae_mem_of_mem_supportedProbMeasures hP_hat] with ξ hξ
      obtain ⟨i, hξAi⟩ := Set.mem_iUnion.mp (hAunion.symm ▸ hξ)
      have hdist_xi : dist ξ (x i) < r := Metric.mem_ball.mp (hAsub i hξAi).2
      rw [hT_cell i ξ hξAi]
      have hg_le : g ξ ≤ ψ (ζ i, ξ) + δ := by
        refine csSup_le (hΞne.image _) ?_
        rintro _ ⟨z, hz, rfl⟩
        have hd₁ : dist (z, ξ) (z, x i) < r := by
          simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hdist_xi
        have hd₂ : dist (ζ i, x i) (ζ i, ξ) < r := by
          simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm (x i) ξ] using
            hdist_xi
        have h₁ : |ψ (z, ξ) - ψ (z, x i)| < δ / 2 :=
          Real.dist_eq (ψ (z, ξ)) (ψ (z, x i)) ▸ hunif (z, ξ) ⟨hz, hξ⟩ (z, x i) ⟨hz, hxΞ i⟩ hd₁
        have h₂ : ψ (z, x i) ≤ ψ (ζ i, x i) := isMaxOn_iff.mp (hζmax i) z hz
        have h₃ : |ψ (ζ i, x i) - ψ (ζ i, ξ)| < δ / 2 :=
          Real.dist_eq (ψ (ζ i, x i)) (ψ (ζ i, ξ)) ▸
            hunif (ζ i, x i) ⟨hζΞ i, hxΞ i⟩ (ζ i, ξ) ⟨hζΞ i, hξ⟩ hd₂
        linarith [(abs_lt.mp h₁).2, (abs_lt.mp h₃).2]
      linarith
    have hint_le : (∫ ξ, g ξ ∂(P_hat θ)) - δ ≤ ∫ ξ, ψ (T ξ, ξ) ∂(P_hat θ) := by
      have hsub_int : Integrable (fun ξ ↦ g ξ - δ) (P_hat θ) := hg_int.sub (integrable_const δ)
      have hmono := integral_mono_ae hsub_int hψT_int hae_approx
      rwa [integral_sub hg_int (integrable_const δ), integral_const, probReal_univ, one_smul]
        at hmono
    have hmap_eq : ∫ ξ, ψ (T ξ, ξ) ∂(P_hat θ) = ∫ z, ψ z ∂π_δ :=
      (integral_map hgraph_meas.aemeasurable hψ_π_int.aestronglyMeasurable).symm
    have hcost_le :
        realTransportCost c P_δ (P_hat θ) ≤ ∫ z, c z.1 z.2 ∂π_δ :=
      realTransportCost_le_integral_of_isCoupling hΞ hP_δ hP_hat hc hπ_δ
    have hobj_le :
        (∫ ζ, l θ ζ ∂P_δ) - lam θ * realTransportCost c P_δ (P_hat θ) ≤
          lagrangianDroObj Ξ c lam P_hat l θ := by
      rw [lagrangianDroObj_def]
      exact le_csSup (bddAbove_lagrangianDroObj_set hΞ hP_hat hl hc hlam) ⟨P_δ, hP_δ, rfl⟩
    have hpen_le :
        lam θ * realTransportCost c P_δ (P_hat θ) ≤ lam θ * (∫ z, c z.1 z.2 ∂π_δ) :=
      mul_le_mul_of_nonneg_left hcost_le hlam
    have hπ_val := hcoup_eq hP_δ hπ_δ
    linarith

/-- **Wasserstein Lagrangian strong duality (general cost on a compact metric set)**: on a
second-countable metric space with measurable open sets, if `Ξ` is compact,
`P_hat θ ∈ supportedProbMeasures Ξ`, `0 ≤ lam θ`, `l θ` is continuous on `Ξ`, and `c` is continuous
on `Ξ ×ˢ Ξ`, then `lagrangianDroObj Ξ c lam P_hat l θ` equals
`∫ ξ, sSup ((fun ζ ↦ l θ ζ - lam θ * c ζ ξ) '' Ξ) ∂(P_hat θ)`. -/
theorem lagrangianDroObj_eq_integral_sup_flipped {E F : Type*}
    [MetricSpace F] [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]
    {Ξ : Set F} {c : F → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F} {l : E → F → ℝ} {θ : E}
    (hΞ : IsCompact Ξ) (hP_hat : P_hat θ ∈ supportedProbMeasures Ξ)
    (hlam : 0 ≤ lam θ) (hl : ContinuousOn (l θ) Ξ)
    (hc : ContinuousOn (fun z : F × F ↦ c z.1 z.2) (Ξ ×ˢ Ξ)) :
    lagrangianDroObj Ξ c lam P_hat l θ =
      ∫ ξ, sSup ((fun ζ ↦ l θ ζ - lam θ * c ζ ξ) '' Ξ) ∂(P_hat θ) :=
  lagrangianDroObj_eq_integral_sup_flipped_of_measurableSet hΞ hΞ.isClosed.measurableSet
    hP_hat hlam hl hc

/-- **Wasserstein Lagrangian strong duality for symmetric costs (pseudometric version)**: on a
second-countable pseudometric space with measurable open sets, if `Ξ` is compact and measurable,
`P_hat θ ∈ supportedProbMeasures Ξ`, `0 ≤ lam θ`, `l θ` is continuous on `Ξ`, and `c` is continuous
and symmetric on `Ξ ×ˢ Ξ`, then `lagrangianDroObj Ξ c lam P_hat l θ` equals the diagonal decoupled
robust risk `decoupledRisk l lam c Ξ P_hat θ θ`. -/
theorem lagrangianDroObj_eq_decoupledRisk_of_measurableSet {E F : Type*}
    [PseudoMetricSpace F] [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]
    {Ξ : Set F} {c : F → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F} {l : E → F → ℝ} {θ : E}
    (hΞ : IsCompact Ξ) (hΞm : MeasurableSet Ξ) (hP_hat : P_hat θ ∈ supportedProbMeasures Ξ)
    (hlam : 0 ≤ lam θ) (hl : ContinuousOn (l θ) Ξ)
    (hc : ContinuousOn (fun z : F × F ↦ c z.1 z.2) (Ξ ×ˢ Ξ))
    (hc_symm : ∀ ξ ∈ Ξ, ∀ ζ ∈ Ξ, c ξ ζ = c ζ ξ) :
    lagrangianDroObj Ξ c lam P_hat l θ = decoupledRisk l lam c Ξ P_hat θ θ := by
  rw [lagrangianDroObj_eq_integral_sup_flipped_of_measurableSet hΞ hΞm hP_hat hlam hl hc,
    decoupledRisk_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_of_mem_supportedProbMeasures hP_hat] with ξ hξ
  rw [worstCaseSurrogate_def]
  congr 1
  refine Set.image_congr fun ζ hζ ↦ ?_
  rw [robustSurrogate_apply, hc_symm ζ hζ ξ hξ]

/-- **Wasserstein Lagrangian strong duality for symmetric costs**: on a second-countable metric
space with measurable open sets, if `Ξ` is compact, `P_hat θ ∈ supportedProbMeasures Ξ`,
`0 ≤ lam θ`, `l θ` is continuous on `Ξ`, and `c` is continuous and symmetric on `Ξ ×ˢ Ξ`, then
`lagrangianDroObj Ξ c lam P_hat l θ = decoupledRisk l lam c Ξ P_hat θ θ`. -/
theorem lagrangianDroObj_eq_decoupledRisk {E F : Type*}
    [MetricSpace F] [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]
    {Ξ : Set F} {c : F → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F} {l : E → F → ℝ} {θ : E}
    (hΞ : IsCompact Ξ) (hP_hat : P_hat θ ∈ supportedProbMeasures Ξ)
    (hlam : 0 ≤ lam θ) (hl : ContinuousOn (l θ) Ξ)
    (hc : ContinuousOn (fun z : F × F ↦ c z.1 z.2) (Ξ ×ˢ Ξ))
    (hc_symm : ∀ ξ ∈ Ξ, ∀ ζ ∈ Ξ, c ξ ζ = c ζ ξ) :
    lagrangianDroObj Ξ c lam P_hat l θ = decoupledRisk l lam c Ξ P_hat θ θ :=
  lagrangianDroObj_eq_decoupledRisk_of_measurableSet hΞ hΞ.isClosed.measurableSet
    hP_hat hlam hl hc hc_symm

/-- **Quadratic Wasserstein Lagrangian strong duality**: on a second-countable normed additive
group with measurable open sets, for compact `Ξ`, `P_hat θ ∈ supportedProbMeasures Ξ`, `0 ≤ lam θ`,
and `ContinuousOn (l θ) Ξ`, the Lagrangian objective with quadratic cost `sqDistCost` equals
`decoupledRisk l lam sqDistCost Ξ P_hat θ θ`. -/
theorem lagrangianDroObj_sqDistCost_eq_decoupledRisk {E F : Type*}
    [NormedAddCommGroup F] [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]
    {Ξ : Set F} {lam : E → ℝ} {P_hat : E → Measure F} {l : E → F → ℝ} {θ : E}
    (hΞ : IsCompact Ξ) (hP_hat : P_hat θ ∈ supportedProbMeasures Ξ)
    (hlam : 0 ≤ lam θ) (hl : ContinuousOn (l θ) Ξ) :
    lagrangianDroObj Ξ sqDistCost lam P_hat l θ = decoupledRisk l lam sqDistCost Ξ P_hat θ θ :=
  lagrangianDroObj_eq_decoupledRisk hΞ hP_hat hlam hl continuous_sqDistCost.continuousOn
    (fun ξ _ ζ _ ↦ sqDistCost_comm ξ ζ)

/-- Equivalence between minimizing the infinite-dimensional Lagrangian DRO objective over `Θ` and
`IsRobustPerformativeOptimum` for any continuous symmetric transport cost on a compact metric set
`Ξ`. -/
theorem isMinOn_lagrangianDroObj_iff_isRobustPerformativeOptimum {E F : Type*}
    [MetricSpace F] [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]
    {Θ : Set E} {Ξ : Set F} {c : F → F → ℝ} {lam : E → ℝ} {P_hat : E → Measure F}
    {l : E → F → ℝ} {θ_o : E}
    (hΞ : IsCompact Ξ) (hP_hat : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hlam : ∀ θ ∈ Θ, 0 ≤ lam θ) (hl : ∀ θ ∈ Θ, ContinuousOn (l θ) Ξ)
    (hc : ContinuousOn (fun z : F × F ↦ c z.1 z.2) (Ξ ×ˢ Ξ))
    (hc_symm : ∀ ξ ∈ Ξ, ∀ ζ ∈ Ξ, c ξ ζ = c ζ ξ) (hθ_o : θ_o ∈ Θ) :
    IsMinOn (lagrangianDroObj Ξ c lam P_hat l) Θ θ_o ↔
      IsRobustPerformativeOptimum Θ Ξ l lam c P_hat θ_o := by
  have heq : ∀ θ ∈ Θ, lagrangianDroObj Ξ c lam P_hat l θ = decoupledRisk l lam c Ξ P_hat θ θ :=
    fun θ hθ ↦ lagrangianDroObj_eq_decoupledRisk hΞ (hP_hat θ hθ) (hlam θ hθ) (hl θ hθ) hc hc_symm
  rw [isRobustPerformativeOptimum_iff]
  simp only [isMinOn_iff]
  refine ⟨fun h ↦ ⟨hθ_o, fun θ hθ ↦ ?_⟩, fun ⟨_, h⟩ θ hθ ↦ ?_⟩
  · rw [← heq θ_o hθ_o, ← heq θ hθ]
    exact h θ hθ
  · rw [heq θ_o hθ_o, heq θ hθ]
    exact h θ hθ

/-- Specialization of `isMinOn_lagrangianDroObj_iff_isRobustPerformativeOptimum` to the quadratic
transport cost `sqDistCost`. -/
theorem isMinOn_lagrangianDroObj_sqDistCost_iff_isRobustPerformativeOptimum {E F : Type*}
    [NormedAddCommGroup F] [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]
    {Θ : Set E} {Ξ : Set F} {lam : E → ℝ} {P_hat : E → Measure F} {l : E → F → ℝ} {θ_o : E}
    (hΞ : IsCompact Ξ) (hP_hat : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ)
    (hlam : ∀ θ ∈ Θ, 0 ≤ lam θ) (hl : ∀ θ ∈ Θ, ContinuousOn (l θ) Ξ) (hθ_o : θ_o ∈ Θ) :
    IsMinOn (lagrangianDroObj Ξ sqDistCost lam P_hat l) Θ θ_o ↔
      IsRobustPerformativeOptimum Θ Ξ l lam sqDistCost P_hat θ_o :=
  isMinOn_lagrangianDroObj_iff_isRobustPerformativeOptimum hΞ hP_hat hlam hl
    continuous_sqDistCost.continuousOn (fun ξ _ ζ _ ↦ sqDistCost_comm ξ ζ) hθ_o

/-- **Asymmetric-cost counterexample to transposed Lagrangian duality**: without cost symmetry
`c ξ ζ = c ζ ξ`, there exist nonempty compact convex sets `Θ, Ξ ⊆ ℝ`, a continuous nonnegative
transport cost `c` with `c z z = 0`, a nonnegative penalty `lam`, a distribution map `P_hat`
supported on `Ξ`, and a continuous loss `l` such that `lagrangianDroObj Ξ c lam P_hat l θ` differs
from the diagonal decoupled risk `decoupledRisk l lam c Ξ P_hat θ θ`, and their global minimizers
on `Θ` disagree (`IsMinOn (lagrangianDroObj ...)` vs. `IsRobustPerformativeOptimum`). -/
theorem counterexample_lemma_dro_asymmetric_cost :
    ∃ (Θ Ξ : Set ℝ) (c : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (P_hat : ℝ → Measure ℝ) (l : ℝ → ℝ → ℝ)
      (θ_lag θ_sur : ℝ),
      Θ.Nonempty ∧ IsCompact Θ ∧ Convex ℝ Θ ∧
      Ξ.Nonempty ∧ IsCompact Ξ ∧ Convex ℝ Ξ ∧
      (∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ) ∧
      (∀ θ ∈ Θ, 0 ≤ lam θ) ∧
      Continuous (fun p : ℝ × ℝ ↦ l p.1 p.2) ∧
      Continuous (fun z : ℝ × ℝ ↦ c z.1 z.2) ∧
      (∀ ξ ∈ Ξ, ∀ ζ ∈ Ξ, 0 ≤ c ξ ζ) ∧
      (∀ ξ ∈ Ξ, c ξ ξ = 0) ∧
      θ_lag ∈ Θ ∧ θ_sur ∈ Θ ∧
      lagrangianDroObj Ξ c lam P_hat l θ_lag ≠ decoupledRisk l lam c Ξ P_hat θ_lag θ_lag ∧
      IsMinOn (lagrangianDroObj Ξ c lam P_hat l) Θ θ_lag ∧
      ¬ IsRobustPerformativeOptimum Θ Ξ l lam c P_hat θ_lag ∧
      IsRobustPerformativeOptimum Θ Ξ l lam c P_hat θ_sur ∧
      ¬ IsMinOn (lagrangianDroObj Ξ c lam P_hat l) Θ θ_sur := by
  let Θ : Set ℝ := Set.Icc (0 : ℝ) 1
  let Ξ : Set ℝ := Set.Icc (0 : ℝ) 1
  let c : ℝ → ℝ → ℝ := fun ξ ζ ↦ |ξ - ζ| + (1 / 2 : ℝ) * (ξ - ζ)
  let lam : ℝ → ℝ := fun _ ↦ 1
  let P_hat : ℝ → Measure ℝ := fun _ ↦ Measure.dirac (0 : ℝ)
  let l : ℝ → ℝ → ℝ := fun θ ζ ↦ (1 - (1 / 2 : ℝ) * θ) * ζ + (1 / 4 : ℝ) * θ
  have h0_mem : (0 : ℝ) ∈ Ξ := by norm_num [Ξ]
  have h1_mem : (1 : ℝ) ∈ Ξ := by norm_num [Ξ]
  have hΞ_comp : IsCompact Ξ := isCompact_Icc
  have hP_hat : ∀ θ ∈ Θ, P_hat θ ∈ supportedProbMeasures Ξ := fun _ _ ↦
    dirac_mem_supportedProbMeasures isClosed_Icc.measurableSet h0_mem
  have hlam : ∀ θ ∈ Θ, 0 ≤ lam θ := fun _ _ ↦ by norm_num [lam]
  have hl_cont : Continuous (fun p : ℝ × ℝ ↦ l p.1 p.2) := by
    dsimp only [l]
    fun_prop
  have hc_cont : Continuous (fun z : ℝ × ℝ ↦ c z.1 z.2) := by
    dsimp only [c]
    fun_prop
  have hc_nonneg : ∀ ξ ∈ Ξ, ∀ ζ ∈ Ξ, 0 ≤ c ξ ζ := fun ξ _ ζ _ ↦ by
    dsimp only [c]
    linarith [neg_abs_le (ξ - ζ), abs_nonneg (ξ - ζ)]
  have hc_diag : ∀ ξ ∈ Ξ, c ξ ξ = 0 := fun ξ _ ↦ by norm_num [c]
  have hlag_eq : ∀ θ ∈ Θ, lagrangianDroObj Ξ c lam P_hat l θ = (1 / 4 : ℝ) * θ := by
    intro θ hθ
    rw [lagrangianDroObj_eq_integral_sup_flipped hΞ_comp (hP_hat θ hθ) (hlam θ hθ)
      (hl_cont.comp (continuous_const.prodMk continuous_id)).continuousOn hc_cont.continuousOn]
    simp only [P_hat, integral_dirac]
    have hne : ((fun ζ ↦ l θ ζ - lam θ * c ζ 0) '' Ξ).Nonempty :=
      ⟨l θ 0 - lam θ * c 0 0, 0, h0_mem, rfl⟩
    have hupper : ∀ y ∈ (fun ζ ↦ l θ ζ - lam θ * c ζ 0) '' Ξ, y ≤ (1 / 4 : ℝ) * θ := by
      rintro _ ⟨ζ, hζ, rfl⟩
      have hζ0 : 0 ≤ ζ := hζ.1
      have hθ0 : 0 ≤ θ := hθ.1
      have habs : |ζ - 0| = ζ := by rw [sub_zero, abs_of_nonneg hζ0]
      dsimp only [l, lam, c]
      rw [habs]
      nlinarith
    apply le_antisymm
    · exact csSup_le hne hupper
    · have hmem : (1 / 4 : ℝ) * θ ∈ (fun ζ ↦ l θ ζ - lam θ * c ζ 0) '' Ξ := by
        refine ⟨0, h0_mem, ?_⟩
        norm_num [l, lam, c]
      exact le_csSup ⟨(1 / 4 : ℝ) * θ, hupper⟩ hmem
  have hdec_eq : ∀ θ ∈ Θ, decoupledRisk l lam c Ξ P_hat θ θ = 1 / 2 - (1 / 4 : ℝ) * θ := by
    intro θ hθ
    rw [decoupledRisk_apply]
    simp only [P_hat, integral_dirac]
    rw [worstCaseSurrogate_def]
    have hne : (robustSurrogate l lam c θ 0 '' Ξ).Nonempty :=
      ⟨robustSurrogate l lam c θ 0 1, 1, h1_mem, rfl⟩
    have hupper : ∀ y ∈ robustSurrogate l lam c θ 0 '' Ξ, y ≤ 1 / 2 - (1 / 4 : ℝ) * θ := by
      rintro _ ⟨ζ, hζ, rfl⟩
      have hζ0 : 0 ≤ ζ := hζ.1
      have hζ1 : ζ ≤ 1 := hζ.2
      have hθ1 : θ ≤ 1 := hθ.2
      have habs : |(0 : ℝ) - ζ| = ζ := by rw [zero_sub, abs_neg, abs_of_nonneg hζ0]
      rw [robustSurrogate_apply]
      dsimp only [l, lam, c]
      rw [habs]
      nlinarith
    apply le_antisymm
    · exact csSup_le hne hupper
    · have hmem : 1 / 2 - (1 / 4 : ℝ) * θ ∈ robustSurrogate l lam c θ 0 '' Ξ := by
        refine ⟨1, h1_mem, ?_⟩
        rw [robustSurrogate_apply]
        dsimp only [l, lam, c]
        norm_num
        ring
      exact le_csSup ⟨1 / 2 - (1 / 4 : ℝ) * θ, hupper⟩ hmem
  refine ⟨Θ, Ξ, c, lam, P_hat, l, 0, 1, ⟨0, h0_mem⟩, isCompact_Icc, convex_Icc _ _,
    ⟨0, h0_mem⟩, hΞ_comp, convex_Icc _ _, hP_hat, hlam, hl_cont, hc_cont, hc_nonneg, hc_diag,
    h0_mem, h1_mem, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlag_eq 0 h0_mem, hdec_eq 0 h0_mem]
    norm_num
  · exact isMinOn_iff.mpr fun θ hθ ↦ by
      rw [hlag_eq 0 h0_mem, hlag_eq θ hθ]
      linarith [hθ.1]
  · intro hopt
    rw [isRobustPerformativeOptimum_iff] at hopt
    have hle := isMinOn_iff.mp hopt.2 (1 : ℝ) h1_mem
    rw [hdec_eq 0 h0_mem, hdec_eq 1 h1_mem] at hle
    norm_num at hle
  · rw [isRobustPerformativeOptimum_iff]
    refine ⟨h1_mem, isMinOn_iff.mpr fun θ hθ ↦ ?_⟩
    rw [hdec_eq 1 h1_mem, hdec_eq θ hθ]
    linarith [hθ.2]
  · intro hmin
    have hle := isMinOn_iff.mp hmin (0 : ℝ) h0_mem
    rw [hlag_eq 1 h1_mem, hlag_eq 0 h0_mem] at hle
    norm_num at hle

end LagrangianStrongDuality

/-! ### Scaled Kantorovich–Rubinstein duality -/

section ScaledKantorovichRubinstein

/-- For any `0 ≤ K`, the set of expectation differences `∫ x, f x ∂P_x - ∫ y, f y ∂P_y` over
`K`-Lipschitz test functions `f : Ω → ℝ` is nonempty (witnessed by `f = 0`). -/
theorem nonempty_lipschitz_integral_sub {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
    (P_x P_y : Measure Ω) {K : ℝ} (hK : 0 ≤ K) :
    (((fun f : Ω → ℝ ↦ ∫ x, f x ∂P_x - ∫ y, f y ∂P_y) ''
      {f | ∀ x y, |f x - f y| ≤ K * dist x y})).Nonempty := by
  refine ⟨0, fun _ ↦ 0, fun x y ↦ ?_, by simp only [integral_zero, sub_self]⟩
  simp only [sub_self, abs_zero]
  exact mul_nonneg hK dist_nonneg

private lemma bddAbove_and_toReal_wassersteinEDist_one_eq_of_iSup {Ω : Type*}
    [PseudoMetricSpace Ω] [MeasurableSpace Ω] {K : ℝ} (hK : 0 < K)
    {P_x P_y : Measure Ω} (hfin : TauCeti.wassersteinEDist 1 P_x P_y ≠ ⊤)
    (hKR : TauCeti.wassersteinEDist 1 P_x P_y =
      ⨆ (g : Ω → ℝ) (_ : LipschitzWith 1 g), ENNReal.ofReal (∫ x, g x ∂P_x - ∫ y, g y ∂P_y)) :
    BddAbove (((fun f : Ω → ℝ ↦ ∫ x, f x ∂P_x - ∫ y, f y ∂P_y) ''
      {f | ∀ x y, |f x - f y| ≤ K * dist x y})) ∧
      (TauCeti.wassersteinEDist 1 P_x P_y).toReal =
        (1 / K) * sSup (((fun f : Ω → ℝ ↦ ∫ x, f x ∂P_x - ∫ y, f y ∂P_y) ''
          {f | ∀ x y, |f x - f y| ≤ K * dist x y})) := by
  let S : Set ℝ := ((fun f : Ω → ℝ ↦ ∫ x, f x ∂P_x - ∫ y, f y ∂P_y) ''
    {f | ∀ x y, |f x - f y| ≤ K * dist x y})
  let W : ℝ := (TauCeti.wassersteinEDist 1 P_x P_y).toReal
  have hW_nn : 0 ≤ W := ENNReal.toReal_nonneg
  have hW_ofReal : ENNReal.ofReal W = TauCeti.wassersteinEDist 1 P_x P_y :=
    ENNReal.ofReal_toReal hfin
  have hupper : ∀ v ∈ S, v ≤ K * W := by
    rintro _ ⟨f, hf, rfl⟩
    have hg : LipschitzWith 1 (fun x ↦ K⁻¹ * f x) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul,
          abs_of_pos (inv_pos.mpr hK)]
        calc
          K⁻¹ * |f x - f y| ≤ K⁻¹ * (K * dist x y) :=
            mul_le_mul_of_nonneg_left (hf x y) (inv_nonneg.mpr hK.le)
          _ = dist x y := inv_mul_cancel_left₀ hK.ne' (dist x y)
    have hle_enn :
        ENNReal.ofReal (∫ x, K⁻¹ * f x ∂P_x - ∫ y, K⁻¹ * f y ∂P_y) ≤ ENNReal.ofReal W := by
      rw [hW_ofReal, hKR]
      exact le_iSup₂ (f := fun (g : Ω → ℝ) (_ : LipschitzWith 1 g) ↦
        ENNReal.ofReal (∫ x, g x ∂P_x - ∫ y, g y ∂P_y)) (fun x ↦ K⁻¹ * f x) hg
    have hle_real : ∫ x, K⁻¹ * f x ∂P_x - ∫ y, K⁻¹ * f y ∂P_y ≤ W := by
      rcases le_or_gt (∫ x, K⁻¹ * f x ∂P_x - ∫ y, K⁻¹ * f y ∂P_y) 0 with hneg | hpos
      · exact hneg.trans hW_nn
      · exact (ENNReal.ofReal_le_ofReal_iff hW_nn).mp hle_enn
    rw [integral_const_mul, integral_const_mul, ← mul_sub] at hle_real
    have hmul := mul_le_mul_of_nonneg_left hle_real hK.le
    rwa [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at hmul
  have hbdd : BddAbove S := ⟨K * W, hupper⟩
  refine ⟨hbdd, le_antisymm ?_ ?_⟩
  · have h0_mem : (0 : ℝ) ∈ S := by
      refine ⟨fun _ ↦ 0, fun x y ↦ ?_, by simp only [integral_zero, sub_self]⟩
      simp only [sub_self, abs_zero]
      exact mul_nonneg hK.le dist_nonneg
    have hsup_nn : 0 ≤ sSup S := le_csSup hbdd h0_mem
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (one_div_nonneg.mpr hK.le) hsup_nn) ?_
    rw [hKR]
    refine iSup₂_le fun g hg ↦ ENNReal.ofReal_le_ofReal ?_
    have hf_mem : (∫ x, K * g x ∂P_x - ∫ y, K * g y ∂P_y) ∈ S := by
      refine ⟨fun x ↦ K * g x, fun x y ↦ ?_, rfl⟩
      rw [← mul_sub, abs_mul, abs_of_pos hK, ← Real.dist_eq]
      have hgd := hg.dist_le_mul x y
      rw [NNReal.coe_one, one_mul] at hgd
      exact mul_le_mul_of_nonneg_left hgd hK.le
    have hle_sup : ∫ x, K * g x ∂P_x - ∫ y, K * g y ∂P_y ≤ sSup S := le_csSup hbdd hf_mem
    rw [integral_const_mul, integral_const_mul, ← mul_sub] at hle_sup
    have hmul := mul_le_mul_of_nonneg_left hle_sup (one_div_nonneg.mpr hK.le)
    rwa [← mul_assoc, one_div_mul_cancel hK.ne', one_mul] at hmul
  · have hsup_le : sSup S ≤ K * W := csSup_le (nonempty_lipschitz_integral_sub P_x P_y hK.le) hupper
    have hmul := mul_le_mul_of_nonneg_left hsup_le (one_div_nonneg.mpr hK.le)
    rwa [← mul_assoc, one_div_mul_cancel hK.ne', one_mul] at hmul

/-- On a compact pseudometric space with measurable open sets, any two probability measures lie at
finite `1`-Wasserstein distance. -/
theorem wassersteinEDist_one_ne_top_of_compactSpace {Ω : Type*}
    [PseudoMetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (P_x P_y : Measure Ω) [IsProbabilityMeasure P_x] [IsProbabilityMeasure P_y] :
    TauCeti.wassersteinEDist 1 P_x P_y ≠ ⊤ := by
  have : Nonempty Ω := P_x.nonempty_of_neZero
  have hPx : TauCeti.HasFiniteMoment 1 P_x := TauCeti.hasFiniteMoment_of_boundedSpace P_x
  have hPy : TauCeti.HasFiniteMoment 1 P_y := TauCeti.hasFiniteMoment_of_boundedSpace P_y
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hPx).mp hPy

/-- On a compact pseudometric space with measurable open sets, for `0 < K` and probability measures
`P_x`, `P_y`, the set of expectation differences over `K`-Lipschitz test functions is bounded above.
-/
theorem bddAbove_lipschitz_integral_sub_of_compactSpace {Ω : Type*}
    [PseudoMetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (P_x P_y : Measure Ω) [IsProbabilityMeasure P_x] [IsProbabilityMeasure P_y]
    {K : ℝ} (hK : 0 < K) :
    BddAbove (((fun f : Ω → ℝ ↦ ∫ x, f x ∂P_x - ∫ y, f y ∂P_y) ''
      {f | ∀ x y, |f x - f y| ≤ K * dist x y})) :=
  (bddAbove_and_toReal_wassersteinEDist_one_eq_of_iSup hK
    (wassersteinEDist_one_ne_top_of_compactSpace P_x P_y)
    TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace).1

/-- **Scaled Kantorovich–Rubinstein duality on a compact space**: for any `0 < K` and probability
measures `P_x`, `P_y` on a compact pseudometric space with measurable open sets,
`(TauCeti.wassersteinEDist 1 P_x P_y).toReal` equals `(1 / K)` times the supremum of
`∫ x, f x ∂P_x - ∫ y, f y ∂P_y` over `K`-Lipschitz functions `f : Ω → ℝ`. -/
theorem toReal_wassersteinEDist_one_eq_inv_mul_sSup_of_compactSpace {Ω : Type*}
    [PseudoMetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (P_x P_y : Measure Ω) [IsProbabilityMeasure P_x] [IsProbabilityMeasure P_y]
    {K : ℝ} (hK : 0 < K) :
    (TauCeti.wassersteinEDist 1 P_x P_y).toReal =
      (1 / K) * sSup (((fun f : Ω → ℝ ↦ ∫ x, f x ∂P_x - ∫ y, f y ∂P_y) ''
        {f | ∀ x y, |f x - f y| ≤ K * dist x y})) :=
  (bddAbove_and_toReal_wassersteinEDist_one_eq_of_iSup hK
    (wassersteinEDist_one_ne_top_of_compactSpace P_x P_y)
    TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace).2

/-- On a second-countable standard Borel pseudometric space with measurable open sets, for `0 < K`
and probability measures `P_x`, `P_y` with finite first moments, the set of expectation differences
over `K`-Lipschitz test functions is bounded above. -/
theorem bddAbove_lipschitz_integral_sub {Ω : Type*}
    [PseudoMetricSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [SecondCountableTopology Ω] [StandardBorelSpace Ω]
    {K : ℝ} {P_x P_y : Measure Ω} [IsProbabilityMeasure P_x] [IsProbabilityMeasure P_y]
    (hK : 0 < K) (hPx : TauCeti.HasFiniteMoment 1 P_x) (hPy : TauCeti.HasFiniteMoment 1 P_y) :
    BddAbove (((fun f : Ω → ℝ ↦ ∫ x, f x ∂P_x - ∫ y, f y ∂P_y) ''
      {f | ∀ x y, |f x - f y| ≤ K * dist x y})) :=
  (bddAbove_and_toReal_wassersteinEDist_one_eq_of_iSup hK
    ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hPx).mp hPy)
    (TauCeti.wassersteinEDist_one_eq_iSup hPx hPy)).1

/-- **Scaled Kantorovich–Rubinstein duality**: for any `0 < K` and probability measures `P_x`,
`P_y` with finite first moments on a second-countable standard Borel pseudometric space with
measurable open sets, `(TauCeti.wassersteinEDist 1 P_x P_y).toReal` equals `(1 / K)` times the
supremum of `∫ x, f x ∂P_x - ∫ y, f y ∂P_y` over `K`-Lipschitz functions `f : Ω → ℝ`. -/
theorem toReal_wassersteinEDist_one_eq_inv_mul_sSup {Ω : Type*}
    [PseudoMetricSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [SecondCountableTopology Ω] [StandardBorelSpace Ω]
    {K : ℝ} {P_x P_y : Measure Ω} [IsProbabilityMeasure P_x] [IsProbabilityMeasure P_y]
    (hK : 0 < K) (hPx : TauCeti.HasFiniteMoment 1 P_x) (hPy : TauCeti.HasFiniteMoment 1 P_y) :
    (TauCeti.wassersteinEDist 1 P_x P_y).toReal =
      (1 / K) * sSup (((fun f : Ω → ℝ ↦ ∫ x, f x ∂P_x - ∫ y, f y ∂P_y) ''
        {f | ∀ x y, |f x - f y| ≤ K * dist x y})) :=
  (bddAbove_and_toReal_wassersteinEDist_one_eq_of_iSup hK
    ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hPx).mp hPy)
    (TauCeti.wassersteinEDist_one_eq_iSup hPx hPy)).2

/-- For `P_x, P_y ∈ supportedProbMeasures Ξ` on a bounded subset `Ξ` of a second-countable standard
Borel pseudometric space with measurable open sets and `0 < K`, the set of expectation differences
over `K`-Lipschitz test functions is bounded above. -/
theorem bddAbove_lipschitz_integral_sub_of_supported {Ω : Type*}
    [PseudoMetricSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [SecondCountableTopology Ω] [StandardBorelSpace Ω]
    {Ξ : Set Ω} {K : ℝ} {P_x P_y : Measure Ω}
    (hK : 0 < K) (hΞ : Bornology.IsBounded Ξ)
    (hPx : P_x ∈ supportedProbMeasures Ξ) (hPy : P_y ∈ supportedProbMeasures Ξ) :
    BddAbove (((fun f : Ω → ℝ ↦ ∫ x, f x ∂P_x - ∫ y, f y ∂P_y) ''
      {f | ∀ x y, |f x - f y| ≤ K * dist x y})) := by
  have hprob_x : IsProbabilityMeasure P_x := isProbabilityMeasure_of_mem_supportedProbMeasures hPx
  have hprob_y : IsProbabilityMeasure P_y := isProbabilityMeasure_of_mem_supportedProbMeasures hPy
  exact bddAbove_lipschitz_integral_sub hK
    (hasFiniteMoment_one_of_mem_supportedProbMeasures hΞ hPx)
    (hasFiniteMoment_one_of_mem_supportedProbMeasures hΞ hPy)

/-- **Scaled Kantorovich–Rubinstein duality for measures supported on a bounded set**: for `0 < K`
and `P_x, P_y ∈ supportedProbMeasures Ξ` on a bounded subset `Ξ` of a second-countable standard
Borel pseudometric space with measurable open sets, `(TauCeti.wassersteinEDist 1 P_x P_y).toReal`
equals `(1 / K)` times the supremum of `∫ x, f x ∂P_x - ∫ y, f y ∂P_y` over `K`-Lipschitz functions
`f : Ω → ℝ`. -/
theorem toReal_wassersteinEDist_one_eq_inv_mul_sSup_of_supported {Ω : Type*}
    [PseudoMetricSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [SecondCountableTopology Ω] [StandardBorelSpace Ω]
    {Ξ : Set Ω} {K : ℝ} {P_x P_y : Measure Ω}
    (hK : 0 < K) (hΞ : Bornology.IsBounded Ξ)
    (hPx : P_x ∈ supportedProbMeasures Ξ) (hPy : P_y ∈ supportedProbMeasures Ξ) :
    (TauCeti.wassersteinEDist 1 P_x P_y).toReal =
      (1 / K) * sSup (((fun f : Ω → ℝ ↦ ∫ x, f x ∂P_x - ∫ y, f y ∂P_y) ''
        {f | ∀ x y, |f x - f y| ≤ K * dist x y})) := by
  have hprob_x : IsProbabilityMeasure P_x := isProbabilityMeasure_of_mem_supportedProbMeasures hPx
  have hprob_y : IsProbabilityMeasure P_y := isProbabilityMeasure_of_mem_supportedProbMeasures hPy
  exact toReal_wassersteinEDist_one_eq_inv_mul_sSup hK
    (hasFiniteMoment_one_of_mem_supportedProbMeasures hΞ hPx)
    (hasFiniteMoment_one_of_mem_supportedProbMeasures hΞ hPy)

end ScaledKantorovichRubinstein

end Papers.arxiv_2602_06730
