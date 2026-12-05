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

public import Papers.arxiv_2607_29439.Model
public import TauCeti.Probability.Independence.DisjointBlocks
public import TauCeti.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.Uniform.Basic
public import PaperLib.Probability.SkorokhodSpace.StochasticOrder

/-!
# Coupling Space, Uncontrolled Join Indexing, and Coupled Controlled Primitives

Section 6 coupling probability space, uncontrolled join-index combinatorics, and recursive coupled
controlled primitives for `arXiv:2607.29439` under standard Lean axioms on arbitrary measurable
customer-type and baseline probability spaces. Pathwise stopped-workload dominance, verification of
**(Â0)**–**(Â5)**, and Theorem 3 (`isInitiallyBusyPeriodEffective_of_typeIndep`) are established in
`Papers.arxiv_2607_29439.CouplingValidity`.

## Main declarations

- `CouplingAux`, `couplingAuxMeasure`, `CouplingSpace`, `couplingMeasure`, `tildeY`, `tildeS`,
  `hatZ`, `couplingMeasure_map_fst`, `couplingMeasure_inter_fst_eq_mul`,
  `couplingMeasure_inter_tildeY_eq_mul`, `couplingMeasure_inter_tildeS_eq_mul`,
  `couplingMeasure_inter_hatZ_eq_mul`, `ae_valid_and_pos_couplingMeasure`.
- `uncontrolledJoinCount`, `kthUncontrolledJoinIdx`, `kthUncontrolledJoinIdx_lt`,
  `joinDec_kthUncontrolledJoinIdx`, `uncontrolledJoinCount_kthUncontrolledJoinIdx`,
  `kthUncontrolledJoinIdx_eq_iff_of_lt`, `strictMonoOn_kthUncontrolledJoinIdx`,
  `sum_range_jump_eq_sum_kthUncontrolledJoinIdx`.
- `le_zeroHitTime_workloadPath_iff`, `le_zeroHitTime_workloadPath_congr`, `cplY`, `cplS`, `cplJ`,
  `cplI`, `cplJump`, `cplJoinCount`, `cplAlive`, `cplI_eq_ctrlJoinRec`, `cplJump_eq_ctrlJumpRec`,
  `cplJ_eq_truncateBefore`, `cplJ_eq_ctrlPolicyAdmRec`, `cplAlive_iff_full`.

## Source correspondence

References point to `SyS.tex` (`arXiv:2607.29439`):
- Coupling probability space and auxiliary sequences (`SyS.tex`, lines 1431–1443):
  `CouplingAux`, `couplingAuxMeasure`, `CouplingSpace`, `couplingMeasure`, `tildeY`, `tildeS`,
  `hatZ`.
- Uncontrolled join count $M(T_n-)$ and $k$-th join index $n_k$ (`SyS.tex`, lines 1459, 1565):
  `uncontrolledJoinCount`, `kthUncontrolledJoinIdx`.
- Recursive coupled primitives (`SyS.tex`, lines 1464–1491, 1558–1574):
  `cplY`, `cplS`, `cplJ`, `cplI`, `cplJump`, `cplJoinCount`, `cplAlive`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_29439

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Part 1: Coupling Probability Space and Product Factorization (`SyS.tex`, lines 1431–1443) -/

/-- Auxiliary sequence space $\mathbb{N} \to \mathcal{Y} \times \mathbb{R} \times \mathbb{R}$
carrying independent backup types $\tilde{Y}_n$, backup service times $\tilde{S}_n$, and
dispatcher uniform randomization variables $\hat{Z}_n$. -/
abbrev CouplingAux (YType : Type*) := ℕ → YType × ℝ × ℝ

/-- Product-of-i.i.d. probability measure on `CouplingAux YType` with per-step marginal
$H \otimes \Psi_0 \otimes \mathrm{Unif}(0, 1)$. -/
noncomputable def couplingAuxMeasure {YType : Type*} [MeasurableSpace YType]
    (H : Measure YType) (Ψ₀ : Measure ℝ) : Measure (CouplingAux YType) :=
  Measure.infinitePi fun _ : ℕ ↦ H.prod (Ψ₀.prod (TauCeti.Probability.uniformMeasure 0 1))

theorem couplingAuxMeasure_def {YType : Type*} [MeasurableSpace YType]
    (H : Measure YType) (Ψ₀ : Measure ℝ) :
    couplingAuxMeasure H Ψ₀ =
      Measure.infinitePi fun _ : ℕ ↦
        H.prod (Ψ₀.prod (TauCeti.Probability.uniformMeasure 0 1)) := by rfl

/-- Ambient coupling sample space $\Omega \times \mathrm{CouplingAux}(\mathcal{Y})$. -/
abbrev CouplingSpace (Ω YType : Type*) := Ω × CouplingAux YType

/-- Ambient coupling measure $\mathbb{P} \otimes \mathrm{couplingAuxMeasure}(H, \Psi_0)$. -/
noncomputable def couplingMeasure {Ω : Type*} [MeasurableSpace Ω]
    {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
    {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
    {Φ : YType → ℝ≥0 → Bool} {x : ℝ}
    (B : BaselineModel Ω YType H Ψ Φ x) (Ψ₀ : Measure ℝ) :
    Measure (CouplingSpace Ω YType) :=
  B.P.prod (couplingAuxMeasure H Ψ₀)

theorem couplingMeasure_def {Ω : Type*} [MeasurableSpace Ω]
    {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
    {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
    {Φ : YType → ℝ≥0 → Bool} {x : ℝ}
    (B : BaselineModel Ω YType H Ψ Φ x) (Ψ₀ : Measure ℝ) :
    couplingMeasure B Ψ₀ = B.P.prod (couplingAuxMeasure H Ψ₀) := by rfl

/-- Backup customer type $\tilde{Y}_n$ on `CouplingSpace Ω YType`. -/
def tildeY {Ω YType : Type*} (n : ℕ) (ωc : CouplingSpace Ω YType) : YType := (ωc.2 n).1

/-- Backup positive service requirement $\tilde{S}_n$ on `CouplingSpace Ω YType`. -/
def tildeS {Ω YType : Type*} (n : ℕ) (ωc : CouplingSpace Ω YType) : ℝ := (ωc.2 n).2.1

/-- Dispatcher uniform randomization variable $\hat{Z}_n$ on `CouplingSpace Ω YType`. -/
def hatZ {Ω YType : Type*} (n : ℕ) (ωc : CouplingSpace Ω YType) : ℝ := (ωc.2 n).2.2

theorem tildeY_def {Ω YType : Type*} (n : ℕ) :
    tildeY (Ω := Ω) (YType := YType) n = fun ωc ↦ (ωc.2 n).1 := by rfl
@[simp, grind =] theorem tildeY_apply {Ω YType : Type*} (n : ℕ) (ωc : CouplingSpace Ω YType) :
    tildeY n ωc = (ωc.2 n).1 := by rfl

theorem tildeS_def {Ω YType : Type*} (n : ℕ) :
    tildeS (Ω := Ω) (YType := YType) n = fun ωc ↦ (ωc.2 n).2.1 := by rfl
@[simp, grind =] theorem tildeS_apply {Ω YType : Type*} (n : ℕ) (ωc : CouplingSpace Ω YType) :
    tildeS n ωc = (ωc.2 n).2.1 := by rfl

theorem hatZ_def {Ω YType : Type*} (n : ℕ) :
    hatZ (Ω := Ω) (YType := YType) n = fun ωc ↦ (ωc.2 n).2.2 := by rfl
@[simp, grind =] theorem hatZ_apply {Ω YType : Type*} (n : ℕ) (ωc : CouplingSpace Ω YType) :
    hatZ n ωc = (ωc.2 n).2.2 := by rfl

@[fun_prop] theorem measurable_tildeY {Ω YType : Type*} [MeasurableSpace Ω]
    [MeasurableSpace YType] (n : ℕ) : Measurable (tildeY (Ω := Ω) (YType := YType) n) :=
  measurable_fst.comp ((measurable_pi_apply n).comp measurable_snd)

@[fun_prop] theorem measurable_tildeS {Ω YType : Type*} [MeasurableSpace Ω]
    [MeasurableSpace YType] (n : ℕ) : Measurable (tildeS (Ω := Ω) (YType := YType) n) :=
  measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply n).comp measurable_snd))

@[fun_prop] theorem measurable_hatZ {Ω YType : Type*} [MeasurableSpace Ω]
    [MeasurableSpace YType] (n : ℕ) : Measurable (hatZ (Ω := Ω) (YType := YType) n) :=
  measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply n).comp measurable_snd))

section CouplingSpaceAPI

variable {Ω : Type*} [MeasurableSpace Ω]
  {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
  {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ}
  {Φ : YType → ℝ≥0 → Bool} {x : ℝ}

private lemma nonempty_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra! h
  have hemp : (Set.univ : Set α) = ∅ := Set.eq_empty_of_isEmpty Set.univ
  have h1 : μ Set.univ = 1 := measure_univ
  rw [hemp, measure_empty] at h1
  exact zero_ne_one h1

private lemma isProbabilityMeasure_psi0 (B : BaselineModel Ω YType H Ψ Φ x)
    {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀) : IsProbabilityMeasure Ψ₀ := by
  have := B.hH
  rcases nonempty_of_isProbabilityMeasure H with ⟨y₀⟩
  rw [← hΨ₀ y₀]
  exact B.hΨ.isProbabilityMeasure y₀

private lemma psi0_Iic_zero (B : BaselineModel Ω YType H Ψ Φ x)
    {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀) : Ψ₀ (Set.Iic 0) = 0 := by
  have := B.hH
  rcases nonempty_of_isProbabilityMeasure H with ⟨y₀⟩
  rw [← hΨ₀ y₀]
  exact B.hΨ_pos y₀

omit [TopologicalSpace YType] [BorelSpace YType] in
private lemma isProbabilityMeasure_couplingAuxMeasure [IsProbabilityMeasure H]
    (Ψ₀ : Measure ℝ) [IsProbabilityMeasure Ψ₀] :
    IsProbabilityMeasure (couplingAuxMeasure H Ψ₀) := by
  rw [couplingAuxMeasure_def]
  infer_instance

private lemma isProbabilityMeasure_couplingMeasure (B : BaselineModel Ω YType H Ψ Φ x)
    (Ψ₀ : Measure ℝ) [IsProbabilityMeasure Ψ₀] :
    IsProbabilityMeasure (couplingMeasure B Ψ₀) := by
  have := B.isProb
  have := B.hH
  have := isProbabilityMeasure_couplingAuxMeasure (H := H) Ψ₀
  rw [couplingMeasure_def]
  infer_instance

/-- First-coordinate marginal of `couplingMeasure B Ψ₀` equals `B.P`. -/
theorem couplingMeasure_map_fst (B : BaselineModel Ω YType H Ψ Φ x)
    (Ψ₀ : Measure ℝ) [IsProbabilityMeasure Ψ₀] :
    (couplingMeasure B Ψ₀).map Prod.fst = B.P := by
  have := B.hH
  have := isProbabilityMeasure_couplingAuxMeasure (H := H) Ψ₀
  change (couplingMeasure B Ψ₀).fst = B.P
  rw [couplingMeasure_def, Measure.fst_prod]

/-- Fubini lifting of conditional independence on `Ω` along a measurable observation map `Q : Ω → γ`
to the product space `CouplingSpace Ω YType`. -/
theorem couplingMeasure_inter_fst_eq_mul (B : BaselineModel Ω YType H Ψ Φ x)
    (Ψ₀ : Measure ℝ) [IsProbabilityMeasure Ψ₀]
    {γ : Type*} [MeasurableSpace γ] {Q : Ω → γ} (hQ : Measurable Q)
    {β : Type*} [MeasurableSpace β] {X : Ω → β} (hX_meas : Measurable X) {ν : Measure β}
    {M : Set β} (hM : MeasurableSet M)
    (hX : ∀ ⦃E₁ : Set Ω⦄, MeasurableSet[MeasurableSpace.comap Q inferInstance] E₁ →
      B.P (E₁ ∩ X ⁻¹' M) = B.P E₁ * ν M)
    {A : Set (CouplingSpace Ω YType)}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ωc : CouplingSpace Ω YType ↦ (Q ωc.1, ωc.2)) inferInstance] A) :
    couplingMeasure B Ψ₀ (A ∩ (fun ωc ↦ X ωc.1) ⁻¹' M) = couplingMeasure B Ψ₀ A * ν M := by
  have := B.isProb
  have := B.hH
  have := isProbabilityMeasure_couplingAuxMeasure (H := H) Ψ₀
  rcases hA with ⟨S, hS, rfl⟩
  have hQA_meas : MeasurableSet ((fun ωc : CouplingSpace Ω YType ↦ (Q ωc.1, ωc.2)) ⁻¹' S) :=
    ((hQ.comp measurable_fst).prodMk measurable_snd) hS
  have hXM_meas : MeasurableSet ((fun ωc : CouplingSpace Ω YType ↦ X ωc.1) ⁻¹' M) :=
    (hX_meas.comp measurable_fst) hM
  have hslice_meas : ∀ aux : CouplingAux YType,
      MeasurableSet[MeasurableSpace.comap Q inferInstance]
        ((fun ω : Ω ↦ (ω, aux)) ⁻¹'
          ((fun ωc : CouplingSpace Ω YType ↦ (Q ωc.1, ωc.2)) ⁻¹' S)) :=
    fun aux ↦ ⟨(fun q : γ ↦ (q, aux)) ⁻¹' S, measurable_prodMk_right hS, rfl⟩
  rw [couplingMeasure_def, Measure.prod_apply_symm (hQA_meas.inter hXM_meas),
    Measure.prod_apply_symm hQA_meas]
  have hslice : ∀ aux : CouplingAux YType,
      B.P ((fun ω ↦ (ω, aux)) ⁻¹'
        (((fun ωc : CouplingSpace Ω YType ↦ (Q ωc.1, ωc.2)) ⁻¹' S) ∩
          (fun ωc ↦ X ωc.1) ⁻¹' M)) =
        B.P ((fun ω ↦ (ω, aux)) ⁻¹'
          ((fun ωc : CouplingSpace Ω YType ↦ (Q ωc.1, ωc.2)) ⁻¹' S)) * ν M := fun aux ↦ by
    change B.P (((fun ω ↦ (ω, aux)) ⁻¹'
      ((fun ωc : CouplingSpace Ω YType ↦ (Q ωc.1, ωc.2)) ⁻¹' S)) ∩ X ⁻¹' M) = _
    exact hX (hslice_meas aux)
  simp_rw [hslice]
  exact MeasureTheory.lintegral_mul_const (ν M) (measurable_measure_prodMk_right hQA_meas)

/-- Joint pushforward of `(ωc.1, (ωc.2 j)_{j < n}, ωc.2 n)` under `couplingMeasure B Ψ₀`. -/
private lemma couplingMeasure_map_prefix_step (B : BaselineModel Ω YType H Ψ Φ x)
    (Ψ₀ : Measure ℝ) [IsProbabilityMeasure Ψ₀] (n : ℕ) :
    let μStep := H.prod (Ψ₀.prod (TauCeti.Probability.uniformMeasure 0 1))
    let μPref := (couplingAuxMeasure H Ψ₀).map (fun aux (j : Fin n) ↦ aux j.1)
    (couplingMeasure B Ψ₀).map (fun ωc ↦ (ωc.1, (fun j : Fin n ↦ ωc.2 j.1, ωc.2 n))) =
      B.P.prod (μPref.prod μStep) := by
  intro μStep μPref
  have := B.isProb
  have := B.hH
  have : IsProbabilityMeasure μStep := inferInstance
  have := isProbabilityMeasure_couplingAuxMeasure (H := H) Ψ₀
  have hiid := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μStep)
  have hpref_meas : Measurable (fun aux : CouplingAux YType ↦ fun j : Fin n ↦ aux j.1) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1
  have hind : IndepFun (fun aux : CouplingAux YType ↦ fun j : Fin n ↦ aux j.1)
      (Function.eval n) (couplingAuxMeasure H Ψ₀) := by
    rw [couplingAuxMeasure_def]
    exact ProbabilityTheory.iIndepFun.indepFun_prefix hiid (fun i ↦ measurable_pi_apply i) n
  have hmap_aux : (couplingAuxMeasure H Ψ₀).map
      (fun aux ↦ (fun j : Fin n ↦ aux j.1, aux n)) = μPref.prod μStep := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hpref_meas.aemeasurable
      (measurable_pi_apply n).aemeasurable).mp hind]
    congr 1
    rw [couplingAuxMeasure_def]
    exact (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ μStep) n).map_eq
  have : IsProbabilityMeasure μPref :=
    (Measure.isProbabilityMeasure_map_iff hpref_meas.aemeasurable).mpr inferInstance
  let fAux : CouplingAux YType → (Fin n → YType × ℝ × ℝ) × (YType × ℝ × ℝ) :=
    fun aux ↦ (fun j : Fin n ↦ aux j.1, aux n)
  have hfAux : Measurable fAux := hpref_meas.prodMk (measurable_pi_apply n)
  let gMap : CouplingSpace Ω YType →
      Ω × ((Fin n → YType × ℝ × ℝ) × (YType × ℝ × ℝ)) := fun ωc ↦ (ωc.1, fAux ωc.2)
  have hgMap : Measurable gMap := measurable_fst.prodMk (hfAux.comp measurable_snd)
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  change ((couplingMeasure B Ψ₀).map gMap) (s ×ˢ t) = _
  rw [Measure.map_apply hgMap (hs.prod ht),
    show gMap ⁻¹' (s ×ˢ t) = s ×ˢ (fAux ⁻¹' t) from rfl,
    couplingMeasure_def, Measure.prod_prod, ← Measure.map_apply hfAux ht, hmap_aux]

private lemma couplingMeasure_preimage_prefixStep_eq_mul (B : BaselineModel Ω YType H Ψ Φ x)
    (Ψ₀ : Measure ℝ) [IsProbabilityMeasure Ψ₀] (n : ℕ)
    {E₁ E₀ : Set (Ω × ((Fin n → YType × ℝ × ℝ) × (YType × ℝ × ℝ)))}
    (hE₁ : MeasurableSet E₁) (hE₀ : MeasurableSet E₀) {c : ℝ≥0∞}
    (hstep : ∀ (ω : Ω) (pr : Fin n → YType × ℝ × ℝ),
      MeasurableSet (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₁)) →
      MeasurableSet (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₀)) →
      (H.prod (Ψ₀.prod (TauCeti.Probability.uniformMeasure 0 1)))
        (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₁)) =
      (H.prod (Ψ₀.prod (TauCeti.Probability.uniformMeasure 0 1)))
        (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₀)) * c) :
    couplingMeasure B Ψ₀
        ((fun ωc ↦ (ωc.1, (fun j : Fin n ↦ ωc.2 j.1, ωc.2 n))) ⁻¹' E₁) =
      couplingMeasure B Ψ₀
        ((fun ωc ↦ (ωc.1, (fun j : Fin n ↦ ωc.2 j.1, ωc.2 n))) ⁻¹' E₀) * c := by
  have := B.isProb
  have := B.hH
  let φ : CouplingSpace Ω YType →
      Ω × ((Fin n → YType × ℝ × ℝ) × (YType × ℝ × ℝ)) :=
    fun ωc ↦ (ωc.1, (fun j : Fin n ↦ ωc.2 j.1, ωc.2 n))
  have hφ : Measurable φ :=
    measurable_fst.prodMk ((measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply j.1).comp measurable_snd).prodMk
      ((measurable_pi_apply n).comp measurable_snd))
  let μPref := (couplingAuxMeasure H Ψ₀).map (fun aux (j : Fin n) ↦ aux j.1)
  have hpref_meas : Measurable (fun aux : CouplingAux YType ↦ fun j : Fin n ↦ aux j.1) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1
  have := isProbabilityMeasure_couplingAuxMeasure (H := H) Ψ₀
  have : IsProbabilityMeasure μPref :=
    (Measure.isProbabilityMeasure_map_iff hpref_meas.aemeasurable).mpr inferInstance
  let μStep := H.prod (Ψ₀.prod (TauCeti.Probability.uniformMeasure 0 1))
  rw [← Measure.map_apply hφ hE₁, ← Measure.map_apply hφ hE₀,
    couplingMeasure_map_prefix_step B Ψ₀ n]
  change (B.P.prod (μPref.prod μStep)) E₁ = (B.P.prod (μPref.prod μStep)) E₀ * c
  rw [Measure.prod_apply hE₁, Measure.prod_apply hE₀]
  have h1 : ∀ ω : Ω, (μPref.prod μStep) (Prod.mk ω ⁻¹' E₁) =
      (μPref.prod μStep) (Prod.mk ω ⁻¹' E₀) * c := fun ω ↦ by
    have hw₀ : MeasurableSet (Prod.mk ω ⁻¹' E₀) := measurable_prodMk_left hE₀
    have hw₁ : MeasurableSet (Prod.mk ω ⁻¹' E₁) := measurable_prodMk_left hE₁
    rw [Measure.prod_apply hw₁, Measure.prod_apply hw₀, lintegral_congr fun pr ↦
      hstep ω pr (measurable_prodMk_left hw₁) (measurable_prodMk_left hw₀)]
    exact MeasureTheory.lintegral_mul_const c (measurable_measure_prodMk_left hw₀)
  rw [lintegral_congr h1]
  exact MeasureTheory.lintegral_mul_const c (measurable_measure_prodMk_left hE₀)

/-- Step-`n` independence factorization for `tildeY n` on `CouplingSpace`. -/
theorem couplingMeasure_inter_tildeY_eq_mul (B : BaselineModel Ω YType H Ψ Φ x)
    (Ψ₀ : Measure ℝ) [IsProbabilityMeasure Ψ₀] (n : ℕ)
    {A : Set (CouplingSpace Ω YType)}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ωc : CouplingSpace Ω YType ↦
        (ωc.1, (fun j : Fin n ↦ ωc.2 j.1), (ωc.2 n).2)) inferInstance] A)
    {M : Set YType} (hM : MeasurableSet M) :
    couplingMeasure B Ψ₀ (A ∩ tildeY n ⁻¹' M) = couplingMeasure B Ψ₀ A * H M := by
  have := B.hH
  rcases hA with ⟨S, hS, rfl⟩
  let μSZ := Ψ₀.prod (TauCeti.Probability.uniformMeasure 0 1)
  let E₁ : Set (Ω × ((Fin n → YType × ℝ × ℝ) × (YType × ℝ × ℝ))) :=
    {q | (q.1, q.2.1, q.2.2.2) ∈ S ∧ q.2.2.1 ∈ M}
  let E₀ : Set (Ω × ((Fin n → YType × ℝ × ℝ) × (YType × ℝ × ℝ))) :=
    {q | (q.1, q.2.1, q.2.2.2) ∈ S}
  have hE₀ : MeasurableSet E₀ :=
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))) hS
  have hE₁ : MeasurableSet E₁ :=
    hE₀.inter ((measurable_fst.comp (measurable_snd.comp measurable_snd)) hM)
  refine couplingMeasure_preimage_prefixStep_eq_mul B Ψ₀ n hE₁ hE₀ fun ω pr hp₁ hp₀ ↦ ?_
  change (H.prod μSZ) _ = (H.prod μSZ) _ * H M
  rw [Measure.prod_apply_symm hp₁, Measure.prod_apply_symm hp₀]
  have hsz : ∀ sz : ℝ × ℝ,
      H ((fun y ↦ (y, sz)) ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₁))) =
        H ((fun y ↦ (y, sz)) ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₀))) * H M := fun sz ↦ by
    by_cases hmem : (ω, pr, sz) ∈ S
    · rw [show (fun y ↦ (y, sz)) ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₁)) = M by
        ext y; simp [E₁, hmem],
        show (fun y ↦ (y, sz)) ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₀)) = Set.univ by
        ext y; simp [E₀, hmem], measure_univ, one_mul]
    · rw [show (fun y ↦ (y, sz)) ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₁)) = ∅ by
        ext y; simp [E₁, hmem],
        show (fun y ↦ (y, sz)) ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₀)) = ∅ by
        ext y; simp [E₀, hmem], measure_empty, zero_mul]
  rw [lintegral_congr hsz]
  exact MeasureTheory.lintegral_mul_const (H M) (measurable_measure_prodMk_right hp₀)

/-- Step-`n` independence factorization for `tildeS n` on `CouplingSpace`. -/
theorem couplingMeasure_inter_tildeS_eq_mul (B : BaselineModel Ω YType H Ψ Φ x)
    (Ψ₀ : Measure ℝ) [IsProbabilityMeasure Ψ₀] (n : ℕ)
    {A : Set (CouplingSpace Ω YType)}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ωc : CouplingSpace Ω YType ↦
        (ωc.1, (fun j : Fin n ↦ ωc.2 j.1), tildeY n ωc, hatZ n ωc)) inferInstance] A)
    {M : Set ℝ} (hM : MeasurableSet M) :
    couplingMeasure B Ψ₀ (A ∩ tildeS n ⁻¹' M) = couplingMeasure B Ψ₀ A * Ψ₀ M := by
  have := B.hH
  rcases hA with ⟨S, hS, rfl⟩
  let μZ := TauCeti.Probability.uniformMeasure 0 1
  let E₁ : Set (Ω × ((Fin n → YType × ℝ × ℝ) × (YType × ℝ × ℝ))) :=
    {q | (q.1, q.2.1, q.2.2.1, q.2.2.2.2) ∈ S ∧ q.2.2.2.1 ∈ M}
  let E₀ : Set (Ω × ((Fin n → YType × ℝ × ℝ) × (YType × ℝ × ℝ))) :=
    {q | (q.1, q.2.1, q.2.2.1, q.2.2.2.2) ∈ S}
  have hE₀ : MeasurableSet E₀ :=
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))) hS
  have hE₁ : MeasurableSet E₁ :=
    hE₀.inter ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))) hM)
  refine couplingMeasure_preimage_prefixStep_eq_mul B Ψ₀ n hE₁ hE₀ fun ω pr hp₁ hp₀ ↦ ?_
  rw [Measure.prod_apply hp₁, Measure.prod_apply hp₀]
  have hy : ∀ y : YType,
      (Ψ₀.prod μZ) (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₁))) =
        (Ψ₀.prod μZ) (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₀))) * Ψ₀ M := fun y ↦ by
    have hy₀ : MeasurableSet (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₀))) :=
      measurable_prodMk_left hp₀
    have hy₁ : MeasurableSet (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₁))) :=
      measurable_prodMk_left hp₁
    rw [Measure.prod_apply_symm hy₁, Measure.prod_apply_symm hy₀]
    have hz : ∀ z : ℝ,
        Ψ₀ ((fun s ↦ (s, z)) ⁻¹' (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₁)))) =
          Ψ₀ ((fun s ↦ (s, z)) ⁻¹' (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₀)))) *
            Ψ₀ M := fun z ↦ by
      by_cases hmem : (ω, pr, y, z) ∈ S
      · rw [show (fun s ↦ (s, z)) ⁻¹'
          (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₁))) = M by
          ext s; simp [E₁, hmem],
          show (fun s ↦ (s, z)) ⁻¹'
          (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₀))) = Set.univ by
          ext s; simp [E₀, hmem], measure_univ, one_mul]
      · rw [show (fun s ↦ (s, z)) ⁻¹'
          (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₁))) = ∅ by
          ext s; simp [E₁, hmem],
          show (fun s ↦ (s, z)) ⁻¹'
          (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₀))) = ∅ by
          ext s; simp [E₀, hmem], measure_empty, zero_mul]
    rw [lintegral_congr hz]
    exact MeasureTheory.lintegral_mul_const (Ψ₀ M) (measurable_measure_prodMk_right hy₀)
  rw [lintegral_congr hy]
  exact MeasureTheory.lintegral_mul_const (Ψ₀ M) (measurable_measure_prodMk_left hp₀)

/-- Step-`n` independence factorization for `hatZ n` on `CouplingSpace`. -/
theorem couplingMeasure_inter_hatZ_eq_mul (B : BaselineModel Ω YType H Ψ Φ x)
    (Ψ₀ : Measure ℝ) [IsProbabilityMeasure Ψ₀] (n : ℕ)
    {A : Set (CouplingSpace Ω YType)}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ωc : CouplingSpace Ω YType ↦
        (ωc.1, (fun j : Fin n ↦ ωc.2 j.1), tildeY n ωc, tildeS n ωc)) inferInstance] A)
    {M : Set ℝ} (hM : MeasurableSet M) :
    couplingMeasure B Ψ₀ (A ∩ hatZ n ⁻¹' M) =
      couplingMeasure B Ψ₀ A * TauCeti.Probability.uniformMeasure 0 1 M := by
  have := B.hH
  rcases hA with ⟨S, hS, rfl⟩
  let μZ := TauCeti.Probability.uniformMeasure 0 1
  let E₁ : Set (Ω × ((Fin n → YType × ℝ × ℝ) × (YType × ℝ × ℝ))) :=
    {q | (q.1, q.2.1, q.2.2.1, q.2.2.2.1) ∈ S ∧ q.2.2.2.2 ∈ M}
  let E₀ : Set (Ω × ((Fin n → YType × ℝ × ℝ) × (YType × ℝ × ℝ))) :=
    {q | (q.1, q.2.1, q.2.2.1, q.2.2.2.1) ∈ S}
  have hE₀ : MeasurableSet E₀ :=
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))) hS
  have hE₁ : MeasurableSet E₁ :=
    hE₀.inter ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))) hM)
  refine couplingMeasure_preimage_prefixStep_eq_mul B Ψ₀ n hE₁ hE₀ fun ω pr hp₁ hp₀ ↦ ?_
  rw [Measure.prod_apply hp₁, Measure.prod_apply hp₀]
  have hy : ∀ y : YType,
      (Ψ₀.prod μZ) (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₁))) =
        (Ψ₀.prod μZ) (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₀))) * μZ M := fun y ↦ by
    have hy₀ : MeasurableSet (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₀))) :=
      measurable_prodMk_left hp₀
    have hy₁ : MeasurableSet (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₁))) :=
      measurable_prodMk_left hp₁
    rw [Measure.prod_apply hy₁, Measure.prod_apply hy₀]
    have hs : ∀ s : ℝ,
        μZ (Prod.mk s ⁻¹' (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₁)))) =
          μZ (Prod.mk s ⁻¹' (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₀)))) * μZ M :=
      fun s ↦ by
        by_cases hmem : (ω, pr, y, s) ∈ S
        · rw [show Prod.mk s ⁻¹' (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₁))) = M by
            ext z; simp [E₁, hmem],
            show Prod.mk s ⁻¹' (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₀))) = Set.univ by
            ext z; simp [E₀, hmem], measure_univ, one_mul]
        · rw [show Prod.mk s ⁻¹' (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₁))) = ∅ by
            ext z; simp [E₁, hmem],
            show Prod.mk s ⁻¹' (Prod.mk y ⁻¹' (Prod.mk pr ⁻¹' (Prod.mk ω ⁻¹' E₀))) = ∅ by
            ext z; simp [E₀, hmem], measure_empty, zero_mul]
    rw [lintegral_congr hs]
    exact MeasureTheory.lintegral_mul_const (μZ M) (measurable_measure_prodMk_left hy₀)
  rw [lintegral_congr hy]
  exact MeasureTheory.lintegral_mul_const (μZ M) (measurable_measure_prodMk_left hp₀)

/-- Almost-sure joint validity of arrival epochs and positivity of `B.S` and `tildeS` under
`couplingMeasure B Ψ₀`. -/
theorem ae_valid_and_pos_couplingMeasure (B : BaselineModel Ω YType H Ψ Φ x)
    {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀) :
    ∀ᵐ ωc ∂couplingMeasure B Ψ₀,
      IsValidArrivalSeq (fun k ↦ B.T k ωc.1) ∧
        (∀ k, 0 < B.S k ωc.1) ∧ (∀ k, 0 < tildeS k ωc) := by
  have := B.isProb
  have := B.hH
  have hprobΨ₀ := isProbabilityMeasure_psi0 B hΨ₀
  have hposΨ₀ := psi0_Iic_zero B hΨ₀
  have := isProbabilityMeasure_couplingAuxMeasure (H := H) Ψ₀
  have := isProbabilityMeasure_couplingMeasure B Ψ₀
  have hfst : QuasiMeasurePreserving Prod.fst (couplingMeasure B Ψ₀) B.P := by
    rw [couplingMeasure_def]
    exact Measure.quasiMeasurePreserving_fst
  have h1 : ∀ᵐ ωc ∂couplingMeasure B Ψ₀, IsValidArrivalSeq (fun k ↦ B.T k ωc.1) :=
    hfst.ae B.hT_valid
  have h2 : ∀ᵐ ωc ∂couplingMeasure B Ψ₀, ∀ k, 0 < B.S k ωc.1 :=
    hfst.ae B.ae_pos_S
  have h3 : ∀ᵐ ωc ∂couplingMeasure B Ψ₀, ∀ k, 0 < tildeS k ωc := by
    rw [ae_all_iff]; intro k
    rw [ae_iff, show {ωc : CouplingSpace Ω YType | ¬ 0 < tildeS k ωc} =
      Set.univ ∩ tildeS k ⁻¹' Set.Iic 0 by ext ωc; simp]
    rw [couplingMeasure_inter_tildeS_eq_mul B Ψ₀ k MeasurableSet.univ measurableSet_Iic,
      hposΨ₀, mul_zero]
  filter_upwards [h1, h2, h3] with ωc hτ hS hSt
  exact ⟨hτ, hS, hSt⟩

/-! ### Part 2: Uncontrolled Join Counting & Index (`SyS.tex`, lines 1459, 1565) -/

/-- Number $M(T_n-)$ of customers strictly before arrival index $n$ who join the uncontrolled
queue `B`. -/
def uncontrolledJoinCount (B : BaselineModel Ω YType H Ψ Φ x) (ω : Ω) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun j ↦ B.joinDec j ω).card

theorem uncontrolledJoinCount_def (B : BaselineModel Ω YType H Ψ Φ x) :
    uncontrolledJoinCount B = fun ω n ↦
      ((Finset.range n).filter fun j ↦ B.joinDec j ω).card := by rfl

@[simp, grind =] theorem uncontrolledJoinCount_apply (B : BaselineModel Ω YType H Ψ Φ x)
    (ω : Ω) (n : ℕ) :
    uncontrolledJoinCount B ω n = ((Finset.range n).filter fun j ↦ B.joinDec j ω).card := by rfl

theorem uncontrolledJoinCount_zero (B : BaselineModel Ω YType H Ψ Φ x) (ω : Ω) :
    uncontrolledJoinCount B ω 0 = 0 := by simp

theorem uncontrolledJoinCount_succ (B : BaselineModel Ω YType H Ψ Φ x) (ω : Ω) (n : ℕ) :
    uncontrolledJoinCount B ω (n + 1) =
      uncontrolledJoinCount B ω n + if B.joinDec n ω then 1 else 0 := by
  rw [uncontrolledJoinCount_apply, Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp), uncontrolledJoinCount_apply]
  · rw [add_zero, uncontrolledJoinCount_apply]

theorem monotone_uncontrolledJoinCount (B : BaselineModel Ω YType H Ψ Φ x) (ω : Ω) :
    Monotone (uncontrolledJoinCount B ω) :=
  fun _ _ hmn ↦ Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hmn))

theorem uncontrolledJoinCount_le (B : BaselineModel Ω YType H Ψ Φ x) (ω : Ω) (n : ℕ) :
    uncontrolledJoinCount B ω n ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

@[fun_prop] theorem measurable_uncontrolledJoinCount (B : BaselineModel Ω YType H Ψ Φ x)
    (n : ℕ) : Measurable (fun ω ↦ uncontrolledJoinCount B ω n) := by
  induction n with
  | zero => simp only [uncontrolledJoinCount_zero]; exact measurable_const
  | succ m ih =>
    rw [show (fun ω ↦ uncontrolledJoinCount B ω (m + 1)) =
      fun ω ↦ uncontrolledJoinCount B ω m + if B.joinDec m ω then 1 else 0 from
      funext fun ω ↦ uncontrolledJoinCount_succ B ω m]
    exact ih.add (Measurable.ite
      ((B.measurable_joinDec m) (MeasurableSet.singleton true)) measurable_const measurable_const)

/-- Arrival index $n_k$ of the $(k + 1)$-th customer (`0`-indexed $k \in \mathbb{N}$) who joins the
uncontrolled queue `B`, defined as `sInf {l : ℕ | k + 1 ≤ uncontrolledJoinCount B ω (l + 1)}`. -/
noncomputable def kthUncontrolledJoinIdx (B : BaselineModel Ω YType H Ψ Φ x)
    (ω : Ω) (k : ℕ) : ℕ :=
  sInf {l : ℕ | k + 1 ≤ uncontrolledJoinCount B ω (l + 1)}

theorem kthUncontrolledJoinIdx_def (B : BaselineModel Ω YType H Ψ Φ x) :
    kthUncontrolledJoinIdx B = fun ω k ↦
      sInf {l : ℕ | k + 1 ≤ uncontrolledJoinCount B ω (l + 1)} := by rfl

theorem kthUncontrolledJoinIdx_apply (B : BaselineModel Ω YType H Ψ Φ x) (ω : Ω) (k : ℕ) :
    kthUncontrolledJoinIdx B ω k =
      sInf {l : ℕ | k + 1 ≤ uncontrolledJoinCount B ω (l + 1)} := by rfl

/-- When $k < M(T_n-)$, the $(k + 1)$-th uncontrolled join index satisfies $n_k < n$. -/
theorem kthUncontrolledJoinIdx_lt (B : BaselineModel Ω YType H Ψ Φ x) (ω : Ω) {n k : ℕ}
    (hk : k < uncontrolledJoinCount B ω n) :
    kthUncontrolledJoinIdx B ω k < n := by
  cases n with
  | zero => simp at hk
  | succ m =>
    rw [kthUncontrolledJoinIdx_apply]
    exact Nat.lt_succ_of_le (Nat.sInf_le (s := {l : ℕ | k + 1 ≤ uncontrolledJoinCount B ω (l + 1)})
      (Nat.succ_le_of_lt hk))

private lemma kthUncontrolledJoinIdx_spec (B : BaselineModel Ω YType H Ψ Φ x) (ω : Ω) {n k : ℕ}
    (hk : k < uncontrolledJoinCount B ω n) :
    uncontrolledJoinCount B ω (kthUncontrolledJoinIdx B ω k) = k ∧
      B.joinDec (kthUncontrolledJoinIdx B ω k) ω = true := by
  cases n with
  | zero => simp at hk
  | succ m =>
    set S := {l : ℕ | k + 1 ≤ uncontrolledJoinCount B ω (l + 1)}
    have hmem : sInf S ∈ S := Nat.sInf_mem ⟨m, Nat.succ_le_of_lt hk⟩
    have hle : uncontrolledJoinCount B ω (sInf S) ≤ k := by
      cases hl : sInf S with
      | zero => simp
      | succ r =>
        by_contra! hgt
        exact not_le_of_gt (hl ▸ lt_add_one r : r < sInf S) (Nat.sInf_le (Nat.succ_le_of_lt hgt))
    change uncontrolledJoinCount B ω (sInf S) = k ∧ B.joinDec (sInf S) ω = true
    have hsucc : k + 1 ≤ uncontrolledJoinCount B ω (sInf S + 1) := hmem
    rw [uncontrolledJoinCount_succ] at hsucc
    cases hdec : B.joinDec (sInf S) ω
    · rw [hdec] at hsucc; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hsucc; omega
    · rw [hdec] at hsucc; simp only [↓reduceIte] at hsucc; exact ⟨by omega, rfl⟩

/-- When $k < M(T_n-)$, customer `kthUncontrolledJoinIdx B ω k` joins the uncontrolled queue. -/
theorem joinDec_kthUncontrolledJoinIdx (B : BaselineModel Ω YType H Ψ Φ x) (ω : Ω) {n k : ℕ}
    (hk : k < uncontrolledJoinCount B ω n) :
    B.joinDec (kthUncontrolledJoinIdx B ω k) ω = true :=
  (kthUncontrolledJoinIdx_spec B ω hk).2

/-- When $k < M(T_n-)$, exactly $k$ customers joined strictly before `kthUncontrolledJoinIdx`. -/
theorem uncontrolledJoinCount_kthUncontrolledJoinIdx (B : BaselineModel Ω YType H Ψ Φ x)
    (ω : Ω) {n k : ℕ} (hk : k < uncontrolledJoinCount B ω n) :
    uncontrolledJoinCount B ω (kthUncontrolledJoinIdx B ω k) = k :=
  (kthUncontrolledJoinIdx_spec B ω hk).1

/-- Exact causal characterization of `{kthUncontrolledJoinIdx B ω k = l ∧ k < M(T_n-)}` for
$l < n$. -/
theorem kthUncontrolledJoinIdx_eq_iff_of_lt (B : BaselineModel Ω YType H Ψ Φ x) (ω : Ω)
    {n k l : ℕ} (hl : l < n) :
    (kthUncontrolledJoinIdx B ω k = l ∧ k < uncontrolledJoinCount B ω n) ↔
      (uncontrolledJoinCount B ω l = k ∧ B.joinDec l ω = true) := by
  refine ⟨fun ⟨heq, hk⟩ ↦ heq ▸ kthUncontrolledJoinIdx_spec B ω hk, fun ⟨hcnt, hdec⟩ ↦ ?_⟩
  have hl1 : uncontrolledJoinCount B ω (l + 1) = k + 1 := by
    rw [uncontrolledJoinCount_succ, hcnt, hdec]; simp
  have hk_lt : k < uncontrolledJoinCount B ω n := by
    have hmono : uncontrolledJoinCount B ω (l + 1) ≤ uncontrolledJoinCount B ω n :=
      monotone_uncontrolledJoinCount B ω hl
    omega
  refine ⟨le_antisymm ?_ ?_, hk_lt⟩
  · rw [kthUncontrolledJoinIdx_apply]
    exact Nat.sInf_le hl1.symm.le
  · rw [kthUncontrolledJoinIdx_apply]
    refine le_csInf ⟨l, hl1.symm.le⟩ fun l' hl' ↦ ?_
    by_contra! hlt
    have hle : uncontrolledJoinCount B ω (l' + 1) ≤ k :=
      hcnt ▸ monotone_uncontrolledJoinCount B ω (Nat.succ_le_of_lt hlt)
    exact not_lt_of_ge hle hl'

/-- Strict monotonicity of `kthUncontrolledJoinIdx B ω` on `{k | k < uncontrolledJoinCount B ω n}`.
-/
theorem strictMonoOn_kthUncontrolledJoinIdx (B : BaselineModel Ω YType H Ψ Φ x)
    (ω : Ω) (n : ℕ) :
    StrictMonoOn (kthUncontrolledJoinIdx B ω) {k : ℕ | k < uncontrolledJoinCount B ω n} := by
  intro k₁ hk₁ k₂ hk₂ hlt
  by_contra! hge
  have hle := monotone_uncontrolledJoinCount B ω hge
  rw [uncontrolledJoinCount_kthUncontrolledJoinIdx B ω hk₁,
    uncontrolledJoinCount_kthUncontrolledJoinIdx B ω hk₂] at hle
  exact not_lt_of_ge hle hlt

/-- Reindexing identity expressing the sum of uncontrolled jumps before $n$ over the ordered
indices of joining customers. -/
theorem sum_range_jump_eq_sum_kthUncontrolledJoinIdx (B : BaselineModel Ω YType H Ψ Φ x)
    (ω : Ω) (n : ℕ) :
    ∑ j ∈ Finset.range n, B.jump j ω =
      ∑ r ∈ Finset.range (uncontrolledJoinCount B ω n),
        max (B.S (kthUncontrolledJoinIdx B ω r) ω) 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, BaselineModel.jump_apply, uncontrolledJoinCount_succ]
    cases hdec : B.joinDec m ω
    · simp
    · simp only [↓reduceIte, Finset.sum_range_succ]
      have hm_eq : kthUncontrolledJoinIdx B ω (uncontrolledJoinCount B ω m) = m :=
        ((kthUncontrolledJoinIdx_eq_iff_of_lt B ω (lt_add_one m)).mpr ⟨rfl, hdec⟩).1
      rw [hm_eq]

/-! ### Part 3: Algebraic `zeroHitTime` Test & Coupled Controlled Primitives -/

/-- Finite algebraic characterization of `(τ n : ℝ≥0∞) ≤ zeroHitTime (workloadPath x τ u)` on
valid arrival sequences and nonnegative jump sequences: the workload stays strictly positive on
$[0, \tau_n)$ iff $\tau_0 \le x$ and every inter-arrival gap $\tau_{j+1} - \tau_j$ ($j < n$) is at
most `postJumpWorkload x τ u j`. -/
theorem le_zeroHitTime_workloadPath_iff {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0}
    (hτ : IsValidArrivalSeq τ) {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (n : ℕ) :
    (τ n : ℝ≥0∞) ≤ zeroHitTime (workloadPath x τ u) ↔
      (τ 0 : ℝ) ≤ x ∧
        ∀ j : Fin n, (τ (j.1 + 1) : ℝ) - (τ j.1 : ℝ) ≤ postJumpWorkload x τ u j.1 := by
  rw [le_zeroHitTime_iff_forall_lt_pos]
  refine ⟨fun hpos ↦ ⟨?_, fun j ↦ ?_⟩, fun ⟨h0, hj⟩ s hs ↦ ?_⟩
  · by_contra! hlt
    let s : ℝ≥0 := ⟨x, hx⟩
    have hs0 : s < τ 0 := NNReal.coe_lt_coe.mp hlt
    have hsn : s < τ n := hs0.trans_le (hτ.strictMono.monotone (Nat.zero_le n))
    have hp := hpos s hsn
    rw [workloadPath_of_lt_first hx hτ hu hs0] at hp
    change 0 < max (x - x) 0 at hp
    simp at hp
  · by_contra! hlt
    let s : ℝ≥0 := τ j.1 + ⟨postJumpWorkload x τ u j.1, postJumpWorkload_nonneg x τ (hu j.1)⟩
    have hs1 : s < τ (j.1 + 1) := NNReal.coe_lt_coe.mp (by
      change (τ j.1 : ℝ) + postJumpWorkload x τ u j.1 < (τ (j.1 + 1) : ℝ); linarith)
    have hsn : s < τ n := hs1.trans_le (hτ.strictMono.monotone (Nat.succ_le_of_lt j.2))
    have hp := hpos s hsn
    rw [workloadPath_of_mem_Ico hx hτ hu le_self_add hs1] at hp
    have hsub : (s : ℝ) - (τ j.1 : ℝ) = postJumpWorkload x τ u j.1 := by
      change ((τ j.1 : ℝ) + postJumpWorkload x τ u j.1) - (τ j.1 : ℝ) = _; ring
    rw [hsub, sub_self, max_self] at hp
    exact lt_irrefl 0 hp
  · cases hk : arrivalCountSeq τ s with
    | zero =>
      have hs0 : s < τ 0 := (arrivalCountSeq_eq_zero_iff hτ).mp hk
      rw [workloadPath_of_lt_first hx hτ hu hs0]
      exact lt_max_of_lt_left (by linarith [NNReal.coe_lt_coe.mpr hs0])
    | succ m =>
      rcases (arrivalCountSeq_eq_succ_iff hτ).mp hk with ⟨h1, h2⟩
      have hmn : m < n := by
        by_contra! hnm
        exact not_le_of_gt hs ((hτ.strictMono.monotone hnm).trans h1)
      rw [workloadPath_of_mem_Ico hx hτ hu h1 h2]
      exact lt_max_of_lt_left (by linarith [hj ⟨m, hmn⟩, NNReal.coe_lt_coe.mpr h2])

/-- Prefix congruence of `(τ n : ℝ≥0∞) ≤ zeroHitTime (workloadPath x τ u)` in $u_{0..n-1}$. -/
theorem le_zeroHitTime_workloadPath_congr {x : ℝ} (hx : 0 ≤ x) {τ : ℕ → ℝ≥0}
    (hτ : IsValidArrivalSeq τ) {u₁ u₂ : ℕ → ℝ} (hu₁ : ∀ k, 0 ≤ u₁ k) (hu₂ : ∀ k, 0 ≤ u₂ k)
    {n : ℕ} (hu : ∀ j < n, u₁ j = u₂ j) :
    ((τ n : ℝ≥0∞) ≤ zeroHitTime (workloadPath x τ u₁)) ↔
      ((τ n : ℝ≥0∞) ≤ zeroHitTime (workloadPath x τ u₂)) := by
  rw [le_zeroHitTime_workloadPath_iff hx hτ hu₁, le_zeroHitTime_workloadPath_iff hx hτ hu₂]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  rw [postJumpWorkload_congr x (fun _ _ ↦ rfl) (fun k hk ↦ hu k (Nat.lt_of_le_of_lt hk j.2))]

private def padJumpPrefix {n : ℕ} (uFin : Fin n → ℝ) : ℕ → ℝ :=
  fun j ↦ if hj : j < n then max (uFin ⟨j, hj⟩) 0 else 0

private lemma padJumpPrefix_nonneg {n : ℕ} (uFin : Fin n → ℝ) (k : ℕ) :
    0 ≤ padJumpPrefix uFin k := by
  by_cases hk : k < n <;> simp [padJumpPrefix, hk]

private lemma measurable_padJumpPrefix (n : ℕ) :
    Measurable (padJumpPrefix (n := n)) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  by_cases hj : j < n
  · rw [show (fun f : Fin n → ℝ ↦ padJumpPrefix f j) =
      fun f ↦ max (f ⟨j, hj⟩) 0 from funext fun _ ↦ by simp [padJumpPrefix, hj]]
    exact (measurable_pi_apply (⟨j, hj⟩ : Fin n)).max measurable_const
  · rw [show (fun f : Fin n → ℝ ↦ padJumpPrefix f j) =
      fun _ ↦ (0 : ℝ) from funext fun _ ↦ by simp [padJumpPrefix, hj]]
    exact measurable_const

private noncomputable def cplStepTuple (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (ωc : CouplingSpace Ω YType) (n : ℕ)
    (hist : Fin n → YType × ℝ × Bool × Bool × ℝ) :
    YType × ℝ × Bool × Bool × ℝ := by
  classical
  let τ : ℕ → ℝ≥0 := fun k ↦ B.T k ωc.1
  let uPrev : Fin n → ℝ := fun k ↦ (hist k).2.2.2.2
  let kJoin : ℕ := ((Finset.univ : Finset (Fin n)).filter fun k ↦
    (hist k).2.2.2.1 && (hist k).2.2.1).card
  let mJoin : ℕ := uncontrolledJoinCount B ωc.1 n
  let alive : Prop := IsValidArrivalSeq τ ∧
    (τ n : ℝ≥0∞) ≤ zeroHitTime (workloadPath x τ (padJumpPrefix uPrev))
  let y_n : YType := if alive ∧ mJoin = kJoin then B.Y n ωc.1 else tildeY n ωc
  let j_n : Bool := g n (τ, truncatedWorkloadFromPrefix x n (τ, uPrev), hatZ n ωc)
  let wPre : ℝ := preJumpWorkload x τ (padJumpPrefix uPrev) n
  let i_n : Bool := Φ y_n (Real.toNNReal wPre)
  let s_n : ℝ :=
    if alive ∧ (i_n && j_n) = true then
      if mJoin = kJoin then B.S n ωc.1
      else if kJoin < mJoin then B.S (kthUncontrolledJoinIdx B ωc.1 kJoin) ωc.1
      else tildeS n ωc
    else tildeS n ωc
  let u_n : ℝ := if i_n && j_n then max s_n 0 else 0
  exact (y_n, s_n, j_n, i_n, u_n)

private noncomputable def cplHist (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (ωc : CouplingSpace Ω YType) : (n : ℕ) → Fin n → YType × ℝ × Bool × Bool × ℝ
  | 0 => Fin.elim0
  | n + 1 =>
    let hist := cplHist B g ωc n
    Fin.snoc hist (cplStepTuple B g ωc n hist)

/-- Coupled customer type $\hat{Y}_n$ (`SyS.tex`, equation (7)). -/
noncomputable def cplY (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (n : ℕ) (ωc : CouplingSpace Ω YType) : YType :=
  (cplHist B g ωc (n + 1) (Fin.last n)).1

/-- Coupled potential service requirement $\hat{S}_n$ (`SyS.tex`, equation (8)). -/
noncomputable def cplS (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (n : ℕ) (ωc : CouplingSpace Ω YType) : ℝ :=
  (cplHist B g ωc (n + 1) (Fin.last n)).2.1

/-- Coupled dispatcher admission decision $\hat{J}_n$. -/
noncomputable def cplJ (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (n : ℕ) (ωc : CouplingSpace Ω YType) : Bool :=
  (cplHist B g ωc (n + 1) (Fin.last n)).2.2.1

/-- Coupled customer joining decision $\hat{I}_n$. -/
noncomputable def cplI (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (n : ℕ) (ωc : CouplingSpace Ω YType) : Bool :=
  (cplHist B g ωc (n + 1) (Fin.last n)).2.2.2.1

/-- Coupled controlled workload jump $\hat{u}_n = \mathbf{1}_{\hat{I}_n \wedge \hat{J}_n}
\max(\hat{S}_n, 0)$. -/
noncomputable def cplJump (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (n : ℕ) (ωc : CouplingSpace Ω YType) : ℝ :=
  (cplHist B g ωc (n + 1) (Fin.last n)).2.2.2.2

/-- Number of customers strictly before arrival index $n$ who join the coupled controlled queue. -/
noncomputable def cplJoinCount (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (ωc : CouplingSpace Ω YType) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun j ↦ cplI B g j ωc && cplJ B g j ωc).card

/-- Unabsorbed indicator event strictly before arrival $n$ along the coupled controlled path. -/
def cplAlive (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (n : ℕ) (ωc : CouplingSpace Ω YType) : Prop :=
  IsValidArrivalSeq (fun k ↦ B.T k ωc.1) ∧
    (B.T n ωc.1 : ℝ≥0∞) ≤ zeroHitTime (workloadPath x (fun k ↦ B.T k ωc.1)
      (padJumpPrefix (fun k : Fin n ↦ cplJump B g k.1 ωc)))

private lemma cplHist_succ_last (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (ωc : CouplingSpace Ω YType) (n : ℕ) :
    cplHist B g ωc (n + 1) (Fin.last n) = cplStepTuple B g ωc n (cplHist B g ωc n) := by
  simp [cplHist]

private lemma cplHist_apply (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (ωc : CouplingSpace Ω YType) (n : ℕ) (k : Fin n) :
    cplHist B g ωc n k =
      (cplY B g k.1 ωc, cplS B g k.1 ωc, cplJ B g k.1 ωc, cplI B g k.1 ωc, cplJump B g k.1 ωc) := by
  induction n with
  | zero => exact k.elim0
  | succ m ih =>
    rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
    · simp only [cplHist, Fin.snoc_castSucc]; exact ih i
    · rfl

private lemma cplHist_eq_fun (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (ωc : CouplingSpace Ω YType) (n : ℕ) :
    cplHist B g ωc n = fun k : Fin n ↦
      (cplY B g k.1 ωc, cplS B g k.1 ωc, cplJ B g k.1 ωc, cplI B g k.1 ωc, cplJump B g k.1 ωc) :=
  funext (cplHist_apply B g ωc n)

private lemma card_univ_fin_filter_eq_range (P : ℕ → Bool) (n : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter fun k : Fin n ↦ P k.1).card =
      ((Finset.range n).filter fun j ↦ P j).card := by
  rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
  congr 1
  ext j
  simp [Fin.exists_iff, and_comm]

theorem cplJoinCount_zero (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) (ωc : CouplingSpace Ω YType) :
    cplJoinCount B g ωc 0 = 0 := by simp [cplJoinCount]

theorem cplJoinCount_succ (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (ωc : CouplingSpace Ω YType) (n : ℕ) :
    cplJoinCount B g ωc (n + 1) =
      cplJoinCount B g ωc n + if cplI B g n ωc && cplJ B g n ωc then 1 else 0 := by
  simp only [cplJoinCount, Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

theorem monotone_cplJoinCount (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) (ωc : CouplingSpace Ω YType) :
    Monotone (cplJoinCount B g ωc) :=
  fun _ _ hmn ↦ Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hmn))

/-- Explicit step formula for `cplY`. -/
theorem cplY_eq (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (n : ℕ) (ωc : CouplingSpace Ω YType) :
    cplY B g n ωc = by
      classical
      exact if cplAlive B g n ωc ∧ uncontrolledJoinCount B ωc.1 n = cplJoinCount B g ωc n
        then B.Y n ωc.1 else tildeY n ωc := by
  classical
  change (cplHist B g ωc (n + 1) (Fin.last n)).1 = _
  rw [cplHist_succ_last, cplHist_eq_fun]
  dsimp only [cplStepTuple, cplAlive, cplJoinCount]
  rw [card_univ_fin_filter_eq_range (fun j ↦ cplI B g j ωc && cplJ B g j ωc) n]
  congr 1

/-- Explicit step formula for `cplJ`. -/
theorem cplJ_eq_prefix (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (n : ℕ) (ωc : CouplingSpace Ω YType) :
    cplJ B g n ωc = g n ((fun k ↦ B.T k ωc.1),
      truncatedWorkloadFromPrefix x n ((fun k ↦ B.T k ωc.1), fun k : Fin n ↦ cplJump B g k.1 ωc),
      hatZ n ωc) := by
  change (cplHist B g ωc (n + 1) (Fin.last n)).2.2.1 = _
  rw [cplHist_succ_last, cplHist_eq_fun]
  rfl

private lemma cplI_eq_prefix (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (n : ℕ) (ωc : CouplingSpace Ω YType) :
    cplI B g n ωc = Φ (cplY B g n ωc) (Real.toNNReal (preJumpWorkload x
      (fun k ↦ B.T k ωc.1) (padJumpPrefix (fun k : Fin n ↦ cplJump B g k.1 ωc)) n)) := by
  simp only [cplI, cplY, cplHist_succ_last]
  rw [cplHist_eq_fun]
  rfl

/-- Explicit step formula for `cplS`. -/
theorem cplS_eq (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (n : ℕ) (ωc : CouplingSpace Ω YType) :
    cplS B g n ωc = by
      classical
      exact if cplAlive B g n ωc ∧ (cplI B g n ωc && cplJ B g n ωc) = true then
        if uncontrolledJoinCount B ωc.1 n = cplJoinCount B g ωc n then B.S n ωc.1
        else if cplJoinCount B g ωc n < uncontrolledJoinCount B ωc.1 n then
          B.S (kthUncontrolledJoinIdx B ωc.1 (cplJoinCount B g ωc n)) ωc.1
        else tildeS n ωc
      else tildeS n ωc := by
  classical
  have hI : cplI B g n ωc = (cplStepTuple B g ωc n (cplHist B g ωc n)).2.2.2.1 := by
    simp [cplI, cplHist_succ_last]
  have hJ : cplJ B g n ωc = (cplStepTuple B g ωc n (cplHist B g ωc n)).2.2.1 := by
    simp [cplJ, cplHist_succ_last]
  change (cplHist B g ωc (n + 1) (Fin.last n)).2.1 = _
  rw [cplHist_succ_last, hI, hJ]
  dsimp only [cplStepTuple]
  simp_rw [cplHist_apply]
  dsimp only [cplAlive, cplJoinCount]
  simp_rw [card_univ_fin_filter_eq_range (fun j ↦ cplI B g j ωc && cplJ B g j ωc) n]
  congr 1

/-- Explicit step formula for `cplJump`. -/
theorem cplJump_eq_step (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (n : ℕ) (ωc : CouplingSpace Ω YType) :
    cplJump B g n ωc = if cplI B g n ωc && cplJ B g n ωc then max (cplS B g n ωc) 0 else 0 := by
  simp only [cplJump, cplI, cplJ, cplS, cplHist_succ_last, cplStepTuple]

theorem cplJump_nonneg (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (n : ℕ) (ωc : CouplingSpace Ω YType) :
    0 ≤ cplJump B g n ωc := by
  rw [cplJump_eq_step]
  split_ifs <;> [exact le_max_right _ 0; exact le_rfl]

/-- Agreement of `cplI` and `cplJump` with the canonical `ctrlJoinRec` and `ctrlJumpRec` recursions
on `(B.T, cplY, cplS, cplJ)`. -/
theorem cplI_and_cplJump_eq_ctrlRec (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (n : ℕ) (ωc : CouplingSpace Ω YType) :
    cplI B g n ωc = ctrlJoinRec x Φ (fun k ↦ B.T k ωc.1) (fun k ↦ cplY B g k ωc)
        (fun k ↦ cplS B g k ωc) (fun k ↦ cplJ B g k ωc) n ∧
      cplJump B g n ωc = ctrlJumpRec x Φ (fun k ↦ B.T k ωc.1) (fun k ↦ cplY B g k ωc)
        (fun k ↦ cplS B g k ωc) (fun k ↦ cplJ B g k ωc) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hI : cplI B g n ωc = ctrlJoinRec x Φ (fun k ↦ B.T k ωc.1) (fun k ↦ cplY B g k ωc)
        (fun k ↦ cplS B g k ωc) (fun k ↦ cplJ B g k ωc) n := by
      rw [cplI_eq_prefix, ctrlJoinRec_eq]
      congr 2
      exact preJumpWorkload_congr x (fun _ _ ↦ rfl) fun j hj ↦ by
        simp only [padJumpPrefix, hj, ↓reduceDIte, max_eq_left (cplJump_nonneg B g j ωc)]
        exact (ih j hj).2
    refine ⟨hI, ?_⟩
    rw [cplJump_eq_step, ctrlJumpRec_apply, hI]

theorem cplI_eq_ctrlJoinRec (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (n : ℕ) (ωc : CouplingSpace Ω YType) :
    cplI B g n ωc = ctrlJoinRec x Φ (fun k ↦ B.T k ωc.1) (fun k ↦ cplY B g k ωc)
      (fun k ↦ cplS B g k ωc) (fun k ↦ cplJ B g k ωc) n :=
  (cplI_and_cplJump_eq_ctrlRec B g n ωc).1

theorem cplJump_eq_ctrlJumpRec (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (n : ℕ) (ωc : CouplingSpace Ω YType) :
    cplJump B g n ωc = ctrlJumpRec x Φ (fun k ↦ B.T k ωc.1) (fun k ↦ cplY B g k ωc)
      (fun k ↦ cplS B g k ωc) (fun k ↦ cplJ B g k ωc) n :=
  (cplI_and_cplJump_eq_ctrlRec B g n ωc).2

theorem cplJ_eq_truncateBefore (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (n : ℕ) (ωc : CouplingSpace Ω YType) :
    cplJ B g n ωc = g n ((fun k ↦ B.T k ωc.1),
      truncateBefore (B.T n ωc.1)
        (workloadPath x (fun k ↦ B.T k ωc.1) (fun k ↦ cplJump B g k ωc)),
      hatZ n ωc) := by
  rw [cplJ_eq_prefix,
    truncateBefore_workloadPath_eq_truncatedWorkloadFromPrefix x
      (fun k ↦ B.T k ωc.1) (fun k ↦ cplJump_nonneg B g k ωc) n]

theorem cplJ_eq_ctrlPolicyAdmRec (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (n : ℕ) (ωc : CouplingSpace Ω YType) :
    cplJ B g n ωc = ctrlPolicyAdmRec x Φ g (fun k ↦ B.T k ωc.1) (fun k ↦ cplY B g k ωc)
      (fun k ↦ cplS B g k ωc) (fun k ↦ hatZ k ωc) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [cplJ_eq_prefix, ctrlPolicyAdmRec_eq,
      truncateBefore_workloadPath_eq_truncatedWorkloadFromPrefix x (fun k ↦ B.T k ωc.1)
        (ctrlJumpRec_nonneg x Φ _ _ _ _) n]
    refine congrArg
      (fun uPrev : Fin n → ℝ ↦
        g n ((fun k ↦ B.T k ωc.1), truncatedWorkloadFromPrefix x n ((fun k ↦ B.T k ωc.1), uPrev),
          hatZ n ωc))
      (funext fun k ↦ ?_)
    rw [cplJump_eq_ctrlJumpRec]
    exact ctrlJumpRec_congr x Φ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      fun m hm ↦ ih m (Nat.lt_of_le_of_lt hm k.2)

/-- Equivalent characterization of `cplAlive` in terms of the full coupled `workloadPath`. -/
theorem cplAlive_iff_full (B : BaselineModel Ω YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (n : ℕ) (ωc : CouplingSpace Ω YType) :
    cplAlive B g n ωc ↔ IsValidArrivalSeq (fun k ↦ B.T k ωc.1) ∧
      (B.T n ωc.1 : ℝ≥0∞) ≤
        zeroHitTime (workloadPath x (fun k ↦ B.T k ωc.1) (fun k ↦ cplJump B g k ωc)) := by
  refine and_congr_right fun hτ ↦ ?_
  exact le_zeroHitTime_workloadPath_congr B.hx.le hτ
    (padJumpPrefix_nonneg _) (fun k ↦ cplJump_nonneg B g k ωc) fun j hj ↦ by
      simp [padJumpPrefix, hj, max_eq_left (cplJump_nonneg B g j ωc)]

end CouplingSpaceAPI

end Papers.arxiv_2607_29439
