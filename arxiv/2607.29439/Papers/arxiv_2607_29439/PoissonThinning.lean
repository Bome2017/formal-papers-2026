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

public import Papers.arxiv_2607_29439.Examples
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Renewal.Restart.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Impatient FCFS Queue (`M_t / G(Ψ) / 1 + H(Ψ)`), Lewis–Shedler Thinning, and Poisson Restart

Formalization of Section 4.1 of `arXiv:2607.29439` (`SyS.tex`, lines 932–968) together with the
homogeneous Poisson arrival construction and memoryless renewal-restart factorization needed for
the counterexamples in Sections 4.2–4.4.

## Main declarations

- `impatientJoinRule`, `measurable_uncurry_impatientJoinRule`, `antitone_impatientJoinRule_right`,
  `monotone_impatientJoinRule_left`.
- `isValidArrivalSeq_arrival_of_pos_tendsto`, `arrivalCountSeq_arrival_eq_renewalCountNat`,
  `ae_isValidArrivalSeq_arrival_of_exp`.
- `ImpatientSpace`, `impatientMeasure`, `impatientBaselineModel`, `impatientControlledModel`,
  `ae_admitAll_impatientControlledModel_const`, `ae_workload_eq_baseline_of_const_rate`.
- `map_renewalRestart_shiftedMarks_restrict_prefix_count`,
  `indepFun_renewalRestart_shiftedMarks_of_prefix`.

## Source correspondence

References point to `SyS.tex` (`arXiv:2607.29439v1`):
- Definition 2 (, `SyS.tex`, lines 932–958): `impatientJoinRule`,
  `impatientBaselineModel`, `impatientControlledModel`.
- Remark 7 (`SyS.tex`, lines 960–963): `ae_admitAll_impatientControlledModel_const`,
  `ae_workload_eq_baseline_of_const_rate`.
- Remark 8 (`SyS.tex`, lines 965–968): `antitone_impatientJoinRule_right`,
  `monotone_impatientJoinRule_left`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_29439

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Part 1: Impatient FCFS Joining Rule (`SyS.tex`, line 941 and Remark 8) -/

/-- Impatient FCFS joining rule $\Phi(y, w) = \mathbf{1}_{w \le y}$ (`SyS.tex`, line 941). -/
noncomputable def impatientJoinRule (y : ℝ) (w : ℝ≥0) : Bool := decide ((w : ℝ) ≤ y)

theorem impatientJoinRule_def :
    impatientJoinRule = fun (y : ℝ) (w : ℝ≥0) ↦ decide ((w : ℝ) ≤ y) := by rfl

@[simp, grind =] theorem impatientJoinRule_apply (y : ℝ) (w : ℝ≥0) :
    impatientJoinRule y w = decide ((w : ℝ) ≤ y) := by rfl

/-- Joint Borel measurability of `impatientJoinRule`. -/
@[fun_prop] theorem measurable_uncurry_impatientJoinRule :
    Measurable (Function.uncurry impatientJoinRule) := by
  have hset : MeasurableSet {p : ℝ × ℝ≥0 | (p.2 : ℝ) ≤ p.1} :=
    measurableSet_le (NNReal.continuous_coe.measurable.comp measurable_snd) measurable_fst
  have heq : Function.uncurry impatientJoinRule =
      {p : ℝ × ℝ≥0 | (p.2 : ℝ) ≤ p.1}.piecewise (fun _ ↦ true) (fun _ ↦ false) := by
    ext p; by_cases hp : (p.2 : ℝ) ≤ p.1 <;> simp [Function.uncurry, hp]
  rw [heq]
  exact Measurable.piecewise hset measurable_const measurable_const

/-- **Remark 8 (`SyS.tex`, lines 965–968)**: for fixed customer patience threshold $y$, the FCFS
joining decision `impatientJoinRule y` is antitone (nonincreasing) in the observed pre-arrival
workload $w$. -/
theorem antitone_impatientJoinRule_right (y : ℝ) : Antitone (impatientJoinRule y) := by
  intro w₁ w₂ hw
  simp only [impatientJoinRule_apply]
  by_cases h₂ : (w₂ : ℝ) ≤ y
  · have h₁ : (w₁ : ℝ) ≤ y := (NNReal.coe_le_coe.mpr hw).trans h₂
    simp [h₁, h₂]
  · simp [h₂]

/-- For fixed observed pre-arrival workload $w$, `impatientJoinRule · w` is monotone in patience
threshold $y$. -/
theorem monotone_impatientJoinRule_left (w : ℝ≥0) :
    Monotone (fun y : ℝ ↦ impatientJoinRule y w) := by
  intro y₁ y₂ hy
  simp only [impatientJoinRule_apply]
  by_cases h₁ : (w : ℝ) ≤ y₁
  · have h₂ : (w : ℝ) ≤ y₂ := h₁.trans hy
    simp [h₁, h₂]
  · simp [h₁]

/-! ### Part 2: Valid Poisson Arrival Epochs from Exponential Interarrivals -/

/-- On a path with strictly positive interarrival gaps and nonexplosive partial sums, the shifted
arrival sequence `n ↦ arrival Δ (n + 1) ω` is valid (`IsValidArrivalSeq`). -/
theorem isValidArrivalSeq_arrival_of_pos_tendsto {Ω : Type*} {Δ : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hpos : ∀ n, 0 < Δ n ω) (htend : Tendsto (fun n ↦ arrival Δ n ω) atTop atTop) :
    IsValidArrivalSeq (fun n ↦ arrival Δ (n + 1) ω) := by
  rw [isValidArrivalSeq_iff]
  refine ⟨fun n ↦ ?_, strictMono_arrival_succ Δ fun n ↦ hpos (n + 1),
    htend.comp (tendsto_add_atTop_nat 1)⟩
  rw [arrival_succ]
  exact lt_of_le_of_lt zero_le (lt_add_of_pos_right (arrival Δ n ω) (hpos n))

/-- Under strictly positive interarrivals and nonexplosion, `arrivalCountSeq` of the shifted
arrivals `n ↦ arrival Δ (n + 1) ω` equals `renewalCountNat Δ t ω` for all `t : ℝ≥0`. -/
theorem arrivalCountSeq_arrival_eq_renewalCountNat {Ω : Type*} {Δ : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hpos : ∀ n, 0 < Δ n ω) (htend : Tendsto (fun n ↦ arrival Δ n ω) atTop atTop) (t : ℝ≥0) :
    arrivalCountSeq (fun n ↦ arrival Δ (n + 1) ω) t = renewalCountNat Δ t ω := by
  have hvalid := isValidArrivalSeq_arrival_of_pos_tendsto hpos htend
  cases hN : renewalCountNat Δ t ω with
  | zero =>
    have hlt : t < arrival Δ 1 ω := ((renewalCountNat_eq_iff htend).mp hN).2
    exact arrivalCountSeq_eq_zero_of_lt hvalid hlt
  | succ m =>
    rcases (renewalCountNat_eq_iff htend).mp hN with ⟨h1, h2⟩
    exact arrivalCountSeq_eq_succ_of_mem_Ico hvalid h1 h2

/-- Under i.i.d. positive-rate exponential interarrival times `Δ`, almost surely
`n ↦ arrival Δ (n + 1) ω` is a valid arrival sequence (`IsValidArrivalSeq`), all `Δ n ω` are
strictly positive, and `arrivalCountSeq` agrees with `renewalCountNat Δ t ω` for all `t`. -/
theorem ae_isValidArrivalSeq_arrival_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Δ : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (hindep : iIndepFun Δ P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (Δ n ω : ℝ)) (expMeasure r) P) :
    ∀ᵐ ω ∂P, IsValidArrivalSeq (fun n ↦ arrival Δ (n + 1) ω) ∧ (∀ n, 0 < Δ n ω) ∧
      ∀ t, arrivalCountSeq (fun n ↦ arrival Δ (n + 1) ω) t = renewalCountNat Δ t ω := by
  have hpos_all : ∀ᵐ ω ∂P, ∀ n, 0 < Δ n ω := by
    rw [ae_all_iff]
    intro n
    exact (ae_pos_of_hasLaw_expMeasure (hlaw n)).mono fun ω hω ↦ NNReal.coe_pos.mp hω
  filter_upwards [hpos_all, ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw] with ω hpos htend
  exact ⟨isValidArrivalSeq_arrival_of_pos_tendsto hpos htend, hpos,
    arrivalCountSeq_arrival_eq_renewalCountNat hpos htend⟩

/-! ### Part 3: Canonical `ImpatientQueue` Coupling (`SyS.tex`, Definition 2 & Remark 7) -/

/-- Canonical sample space `(ℕ → ℝ≥0) × (ℕ → ℝ × ℝ) × (ℕ → ℝ)` carrying i.i.d. exponential
interarrival times `Δ`, customer `(Y, S)` marks, and `Uniform(0, 1)` thinning randomizers `Z`. -/
abbrev ImpatientSpace : Type := (ℕ → ℝ≥0) × (ℕ → ℝ × ℝ) × (ℕ → ℝ)

/-- Product probability measure on `ImpatientSpace` with rate-`lam_h` exponential interarrivals,
type-service distribution `H.compProd Ψ`, and `Uniform(0, 1)` thinning randomizers. -/
noncomputable def impatientMeasure (lam_h : ℝ) (H : Measure ℝ)
    (Ψ : ProbabilityTheory.Kernel ℝ ℝ) : Measure ImpatientSpace :=
  (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure lam_h).prod
    ((Measure.infinitePi fun _ : ℕ ↦ H.compProd Ψ).prod
      (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1))

theorem impatientMeasure_def (lam_h : ℝ) (H : Measure ℝ) (Ψ : ProbabilityTheory.Kernel ℝ ℝ) :
    impatientMeasure lam_h H Ψ =
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure lam_h).prod
        ((Measure.infinitePi fun _ : ℕ ↦ H.compProd Ψ).prod
          (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1)) := by rfl

private lemma isProbabilityMeasure_impatientMeasure {lam_h : ℝ} (hlam : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] : IsProbabilityMeasure (impatientMeasure lam_h H Ψ) := by
  have : IsProbabilityMeasure (nnrealExpMeasure lam_h) :=
    isProbabilityMeasure_nnrealExpMeasure hlam
  have : IsProbabilityMeasure (uniformMeasure 0 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  rw [impatientMeasure_def]
  infer_instance

/-- Interarrival coordinate `Δ n ω = ω.1 n` on `ImpatientSpace`. -/
def impatientGap (n : ℕ) (ω : ImpatientSpace) : ℝ≥0 := ω.1 n

@[simp] theorem impatientGap_apply (n : ℕ) (ω : ImpatientSpace) :
    impatientGap n ω = ω.1 n := by rfl

/-- Arrival epoch `T n ω = arrival impatientGap (n + 1) ω` on `ImpatientSpace`. -/
noncomputable def impatientArrival (n : ℕ) (ω : ImpatientSpace) : ℝ≥0 :=
  arrival (fun k (u : ImpatientSpace) ↦ impatientGap k u) (n + 1) ω

theorem impatientArrival_def (n : ℕ) (ω : ImpatientSpace) :
    impatientArrival n ω =
      arrival (fun k (u : ImpatientSpace) ↦ impatientGap k u) (n + 1) ω := by rfl

@[simp] theorem impatientArrival_eq_sum (n : ℕ) (ω : ImpatientSpace) :
    impatientArrival n ω = ∑ i ∈ Finset.range (n + 1), ω.1 i := by
  rw [impatientArrival_def, arrival_def]
  rfl

@[fun_prop] theorem measurable_impatientGap (n : ℕ) : Measurable (impatientGap n) :=
  (measurable_pi_apply n).comp measurable_fst

@[fun_prop] theorem measurable_impatientArrival (n : ℕ) : Measurable (impatientArrival n) :=
  measurable_arrival measurable_impatientGap (n + 1)

private lemma map_snd_prod' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν] :
    (μ.prod ν).map Prod.snd = ν := by
  have hswap : ν.prod μ = (μ.prod ν).map Prod.swap := Measure.prod_swap.symm
  have hfst : (ν.prod μ).map Prod.fst = ν := Measure.fst_prod
  rwa [hswap, Measure.map_map measurable_fst measurable_swap] at hfst

private lemma hasLaw_impatientGap_all {lam_h : ℝ} (hlam : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] :
    HasLaw (fun (ω : ImpatientSpace) k ↦ impatientGap k ω)
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure lam_h)
      (impatientMeasure lam_h H Ψ) := by
  have : IsProbabilityMeasure (impatientMeasure lam_h H Ψ) :=
    isProbabilityMeasure_impatientMeasure hlam H Ψ
  have : IsProbabilityMeasure (nnrealExpMeasure lam_h) :=
    isProbabilityMeasure_nnrealExpMeasure hlam
  have : IsProbabilityMeasure (uniformMeasure 0 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  refine ⟨measurable_fst.aemeasurable, ?_⟩
  rw [impatientMeasure_def]
  exact Measure.fst_prod

theorem iIndepFun_impatientGap {lam_h : ℝ} (hlam : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] :
    iIndepFun impatientGap (impatientMeasure lam_h H Ψ) := by
  have : IsProbabilityMeasure (impatientMeasure lam_h H Ψ) :=
    isProbabilityMeasure_impatientMeasure hlam H Ψ
  have : IsProbabilityMeasure (nnrealExpMeasure lam_h) :=
    isProbabilityMeasure_nnrealExpMeasure hlam
  have hlaw := hasLaw_impatientGap_all hlam H Ψ
  have hcoord : ∀ n, HasLaw (impatientGap n) (nnrealExpMeasure lam_h)
      (impatientMeasure lam_h H Ψ) := fun n ↦
    (⟨(measurable_pi_apply n).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ nnrealExpMeasure lam_h) n⟩ :
      HasLaw (fun w : ℕ → ℝ≥0 ↦ w n) (nnrealExpMeasure lam_h)
        (Measure.infinitePi fun _ ↦ nnrealExpMeasure lam_h)).comp hlaw
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi hcoord measurable_fst.aemeasurable).mpr hlaw

theorem hasLaw_impatientGap_expMeasure {lam_h : ℝ} (hlam : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] (n : ℕ) :
    HasLaw (fun ω : ImpatientSpace ↦ (impatientGap n ω : ℝ)) (expMeasure lam_h)
      (impatientMeasure lam_h H Ψ) := by
  have : IsProbabilityMeasure (impatientMeasure lam_h H Ψ) :=
    isProbabilityMeasure_impatientMeasure hlam H Ψ
  have : IsProbabilityMeasure (nnrealExpMeasure lam_h) :=
    isProbabilityMeasure_nnrealExpMeasure hlam
  have : IsProbabilityMeasure (expMeasure lam_h) := isProbabilityMeasure_expMeasure hlam
  have hlaw_nn : HasLaw (impatientGap n) (nnrealExpMeasure lam_h)
      (impatientMeasure lam_h H Ψ) :=
    (⟨(measurable_pi_apply n).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ nnrealExpMeasure lam_h) n⟩ :
      HasLaw (fun w : ℕ → ℝ≥0 ↦ w n) (nnrealExpMeasure lam_h)
        (Measure.infinitePi fun _ ↦ nnrealExpMeasure lam_h)).comp
      (hasLaw_impatientGap_all hlam H Ψ)
  refine ⟨(NNReal.continuous_coe.measurable.comp (measurable_impatientGap n)).aemeasurable, ?_⟩
  rw [show (fun ω : ImpatientSpace ↦ (impatientGap n ω : ℝ)) =
      (NNReal.toReal : ℝ≥0 → ℝ) ∘ impatientGap n from rfl,
    ← Measure.map_map NNReal.continuous_coe.measurable (measurable_impatientGap n),
    hlaw_nn.map_eq, nnrealExpMeasure_def,
    Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
  have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[expMeasure lam_h] id :=
    (ae_pos_expMeasure lam_h).mono fun x hx ↦ Real.coe_toNNReal x hx.le
  rw [Measure.map_congr hae, Measure.map_id]

theorem ae_isValidArrivalSeq_impatientArrival {lam_h : ℝ} (hlam : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] :
    ∀ᵐ ω ∂impatientMeasure lam_h H Ψ,
      IsValidArrivalSeq (fun n ↦ impatientArrival n ω) ∧ (∀ n, 0 < impatientGap n ω) ∧
        ∀ t, arrivalCountSeq (fun n ↦ impatientArrival n ω) t =
          renewalCountNat impatientGap t ω := by
  let r : ℝ≥0 := ⟨lam_h, hlam.le⟩
  exact ae_isValidArrivalSeq_arrival_of_exp (r := r)
    (iIndepFun_impatientGap hlam H Ψ) (hasLaw_impatientGap_expMeasure hlam H Ψ)

/-- Uncontrolled baseline $\mathrm{M}/\mathrm{G}(\Psi)/1+\mathrm{H}(\Psi)$ queue on
`ImpatientSpace` with constant arrival rate `lam_h` and initial workload `x`
(`SyS.tex`, Definition 2 & natural coupling). -/
noncomputable def impatientBaselineModel (lam_h : ℝ) (hlam : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] (hΨ_pos : ∀ y : ℝ, Ψ y (Set.Iic 0) = 0)
    (x : ℝ) (hx : 0 < x) :
    BaselineModel ImpatientSpace ℝ H Ψ impatientJoinRule x :=
  have : IsProbabilityMeasure (impatientMeasure lam_h H Ψ) :=
    isProbabilityMeasure_impatientMeasure hlam H Ψ
  have : IsProbabilityMeasure (nnrealExpMeasure lam_h) :=
    isProbabilityMeasure_nnrealExpMeasure hlam
  have : IsProbabilityMeasure (uniformMeasure 0 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  let μ_Δ := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure lam_h
  let μ_YS := Measure.infinitePi fun _ : ℕ ↦ H.compProd Ψ
  let μ_Z := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
  have hlaw_snd : HasLaw (Prod.snd : ImpatientSpace → (ℕ → ℝ × ℝ) × (ℕ → ℝ))
      (μ_YS.prod μ_Z) (impatientMeasure lam_h H Ψ) :=
    ⟨measurable_snd.aemeasurable, map_snd_prod' μ_Δ (μ_YS.prod μ_Z)⟩
  have hlaw_YS : HasLaw (fun (ω : ImpatientSpace) n ↦ ((ω.2.1 n).1, (ω.2.1 n).2))
      μ_YS (impatientMeasure lam_h H Ψ) :=
    (⟨measurable_fst.aemeasurable, Measure.fst_prod⟩ :
      HasLaw Prod.fst μ_YS (μ_YS.prod μ_Z)).comp hlaw_snd
  have hind_fst_snd : IndepFun (Prod.fst : ImpatientSpace → ℕ → ℝ≥0) Prod.snd
      (impatientMeasure lam_h H Ψ) :=
    indepFun_prod measurable_id measurable_id
  have hT_all : (fun (ω : ImpatientSpace) n ↦ impatientArrival n ω) =
      (fun (w : ℕ → ℝ≥0) n ↦ arrival (fun k (u : ℕ → ℝ≥0) ↦ u k) (n + 1) w) ∘ Prod.fst :=
    funext fun ω ↦ funext fun n ↦ by rw [impatientArrival_eq_sum]; simp [arrival_def]
  have hindep_YS_T : IndepFun (fun (ω : ImpatientSpace) n ↦ ((ω.2.1 n).1, (ω.2.1 n).2))
      (fun ω n ↦ impatientArrival n ω) (impatientMeasure lam_h H Ψ) := by
    rw [hT_all]
    exact (hind_fst_snd.symm.comp measurable_fst
      (measurable_pi_iff.mpr fun n ↦
        measurable_arrival (fun k ↦ measurable_pi_apply k) (n + 1)))
  BaselineModel.ofIndepPrimitives (impatientMeasure lam_h H Ψ) hx hΨ_pos
    measurable_uncurry_impatientJoinRule impatientArrival (fun n ω ↦ (ω.2.1 n).1)
    (fun n ω ↦ (ω.2.1 n).2) measurable_impatientArrival
    (fun n ↦ measurable_fst.comp
      ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)))
    (fun n ↦ measurable_snd.comp
      ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)))
    ((ae_isValidArrivalSeq_impatientArrival hlam H Ψ).mono fun _ h ↦ h.1)
    hindep_YS_T hlaw_YS

/-- Admission-controlled $\mathrm{M}_t/\mathrm{G}(\Psi)/1+\mathrm{H}(\Psi)$ queue on
`ImpatientSpace` via Lewis–Shedler thinning of rate-`lam_h` Poisson arrivals at rate `lam t`
(`SyS.tex`, Definition 2, lines 932–958). -/
noncomputable def impatientControlledModel (lam_h : ℝ) (hlam_h : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] (hΨ_pos : ∀ y : ℝ, Ψ y (Set.Iic 0) = 0)
    (x : ℝ) (hx : 0 < x) {lam : ℝ≥0 → ℝ} (hlam : Measurable lam) :
    ControlledModel ImpatientSpace ℝ H Ψ impatientJoinRule x :=
  have : IsProbabilityMeasure (impatientMeasure lam_h H Ψ) :=
    isProbabilityMeasure_impatientMeasure hlam_h H Ψ
  have : IsProbabilityMeasure (nnrealExpMeasure lam_h) :=
    isProbabilityMeasure_nnrealExpMeasure hlam_h
  have : IsProbabilityMeasure (uniformMeasure 0 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  let μ_Δ := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure lam_h
  let μ_YS := Measure.infinitePi fun _ : ℕ ↦ H.compProd Ψ
  let μ_Z := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
  have hlaw_snd : HasLaw (Prod.snd : ImpatientSpace → (ℕ → ℝ × ℝ) × (ℕ → ℝ))
      (μ_YS.prod μ_Z) (impatientMeasure lam_h H Ψ) :=
    ⟨measurable_snd.aemeasurable, map_snd_prod' μ_Δ (μ_YS.prod μ_Z)⟩
  have hlaw_YS : HasLaw (fun (ω : ImpatientSpace) n ↦ ((ω.2.1 n).1, (ω.2.1 n).2))
      μ_YS (impatientMeasure lam_h H Ψ) :=
    (⟨measurable_fst.aemeasurable, Measure.fst_prod⟩ :
      HasLaw Prod.fst μ_YS (μ_YS.prod μ_Z)).comp hlaw_snd
  have hlaw_Z : HasLaw (fun (ω : ImpatientSpace) n ↦ ω.2.2 n)
      μ_Z (impatientMeasure lam_h H Ψ) :=
    (⟨measurable_snd.aemeasurable, map_snd_prod' μ_YS μ_Z⟩ :
      HasLaw Prod.snd μ_Z (μ_YS.prod μ_Z)).comp hlaw_snd
  have hind_fst_snd : IndepFun (Prod.fst : ImpatientSpace → ℕ → ℝ≥0) Prod.snd
      (impatientMeasure lam_h H Ψ) :=
    indepFun_prod measurable_id measurable_id
  have hT_all : (fun (ω : ImpatientSpace) n ↦ impatientArrival n ω) =
      (fun (w : ℕ → ℝ≥0) n ↦ arrival (fun k (u : ℕ → ℝ≥0) ↦ u k) (n + 1) w) ∘ Prod.fst :=
    funext fun ω ↦ funext fun n ↦ by rw [impatientArrival_eq_sum]; simp [arrival_def]
  have hindep_T : IndepFun (fun ω n ↦ impatientArrival n ω)
      (fun (ω : ImpatientSpace) ↦ (fun n ↦ ((ω.2.1 n).1, (ω.2.1 n).2), fun n ↦ ω.2.2 n))
      (impatientMeasure lam_h H Ψ) := by
    rw [hT_all]
    exact hind_fst_snd.comp
      (measurable_pi_iff.mpr fun n ↦ measurable_arrival (fun k ↦ measurable_pi_apply k) (n + 1))
      measurable_id
  have hindep_YS_Z : IndepFun (fun (ω : ImpatientSpace) n ↦ ((ω.2.1 n).1, (ω.2.1 n).2))
      (fun (ω : ImpatientSpace) n ↦ ω.2.2 n) (impatientMeasure lam_h H Ψ) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)]
    have heq : (fun ω : ImpatientSpace ↦
        (fun n ↦ ((ω.2.1 n).1, (ω.2.1 n).2), fun n ↦ ω.2.2 n)) = Prod.snd := rfl
    rw [heq, hlaw_snd.map_eq, hlaw_YS.map_eq, hlaw_Z.map_eq]
  ControlledModel.ofExogenousRandomization (impatientMeasure lam_h H Ψ) hx hΨ_pos
    measurable_uncurry_impatientJoinRule (fun _ ↦ thinningDecision lam_h lam)
    (fun _ ↦ measurable_uncurry_thinningDecision lam_h hlam)
    impatientArrival (fun n ω ↦ (ω.2.1 n).1) (fun n ω ↦ (ω.2.1 n).2) (fun n ω ↦ ω.2.2 n)
    measurable_impatientArrival
    (fun n ↦ measurable_fst.comp
      ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)))
    (fun n ↦ measurable_snd.comp
      ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)))
    (fun n ↦ (measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))
    ((ae_isValidArrivalSeq_impatientArrival hlam_h H Ψ).mono fun _ h ↦ h.1)
    hindep_T hindep_YS_Z hlaw_YS hlaw_Z

@[simp] theorem impatientBaselineModel_P (lam_h : ℝ) (hlam : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] (hΨ_pos : ∀ y : ℝ, Ψ y (Set.Iic 0) = 0) (x : ℝ) (hx : 0 < x) :
    (impatientBaselineModel lam_h hlam H Ψ hΨ_pos x hx).P = impatientMeasure lam_h H Ψ := by
  unfold impatientBaselineModel; simp

@[simp] theorem impatientBaselineModel_T (lam_h : ℝ) (hlam : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] (hΨ_pos : ∀ y : ℝ, Ψ y (Set.Iic 0) = 0) (x : ℝ) (hx : 0 < x) :
    (impatientBaselineModel lam_h hlam H Ψ hΨ_pos x hx).T = impatientArrival := by
  unfold impatientBaselineModel; simp

@[simp] theorem impatientBaselineModel_Y (lam_h : ℝ) (hlam : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] (hΨ_pos : ∀ y : ℝ, Ψ y (Set.Iic 0) = 0) (x : ℝ) (hx : 0 < x)
    (n : ℕ) (ω : ImpatientSpace) :
    (impatientBaselineModel lam_h hlam H Ψ hΨ_pos x hx).Y n ω = (ω.2.1 n).1 := by
  unfold impatientBaselineModel; simp

@[simp] theorem impatientBaselineModel_S (lam_h : ℝ) (hlam : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] (hΨ_pos : ∀ y : ℝ, Ψ y (Set.Iic 0) = 0) (x : ℝ) (hx : 0 < x)
    (n : ℕ) (ω : ImpatientSpace) :
    (impatientBaselineModel lam_h hlam H Ψ hΨ_pos x hx).S n ω = (ω.2.1 n).2 := by
  unfold impatientBaselineModel; simp

@[simp] theorem impatientControlledModel_P (lam_h : ℝ) (hlam_h : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] (hΨ_pos : ∀ y : ℝ, Ψ y (Set.Iic 0) = 0) (x : ℝ) (hx : 0 < x)
    {lam : ℝ≥0 → ℝ} (hlam : Measurable lam) :
    (impatientControlledModel lam_h hlam_h H Ψ hΨ_pos x hx hlam).P =
      impatientMeasure lam_h H Ψ := by
  unfold impatientControlledModel; simp

@[simp] theorem impatientControlledModel_T (lam_h : ℝ) (hlam_h : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] (hΨ_pos : ∀ y : ℝ, Ψ y (Set.Iic 0) = 0) (x : ℝ) (hx : 0 < x)
    {lam : ℝ≥0 → ℝ} (hlam : Measurable lam) :
    (impatientControlledModel lam_h hlam_h H Ψ hΨ_pos x hx hlam).T = impatientArrival := by
  unfold impatientControlledModel; simp

@[simp] theorem impatientControlledModel_Y (lam_h : ℝ) (hlam_h : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] (hΨ_pos : ∀ y : ℝ, Ψ y (Set.Iic 0) = 0) (x : ℝ) (hx : 0 < x)
    {lam : ℝ≥0 → ℝ} (hlam : Measurable lam) (n : ℕ) (ω : ImpatientSpace) :
    (impatientControlledModel lam_h hlam_h H Ψ hΨ_pos x hx hlam).Y n ω = (ω.2.1 n).1 := by
  unfold impatientControlledModel; simp

@[simp] theorem impatientControlledModel_S (lam_h : ℝ) (hlam_h : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] (hΨ_pos : ∀ y : ℝ, Ψ y (Set.Iic 0) = 0) (x : ℝ) (hx : 0 < x)
    {lam : ℝ≥0 → ℝ} (hlam : Measurable lam) (n : ℕ) (ω : ImpatientSpace) :
    (impatientControlledModel lam_h hlam_h H Ψ hΨ_pos x hx hlam).S n ω = (ω.2.1 n).2 := by
  unfold impatientControlledModel; simp

@[simp] theorem impatientControlledModel_Z (lam_h : ℝ) (hlam_h : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] (hΨ_pos : ∀ y : ℝ, Ψ y (Set.Iic 0) = 0) (x : ℝ) (hx : 0 < x)
    {lam : ℝ≥0 → ℝ} (hlam : Measurable lam) (n : ℕ) (ω : ImpatientSpace) :
    (impatientControlledModel lam_h hlam_h H Ψ hΨ_pos x hx hlam).Z n ω = ω.2.2 n := by
  unfold impatientControlledModel; simp

@[simp] theorem impatientControlledModel_J (lam_h : ℝ) (hlam_h : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] (hΨ_pos : ∀ y : ℝ, Ψ y (Set.Iic 0) = 0) (x : ℝ) (hx : 0 < x)
    {lam : ℝ≥0 → ℝ} (hlam : Measurable lam) (n : ℕ) (ω : ImpatientSpace) :
    (impatientControlledModel lam_h hlam_h H Ψ hΨ_pos x hx hlam).J n ω =
      decide (ω.2.2 n ≤ lam (impatientArrival n ω) / lam_h) := by
  unfold impatientControlledModel; simp

/-- The baseline and controlled impatient queues share the exact same arrival law
(`HasSameArrivalLaw`). -/
theorem hasSameArrivalLaw_impatient (lam_h : ℝ) (hlam_h : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] (hΨ_pos : ∀ y : ℝ, Ψ y (Set.Iic 0) = 0) (x : ℝ) (hx : 0 < x)
    {lam : ℝ≥0 → ℝ} (hlam : Measurable lam) :
    HasSameArrivalLaw (impatientBaselineModel lam_h hlam_h H Ψ hΨ_pos x hx)
      (impatientControlledModel lam_h hlam_h H Ψ hΨ_pos x hx hlam) := by
  rw [hasSameArrivalLaw_iff, impatientBaselineModel_P, impatientControlledModel_P,
    impatientBaselineModel_T, impatientControlledModel_T]

/-- **Remark 7 (`SyS.tex`, lines 960–963)**: when $\lambda(t) = \lambda_h$ for all $t \ge 0$
($\lambda_h > 0$), the Lewis–Shedler thinning admission policy accepts every arriving customer
almost surely (`J n ω = true` for all `n`). -/
theorem ae_admitAll_impatientControlledModel_const (lam_h : ℝ) (hlam_h : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] (hΨ_pos : ∀ y : ℝ, Ψ y (Set.Iic 0) = 0) (x : ℝ) (hx : 0 < x) :
    ∀ᵐ ω ∂impatientMeasure lam_h H Ψ, ∀ n,
      (impatientControlledModel lam_h hlam_h H Ψ hΨ_pos x hx
        (lam := fun _ ↦ lam_h) measurable_const).J n ω = true := by
  have hae := (impatientControlledModel lam_h hlam_h H Ψ hΨ_pos x hx
    (lam := fun _ ↦ lam_h) measurable_const).ae_mem_Ioo_Z
  rw [impatientControlledModel_P] at hae
  filter_upwards [hae] with ω hZ n
  rw [impatientControlledModel_J, div_self hlam_h.ne', decide_eq_true_eq]
  have hn := hZ n
  rw [impatientControlledModel_Z] at hn
  exact hn.2.le

/-- **Remark 7 (`SyS.tex`, lines 960–963)**: when $\lambda(t) = \lambda_h$ constantly, the
controlled workload path equals the uncontrolled baseline workload path almost surely. -/
theorem ae_workload_eq_baseline_of_const_rate (lam_h : ℝ) (hlam_h : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] (hΨ_pos : ∀ y : ℝ, Ψ y (Set.Iic 0) = 0) (x : ℝ) (hx : 0 < x) :
    ∀ᵐ ω ∂impatientMeasure lam_h H Ψ,
      (impatientControlledModel lam_h hlam_h H Ψ hΨ_pos x hx
        (lam := fun _ ↦ lam_h) measurable_const).workload ω =
        (impatientBaselineModel lam_h hlam_h H Ψ hΨ_pos x hx).workload ω := by
  filter_upwards [ae_admitAll_impatientControlledModel_const lam_h hlam_h H Ψ hΨ_pos x hx]
    with ω hJ
  rw [ControlledModel.workload_apply, BaselineModel.workload_apply]
  have hT : (fun k ↦ (impatientControlledModel lam_h hlam_h H Ψ hΨ_pos x hx
      (lam := fun _ ↦ lam_h) measurable_const).T k ω) =
      fun k ↦ (impatientBaselineModel lam_h hlam_h H Ψ hΨ_pos x hx).T k ω := by
    ext k; simp
  have hjump : (fun k ↦ (impatientControlledModel lam_h hlam_h H Ψ hΨ_pos x hx
      (lam := fun _ ↦ lam_h) measurable_const).jump k ω) =
      fun k ↦ (impatientBaselineModel lam_h hlam_h H Ψ hΨ_pos x hx).jump k ω := by
    ext k
    rw [ControlledModel.jump_def, BaselineModel.jump_def]
    simp only [impatientControlledModel_T, impatientControlledModel_Y, impatientControlledModel_S,
      impatientBaselineModel_T, impatientBaselineModel_Y, impatientBaselineModel_S]
    exact ctrlJumpRec_eq_baselineJumpRec_of_true x impatientJoinRule _ _ _ fun m _ ↦ hJ m
  rw [hT, hjump]

/-! ### Part 4: Memoryless Renewal-Restart Factorization on `ImpatientSpace` -/

section RenewalRestart

private lemma map_infinitePi_shift_restrict_fin {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] (n : ℕ) {B : Set (Fin n → β)} (hB : MeasurableSet B) :
    ((Measure.infinitePi fun _ : ℕ ↦ ν).restrict {u : ℕ → β | (fun i : Fin n ↦ u i.1) ∈ B}).map
        (fun (u : ℕ → β) k ↦ u (n + k)) =
      (Measure.infinitePi fun _ : ℕ ↦ ν) {u : ℕ → β | (fun i : Fin n ↦ u i.1) ∈ B} •
        (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  let μ_all := Measure.infinitePi fun _ : ℕ ↦ ν
  have hind : IndepFun (fun (u : ℕ → β) (i : Fin n) ↦ u i.1)
      (fun (u : ℕ → β) (k : ℕ) ↦ u (n + k)) μ_all := by
    have hi : iIndepFun (fun i (u : ℕ → β) ↦ u i) μ_all :=
      iIndepFun_eval_infinitePi fun _ ↦ ν
    have hdisj : Disjoint (Set.Iio n) (Set.Ici n) := Set.Iio_disjoint_Ici le_rfl
    have hset := hi.indepFun_set (Set.Iio n) (Set.Ici n) hdisj fun _ ↦ measurable_pi_apply _
    exact hset.comp
      (by fun_prop : Measurable (fun (z : Set.Iio n → β) (i : Fin n) ↦ z ⟨i.1, i.2⟩))
      (by fun_prop : Measurable (fun (z : Set.Ici n → β) (k : ℕ) ↦ z ⟨n + k, Nat.le_add_right n k⟩))
  have hlaw_shift : μ_all.map (fun (u : ℕ → β) k ↦ u (n + k)) = μ_all :=
    Measure.map_infinitePi_infinitePi_of_inj (add_right_injective n)
  ext C hC
  change ((μ_all.restrict {u : ℕ → β | (fun i : Fin n ↦ u i.1) ∈ B}).map
      (fun (u : ℕ → β) k ↦ u (n + k))) C =
    (μ_all {u : ℕ → β | (fun i : Fin n ↦ u i.1) ∈ B} • μ_all) C
  rw [Measure.map_apply (by fun_prop) hC,
    Measure.restrict_apply ((Measurable.of_eval fun k ↦ measurable_pi_apply (n + k)) hC),
    smul_apply, smul_eq_mul]
  calc
    μ_all ((fun u k ↦ u (n + k)) ⁻¹' C ∩ {u | (fun i : Fin n ↦ u i.1) ∈ B})
      = μ_all ((fun u (i : Fin n) ↦ u i.1) ⁻¹' B ∩ (fun u k ↦ u (n + k)) ⁻¹' C) := by
        rw [Set.inter_comm]; rfl
    _ = μ_all ((fun u (i : Fin n) ↦ u i.1) ⁻¹' B) * μ_all ((fun u k ↦ u (n + k)) ⁻¹' C) :=
        hind.meas_inter ⟨B, hB, rfl⟩ ⟨C, hC, rfl⟩
    _ = μ_all {u | (fun i : Fin n ↦ u i.1) ∈ B} * μ_all C := by
        rw [← Measure.map_apply (by fun_prop) hC, hlaw_shift]; rfl

private lemma meas_preimage_inter_eq_of_map_restrict_eq_smul
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} {f : Ω → E} {H : Set Ω} {C : Set E} {c : ℝ≥0∞}
    (hf : Measurable f) (hC : MeasurableSet C) (h : (P.restrict H).map f = c • μ) :
    P (f ⁻¹' C ∩ H) = c * μ C := by
  simpa only [Measure.map_apply hf hC, Measure.restrict_apply (hf hC),
    smul_apply, smul_eq_mul] using congrArg (fun ν : Measure E ↦ ν C) h

private lemma map_renewalRestart_restrict_prefix_count_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℕ → Ω → ℝ≥0} {r : ℝ≥0}
    (hΔ : ∀ n, Measurable (Δ n)) (hindep : iIndepFun Δ P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (Δ n ω : ℝ)) (expMeasure r) P)
    (n : ℕ) {A : Set (Fin n → ℝ≥0)} (hA : MeasurableSet A) (t : ℝ≥0) :
    (P.restrict {ω | (fun i : Fin n ↦ Δ i.1 ω) ∈ A ∧ renewalCountNat Δ t ω = n}).map
        (fun ω k ↦ renewalRestart Δ t k ω) =
      P {ω | (fun i : Fin n ↦ Δ i.1 ω) ∈ A ∧ renewalCountNat Δ t ω = n} •
        (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (r : ℝ)) := by
  have hr_pos : 0 < (r : ℝ) := pos_of_hasLaw_expMeasure (hlaw 0)
  have : IsProbabilityMeasure (expMeasure (r : ℝ)) := isProbabilityMeasure_expMeasure hr_pos
  have : IsProbabilityMeasure (nnrealExpMeasure (r : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure hr_pos
  have hlaw0 : P.map (Δ 0) = nnrealExpMeasure (r : ℝ) := by
    rw [show Δ 0 = Real.toNNReal ∘ (fun ω ↦ (Δ 0 ω : ℝ)) from funext fun ω ↦
        Real.toNNReal_coe.symm,
      ← Measure.map_map measurable_real_toNNReal (hΔ 0).coe_nnreal_real,
      (hlaw 0).map_eq, nnrealExpMeasure_def]
  have hid : ∀ k, IdentDistrib (Δ k) (Δ 0) P P := fun k ↦
    (hlaw k).identDistrib_nnreal (hlaw 0)
  have hzero : P {ω | Δ 0 ω = 0} < 1 := by
    have hz := ae_iff.1 (ae_pos_of_hasLaw_expMeasure (hlaw 0))
    exact (measure_mono_null (fun ω hω ↦ by simp [hω]) hz).trans_lt zero_lt_one
  let E := {ω | (fun i : Fin n ↦ Δ i.1 ω) ∈ A ∧ renewalCountNat Δ t ω = n}
  have hE_law : (P.restrict E).map (renewalExcess Δ t) = P E • nnrealExpMeasure (r : ℝ) := by
    have hE_real := map_renewalExcess_restrict_prefix_count_of_expMeasure hΔ hindep hlaw n hA t
    rw [show renewalExcess Δ t = Real.toNNReal ∘ (fun ω ↦ (renewalExcess Δ t ω : ℝ)) from
        funext fun ω ↦ Real.toNNReal_coe.symm,
      ← Measure.map_map measurable_real_toNNReal (measurable_renewalExcess hΔ t).coe_nnreal_real,
      hE_real, Measure.map_smul _ measurable_real_toNNReal.aemeasurable, nnrealExpMeasure_def]
  have hTail_law (B : Set ℝ≥0) (hB : MeasurableSet B) :
      (P.restrict (E ∩ renewalExcess Δ t ⁻¹' B)).map (renewalUnusedTail Δ t) =
        P (E ∩ renewalExcess Δ t ⁻¹' B) •
          Measure.infinitePi (fun _ : ℕ ↦ nnrealExpMeasure (r : ℝ)) := by
    let A' : Set Ω := {ω | (fun i : Fin n ↦ Δ i.1 ω) ∈ A} ∩
      (fun ω ↦ arrival Δ (n + 1) ω - t) ⁻¹' B
    have hA'_block : MeasurableSet[blockSigma Δ (Set.Iio (n + 1))] A' := by
      have h_pref : Measurable[blockSigma Δ (Set.Iio (n + 1))] (fun ω (i : Fin n) ↦ Δ i.1 ω) :=
        @measurable_pi_iff Ω (Fin n) (fun _ ↦ ℝ≥0) (blockSigma Δ (Set.Iio (n + 1))) _ _ |>.mpr
          fun i ↦ measurable_blockSigma_of_mem (Z := Δ) (S := Set.Iio (n + 1))
            (Nat.lt_succ_of_lt i.2)
      have h_arr : Measurable[blockSigma Δ (Set.Iio (n + 1))] (arrival Δ (n + 1)) :=
        measurable_arrival_of_lt fun i hi ↦ measurable_blockSigma_of_mem (Z := Δ) hi
      exact (h_pref hA).inter ((h_arr.sub_const t) hB)
    have h_eq_set : E ∩ renewalExcess Δ t ⁻¹' B = A' ∩ {ω | renewalCountNat Δ t ω = n} := by
      ext ω
      simp only [E, A', Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      by_cases hn : renewalCountNat Δ t ω = n
      · simp [hn, renewalExcess_def]
      · simp [hn]
    rw [h_eq_set]
    simpa only [hlaw0] using
      map_renewalUnusedTail_restrict_renewalCountNat hΔ hindep hid hzero t n hA'_block
  have hpair_law : (P.restrict E).map (fun ω ↦ (renewalExcess Δ t ω, renewalUnusedTail Δ t ω)) =
      P E • ((nnrealExpMeasure (r : ℝ)).prod
        (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (r : ℝ))) := by
    have hmeas_pair : Measurable (fun ω ↦ (renewalExcess Δ t ω, renewalUnusedTail Δ t ω)) :=
      (measurable_renewalExcess hΔ t).prodMk (measurable_renewalUnusedTail hΔ t)
    have hmeas_E : IsFiniteMeasure (P.restrict E) := inferInstance
    refine Measure.ext_prod fun {B C} hB hC ↦ ?_
    rw [Measure.map_apply hmeas_pair (hB.prod hC),
      Measure.restrict_apply (hmeas_pair (hB.prod hC)),
      smul_apply, smul_eq_mul, Measure.prod_prod]
    have hpre : (fun ω ↦ (renewalExcess Δ t ω, renewalUnusedTail Δ t ω)) ⁻¹' (B ×ˢ C) ∩ E =
        (renewalUnusedTail Δ t) ⁻¹' C ∩ (E ∩ renewalExcess Δ t ⁻¹' B) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]; tauto
    rw [hpre]
    have h_tail_ev := meas_preimage_inter_eq_of_map_restrict_eq_smul
      (measurable_renewalUnusedTail hΔ t) hC (hTail_law B hB)
    have h_ex_ev := meas_preimage_inter_eq_of_map_restrict_eq_smul
      (measurable_renewalExcess hΔ t) hB hE_law
    rw [Set.inter_comm (renewalExcess Δ t ⁻¹' B) E] at h_ex_ev
    rw [h_tail_ev, h_ex_ev, mul_assoc]
  let join : ℝ≥0 × (ℕ → ℝ≥0) → (ℕ → ℝ≥0)
    | p, 0 => p.1
    | p, k + 1 => p.2 k
  have hjoin : Measurable join := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    cases k with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd
  have hcomp : (fun ω k ↦ renewalRestart Δ t k ω) =
      join ∘ (fun ω ↦ (renewalExcess Δ t ω, renewalUnusedTail Δ t ω)) := by
    ext ω k
    cases k with
    | zero => simp [join, renewalRestart_zero]
    | succ k => simp [join, renewalRestart_succ, renewalUnusedTail_apply, Nat.add_right_comm]
  have h_join_prod : ((nnrealExpMeasure (r : ℝ)).prod
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (r : ℝ))).map join =
      Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (r : ℝ) := by
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ nnrealExpMeasure (r : ℝ)) fun s t_s ht_s ↦ ?_
    rw [Measure.map_apply hjoin (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht_s i)]
    let t_tail : ℕ → Set ℝ≥0 := fun k ↦ t_s (k + 1)
    let s_tail : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn
    have hpre : join ⁻¹' (Set.pi s t_s) =
        (if 0 ∈ s then t_s 0 else Set.univ) ×ˢ Set.pi s_tail t_tail := by
      ext ⟨x0, y⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, s_tail,
        Finset.mem_preimage, t_tail]
      constructor
      · intro h
        refine ⟨?_, fun k hk ↦ h (k + 1) hk⟩
        split_ifs with h0
        · exact h 0 h0
        · trivial
      · intro ⟨h0, htail⟩ k hk
        cases k with
        | zero => simp only [hk, ↓reduceIte] at h0; exact h0
        | succ m => exact htail m hk
    rw [hpre, Measure.prod_prod,
      Measure.infinitePi_pi (μ := fun _ : ℕ ↦ nnrealExpMeasure (r : ℝ))
        fun k _ ↦ ht_s (k + 1)]
    by_cases h0 : 0 ∈ s
    · rw [← Finset.prod_erase_mul s (fun i ↦ nnrealExpMeasure (r : ℝ) (t_s i)) h0, mul_comm]
      simp only [h0, ↓reduceIte]
      congr 1
      refine Finset.prod_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_)
        (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
      · exact Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k,
          (Finset.mem_preimage (f := Nat.succ)).mp hk⟩
      · cases b with
        | zero => exact False.elim ((Finset.mem_erase.mp hb).1 rfl)
        | succ k => exact ⟨k, (Finset.mem_preimage (f := Nat.succ)).mpr
            (Finset.mem_erase.mp hb).2, rfl⟩
    · simp only [h0, ↓reduceIte, measure_univ, one_mul]
      refine Finset.prod_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ (Finset.mem_preimage (f := Nat.succ)).mp hk)
        (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
      cases b with
      | zero => exact False.elim (h0 hb)
      | succ k => exact ⟨k, (Finset.mem_preimage (f := Nat.succ)).mpr hb, rfl⟩
  rw [hcomp, ← Measure.map_map hjoin ((measurable_renewalExcess hΔ t).prodMk
      (measurable_renewalUnusedTail hΔ t)),
    hpair_law, Measure.map_smul _ hjoin.aemeasurable, h_join_prod]

/-- Joint memoryless renewal-restart factorization on `ImpatientSpace`: conditional on the
arrival count `renewalCountNat impatientGap t ω = n` and any measurable event on the first `n`
interarrivals, `(Y, S)` marks, and `Z` randomizers, the restarted interarrival sequence
`renewalRestart impatientGap t · ω`, shifted `(Y, S)` sequence `k ↦ ω.2.1 (n + k)`, and shifted
`Z` sequence `k ↦ ω.2.2 (n + k)` factor out with exact fresh law `impatientMeasure lam_h H Ψ`. -/
theorem map_renewalRestart_shifted_restrict_prefix_count (lam_h : ℝ) (hlam : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] (n : ℕ) (t : ℝ≥0)
    {A_Δ : Set (Fin n → ℝ≥0)} (hA_Δ : MeasurableSet A_Δ)
    {A_YS : Set (Fin n → ℝ × ℝ)} (hA_YS : MeasurableSet A_YS)
    {A_Z : Set (Fin n → ℝ)} (hA_Z : MeasurableSet A_Z) :
    let P := impatientMeasure lam_h H Ψ
    let E : Set ImpatientSpace :=
      {ω | (fun i : Fin n ↦ ω.1 i.1) ∈ A_Δ ∧ renewalCountNat impatientGap t ω = n ∧
        (fun i : Fin n ↦ ω.2.1 i.1) ∈ A_YS ∧ (fun i : Fin n ↦ ω.2.2 i.1) ∈ A_Z}
    let shift : ImpatientSpace → ImpatientSpace := fun ω ↦
      (fun k ↦ renewalRestart impatientGap t k ω,
       fun k ↦ ω.2.1 (n + k),
       fun k ↦ ω.2.2 (n + k))
    (P.restrict E).map shift = P E • P := by
  dsimp only
  have : IsProbabilityMeasure (nnrealExpMeasure lam_h) :=
    isProbabilityMeasure_nnrealExpMeasure hlam
  have : IsProbabilityMeasure (uniformMeasure 0 1) :=
    isProbabilityMeasure_uniformMeasure zero_lt_one
  let μ_Δ := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure lam_h
  let μ_YS := Measure.infinitePi fun _ : ℕ ↦ H.compProd Ψ
  let μ_Z := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
  let E_Δ : Set (ℕ → ℝ≥0) := {u | (fun i : Fin n ↦ u i.1) ∈ A_Δ ∧
    renewalCountNat (fun k (v : ℕ → ℝ≥0) ↦ v k) t u = n}
  let E_YS : Set (ℕ → ℝ × ℝ) := {u | (fun i : Fin n ↦ u i.1) ∈ A_YS}
  let E_Z : Set (ℕ → ℝ) := {u | (fun i : Fin n ↦ u i.1) ∈ A_Z}
  have hc_gap : ∀ (u : ℕ → ℝ≥0) (v : ℕ → ℝ × ℝ) (w : ℕ → ℝ),
      renewalCountNat impatientGap t (u, v, w) =
        renewalCountNat (fun k (z : ℕ → ℝ≥0) ↦ z k) t u := fun u v w ↦
    renewalCountNat_comp (fun k (z : ℕ → ℝ≥0) ↦ z k) Prod.fst t (u, v, w)
  have hE_eq : {ω : ImpatientSpace | (fun i : Fin n ↦ ω.1 i.1) ∈ A_Δ ∧
      renewalCountNat impatientGap t ω = n ∧
      (fun i : Fin n ↦ ω.2.1 i.1) ∈ A_YS ∧ (fun i : Fin n ↦ ω.2.2 i.1) ∈ A_Z} =
      E_Δ ×ˢ (E_YS ×ˢ E_Z) := by
    ext ⟨u, v, w⟩
    simp only [E_Δ, E_YS, E_Z, Set.mem_prod, Set.mem_ofPred_eq, hc_gap]
    tauto
  have hP_res : (impatientMeasure lam_h H Ψ).restrict (E_Δ ×ˢ (E_YS ×ˢ E_Z)) =
      (μ_Δ.restrict E_Δ).prod ((μ_YS.restrict E_YS).prod (μ_Z.restrict E_Z)) := by
    rw [impatientMeasure_def, ← Measure.prod_restrict, ← Measure.prod_restrict]
  let f_Δ : (ℕ → ℝ≥0) → (ℕ → ℝ≥0) := fun u k ↦ renewalRestart (fun i (z : ℕ → ℝ≥0) ↦ z i) t k u
  let f_YS : (ℕ → ℝ × ℝ) → (ℕ → ℝ × ℝ) := fun v k ↦ v (n + k)
  let f_Z : (ℕ → ℝ) → (ℕ → ℝ) := fun w k ↦ w (n + k)
  have hf_Δ_meas : Measurable f_Δ :=
    measurable_pi_iff.mpr fun k ↦ measurable_renewalRestart (fun i ↦ measurable_pi_apply i) t k
  have hf_YS_meas : Measurable f_YS :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (n + k)
  have hf_Z_meas : Measurable f_Z :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (n + k)
  have hshift_eq : (fun ω : ImpatientSpace ↦
      (fun k ↦ renewalRestart impatientGap t k ω,
       fun k ↦ ω.2.1 (n + k), fun k ↦ ω.2.2 (n + k))) =
      Prod.map f_Δ (Prod.map f_YS f_Z) := by
    funext ⟨u, v, w⟩
    refine Prod.ext (funext fun k ↦ ?_) rfl
    exact renewalRestart_comp (fun i (z : ℕ → ℝ≥0) ↦ z i) Prod.fst t k (u, v, w)
  have hΔ_law : (μ_Δ.restrict E_Δ).map f_Δ = μ_Δ E_Δ • μ_Δ := by
    let r : ℝ≥0 := ⟨lam_h, hlam.le⟩
    have hr : (r : ℝ) = lam_h := rfl
    have hcoord : ∀ k, HasLaw (fun u : ℕ → ℝ≥0 ↦ (u k : ℝ)) (expMeasure (r : ℝ)) μ_Δ := fun k ↦ by
      refine ⟨(NNReal.continuous_coe.measurable.comp (measurable_pi_apply k)).aemeasurable, ?_⟩
      rw [show (fun u : ℕ → ℝ≥0 ↦ (u k : ℝ)) = NNReal.toReal ∘ fun u ↦ u k from rfl,
        ← Measure.map_map NNReal.continuous_coe.measurable (measurable_pi_apply k),
        Measure.infinitePi_map_eval (fun _ ↦ nnrealExpMeasure lam_h) k,
        nnrealExpMeasure_def, Measure.map_map NNReal.continuous_coe.measurable
          measurable_real_toNNReal]
      have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[expMeasure lam_h] id :=
        (ae_pos_expMeasure lam_h).mono fun x hx ↦ Real.coe_toNNReal x hx.le
      rw [Measure.map_congr hae, Measure.map_id, hr]
    simpa only [hr] using map_renewalRestart_restrict_prefix_count_exp
      (fun k ↦ measurable_pi_apply k) (iIndepFun_eval_infinitePi _) hcoord n hA_Δ t
  have hYS_law : (μ_YS.restrict E_YS).map f_YS = μ_YS E_YS • μ_YS :=
    map_infinitePi_shift_restrict_fin (H.compProd Ψ) n hA_YS
  have hZ_law : (μ_Z.restrict E_Z).map f_Z = μ_Z E_Z • μ_Z :=
    map_infinitePi_shift_restrict_fin (uniformMeasure 0 1) n hA_Z
  rw [hE_eq, hP_res, hshift_eq,
    ← Measure.map_prod_map _ _ hf_Δ_meas (hf_YS_meas.prodMap hf_Z_meas),
    ← Measure.map_prod_map _ _ hf_YS_meas hf_Z_meas,
    hΔ_law, hYS_law, hZ_law, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_smul_right, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, smul_smul]
  rw [impatientMeasure_def, Measure.prod_prod, Measure.prod_prod, mul_assoc,
    mul_comm (μ_Z E_Z) (μ_YS E_YS)]

/-- Independence and fresh-law factorization for any event `E` measurable with respect to the
pre-`t` history (union over count slices `n` of events in `(Δ_{< n}, (Y, S)_{< n}, Z_{< n})`)
against the post-`t` shifted process `(renewalRestart impatientGap t, Y_{N(t)+·}, S_{N(t)+·},
Z_{N(t)+·})`. -/
theorem indepFun_and_hasLaw_renewalRestart_shifted_of_slices (lam_h : ℝ) (hlam : 0 < lam_h)
    (H : Measure ℝ) [IsProbabilityMeasure H] (Ψ : ProbabilityTheory.Kernel ℝ ℝ)
    [IsMarkovKernel Ψ] (t : ℝ≥0)
    (E : Set ImpatientSpace)
    (hE_slices : ∀ n : ℕ, ∃ (A_Δ : Set (Fin n → ℝ≥0)) (A_YS : Set (Fin n → ℝ × ℝ))
      (A_Z : Set (Fin n → ℝ)), MeasurableSet A_Δ ∧ MeasurableSet A_YS ∧ MeasurableSet A_Z ∧
        E ∩ {ω | renewalCountNat impatientGap t ω = n} =
          {ω | (fun i : Fin n ↦ ω.1 i.1) ∈ A_Δ ∧ renewalCountNat impatientGap t ω = n ∧
            (fun i : Fin n ↦ ω.2.1 i.1) ∈ A_YS ∧ (fun i : Fin n ↦ ω.2.2 i.1) ∈ A_Z}) :
    let P := impatientMeasure lam_h H Ψ
    let shift : ImpatientSpace → ImpatientSpace := fun ω ↦
      (fun k ↦ renewalRestart impatientGap t k ω,
       fun k ↦ ω.2.1 (renewalCountNat impatientGap t ω + k),
       fun k ↦ ω.2.2 (renewalCountNat impatientGap t ω + k))
    Measurable shift ∧ MeasurableSet E ∧
      HasLaw shift P P ∧
      ∀ {B : Set ImpatientSpace}, MeasurableSet B →
        P (E ∩ shift ⁻¹' B) = P E * P B := by
  dsimp only
  have : IsProbabilityMeasure (impatientMeasure lam_h H Ψ) :=
    isProbabilityMeasure_impatientMeasure hlam H Ψ
  let P := impatientMeasure lam_h H Ψ
  let shift : ImpatientSpace → ImpatientSpace := fun ω ↦
    (fun k ↦ renewalRestart impatientGap t k ω,
     fun k ↦ ω.2.1 (renewalCountNat impatientGap t ω + k),
     fun k ↦ ω.2.2 (renewalCountNat impatientGap t ω + k))
  have hN_meas : Measurable (renewalCountNat impatientGap t) :=
    measurable_renewalCountNat measurable_impatientGap t
  have hshift_meas : Measurable shift := by
    refine (measurable_pi_iff.mpr fun k ↦
        measurable_renewalRestart measurable_impatientGap t k).prodMk
      ((measurable_pi_iff.mpr fun k ↦ ?_).prodMk (measurable_pi_iff.mpr fun k ↦ ?_))
    · exact ((measurable_fst.comp measurable_snd).eval_index (hN_meas.add_const k))
    · exact ((measurable_snd.comp measurable_snd).eval_index (hN_meas.add_const k))
  have hE_union : E = ⋃ n : ℕ, E ∩ {ω | renewalCountNat impatientGap t ω = n} := by
    ext ω; simp
  have hE_slice_meas : ∀ n : ℕ,
      MeasurableSet (E ∩ {ω | renewalCountNat impatientGap t ω = n}) := fun n ↦ by
    rcases hE_slices n with ⟨A_Δ, A_YS, A_Z, hΔ, hYS, hZ, hEq⟩
    rw [hEq]
    exact ((measurable_pi_iff.mpr fun i : Fin n ↦ measurable_impatientGap i.1) hΔ).inter
      ((hN_meas (measurableSet_singleton n)).inter
        (((measurable_pi_iff.mpr fun i : Fin n ↦
          (measurable_pi_apply i.1).comp (measurable_fst.comp measurable_snd)) hYS).inter
          ((measurable_pi_iff.mpr fun i : Fin n ↦
            (measurable_pi_apply i.1).comp (measurable_snd.comp measurable_snd)) hZ)))
  have hE_meas : MeasurableSet E := by
    rw [hE_union]; exact MeasurableSet.iUnion hE_slice_meas
  have hdisj_N : Pairwise (fun i j : ℕ ↦
      Disjoint {ω | renewalCountNat impatientGap t ω = i}
        {ω | renewalCountNat impatientGap t ω = j}) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun ω hi hj ↦ hij (hi.symm.trans hj)
  have hslice_map : ∀ n : ℕ,
      (P.restrict (E ∩ {ω | renewalCountNat impatientGap t ω = n})).map shift =
        P (E ∩ {ω | renewalCountNat impatientGap t ω = n}) • P := fun n ↦ by
    rcases hE_slices n with ⟨A_Δ, A_YS, A_Z, hΔ, hYS, hZ, hEq⟩
    rw [hEq]
    have hcongr : (P.restrict {ω | (fun i : Fin n ↦ ω.1 i.1) ∈ A_Δ ∧
        renewalCountNat impatientGap t ω = n ∧ (fun i : Fin n ↦ ω.2.1 i.1) ∈ A_YS ∧
        (fun i : Fin n ↦ ω.2.2 i.1) ∈ A_Z}).map shift =
        (P.restrict {ω | (fun i : Fin n ↦ ω.1 i.1) ∈ A_Δ ∧
        renewalCountNat impatientGap t ω = n ∧ (fun i : Fin n ↦ ω.2.1 i.1) ∈ A_YS ∧
        (fun i : Fin n ↦ ω.2.2 i.1) ∈ A_Z}).map (fun ω ↦
          (fun k ↦ renewalRestart impatientGap t k ω,
           fun k ↦ ω.2.1 (n + k), fun k ↦ ω.2.2 (n + k))) := by
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem (hEq ▸ hE_slice_meas n)] with ω hω
      simp only [shift, hω.2.1]
    rw [hcongr]
    exact map_renewalRestart_shifted_restrict_prefix_count lam_h hlam H Ψ n t hΔ hYS hZ
  have h_inter_eq : ∀ {B : Set ImpatientSpace}, MeasurableSet B →
      P (E ∩ shift ⁻¹' B) = P E * P B := fun {B} hB ↦ by
    have hEB_union : E ∩ shift ⁻¹' B =
        ⋃ n : ℕ, (shift ⁻¹' B) ∩ (E ∩ {ω | renewalCountNat impatientGap t ω = n}) := by
      ext ω; simp [and_comm]
    have hdisj_EB : Pairwise (fun i j : ℕ ↦
        Disjoint ((shift ⁻¹' B) ∩ (E ∩ {ω | renewalCountNat impatientGap t ω = i}))
          ((shift ⁻¹' B) ∩ (E ∩ {ω | renewalCountNat impatientGap t ω = j}))) :=
      fun i j hij ↦ (hdisj_N hij).mono (Set.inter_subset_right.trans Set.inter_subset_right)
        (Set.inter_subset_right.trans Set.inter_subset_right)
    have hslice_B : ∀ n : ℕ,
        P ((shift ⁻¹' B) ∩ (E ∩ {ω | renewalCountNat impatientGap t ω = n})) =
          P (E ∩ {ω | renewalCountNat impatientGap t ω = n}) * P B := fun n ↦
      meas_preimage_inter_eq_of_map_restrict_eq_smul hshift_meas hB (hslice_map n)
    have hdisj_E : Pairwise (fun i j : ℕ ↦
        Disjoint (E ∩ {ω | renewalCountNat impatientGap t ω = i})
          (E ∩ {ω | renewalCountNat impatientGap t ω = j})) :=
      fun i j hij ↦ (hdisj_N hij).mono Set.inter_subset_right Set.inter_subset_right
    rw [hEB_union, measure_iUnion hdisj_EB fun n ↦ (hshift_meas hB).inter (hE_slice_meas n)]
    simp_rw [hslice_B]
    rw [ENNReal.tsum_mul_right, ← measure_iUnion hdisj_E hE_slice_meas, ← hE_union]
  refine ⟨hshift_meas, hE_meas, ⟨hshift_meas.aemeasurable, Measure.ext fun B hB ↦ ?_⟩, h_inter_eq⟩
  rw [Measure.map_apply hshift_meas hB]
  have huniv_slice : ∀ n : ℕ,
      (P.restrict {ω | renewalCountNat impatientGap t ω = n}).map shift =
        P {ω | renewalCountNat impatientGap t ω = n} • P := fun n ↦ by
    have hcongr : (P.restrict {ω | renewalCountNat impatientGap t ω = n}).map shift =
        (P.restrict {ω | (fun i : Fin n ↦ ω.1 i.1) ∈ (Set.univ : Set (Fin n → ℝ≥0)) ∧
          renewalCountNat impatientGap t ω = n ∧
          (fun i : Fin n ↦ ω.2.1 i.1) ∈ (Set.univ : Set (Fin n → ℝ × ℝ)) ∧
          (fun i : Fin n ↦ ω.2.2 i.1) ∈ (Set.univ : Set (Fin n → ℝ))}).map (fun ω ↦
            (fun k ↦ renewalRestart impatientGap t k ω,
             fun k ↦ ω.2.1 (n + k), fun k ↦ ω.2.2 (n + k))) := by
      have hset_eq : {ω : ImpatientSpace | renewalCountNat impatientGap t ω = n} =
          {ω | (fun i : Fin n ↦ ω.1 i.1) ∈ (Set.univ : Set (Fin n → ℝ≥0)) ∧
            renewalCountNat impatientGap t ω = n ∧
            (fun i : Fin n ↦ ω.2.1 i.1) ∈ (Set.univ : Set (Fin n → ℝ × ℝ)) ∧
            (fun i : Fin n ↦ ω.2.2 i.1) ∈ (Set.univ : Set (Fin n → ℝ))} := by
        ext ω; simp
      rw [hset_eq]
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem
        ((measurable_pi_iff.mpr fun i : Fin n ↦ measurable_impatientGap i.1) MeasurableSet.univ
          |>.inter ((hN_meas (measurableSet_singleton n)).inter
            (MeasurableSet.univ.inter MeasurableSet.univ)))] with ω hω
      simp only [shift, hω.2.1]
    simpa only [Set.mem_univ, true_and, and_true] using
      hcongr.trans (map_renewalRestart_shifted_restrict_prefix_count lam_h hlam H Ψ n t
        MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ)
  have hB_union : shift ⁻¹' B =
      ⋃ n : ℕ, (shift ⁻¹' B) ∩ {ω | renewalCountNat impatientGap t ω = n} := by
    ext ω; simp
  have hdisj_B : Pairwise (fun i j : ℕ ↦
      Disjoint ((shift ⁻¹' B) ∩ {ω | renewalCountNat impatientGap t ω = i})
        ((shift ⁻¹' B) ∩ {ω | renewalCountNat impatientGap t ω = j})) :=
    fun i j hij ↦ (hdisj_N hij).mono Set.inter_subset_right Set.inter_subset_right
  rw [hB_union, measure_iUnion hdisj_B
    fun n ↦ (hshift_meas hB).inter (hN_meas (measurableSet_singleton n))]
  have hslice_univ : ∀ n : ℕ,
      P ((shift ⁻¹' B) ∩ {ω | renewalCountNat impatientGap t ω = n}) =
        P {ω | renewalCountNat impatientGap t ω = n} * P B := fun n ↦
    meas_preimage_inter_eq_of_map_restrict_eq_smul hshift_meas hB (huniv_slice n)
  rw [tsum_congr hslice_univ, ENNReal.tsum_mul_right,
    ← measure_iUnion hdisj_N fun n ↦ hN_meas (measurableSet_singleton n),
    show (⋃ n : ℕ, {ω | renewalCountNat impatientGap t ω = n}) = Set.univ by ext ω; simp,
    measure_univ, one_mul]

end RenewalRestart

end Papers.arxiv_2607_29439
