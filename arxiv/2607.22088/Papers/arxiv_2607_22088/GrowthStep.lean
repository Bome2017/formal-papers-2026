module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Meng, Bin Cheng, Jianan Li, Man-Hong
   Yung, "Weak Permanent Anti-Concentration for Random Gaussian Matrices in Boson Sampling",
   arXiv:2607.22088, https://arxiv.org/abs/2607.22088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22088.Defs
import Papers.arxiv_2607_22088.Preliminaries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.McDiarmid.Basic

/-!
# Single-Step Minor Growth and Warm-Up Phase (Step 1) (`arXiv:2607.22088`)

Formalizes the initial event `E_{1, 1, 1}`, single-child growth, Step 1 warm-up, and single-row
Chernoff concentration for child counts from Section 4 and Appendix B (`main.tex:305-318`,
`main.tex:532-622`) of `arXiv:2607.22088`.

## Main definitions

* `Papers.arxiv_2607_22088.nu`: count `ν(A, I)` of `i ∈ I` such that
  `|Per(M_{A ∪ {i}})| ≥ |Per(M_A)|` (`main.tex:576`).
* `Papers.arxiv_2607_22088.cGrow`: explicit universal Chernoff–Hoeffding constant
  `2 (e⁻¹ - 1/3)² > 0` for `lemma:growing_many_large_minors` and `maintainingmanylargeminors`.
* `Papers.arxiv_2607_22088.gammaGrowth` and `Papers.arxiv_2607_22088.growthK`: growth
  threshold `K = ⌊ε γ n^{1 - c}⌋` (`main.tex:686`).

## Main results

* `Papers.arxiv_2607_22088.prob_eventE_one_one_one`: `Pr(E_{1, 1, 1}) = 1 - η⁻ⁿ`
  (`eq:initial_event`, `main.tex:306-308`).
* `Papers.arxiv_2607_22088.large_parent_has_large_child`: single-child survival probability
  `≥ e⁻¹` (`lemma:large_parent_has_large_child`, `main.tex:532-540`).
* `Papers.arxiv_2607_22088.growing_single_large_minor` &
  `Papers.arxiv_2607_22088.prob_eventE_succ_one_given_one`: `Pr(ν(A, I) ≥ 1) ≥ 1 - η^{-|I|}`
  (`maintainingasinglelargeminor`, `main.tex:572-583`).
* `Papers.arxiv_2607_22088.prop_step_1`: Step 1 warm-up bound `Pr(E_{k_0, 1, 1}) ≥ 1 - e^{-Ω(n)}`
  (`prop:step_1`, `main.tex:591-593`), using the floor bound `floor_mul_le_self`.
* `Papers.arxiv_2607_22088.growing_many_large_minors_nu` &
  `Papers.arxiv_2607_22088.growing_many_large_minors_eventE`: Chernoff concentration for
  `ν(A, I)` (`lemma:growing_many_large_minors`, `main.tex:608-614`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset Equiv Set
open TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_22088

/-! ### Constants and elementary exponential bounds -/

/-- Universal Chernoff–Hoeffding exponent `2 (e⁻¹ - 1/3)²` for `lemma:growing_many_large_minors`
and `maintainingmanylargeminors`. -/
def cGrow : ℝ := 2 * (Real.exp (-1) - 1 / 3) ^ 2

theorem one_third_lt_exp_neg_one : (1 : ℝ) / 3 < Real.exp (-1) := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [Real.exp_neg, one_div]
  exact inv_strictAnti₀ (Real.exp_pos 1) he

theorem cGrow_pos : 0 < cGrow := by
  unfold cGrow
  have h := one_third_lt_exp_neg_one
  positivity

/-- The constant `γ := (1 - 3(e - 1)/(2e)) / 2 = (3 - e)/(4e)` from
`prop:growingmanylargeminors` (`main.tex:686`). -/
def gammaGrowth : ℝ := (1 - 3 * (Real.exp 1 - 1) / (2 * Real.exp 1)) / 2

theorem gammaGrowth_eq :
    gammaGrowth = (1 - 3 * (Real.exp 1 - 1) / (2 * Real.exp 1)) / 2 := by
  rfl

theorem gammaGrowth_pos : 0 < gammaGrowth := by
  unfold gammaGrowth
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : 3 * (Real.exp 1 - 1) / (2 * Real.exp 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  linarith

/-- The threshold `K := ⌊ε γ n^{1 - c}⌋` from `prop:growingmanylargeminors` (`main.tex:686`). -/
def growthK (n : ℕ) (ε c : ℝ) : ℕ := Nat.floor (ε * gammaGrowth * (n : ℝ) ^ (1 - c))

theorem growthK_eq (n : ℕ) (ε c : ℝ) :
    growthK n ε c = Nat.floor (ε * gammaGrowth * (n : ℝ) ^ (1 - c)) := by
  rfl

/-- Helper: `⌊ε n⌋ ≤ n` whenever `ε ≤ 1`. -/
theorem floor_mul_le_self {ε : ℝ} (hε : ε ≤ 1) (n : ℕ) : Nat.floor (ε * n) ≤ n := by
  exact Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

private theorem measurable_update_right {ι : Type*} [DecidableEq ι] {α : Type*}
    [MeasurableSpace α] (y : ι → α) (i : ι) :
    Measurable (Function.update y i) :=
  measurable_pi_iff.mpr fun j ↦ by
    by_cases h : j = i
    · subst h
      simp only [Function.update_self]
      exact measurable_id
    · simp only [Function.update_of_ne h]
      exact measurable_const

private theorem measure_pi_fintype_congr {ι : Type*} (inst1 inst2 : Fintype ι)
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) :
    @Measure.pi ι α inst1 _ μ = @Measure.pi ι α inst2 _ μ := by
  cases Subsingleton.elim inst1 inst2
  rfl

/-! ### Initial event `E_{1, 1, 1}` (`eq:initial_event`, `main.tex:306-308`) -/

/-- Exact probability of the initial event `E_{1, 1, 1}` (`eq:initial_event`, `main.tex:306-308`):
`Pr(E_{1, 1, 1}) = 1 - η⁻ⁿ` for all `n ≥ 1`. -/
theorem prob_eventE_one_one_one {n : ℕ} (hn : 1 ≤ n) :
    (ginibreComplex n n).real (eventE n 1 hn 1 1) = 1 - eta⁻¹ ^ n := by
  -- Express `(eventE n 1 hn 1 1)ᶜ` as the event that every entry in row `0` has modulus `< 1`.
  have hcompl : (eventE n 1 hn 1 1)ᶜ =
      (fun M : Matrix (Fin n) (Fin n) ℂ ↦ fun j : Fin n ↦ M ⟨0, hn⟩ j) ⁻¹'
        Set.univ.pi (fun _ : Fin n ↦ {z : ℂ | ‖z‖ < 1}) := by
    ext M
    simp only [Set.mem_compl_iff, mem_eventE_iff, not_le, Set.mem_preimage,
      Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, true_implies]
    constructor
    · intro hlt j
      by_contra hge
      push Not at hge
      have hmem : ({j} : Finset (Fin n)) ∈
          Finset.powersetCard 1 (Finset.univ : Finset (Fin n)) := by
        simp [Finset.mem_powersetCard]
      have hcard : 1 ≤ heavyMinorCount M 1 hn 1 := by
        rw [heavyMinorCount_eq]
        refine Finset.card_pos.mpr ⟨⟨{j}, hmem⟩, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_attach, true_and]
        have hsing := minorPermanent_singleton M hn j
        rw [hsing]
        exact hge
      have h1 : (1 : ℝ) ≤ (heavyMinorCount M 1 hn 1 : ℝ) := by exact_mod_cast hcard
      linarith
    · intro hall
      have hzero : heavyMinorCount M 1 hn 1 = 0 := by
        rw [heavyMinorCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro A _
        have hcard1 : A.val.card = 1 := (Finset.mem_powersetCard.mp A.property).2
        rcases Finset.card_eq_one.mp hcard1 with ⟨j, hj⟩
        have hsing : minorPermanent M 1 hn A.val hcard1 = M ⟨0, hn⟩ j := by
          have := minorPermanent_singleton M hn j
          grind
        rw [hsing]
        exact not_le.mpr (hall j)
      simp [hzero]
  have hrow0 : MeasurePreserving
      (fun M : Matrix (Fin n) (Fin n) ℂ ↦ fun j : Fin n ↦ M ⟨0, hn⟩ j)
      (ginibreComplex n n) (rowVector n) := by
    have hcomp : (fun M : Matrix (Fin n) (Fin n) ℂ ↦ fun j : Fin n ↦ M ⟨0, hn⟩ j) =
        (fun M₁ : Matrix (Fin 1) (Fin n) ℂ ↦ M₁ 0) ∘ prefixMatrix 1 hn := by
      funext M j; simp [prefixMatrix_apply]
    have h1 : MeasurePreserving (fun M₁ : Matrix (Fin 1) (Fin n) ℂ ↦ M₁ 0)
        (ginibreComplex 1 n) (rowVector n) := by
      refine ⟨by fun_prop, ?_⟩
      have hof_meas : Measurable (Matrix.of : (Fin 1 → Fin n → ℂ) → Matrix (Fin 1) (Fin n) ℂ) :=
        (continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)).measurable
      rw [ginibreComplex_eq_map_pi_rows 1 n, Measure.map_map (by fun_prop) hof_meas]
      exact (measurePreserving_eval (fun _ : Fin 1 ↦ rowVector n) 0).map_eq
    rw [hcomp]
    exact h1.comp (measurePreserving_prefixMatrix 1 hn)
  have hmeas_box : MeasurableSet (Set.univ.pi fun _ : Fin n ↦ {z : ℂ | ‖z‖ < 1}) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_lt continuous_norm.measurable measurable_const
  have hlt1 : properComplexGaussianScalar {z : ℂ | ‖z‖ < 1} = ENNReal.ofReal eta⁻¹ := by
    have hreal : properComplexGaussianScalar.real {z : ℂ | ‖z‖ < 1} = eta⁻¹ := by
      have hc : {z : ℂ | ‖z‖ < 1} = {z : ℂ | 1 ≤ ‖z‖}ᶜ := by ext z; simp
      rw [hc, measureReal_compl (measurableSet_le measurable_const continuous_norm.measurable),
        probReal_univ, measureReal_norm_ge_one_properComplexGaussianScalar, inv_eta_eq]
    rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hcompl_meas : (ginibreComplex n n).real (eventE n 1 hn 1 1)ᶜ = eta⁻¹ ^ n := by
    rw [hcompl, measureReal_def, hrow0.measure_preimage hmeas_box.nullMeasurableSet,
      rowVector_eq, Measure.pi_pi]
    simp_rw [hlt1]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow inv_eta_pos.le, ENNReal.toReal_ofReal (pow_nonneg inv_eta_pos.le n)]
  rw [← compl_compl (eventE n 1 hn 1 1),
    measureReal_compl (measurableSet_eventE n 1 hn 1 1).compl, probReal_univ, hcompl_meas]

/-! ### Lemma `lemma:large_parent_has_large_child` (`main.tex:532-566`) -/

/-- Fiberwise form of `lemma:large_parent_has_large_child`: conditioned on `M₀` (first `k` rows)
and ALL entries of row `k + 1` except column `i ∉ A`, the probability over `z = x i ~ 𝒢` that
`|Per((appendRow M₀ (update y i z))_{A ∪ {i}})| ≥ |Per(M₀_A)|` is at least `e⁻¹`. -/
theorem large_parent_has_large_child_fiber {k n : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ)
    (A : Finset (Fin n)) (hA : A.card = k) {i : Fin n} (hi : i ∉ A) (y : Fin n → ℂ) :
    Real.exp (-1) ≤
      properComplexGaussianScalar.real
        {z : ℂ | ‖minorPermanent M₀ k le_rfl A hA‖ ≤
          ‖minorPermanent (appendRow M₀ (Function.update y i z)) (k + 1) le_rfl (insert i A)
            (by rw [Finset.card_insert_of_notMem hi, hA])‖} := by
  let a : ℂ := minorPermanent M₀ k le_rfl A hA
  let B : ℂ := ∑ j : A, y j.val *
    minorPermanent M₀ k le_rfl ((insert i A).erase j.val)
      (by rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem j.property),
        Finset.card_insert_of_notMem hi, hA]; simp)
  have hval : ∀ z : ℂ,
      minorPermanent (appendRow M₀ (Function.update y i z)) (k + 1) le_rfl (insert i A)
        (by rw [Finset.card_insert_of_notMem hi, hA]) = z * a + B := by
    intro z
    rw [minorPermanent_appendRow_insert M₀ (Function.update y i z) A hA hi]
    simp only [Function.update_self, a, B]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : j.val ≠ i := fun h ↦ hi (h ▸ j.property)
    rw [Function.update_of_ne hne]
  simp_rw [hval]
  by_cases ha : a = 0
  · have huniv : {z : ℂ | ‖a‖ ≤ ‖z * a + B‖} = Set.univ := by
      ext z; simp [ha]
    rw [huniv, probReal_univ]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hset : {z : ℂ | ‖a‖ ≤ ‖z * a + B‖} = {z : ℂ | 1 ≤ ‖z + B / a‖} := by
      ext z
      simp only [Set.mem_ofPred_eq]
      have hfac : z * a + B = (z + B / a) * a := by
        rw [add_mul, div_mul_cancel₀ _ ha]
      rw [hfac, norm_mul]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    rw [hset]
    exact measureReal_norm_add_ge_one_properComplexGaussianScalar (B / a)

/-- Lemma (`lemma:large_parent_has_large_child`, `main.tex:532-540`): conditioned on `M₀`
(the first `k` rows), exposing row `x ~ 𝒢ⁿ` yields `|Per(M_{A ∪ {i}})| ≥ |Per(M_A)|` with
probability at least `e⁻¹`. -/
theorem large_parent_has_large_child {k n : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ)
    (A : Finset (Fin n)) (hA : A.card = k) {i : Fin n} (hi : i ∉ A) :
    Real.exp (-1) ≤
      (rowVector n).real
        {x : Fin n → ℂ | ‖minorPermanent M₀ k le_rfl A hA‖ ≤
          ‖minorPermanent (appendRow M₀ x) (k + 1) le_rfl (insert i A)
            (by rw [Finset.card_insert_of_notMem hi, hA])‖} := by
  let S : Set (Fin n → ℂ) :=
    {x | ‖minorPermanent M₀ k le_rfl A hA‖ ≤
      ‖minorPermanent (appendRow M₀ x) (k + 1) le_rfl (insert i A)
        (by rw [Finset.card_insert_of_notMem hi, hA])‖}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const
      (continuous_norm.measurable.comp
        ((measurable_minorPermanent (k + 1) le_rfl (insert i A) _).comp
          (measurable_appendRow.comp (measurable_const.prodMk measurable_id))))
  have hsplit := Measure.pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm
    (fun _ : Fin n ↦ properComplexGaussianScalar) (fun j ↦ j = i) hS_meas
  have hle : ENNReal.ofReal (Real.exp (-1)) ≤ rowVector n S := by
    rw [rowVector_eq, hsplit]
    have hconst : ENNReal.ofReal (Real.exp (-1)) =
        ∫⁻ _ : ({j : Fin n // j ≠ i} → ℂ), ENNReal.ofReal (Real.exp (-1))
          ∂Measure.pi (fun _ : {j : Fin n // j ≠ i} ↦ properComplexGaussianScalar) := by
      simp
    rw [hconst]
    refine lintegral_mono fun y_rest ↦ ?_
    -- Collapse `{j // j = i} → ℂ` to `ℂ` via `MeasurableEquiv.piUnique`.
    have hmpU := measurePreserving_piUnique
      (fun _ : {j : Fin n // j = i} ↦ properComplexGaussianScalar)
    let y : Fin n → ℂ := fun j ↦ if hj : j = i then 0 else y_rest ⟨j, hj⟩
    have hpre :
        {z : {j : Fin n // j = i} → ℂ |
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℂ) (· = i)).symm (z, y_rest) ∈
            S} =
        MeasurableEquiv.piUnique (fun _ : {j : Fin n // j = i} ↦ ℂ) ⁻¹'
          {w : ℂ | Function.update y i w ∈ S} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      have heq : (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℂ) (· = i)).symm
          (z, y_rest) =
          Function.update y i (MeasurableEquiv.piUnique (fun _ : {j : Fin n // j = i} ↦ ℂ) z) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
            Function.update_self, MeasurableEquiv.piUnique_apply]
          exact congrArg z (Subsingleton.elim _ _)
        · simp [y, hj]
      rw [heq]
    have hfib_meas : MeasurableSet {w : ℂ | Function.update y i w ∈ S} :=
      hS_meas.preimage (measurable_update_right y i)
    rw [hpre, measure_pi_fintype_congr _ inferInstance,
      hmpU.measure_preimage hfib_meas.nullMeasurableSet]
    have hfib := large_parent_has_large_child_fiber M₀ A hA hi y
    rw [measureReal_def] at hfib
    calc ENNReal.ofReal (Real.exp (-1))
        ≤ ENNReal.ofReal (properComplexGaussianScalar {w | Function.update y i w ∈ S}).toReal :=
          ENNReal.ofReal_le_ofReal hfib
      _ = properComplexGaussianScalar {w | Function.update y i w ∈ S} :=
          ENNReal.ofReal_toReal (measure_ne_top _ _)
  have htoReal := ENNReal.toReal_mono (measure_ne_top _ _) hle
  rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at htoReal

/-! ### Child count `ν(A, I)` and conditional independence across `I ⊆ [n] \ A` -/

/-- The number `ν(A, I)` of elements `i ∈ I` (with `I` disjoint from `A`) whose child minor
`A ∪ {i}` has permanent at least `|Per(M₀_A)|` (`main.tex:576`). -/
def nu {k n : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ) (x : Fin n → ℂ)
    (A : Finset (Fin n)) (hA : A.card = k) (I : Finset (Fin n)) (hdisj : Disjoint A I) : ℕ :=
  (I.attach.filter fun i ↦
    ‖minorPermanent M₀ k le_rfl A hA‖ ≤
      ‖minorPermanent (appendRow M₀ x) (k + 1) le_rfl (insert i.val A)
        (by rw [Finset.card_insert_of_notMem
          (Finset.disjoint_right.mp hdisj i.property), hA])‖).card

theorem nu_eq {k n : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ) (x : Fin n → ℂ)
    (A : Finset (Fin n)) (hA : A.card = k) (I : Finset (Fin n)) (hdisj : Disjoint A I) :
    nu M₀ x A hA I hdisj =
      (I.attach.filter fun i ↦
        ‖minorPermanent M₀ k le_rfl A hA‖ ≤
          ‖minorPermanent (appendRow M₀ x) (k + 1) le_rfl (insert i.val A)
            (by rw [Finset.card_insert_of_notMem
              (Finset.disjoint_right.mp hdisj i.property), hA])‖).card := by
  rfl

@[fun_prop]
theorem measurable_nu {k n : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ)
    (A : Finset (Fin n)) (hA : A.card = k) (I : Finset (Fin n)) (hdisj : Disjoint A I) :
    Measurable (fun x : Fin n → ℂ ↦ nu M₀ x A hA I hdisj) := by
  have hsum : (fun x : Fin n → ℂ ↦ nu M₀ x A hA I hdisj) =
      fun x ↦ ∑ i ∈ I.attach,
        if ‖minorPermanent M₀ k le_rfl A hA‖ ≤
          ‖minorPermanent (appendRow M₀ x) (k + 1) le_rfl (insert i.val A)
            (by rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp hdisj i.property),
              hA])‖ then 1 else 0 := by
    funext x
    simp [nu, Finset.sum_boole]
  rw [hsum]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le measurable_const
    (continuous_norm.measurable.comp
      ((measurable_minorPermanent (k + 1) le_rfl (insert i.val A) _).comp
        (measurable_appendRow.comp (measurable_const.prodMk measurable_id))))

/-- For fixed coordinates `y` outside `I` (where `Disjoint A I`), changing `z : I → ℂ`
decouples the condition `|Per((appendRow M₀ (combine z y))_{A ∪ {i}})| ≥ |Per(M₀_A)|` so that
it depends ONLY on the single coordinate `z i`. -/
private theorem combine_minor_eq_update {k n : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ)
    (A : Finset (Fin n)) (hA : A.card = k) (I : Finset (Fin n)) (hdisj : Disjoint A I)
    (y : {j : Fin n // j ∉ I} → ℂ) (z : {j : Fin n // j ∈ I} → ℂ) (i : {j : Fin n // j ∈ I}) :
    let fullY : Fin n → ℂ := fun j ↦ if hj : j ∈ I then 0 else y ⟨j, hj⟩
    let combine : Fin n → ℂ :=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℂ) (· ∈ I)).symm (z, y)
    minorPermanent (appendRow M₀ combine) (k + 1) le_rfl (insert i.val A)
      (by rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp hdisj i.property), hA]) =
    minorPermanent (appendRow M₀ (Function.update fullY i.val (z i))) (k + 1) le_rfl
      (insert i.val A)
      (by rw [Finset.card_insert_of_notMem
        (Finset.disjoint_right.mp hdisj i.property), hA]) := by
  intro fullY combine
  have hi : i.val ∉ A := Finset.disjoint_right.mp hdisj i.property
  rw [minorPermanent_appendRow_insert M₀ combine A hA hi,
    minorPermanent_appendRow_insert M₀ (Function.update fullY i.val (z i)) A hA hi]
  have hci : combine i.val = z i := by
    simp [combine, i.property]
  rw [hci, Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjI : j.val ∉ I := Finset.disjoint_left.mp hdisj j.property
  have hne : j.val ≠ i.val := fun h ↦ hjI (h ▸ i.property)
  have hcj : combine j.val = y ⟨j.val, hjI⟩ := by
    simp [combine, hjI]
  rw [hcj, Function.update_of_ne hne]
  simp [fullY, hjI]

/-! ### Lemma `maintainingasinglelargeminor` (`main.tex:572-587`) -/

/-- Lemma (`maintainingasinglelargeminor`, Part 1, `main.tex:572-581`): conditioned on `M₀`
(the first `k` rows), for `A` of size `k` and `I` disjoint from `A`,
`Pr(ν(A, I) ≥ 1) ≥ 1 - η^{-|I|}`. -/
theorem growing_single_large_minor {k n : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ)
    (A : Finset (Fin n)) (hA : A.card = k) (I : Finset (Fin n)) (hdisj : Disjoint A I) :
    1 - eta⁻¹ ^ I.card ≤ (rowVector n).real {x : Fin n → ℂ | 1 ≤ nu M₀ x A hA I hdisj} := by
  let Z : Set (Fin n → ℂ) := {x | nu M₀ x A hA I hdisj = 0}
  have hZ_meas : MeasurableSet Z :=
    measurableSet_eq_fun (measurable_nu M₀ A hA I hdisj) measurable_const
  have hZ_le : rowVector n Z ≤ ENNReal.ofReal (eta⁻¹ ^ I.card) := by
    rw [rowVector_eq, Measure.pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm
      (fun _ : Fin n ↦ properComplexGaussianScalar) (· ∈ I) hZ_meas]
    have hconst : ENNReal.ofReal (eta⁻¹ ^ I.card) =
        ∫⁻ _ : ({j : Fin n // j ∉ I} → ℂ), ENNReal.ofReal (eta⁻¹ ^ I.card)
          ∂Measure.pi (fun _ : {j : Fin n // j ∉ I} ↦ properComplexGaussianScalar) := by
      simp
    rw [hconst]
    refine lintegral_mono fun y ↦ ?_
    let fullY : Fin n → ℂ := fun j ↦ if hj : j ∈ I then 0 else y ⟨j, hj⟩
    let bad : {j : Fin n // j ∈ I} → Set ℂ := fun i ↦
      {w : ℂ | ‖minorPermanent (appendRow M₀ (Function.update fullY i.val w)) (k + 1) le_rfl
          (insert i.val A)
          (by rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp hdisj i.property),
            hA])‖ < ‖minorPermanent M₀ k le_rfl A hA‖}
    have hbox :
        {z : {j : Fin n // j ∈ I} → ℂ |
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℂ) (· ∈ I)).symm (z, y) ∈ Z} =
        Set.univ.pi bad := by
      ext z
      simp only [Z, nu, Set.mem_ofPred_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
        Finset.mem_attach, true_implies, not_le, Set.mem_pi, Set.mem_univ, bad]
      constructor
      · intro h i
        have h1 := @h i
        rw [combine_minor_eq_update M₀ A hA I hdisj y z i] at h1
        exact h1
      · intro h i
        rw [combine_minor_eq_update M₀ A hA I hdisj y z i]
        exact h i
    rw [hbox, measure_pi_fintype_congr _ inferInstance, Measure.pi_pi]
    have hfac : ∀ i : {j : Fin n // j ∈ I},
        properComplexGaussianScalar (bad i) ≤ ENNReal.ofReal eta⁻¹ := by
      intro i
      have hi : i.val ∉ A := Finset.disjoint_right.mp hdisj i.property
      have hfib := large_parent_has_large_child_fiber M₀ A hA hi fullY
      have hc : bad i = {w : ℂ | ‖minorPermanent M₀ k le_rfl A hA‖ ≤
          ‖minorPermanent (appendRow M₀ (Function.update fullY i.val w)) (k + 1) le_rfl
            (insert i.val A) (by rw [Finset.card_insert_of_notMem hi, hA])‖}ᶜ := by
        ext w; simp [bad]
      have hmeas_good : MeasurableSet {w : ℂ | ‖minorPermanent M₀ k le_rfl A hA‖ ≤
          ‖minorPermanent (appendRow M₀ (Function.update fullY i.val w)) (k + 1) le_rfl
            (insert i.val A) (by rw [Finset.card_insert_of_notMem hi, hA])‖} :=
        measurableSet_le measurable_const
          (continuous_norm.measurable.comp
            ((measurable_minorPermanent (k + 1) le_rfl (insert i.val A) _).comp
              (measurable_appendRow.comp
                (measurable_const.prodMk (measurable_update_right fullY i.val)))))
      have hreal : properComplexGaussianScalar.real (bad i) ≤ eta⁻¹ := by
        rw [hc, measureReal_compl hmeas_good, probReal_univ, inv_eta_eq]
        linarith
      rw [measureReal_def] at hreal
      calc properComplexGaussianScalar (bad i)
          = ENNReal.ofReal (properComplexGaussianScalar (bad i)).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal eta⁻¹ := ENNReal.ofReal_le_ofReal hreal
    calc ∏ i : {j : Fin n // j ∈ I}, properComplexGaussianScalar (bad i)
        ≤ ∏ _ : {j : Fin n // j ∈ I}, ENNReal.ofReal eta⁻¹ :=
          Finset.prod_le_prod fun i _ ↦ hfac i
      _ = ENNReal.ofReal eta⁻¹ ^ Fintype.card {j : Fin n // j ∈ I} := by
          rw [Finset.prod_const, Finset.card_univ]
      _ = ENNReal.ofReal (eta⁻¹ ^ I.card) := by
          rw [Fintype.card_coe, ENNReal.ofReal_pow inv_eta_pos.le]
  have hZ_real : (rowVector n).real Z ≤ eta⁻¹ ^ I.card := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hZ_le
    rwa [ENNReal.toReal_ofReal (pow_nonneg inv_eta_pos.le I.card)] at this
  have hcompl : {x : Fin n → ℂ | 1 ≤ nu M₀ x A hA I hdisj} = Zᶜ := by
    ext x
    simp only [Z, Set.mem_ofPred_eq, Set.mem_compl_iff]
    omega
  rw [hcompl, measureReal_compl hZ_meas, probReal_univ]
  linarith

/-- Lemma (`maintainingasinglelargeminor`, Part 2, joint form, `main.tex:582`):
`Pr(E_{k, 1, λ} ∩ E_{k+1, 1, λ}) ≥ (1 - η^{-(n-k)}) Pr(E_{k, 1, λ})`. -/
theorem prob_eventE_succ_one_inter_one {n k : ℕ} (hk : k + 1 ≤ n) (lam : ℝ) :
    (1 - eta⁻¹ ^ (n - k)) * (ginibreComplex n n).real (eventE n k (Nat.le_of_succ_le hk) 1 lam) ≤
      (ginibreComplex n n).real
        (eventE n k (Nat.le_of_succ_le hk) 1 lam ∩ eventE n (k + 1) hk 1 lam) := by
  rw [eventE_eq_preimage_prefix n k (Nat.le_of_succ_le hk) 1 lam,
    eventE_eq_preimage_prefix n (k + 1) hk 1 lam]
  have hp : 0 ≤ 1 - eta⁻¹ ^ (n - k) := by
    have : eta⁻¹ ^ (n - k) ≤ 1 := pow_le_one₀ inv_eta_pos.le inv_eta_lt_one.le
    linarith
  refine measureReal_inter_ge_of_row_bound hk (measurableSet_eventEPrefix n k 1 lam)
    (measurableSet_eventEPrefix n (k + 1) 1 lam) hp fun M₀ hM₀ ↦ ?_
  have hcard_pos : 0 < heavyMinorCount M₀ k le_rfl lam := by
    have h1 : (1 : ℝ) ≤ (heavyMinorCount M₀ k le_rfl lam : ℝ) := mem_eventEPrefix_iff.mp hM₀
    exact_mod_cast (lt_of_lt_of_le zero_lt_one h1)
  rw [heavyMinorCount_eq] at hcard_pos
  obtain ⟨⟨A, hA_mem⟩, hA_filt⟩ := Finset.card_pos.mp hcard_pos
  have hA_card : A.card = k := (Finset.mem_powersetCard.mp hA_mem).2
  have hA_heavy : lam ≤ ‖minorPermanent M₀ k le_rfl A hA_card‖ :=
    (Finset.mem_filter.mp hA_filt).2
  have hI_card : Aᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hA_card]
  have hsub : {x : Fin n → ℂ | 1 ≤ nu M₀ x A hA_card Aᶜ disjoint_compl_right} ⊆
      {x : Fin n → ℂ | appendRow M₀ x ∈ eventEPrefix n (k + 1) 1 lam} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, mem_eventEPrefix_iff] at hx ⊢
    obtain ⟨⟨i, hi⟩, hi_filt⟩ := Finset.card_pos.mp (lt_of_lt_of_le zero_lt_one hx)
    have hiA : i ∉ A := Finset.mem_compl.mp hi
    have hge : ‖minorPermanent M₀ k le_rfl A hA_card‖ ≤
        ‖minorPermanent (appendRow M₀ x) (k + 1) le_rfl (insert i A)
          (by rw [Finset.card_insert_of_notMem hiA, hA_card])‖ :=
      (Finset.mem_filter.mp hi_filt).2
    have hmem : insert i A ∈ Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin n)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_insert_of_notMem hiA, hA_card]⟩
    have hcnt : 1 ≤ heavyMinorCount (appendRow M₀ x) (k + 1) le_rfl lam := by
      rw [heavyMinorCount_eq]
      refine Finset.card_pos.mpr ⟨⟨insert i A, hmem⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_attach, true_and]
      exact hA_heavy.trans hge
    exact_mod_cast hcnt
  calc 1 - eta⁻¹ ^ (n - k) = 1 - eta⁻¹ ^ Aᶜ.card := by rw [hI_card]
    _ ≤ (rowVector n).real {x | 1 ≤ nu M₀ x A hA_card Aᶜ disjoint_compl_right} :=
        growing_single_large_minor M₀ A hA_card Aᶜ disjoint_compl_right
    _ ≤ (rowVector n).real {x | appendRow M₀ x ∈ eventEPrefix n (k + 1) 1 lam} :=
        measureReal_mono hsub

/-- Lemma (`maintainingasinglelargeminor`, Part 2, conditional form, `main.tex:582`):
`Pr(E_{k+1, 1, λ} | E_{k, 1, λ}) ≥ 1 - η^{-(n-k)}` for `1 ≤ k < n`. -/
theorem prob_eventE_succ_one_given_one {n k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ n) (lam : ℝ) :
    1 - eta⁻¹ ^ (n - k) ≤
      ((ginibreComplex n n)[eventE n (k + 1) hk 1 lam |
        eventE n k (Nat.le_of_succ_le hk) 1 lam]).toReal := by
  have hmain := prob_eventE_succ_one_inter_one hk lam
  have hchoose : (1 : ℝ) ≤ (Nat.choose n k : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_succ_le hk)
  have hpos := measureReal_eventE_pos hk1 (Nat.le_of_succ_le hk) (lam := lam) hchoose
  rw [cond_apply (measurableSet_eventE n k (Nat.le_of_succ_le hk) 1 lam),
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [measureReal_def] at hpos hmain
  rw [← div_eq_inv_mul, le_div_iff₀ hpos]
  exact hmain

/-! ### Proposition `prop:step_1` (Step 1: Warm-up, `main.tex:591-604`) -/

/-- Proposition (`prop:step_1`, `main.tex:591-593`): for `0 < ε < 1`, setting `k₀ = ⌊ε n⌋`,
we have `Pr(E_{k₀, 1, 1}) ≥ 1 - exp(-c n)` for a constant `c > 0` and all sufficiently large `n`. -/
theorem prop_step_1 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      1 - Real.exp (-c * n) ≤
        (ginibreComplex n n).real
          (eventE n (Nat.floor (ε * n)) (floor_mul_le_self hε1.le n) 1 1) := by
  let c : ℝ := Real.log eta * (1 - ε) / 2
  have hlog : 0 < Real.log eta := Real.log_pos one_lt_eta
  have hc : 0 < c := by positivity
  -- Find `N₀` such that `ε * n ≥ 1` and `(n : ℝ) ≤ exp(c * n)` for all `n ≥ N₀`.
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.exp (-c * n)) Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Filter.Tendsto (fun n : ℕ ↦ c * (n : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
    have h3 := (h1.comp h2).const_mul c⁻¹
    simp only [mul_zero] at h3
    refine h3.congr fun n ↦ ?_
    simp only [Function.comp_apply, pow_one, neg_mul]
    field_simp [hc.ne']
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  let N₀ : ℕ := max N₁ (max (Nat.ceil ε⁻¹) 1)
  refine ⟨c, hc, N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_eps : 1 ≤ ε * (n : ℝ) := by
    have hceil : Nat.ceil ε⁻¹ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hle : ε⁻¹ ≤ (n : ℝ) := (Nat.le_ceil ε⁻¹).trans (by exact_mod_cast hceil)
    have := mul_le_mul_of_nonneg_left hle hε0.le
    rwa [mul_inv_cancel₀ hε0.ne'] at this
  let k₀ : ℕ := Nat.floor (ε * n)
  have hk₀1 : 1 ≤ k₀ := Nat.le_floor (by simpa using hn_eps)
  have hk₀n : k₀ ≤ n := floor_mul_le_self hε1.le n
  -- Telescope: `Pr(E_{j, 1, 1}) ≥ 1 - eta⁻¹ ^ n - (j - 1) * eta⁻¹ ^ (n - k₀)` for `1 ≤ j ≤ k₀`.
  have htele : ∀ j : ℕ, 1 ≤ j → ∀ hj : j ≤ k₀,
      1 - eta⁻¹ ^ n - ((j - 1 : ℕ) : ℝ) * eta⁻¹ ^ (n - k₀) ≤
        (ginibreComplex n n).real (eventE n j (hj.trans hk₀n) 1 1) := by
    intro j hj1
    induction j with
    | zero => omega
    | succ m ih =>
      intro hmk₀
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · simp only [Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero]
        exact (prob_eventE_one_one_one hn1).ge
      · have hih := ih hm1 (Nat.le_of_succ_le hmk₀)
        have hstep := prob_eventE_succ_one_inter_one (k := m) (hmk₀.trans hk₀n) 1
        have hmono : (ginibreComplex n n).real
            (eventE n m ((Nat.le_of_succ_le hmk₀).trans hk₀n) 1 1 ∩
              eventE n (m + 1) (hmk₀.trans hk₀n) 1 1) ≤
            (ginibreComplex n n).real (eventE n (m + 1) (hmk₀.trans hk₀n) 1 1) :=
          measureReal_mono Set.inter_subset_right
        have hpow_le : eta⁻¹ ^ (n - m) ≤ eta⁻¹ ^ (n - k₀) :=
          pow_le_pow_of_le_one inv_eta_pos.le inv_eta_lt_one.le (by omega)
        have hprob_le : (ginibreComplex n n).real
            (eventE n m ((Nat.le_of_succ_le hmk₀).trans hk₀n) 1 1) ≤ 1 := measureReal_le_one
        have hmul :
            (ginibreComplex n n).real (eventE n m ((Nat.le_of_succ_le hmk₀).trans hk₀n) 1 1) -
              eta⁻¹ ^ (n - k₀) ≤
            (1 - eta⁻¹ ^ (n - m)) *
              (ginibreComplex n n).real (eventE n m ((Nat.le_of_succ_le hmk₀).trans hk₀n) 1 1) := by
          have h1 : eta⁻¹ ^ (n - m) *
              (ginibreComplex n n).real (eventE n m ((Nat.le_of_succ_le hmk₀).trans hk₀n) 1 1) ≤
              eta⁻¹ ^ (n - k₀) := by
            calc eta⁻¹ ^ (n - m) *
                  (ginibreComplex n n).real
                    (eventE n m ((Nat.le_of_succ_le hmk₀).trans hk₀n) 1 1)
                ≤ eta⁻¹ ^ (n - m) * 1 :=
                  mul_le_mul_of_nonneg_left hprob_le (pow_nonneg inv_eta_pos.le _)
              _ = eta⁻¹ ^ (n - m) := mul_one _
              _ ≤ eta⁻¹ ^ (n - k₀) := hpow_le
          linarith
        have hcast : (((m + 1 - 1 : ℕ) : ℝ)) = ((m - 1 : ℕ) : ℝ) + 1 := by
          have : m + 1 - 1 = (m - 1) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        rw [hcast]
        linarith
  have hbase := htele k₀ hk₀1 le_rfl
  -- Bound `eta⁻¹ ^ n + (k₀ - 1) * eta⁻¹ ^ (n - k₀) ≤ n * exp(-2 c n) ≤ exp(-c n)`.
  have hpow1 : eta⁻¹ ^ n ≤ eta⁻¹ ^ (n - k₀) :=
    pow_le_pow_of_le_one inv_eta_pos.le inv_eta_lt_one.le (Nat.sub_le n k₀)
  have hsum_le : eta⁻¹ ^ n + ((k₀ - 1 : ℕ) : ℝ) * eta⁻¹ ^ (n - k₀) ≤
      (n : ℝ) * eta⁻¹ ^ (n - k₀) := by
    have hk₀_cast : (1 : ℝ) + ((k₀ - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : 1 + (k₀ - 1) = k₀ := by omega
      have h1 : (1 : ℝ) + ((k₀ - 1 : ℕ) : ℝ) = (k₀ : ℝ) := by exact_mod_cast this
      rw [h1]
      exact_mod_cast hk₀n
    calc eta⁻¹ ^ n + ((k₀ - 1 : ℕ) : ℝ) * eta⁻¹ ^ (n - k₀)
        ≤ eta⁻¹ ^ (n - k₀) + ((k₀ - 1 : ℕ) : ℝ) * eta⁻¹ ^ (n - k₀) := by linarith
      _ = (1 + ((k₀ - 1 : ℕ) : ℝ)) * eta⁻¹ ^ (n - k₀) := by ring
      _ ≤ (n : ℝ) * eta⁻¹ ^ (n - k₀) :=
          mul_le_mul_of_nonneg_right hk₀_cast (pow_nonneg inv_eta_pos.le _)
  have hexp_bound : eta⁻¹ ^ (n - k₀) ≤ Real.exp (-2 * c * n) := by
    have hnk : (1 - ε) * (n : ℝ) ≤ ((n - k₀ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk₀n]
      have hfl : (k₀ : ℝ) ≤ ε * (n : ℝ) := Nat.floor_le (by positivity)
      linarith
    have hlog_inv : eta⁻¹ = Real.exp (-Real.log eta) := by
      rw [Real.exp_neg, Real.exp_log eta_pos]
    rw [hlog_inv, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have h2c : 2 * c = Real.log eta * (1 - ε) := by dsimp only [c]; ring
    nlinarith
  have hn_exp : (n : ℝ) * Real.exp (-c * n) ≤ 1 :=
    (hN₁ n (le_trans (le_max_left _ _) hn)).le
  have hfinal : (n : ℝ) * eta⁻¹ ^ (n - k₀) ≤ Real.exp (-c * n) := by
    calc (n : ℝ) * eta⁻¹ ^ (n - k₀)
        ≤ (n : ℝ) * Real.exp (-2 * c * n) :=
          mul_le_mul_of_nonneg_left hexp_bound (Nat.cast_nonneg n)
      _ = ((n : ℝ) * Real.exp (-c * n)) * Real.exp (-c * n) := by
          rw [mul_assoc (n : ℝ), ← Real.exp_add]
          congr 2
          ring
      _ ≤ 1 * Real.exp (-c * n) :=
          mul_le_mul_of_nonneg_right hn_exp (Real.exp_pos _).le
      _ = Real.exp (-c * n) := one_mul _
  linarith

/-! ### Lemma `lemma:growing_many_large_minors` (`main.tex:608-622`) -/

/-- Lemma (`lemma:growing_many_large_minors`, Part 1, `eq12`, `main.tex:608-612`):
`Pr(ν(A, I) ≥ |I| / 3) ≥ 1 - exp(-cGrow * |I|)`. -/
theorem growing_many_large_minors_nu {k n : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ)
    (A : Finset (Fin n)) (hA : A.card = k) (I : Finset (Fin n)) (hdisj : Disjoint A I) :
    1 - Real.exp (-cGrow * I.card) ≤
      (rowVector n).real {x : Fin n → ℂ | (I.card : ℝ) / 3 ≤ (nu M₀ x A hA I hdisj : ℝ)} := by
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · simp [cGrow]
  let Bad : Set (Fin n → ℂ) := {x | (nu M₀ x A hA I hdisj : ℝ) < (I.card : ℝ) / 3}
  have hBad_meas : MeasurableSet Bad :=
    measurableSet_lt
      ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
        (measurable_nu M₀ A hA I hdisj))
      measurable_const
  have hBad_le : rowVector n Bad ≤ ENNReal.ofReal (Real.exp (-cGrow * I.card)) := by
    rw [rowVector_eq, Measure.pi_apply_eq_lintegral_piEquivPiSubtypeProd_symm
      (fun _ : Fin n ↦ properComplexGaussianScalar) (· ∈ I) hBad_meas]
    have hconst : ENNReal.ofReal (Real.exp (-cGrow * I.card)) =
        ∫⁻ _ : ({j : Fin n // j ∉ I} → ℂ), ENNReal.ofReal (Real.exp (-cGrow * I.card))
          ∂Measure.pi (fun _ : {j : Fin n // j ∉ I} ↦ properComplexGaussianScalar) := by
      simp
    rw [hconst]
    refine lintegral_mono fun y ↦ ?_
    let fullY : Fin n → ℂ := fun j ↦ if hj : j ∈ I then 0 else y ⟨j, hj⟩
    let ind : {j : Fin n // j ∈ I} → ℂ → ℝ := fun i w ↦
      if ‖minorPermanent M₀ k le_rfl A hA‖ ≤
        ‖minorPermanent (appendRow M₀ (Function.update fullY i.val w)) (k + 1) le_rfl
          (insert i.val A)
          (by rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp hdisj i.property),
            hA])‖ then 1 else 0
    let f : ({j : Fin n // j ∈ I} → ℂ) → ℝ := fun z ↦ ∑ i : {j : Fin n // j ∈ I}, ind i (z i)
    have hind_meas : ∀ i, Measurable (ind i) := fun i ↦ by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact measurableSet_le measurable_const
        (continuous_norm.measurable.comp
          ((measurable_minorPermanent (k + 1) le_rfl (insert i.val A) _).comp
            (measurable_appendRow.comp
              (measurable_const.prodMk (measurable_update_right fullY i.val)))))
    have hf_meas : Measurable f := Finset.measurable_sum _ fun i _ ↦
      (hind_meas i).comp (measurable_pi_apply i)
    have hf_eq : ∀ z : {j : Fin n // j ∈ I} → ℂ,
        f z = (nu M₀ ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℂ) (· ∈ I)).symm
          (z, y)) A hA I hdisj : ℝ) := by
      intro z
      classical
      simp only [f, ind, nu]
      rw [Finset.sum_boole]
      have hcard :
          (Finset.univ.filter fun i : {j : Fin n // j ∈ I} ↦
            ‖minorPermanent M₀ k le_rfl A hA‖ ≤
              ‖minorPermanent (appendRow M₀ (Function.update fullY i.val (z i))) (k + 1) le_rfl
                (insert i.val A)
                (by rw [Finset.card_insert_of_notMem
                  (Finset.disjoint_right.mp hdisj i.property), hA])‖).card =
          (I.attach.filter fun i ↦
            ‖minorPermanent M₀ k le_rfl A hA‖ ≤
              ‖minorPermanent (appendRow M₀
                ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℂ) (· ∈ I)).symm (z, y)))
                (k + 1) le_rfl (insert i.val A)
                (by rw [Finset.card_insert_of_notMem
                  (Finset.disjoint_right.mp hdisj i.property), hA])‖).card := by
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_attach, true_and]
        rw [combine_minor_eq_update M₀ A hA I hdisj y z i]
      rw [← hcard]
    -- Bounded differences with `c_i = 1` on `Measure.pi (fun _ : I ↦ properComplexGaussianScalar)`.
    have hbd : ∀ (i : {j : Fin n // j ∈ I}) (z z' : {j : Fin n // j ∈ I} → ℂ),
        (∀ l, l ≠ i → z l = z' l) → |f z - f z'| ≤ (1 : ℝ) := by
      intro i z z' hzz'
      have hdiff : f z - f z' = ind i (z i) - ind i (z' i) := by
        dsimp only [f]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_single i (fun l _ hl ↦ ?_) (fun h ↦ (h (Finset.mem_univ i)).elim)
        rw [hzz' l hl, sub_self]
      rw [hdiff]
      dsimp only [ind]
      split_ifs <;> norm_num
    let πI := Measure.pi (fun _ : {j : Fin n // j ∈ I} ↦ properComplexGaussianScalar)
    have hsubG := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences
      (fun _ : {j : Fin n // j ∈ I} ↦ properComplexGaussianScalar) f hf_meas (fun _ ↦ (1 : ℝ)) hbd
    -- Lower bound the expectation `∫ f ∂πI ≥ |I| * exp(-1)`.
    have hEf : (I.card : ℝ) * Real.exp (-1) ≤ ∫ z, f z ∂πI := by
      have hint_term : ∀ i : {j : Fin n // j ∈ I}, Integrable (fun z ↦ ind i (z i)) πI := fun i ↦
        (integrable_const (1 : ℝ)).mono'
          ((hind_meas i).comp (measurable_pi_apply i)).aestronglyMeasurable
          (ae_of_all _ fun z ↦ by dsimp only [ind]; split_ifs <;> norm_num)
      rw [integral_finsetSum _ fun i _ ↦ hint_term i]
      have hterm_ge : ∀ i : {j : Fin n // j ∈ I}, Real.exp (-1) ≤ ∫ z, ind i (z i) ∂πI := by
        intro i
        have hmp := measurePreserving_eval
          (fun _ : {j : Fin n // j ∈ I} ↦ properComplexGaussianScalar) i
        have hi_eq := integral_map (μ := πI) hmp.measurable.aemeasurable
          (hind_meas i).aestronglyMeasurable
        rw [hmp.map_eq] at hi_eq
        rw [← hi_eq]
        have hind_eq : ind i = Set.indicator {w : ℂ | ‖minorPermanent M₀ k le_rfl A hA‖ ≤
            ‖minorPermanent (appendRow M₀ (Function.update fullY i.val w)) (k + 1) le_rfl
              (insert i.val A)
              (by rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp hdisj i.property),
                hA])‖} (fun _ ↦ (1 : ℝ)) := by
          funext w; simp [ind, Set.indicator_apply]
        have hset_meas : MeasurableSet {w : ℂ | ‖minorPermanent M₀ k le_rfl A hA‖ ≤
            ‖minorPermanent (appendRow M₀ (Function.update fullY i.val w)) (k + 1) le_rfl
              (insert i.val A)
              (by rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp hdisj i.property),
                hA])‖} :=
          measurableSet_le measurable_const
            (continuous_norm.measurable.comp
              ((measurable_minorPermanent (k + 1) le_rfl (insert i.val A) _).comp
                (measurable_appendRow.comp
                  (measurable_const.prodMk (measurable_update_right fullY i.val)))))
        rw [hind_eq, integral_indicator hset_meas, setIntegral_const, smul_eq_mul, mul_one]
        exact large_parent_has_large_child_fiber M₀ A hA
          (Finset.disjoint_right.mp hdisj i.property) fullY
      calc (I.card : ℝ) * Real.exp (-1)
          = ∑ _ : {j : Fin n // j ∈ I}, Real.exp (-1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ ∑ i : {j : Fin n // j ∈ I}, ∫ z, ind i (z i) ∂πI :=
            Finset.sum_le_sum fun i _ ↦ hterm_ge i
    -- Apply lower-tail bound via `hsubG.neg.measure_ge_le`.
    let t : ℝ := (Real.exp (-1) - 1 / 3) * (I.card : ℝ)
    have ht : 0 ≤ t := mul_nonneg (sub_nonneg.mpr one_third_lt_exp_neg_one.le) (Nat.cast_nonneg _)
    have htail := hsubG.neg.measure_ge_le ht
    have hsub_set :
        {z : {j : Fin n // j ∈ I} → ℂ |
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℂ) (· ∈ I)).symm (z, y) ∈ Bad} ⊆
        {z : {j : Fin n // j ∈ I} → ℂ | t ≤ -(f z - ∫ z', f z' ∂πI)} := by
      intro z hz
      simp only [Bad, Set.mem_ofPred_eq] at hz ⊢
      rw [← hf_eq z] at hz
      dsimp only [t]
      linarith
    have hvar : (((∑ _ : {j : Fin n // j ∈ I}, (1 : ℝ).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ)) =
        (I.card : ℝ) / 4 := by
      simp [Finset.sum_const, div_eq_mul_inv]
    have hexp_eq :
        -t ^ 2 / (2 * (((∑ _ : {j : Fin n // j ∈ I}, (1 : ℝ).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ))) =
          -cGrow * (I.card : ℝ) := by
      rw [hvar]
      have hIpos : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hIne.card_pos.ne'
      dsimp only [t, cGrow]
      field_simp [hIpos]
      ring
    have hreal_le : πI.real
        {z : {j : Fin n // j ∈ I} → ℂ |
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℂ) (· ∈ I)).symm (z, y) ∈ Bad} ≤
        Real.exp (-cGrow * I.card) := by
      calc πI.real _ ≤ πI.real {z | t ≤ -(f z - ∫ z', f z' ∂πI)} := measureReal_mono hsub_set
        _ ≤ Real.exp (-t ^ 2 /
              (2 * (((∑ _ : {j : Fin n // j ∈ I}, (1 : ℝ).toNNReal ^ 2 / 4 : ℝ≥0) : ℝ)))) := by
            simpa [Pi.neg_apply] using htail
        _ = Real.exp (-cGrow * I.card) := by rw [hexp_eq]
    rw [measureReal_def] at hreal_le
    rw [measure_pi_fintype_congr _ inferInstance]
    calc πI _ = ENNReal.ofReal (πI _).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (Real.exp (-cGrow * I.card)) := ENNReal.ofReal_le_ofReal hreal_le
  have hBad_real : (rowVector n).real Bad ≤ Real.exp (-cGrow * I.card) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad_le
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have hcompl : {x : Fin n → ℂ | (I.card : ℝ) / 3 ≤ (nu M₀ x A hA I hdisj : ℝ)} = Badᶜ := by
    ext x; simp [Bad]
  rw [hcompl, measureReal_compl hBad_meas, probReal_univ]
  linarith

/-- Lemma (`lemma:growing_many_large_minors`, Part 2, `main.tex:613`):
for `1 ≤ k`, `k < (1 - ε) n`, `Pr(E_{k+1, ε n / 3, λ} | E_{k, 1, λ}) ≥ 1 - exp(-cGrow * ε n)`. -/
theorem growing_many_large_minors_eventE {n k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ n)
    {ε lam : ℝ} (hε : 0 < ε) (hkε : (k : ℝ) ≤ (1 - ε) * n) :
    1 - Real.exp (-cGrow * (ε * n)) ≤
      ((ginibreComplex n n)[eventE n (k + 1) hk (ε * n / 3) lam |
        eventE n k (Nat.le_of_succ_le hk) 1 lam]).toReal := by
  rw [eventE_eq_preimage_prefix n k (Nat.le_of_succ_le hk) 1 lam,
    eventE_eq_preimage_prefix n (k + 1) hk (ε * n / 3) lam]
  have hp : 0 ≤ 1 - Real.exp (-cGrow * (ε * n)) := by
    have hnn : 0 ≤ cGrow * (ε * n) := by positivity [cGrow_pos]
    have : Real.exp (-cGrow * (ε * n)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hpos : 0 < (ginibreComplex n n).real
      (prefixMatrix k (Nat.le_of_succ_le hk) ⁻¹' eventEPrefix n k 1 lam) := by
    rw [← eventE_eq_preimage_prefix]
    exact measureReal_eventE_pos hk1 (Nat.le_of_succ_le hk)
      (by exact_mod_cast Nat.choose_pos (Nat.le_of_succ_le hk))
  refine cond_ge_of_row_bound hk (measurableSet_eventEPrefix n k 1 lam)
    (measurableSet_eventEPrefix n (k + 1) (ε * n / 3) lam) hp hpos fun M₀ hM₀ ↦ ?_
  have hcard_pos : 0 < heavyMinorCount M₀ k le_rfl lam := by
    have h1 : (1 : ℝ) ≤ (heavyMinorCount M₀ k le_rfl lam : ℝ) := mem_eventEPrefix_iff.mp hM₀
    exact_mod_cast (lt_of_lt_of_le zero_lt_one h1)
  rw [heavyMinorCount_eq] at hcard_pos
  obtain ⟨⟨A, hA_mem⟩, hA_filt⟩ := Finset.card_pos.mp hcard_pos
  have hA_card : A.card = k := (Finset.mem_powersetCard.mp hA_mem).2
  have hA_heavy : lam ≤ ‖minorPermanent M₀ k le_rfl A hA_card‖ :=
    (Finset.mem_filter.mp hA_filt).2
  have hI_ge : ε * (n : ℝ) ≤ (Aᶜ.card : ℝ) := by
    rw [Finset.card_compl, Fintype.card_fin, hA_card, Nat.cast_sub (Nat.le_of_succ_le hk)]
    linarith
  have hsub : {x : Fin n → ℂ | (Aᶜ.card : ℝ) / 3 ≤
      (nu M₀ x A hA_card Aᶜ disjoint_compl_right : ℝ)} ⊆
      {x : Fin n → ℂ | appendRow M₀ x ∈ eventEPrefix n (k + 1) (ε * n / 3) lam} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, mem_eventEPrefix_iff] at hx ⊢
    -- Map each `i ∈ Aᶜ` counted in `nu` injectively to `insert i A` in `heavyMinorCount`.
    let Snu := Aᶜ.attach.filter fun i ↦
      ‖minorPermanent M₀ k le_rfl A hA_card‖ ≤
        ‖minorPermanent (appendRow M₀ x) (k + 1) le_rfl (insert i.val A)
          (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp i.property), hA_card])‖
    let Sheavy :=
      (Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin n))).attach.filter fun B ↦
        lam ≤ ‖minorPermanent (appendRow M₀ x) (k + 1) le_rfl B.val
          (Finset.mem_powersetCard.mp B.property).2‖
    have hcard_le : Snu.card ≤ Sheavy.card := by
      refine Finset.card_le_card_of_injOn
        (fun i ↦ ⟨insert i.val A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp i.property), hA_card]⟩⟩)
        (fun i hi ↦ ?_) (fun i₁ _ i₂ _ heq ↦ ?_)
      · simp only [Finset.mem_coe, Sheavy, Finset.mem_filter, Finset.mem_attach, true_and]
        exact hA_heavy.trans (Finset.mem_filter.mp hi).2
      · have hset : insert i₁.val A = insert i₂.val A := congrArg Subtype.val heq
        have hmem : i₁.val ∈ insert i₂.val A := hset ▸ Finset.mem_insert_self i₁.val A
        exact Subtype.ext ((Finset.mem_insert.mp hmem).resolve_right
          (Finset.mem_compl.mp i₁.property))
    have hcard_real : (nu M₀ x A hA_card Aᶜ disjoint_compl_right : ℝ) ≤
        (heavyMinorCount (appendRow M₀ x) (k + 1) le_rfl lam : ℝ) := by
      rw [heavyMinorCount_eq]
      exact_mod_cast hcard_le
    linarith
  have hexp_le : Real.exp (-cGrow * (Aᶜ.card : ℝ)) ≤ Real.exp (-cGrow * (ε * n)) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [cGrow_pos]
  calc 1 - Real.exp (-cGrow * (ε * n))
      ≤ 1 - Real.exp (-cGrow * (Aᶜ.card : ℝ)) := by linarith
    _ ≤ (rowVector n).real {x | (Aᶜ.card : ℝ) / 3 ≤
          (nu M₀ x A hA_card Aᶜ disjoint_compl_right : ℝ)} :=
        growing_many_large_minors_nu M₀ A hA_card Aᶜ disjoint_compl_right
    _ ≤ (rowVector n).real {x | appendRow M₀ x ∈ eventEPrefix n (k + 1) (ε * n / 3) lam} :=
        measureReal_mono hsub

end Papers.arxiv_2607_22088
