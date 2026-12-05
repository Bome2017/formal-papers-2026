module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume de Dios Pont, Lukas Liehr,
   Mitchell A. Taylor, "Cantor measures with odd base do not admit Fourier frames",
   arXiv:2607.08656, https://arxiv.org/abs/2607.08656. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2607_08656/README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Base-`b` Cantor Sets and Cantor Measures

Formalization of the base-`b` Cantor set $C_b$, the fair Bernoulli product measure $\nu$ on
$\{0, 1\}^{\mathbb{N}}$, the base-`b` Cantor measure $\mu_b = \pi_{\#}\nu$, its self-similarity
and uniqueness properties, the canonical $b = 3$ identification with `cantorSet` and
`TauCeti.cantorStieltjesFunction.measure`, and word-cylinder properties for $\eta \in \{0, 1\}^m$.

## Main declarations

- **Symbolic space (`BoolSeq`) & Bernoulli measure**: `CantorFourier.BoolSeq`,
  `Papers.arxiv_2607_08656.CantorFourier.uniformBoolSeq`,
  `Papers.arxiv_2607_08656.CantorFourier.uniformBoolSeq_cylinder_fin`,
  `Papers.arxiv_2607_08656.CantorFourier.natCons`,
  `Papers.arxiv_2607_08656.CantorFourier.map_natCons_prod_uniformBoolSeq`.
- **Contractions, coding, Cantor set & measure**:
  `Papers.arxiv_2607_08656.CantorFourier.cantorContract`,
  `Papers.arxiv_2607_08656.CantorFourier.cantorCode`,
  `Papers.arxiv_2607_08656.CantorFourier.cantorSetBase`,
  `Papers.arxiv_2607_08656.CantorFourier.cantorMeasure`,
  `Papers.arxiv_2607_08656.CantorFourier.cantorMeasure_eq_selfSimilar`,
  `Papers.arxiv_2607_08656.CantorFourier.integral_cantorMeasure_eq_selfSimilar`,
  `Papers.arxiv_2607_08656.CantorFourier.eq_cantorMeasure_of_selfSimilar`,
  `Papers.arxiv_2607_08656.CantorFourier.cantorSetBase_three_eq`,
  `Papers.arxiv_2607_08656.CantorFourier.cantorMeasure_three_eq`.
- **Words & cylinders**: `Papers.arxiv_2607_08656.CantorFourier.wordAffineShift`,
  `Papers.arxiv_2607_08656.CantorFourier.wordContract`,
  `Papers.arxiv_2607_08656.CantorFourier.wordContract_eq`,
  `Papers.arxiv_2607_08656.CantorFourier.wordCylinder`,
  `Papers.arxiv_2607_08656.CantorFourier.disjoint_wordCylinder`,
  `Papers.arxiv_2607_08656.CantorFourier.cantorCode_mem_wordCylinder_iff`,
  `Papers.arxiv_2607_08656.CantorFourier.cantorMeasure_wordCylinder`,
  `Papers.arxiv_2607_08656.CantorFourier.cantorMeasureReal_wordCylinder`,
  `Papers.arxiv_2607_08656.CantorFourier.setIntegral_wordCylinder`.

## Source correspondence

arXiv:2607.08656:
- Section 2 (`\label{sec:2}`), `\label{eq:self-similar}`, `\label{eq:self-similar-integral}`,
  `\label{prop:cantor-measure}`, `\label{eq:affine-cylinder}`, `\label{eq:cylinder-mass-support}`,
  `\label{eq:cylinder-integral}`.
- Section 5.1 (symbolic space, `uniformBoolSeq`, coding map, and base-`b` Cantor measure; adapted
  from the deprecated `PMF.uniformOfFintype` to `Measure.uniformOfFinset`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2607_08656.CantorFourier

section Bernoulli

/-- The symbolic space of infinite binary sequences `ℕ → Fin 2`. -/
abbrev BoolSeq : Type := ℕ → Fin 2

/-- The fair Bernoulli product measure on `BoolSeq`, built as the infinite product of the uniform
probability measure on `Fin 2`. -/
noncomputable def uniformBoolSeq : Measure BoolSeq :=
  Measure.infinitePi (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)))

/-- Definitional unfolding of `uniformBoolSeq`. -/
theorem uniformBoolSeq_def :
    uniformBoolSeq =
      Measure.infinitePi (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) :=
  rfl

private lemma isProbabilityMeasure_uniformFinTwo :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) :=
  ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin,
      Nat.cast_ofNat]
    exact ENNReal.div_self (by norm_num) (by norm_num)⟩

private lemma uniformFinTwo_singleton (d : Fin 2) :
    Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)) {d} = (2⁻¹ : ℝ≥0∞) := by
  simp [Measure.uniformOfFinset_apply_singleton]

private lemma uniformFinTwo_eq_add_dirac :
    Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 := by
  rw [Measure.uniformOfFinset, Fin.sum_univ_two]
  simp

/-- `uniformBoolSeq` is a probability measure. -/
instance : IsProbabilityMeasure uniformBoolSeq := by
  rw [uniformBoolSeq_def]
  have := isProbabilityMeasure_uniformFinTwo
  infer_instance

/-- Every finite-prefix cylinder of length `m` has `uniformBoolSeq` measure `2⁻¹ ^ m`. -/
theorem uniformBoolSeq_cylinder_fin {m : ℕ} (η : Fin m → Fin 2) :
    uniformBoolSeq {ω | ∀ i : Fin m, ω i.1 = η i} = (2⁻¹ : ℝ≥0∞) ^ m := by
  have := isProbabilityMeasure_uniformFinTwo
  let t : ℕ → Set (Fin 2) := fun i ↦ if h : i < m then {η ⟨i, h⟩} else Set.univ
  have hcyl : {ω : BoolSeq | ∀ i : Fin m, ω i.1 = η i} =
      Set.pi (Finset.range m : Set ℕ) t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, t]
    refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
    · simp only [hi, ↓reduceDIte, Set.mem_singleton_iff]
      exact h ⟨i, hi⟩
    · have hi := h i.1 i.2
      simp only [show i.1 < m from i.2, ↓reduceDIte, Set.mem_singleton_iff] at hi
      exact hi
  rw [hcyl, uniformBoolSeq_def,
    Measure.infinitePi_pi _ fun i _ ↦ MeasurableSet.of_discrete]
  have hprod : ∏ i ∈ Finset.range m,
      Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)) (t i) =
      ∏ _i ∈ Finset.range m, (2⁻¹ : ℝ≥0∞) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    rw [show t i = {η ⟨i, him⟩} by dsimp only [t]; split_ifs; rfl]
    exact uniformFinTwo_singleton _
  rw [hprod, Finset.prod_const, Finset.card_range]

/-- Prepending a binary digit `d : Fin 2` at index `0` to an infinite binary sequence. -/
def natCons (d : Fin 2) (ω : BoolSeq) : BoolSeq :=
  fun k ↦ match k with
  | 0 => d
  | k + 1 => ω k

/-- Value of `natCons` at index `0`. -/
@[simp]
theorem natCons_zero (d : Fin 2) (ω : BoolSeq) : natCons d ω 0 = d := rfl

/-- Value of `natCons` at a successor index `k + 1`. -/
@[simp]
theorem natCons_succ (d : Fin 2) (ω : BoolSeq) (k : ℕ) : natCons d ω (k + 1) = ω k := rfl

/-- The shift-prepend map `(d, ω) ↦ natCons d ω` is measurable. -/
@[fun_prop]
theorem measurable_natCons_prod : Measurable (fun p : Fin 2 × BoolSeq ↦ natCons p.1 p.2) := by
  rw [measurable_pi_iff]
  intro k
  cases k with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

/-- Prepending an independent fair binary digit preserves `uniformBoolSeq`. -/
theorem map_natCons_prod_uniformBoolSeq :
    ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))).prod uniformBoolSeq).map
      (fun p ↦ natCons p.1 p.2) = uniformBoolSeq := by
  have := isProbabilityMeasure_uniformFinTwo
  rw [uniformBoolSeq_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_natCons_prod (.pi s.countable_toSet fun i _ ↦ ht i)]
  classical
  let s' : Finset ℕ := (s.erase 0).preimage Nat.succ Nat.succ_injective.injOn
  let A : Set (Fin 2) := if 0 ∈ s then t 0 else Set.univ
  let B : Set BoolSeq := Set.pi (s' : Set ℕ) (fun k ↦ t (k + 1))
  have hpre : (fun p : Fin 2 × BoolSeq ↦ natCons p.1 p.2) ⁻¹' Set.pi (s : Set ℕ) t = A ×ˢ B := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, A, B, s']
    constructor
    · intro hp
      refine ⟨?_, fun k hk ↦ ?_⟩
      · split_ifs with h0 <;> [simpa using hp 0 h0; trivial]
      · simp only [Finset.mem_preimage, Finset.mem_erase] at hk; simpa using hp (k + 1) hk.2
    · rintro ⟨hp1, hp2⟩ i hi
      cases i with
      | zero => simpa [A, hi] using hp1
      | succ k =>
        simpa using hp2 k (Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k, hi⟩))
  have hA : MeasurableSet A := by by_cases h0 : 0 ∈ s <;> simp [A, h0]
  have hB : MeasurableSet B := .pi s'.countable_toSet fun k _ ↦ ht (k + 1)
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun k _ ↦ ht (k + 1))]
  have hs' : ∏ k ∈ s', Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)) (t (k + 1)) =
      ∏ i ∈ s.erase 0, Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)) (t i) := by
    refine Finset.prod_nbij (· + 1)
      (fun k hk ↦ Finset.mem_erase.mpr
        ⟨Nat.succ_ne_zero _, (Finset.mem_erase.mp (Finset.mem_preimage.mp hk)).2⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun i hi ↦ ?_) fun _ _ ↦ rfl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_erase.mp hi).1
    exact ⟨k, Finset.mem_preimage.mpr hi, rfl⟩
  rw [hs']
  by_cases h0 : 0 ∈ s
  · simp only [A, h0, ↓reduceIte]
    exact Finset.mul_prod_erase s
      (fun i ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)) (t i)) h0
  · simp only [A, h0, ↓reduceIte, measure_univ, one_mul, Finset.erase_eq_of_notMem h0]

end Bernoulli

section CantorMeasure

/-- The base-`b` affine contraction `T_d(x) = (x + 2d) / b` for `d ∈ {0, 1}`. -/
noncomputable def cantorContract (b : ℝ) (d : Fin 2) (x : ℝ) : ℝ :=
  (x + 2 * (d : ℕ)) / b

/-- Function-level unfolding of `cantorContract`. -/
theorem cantorContract_def (b : ℝ) (d : Fin 2) :
    cantorContract b d = fun x ↦ (x + 2 * (d : ℕ)) / b := rfl

/-- Pointwise evaluation of `cantorContract`. -/
@[simp, grind =]
theorem cantorContract_apply (b : ℝ) (d : Fin 2) (x : ℝ) :
    cantorContract b d x = (x + 2 * (d : ℕ)) / b := rfl

/-- Each contraction `cantorContract b d` is continuous. -/
@[fun_prop]
theorem continuous_cantorContract (b : ℝ) (d : Fin 2) : Continuous (cantorContract b d) := by
  rw [cantorContract_def]; fun_prop

/-- Each contraction `cantorContract b d` is measurable. -/
@[fun_prop]
theorem measurable_cantorContract (b : ℝ) (d : Fin 2) : Measurable (cantorContract b d) :=
  (continuous_cantorContract b d).measurable

/-- For `b ≠ 0`, the contraction `cantorContract b d` is injective. -/
theorem injective_cantorContract {b : ℝ} (hb : b ≠ 0) (d : Fin 2) :
    Function.Injective (cantorContract b d) := by
  intro x y hxy; rw [cantorContract_apply, cantorContract_apply, div_left_inj₀ hb] at hxy; linarith

/-- The base-`b` Cantor coding map `π(ω) = ∑' n, 2 * ω n / b ^ (n + 1)`. -/
noncomputable def cantorCode (b : ℝ) (ω : BoolSeq) : ℝ :=
  ∑' n : ℕ, 2 * ((ω n : ℕ) : ℝ) / b ^ (n + 1)

/-- Definitional unfolding of `cantorCode`. -/
theorem cantorCode_def (b : ℝ) (ω : BoolSeq) :
    cantorCode b ω = ∑' n : ℕ, 2 * ((ω n : ℕ) : ℝ) / b ^ (n + 1) := rfl

private lemma cantorCode_term_le {b : ℝ} (hb : 0 < b) (ω : BoolSeq) (n : ℕ) :
    2 * ((ω n : ℕ) : ℝ) / b ^ (n + 1) ≤ (2 / b) * (b⁻¹ : ℝ) ^ n := by
  have hdigit : ((ω n : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (ω n).isLt
  calc 2 * ((ω n : ℕ) : ℝ) / b ^ (n + 1)
    _ ≤ 2 * 1 / b ^ (n + 1) := by gcongr
    _ = (2 / b) * (b⁻¹ : ℝ) ^ n := by rw [pow_succ', inv_pow]; ring

/-- For `1 < b`, the series defining `cantorCode b ω` is summable. -/
theorem summable_cantorCode_term {b : ℝ} (hb : 1 < b) (ω : BoolSeq) :
    Summable (fun n : ℕ ↦ 2 * ((ω n : ℕ) : ℝ) / b ^ (n + 1)) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (cantorCode_term_le (zero_lt_one.trans hb) ω)
    (Summable.mul_left _ (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb)))

/-- For `0 < b`, `cantorCode b ω` is nonnegative. -/
theorem cantorCode_nonneg {b : ℝ} (hb : 0 < b) (ω : BoolSeq) : 0 ≤ cantorCode b ω :=
  tsum_nonneg fun n ↦ div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (pow_nonneg hb.le (n + 1))

/-- For `1 < b`, `cantorCode b ω` is bounded above by `2 / (b - 1)`. -/
theorem cantorCode_le {b : ℝ} (hb : 1 < b) (ω : BoolSeq) : cantorCode b ω ≤ 2 / (b - 1) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hgeom : Summable (fun n : ℕ ↦ (2 / b) * (b⁻¹ : ℝ) ^ n) :=
    Summable.mul_left _ (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb))
  have hsum : (∑' n : ℕ, (2 / b) * (b⁻¹ : ℝ) ^ n) = 2 / (b - 1) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb)]
    have hb1 : b - 1 ≠ 0 := (sub_pos.mpr hb).ne'
    have hbne : b ≠ 0 := hb0.ne'
    field_simp
  rw [cantorCode_def, ← hsum]
  exact (summable_cantorCode_term hb ω).tsum_le_tsum (cantorCode_term_le hb0 ω) hgeom

/-- Prepending a digit `d` in symbolic space corresponds to applying `cantorContract b d`. -/
theorem cantorCode_natCons {b : ℝ} (hb : 1 < b) (d : Fin 2) (ω : BoolSeq) :
    cantorCode b (natCons d ω) = cantorContract b d (cantorCode b ω) := by
  have hb0 : b ≠ 0 := (zero_lt_one.trans hb).ne'
  rw [cantorCode_def, (summable_cantorCode_term hb (natCons d ω)).tsum_eq_zero_add]
  simp only [natCons_zero, zero_add, pow_one, natCons_succ]
  have hshift : (∑' n : ℕ, 2 * ((ω n : ℕ) : ℝ) / b ^ (n + 1 + 1)) = b⁻¹ * cantorCode b ω := by
    rw [cantorCode_def, ← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [pow_succ]; ring
  rw [hshift, cantorContract_apply]; field_simp [hb0]; ring

/-- For `1 < b`, the coding map `cantorCode b` is continuous. -/
@[fun_prop]
theorem continuous_cantorCode {b : ℝ} (hb : 1 < b) : Continuous (cantorCode b) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  refine continuous_tsum (u := fun n : ℕ ↦ (2 / b) * (b⁻¹ : ℝ) ^ n) (fun n ↦ ?_)
    (Summable.mul_left _ (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb)))
    fun n ω ↦ ?_
  · have hcoord : Continuous (fun ω : BoolSeq ↦ ((ω n : ℕ) : ℝ)) :=
      (continuous_of_discreteTopology (f := fun d : Fin 2 ↦ ((d : ℕ) : ℝ))).comp
        (continuous_apply n)
    fun_prop
  · rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (pow_nonneg hb0.le (n + 1)))]
    exact cantorCode_term_le hb0 ω n

/-- For `1 < b`, the coding map `cantorCode b` is measurable. -/
@[fun_prop]
theorem measurable_cantorCode {b : ℝ} (hb : 1 < b) : Measurable (cantorCode b) :=
  (continuous_cantorCode hb).measurable

/-- The base-`b` Cantor set `C_b`, defined as the range of `cantorCode b`. -/
noncomputable def cantorSetBase (b : ℝ) : Set ℝ := Set.range (cantorCode b)

/-- Definitional unfolding of `cantorSetBase`. -/
theorem cantorSetBase_def (b : ℝ) : cantorSetBase b = Set.range (cantorCode b) := rfl

/-- For `1 < b`, `cantorSetBase b` lies in `[0, 2 / (b - 1)]`. -/
theorem cantorSetBase_subset_Icc {b : ℝ} (hb : 1 < b) :
    cantorSetBase b ⊆ Set.Icc 0 (2 / (b - 1)) := by
  rintro x ⟨ω, rfl⟩
  exact ⟨cantorCode_nonneg (zero_lt_one.trans hb) ω, cantorCode_le hb ω⟩

/-- For `1 < b`, `cantorSetBase b` is compact. -/
theorem isCompact_cantorSetBase {b : ℝ} (hb : 1 < b) : IsCompact (cantorSetBase b) := by
  rw [cantorSetBase_def, ← Set.image_univ]
  exact isCompact_univ.image (continuous_cantorCode hb)

/-- For `1 < b`, `cantorSetBase b` is closed. -/
theorem isClosed_cantorSetBase {b : ℝ} (hb : 1 < b) : IsClosed (cantorSetBase b) :=
  (isCompact_cantorSetBase hb).isClosed

/-- For `1 < b`, `cantorSetBase b` is Borel measurable. -/
theorem measurableSet_cantorSetBase {b : ℝ} (hb : 1 < b) : MeasurableSet (cantorSetBase b) :=
  (isClosed_cantorSetBase hb).measurableSet

/-- Self-similar decomposition of `cantorSetBase b` for `1 < b`. -/
theorem cantorSetBase_eq_union {b : ℝ} (hb : 1 < b) :
    cantorSetBase b =
      cantorContract b 0 '' cantorSetBase b ∪ cantorContract b 1 '' cantorSetBase b := by
  ext x; simp only [cantorSetBase_def, Set.mem_range, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨ω, rfl⟩
    have hω : natCons (ω 0) (fun k ↦ ω (k + 1)) = ω := by ext k; cases k <;> rfl
    have hsplit : cantorCode b ω = cantorContract b (ω 0) (cantorCode b (fun k ↦ ω (k + 1))) := by
      rw [← cantorCode_natCons hb, hω]
    generalize ω 0 = d at hsplit
    fin_cases d
    · exact Or.inl ⟨cantorCode b (fun k ↦ ω (k + 1)), ⟨_, rfl⟩, hsplit.symm⟩
    · exact Or.inr ⟨cantorCode b (fun k ↦ ω (k + 1)), ⟨_, rfl⟩, hsplit.symm⟩
  · rintro (⟨y, ⟨ω, rfl⟩, rfl⟩ | ⟨y, ⟨ω, rfl⟩, rfl⟩)
    · exact ⟨natCons 0 ω, cantorCode_natCons hb 0 ω⟩
    · exact ⟨natCons 1 ω, cantorCode_natCons hb 1 ω⟩

/-- The base-`b` Cantor measure `μ_b`, defined as the pushforward of `uniformBoolSeq` under
`cantorCode b`. -/
noncomputable def cantorMeasure (b : ℝ) : Measure ℝ := Measure.map (cantorCode b) uniformBoolSeq

/-- Definitional unfolding of `cantorMeasure`. -/
theorem cantorMeasure_def (b : ℝ) :
    cantorMeasure b = Measure.map (cantorCode b) uniformBoolSeq := rfl

/-- For `1 < b`, `cantorMeasure b` is a probability measure. -/
theorem isProbabilityMeasure_cantorMeasure {b : ℝ} (hb : 1 < b) :
    IsProbabilityMeasure (cantorMeasure b) :=
  ⟨by rw [cantorMeasure_def, Measure.map_apply (measurable_cantorCode hb) .univ,
    Set.preimage_univ, measure_univ]⟩

/-- For `1 < b`, `cantorMeasure b` assigns full mass `1` to `cantorSetBase b`. -/
theorem cantorMeasure_cantorSetBase {b : ℝ} (hb : 1 < b) :
    cantorMeasure b (cantorSetBase b) = 1 := by
  rw [cantorMeasure_def,
    Measure.map_apply (measurable_cantorCode hb) (measurableSet_cantorSetBase hb),
    cantorSetBase_def, Set.preimage_range (f := cantorCode b), measure_univ]

private lemma map_prod_uniformFinTwo {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    (g : Fin 2 → α → ℝ) (hg0 : Measurable (g 0)) (hg1 : Measurable (g 1)) :
    ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))).prod ν).map
        (fun p : Fin 2 × α ↦ g p.1 p.2) =
      (2⁻¹ : ℝ≥0∞) • ν.map (g 0) + (2⁻¹ : ℝ≥0∞) • ν.map (g 1) := by
  have heq : (fun p : Fin 2 × α ↦ g p.1 p.2) =
      fun p : Fin 2 × α ↦ if p.1 = 0 then g 0 p.2 else g 1 p.2 := by
    ext ⟨d, x⟩; fin_cases d <;> rfl
  have hg : Measurable (fun p : Fin 2 × α ↦ g p.1 p.2) := by
    rw [heq]
    exact Measurable.ite (measurable_fst (MeasurableSet.singleton 0))
      (hg0.comp measurable_snd) (hg1.comp measurable_snd)
  rw [uniformFinTwo_eq_add_dirac, Measure.add_prod, Measure.prod_smul_left,
    Measure.prod_smul_left, Measure.dirac_prod, Measure.dirac_prod,
    Measure.map_add _ _ hg, Measure.map_smul _ hg.aemeasurable,
    Measure.map_smul _ hg.aemeasurable,
    Measure.map_map hg measurable_prodMk_left, Measure.map_map hg measurable_prodMk_left]
  rfl

/-- For `1 < b`, `cantorMeasure b` satisfies the self-similarity identity. -/
theorem cantorMeasure_eq_selfSimilar {b : ℝ} (hb : 1 < b) :
    cantorMeasure b =
      (2⁻¹ : ℝ≥0∞) • (cantorMeasure b).map (cantorContract b 0) +
        (2⁻¹ : ℝ≥0∞) • (cantorMeasure b).map (cantorContract b 1) := by
  have hm := measurable_cantorCode hb
  have hc0 := measurable_cantorContract b 0
  have hc1 := measurable_cantorContract b 1
  have h1 : cantorMeasure b =
      ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))).prod uniformBoolSeq).map
        (fun p : Fin 2 × BoolSeq ↦ (cantorContract b p.1 ∘ cantorCode b) p.2) := by
    rw [cantorMeasure_def]
    conv_lhs => rw [← map_natCons_prod_uniformBoolSeq]
    rw [Measure.map_map hm measurable_natCons_prod]
    congr 1; ext ⟨d, ω⟩; exact cantorCode_natCons hb d ω
  conv_lhs =>
    rw [h1, map_prod_uniformFinTwo (fun d ↦ cantorContract b d ∘ cantorCode b)
        (hc0.comp hm) (hc1.comp hm),
      ← Measure.map_map hc0 hm, ← Measure.map_map hc1 hm, ← cantorMeasure_def]

private lemma integral_of_selfSimilar {b : ℝ} {μ : Measure ℝ}
    (hμ : μ = (2⁻¹ : ℝ≥0∞) • μ.map (cantorContract b 0) +
      (2⁻¹ : ℝ≥0∞) • μ.map (cantorContract b 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = (2 : ℝ)⁻¹ •
      (∫ x, f (cantorContract b 0 x) ∂μ + ∫ x, f (cantorContract b 1 x) ∂μ) := by
  have hf_add : Integrable f
      ((2⁻¹ : ℝ≥0∞) • μ.map (cantorContract b 0) +
        (2⁻¹ : ℝ≥0∞) • μ.map (cantorContract b 1)) := by rwa [← hμ]
  have h0s := (integrable_add_measure.mp hf_add).1
  have h1s := (integrable_add_measure.mp hf_add).2
  have h0 := (integrable_smul_measure (c := (2⁻¹ : ℝ≥0∞)) (by norm_num) (by norm_num)).mp h0s
  have h1 := (integrable_smul_measure (c := (2⁻¹ : ℝ≥0∞)) (by norm_num) (by norm_num)).mp h1s
  conv_lhs => rw [hμ]
  rw [integral_add_measure h0s h1s, integral_smul_measure, integral_smul_measure,
    integral_map (measurable_cantorContract b 0).aemeasurable h0.aestronglyMeasurable,
    integral_map (measurable_cantorContract b 1).aemeasurable h1.aestronglyMeasurable,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_add]

/-- Self-similarity integral identity for `cantorMeasure b` when `1 < b`. -/
theorem integral_cantorMeasure_eq_selfSimilar {b : ℝ} (hb : 1 < b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f (cantorMeasure b)) :
    ∫ x, f x ∂(cantorMeasure b) = (2 : ℝ)⁻¹ •
      (∫ x, f (cantorContract b 0 x) ∂(cantorMeasure b) +
        ∫ x, f (cantorContract b 1 x) ∂(cantorMeasure b)) :=
  integral_of_selfSimilar (cantorMeasure_eq_selfSimilar hb) hf

private lemma charFun_of_selfSimilar {b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ = (2⁻¹ : ℝ≥0∞) • μ.map (cantorContract b 0) +
      (2⁻¹ : ℝ≥0∞) • μ.map (cantorContract b 1)) (t : ℝ) :
    charFun μ t =
      ((1 + Complex.exp (((2 * (t / b) : ℝ) : ℂ) * Complex.I)) / 2) * charFun μ (t / b) := by
  have hint : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; rfl,
        Complex.norm_exp_ofReal_mul_I])
  have hsplit := integral_of_selfSimilar hμ hint
  simp_rw [charFun_apply_real] at *
  rw [hsplit]
  have h0 : (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (cantorContract b 0 x : ℂ) * Complex.I)) =
      fun x : ℝ ↦ Complex.exp (((t / b : ℝ) : ℂ) * (x : ℂ) * Complex.I) := by
    ext x; simp only [cantorContract_apply, Fin.val_zero, CharP.cast_eq_zero, mul_zero, add_zero]
    congr 2; push_cast; ring
  have h1 : (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (cantorContract b 1 x : ℂ) * Complex.I)) =
      fun x : ℝ ↦ Complex.exp (((2 * (t / b) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((t / b : ℝ) : ℂ) * (x : ℂ) * Complex.I) := by
    ext x; simp only [cantorContract_apply, Fin.val_one, Nat.cast_one, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [h0, h1, integral_const_mul, Complex.real_smul]; push_cast; ring

/-- Uniqueness of the self-similar probability measure on `ℝ` for `1 < b`. -/
theorem eq_cantorMeasure_of_selfSimilar {b : ℝ} (hb : 1 < b) {μ : Measure ℝ}
    [IsProbabilityMeasure μ]
    (hμ : μ = (2⁻¹ : ℝ≥0∞) • μ.map (cantorContract b 0) +
      (2⁻¹ : ℝ≥0∞) • μ.map (cantorContract b 1)) :
    μ = cantorMeasure b := by
  have hprob : IsProbabilityMeasure (cantorMeasure b) := isProbabilityMeasure_cantorMeasure hb
  let ν := cantorMeasure b
  have hν := cantorMeasure_eq_selfSimilar hb
  have hbound : ∀ (n : ℕ) (t : ℝ),
      ‖charFun μ t - charFun ν t‖ ≤ ‖charFun μ (t / b ^ n) - charFun ν (t / b ^ n)‖ := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have hmul : charFun μ t - charFun ν t =
          ((1 + Complex.exp (((2 * (t / b) : ℝ) : ℂ) * Complex.I)) / 2) *
            (charFun μ (t / b) - charFun ν (t / b)) := by
        rw [charFun_of_selfSimilar hμ t, charFun_of_selfSimilar hν t]; ring
      have hc : ‖(1 + Complex.exp (((2 * (t / b) : ℝ) : ℂ) * Complex.I)) / 2‖ ≤ 1 := by
        rw [norm_div, Complex.norm_ofNat]
        have htri : ‖1 + Complex.exp (((2 * (t / b) : ℝ) : ℂ) * Complex.I)‖ ≤ 2 :=
          (norm_add_le _ _).trans_eq (by rw [norm_one, Complex.norm_exp_ofReal_mul_I]; norm_num)
        linarith
      calc ‖charFun μ t - charFun ν t‖
        _ = ‖(1 + Complex.exp (((2 * (t / b) : ℝ) : ℂ) * Complex.I)) / 2‖ *
              ‖charFun μ (t / b) - charFun ν (t / b)‖ := by rw [hmul, norm_mul]
        _ ≤ 1 * ‖charFun μ (t / b) - charFun ν (t / b)‖ := by gcongr
        _ = ‖charFun μ (t / b) - charFun ν (t / b)‖ := one_mul _
        _ ≤ ‖charFun μ ((t / b) / b ^ n) - charFun ν ((t / b) / b ^ n)‖ := ih (t / b)
        _ = ‖charFun μ (t / b ^ (n + 1)) - charFun ν (t / b ^ (n + 1))‖ := by
            rw [div_div, pow_succ']
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have htend_arg : Tendsto (fun n : ℕ ↦ t / b ^ n) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (b⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by
        rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans hb))]
        exact inv_lt_one_of_one_lt₀ hb)
    simpa [div_eq_mul_inv, inv_pow] using hpow.const_mul t
  have hcont : Continuous (fun s : ℝ ↦ ‖charFun μ s - charFun ν s‖) :=
    (continuous_charFun.sub continuous_charFun).norm
  have htend : Tendsto (fun n : ℕ ↦ ‖charFun μ (t / b ^ n) - charFun ν (t / b ^ n)‖) atTop
      (𝓝 ‖charFun μ 0 - charFun ν 0‖) := (hcont.tendsto 0).comp htend_arg
  have h0 : ‖charFun μ 0 - charFun ν 0‖ = 0 := by simp
  rw [h0] at htend
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall fun n ↦ hbound n t)))

private lemma cantorCode_three_eq_ofDigits (ω : BoolSeq) :
    cantorCode 3 ω = (cantorSetEquivNatToBool.symm (fun n ↦ decide (ω n = 1)) : ℝ) := by
  change cantorCode 3 ω = Real.ofDigits (fun n ↦ cond (decide (ω n = 1)) (2 : Fin 3) 0)
  rw [Real.ofDigits, cantorCode_def]
  refine tsum_congr fun n ↦ ?_
  simp only [Real.ofDigitsTerm]
  generalize ω n = d; fin_cases d <;> norm_num [div_eq_mul_inv]

/-- For `b = 3`, `cantorSetBase 3` coincides with Mathlib's `cantorSet`. -/
theorem cantorSetBase_three_eq : cantorSetBase 3 = cantorSet := by
  ext x; rw [cantorSetBase_def]
  constructor
  · rintro ⟨ω, rfl⟩; rw [cantorCode_three_eq_ofDigits]; exact (cantorSetEquivNatToBool.symm _).2
  · intro hx
    let s : ℕ → Bool := cantorSetEquivNatToBool ⟨x, hx⟩
    let ω : BoolSeq := fun n ↦ if s n then 1 else 0
    have hs : (fun n ↦ decide (ω n = 1)) = s := by
      ext n; cases hs_n : s n <;> simp [ω, hs_n]
    exact ⟨ω, by rw [cantorCode_three_eq_ofDigits, hs, Equiv.symm_apply_apply]⟩

private lemma cantorFunction_selfSimilar (x : ℝ) :
    TauCeti.cantorFunction x =
      (TauCeti.cantorFunction (3 * x) + TauCeti.cantorFunction (3 * x - 2)) / 2 := by
  let h : ℝ → ℝ := fun y ↦
    TauCeti.cantorFunction y -
      (TauCeti.cantorFunction (3 * y) + TauCeti.cantorFunction (3 * y - 2)) / 2
  rw [← sub_eq_zero]; change h x = 0
  have hcont : Continuous h := by have hc := TauCeti.continuous_cantorFunction; fun_prop
  have honCantor : ∀ y ∈ cantorSet, h y = 0 := by
    intro y hy
    let s : ℕ → Bool := cantorSetEquivNatToBool ⟨y, hy⟩
    let s' : ℕ → Bool := fun k ↦ s (k + 1)
    have hy_eq : (cantorSetEquivNatToBool.symm s : ℝ) = y := by rw [Equiv.symm_apply_apply]
    have htern : (cantorSetEquivNatToBool.symm s : ℝ) =
        ((cond (s 0) (2 : Fin 3) 0 : ℕ) : ℝ) / 3 +
          (cantorSetEquivNatToBool.symm s' : ℝ) / 3 := by
      change Real.ofDigits (fun i ↦ cond (s i) (2 : Fin 3) 0) =
        ((cond (s 0) (2 : Fin 3) 0 : ℕ) : ℝ) / 3 +
          Real.ofDigits (fun i ↦ cond (s' i) (2 : Fin 3) 0) / 3
      rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]
      cases hs0 : s 0 <;> simp [hs0, Real.ofDigitsTerm, s', div_eq_mul_inv] <;> ring
    have hdyad : TauCeti.cantorFunction (cantorSetEquivNatToBool.symm s) =
        ((cond (s 0) (1 : Fin 2) 0 : ℕ) : ℝ) / 2 +
          TauCeti.cantorFunction (cantorSetEquivNatToBool.symm s') / 2 := by
      rw [TauCeti.cantorFunction_cantorSetEquivNatToBool_symm,
        TauCeti.cantorFunction_cantorSetEquivNatToBool_symm, Real.ofDigits_eq_sum_add_ofDigits _ 1]
      cases hs0 : s 0 <;> simp [hs0, Real.ofDigitsTerm, s', div_eq_mul_inv] <;> ring
    have hs'_bounds := cantorSet_subset_unitInterval (cantorSetEquivNatToBool.symm s').2
    rw [← hy_eq]; simp only [h]
    cases hs0 : s 0
    · have h3y : 3 * (cantorSetEquivNatToBool.symm s : ℝ) =
          (cantorSetEquivNatToBool.symm s' : ℝ) := by rw [htern, hs0]; simp; ring
      have h3y2 : 3 * (cantorSetEquivNatToBool.symm s : ℝ) - 2 ≤ 0 := by
        rw [h3y]; linarith [hs'_bounds.2]
      rw [hdyad, hs0, TauCeti.cantorFunction_of_nonpos h3y2, h3y]; simp
    · have h3y : 3 * (cantorSetEquivNatToBool.symm s : ℝ) =
          2 + (cantorSetEquivNatToBool.symm s' : ℝ) := by rw [htern, hs0]; simp; ring
      have h3y1 : 1 ≤ 3 * (cantorSetEquivNatToBool.symm s : ℝ) := by
        rw [h3y]; linarith [hs'_bounds.1]
      rw [hdyad, hs0, TauCeti.cantorFunction_of_one_le h3y1,
        show 3 * (cantorSetEquivNatToBool.symm s : ℝ) - 2 =
          (cantorSetEquivNatToBool.symm s' : ℝ) by linarith]; simp; ring
  by_cases hx0 : x ≤ 0
  · simp [h, TauCeti.cantorFunction_of_nonpos hx0,
      TauCeti.cantorFunction_of_nonpos (by linarith : 3 * x ≤ 0),
      TauCeti.cantorFunction_of_nonpos (by linarith : 3 * x - 2 ≤ 0)]
  by_cases hx1 : 1 ≤ x
  · simp [h, TauCeti.cantorFunction_of_one_le hx1,
      TauCeti.cantorFunction_of_one_le (by linarith : 1 ≤ 3 * x),
      TauCeti.cantorFunction_of_one_le (by linarith : 1 ≤ 3 * x - 2)]
  by_cases hxC : x ∈ cantorSet
  · exact honCantor x hxC
  push Not at hx0 hx1
  let A : Set ℝ := cantorSet ∩ Set.Iic x
  have hA_bdd : BddAbove A := ⟨x, fun _ hy ↦ hy.2⟩
  let a := sSup A
  have ha_mem : a ∈ A :=
    (isClosed_cantorSet.inter isClosed_Iic).csSup_mem ⟨0, zero_mem_cantorSet, hx0.le⟩ hA_bdd
  have ha_lt : a < x := lt_of_le_of_ne ha_mem.2 fun heq ↦ hxC (heq ▸ ha_mem.1)
  have hderiv : ∀ y ∈ Set.Ioo a x, HasDerivAt h 0 y := by
    intro y hy
    have hyC : y ∉ cantorSet := fun hyC ↦ not_lt.mpr (le_csSup hA_bdd ⟨hyC, hy.2.le⟩) hy.1
    have h3y : 3 * y ∉ cantorSet := fun hm ↦
      hyC (cantorSet_eq_union_halves ▸ Or.inl ⟨3 * y, hm, by ring⟩)
    have h3y2 : 3 * y - 2 ∉ cantorSet := fun hm ↦
      hyC (cantorSet_eq_union_halves ▸ Or.inr ⟨3 * y - 2, hm, by ring⟩)
    have d2 : HasDerivAt (fun z ↦ TauCeti.cantorFunction (3 * z)) 0 y := by
      simpa only [Function.comp_def, id_eq, zero_mul] using
        (TauCeti.hasDerivAt_cantorFunction_of_notMem h3y).comp y ((hasDerivAt_id y).const_mul 3)
    have d3 : HasDerivAt (fun z ↦ TauCeti.cantorFunction (3 * z - 2)) 0 y := by
      simpa only [Function.comp_def, id_eq, zero_mul] using
        (TauCeti.hasDerivAt_cantorFunction_of_notMem h3y2).comp y
          (((hasDerivAt_id y).const_mul 3).sub_const 2)
    have dsum : HasDerivAt (fun z ↦
        (TauCeti.cantorFunction (3 * z) + TauCeti.cantorFunction (3 * z - 2)) / 2) 0 y := by
      simpa only [add_zero, zero_div] using (d2.fun_add d3).div_const 2
    simpa only [h, sub_zero] using
      (TauCeti.hasDerivAt_cantorFunction_of_notMem hyC).fun_sub dsum
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ ↦ 0) ha_lt hcont.continuousOn hderiv
  have hsub : h x - h a = 0 :=
    (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr ha_lt.ne')
  linarith [honCantor a ha_mem.1]

/-- For `b = 3`, `cantorMeasure 3` coincides with `TauCeti.cantorStieltjesFunction.measure`. -/
theorem cantorMeasure_three_eq : cantorMeasure 3 = TauCeti.cantorStieltjesFunction.measure := by
  let μ := TauCeti.cantorStieltjesFunction.measure
  have hbot : Tendsto (⇑TauCeti.cantorStieltjesFunction) atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun x hx ↦ by
      simp [TauCeti.coe_cantorStieltjesFunction, TauCeti.cantorFunction_of_nonpos hx])
  have hself : μ = (2⁻¹ : ℝ≥0∞) • μ.map (cantorContract 3 0) +
      (2⁻¹ : ℝ≥0∞) • μ.map (cantorContract 3 1) := by
    refine Measure.ext_of_Iic μ _ fun x ↦ ?_
    have h0pre : cantorContract 3 0 ⁻¹' Set.Iic x = Set.Iic (3 * x) := by
      ext y; simp only [Set.mem_preimage, Set.mem_Iic, cantorContract_apply, Fin.val_zero,
        CharP.cast_eq_zero, mul_zero, add_zero]
      exact ⟨fun hy ↦ by linarith, fun hy ↦ by linarith⟩
    have h1pre : cantorContract 3 1 ⁻¹' Set.Iic x = Set.Iic (3 * x - 2) := by
      ext y; simp only [Set.mem_preimage, Set.mem_Iic, cantorContract_apply, Fin.val_one,
        Nat.cast_one, mul_one]
      exact ⟨fun hy ↦ by linarith, fun hy ↦ by linarith⟩
    rw [add_apply, smul_apply, smul_apply,
      Measure.map_apply (measurable_cantorContract 3 0) measurableSet_Iic,
      Measure.map_apply (measurable_cantorContract 3 1) measurableSet_Iic,
      h0pre, h1pre, TauCeti.cantorStieltjesFunction.measure_Iic hbot,
      TauCeti.cantorStieltjesFunction.measure_Iic hbot,
      TauCeti.cantorStieltjesFunction.measure_Iic hbot]
    simp only [TauCeti.coe_cantorStieltjesFunction, sub_zero, smul_eq_mul]
    rw [show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (TauCeti.cantorFunction_nonneg _))
        (mul_nonneg (by norm_num) (TauCeti.cantorFunction_nonneg _)),
      cantorFunction_selfSimilar x]
    ring_nf
  exact (eq_cantorMeasure_of_selfSimilar (by norm_num : (1 : ℝ) < 3) hself).symm

end CantorMeasure

section WordsAndCylinders

/-- The affine translation `a_η = ∑ j, 2 * η j / b ^ (j + 1)` associated to a word `η`. -/
noncomputable def wordAffineShift (b : ℝ) {m : ℕ} (η : Fin m → Fin 2) : ℝ :=
  ∑ j : Fin m, 2 * ((η j : ℕ) : ℝ) / b ^ (j.1 + 1)

/-- Definitional unfolding of `wordAffineShift`. -/
theorem wordAffineShift_def (b : ℝ) {m : ℕ} (η : Fin m → Fin 2) :
    wordAffineShift b η = ∑ j : Fin m, 2 * ((η j : ℕ) : ℝ) / b ^ (j.1 + 1) := rfl

/-- `wordAffineShift` of the empty word vanishes. -/
@[simp]
theorem wordAffineShift_zero (b : ℝ) (η : Fin 0 → Fin 2) : wordAffineShift b η = 0 := by
  simp [wordAffineShift_def]

/-- Head-tail decomposition of `wordAffineShift` for a nonempty word. -/
theorem wordAffineShift_cons (b : ℝ) {m : ℕ} (η : Fin (m + 1) → Fin 2) :
    wordAffineShift b η = 2 * ((η 0 : ℕ) : ℝ) / b + b⁻¹ * wordAffineShift b (Fin.tail η) := by
  rw [wordAffineShift_def, Fin.sum_univ_succ, wordAffineShift_def, Finset.mul_sum]
  simp only [Fin.val_zero, zero_add, pow_one, Fin.val_succ, Fin.tail]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ', div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring

/-- Appending a digit `d` to a word adds `2 * d / b ^ (m + 1)` to `wordAffineShift`. -/
theorem wordAffineShift_snoc (b : ℝ) {m : ℕ} (η : Fin m → Fin 2) (d : Fin 2) :
    wordAffineShift b (Fin.snoc η d) = wordAffineShift b η + 2 * ((d : ℕ) : ℝ) / b ^ (m + 1) := by
  rw [wordAffineShift_def, Fin.sum_univ_castSucc, wordAffineShift_def]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Iterated contraction `T_η = T_{η₀} ∘ ⋯ ∘ T_{η_{m-1}}` associated to a finite word `η`. -/
noncomputable def wordContract (b : ℝ) : {m : ℕ} → (Fin m → Fin 2) → ℝ → ℝ
  | 0, _, x => x
  | _ + 1, η, x => cantorContract b (η 0) (wordContract b (Fin.tail η) x)

/-- On the empty word, `wordContract` is the identity. -/
@[simp]
theorem wordContract_zero (b : ℝ) (η : Fin 0 → Fin 2) (x : ℝ) : wordContract b η x = x := rfl

/-- Head-tail unfolding of `wordContract`. -/
theorem wordContract_cons (b : ℝ) {m : ℕ} (η : Fin (m + 1) → Fin 2) (x : ℝ) :
    wordContract b η x = cantorContract b (η 0) (wordContract b (Fin.tail η) x) := rfl

/-- Appending a digit `d` on the right composes `cantorContract b d` inside `wordContract`. -/
theorem wordContract_snoc (b : ℝ) {m : ℕ} (η : Fin m → Fin 2) (d : Fin 2) (x : ℝ) :
    wordContract b (Fin.snoc η d) x = wordContract b η (cantorContract b d x) := by
  induction m with
  | zero =>
    rw [wordContract_cons, show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last,
      wordContract_zero, wordContract_zero]
  | succ m ih =>
    have htail : Fin.tail (Fin.snoc (α := fun _ ↦ Fin 2) η d) =
        Fin.snoc (α := fun _ ↦ Fin 2) (Fin.tail η) d := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.tail, Fin.succ_last, Fin.snoc_last]
      · simp only [Fin.tail, Fin.succ_castSucc, Fin.snoc_castSucc]
    rw [wordContract_cons, htail, ih]; simp only [Fin.snoc_apply_zero]; rw [← wordContract_cons]

/-- Each word contraction `wordContract b η` is continuous. -/
@[fun_prop]
theorem continuous_wordContract (b : ℝ) {m : ℕ} (η : Fin m → Fin 2) :
    Continuous (wordContract b η) := by
  induction m with
  | zero => rw [show wordContract b η = id from funext (wordContract_zero b η)]; exact continuous_id
  | succ m ih =>
    rw [show wordContract b η = fun x ↦ cantorContract b (η 0) (wordContract b (Fin.tail η) x) from
      funext (wordContract_cons b η)]
    exact (continuous_cantorContract b (η 0)).comp (ih (Fin.tail η))

/-- Each word contraction `wordContract b η` is measurable. -/
@[fun_prop]
theorem measurable_wordContract (b : ℝ) {m : ℕ} (η : Fin m → Fin 2) :
    Measurable (wordContract b η) := (continuous_wordContract b η).measurable

/-- Affine formula `T_η(x) = a_η + b⁻ᵐ x` for `b ≠ 0`. -/
theorem wordContract_eq {b : ℝ} (hb : b ≠ 0) {m : ℕ} (η : Fin m → Fin 2) (x : ℝ) :
    wordContract b η x = wordAffineShift b η + b⁻¹ ^ m * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [wordContract_cons, ih (Fin.tail η), wordAffineShift_cons, cantorContract_apply]
    refine mul_left_cancel₀ hb ?_
    rw [mul_div_cancel₀ _ hb, mul_add, mul_add, mul_div_cancel₀ _ hb, pow_succ']
    field_simp [hb]; ring

/-- The level-`m` cylinder set `C_η = T_η(C_b)` associated to a word `η : Fin m → Fin 2`. -/
noncomputable def wordCylinder (b : ℝ) {m : ℕ} (η : Fin m → Fin 2) : Set ℝ :=
  wordContract b η '' cantorSetBase b

/-- Definitional unfolding of `wordCylinder`. -/
theorem wordCylinder_def (b : ℝ) {m : ℕ} (η : Fin m → Fin 2) :
    wordCylinder b η = wordContract b η '' cantorSetBase b := rfl

/-- The cylinder of the empty word is `cantorSetBase b`. -/
@[simp]
theorem wordCylinder_zero (b : ℝ) (η : Fin 0 → Fin 2) :
    wordCylinder b η = cantorSetBase b := by ext x; simp [wordCylinder_def]

/-- Extending a word by one digit yields a subset of the parent cylinder when `1 < b`. -/
theorem wordCylinder_snoc_subset {b : ℝ} (hb : 1 < b) {m : ℕ} (η : Fin m → Fin 2) (d : Fin 2) :
    wordCylinder b (Fin.snoc η d) ⊆ wordCylinder b η := by
  rintro y ⟨x, hx, rfl⟩; rw [wordContract_snoc]
  refine ⟨cantorContract b d x, ?_, rfl⟩
  rw [cantorSetBase_eq_union hb]
  fin_cases d <;> [exact Or.inl ⟨x, hx, rfl⟩; exact Or.inr ⟨x, hx, rfl⟩]

/-- Self-similar splitting of a cylinder `C_η = C_{(η, 0)} ∪ C_{(η, 1)}` for `1 < b`. -/
theorem wordCylinder_eq_union_snoc {b : ℝ} (hb : 1 < b) {m : ℕ} (η : Fin m → Fin 2) :
    wordCylinder b η = wordCylinder b (Fin.snoc η 0) ∪ wordCylinder b (Fin.snoc η 1) := by
  rw [wordCylinder_def, cantorSetBase_eq_union hb, Set.image_union, Set.image_image,
    Set.image_image]
  congr 1 <;>
  · rw [wordCylinder_def]; exact Set.image_congr fun x _ ↦ (wordContract_snoc b η _ x).symm

/-- For `1 < b`, every cylinder `wordCylinder b η` is compact. -/
theorem isCompact_wordCylinder {b : ℝ} (hb : 1 < b) {m : ℕ} (η : Fin m → Fin 2) :
    IsCompact (wordCylinder b η) := by
  rw [wordCylinder_def]; exact (isCompact_cantorSetBase hb).image (continuous_wordContract b η)

/-- For `1 < b`, every cylinder `wordCylinder b η` is closed. -/
theorem isClosed_wordCylinder {b : ℝ} (hb : 1 < b) {m : ℕ} (η : Fin m → Fin 2) :
    IsClosed (wordCylinder b η) := (isCompact_wordCylinder hb η).isClosed

/-- For `1 < b`, every cylinder `wordCylinder b η` is Borel measurable. -/
theorem measurableSet_wordCylinder {b : ℝ} (hb : 1 < b) {m : ℕ} (η : Fin m → Fin 2) :
    MeasurableSet (wordCylinder b η) := (isClosed_wordCylinder hb η).measurableSet

private lemma wordCylinder_subset_cantorSetBase {b : ℝ} (hb : 1 < b) {m : ℕ}
    (η : Fin m → Fin 2) : wordCylinder b η ⊆ cantorSetBase b := by
  induction m with
  | zero => rw [wordCylinder_zero]
  | succ m ih =>
    rintro y ⟨x, hx, rfl⟩; rw [wordContract_cons]
    have hx' : wordContract b (Fin.tail η) x ∈ cantorSetBase b := ih (Fin.tail η) ⟨x, hx, rfl⟩
    rw [cantorSetBase_eq_union hb]
    generalize η 0 = d; fin_cases d <;> [exact Or.inl ⟨_, hx', rfl⟩; exact Or.inr ⟨_, hx', rfl⟩]

private lemma disjoint_cantorContract_images {b : ℝ} (hb : 2 < b) :
    Disjoint (cantorContract b 0 '' cantorSetBase b) (cantorContract b 1 '' cantorSetBase b) := by
  have hb1 : 1 < b := by linarith
  have hb0 : 0 < b := by linarith
  refine Set.disjoint_left.mpr ?_
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  rw [cantorContract_apply, cantorContract_apply] at hxy
  simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, add_zero, Fin.val_one, Nat.cast_one,
    mul_one] at hxy
  have hlt : 2 / (b - 1) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have hxy' : x = y + 2 := (div_left_inj₀ hb0.ne').mp hxy.symm
  linarith [(cantorSetBase_subset_Icc hb1 hx).2, (cantorSetBase_subset_Icc hb1 hy).1]

/-- For `2 < b`, distinct words of length `m` determine disjoint cylinders. -/
theorem disjoint_wordCylinder {b : ℝ} (hb : 2 < b) {m : ℕ} {η₁ η₂ : Fin m → Fin 2}
    (hne : η₁ ≠ η₂) : Disjoint (wordCylinder b η₁) (wordCylinder b η₂) := by
  have hb1 : 1 < b := by linarith
  have hb0 : b ≠ 0 := by linarith
  induction m with
  | zero => exact absurd (Subsingleton.elim η₁ η₂) hne
  | succ m ih =>
    have hsplit (η : Fin (m + 1) → Fin 2) :
        wordCylinder b η = cantorContract b (η 0) '' wordCylinder b (Fin.tail η) := by
      rw [wordCylinder_def, wordCylinder_def, Set.image_image]
      exact Set.image_congr fun x _ ↦ wordContract_cons b η x
    by_cases h0 : η₁ 0 = η₂ 0
    · have htail : Fin.tail η₁ ≠ Fin.tail η₂ := fun heq ↦ hne <| by
        ext i; exact Fin.cases (by rw [h0]) (fun j ↦ congrArg Fin.val (congrFun heq j)) i
      rw [hsplit η₁, hsplit η₂, h0]
      refine Set.disjoint_left.mpr ?_
      rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      exact (ih htail).notMem_of_mem_left hx ((injective_cantorContract hb0 (η₂ 0) hyx.symm) ▸ hy)
    · rw [hsplit η₁, hsplit η₂]
      refine Disjoint.mono (Set.image_mono (wordCylinder_subset_cantorSetBase hb1 _))
        (Set.image_mono (wordCylinder_subset_cantorSetBase hb1 _)) ?_
      generalize hd1 : η₁ 0 = d1; generalize hd2 : η₂ 0 = d2
      fin_cases d1 <;> fin_cases d2
      · exact absurd (hd1.trans hd2.symm) h0
      · exact disjoint_cantorContract_images hb
      · exact (disjoint_cantorContract_images hb).symm
      · exact absurd (hd1.trans hd2.symm) h0

private def prependWord {m : ℕ} (η : Fin m → Fin 2) (ω : BoolSeq) : BoolSeq :=
  fun k ↦ if h : k < m then η ⟨k, h⟩ else ω (k - m)

private lemma measurable_prependWord {m : ℕ} (η : Fin m → Fin 2) : Measurable (prependWord η) := by
  rw [measurable_pi_iff]
  intro k
  by_cases h : k < m
  · simp [prependWord, h]
  · simp only [prependWord, h, ↓reduceDIte]; exact measurable_pi_apply (k - m)

private lemma prependWord_zero (η : Fin 0 → Fin 2) (ω : BoolSeq) : prependWord η ω = ω := by
  ext k; simp [prependWord]

private lemma prependWord_succ {m : ℕ} (η : Fin (m + 1) → Fin 2) (ω : BoolSeq) :
    prependWord η ω = natCons (η 0) (prependWord (Fin.tail η) ω) := by
  ext k
  cases k with
  | zero => simp [prependWord]
  | succ k =>
    by_cases h : k < m
    · simp [prependWord, h, Nat.succ_lt_succ h, Fin.tail]
    · have hk : ¬ k + 1 < m + 1 := fun hlt ↦ h (Nat.lt_of_succ_lt_succ hlt)
      simp [prependWord, h, hk]

private lemma cantorCode_prependWord {b : ℝ} (hb : 1 < b) {m : ℕ} (η : Fin m → Fin 2)
    (ω : BoolSeq) : cantorCode b (prependWord η ω) = wordContract b η (cantorCode b ω) := by
  induction m with
  | zero => rw [prependWord_zero, wordContract_zero]
  | succ m ih => rw [prependWord_succ, cantorCode_natCons hb, ih (Fin.tail η), wordContract_cons]

private lemma cantorCode_eq_wordContract_shift {b : ℝ} (hb : 1 < b) (m : ℕ) (ω : BoolSeq) :
    cantorCode b ω = wordContract b (fun i : Fin m ↦ ω i.1) (cantorCode b (fun k ↦ ω (k + m))) := by
  have hpre : prependWord (fun i : Fin m ↦ ω i.1) (fun k ↦ ω (k + m)) = ω := by
    ext k; by_cases h : k < m
    · simp [prependWord, h]
    · simp only [prependWord, h, ↓reduceDIte, Nat.sub_add_cancel (Nat.le_of_not_lt h)]
  calc
    cantorCode b ω
      = cantorCode b (prependWord (fun i : Fin m ↦ ω i.1) (fun k ↦ ω (k + m))) := by rw [hpre]
    _ = wordContract b (fun i : Fin m ↦ ω i.1) (cantorCode b (fun k ↦ ω (k + m))) :=
        cantorCode_prependWord hb _ _

/-- For `2 < b`, a code `cantorCode b ω` belongs to `wordCylinder b η` if and only if the first
`m` digits of `ω` match `η`. -/
theorem cantorCode_mem_wordCylinder_iff {b : ℝ} (hb : 2 < b) {m : ℕ} (η : Fin m → Fin 2)
    (ω : BoolSeq) : cantorCode b ω ∈ wordCylinder b η ↔ ∀ i : Fin m, ω i.1 = η i := by
  have hb1 : 1 < b := by linarith
  constructor
  · intro hmem
    let η' : Fin m → Fin 2 := fun i ↦ ω i.1
    have hmem' : cantorCode b ω ∈ wordCylinder b η' := by
      rw [wordCylinder_def]
      exact ⟨cantorCode b (fun k ↦ ω (k + m)), ⟨_, rfl⟩,
        (cantorCode_eq_wordContract_shift hb1 m ω).symm⟩
    have heq : η' = η := by
      by_contra hne
      exact (disjoint_wordCylinder hb hne).notMem_of_mem_left hmem' hmem
    intro i; exact congrFun heq i
  · intro h
    have heq : (fun i : Fin m ↦ ω i.1) = η := funext h
    rw [wordCylinder_def]
    refine ⟨cantorCode b (fun k ↦ ω (k + m)), ⟨_, rfl⟩, ?_⟩
    rw [← heq]
    exact (cantorCode_eq_wordContract_shift hb1 m ω).symm

/-- For `2 < b`, every level-`m` cylinder has `cantorMeasure b` mass `2⁻¹ ^ m`. -/
theorem cantorMeasure_wordCylinder {b : ℝ} (hb : 2 < b) {m : ℕ} (η : Fin m → Fin 2) :
    cantorMeasure b (wordCylinder b η) = (2⁻¹ : ℝ≥0∞) ^ m := by
  have hb1 : 1 < b := by linarith
  rw [cantorMeasure_def,
    Measure.map_apply (measurable_cantorCode hb1) (measurableSet_wordCylinder hb1 η)]
  have hpre : cantorCode b ⁻¹' wordCylinder b η = {ω : BoolSeq | ∀ i : Fin m, ω i.1 = η i} := by
    ext ω; exact cantorCode_mem_wordCylinder_iff hb η ω
  rw [hpre, uniformBoolSeq_cylinder_fin η]

/-- Real-valued version of `cantorMeasure_wordCylinder`. -/
theorem cantorMeasureReal_wordCylinder {b : ℝ} (hb : 2 < b) {m : ℕ} (η : Fin m → Fin 2) :
    (cantorMeasure b).real (wordCylinder b η) = (2 : ℝ)⁻¹ ^ m := by
  rw [Measure.real_def, cantorMeasure_wordCylinder hb η, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]

private lemma restrict_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    (ν.map f).restrict s = (ν.restrict (f ⁻¹' s)).map f := by
  ext t ht
  rw [Measure.restrict_apply ht, Measure.map_apply hf (ht.inter hs),
    Measure.map_apply hf ht, Measure.restrict_apply (hf ht), Set.preimage_inter]

private lemma measurableSet_boolCyl {m : ℕ} (η : Fin m → Fin 2) :
    MeasurableSet {ω : BoolSeq | ∀ i : Fin m, ω i.1 = η i} := by
  have hset : {ω : BoolSeq | ∀ i : Fin m, ω i.1 = η i} =
      ⋂ i : Fin m, (fun ω : BoolSeq ↦ ω i.1) ⁻¹' {η i} := by ext ω; simp
  rw [hset]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i.1) (MeasurableSet.singleton _)

private lemma restrict_uniformBoolSeq_cylinder {m : ℕ} (η : Fin m → Fin 2) :
    uniformBoolSeq.restrict {ω : BoolSeq | ∀ i : Fin m, ω i.1 = η i} =
      (2⁻¹ : ℝ≥0∞) ^ m • uniformBoolSeq.map (prependWord η) := by
  have := isProbabilityMeasure_uniformFinTwo
  induction m with
  | zero =>
    have huniv : {ω : BoolSeq | ∀ i : Fin 0, ω i.1 = η i} = Set.univ := by ext ω; simp
    rw [huniv, Measure.restrict_univ, pow_zero, one_smul,
      show prependWord η = id from funext (prependWord_zero η), Measure.map_id]
  | succ m ih =>
    let Cyl : {k : ℕ} → (Fin k → Fin 2) → Set BoolSeq :=
      fun τ ↦ {ω : BoolSeq | ∀ i : Fin _, ω i.1 = τ i}
    have hcyl_eq : (fun p : Fin 2 × BoolSeq ↦ natCons p.1 p.2) ⁻¹' Cyl η =
        ({η 0} : Set (Fin 2)) ×ˢ Cyl (Fin.tail η) := by
      ext ⟨d, ω⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Cyl]
      refine ⟨fun h ↦ ⟨h 0, fun i ↦ by simpa [Fin.tail] using h i.succ⟩, ?_⟩
      rintro ⟨rfl, h⟩ i; refine Fin.cases rfl (fun j ↦ by simpa [Fin.tail] using h j) i
    have hprod : ((Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))).restrict {η 0}).prod
          (uniformBoolSeq.restrict (Cyl (Fin.tail η))) =
        (2⁻¹ : ℝ≥0∞) ^ (m + 1) •
          ((Measure.dirac (η 0)).prod (uniformBoolSeq.map (prependWord (Fin.tail η)))) := by
      rw [Measure.restrict_singleton, uniformFinTwo_singleton, ih (Fin.tail η),
        Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, pow_succ']
    have hnat : Measurable (natCons (η 0)) := measurable_natCons_prod.comp measurable_prodMk_left
    calc uniformBoolSeq.restrict (Cyl η)
      _ = (((Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))).prod uniformBoolSeq).map
            (fun p ↦ natCons p.1 p.2)).restrict (Cyl η) := by rw [map_natCons_prod_uniformBoolSeq]
      _ = (((Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))).prod uniformBoolSeq).restrict
            ({η 0} ×ˢ Cyl (Fin.tail η))).map (fun p ↦ natCons p.1 p.2) := by
          rw [restrict_map_eq _ measurable_natCons_prod (measurableSet_boolCyl η), hcyl_eq]
      _ = (((Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))).restrict {η 0}).prod
            (uniformBoolSeq.restrict (Cyl (Fin.tail η)))).map (fun p ↦ natCons p.1 p.2) := by
          rw [Measure.prod_restrict]
      _ = ((2⁻¹ : ℝ≥0∞) ^ (m + 1) •
            ((Measure.dirac (η 0)).prod (uniformBoolSeq.map (prependWord (Fin.tail η))))).map
            (fun p ↦ natCons p.1 p.2) := by rw [hprod]
      _ = (2⁻¹ : ℝ≥0∞) ^ (m + 1) •
            ((uniformBoolSeq.map (prependWord (Fin.tail η))).map (natCons (η 0))) := by
          rw [Measure.map_smul _ measurable_natCons_prod.aemeasurable, Measure.dirac_prod,
            Measure.map_map measurable_natCons_prod measurable_prodMk_left]
          rfl
      _ = (2⁻¹ : ℝ≥0∞) ^ (m + 1) • uniformBoolSeq.map (prependWord η) := by
          rw [Measure.map_map hnat (measurable_prependWord (Fin.tail η)),
            show natCons (η 0) ∘ prependWord (Fin.tail η) = prependWord η from
              funext fun ω ↦ (prependWord_succ η ω).symm]

/-- For `2 < b`, integrating an integrable function over a cylinder `wordCylinder b η` scales
down to integrating `f ∘ wordContract b η` over `cantorMeasure b`. -/
theorem setIntegral_wordCylinder {b : ℝ} (hb : 2 < b) {m : ℕ} (η : Fin m → Fin 2)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f (cantorMeasure b)) :
    ∫ x in wordCylinder b η, f x ∂(cantorMeasure b) =
      ((2 : ℝ)⁻¹ ^ m) • ∫ x, f (wordContract b η x) ∂(cantorMeasure b) := by
  have hb1 : 1 < b := by linarith
  have hm := measurable_cantorCode hb1; have hc := measurable_wordContract b η
  have hpre : cantorCode b ⁻¹' wordCylinder b η = {ω : BoolSeq | ∀ i : Fin m, ω i.1 = η i} := by
    ext ω; exact cantorCode_mem_wordCylinder_iff hb η ω
  have hrest : (cantorMeasure b).restrict (wordCylinder b η) =
      (2⁻¹ : ℝ≥0∞) ^ m • (cantorMeasure b).map (wordContract b η) := by
    calc (cantorMeasure b).restrict (wordCylinder b η)
      _ = (uniformBoolSeq.restrict (cantorCode b ⁻¹' wordCylinder b η)).map (cantorCode b) := by
          rw [cantorMeasure_def,
            restrict_map_eq uniformBoolSeq hm (measurableSet_wordCylinder hb1 η)]
      _ = ((2⁻¹ : ℝ≥0∞) ^ m • uniformBoolSeq.map (prependWord η)).map (cantorCode b) := by
          rw [hpre, restrict_uniformBoolSeq_cylinder η]
      _ = (2⁻¹ : ℝ≥0∞) ^ m • uniformBoolSeq.map (fun ω ↦ wordContract b η (cantorCode b ω)) := by
          rw [Measure.map_smul _ hm.aemeasurable, Measure.map_map hm (measurable_prependWord η),
            show cantorCode b ∘ prependWord η = fun ω ↦ wordContract b η (cantorCode b ω) from
              funext (cantorCode_prependWord hb1 η)]
      _ = (2⁻¹ : ℝ≥0∞) ^ m • (cantorMeasure b).map (wordContract b η) := by
          rw [cantorMeasure_def, Measure.map_map hc hm]; rfl
  have hf_on : Integrable f ((cantorMeasure b).restrict (wordCylinder b η)) := hf.integrableOn
  rw [hrest] at hf_on
  have hf_map : Integrable f ((cantorMeasure b).map (wordContract b η)) :=
    (integrable_smul_measure (pow_ne_zero m (by norm_num)) (ENNReal.pow_ne_top (by norm_num))).mp
      hf_on
  rw [hrest, integral_smul_measure, integral_map hc.aemeasurable hf_map.aestronglyMeasurable,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

end WordsAndCylinders

end Papers.arxiv_2607_08656.CantorFourier
