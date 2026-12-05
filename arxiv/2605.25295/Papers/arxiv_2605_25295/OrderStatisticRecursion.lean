module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Akame Mfoumou, David Holcman,
   "Accelerated Simulation Algorithms for Extreme First-Passage Problems with General Emission
   Profiles", arXiv:2605.25295, https://arxiv.org/abs/2605.25295v1, DOI:
   https://doi.org/10.1098/rspa.2025.0990. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Levy.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile
import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Renyi
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Quantile
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.HasLaw
/-! # Sequential Order-Statistic Laws and Recursive Exit-Level Sampling

Probabilistic foundations of recursive sequential arrival-time simulation in Emmanuel Akame
Mfoumou and David Holcman, *Accelerated Simulation Algorithms for Extreme First-Passage Problems
with General Emission Profiles*, `arXiv:2605.25295`, formalized under
standard Lean axioms (Sections 2.1, 2.2, 3.1, and Appendix B; `\label{eq:order}`, `\label{order}`,
`\label{recursion}`): consecutive order-statistic interval probabilities and densities on
`levyMeasure 0 (δ ^ 2 / (2 * D))`, conditional survival ratios and exponential limits, recursive
exit levels, and the exact `k`-step sequential quantile order-statistic joint law for all `k ≤
n`. -/
public section
namespace Papers.arxiv_2605_25295
open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal

/-! ### 1. Univariate and Joint Consecutive Order-Statistic Laws and Densities -/
section OrderStatisticIntervals
private lemma measureReal_pi_card_Iic_eq_and_eq {n r : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {u v : ℝ} (huv : u ≤ v) : (Measure.pi fun _ : Fin n ↦ μ).real
      {x : Fin n → ℝ | #{i : Fin n | x i ≤ u} = r ∧ #{i : Fin n | x i ≤ v} = r} =
      (n.choose r : ℝ) * cdf μ u ^ r * (1 - cdf μ v) ^ (n - r) := by
  let C (I : Finset (Fin n)) : Set (Fin n → ℝ) :=
    Set.univ.pi fun i ↦ if i ∈ I then Set.Iic u else Set.Ioi v
  have hmem (x : Fin n → ℝ) (I : Finset (Fin n)) : x ∈ C I ↔
      (Finset.univ.filter fun i ↦ x i ≤ u) = I ∧ (Finset.univ.filter fun i ↦ x i ≤ v) = I := by
    simp only [C, Set.mem_univ_pi, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨hu, hv⟩ i ↦ ?_⟩
    · specialize h i; split_ifs at h with hi <;> simp [hi] at h ⊢ <;> linarith
    · specialize h i; split_ifs at h with hi <;> simp [hi] at h ⊢ <;> linarith
    · split_ifs with hi
      · exact (hu i).mpr hi
      · exact lt_of_not_ge fun hle ↦ hi ((hv i).mp hle)
  have hset : {x : Fin n → ℝ | #{i : Fin n | x i ≤ u} = r ∧ #{i : Fin n | x i ≤ v} = r} =
      ⋃ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r, C I := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_powersetCard, Finset.subset_univ,
      true_and]
    refine ⟨fun ⟨hu, hv⟩ ↦ ⟨_, hu, (hmem x _).mpr ⟨rfl, (Finset.eq_of_subset_of_card_le (fun i hi ↦
      by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.trans huv)
      (by rw [hu, hv])).symm⟩⟩,
      fun ⟨I, hIr, hxI⟩ ↦ ⟨((hmem x I).mp hxI).1 ▸ hIr, ((hmem x I).mp hxI).2 ▸ hIr⟩⟩
  have hdisj : Set.PairwiseDisjoint ↑((Finset.univ : Finset (Fin n)).powersetCard r) C :=
    fun I _ J _ hIJ ↦ Set.disjoint_left.mpr fun x hxI hxJ ↦
      hIJ (((hmem x I).mp hxI).1.symm.trans ((hmem x J).mp hxJ).1)
  rw [hset, measureReal_biUnion_finset hdisj fun I _ ↦
    MeasurableSet.univ_pi fun i ↦ by split_ifs <;> measurability]
  have hterm (I : Finset (Fin n)) (hI : I ∈ (Finset.univ : Finset (Fin n)).powersetCard r) :
      (Measure.pi fun _ : Fin n ↦ μ).real (C I) = cdf μ u ^ r * (1 - cdf μ v) ^ (n - r) := by
    have hite (i : Fin n) : (μ (if i ∈ I then Set.Iic u else Set.Ioi v)).toReal =
        if i ∈ I then cdf μ u else 1 - cdf μ v := by
      split_ifs <;> simp [← measureReal_def, ← cdf_eq_real, Measure.measureReal_Ioi_eq_one_sub_cdf]
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, prod_congr rfl fun i _ ↦ hite i,
      prod_ite, filter_mem_eq_inter, Finset.univ_inter,
      show (Finset.univ.filter fun x : Fin n ↦ x ∉ I) = Iᶜ by ext x; simp, prod_const, prod_const,
      card_compl, Fintype.card_fin, (mem_powersetCard.mp hI).2]
  rw [sum_congr rfl hterm, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc]
private lemma setOf_orderStatistic_le_and_lt_eq {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) {a b : ℝ}
    (hab : a ≤ b) :
    {x : Fin n → ℝ | orderStatistic k x ≤ a ∧ b < orderStatistic ⟨k.val + 1, hk⟩ x} =
      {x : Fin n → ℝ | #{i | x i ≤ a} = k.val + 1 ∧ #{i | x i ≤ b} = k.val + 1} := by
  ext x; simp only [Set.mem_ofPred_eq, orderStatistic_le_iff, ← not_le]
  have : #{i : Fin n | x i ≤ a} ≤ #{i : Fin n | x i ≤ b} := card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans hab⟩
  omega
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {n : ℕ} {X : Fin n → Ω → ℝ}
/-- Joint consecutive interval probability `P.real {X_{(k)} ∈ (s, t] ∧ t < X_{(k + 1)}}`. -/
theorem measureReal_orderStatistic_mem_Ioc_and_lt (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P) {k : Fin n} (hk : k.val + 1 < n) {s t : ℝ} (hst : s ≤ t) :
    P.real {ω | orderStatistic k (fun i ↦ X i ω) ∈ Set.Ioc s t ∧
        t < orderStatistic ⟨k.val + 1, hk⟩ (fun i ↦ X i ω)} = (n.choose (k.val + 1) : ℝ) *
      (1 - cdf μ t) ^ (n - (k.val + 1)) * (cdf μ t ^ (k.val + 1) - cdf μ s ^ (k.val + 1)) := by
  have hpi := hindep.hasLaw_pi hlaw; let k1 : Fin n := ⟨k.val + 1, hk⟩
  let E := {x : Fin n → ℝ | orderStatistic k x ∈ Set.Ioc s t ∧ t < orderStatistic k1 x}
  have hE : MeasurableSet E := ((measurable_orderStatistic k) measurableSet_Ioc).inter
    ((measurable_orderStatistic k1) measurableSet_Ioi)
  let D_t : Set (Fin n → ℝ) := {x | #{i | x i ≤ t} = k.val + 1 ∧ #{i | x i ≤ t} = k.val + 1}
  let D_st : Set (Fin n → ℝ) := {x | #{i | x i ≤ s} = k.val + 1 ∧ #{i | x i ≤ t} = k.val + 1}
  have hD_st : MeasurableSet D_st := by
    rw [show D_st = _ from (setOf_orderStatistic_le_and_lt_eq k hk hst).symm]
    exact ((measurable_orderStatistic k) measurableSet_Iic).inter
      ((measurable_orderStatistic k1) measurableSet_Ioi)
  have hdiff : E = D_t \ D_st := by
    ext x; simp only [E, k1, D_t, D_st, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_sdiff,
      orderStatistic_le_iff, ← not_le]
    have : #{i : Fin n | x i ≤ s} ≤ #{i : Fin n | x i ≤ t} := card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans hst⟩
    omega
  rw [show {ω | orderStatistic k (fun i ↦ X i ω) ∈ Set.Ioc s t ∧
      t < orderStatistic k1 (fun i ↦ X i ω)} = (fun ω i ↦ X i ω) ⁻¹' E from rfl,
    ← map_measureReal_apply_of_aemeasurable hpi.aemeasurable hE, hpi.map_eq, hdiff,
    measureReal_sdiff (show D_st ⊆ D_t from fun _ hx ↦ ⟨hx.2, hx.2⟩) hD_st,
    measureReal_pi_card_Iic_eq_and_eq le_rfl, measureReal_pi_card_Iic_eq_and_eq hst]; ring
/-- Closed-interval joint consecutive order-statistic probability for an atomless law `μ`. -/
theorem measureReal_orderStatistic_mem_Icc_and_le [NullSingletonClass μ] (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P) {k : Fin n} (hk : k.val + 1 < n) {s t : ℝ} (hst : s ≤ t) :
    P.real {ω | orderStatistic k (fun i ↦ X i ω) ∈ Set.Icc s t ∧
        t ≤ orderStatistic ⟨k.val + 1, hk⟩ (fun i ↦ X i ω)} = (n.choose (k.val + 1) : ℝ) *
      (1 - cdf μ t) ^ (n - (k.val + 1)) * (cdf μ t ^ (k.val + 1) - cdf μ s ^ (k.val + 1)) := by
  have hae_ne (a : ℝ) (i : Fin n) : ∀ᵐ ω ∂P, X i ω ≠ a := by
    rw [ae_iff, show {ω | ¬ X i ω ≠ a} = {ω | X i ω = a} by ext ω; simp,
      (hlaw i).measure_eq (measurableSet_singleton a)]; exact measure_singleton a
  refine (measureReal_congr ?_).trans (measureReal_orderStatistic_mem_Ioc_and_lt hindep hlaw hk hst)
  filter_upwards [ae_all_iff.mpr fun i ↦ (hae_ne s i).and (hae_ne t i)] with ω hω
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨lt_of_le_of_ne h1
    (by rw [orderStatistic_def]; exact ((hω _).1).symm), h2⟩,
    lt_of_le_of_ne h3 (by rw [orderStatistic_def]; exact ((hω _).2).symm)⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1.le, h2⟩, h3.le⟩⟩
end OrderStatisticIntervals
/-- Real-valued PDF of the 1-based `r`-th order statistic among `n` i.i.d. draws. -/
def orderStatisticPdf (n r : ℕ) (F f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (r : ℝ) * (n.choose r : ℝ) * F t ^ (r - 1) * (1 - F t) ^ (n - r) * f t
theorem orderStatisticPdf_def (n r : ℕ) (F f : ℝ → ℝ) : orderStatisticPdf n r F f =
    fun t ↦ (r : ℝ) * (n.choose r : ℝ) * F t ^ (r - 1) * (1 - F t) ^ (n - r) * f t := (rfl)
theorem orderStatisticPdf_apply (n r : ℕ) (F f : ℝ → ℝ) (t : ℝ) : orderStatisticPdf n r F f t =
    (r : ℝ) * (n.choose r : ℝ) * F t ^ (r - 1) * (1 - F t) ^ (n - r) * f t := (rfl)
@[simp, grind =] theorem orderStatisticPdf_zero_rank (n : ℕ) (F f : ℝ → ℝ) (t : ℝ) :
    orderStatisticPdf n 0 F f t = 0 := by simp [orderStatisticPdf]
/-- Real-valued joint PDF of the consecutive 1-based `r`-th and `(r + 1)`-th order statistics. -/
noncomputable def consecutiveOrderStatisticPdf (n r : ℕ) (S f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 < p.2 then (r : ℝ) * ((n - r : ℕ) : ℝ) * (n.choose r : ℝ) * f p.1 * f p.2 *
    (1 - S p.1) ^ (r - 1) * S p.2 ^ (n - r - 1) else 0
theorem consecutiveOrderStatisticPdf_def (n r : ℕ) (S f : ℝ → ℝ) :
    consecutiveOrderStatisticPdf n r S f = fun p ↦ if p.1 < p.2 then (r : ℝ) * ((n - r : ℕ) : ℝ) *
      (n.choose r : ℝ) * f p.1 * f p.2 * (1 - S p.1) ^ (r - 1) * S p.2 ^ (n - r - 1) else 0 := (rfl)
@[simp, grind =] theorem consecutiveOrderStatisticPdf_of_lt (n r : ℕ) (S f : ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p.1 < p.2) : consecutiveOrderStatisticPdf n r S f p = (r : ℝ) * ((n - r : ℕ) : ℝ) *
      (n.choose r : ℝ) * f p.1 * f p.2 * (1 - S p.1) ^ (r - 1) * S p.2 ^ (n - r - 1) := by
  simp [consecutiveOrderStatisticPdf, hp]
@[simp, grind =] theorem consecutiveOrderStatisticPdf_of_le (n r : ℕ) (S f : ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p.2 ≤ p.1) : consecutiveOrderStatisticPdf n r S f p = 0 := by
  simp [consecutiveOrderStatisticPdf, not_lt.mpr hp]

section OrderStatisticDensities
private lemma measure_prod_eq_of_Iic_prod_Ioi {M₁ M₂ : Measure (ℝ × ℝ)} [IsFiniteMeasure M₁]
    (h_univ : M₁ Set.univ = M₂ Set.univ)
    (hbox : ∀ a b : ℝ, M₁ (Set.Iic a ×ˢ Set.Ioi b) = M₂ (Set.Iic a ×ˢ Set.Ioi b)) : M₁ = M₂ := by
  let C1 : Set (Set ℝ) := Set.range Set.Iic; let C2 : Set (Set ℝ) := Set.range Set.Ioi
  have hspan1 : IsCountablySpanning C1 := ⟨fun m : ℕ ↦ Set.Iic (m : ℝ), fun m ↦ ⟨(m : ℝ), rfl⟩,
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (exists_nat_ge x)⟩
  have hspan2 : IsCountablySpanning C2 := ⟨fun m : ℕ ↦ Set.Ioi (-(m : ℝ)), fun m ↦ ⟨-(m : ℝ), rfl⟩,
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr <| by
      obtain ⟨m, hm⟩ := exists_nat_gt (-x); exact ⟨m, neg_lt.mp hm⟩⟩
  refine ext_of_generate_finite (Set.image2 (· ×ˢ ·) C1 C2)
    ((generateFrom_eq_prod (by rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iic])
      (by rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ioi]) hspan1 hspan2).symm)
    (by rintro _ ⟨_, ⟨a₁, rfl⟩, _, ⟨b₁, rfl⟩, rfl⟩ _ ⟨_, ⟨a₂, rfl⟩, _, ⟨b₂, rfl⟩, rfl⟩ _; rw [
      Set.prod_inter_prod, Set.Iic_inter_Iic, Set.Ioi_inter_Ioi]; exact ⟨_, ⟨min a₁ a₂, rfl⟩, _, ⟨
      max b₁ b₂, rfl⟩, rfl⟩) (by rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩; exact hbox a b) h_univ
private lemma hasDerivAt_sum_Icc_choose_pow {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∑ j ∈ Finset.Icc r n, (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j))
      ((r : ℝ) * (n.choose r : ℝ) * y ^ (r - 1) * (1 - y) ^ (n - r)) y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = r + m := ⟨n - r, (Nat.add_sub_of_le hrn).symm⟩; clear hrn
  induction m generalizing r with
  | zero => simp only [Nat.add_zero, Finset.Icc_self, sum_singleton, Nat.choose_self, Nat.cast_one,
      one_mul, Nat.sub_self, pow_zero, mul_one]; simpa using hasDerivAt_pow r y
  | succ m ih =>
    rw [show r + (m + 1) = r + 1 + m by omega, show r + 1 + m - r = m + 1 by omega]
    have hsplit (x : ℝ) : ∑ j ∈ Finset.Icc r (r + 1 + m),
          ((r + 1 + m).choose j : ℝ) * x ^ j * (1 - x) ^ (r + 1 + m - j) =
        ((r + 1 + m).choose r : ℝ) * x ^ r * (1 - x) ^ (m + 1) + ∑ j ∈ Finset.Icc (r + 1)
          (r + 1 + m), ((r + 1 + m).choose j : ℝ) * x ^ j * (1 - x) ^ (r + 1 + m - j) := by
      rw [show Finset.Icc r (r + 1 + m) = insert r (Finset.Icc (r + 1) (r + 1 + m)) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        sum_insert (by simp), show r + 1 + m - r = m + 1 by omega]
    have hchoose : ((r + 1 : ℕ) : ℝ) * ((r + 1 + m).choose (r + 1) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * ((r + 1 + m).choose r : ℝ) := by
      have hid := Nat.choose_succ_right_eq (r + 1 + m) r
      rw [show r + 1 + m - r = m + 1 by omega] at hid
      exact_mod_cast (mul_comm ((r + 1) : ℕ) _).trans (hid.trans (mul_comm _ (m + 1)))
    have hd1 := ((hasDerivAt_pow r y).const_mul ((r + 1 + m).choose r : ℝ)).mul
      (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)).pow (m + 1))
    refine ((hd1.add (ih (r := r + 1) (by omega))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hsplit)).congr_deriv ?_
    rw [show r + 1 + m - (r + 1) = m by omega]; dsimp; simp only [zero_sub]
    linear_combination hchoose * y ^ r * (1 - y) ^ m
private lemma measurable_consecutiveOrderStatisticPdf {f S : ℝ → ℝ} (hf_meas : Measurable f)
    (hS_meas : Measurable S) (n r : ℕ) : Measurable (consecutiveOrderStatisticPdf n r S f) :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const
private lemma measurable_one_sub_cdf (μ : Measure ℝ) : Measurable (fun x ↦ 1 - cdf μ x) :=
  (measurable_const (a := (1 : ℝ))).sub (monotone_cdf μ).measurable
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
private lemma setLIntegral_deriv_comp_cdf
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hf_meas : Measurable f)
    {s target : Set ℝ} {a b : ℝ} (hs : MeasurableSet s) (ht : MeasurableSet target) (hab : a ≤ b)
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hae : s =ᵐ[μ] cdf μ ⁻¹' target)
    (hinter : (target ∩ Set.Icc 0 1 : Set ℝ) =ᵐ[volume] Set.Ioc a b) {G g' : ℝ → ℝ}
    (hg'_cont : Continuous g') (hg'_nn : ∀ x ∈ Set.Icc 0 1, 0 ≤ g' x)
    (hderiv : ∀ x, HasDerivAt G (g' x) x) :
    ∫⁻ u in s, ENNReal.ofReal (g' (cdf μ u) * f u) = ENNReal.ofReal (G b - G a) := by
  let _ : NullSingletonClass μ := by rw [hμ]; infer_instance
  let ψ := hg'_cont.measurable.ennreal_ofReal; let g (u : ℝ) := ENNReal.ofReal (g' (cdf μ u))
  have hg : Measurable g := ψ.comp (monotone_cdf μ).measurable
  have h1 : ∫⁻ u in s, g u ∂μ = ∫⁻ u in s, g u * ENNReal.ofReal (f u) := by
    rw [hμ, setLIntegral_withDensity_eq_setLIntegral_mul _ hf_meas.ennreal_ofReal hg hs]
    exact setLIntegral_congr_fun hs fun u _ ↦ mul_comm (ENNReal.ofReal (f u)) (g u)
  simp_rw [fun u ↦ ENNReal.ofReal_mul (hg'_nn _ ⟨cdf_nonneg μ u, cdf_le_one μ u⟩)]
  rw [← h1, setLIntegral_congr hae, ← setLIntegral_map ht ψ (monotone_cdf μ).measurable,
    Measure.cdf_map_eq_volume_restrict μ, Measure.restrict_restrict ht, setLIntegral_congr hinter,
    ← ofReal_integral_eq_lintegral_ofReal (hg'_cont.intervalIntegrable a b).1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
        hg'_nn x ⟨ha0.trans hx.1.le, hx.2.trans hb1⟩), ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (hg'_cont.intervalIntegrable a b)]
private lemma ae_Iic_eq_preimage_cdf (t : ℝ) :
    (Set.Iic t : Set ℝ) =ᵐ[μ] cdf μ ⁻¹' Set.Iic (cdf μ t) := by
  filter_upwards [Measure.ae_not_of_lt_of_cdf_eq μ t] with u hu; exact
    ⟨fun h ↦ monotone_cdf μ h,
      fun h ↦ le_of_not_gt fun hlt ↦ hu ⟨hlt, le_antisymm (monotone_cdf μ hlt.le) h⟩⟩
private lemma setLIntegral_Iic_deriv_comp_cdf
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hf_meas : Measurable f)
    {G g' : ℝ → ℝ} (hg'_cont : Continuous g') (hg'_nn : ∀ x ∈ Set.Icc 0 1, 0 ≤ g' x)
    (hderiv : ∀ x, HasDerivAt G (g' x) x) (hG0 : G 0 = 0) (t : ℝ) :
    ∫⁻ u in Set.Iic t, ENNReal.ofReal (g' (cdf μ u) * f u) = ENNReal.ofReal (G (cdf μ t)) := by
  have hinter : Set.Iic (cdf μ t) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (cdf μ t) := Set.ext fun x ↦
    ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans (cdf_le_one μ t)⟩⟩
  rw [setLIntegral_deriv_comp_cdf hμ hf_meas measurableSet_Iic measurableSet_Iic (cdf_nonneg μ t)
    le_rfl (cdf_le_one μ t) (ae_Iic_eq_preimage_cdf t) (hinter ▸ Ioc_ae_eq_Icc.symm)
    hg'_cont hg'_nn hderiv, hG0, sub_zero]
private lemma setLIntegral_Ioi_one_sub_cdf_pow
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hf_meas : Measurable f) {m : ℕ}
    (hm : 1 ≤ m) (t : ℝ) :
    ∫⁻ u in Set.Ioi t, ENNReal.ofReal ((m : ℝ) * (1 - cdf μ u) ^ (m - 1) * f u) =
      ENNReal.ofReal ((1 - cdf μ t) ^ m) := by
  have hIoi_ae : (Set.Ioi t : Set ℝ) =ᵐ[μ] cdf μ ⁻¹' Set.Ioi (cdf μ t) := by
    have hc := (ae_Iic_eq_preimage_cdf (μ := μ) t).compl
    rwa [Set.compl_Iic, ← Set.preimage_compl, Set.compl_Iic] at hc
  have hinter : Set.Ioi (cdf μ t) ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (cdf μ t) 1 := Set.ext fun x ↦
    ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, (cdf_nonneg μ t).trans h1.le, h2⟩⟩
  have hderiv (x : ℝ) : HasDerivAt (fun y ↦ -((1 - y) ^ m)) ((m : ℝ) * (1 - x) ^ (m - 1)) x :=
    ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).pow m).neg).congr_deriv (by dsimp; ring)
  rw [setLIntegral_deriv_comp_cdf hμ hf_meas measurableSet_Ioi measurableSet_Ioi (cdf_le_one μ t)
    (cdf_nonneg μ t) le_rfl hIoi_ae (by rw [hinter]) (by fun_prop)
    (fun x hx ↦ by have : 0 ≤ 1 - x := sub_nonneg.mpr hx.2; positivity) hderiv,
    sub_self, zero_pow (by omega), neg_zero, zero_sub, neg_neg]
private lemma setLIntegral_Ioi_consecutiveOrderStatisticPdf
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hf0 : ∀ t, 0 ≤ f t)
    (hf_meas : Measurable f) {n r : ℕ} (hrn : r < n) (u b : ℝ) :
    ∫⁻ v in Set.Ioi b, ENNReal.ofReal
        (consecutiveOrderStatisticPdf n r (fun x ↦ 1 - cdf μ x) f (u, v)) =
      ENNReal.ofReal ((r : ℝ) * (n.choose r : ℝ) * cdf μ u ^ (r - 1) *
        (1 - cdf μ (max u b)) ^ (n - r) * f u) := by
  have := cdf_nonneg μ u; have := hf0 u
  have hind : ∀ v ∈ Set.Ioi b,
      ENNReal.ofReal (consecutiveOrderStatisticPdf n r (fun x ↦ 1 - cdf μ x) f (u, v)) =
        (Set.Ioi u).indicator (fun v ↦ ENNReal.ofReal ((r : ℝ) * (n.choose r : ℝ) *
          cdf μ u ^ (r - 1) * f u) * ENNReal.ofReal (((n - r : ℕ) : ℝ) *
            (1 - cdf μ v) ^ (n - r - 1) * f v)) v := by
    intro v _; by_cases huv : u < v
    · rw [Set.indicator_of_mem (s := Set.Ioi u) huv,
        consecutiveOrderStatisticPdf_of_lt _ _ _ _ (p := (u, v)) huv,
        show 1 - (1 - cdf μ u) = cdf μ u by ring, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · simp [Set.indicator_of_notMem (s := Set.Ioi u) huv,
        consecutiveOrderStatisticPdf_of_le _ _ _ _ (p := (u, v)) (not_lt.mp huv)]
  have hmeas_v : Measurable (fun v ↦
      ENNReal.ofReal (((n - r : ℕ) : ℝ) * (1 - cdf μ v) ^ (n - r - 1) * f v)) :=
    ((measurable_const.mul ((measurable_one_sub_cdf μ).pow_const _)).mul hf_meas).ennreal_ofReal
  rw [setLIntegral_congr_fun measurableSet_Ioi hind, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Ioi, lintegral_const_mul _ hmeas_v,
    setLIntegral_Ioi_one_sub_cdf_pow hμ hf_meas (by omega) (max u b),
    ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
private lemma withDensity_consecutivePdf_prod_Ioi
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hf0 : ∀ t, 0 ≤ f t)
    (hf_meas : Measurable f) {n r : ℕ} (hrn : r < n) {A : Set ℝ} (hA : MeasurableSet A) (b : ℝ) :
    ((volume.prod volume).withDensity fun p ↦
        ENNReal.ofReal (consecutiveOrderStatisticPdf n r (fun u ↦ 1 - cdf μ u) f p))
        (A ×ˢ Set.Ioi b) = ∫⁻ u in A, ENNReal.ofReal ((r : ℝ) * (n.choose r : ℝ) *
          cdf μ u ^ (r - 1) * (1 - cdf μ (max u b)) ^ (n - r) * f u) := by
  have hg₂ := (measurable_consecutiveOrderStatisticPdf hf_meas (measurable_one_sub_cdf μ) n r)
    |>.ennreal_ofReal
  rw [withDensity_apply _ (hA.prod measurableSet_Ioi), ← Measure.prod_restrict,
    lintegral_prod _ hg₂.aemeasurable]; exact setLIntegral_congr_fun hA fun u _ ↦
      setLIntegral_Ioi_consecutiveOrderStatisticPdf hμ hf0 hf_meas hrn u b
private lemma map_orderStatistic_pi_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hf_meas : Measurable f)
    {n : ℕ} (k : Fin n) : (Measure.pi fun _ : Fin n ↦ μ).map (orderStatistic k) =
      volume.withDensity
        (fun t ↦ ENNReal.ofReal (orderStatisticPdf n (k.val + 1) (cdf μ) f t)) := by
  let r := k.val + 1; let ν₁ := (Measure.pi fun _ : Fin n ↦ μ).map (orderStatistic k)
  let _ : IsProbabilityMeasure ν₁ :=
    ⟨by rw [Measure.map_apply (measurable_orderStatistic k) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine Measure.ext_of_Iic ν₁ _ fun t ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν₁ _), ← measureReal_def, ← cdf_eq_real,
    cdf_map_orderStatistic_pi k t, withDensity_apply _ measurableSet_Iic]
  exact (setLIntegral_Iic_deriv_comp_cdf hμ hf_meas
    (g' := fun x ↦ (r : ℝ) * (n.choose r : ℝ) * x ^ (r - 1) * (1 - x) ^ (n - r)) (by fun_prop)
    (fun x hx ↦ by have := hx.1; have : 0 ≤ 1 - x := sub_nonneg.mpr hx.2; positivity)
    (hasDerivAt_sum_Icc_choose_pow (r := r) (Nat.succ_pos k.val) k.isLt)
    (sum_eq_zero fun j hj ↦ by rw [zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega)]; ring)
    t).symm
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
/-- Univariate order-statistic Lebesgue density `orderStatisticPdf n (k.val + 1) (cdf μ) f`. -/
theorem map_orderStatistic_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf_meas : Measurable f) (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (k : Fin n) :
    P.map (fun ω ↦ orderStatistic k (fun i ↦ X i ω)) = volume.withDensity
      (fun t ↦ ENNReal.ofReal (orderStatisticPdf n (k.val + 1) (cdf μ) f t)) := by
  rw [((hasLaw_map (measurable_orderStatistic k).aemeasurable).fun_comp
    (hindep.hasLaw_pi hlaw)).map_eq, map_orderStatistic_pi_eq_withDensity hμ hf_meas k]
/-- Joint consecutive order-statistic Lebesgue density `consecutiveOrderStatisticPdf`. -/
theorem map_consecutiveOrderStatistic_eq_withDensity
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) (hf0 : ∀ t, 0 ≤ f t)
    (hf_meas : Measurable f) (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {k : Fin n} (hk : k.val + 1 < n) :
    P.map (fun ω ↦ (orderStatistic k (fun i ↦ X i ω),
        orderStatistic ⟨k.val + 1, hk⟩ (fun i ↦ X i ω))) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal
        (consecutiveOrderStatisticPdf n (k.val + 1) (fun u ↦ 1 - cdf μ u) f p)) := by
  let r := k.val + 1; let k1 : Fin n := ⟨k.val + 1, hk⟩
  let pair : (Fin n → ℝ) → ℝ × ℝ := fun x ↦ (orderStatistic k x, orderStatistic k1 x)
  have hpair_meas : Measurable pair :=
    (measurable_orderStatistic k).prodMk (measurable_orderStatistic k1)
  rw [((hasLaw_map hpair_meas.aemeasurable).fun_comp (hindep.hasLaw_pi hlaw)).map_eq]
  let ν₀ := Measure.pi fun _ : Fin n ↦ μ
  let _ : IsProbabilityMeasure (ν₀.map pair) :=
    ⟨by rw [Measure.map_apply hpair_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let g₂ := fun p ↦ ENNReal.ofReal (consecutiveOrderStatisticPdf n r (fun u ↦ 1 - cdf μ u) f p)
  have hg₂_meas : Measurable g₂ :=
    (measurable_consecutiveOrderStatisticPdf hf_meas (measurable_one_sub_cdf μ) n r).ennreal_ofReal
  have hmarg_k := map_orderStatistic_pi_eq_withDensity hμ hf_meas k
  have hM₂_univ : ((volume.prod volume).withDensity g₂) Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod _ hg₂_meas.aemeasurable]
    have hinner (u : ℝ) : ∫⁻ v, g₂ (u, v) ∂volume =
        ENNReal.ofReal (orderStatisticPdf n r (cdf μ) f u) := by
      rw [(setLIntegral_eq_of_support_subset (s := Set.Ioi u) fun v hv ↦ by
          by_contra hle; refine hv ?_; dsimp [g₂]
          rw [consecutiveOrderStatisticPdf_of_le _ _ _ _ (p := (u, v)) (not_lt.mp hle),
            ENNReal.ofReal_zero]).symm,
        setLIntegral_Ioi_consecutiveOrderStatisticPdf hμ hf0 hf_meas hk u u, max_self]; rfl
    simp_rw [hinner]; rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hmarg_k,
      Measure.map_apply (measurable_orderStatistic k) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  have hle_case {a b : ℝ} (hab : a ≤ b) : (ν₀.map pair) (Set.Iic a ×ˢ Set.Ioi b) =
      ((volume.prod volume).withDensity g₂) (Set.Iic a ×ˢ Set.Ioi b) := by
    rw [Measure.map_apply hpair_meas (measurableSet_Iic.prod measurableSet_Ioi)]
    change ν₀ {x | orderStatistic k x ≤ a ∧ b < orderStatistic k1 x} = _
    have hmeas_u : Measurable (fun u ↦ ENNReal.ofReal ((r : ℝ) * cdf μ u ^ (r - 1) * f u)) :=
      ((measurable_const.mul ((monotone_cdf μ).measurable.pow_const _)).mul hf_meas).ennreal_ofReal
    have := sub_nonneg.mpr (cdf_le_one μ b)
    rw [setOf_orderStatistic_le_and_lt_eq k hk hab, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← measureReal_def, measureReal_pi_card_Iic_eq_and_eq hab,
      withDensity_consecutivePdf_prod_Ioi hμ hf0 hf_meas hk measurableSet_Iic b,
      setLIntegral_congr_fun measurableSet_Iic fun u hu ↦ by
        rw [max_eq_right (hu.trans hab),
          show (r : ℝ) * (n.choose r : ℝ) * cdf μ u ^ (r - 1) * (1 - cdf μ b) ^ (n - r) * f u =
            ((n.choose r : ℝ) * (1 - cdf μ b) ^ (n - r)) * ((r : ℝ) * cdf μ u ^ (r - 1) * f u) by
            ring, ENNReal.ofReal_mul (by positivity)],
      lintegral_const_mul _ hmeas_u, setLIntegral_Iic_deriv_comp_cdf hμ hf_meas (G := fun x ↦ x ^ r)
        (g' := fun x ↦ (r : ℝ) * x ^ (r - 1)) (by fun_prop)
        (fun x hx ↦ by have := hx.1; positivity) (hasDerivAt_pow r) (zero_pow (by omega)) a,
      ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  refine measure_prod_eq_of_Iic_prod_Ioi (measure_univ.trans hM₂_univ.symm) fun a b ↦
    (le_or_gt a b).elim hle_case fun hba ↦ ?_
  have hm1 : MeasurableSet (Set.Ioc b a ×ˢ Set.Ioi b) := measurableSet_Ioc.prod measurableSet_Ioi
  have hdisj : Disjoint (Set.Iic b ×ˢ Set.Ioi b) (Set.Ioc b a ×ˢ Set.Ioi b) :=
    Set.disjoint_left.mpr fun _ hp1 hp2 ↦ absurd hp1.1 hp2.1.1.not_ge
  rw [show Set.Iic a ×ˢ Set.Ioi b = (Set.Iic b ×ˢ Set.Ioi b) ∪ (Set.Ioc b a ×ˢ Set.Ioi b) by
      rw [← Set.union_prod, Set.Iic_union_Ioc_eq_Iic hba.le],
    measure_union hdisj hm1, measure_union hdisj hm1, hle_case le_rfl]; congr 1
  have hpre : pair ⁻¹' (Set.Ioc b a ×ˢ Set.Ioi b) = orderStatistic k ⁻¹' Set.Ioc b a := by
    ext x; simp only [pair, k1, Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Set.mem_Ioi,
      and_iff_left_iff_imp]; refine fun ⟨hbu, _⟩ ↦ lt_of_lt_of_le hbu ?_
    rw [orderStatistic_def, orderStatistic_def]
    exact Tuple.monotone_sort x (Fin.mk_le_mk.mpr (Nat.le_succ _))
  rw [Measure.map_apply hpair_meas hm1, hpre,
    ← Measure.map_apply (measurable_orderStatistic k) measurableSet_Ioc, hmarg_k,
    withDensity_apply _ measurableSet_Ioc,
    withDensity_consecutivePdf_prod_Ioi hμ hf0 hf_meas hk measurableSet_Ioc b]
  exact setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [max_eq_left hu.1.le]; rfl
/-- Brownian first-passage order-statistic density on `levyMeasure 0 (δ ^ 2 / (2 * D))`. -/
theorem map_orderStatistic_levyMeasure_eq_withDensity {δ D : ℝ} (hδ : 0 < δ) (hD : 0 < D)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (levyMeasure 0 (δ ^ 2 / (2 * D))) P)
    (k : Fin n) : P.map (fun ω ↦ orderStatistic k (fun i ↦ X i ω)) = volume.withDensity
      (fun t ↦ ENNReal.ofReal (orderStatisticPdf n (k.val + 1)
        (cdf (levyMeasure 0 (δ ^ 2 / (2 * D)))) (levyPDFReal 0 (δ ^ 2 / (2 * D))) t)) := by
  let _ := isProbabilityMeasure_levyMeasure (div_pos (sq_pos_of_pos hδ) (mul_pos two_pos hD)) 0
  exact map_orderStatistic_eq_withDensity
    ((levyMeasure_eq_withDensity 0 _).trans (congrArg _ (funext (levyPDF_eq_ofReal 0 _))))
    (measurable_levyPDFReal 0 _) hindep hlaw k
/-- Brownian consecutive order-statistic density on `levyMeasure 0 (δ ^ 2 / (2 * D))`. -/
theorem map_consecutiveOrderStatistic_levyMeasure_eq_withDensity {δ D : ℝ} (hδ : 0 < δ) (hD : 0 < D)
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (levyMeasure 0 (δ ^ 2 / (2 * D))) P)
    {k : Fin n} (hk : k.val + 1 < n) :
    P.map (fun ω ↦ (orderStatistic k (fun i ↦ X i ω),
        orderStatistic ⟨k.val + 1, hk⟩ (fun i ↦ X i ω))) =
      (volume.prod volume).withDensity (fun p ↦ ENNReal.ofReal (consecutiveOrderStatisticPdf n
        (k.val + 1) (fun u ↦ 1 - cdf (levyMeasure 0 (δ ^ 2 / (2 * D))) u)
        (levyPDFReal 0 (δ ^ 2 / (2 * D))) p)) := by
  let _ := isProbabilityMeasure_levyMeasure (div_pos (sq_pos_of_pos hδ) (mul_pos two_pos hD)) 0
  exact map_consecutiveOrderStatistic_eq_withDensity
    ((levyMeasure_eq_withDensity 0 _).trans (congrArg _ (funext (levyPDF_eq_ofReal 0 _))))
    (levyPDFReal_nonneg 0 _) (measurable_levyPDFReal 0 _) hindep hlaw hk

/-! ### 2. Conditional Survival of `(k + 1)`-th Arrival Given `k`-th Arrival -/
/-- Conditional survival density ratio `((1 - cdf μ t) / (1 - cdf μ s)) ^ (n - r)`. -/
theorem integral_consecutiveOrderStatisticPdf_div_orderStatisticPdf
    (hμ : μ = volume.withDensity fun u ↦ ENNReal.ofReal (f u)) (hf0 : ∀ u, 0 ≤ f u)
    (hf_meas : Measurable f) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) {s t : ℝ} (hst : s ≤ t)
    (hfs : f s ≠ 0) (hFs0 : cdf μ s ≠ 0) (hFs1 : cdf μ s < 1) :
    (∫ v in Set.Ioi t, consecutiveOrderStatisticPdf n r (fun u ↦ 1 - cdf μ u) f (s, v)) /
        orderStatisticPdf n r (cdf μ) f s = ((1 - cdf μ t) / (1 - cdf μ s)) ^ (n - r) := by
  have hgm : Measurable (fun v ↦ ((n - r : ℕ) : ℝ) * (1 - cdf μ v) ^ (n - r - 1) * f v) :=
    (measurable_const.mul ((measurable_one_sub_cdf μ).pow_const _)).mul hf_meas
  have hpow : ∫ v in Set.Ioi t, ((n - r : ℕ) : ℝ) * (1 - cdf μ v) ^ (n - r - 1) * f v =
      (1 - cdf μ t) ^ (n - r) := by
    rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun v ↦ by have := sub_nonneg.mpr (cdf_le_one μ v); have := hf0 v; positivity)
        hgm.aestronglyMeasurable, setLIntegral_Ioi_one_sub_cdf_pow hμ hf_meas (by omega) t,
      ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr (cdf_le_one μ t)) _)]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun v hv ↦ by
      rw [consecutiveOrderStatisticPdf_of_lt _ _ _ _ (p := (s, v)) (lt_of_le_of_lt hst hv)]; ring :
      ∀ v ∈ Set.Ioi t, consecutiveOrderStatisticPdf n r (fun u ↦ 1 - cdf μ u) f (s, v) =
        ((r : ℝ) * (n.choose r : ℝ) * cdf μ s ^ (r - 1) * f s) *
          (((n - r : ℕ) : ℝ) * (1 - cdf μ v) ^ (n - r - 1) * f v)),
    integral_const_mul, hpow, orderStatisticPdf, div_pow]
  have : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [pow_ne_zero (r - 1) hFs0, pow_ne_zero (n - r) (sub_ne_zero.mpr hFs1.ne'),
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hrn.le).ne' : (n.choose r : ℝ) ≠ 0)]
/-- Conditional survival disintegration of `P.real {X_{(k)} ∈ A ∧ t < X_{(k + 1)}}`. -/
theorem measureReal_orderStatistic_mem_and_lt_eq_integral
    (hμ : μ = volume.withDensity fun u ↦ ENNReal.ofReal (f u)) (hf0 : ∀ u, 0 ≤ f u)
    (hf_meas : Measurable f) (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P)
    {k : Fin n} (hk : k.val + 1 < n) {t : ℝ} (ht : cdf μ t < 1) {A : Set ℝ} (hA : MeasurableSet A)
    (hAt : A ⊆ Set.Iic t) : P.real {ω | orderStatistic k (fun i ↦ X i ω) ∈ A ∧
        t < orderStatistic ⟨k.val + 1, hk⟩ (fun i ↦ X i ω)} =
      ∫ s in A, ((1 - cdf μ t) / (1 - cdf μ s)) ^ (n - (k.val + 1))
        ∂(P.map (fun ω ↦ orderStatistic k (fun i ↦ X i ω))) := by
  let r := k.val + 1; let k1 : Fin n := ⟨k.val + 1, hk⟩
  let Xk := fun ω ↦ orderStatistic k (fun i ↦ X i ω)
  have hpair_ae : AEMeasurable (fun ω ↦ (Xk ω, orderStatistic k1 (fun i ↦ X i ω))) P :=
    ((measurable_orderStatistic k).prodMk (measurable_orderStatistic k1)).comp_aemeasurable
      (hindep.hasLaw_pi hlaw).aemeasurable
  have hg_meas : Measurable (fun s ↦ ENNReal.ofReal (orderStatisticPdf n r (cdf μ) f s)) :=
    (((measurable_const.mul ((monotone_cdf μ).measurable.pow_const _)).mul
      ((measurable_one_sub_cdf μ).pow_const _)).mul hf_meas).ennreal_ofReal
  let q : ℝ → ℝ := fun s ↦ ((1 - cdf μ t) / (1 - cdf μ s)) ^ (n - r)
  have hq_meas : Measurable q := (measurable_const.div (measurable_one_sub_cdf μ)).pow_const _
  rw [measureReal_def, integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' hA).mpr
    (Filter.Eventually.of_forall fun s hs ↦ pow_nonneg (div_nonneg (sub_nonneg.mpr (cdf_le_one μ t))
      (sub_pos.mpr (lt_of_le_of_lt (monotone_cdf μ (hAt hs)) ht)).le) _))
    hq_meas.aestronglyMeasurable]
  congr 1; rw [show {ω | Xk ω ∈ A ∧ t < orderStatistic k1 (fun i ↦ X i ω)} =
      (fun ω ↦ (Xk ω, orderStatistic k1 (fun i ↦ X i ω))) ⁻¹' (A ×ˢ Set.Ioi t) from rfl,
    ← Measure.map_apply_of_aemeasurable hpair_ae (hA.prod measurableSet_Ioi),
    map_consecutiveOrderStatistic_eq_withDensity hμ hf0 hf_meas hindep hlaw hk,
    withDensity_consecutivePdf_prod_Ioi hμ hf0 hf_meas hk hA t,
    map_orderStatistic_eq_withDensity hμ hf_meas hindep hlaw k,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hg_meas hq_meas.ennreal_ofReal hA]
  refine setLIntegral_congr_fun hA fun s hs ↦ ?_
  have := cdf_nonneg μ s; have := sub_nonneg.mpr (cdf_le_one μ s); have := hf0 s
  have hSpow_ne : (1 - cdf μ s) ^ (n - r) ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr (lt_of_le_of_lt (monotone_cdf μ (hAt hs)) ht).ne')
  rw [max_eq_right (hAt hs), Pi.mul_apply,
    ← ENNReal.ofReal_mul (by dsimp [orderStatisticPdf]; positivity)]
  congr 1; dsimp [orderStatisticPdf, q, r] at hSpow_ne ⊢; rw [div_pow]; field_simp
end OrderStatisticDensities
/-- Exponential conditional survival limit `((1 - Ft n) / (1 - Fs n)) ^ (n - r) → exp (-c)`. -/
theorem tendsto_condSurvivalRatio_exp {r : ℕ} {Fs Ft : ℕ → ℝ} {c : ℝ}
    (hbounds : ∀ᶠ n in atTop, 0 ≤ Fs n ∧ Fs n ≤ Ft n ∧ Ft n < 1) (hFt : Tendsto Ft atTop (𝓝 0))
    (hdiff : Tendsto (fun n : ℕ ↦ ((n - r : ℕ) : ℝ) * (Ft n - Fs n)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ ((1 - Ft n) / (1 - Fs n)) ^ (n - r)) atTop (𝓝 (Real.exp (-c))) := by
  have hFs : Tendsto Fs atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hFt (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2.1)
  have h1Fs : Tendsto (fun n ↦ 1 - Fs n) atTop (𝓝 1) := (by simpa using tendsto_const_nhds.sub hFs)
  let δ : ℕ → ℝ := fun n ↦ (Ft n - Fs n) / (1 - Fs n)
  have h1δ : Tendsto (fun n ↦ 1 - δ n) atTop (𝓝 1) :=
    (by simpa using tendsto_const_nhds.sub ((hFt.sub hFs).div h1Fs one_ne_zero))
  have hmδ : Tendsto (fun n : ℕ ↦ ((n - r : ℕ) : ℝ) * δ n) atTop (𝓝 c) := by
    have hdiv := hdiff.div h1Fs one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun n ↦ mul_div_assoc _ _ _
  have h1δ_ev : ∀ᶠ n in atTop, 1 - δ n = (1 - Ft n) / (1 - Fs n) ∧ 0 < 1 - δ n := by
    filter_upwards [hbounds] with n ⟨_, hst, ht1⟩; have hs1 := lt_of_le_of_lt hst ht1
    have heq : 1 - δ n = (1 - Ft n) / (1 - Fs n) := by
      dsimp [δ]; field_simp [sub_ne_zero.mpr hs1.ne']; ring
    exact ⟨heq, heq.symm ▸ div_pos (sub_pos.mpr ht1) (sub_pos.mpr hs1)⟩
  have hlog : Tendsto (fun n : ℕ ↦ ((n - r : ℕ) : ℝ) * Real.log (1 - δ n)) atTop (𝓝 (-c)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hmδ.neg.div h1δ one_ne_zero) hmδ.neg ?_ ?_
    · filter_upwards [h1δ_ev] with n ⟨_, h1δ_pos⟩
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1δ_pos)
      rw [Real.log_inv, show (1 - δ n)⁻¹ - 1 = δ n / (1 - δ n) by
        field_simp [h1δ_pos.ne']; ring] at hinv
      exact (by ring : -(((n - r : ℕ) : ℝ) * δ n) / (1 - δ n) =
        ((n - r : ℕ) : ℝ) * (-δ n / (1 - δ n))).trans_le
        (mul_le_mul_of_nonneg_left (by linarith [neg_div' (1 - δ n) (δ n)]) (Nat.cast_nonneg _))
    · filter_upwards [h1δ_ev] with n ⟨_, h1δ_pos⟩; exact (mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos h1δ_pos] : Real.log (1 - δ n) ≤ -δ n)
        (Nat.cast_nonneg _)).trans_eq (by ring)
  refine ((Real.continuous_exp.tendsto (-c)).comp hlog).congr' ?_
  filter_upwards [h1δ_ev] with n ⟨heq, hpos⟩; simp only [Function.comp_apply, heq]
  rw [mul_comm, ← Real.rpow_def_of_pos (heq ▸ hpos), Real.rpow_natCast]

/-! ### 3. Recursive Exit-Level Update Rule and Sequential Order-Statistic Sampling -/
section RecursiveExitLevel
/-- Recursive cumulative exit-probability update rule from uniform draws `u`. -/
noncomputable def recursiveExitLevel (n : ℕ) (u : ℕ → ℝ) : ℕ → ℝ :=
  Nat.rec 0 fun k acc ↦ acc + Real.log (1 / u k) / ((n - k : ℕ) : ℝ)
theorem recursiveExitLevel_def (n : ℕ) (u : ℕ → ℝ) : recursiveExitLevel n u =
    Nat.rec 0 fun k acc ↦ acc + Real.log (1 / u k) / ((n - k : ℕ) : ℝ) := (rfl)
@[simp, grind =] theorem recursiveExitLevel_zero (n : ℕ) (u : ℕ → ℝ) :
    recursiveExitLevel n u 0 = 0 := (rfl)
@[simp, grind =] theorem recursiveExitLevel_succ (n : ℕ) (u : ℕ → ℝ) (k : ℕ) :
    recursiveExitLevel n u (k + 1) =
      recursiveExitLevel n u k + Real.log (1 / u k) / ((n - k : ℕ) : ℝ) := (rfl)
/-- Closed-form finite-sum expression for `recursiveExitLevel`. -/
theorem recursiveExitLevel_eq_sum (n : ℕ) (u : ℕ → ℝ) (k : ℕ) :
    recursiveExitLevel n u k = ∑ j ∈ Finset.range k, Real.log (1 / u j) / ((n - j : ℕ) : ℝ) := by
  induction k with | zero => simp | succ k ih => rw [recursiveExitLevel_succ, ih, sum_range_succ]
/-- Strict one-step monotonicity of `recursiveExitLevel` when `k < n` and `u k ∈ (0, 1)`. -/
theorem recursiveExitLevel_lt_succ {n k : ℕ} {u : ℕ → ℝ} (hk : k < n) (hu : u k ∈ Set.Ioo 0 1) :
    recursiveExitLevel n u k < recursiveExitLevel n u (k + 1) :=
  lt_add_of_pos_right _
    (div_pos (Real.log_pos (one_lt_one_div hu.1 hu.2)) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk)))
/-- Strict positivity of `recursiveExitLevel n u k` for `1 ≤ k ≤ n` and `u j ∈ (0, 1)`. -/
theorem recursiveExitLevel_pos {n k : ℕ} {u : ℕ → ℝ} (hk0 : 0 < k) (hkn : k ≤ n)
    (hu : ∀ j < k, u j ∈ Set.Ioo 0 1) : 0 < recursiveExitLevel n u k := by
  rw [recursiveExitLevel_eq_sum]
  exact sum_pos (fun j hj ↦ div_pos (Real.log_pos (one_lt_one_div (hu j (mem_range.mp hj)).1
    (hu j (mem_range.mp hj)).2)) (Nat.cast_pos.mpr (by have := mem_range.mp hj; omega)))
    (nonempty_range_iff.mpr hk0.ne')
/-- Exact multiplicative conditional-survival recursion for sequential order-statistic levels. -/
noncomputable def exactRecursiveSurvival (n : ℕ) (u : ℕ → ℝ) : ℕ → ℝ :=
  Nat.rec 1 fun k acc ↦ acc * (u k) ^ (1 / ((n - k : ℕ) : ℝ))
theorem exactRecursiveSurvival_def (n : ℕ) (u : ℕ → ℝ) : exactRecursiveSurvival n u =
    Nat.rec 1 fun k acc ↦ acc * (u k) ^ (1 / ((n - k : ℕ) : ℝ)) := (rfl)
@[simp, grind =] theorem exactRecursiveSurvival_zero (n : ℕ) (u : ℕ → ℝ) :
    exactRecursiveSurvival n u 0 = 1 := (rfl)
@[simp, grind =] theorem exactRecursiveSurvival_succ (n : ℕ) (u : ℕ → ℝ) (k : ℕ) :
    exactRecursiveSurvival n u (k + 1) =
      exactRecursiveSurvival n u k * (u k) ^ (1 / ((n - k : ℕ) : ℝ)) := (rfl)
/-- Closed-form finite-product expression for `exactRecursiveSurvival`. -/
theorem exactRecursiveSurvival_eq_prod (n : ℕ) (u : ℕ → ℝ) (k : ℕ) :
    exactRecursiveSurvival n u k = ∏ j ∈ Finset.range k, (u j) ^ (1 / ((n - j : ℕ) : ℝ)) := by
  induction k with | zero => simp | succ k ih =>
    rw [exactRecursiveSurvival_succ, ih, prod_range_succ]
/-- Exact finite-`n` relation `exactRecursiveSurvival n u k = exp (-recursiveExitLevel n u k)`. -/
theorem exactRecursiveSurvival_eq_exp_neg_recursiveExitLevel {n k : ℕ} {u : ℕ → ℝ} (hkn : k ≤ n)
    (hu : ∀ j < k, u j ∈ Set.Ioo 0 1) :
    exactRecursiveSurvival n u k = Real.exp (-recursiveExitLevel n u k) := by
  induction k with | zero => simp | succ k ih =>
    rw [exactRecursiveSurvival_succ, ih (by omega) (fun j hj ↦ hu j (by omega)),
      Real.rpow_def_of_pos (hu k (Nat.lt_succ_self k)).1, ← Real.exp_add, recursiveExitLevel_succ,
      one_div (u k), Real.log_inv]; congr 1; ring
/-- Scaled limit `n * recursiveExitLevel n u k → ∑ j ∈ range k, log (1 / u j)`. -/
theorem tendsto_mul_recursiveExitLevel {k : ℕ} {u : ℕ → ℝ} (hu : ∀ j < k, u j ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * recursiveExitLevel n u k) atTop
      (𝓝 (∑ j ∈ Finset.range k, Real.log (1 / u j))) := by
  induction k with | zero => simp | succ k ih =>
    have h1 := ih fun j hj ↦ hu j (by omega)
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (k : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ ↦ Real.log (1 / u k) * ((n : ℝ) / ((n - k : ℕ) : ℝ))) atTop
        (𝓝 (Real.log (1 / u k))) := by
      refine (by simpa using (hsub.inv₀ one_ne_zero).const_mul (Real.log (1 / u k)) :
        Tendsto (fun n : ℕ ↦ Real.log (1 / u k) * (1 - (k : ℝ) / (n : ℝ))⁻¹) atTop
          (𝓝 (Real.log (1 / u k)))).congr' ?_
      filter_upwards [eventually_ge_atTop (max 1 k)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub (le_of_max_le_right hn)]; field_simp [hn0]
    rw [sum_range_succ]; exact (h1.add h2).congr fun n ↦ by rw [recursiveExitLevel_succ]; ring
private lemma exp_neg_sub_one_add_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) - 1 + x ≤ x ^ 2 / 2 := by
  have hderiv (y : ℝ) : HasDerivAt (fun y ↦ 1 - y + y ^ 2 / 2 - Real.exp (-y))
      (-1 + y + Real.exp (-y)) y :=
    ((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)).add
      ((hasDerivAt_pow 2 y).div_const (2 : ℝ))).sub (hasDerivAt_id' y).neg.exp).congr_deriv
      (by dsimp; ring)
  have h0 := monotone_of_deriv_nonneg (fun y ↦ (hderiv y).differentiableAt)
    (fun y ↦ by rw [(hderiv y).deriv]; linarith [Real.add_one_le_exp (-y)]) hx
  dsimp at h0; linarith [Real.exp_zero]
/-- Scaled asymptotic equivalence of `recursiveExitLevel` and `1 - exactRecursiveSurvival`. -/
theorem tendsto_mul_recursiveExitLevel_sub_exact {k : ℕ} {u : ℕ → ℝ}
    (hu : ∀ j < k, u j ∈ Set.Ioo 0 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (recursiveExitLevel n u k - (1 - exactRecursiveSurvival n u k)))
      atTop (𝓝 0) := by
  have hmul := tendsto_mul_recursiveExitLevel hu
  have hx0 : Tendsto (fun n : ℕ ↦ recursiveExitLevel n u k) atTop (𝓝 0) :=
    (hmul.div_atTop tendsto_natCast_atTop_atTop).congr' <| by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hn0]
  have hnn_lvl (n : ℕ) : 0 ≤ recursiveExitLevel n u k := by
    rw [recursiveExitLevel_eq_sum]; exact sum_nonneg fun j hj ↦ div_nonneg
      (Real.log_nonneg (one_le_one_div (hu j (mem_range.mp hj)).1 (hu j (mem_range.mp hj)).2.le))
      (Nat.cast_nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hmul.mul hx0).div_const 2) ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop k] with n hn <;>
    rw [exactRecursiveSurvival_eq_exp_neg_recursiveExitLevel hn hu,
      show recursiveExitLevel n u k - (1 - Real.exp (-recursiveExitLevel n u k)) =
        Real.exp (-recursiveExitLevel n u k) - 1 + recursiveExitLevel n u k by ring]
  · exact mul_nonneg (Nat.cast_nonneg n)
      (by linarith [Real.add_one_le_exp (-recursiveExitLevel n u k)])
  · linarith [mul_le_mul_of_nonneg_left (exp_neg_sub_one_add_le (hnn_lvl n))
      (Nat.cast_nonneg n), show (n : ℝ) * (recursiveExitLevel n u k ^ 2 / 2) =
      ((n : ℝ) * recursiveExitLevel n u k) * recursiveExitLevel n u k / 2 by ring]
private lemma exactRecursiveSurvival_congr {n k : ℕ} {u v : ℕ → ℝ} (h : ∀ j < k, u j = v j) :
    exactRecursiveSurvival n u k = exactRecursiveSurvival n v k := by
  induction k with | zero => rfl | succ k ih =>
    rw [exactRecursiveSurvival_succ, exactRecursiveSurvival_succ,
      ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)]
private lemma exactRecursiveSurvival_succ_sample (n k : ℕ) (w : ℕ → ℝ) :
    exactRecursiveSurvival (n + 1) w (k + 1) =
      w 0 ^ (1 / ((n + 1 : ℕ) : ℝ)) * exactRecursiveSurvival n (fun m ↦ w (m + 1)) k := by
  induction k with | zero => simp | succ k ih =>
    rw [exactRecursiveSurvival_succ, ih, exactRecursiveSurvival_succ,
      Nat.succ_sub_succ_eq_sub, mul_assoc]
private abbrev orderedCube (n : ℕ) : Set (Fin n → ℝ) :=
  {y | StrictMono y ∧ ∀ j, y j ∈ Set.Ioo (0 : ℝ) 1}
private noncomputable abbrev orderedCubeDensity (n : ℕ) : (Fin n → ℝ) → ℝ≥0∞ :=
  (orderedCube n).indicator fun _ ↦ (n.factorial : ℝ≥0∞)
private noncomputable def uniformSeqOrderMap (n : ℕ) (u : Fin n → ℝ) (j : Fin n) : ℝ :=
  1 - exactRecursiveSurvival n (Function.extend Fin.val u (fun _ ↦ 0)) (j.val + 1)
private lemma measurable_uniformSeqOrderMap (n : ℕ) : Measurable (uniformSeqOrderMap n) := by
  have heq : uniformSeqOrderMap n = fun (u : Fin n → ℝ) (j : Fin n) ↦ 1 - ∏ m : Fin (j.val + 1),
      (u ⟨m.val, lt_of_lt_of_le m.isLt j.isLt⟩) ^ (1 / ((n - m.val : ℕ) : ℝ)) := by
    funext u j; simp only [uniformSeqOrderMap, exactRecursiveSurvival_eq_prod,
      ← Fin.prod_univ_eq_prod_range]; congr 2; ext m
    exact congrArg (· ^ _) (Fin.val_injective.extend_apply u (fun _ ↦ 0)
      (⟨m.val, lt_of_lt_of_le m.isLt j.isLt⟩ : Fin n))
  rw [heq]; exact Measurable.of_eval fun j ↦ measurable_const.sub <| Finset.measurable_prod
    Finset.univ fun m _ ↦
      (measurable_pi_apply (⟨m.val, lt_of_lt_of_le m.isLt j.isLt⟩ : Fin n)).pow_const _
private lemma uniformSeqOrderMap_cons (n : ℕ) (u₀ : ℝ) (u : Fin n → ℝ) :
    uniformSeqOrderMap (n + 1) (Fin.cons u₀ u) = Fin.cons (1 - u₀ ^ (1 / ((n + 1 : ℕ) : ℝ)))
      (fun i ↦ (1 - u₀ ^ (1 / ((n + 1 : ℕ) : ℝ))) +
        u₀ ^ (1 / ((n + 1 : ℕ) : ℝ)) * uniformSeqOrderMap n u i) := by
  have h0 : Function.extend Fin.val (Fin.cons u₀ u) (fun _ ↦ 0) 0 = u₀ :=
    (by simpa using Fin.val_injective.extend_apply (Fin.cons u₀ u) (fun _ ↦ 0) (0 : Fin (n + 1)))
  funext j; refine Fin.cases (by simp [uniformSeqOrderMap, h0]) (fun i ↦ ?_) j
  simp only [Fin.cons_succ, uniformSeqOrderMap, Fin.val_succ, exactRecursiveSurvival_succ_sample,
    h0]
  rw [exactRecursiveSurvival_congr (v := Function.extend Fin.val u (fun _ ↦ 0)) fun m hm ↦
    (Fin.val_injective.extend_apply (Fin.cons u₀ u) (fun _ ↦ 0)
      (⟨m, lt_of_lt_of_le hm i.isLt⟩ : Fin n).succ).trans
      (Fin.val_injective.extend_apply u (fun _ ↦ 0) ⟨m, lt_of_lt_of_le hm i.isLt⟩).symm]; ring
private lemma map_one_sub_rpow_uniformMeasure (n : ℕ) :
    (uniformMeasure 0 1).map (fun u₀ : ℝ ↦ 1 - u₀ ^ (1 / ((n + 1 : ℕ) : ℝ))) =
      volume.withDensity ((Set.Ioo (0 : ℝ) 1).indicator fun y₀ ↦
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (1 - y₀) ^ n)) := by
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := (by positivity)
  rw [← betaMeasure_one_one, show (fun u₀ : ℝ ↦ 1 - u₀ ^ (1 / ((n + 1 : ℕ) : ℝ))) =
      (fun s : ℝ ↦ 1 - s) ∘ (fun u₀ : ℝ ↦ u₀ ^ (1 / ((n + 1 : ℕ) : ℝ))) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    betaMeasure_map_rpow_one_right one_pos (one_div_pos.mpr hn1), one_div_one_div,
    betaMeasure_map_one_sub, betaMeasure_eq_withDensity_ofReal]
  congr 1; ext y₀; change betaPDF 1 ((n + 1 : ℕ) : ℝ) y₀ = _
  by_cases hy₀ : y₀ ∈ Set.Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hy₀, betaPDF_of_pos_lt_one hy₀.1 hy₀.2, beta_one_left hn1,
      one_div_one_div, sub_self, Real.rpow_zero, mul_one,
      show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
  · rw [Set.indicator_of_notMem hy₀]; exact (le_or_gt y₀ 0).elim betaPDF_eq_zero_of_nonpos
      fun hgt ↦ betaPDF_eq_zero_of_one_le (le_of_not_gt fun hlt ↦ hy₀ ⟨hgt, hlt⟩)
private lemma finCons_mem_orderedCube_iff (n : ℕ) (y₀ : ℝ) (w : Fin n → ℝ) :
    Fin.cons y₀ w ∈ orderedCube (n + 1) ↔ y₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (fun i : Fin n ↦ (w i - y₀) / (1 - y₀)) ∈ orderedCube n := by
  refine ⟨fun ⟨hmono, hmem⟩ ↦ ?_, fun ⟨hy₀, hmono, hmem⟩ ↦ ?_⟩
  · have hy₀ : y₀ ∈ Set.Ioo (0 : ℝ) 1 := (by simpa using hmem 0)
    have hs : 0 < 1 - y₀ := sub_pos.mpr hy₀.2
    exact ⟨hy₀, fun i j hij ↦ div_lt_div_of_pos_right
      (sub_lt_sub_right (by simpa using hmono (Fin.succ_lt_succ_iff.mpr hij)) y₀) hs, fun i ↦
      ⟨div_pos (sub_pos.mpr (by simpa using hmono (Fin.succ_pos i))) hs,
        (div_lt_one hs).mpr (by linarith [(by simpa using hmem i.succ : w i ∈ Set.Ioo 0 1).2])⟩⟩
  · have hs : 0 < 1 - y₀ := sub_pos.mpr hy₀.2
    have hw (i : Fin n) : y₀ < w i ∧ w i < 1 := ⟨sub_pos.mp
      ((div_pos_iff_of_pos_right hs).mp (hmem i).1), by linarith [(div_lt_one hs).mp (hmem i).2]⟩
    refine ⟨fun a b hab ↦ ?_, fun j ↦ Fin.cases hy₀ (fun i ↦ ⟨hy₀.1.trans (hw i).1, (hw i).2⟩) j⟩
    induction a using Fin.cases <;> induction b using Fin.cases
    · exact absurd hab (lt_irrefl _)
    · exact (hw _).1
    · exact absurd hab (Fin.not_lt_zero _)
    · simp only [Fin.cons_succ]
      linarith [(div_lt_div_iff_of_pos_right hs).mp (hmono (Fin.succ_lt_succ_iff.mp hab))]
/-- Exact uniform sequential survival joint law for all `n` unit-uniform order statistics. -/
theorem map_one_sub_exactRecursiveSurvival_pi_uniformMeasure (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).map (fun u (j : Fin n) ↦
        1 - exactRecursiveSurvival n (Function.extend Fin.val u (fun _ ↦ 0)) (j.val + 1)) =
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).map
        (fun x (j : Fin n) ↦ orderStatistic j x) := by
  rw [map_orderStatistics_pi_uniformMeasure n]
  change (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).map (uniformSeqOrderMap n) =
    volume.withDensity (orderedCubeDensity n)
  induction n with
  | zero => rw [show uniformSeqOrderMap 0 = fun x (j : Fin 0) ↦ orderStatistic j x by
      funext x j; exact j.elim0, map_orderStatistics_pi_uniformMeasure 0]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let φ : ℝ → ℝ := fun u₀ ↦ 1 - u₀ ^ (1 / ((n + 1 : ℕ) : ℝ))
    have hφ_meas : Measurable φ := (by fun_prop)
    let Ψ : ℝ × (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun p ↦ (p.1, fun i ↦ p.1 + (1 - p.1) * p.2 i)
    have hΨ_meas : Measurable Ψ := (by fun_prop)
    have hdecomp : uniformSeqOrderMap (n + 1) ∘ e.symm =
        e.symm ∘ Ψ ∘ Prod.map φ (uniformSeqOrderMap n) := by
      funext ⟨u₀, u⟩; simp only [Function.comp_apply, e,
        MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, uniformSeqOrderMap_cons,
        Prod.map_apply, Ψ, φ]; congr 1; funext i; ring
    rw [(measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ uniformMeasure 0 1) 0)
        |>.symm.map_eq.symm,
      Measure.map_map (measurable_uniformSeqOrderMap (n + 1)) e.symm.measurable, hdecomp,
      ← Measure.map_map e.symm.measurable
        (hΨ_meas.comp (hφ_meas.prodMap (measurable_uniformSeqOrderMap n))),
      ← Measure.map_map hΨ_meas (hφ_meas.prodMap (measurable_uniformSeqOrderMap n)),
      ← Measure.map_prod_map _ _ hφ_meas (measurable_uniformSeqOrderMap n),
      map_one_sub_rpow_uniformMeasure n, ih]
    let f₀ : ℝ → ℝ≥0∞ := (Set.Ioo (0 : ℝ) 1).indicator
      fun y₀ ↦ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (1 - y₀) ^ n)
    have hf₀_meas : Measurable f₀ := ((measurable_const.mul ((measurable_const.sub
      measurable_id).pow_const n)).ennreal_ofReal).indicator measurableSet_Ioo
    have hgₙ_meas : Measurable (orderedCubeDensity n) :=
      measurable_const.indicator (measurableSet_strictMono_mem_Ioo n 0 1)
    have hprod_shear :
        ((volume.withDensity f₀).prod (volume.withDensity (orderedCubeDensity n))).map Ψ =
          (volume : Measure (ℝ × (Fin n → ℝ))).withDensity
            (fun p ↦ orderedCubeDensity (n + 1) (e.symm p)) := by
      have htarget_meas : Measurable (fun p : ℝ × (Fin n → ℝ) ↦
          orderedCubeDensity (n + 1) (e.symm p)) :=
        (measurable_const.indicator (measurableSet_strictMono_mem_Ioo (n + 1) 0 1)).comp
          e.symm.measurable
      ext S hS; rw [Measure.map_apply hΨ_meas hS, Measure.prod_apply (hΨ_meas hS),
        lintegral_withDensity_eq_lintegral_mul _ hf₀_meas
          (measurable_measure_prodMk_left (hΨ_meas hS)), withDensity_apply _ hS,
        ← lintegral_indicator hS,
        show (volume : Measure (ℝ × (Fin n → ℝ))) = (volume : Measure ℝ).prod volume from rfl,
        lintegral_prod _ (htarget_meas.indicator hS).aemeasurable]
      refine lintegral_congr fun y₀ ↦ ?_
      have hS_y₀ : MeasurableSet (Prod.mk y₀ ⁻¹' S) := measurable_prodMk_left hS
      simp_rw [fun w ↦ (Set.indicator_comp_right (Prod.mk y₀) (s := S)
        (g := fun p ↦ orderedCubeDensity (n + 1) (e.symm p)) (x := w)).symm,
        lintegral_indicator hS_y₀]
      by_cases hy₀ : y₀ ∈ Set.Ioo (0 : ℝ) 1
      · have hs : 0 < 1 - y₀ := sub_pos.mpr hy₀.2
        let A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
          Units.mk0 (1 - y₀) hs.ne' • ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)
        have hfib : (volume.withDensity (orderedCubeDensity n)).map
            (fun z (i : Fin n) ↦ y₀ + (1 - y₀) * z i) = volume.withDensity (fun w : Fin n → ℝ ↦
              ENNReal.ofReal (((1 - y₀) ^ n)⁻¹) *
                orderedCubeDensity n (fun i ↦ (w i - y₀) / (1 - y₀))) := by
          rw [show (fun z (i : Fin n) ↦ y₀ + (1 - y₀) * z i) = fun z ↦ (fun _ ↦ y₀) + A z by
              funext z i; simp [A], Measure.map_affine_withDensity volume A (fun _ ↦ y₀),
            show LinearMap.det (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = (1 - y₀) ^ n by
              rw [show (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = (1 - y₀) • LinearMap.id by
                  ext z i; simp [A],
                LinearMap.det_smul, Module.finrank_fin_fun, LinearMap.det_id, mul_one],
            abs_of_pos (inv_pos.mpr (pow_pos hs n))]
          congr 1; ext w; congr 2; apply A.injective; ext i; simp [A]; field_simp [hs.ne']
        have haff_meas : Measurable (fun (z : Fin n → ℝ) (i : Fin n) ↦ y₀ + (1 - y₀) * z i) :=
          (by fun_prop)
        have hfib_meas : Measurable fun a : Fin n → ℝ ↦ ENNReal.ofReal (((1 - y₀) ^ n)⁻¹) *
            orderedCubeDensity n (fun i ↦ (a i - y₀) / (1 - y₀)) :=
          measurable_const.mul (hgₙ_meas.comp (by fun_prop))
        rw [Pi.mul_apply, show Prod.mk y₀ ⁻¹' (Ψ ⁻¹' S) =
            (fun z (i : Fin n) ↦ y₀ + (1 - y₀) * z i) ⁻¹' (Prod.mk y₀ ⁻¹' S) from rfl,
          ← Measure.map_apply haff_meas hS_y₀, hfib,
          withDensity_apply _ hS_y₀, ← lintegral_const_mul (f₀ y₀) hfib_meas]
        refine setLIntegral_congr_fun hS_y₀ fun w _ ↦ ?_
        simp only [Function.comp_apply, f₀, orderedCubeDensity, Set.indicator_of_mem hy₀, e,
          MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
        by_cases hcons : Fin.cons y₀ w ∈ orderedCube (n + 1)
        · rw [Set.indicator_of_mem hcons,
            Set.indicator_of_mem ((finCons_mem_orderedCube_iff n y₀ w).mp hcons).2, ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero n hs.ne'), mul_one, ENNReal.ofReal_natCast,
            Nat.factorial_succ, Nat.cast_mul]
        · simp [hcons, Set.indicator_of_notMem fun hzw ↦
            hcons ((finCons_mem_orderedCube_iff n y₀ w).mpr ⟨hy₀, hzw⟩)]
      · rw [Pi.mul_apply, show f₀ y₀ = 0 from Set.indicator_of_notMem hy₀ _, zero_mul]; symm
        refine (lintegral_eq_zero_iff (htarget_meas.comp measurable_prodMk_left)).mpr
          (ae_of_all _ fun w ↦ ?_)
        simp [e, orderedCubeDensity,
          Set.indicator_of_notMem fun h ↦ hy₀ ((finCons_mem_orderedCube_iff n y₀ w).mp h).1]
    rw [hprod_shear, MeasurableEquiv.map_withDensity e.symm,
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm.map_eq]; simp
private lemma uniformMeasure_zero_one_eq_restrict :
    uniformMeasure 0 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
/-- If `U₀` is uniformly distributed on `(0, 1]`, then `log (1 / U₀)` has law `expMeasure 1`. -/
theorem hasLaw_log_one_div_uniformMeasure {U₀ : Ω → ℝ} (hU₀ : HasLaw U₀ (uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ Real.log (1 / U₀ ω)) (expMeasure 1) P := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have h1sub : HasLaw (fun ω ↦ 1 - U₀ ω) (volume.restrict (Set.Ioo (0 : ℝ) 1)) P := by
    rw [← betaMeasure_one_one] at hU₀; have h := hU₀.one_sub_betaMeasure
    rwa [betaMeasure_one_one, uniformMeasure_zero_one_eq_restrict] at h
  have hcomp := (hasLaw_map (by fun_prop : Measurable fun v : ℝ ↦ -Real.log (1 - v)).aemeasurable)
    |>.fun_comp h1sub
  rw [show (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun v ↦ -Real.log (1 - v)) = expMeasure 1 by
    rw [← Measure.map_quantile_volume_Ioo (expMeasure 1)]; refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    rw [quantile_expMeasure one_pos hv, div_one]] at hcomp
  exact hcomp.congr (ae_of_all _ fun ω ↦ by dsimp; rw [sub_sub_cancel, one_div, Real.log_inv])
/-- Independence of log-uniform increments `ω ↦ log (1 / U j ω)`. -/
theorem iIndepFun_log_one_div {ι : Type*} {U : ι → Ω → ℝ} (hindep : iIndepFun U P) :
    iIndepFun (fun j ω ↦ Real.log (1 / U j ω)) P :=
  hindep.comp (fun _ u ↦ Real.log (1 / u)) fun _ ↦ by fun_prop
/-- Sum of `k ≥ 1` i.i.d. `log (1 / U j ω)` draws has law `gammaMeasure k 1`. -/
theorem hasLaw_sum_log_one_div_gammaMeasure {U : ℕ → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P) {k : ℕ} (hk : 0 < k) :
    HasLaw (fun ω ↦ ∑ j ∈ Finset.range k, Real.log (1 / U j ω)) (gammaMeasure (k : ℝ) 1) P := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hcomp := (hasLaw_map (Finset.measurable_sum Finset.univ
    fun j (_ : j ∈ Finset.univ) ↦ measurable_pi_apply (a := j)).aemeasurable).fun_comp
    (((iIndepFun_log_one_div hindep).precomp Fin.val_injective).hasLaw_pi
      fun j : Fin k ↦ hasLaw_log_one_div_uniformMeasure (hlaw j.val))
  rw [map_sum_pi_expMeasure_eq_gammaMeasure hk one_pos] at hcomp
  exact hcomp.congr (ae_of_all _ fun ω ↦
    (Fin.sum_univ_eq_sum_range (fun j ↦ Real.log (1 / U j ω)) k).symm)
/-- Exact quantile sampling law for the fastest arrival `orderStatistic ⟨0, hn⟩`. -/
theorem hasLaw_quantile_one_sub_exactRecursiveSurvival_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {U : ℕ → Ω → ℝ} (hU₀ : HasLaw (U 0) (uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ μ.quantile (1 - exactRecursiveSurvival n (fun j ↦ U j ω) 1))
      ((Measure.pi fun _ : Fin n ↦ μ).map (orderStatistic ⟨0, hn⟩)) P := by
  rw [map_orderStatistic_pi_eq_map_betaMeasure_quantile]
  simp only [Nat.cast_zero, zero_add, sub_zero, exactRecursiveSurvival_succ,
    exactRecursiveSurvival_zero, Nat.sub_zero, one_mul]
  rw [← betaMeasure_one_one] at hU₀
  have hrpow := (hasLaw_map (by fun_prop : Measurable fun u : ℝ ↦ u ^ (1 / (n : ℝ))).aemeasurable)
    |>.fun_comp hU₀
  rw [betaMeasure_map_rpow_one_right one_pos (one_div_pos.mpr (Nat.cast_pos.mpr hn)),
    one_div_one_div] at hrpow
  exact (hasLaw_map μ.measurable_quantile.aemeasurable).fun_comp hrpow.one_sub_betaMeasure
/-- **Exact `k`-step sequential quantile order-statistic joint law**: for any real probability
measure `μ`, `k ≤ n`, and i.i.d. unit-uniform `U`, the sequential tuple has the exact joint law of
the first `k` order statistics of `n` i.i.d. draws from `μ`. -/
theorem hasLaw_quantile_one_sub_exactRecursiveSurvival {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n k : ℕ} (hkn : k ≤ n) {U : ℕ → Ω → ℝ} (hindep : iIndepFun U P)
    (hlaw : ∀ j, HasLaw (U j) (uniformMeasure 0 1) P) :
    HasLaw (fun ω (j : Fin k) ↦
        μ.quantile (1 - exactRecursiveSurvival n (fun m ↦ U m ω) (j.val + 1)))
      ((Measure.pi fun _ : Fin n ↦ μ).map
        (fun x (j : Fin k) ↦ orderStatistic ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩ x)) P := by
  let ρ₀ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  let emb (j : Fin k) : Fin n := ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩
  let Qₖ : (Fin n → ℝ) → (Fin k → ℝ) := fun y j ↦ μ.quantile (y (emb j))
  have hQₖ : Measurable Qₖ := Measurable.of_eval fun j ↦
    μ.measurable_quantile.comp (measurable_pi_apply (emb j))
  have hpi_q : ρ₀.map (fun u (i : Fin n) ↦ μ.quantile (u i)) = Measure.pi fun _ : Fin n ↦ μ := by
    rw [Measure.pi_map_pi fun _ ↦ μ.measurable_quantile.aemeasurable,
      uniformMeasure_zero_one_eq_restrict, μ.measurePreserving_quantile.map_eq]
  have hae_Ioo : ∀ᵐ u ∂ρ₀, ∀ i : Fin n, u i ∈ Set.Ioo (0 : ℝ) 1 := ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ uniformMeasure 0 1) i).quasiMeasurePreserving.ae
      (by rw [uniformMeasure_zero_one_eq_restrict]; exact ae_restrict_mem measurableSet_Ioo)
  have hQₙ : Measurable (fun (u : Fin n → ℝ) (i : Fin n) ↦ μ.quantile (u i)) :=
    Measurable.of_eval fun i ↦ μ.measurable_quantile.comp (measurable_pi_apply i)
  have hcongr : ((fun (x : Fin n → ℝ) (j : Fin k) ↦ orderStatistic (emb j) x) ∘
      fun (u : Fin n → ℝ) (i : Fin n) ↦ μ.quantile (u i)) =ᵐ[ρ₀]
      Qₖ ∘ fun x i ↦ orderStatistic i x := by
    filter_upwards [hae_Ioo] with u hu; funext j; simp only [Function.comp_apply, Qₖ]
    exact orderStatistic_comp_of_monotoneOn μ.quantile μ.monotoneOn_quantile hu (emb j)
  rw [← hpi_q, Measure.map_map (Measurable.of_eval fun j ↦ measurable_orderStatistic (emb j) :
      Measurable fun (x : Fin n → ℝ) (j : Fin k) ↦ orderStatistic (emb j) x) hQₙ,
    Measure.map_congr hcongr, ← Measure.map_map hQₖ (Measurable.of_eval fun i ↦
      measurable_orderStatistic i : Measurable fun (x : Fin n → ℝ) (i : Fin n) ↦
        orderStatistic i x), ← map_one_sub_exactRecursiveSurvival_pi_uniformMeasure n,
    show (fun u (j : Fin n) ↦ 1 - exactRecursiveSurvival n
      (Function.extend Fin.val u fun _ ↦ 0) (j.val + 1)) = uniformSeqOrderMap n from rfl,
    Measure.map_map hQₖ (measurable_uniformSeqOrderMap n)]
  refine ((hasLaw_map (hQₖ.comp (measurable_uniformSeqOrderMap n)).aemeasurable).fun_comp
    ((hindep.precomp Fin.val_injective).hasLaw_pi fun i : Fin n ↦ hlaw i.val)).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  funext j; simp only [Function.comp_apply, Qₖ, uniformSeqOrderMap, emb]
  exact congrArg (fun x ↦ μ.quantile (1 - x)) (exactRecursiveSurvival_congr fun m hm ↦
    (Fin.val_injective.extend_apply (fun i : Fin n ↦ U i.val ω) (fun _ ↦ 0)
      ⟨m, lt_of_lt_of_le hm (emb j).isLt⟩).symm)
end RecursiveExitLevel
end Papers.arxiv_2605_25295
