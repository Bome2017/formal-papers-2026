module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Tesio, "How much do increasing
   events occur disjointly?", arXiv:2610.32658, https://arxiv.org/abs/2610.32658. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32658.ThresholdCombinatorics

import Mathlib.Probability.Moments.SubGaussian

/-!
# Global Obstruction for Symmetric Threshold Events

This module formalizes the global obstruction example from Section 6 (`sec:examples`,
"A global obstruction", `abkt.tex:2913-3000`, `arXiv:2610.32658`) under standard Lean axioms.
Under the uniform measure `pHalf` ($p = 1/2$) and for any $3/8 < \alpha < 1/2$ with
$k_n = \lfloor \alpha n \rfloor$ and $H_n = H_{n, k_n}$:

1. **Finite-cube Hoeffding concentration**: `bernoulliHomMeasure_sum_true_tail` and
   `prod_bernoulliHomMeasure_union_tail` bound the upper and lower tails of support sizes and
   union support sizes on `Fin n` via Mathlib's sub-Gaussian Hoeffding machinery.
2. **Convergence of the gap to $1$**: `global_obstruction_productGap_tendsto` proves that
   $D(H_n, H_n) \to 1$ as $n \to \infty$.
3. **Exponential decay of lower-bound quantities**: `global_obstruction_influence_exp_decay`,
   `global_obstruction_pi_exp_decay`, and `global_obstruction_rho_exp_decay` prove that
   $\mathcal{I}(H_n, H_n)$, $\|\pi(H_n, H_n)\|_2$, and $\|\rho(H_n, H_n)\|_2$ all decay
   exponentially in $n$.

## Main declarations

- `Papers.«arxiv-2610.32658».pHalf`
- `Papers.«arxiv-2610.32658».bernoulliHomMeasure_sum_true_tail`
- `Papers.«arxiv-2610.32658».prod_bernoulliHomMeasure_union_tail`
- `Papers.«arxiv-2610.32658».rhoL2Norm_le_totalInfProduct_add_piL2Norm`
- `Papers.«arxiv-2610.32658».global_obstruction_productGap_tendsto`
- `Papers.«arxiv-2610.32658».global_obstruction_influence_exp_decay`
- `Papers.«arxiv-2610.32658».global_obstruction_pi_exp_decay`
- `Papers.«arxiv-2610.32658».global_obstruction_rho_exp_decay`

## Source correspondence

- `abkt.tex` (`arXiv:2610.32658`), Section 6
  (`abkt.tex:2913-3000`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_32658

open MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal

/-! ### Uniform parameter and private helpers -/

/-- The uniform Bernoulli probability parameter $p = 1 / 2$ in `[0, 1]`. -/
noncomputable def pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional expansion of `pHalf`. -/
theorem pHalf_def : pHalf = ⟨1 / 2, by norm_num, by norm_num⟩ := by rfl

/-- Real coercion of `pHalf` equals `1 / 2`. -/
@[simp]
theorem coe_pHalf : (pHalf : ℝ) = 1 / 2 := by rfl

section PrivateHelpers

private lemma measurableSet_boolFun {ι : Type*} [Finite ι] (A : Set (ι → Bool)) :
    MeasurableSet A := by
  rw [measurableSpace_pi_bool_eq_top]
  trivial

private lemma measureReal_compl_eq_one_sub {ι : Type*} [Finite ι] (p : unitInterval)
    (A : Set (ι → Bool)) :
    (bernoulliHomMeasure ι p).real Aᶜ = 1 - (bernoulliHomMeasure ι p).real A := by
  have h := measureReal_add_measureReal_compl (μ := bernoulliHomMeasure ι p)
    (measurableSet_boolFun A)
  have huniv : (bernoulliHomMeasure ι p).real Set.univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  linarith

private lemma integrable_comp_eval_hom {ι : Type*} (p : unitInterval) (i : ι) (g : Bool → ℝ) :
    Integrable (fun x : ι → Bool ↦ g (x i)) (bernoulliHomMeasure ι p) := by
  refine Integrable.of_bound
    (((measurable_of_countable g).comp (measurable_pi_apply i)).aestronglyMeasurable)
    (max |g false| |g true|) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  cases x i <;> [exact le_max_left _ _; exact le_max_right _ _]

private lemma integral_comp_eval_hom {ι : Type*} (p : unitInterval) (i : ι) (g : Bool → ℝ) :
    ∫ x, g (x i) ∂(bernoulliHomMeasure ι p) = (1 - (p : ℝ)) * g false + (p : ℝ) * g true := by
  let μ := bernoulliHomMeasure ι p
  let S : Set (ι → Bool) := {x | x i = true}
  have hS : MeasurableSet S := (measurableSet_singleton true).preimage (measurable_pi_apply i)
  have hSc : Sᶜ = {x : ι → Bool | x i = false} := by ext x; cases x i <;> simp [S]
  have hadd := integral_add_compl hS (integrable_comp_eval_hom p i g)
  have ht : ∫ x in S, g (x i) ∂μ = (p : ℝ) * g true := by
    have hc : ∫ x in S, g (x i) ∂μ = ∫ _ in S, g true ∂μ :=
      setIntegral_congr_fun hS fun x hx ↦ by simp only [S, Set.mem_ofPred_eq] at hx; simp [hx]
    rw [hc, setIntegral_const, smul_eq_mul]
    simp [μ, S, bernoulliHomMeasure_def]
  have hf : ∫ x in Sᶜ, g (x i) ∂μ = (1 - (p : ℝ)) * g false := by
    rw [hSc]
    have hc : ∫ x in {x : ι → Bool | x i = false}, g (x i) ∂μ =
        ∫ _ in {x : ι → Bool | x i = false}, g false ∂μ :=
      setIntegral_congr_fun (hSc ▸ hS.compl) fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx; simp [hx]
    rw [hc, setIntegral_const, smul_eq_mul]
    simp [μ, bernoulliHomMeasure_def]
  rw [← hadd, ht, hf, add_comm]

private lemma iIndepFun_prod_coord_pair {ι : Type*} [Finite ι] (p : unitInterval) :
    iIndepFun (fun i (z : (ι → Bool) × (ι → Bool)) ↦ (z.1 i, z.2 i))
      ((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι p)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let μ := bernoulliHomMeasure ι p
  let Φ : (ι → Bool) × (ι → Bool) → (ι → Bool × Bool) := fun z i ↦ (z.1 i, z.2 i)
  have hΦ : Measurable Φ := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hcoord : ∀ i : ι, Measurable (fun z : (ι → Bool) × (ι → Bool) ↦ (z.1 i, z.2 i)) :=
    fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hcoord i).aemeasurable)).mpr ?_
  refine Measure.ext_of_singleton fun w ↦ ?_
  have hpre : Φ ⁻¹' {w} = {fun i ↦ (w i).1} ×ˢ {fun i ↦ (w i).2} := by
    ext ⟨x, y⟩; simp [Φ, funext_iff, Prod.ext_iff, forall_and]
  have hμ_sing : ∀ x : ι → Bool, μ {x} = ∏ i : ι, bernoulliMeasure true false p {x i} := by
    intro x
    rw [show ({x} : Set (ι → Bool)) = Set.univ.pi fun i ↦ {x i} by ext y; simp [funext_iff],
      show μ = Measure.pi fun _ : ι ↦ bernoulliMeasure true false p by
        dsimp only [μ]; rw [bernoulliHomMeasure_def, bernoulliProdMeasure_eq_pi],
      Measure.pi_pi]
  have hw_pi : ({w} : Set (ι → Bool × Bool)) = Set.univ.pi fun i ↦ {w i} := by
    ext u; simp [funext_iff]
  rw [Measure.map_apply hΦ (measurableSet_singleton w), hpre, Measure.prod_prod,
    hμ_sing, hμ_sing, ← Finset.prod_mul_distrib, hw_pi, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpre_i : (fun z : (ι → Bool) × (ι → Bool) ↦ (z.1 i, z.2 i)) ⁻¹' {w i} =
      {x : ι → Bool | x i = (w i).1} ×ˢ {y : ι → Bool | y i = (w i).2} := by
    ext ⟨x, y⟩; simp [Prod.ext_iff]
  have hev : ∀ b : Bool, μ {x : ι → Bool | x i = b} = bernoulliMeasure true false p {b} := by
    intro b
    rw [show ({x : ι → Bool | x i = b} : Set (ι → Bool)) = (fun x ↦ x i) ⁻¹' {b} from rfl,
      ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton b),
      show μ.map (fun x ↦ x i) = bernoulliMeasure true false p by
        dsimp only [μ]; rw [bernoulliHomMeasure_def, map_eval_bernoulliProdMeasure]]
  rw [Measure.map_apply (hcoord i) (measurableSet_singleton (w i)), hpre_i, Measure.prod_prod,
    hev, hev]

private lemma hoeffding_tail_of_mem_Icc_of_integral_eq_zero {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    {a b : ℝ} (h_width : b - a = 1)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b)
    (hc : ∀ i, μ[X i] = 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | (n : ℝ) * δ ≤ ∑ i : Fin n, X i ω} ≤ Real.exp (-2 * δ ^ 2 * (n : ℝ)) ∧
    μ.real {ω | ∑ i : Fin n, X i ω ≤ -(n : ℝ) * δ} ≤ Real.exp (-2 * δ ^ 2 * (n : ℝ)) := by
  have h_subG : ∀ i : Fin n, HasSubgaussianMGF (X i) (1 / 4 : ℝ≥0) μ := fun i ↦ by
    have hmgf := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hm i) (hb i) (hc i)
    have hpar : (‖b - a‖₊ / 2 : ℝ≥0) ^ 2 = (1 / 4 : ℝ≥0) := by
      ext; simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
        h_width, norm_one]; norm_num
    rwa [hpar] at hmgf
  have h_sum : HasSubgaussianMGF (fun ω ↦ ∑ i : Fin n, X i ω) ((n : ℝ≥0) * (1 / 4 : ℝ≥0)) μ := by
    have h := HasSubgaussianMGF.sum_of_iIndepFun h_indep (c := fun _ ↦ (1 / 4 : ℝ≥0))
      (s := Finset.univ) fun i _ ↦ h_subG i
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hexp : -((n : ℝ) * δ) ^ 2 / (2 * (((n : ℝ≥0) * (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ)) =
      -2 * δ ^ 2 * (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · push_cast; field_simp; ring
  have hε : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) hδ
  refine ⟨(h_sum.measure_ge_le hε).trans_eq (congr_arg Real.exp hexp), ?_⟩
  have hlo := (h_sum.neg.measure_ge_le hε).trans_eq (congr_arg Real.exp hexp)
  rwa [show {ω | (n : ℝ) * δ ≤ (-fun ω ↦ ∑ i : Fin n, X i ω) ω} =
      {ω | ∑ i : Fin n, X i ω ≤ -(n : ℝ) * δ} by
    ext ω; simp only [Set.mem_ofPred_eq, Pi.neg_apply]; constructor <;> intro <;> linarith] at hlo

private lemma card_filter_erase_last {m : ℕ} (P : Fin (m + 1) → Prop) [DecidablePred P] :
    ((Finset.univ.erase (Fin.last m)).filter P).card =
      (Finset.univ.filter fun j : Fin m ↦ P j.castSucc).card := by
  rw [Finset.card_filter, Finset.card_filter]
  have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1)))
    (fun j ↦ if P j then (1 : ℕ) else 0) (Finset.mem_univ (Fin.last m))
  have h2 := Fin.sum_univ_castSucc (fun j : Fin (m + 1) ↦ if P j then (1 : ℕ) else 0)
  omega

private lemma relabelEvent_thresholdEvent {n k : ℕ} (e : Equiv.Perm (Fin n)) :
    relabelEvent e (thresholdEvent n k) = thresholdEvent n k := by
  ext x; simp only [mem_relabelEvent, mem_thresholdEvent]
  rw [Fintype.sum_equiv e.symm (fun i ↦ (Equiv.piCongrLeft (fun _ ↦ Bool) e x i).toNat)
    (fun i ↦ (x i).toNat) fun i ↦ by simp [Equiv.piCongrLeft_apply]]

private lemma nat_mul_exp_neg_two_le_exp_neg {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (n : ℝ) * Real.exp (-2 * c * (n : ℝ)) ≤ Real.exp (-c * (n : ℝ)) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (4 / c ^ 2)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn_ge : 4 / c ^ 2 ≤ (n : ℝ) := hN₀.trans (Nat.cast_le.mpr hn)
  have hexp_half : c / 2 * (n : ℝ) ≤ Real.exp (c / 2 * (n : ℝ)) := by
    linarith [Real.add_one_le_exp (c / 2 * (n : ℝ))]
  have hexp_sq : (c / 2 * (n : ℝ)) ^ 2 ≤ Real.exp (c * (n : ℝ)) :=
    (pow_le_pow_left₀ (by positivity) hexp_half 2).trans_eq
      (by rw [sq, ← Real.exp_add]; ring_nf)
  have hmul : 1 ≤ (c / 2) ^ 2 * (n : ℝ) := by
    rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    linarith [(div_le_iff₀ (sq_pos_of_pos hc)).mp hn_ge]
  have h_n_le : (n : ℝ) ≤ (c / 2 * (n : ℝ)) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    (n : ℝ) * Real.exp (-2 * c * (n : ℝ))
        ≤ Real.exp (c * (n : ℝ)) * Real.exp (-2 * c * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (h_n_le.trans hexp_sq) (Real.exp_pos _).le
    _ = Real.exp (-c * (n : ℝ)) := by rw [← Real.exp_add]; ring_nf

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    linarith [mul_nonneg (mul_nonneg two_pos.le ha_nn) hs_nn]

private lemma sqrt_sum_add_sq_le {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    Real.sqrt (∑ i : ι, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i : ι, a i ^ 2) + Real.sqrt (∑ i : ι, b i ^ 2) := by
  have hcs_sqrt : ∑ i : ι, a i * b i ≤
      Real.sqrt (∑ i : ι, a i ^ 2) * Real.sqrt (∑ i : ι, b i ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b)
  have hsum_eq : ∑ i : ι, (a i + b i) ^ 2 =
      ∑ i : ι, a i ^ 2 + 2 * ∑ i : ι, a i * b i + ∑ i : ι, b i ^ 2 := by
    simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [hsum_eq, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  linarith

end PrivateHelpers

/-! ### Finite-cube Hoeffding concentration inequalities -/

section HoeffdingBounds

/-- Finite-cube Hoeffding upper and lower tail inequalities for the number of `true`
coordinates under `bernoulliHomMeasure (Fin n) p`. -/
theorem bernoulliHomMeasure_sum_true_tail {n : ℕ} (p : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    (bernoulliHomMeasure (Fin n) p).real
        {x | (n : ℝ) * ((p : ℝ) + δ) ≤ ∑ i : Fin n, ((x i).toNat : ℝ)} ≤
      Real.exp (-2 * δ ^ 2 * (n : ℝ)) ∧
    (bernoulliHomMeasure (Fin n) p).real
        {x | ∑ i : Fin n, ((x i).toNat : ℝ) ≤ (n : ℝ) * ((p : ℝ) - δ)} ≤
      Real.exp (-2 * δ ^ 2 * (n : ℝ)) := by
  let μ := bernoulliHomMeasure (Fin n) p
  let X : Fin n → (Fin n → Bool) → ℝ := fun i x ↦ ((x i).toNat : ℝ) - (p : ℝ)
  have h_indep : iIndepFun X μ := by
    have hev := iIndepFun_eval_bernoulliProdMeasure (fun _ : Fin n ↦ p)
    rw [← bernoulliHomMeasure_def] at hev
    exact hev.comp (fun _ (b : Bool) ↦ (b.toNat : ℝ) - (p : ℝ))
      (fun _ ↦ measurable_of_countable _)
  have htail := hoeffding_tail_of_mem_Icc_of_integral_eq_zero h_indep
    (fun i ↦ ((measurable_of_countable fun b : Bool ↦ (b.toNat : ℝ) - (p : ℝ)).comp
      (measurable_pi_apply i)).aemeasurable)
    (a := -(p : ℝ)) (b := 1 - (p : ℝ)) (by ring)
    (fun i ↦ Filter.Eventually.of_forall fun x ↦ by cases hxi : x i <;> simp [X, hxi])
    (fun i ↦ by
      dsimp only [μ, X]
      rw [integral_comp_eval_hom p i (fun b : Bool ↦ (b.toNat : ℝ) - (p : ℝ))]
      simp only [Bool.toNat_false, CharP.cast_eq_zero, Bool.toNat_true, Nat.cast_one]; ring)
    hδ
  have hsum_id : ∀ x : Fin n → Bool,
      ∑ i : Fin n, X i x = (∑ i : Fin n, ((x i).toNat : ℝ)) - (n : ℝ) * (p : ℝ) := fun x ↦ by
    simp [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hset1 : {x : Fin n → Bool | (n : ℝ) * ((p : ℝ) + δ) ≤ ∑ i : Fin n, ((x i).toNat : ℝ)} =
      {x : Fin n → Bool | (n : ℝ) * δ ≤ ∑ i : Fin n, X i x} := by
    ext x; simp only [Set.mem_ofPred_eq, hsum_id]; constructor <;> intro <;> linarith
  have hset2 : {x : Fin n → Bool | ∑ i : Fin n, ((x i).toNat : ℝ) ≤ (n : ℝ) * ((p : ℝ) - δ)} =
      {x : Fin n → Bool | ∑ i : Fin n, X i x ≤ -(n : ℝ) * δ} := by
    ext x; simp only [Set.mem_ofPred_eq, hsum_id]; constructor <;> intro <;> linarith
  rw [hset1, hset2]
  exact htail

/-- Finite-cube Hoeffding upper and lower tail inequalities for the union support cardinality
under `ν_{1/2} = bernoulliHomMeasure (Fin n) pHalf ⊗ bernoulliHomMeasure (Fin n) pHalf`. -/
theorem prod_bernoulliHomMeasure_union_tail {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    ((bernoulliHomMeasure (Fin n) pHalf).prod (bernoulliHomMeasure (Fin n) pHalf)).real
        {z | (n : ℝ) * (3 / 4 + δ) ≤
          ∑ i : Fin n, if z.1 i = true ∨ z.2 i = true then (1 : ℝ) else 0} ≤
      Real.exp (-2 * δ ^ 2 * (n : ℝ)) ∧
    ((bernoulliHomMeasure (Fin n) pHalf).prod (bernoulliHomMeasure (Fin n) pHalf)).real
        {z | (∑ i : Fin n, if z.1 i = true ∨ z.2 i = true then (1 : ℝ) else 0) ≤
          (n : ℝ) * (3 / 4 - δ)} ≤
      Real.exp (-2 * δ ^ 2 * (n : ℝ)) := by
  let μ := bernoulliHomMeasure (Fin n) pHalf
  let ν := μ.prod μ
  let Y : Fin n → ((Fin n → Bool) × (Fin n → Bool)) → ℝ :=
    fun i z ↦ (if z.1 i = true ∨ z.2 i = true then (1 : ℝ) else 0) - 3 / 4
  have h_indep : iIndepFun Y ν :=
    (iIndepFun_prod_coord_pair pHalf).comp
      (fun _ (b : Bool × Bool) ↦ (if b.1 = true ∨ b.2 = true then (1 : ℝ) else 0) - 3 / 4)
      (fun _ ↦ measurable_of_countable _)
  have hm : ∀ i : Fin n, AEMeasurable (Y i) ν := fun i ↦ by
    change AEMeasurable
      ((fun b : Bool × Bool ↦ (if b.1 = true ∨ b.2 = true then (1 : ℝ) else 0) - 3 / 4) ∘
        fun z : (Fin n → Bool) × (Fin n → Bool) ↦ (z.1 i, z.2 i)) ν
    exact ((measurable_of_countable _).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))).aemeasurable
  have hc : ∀ i : Fin n, ν[Y i] = 0 := fun i ↦ by
    let S : Set ((Fin n → Bool) × (Fin n → Bool)) :=
      {x : Fin n → Bool | x i = false} ×ˢ {y : Fin n → Bool | y i = false}
    have hS : MeasurableSet S :=
      ((measurableSet_singleton false).preimage (measurable_pi_apply i)).prod
        ((measurableSet_singleton false).preimage (measurable_pi_apply i))
    have hY_eq : Y i = fun z ↦ (1 / 4 : ℝ) - S.indicator (fun _ ↦ (1 : ℝ)) z := by
      ext z
      simp only [Y, S, Set.indicator_apply, Set.mem_prod, Set.mem_ofPred_eq]
      cases h1 : z.1 i <;> cases h2 : z.2 i <;> norm_num
    rw [hY_eq]; dsimp only
    rw [integral_sub (integrable_const _) (Integrable.indicator (integrable_const _) hS),
      integral_const, smul_eq_mul, probReal_univ, one_mul, integral_indicator hS,
      setIntegral_const, smul_eq_mul, mul_one,
      show ν.real S = μ.real {x : Fin n → Bool | x i = false} *
          μ.real {y : Fin n → Bool | y i = false} from measureReal_prod_prod _ _]
    simp only [μ, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_false, coe_pHalf]
    norm_num
  have htail := hoeffding_tail_of_mem_Icc_of_integral_eq_zero h_indep hm
    (a := -(3 / 4 : ℝ)) (b := 1 / 4) (by norm_num)
    (fun i ↦ Filter.Eventually.of_forall fun z ↦ by
      simp only [Y, Set.mem_Icc]; split_ifs <;> constructor <;> norm_num)
    hc hδ
  have hsum_id : ∀ z : (Fin n → Bool) × (Fin n → Bool), ∑ i : Fin n, Y i z =
      (∑ i : Fin n, if z.1 i = true ∨ z.2 i = true then (1 : ℝ) else 0) - (n : ℝ) * (3 / 4) :=
    fun z ↦ by
      simp [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
  have hset1 : {z : (Fin n → Bool) × (Fin n → Bool) | (n : ℝ) * (3 / 4 + δ) ≤
        ∑ i : Fin n, if z.1 i = true ∨ z.2 i = true then (1 : ℝ) else 0} =
      {z : (Fin n → Bool) × (Fin n → Bool) | (n : ℝ) * δ ≤ ∑ i : Fin n, Y i z} := by
    ext z; simp only [Set.mem_ofPred_eq, hsum_id]; constructor <;> intro <;> linarith
  have hset2 : {z : (Fin n → Bool) × (Fin n → Bool) |
        (∑ i : Fin n, if z.1 i = true ∨ z.2 i = true then (1 : ℝ) else 0) ≤
          (n : ℝ) * (3 / 4 - δ)} =
      {z : (Fin n → Bool) × (Fin n → Bool) | ∑ i : Fin n, Y i z ≤ -(n : ℝ) * δ} := by
    ext z; simp only [Set.mem_ofPred_eq, hsum_id]; constructor <;> intro <;> linarith
  rw [hset1, hset2]
  exact htail

end HoeffdingBounds

/-! ### Global obstruction theorems -/

section GlobalObstruction

/-- Triangle inequality $\lVert \rho(A, B) \rVert_2 \le \mathcal{I}(A, B) +
\lVert \pi(A, B) \rVert_2$ on any finite Boolean cube. -/
theorem rhoL2Norm_le_totalInfProduct_add_piL2Norm {ι : Type*} [Fintype ι]
    (p : unitInterval) (A B : Set (ι → Bool)) :
    rhoL2Norm p A B ≤ totalInfProduct p A B + piL2Norm p A B := by
  let a : ι → ℝ := fun i ↦ coordInf p A i * coordInf p B i
  let b : ι → ℝ := fun i ↦ symmDisjointPivotProb p A B i
  have hrho : rhoL2Norm p A B = Real.sqrt (∑ i : ι, (a i + b i) ^ 2) := by
    rw [rhoL2Norm_def]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [rhoCoord_def]
  have ha_le : Real.sqrt (∑ i : ι, a i ^ 2) ≤ totalInfProduct p A B := by
    have hsq := sum_sq_le_sq_sum_of_nonneg (Finset.univ : Finset ι) (f := a)
      fun i _ ↦ mul_nonneg (coordInf_nonneg p A i) (coordInf_nonneg p B i)
    rw [(totalInfProduct_def p A B).symm] at hsq
    exact Real.sqrt_le_iff.mpr ⟨totalInfProduct_nonneg p A B, hsq⟩
  calc
    rhoL2Norm p A B = Real.sqrt (∑ i : ι, (a i + b i) ^ 2) := hrho
    _ ≤ Real.sqrt (∑ i : ι, a i ^ 2) + Real.sqrt (∑ i : ι, b i ^ 2) := sqrt_sum_add_sq_le a b
    _ = Real.sqrt (∑ i : ι, a i ^ 2) + piL2Norm p A B := by rw [piL2Norm_def]
    _ ≤ totalInfProduct p A B + piL2Norm p A B := by gcongr

/-- For any $3/8 < \alpha < 1/2$ and $H_n = H_{n, \lfloor \alpha n \rfloor}$ under the uniform
measure $p = 1/2$, the product-space BK gap $D(H_n, H_n)$ converges to $1$ as $n \to \infty$. -/
theorem global_obstruction_productGap_tendsto {α : ℝ} (hα_lo : 3 / 8 < α) (hα_hi : α < 1 / 2) :
    Filter.Tendsto
      (fun n : ℕ ↦
        productGap pHalf (thresholdEvent n ⌊α * (n : ℝ)⌋₊) (thresholdEvent n ⌊α * (n : ℝ)⌋₊))
      Filter.atTop (nhds 1) := by
  have hα_pos : 0 < α := by linarith
  have hδ1 : 0 < 1 / 2 - α := sub_pos.mpr hα_hi
  have hδ2 : 0 < (2 * α - 3 / 4) / 2 := by linarith
  have hcompl_le : ∀ n : ℕ,
      (bernoulliHomMeasure (Fin n) pHalf).real (thresholdEvent n ⌊α * (n : ℝ)⌋₊)ᶜ ≤
        Real.exp (-2 * (1 / 2 - α) ^ 2 * (n : ℝ)) := fun n ↦ by
    refine (measureReal_mono ?_).trans (bernoulliHomMeasure_sum_true_tail pHalf hδ1.le).2
    intro x hx
    simp only [Set.mem_compl_iff, mem_thresholdEvent, not_le] at hx
    simp only [Set.mem_ofPred_eq, coe_pHalf]
    have hfloor : (⌊α * (n : ℝ)⌋₊ : ℝ) ≤ α * (n : ℝ) :=
      Nat.floor_le (mul_nonneg hα_pos.le (Nat.cast_nonneg n))
    have hlt : (∑ i : Fin n, ((x i).toNat : ℝ)) < (⌊α * (n : ℝ)⌋₊ : ℝ) := by exact_mod_cast hx
    linarith
  have hcompl_tendsto : Filter.Tendsto
      (fun n : ℕ ↦
        (bernoulliHomMeasure (Fin n) pHalf).real (thresholdEvent n ⌊α * (n : ℝ)⌋₊)ᶜ)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) hcompl_le ?_
    have hc : 0 < 2 * (1 / 2 - α) ^ 2 := by positivity
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)
    exact ht.congr fun n ↦ by dsimp only [Function.comp_apply]; ring_nf
  have hprob_tendsto : Filter.Tendsto
      (fun n : ℕ ↦
        (bernoulliHomMeasure (Fin n) pHalf).real (thresholdEvent n ⌊α * (n : ℝ)⌋₊))
      Filter.atTop (nhds 1) := by
    have h1 : (fun n : ℕ ↦
        (bernoulliHomMeasure (Fin n) pHalf).real (thresholdEvent n ⌊α * (n : ℝ)⌋₊)) =
        fun n ↦ 1 - (bernoulliHomMeasure (Fin n) pHalf).real
          (thresholdEvent n ⌊α * (n : ℝ)⌋₊)ᶜ := by
      ext n; linarith [measureReal_compl_eq_one_sub pHalf (thresholdEvent n ⌊α * (n : ℝ)⌋₊)]
    rw [h1]
    simpa using tendsto_const_nhds.sub hcompl_tendsto
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 / ((2 * α - 3 / 4) / 2))
  have hdisj_le : ∀ n ≥ N₀,
      ((bernoulliHomMeasure (Fin n) pHalf).prod (bernoulliHomMeasure (Fin n) pHalf)).real
          (disjointTestimony (thresholdEvent n ⌊α * (n : ℝ)⌋₊)
            (thresholdEvent n ⌊α * (n : ℝ)⌋₊)) ≤
        Real.exp (-2 * ((2 * α - 3 / 4) / 2) ^ 2 * (n : ℝ)) := fun n hn ↦ by
    refine (measureReal_mono ?_).trans (prod_bernoulliHomMeasure_union_tail hδ2.le).1
    rintro ⟨x, y⟩ hxy
    rw [mem_disjointTestimony_thresholdEvent] at hxy
    have hcard_eq :
        ((Finset.univ.filter fun i : Fin n ↦ x i = true ∨ y i = true).card : ℝ) =
          ∑ i : Fin n, if x i = true ∨ y i = true then (1 : ℝ) else 0 := by
      rw [Finset.card_filter]; push_cast; rfl
    have h2k : (n : ℝ) * (3 / 4 + (2 * α - 3 / 4) / 2) ≤
        ((2 * ⌊α * (n : ℝ)⌋₊ : ℕ) : ℝ) := by
      have hlt := Nat.lt_floor_add_one (α * (n : ℝ))
      have hN₀_le : 2 ≤ (2 * α - 3 / 4) / 2 * (n : ℝ) :=
        ((div_le_iff₀ hδ2).mp (hN₀.trans (Nat.cast_le.mpr hn))).trans_eq (mul_comm _ _)
      push_cast; linarith
    have hcard_le : ((2 * ⌊α * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤
        ∑ i : Fin n, if x i = true ∨ y i = true then (1 : ℝ) else 0 := by
      rw [← hcard_eq]; exact_mod_cast hxy.2.2
    exact h2k.trans hcard_le
  have hdisj_tendsto : Filter.Tendsto
      (fun n : ℕ ↦
        ((bernoulliHomMeasure (Fin n) pHalf).prod (bernoulliHomMeasure (Fin n) pHalf)).real
          (disjointTestimony (thresholdEvent n ⌊α * (n : ℝ)⌋₊)
            (thresholdEvent n ⌊α * (n : ℝ)⌋₊)))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Filter.eventually_atTop.mpr ⟨N₀, hdisj_le⟩) ?_
    have hc : 0 < 2 * ((2 * α - 3 / 4) / 2) ^ 2 := by positivity
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)
    exact ht.congr fun n ↦ by dsimp only [Function.comp_apply]; ring_nf
  rw [show (fun n : ℕ ↦
      productGap pHalf (thresholdEvent n ⌊α * (n : ℝ)⌋₊) (thresholdEvent n ⌊α * (n : ℝ)⌋₊)) =
      fun n ↦
        (bernoulliHomMeasure (Fin n) pHalf).real (thresholdEvent n ⌊α * (n : ℝ)⌋₊) *
          (bernoulliHomMeasure (Fin n) pHalf).real (thresholdEvent n ⌊α * (n : ℝ)⌋₊) -
        ((bernoulliHomMeasure (Fin n) pHalf).prod (bernoulliHomMeasure (Fin n) pHalf)).real
          (disjointTestimony (thresholdEvent n ⌊α * (n : ℝ)⌋₊)
            (thresholdEvent n ⌊α * (n : ℝ)⌋₊)) from funext fun n ↦ productGap_def _ _ _]
  simpa using (hprob_tendsto.mul hprob_tendsto).sub hdisj_tendsto

/-- Exponential decay of the total influence product $\mathcal{I}(H_n, H_n)$ for
$3/8 < \alpha < 1/2$ and $H_n = H_{n, \lfloor \alpha n \rfloor}$ under $p = 1/2$. -/
theorem global_obstruction_influence_exp_decay {α : ℝ} (hα_lo : 3 / 8 < α) (hα_hi : α < 1 / 2) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      totalInfProduct pHalf (thresholdEvent n ⌊α * (n : ℝ)⌋₊)
        (thresholdEvent n ⌊α * (n : ℝ)⌋₊) ≤ Real.exp (-c * (n : ℝ)) := by
  have hα_pos : 0 < α := by linarith
  let δ1 : ℝ := (1 / 2 - α) / 2
  have hδ1 : 0 < δ1 := by dsimp only [δ1]; linarith
  let c : ℝ := δ1 ^ 2
  have hc : 0 < c := sq_pos_of_pos hδ1
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (1 / α)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (α / δ1)
  obtain ⟨N₃, hN₃⟩ := nat_mul_exp_neg_two_le_exp_neg hc
  refine ⟨c, hc, max (max N₁ (N₂ + 1)) (max 2 N₃), fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : N₂ + 1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_two : 2 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn3 : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hm_ge1 : 1 ≤ m := by omega
  have hm_geN2 : N₂ ≤ m := by omega
  set k := ⌊α * ((m + 1 : ℕ) : ℝ)⌋₊
  have hk_ge1 : 1 ≤ k := by
    rw [Nat.one_le_floor_iff]
    exact ((div_le_iff₀ hα_pos).mp (hN₁.trans (Nat.cast_le.mpr hn1))).trans_eq (mul_comm _ _)
  have hcoord_le : ∀ i : Fin (m + 1),
      coordInf pHalf (thresholdEvent (m + 1) k) i ≤ Real.exp (-c * ((m + 1 : ℕ) : ℝ)) := by
    intro i
    have hrelabel : coordInf pHalf (thresholdEvent (m + 1) k) i =
        coordInf pHalf (thresholdEvent (m + 1) k) (Fin.last m) := by
      have hi : Equiv.swap i (Fin.last m) i = Fin.last m := Equiv.swap_apply_left _ _
      rw [← hi, ← coordInf_relabelEvent, relabelEvent_thresholdEvent]
    rw [hrelabel, coordInf_def]
    let B : Set (Fin m → Bool) :=
      {x' | (Finset.univ.filter fun j : Fin m ↦ x' j = true).card = k - 1}
    have hsec : ∀ b : Bool,
        lastSection (sensitiveSet (thresholdEvent (m + 1) k) (Fin.last m)) b = B := fun b ↦ by
      ext x'
      rw [mem_lastSection, mem_sensitiveSet_thresholdEvent hk_ge1, card_filter_erase_last]
      simp only [Fin.snoc_castSucc, B, Set.mem_ofPred_eq]
    rw [bernoulliHomMeasure_real_eq_lastSection pHalf
      (sensitiveSet (thresholdEvent (m + 1) k) (Fin.last m)), hsec false, hsec true,
      show (1 - (pHalf : ℝ)) * (bernoulliHomMeasure (Fin m) pHalf).real B +
          (pHalf : ℝ) * (bernoulliHomMeasure (Fin m) pHalf).real B =
        (bernoulliHomMeasure (Fin m) pHalf).real B by ring]
    have hB_sub : B ⊆ {x' : Fin m → Bool |
        ∑ j : Fin m, ((x' j).toNat : ℝ) ≤ (m : ℝ) * ((pHalf : ℝ) - δ1)} := by
      intro x' hx'
      simp only [B, Set.mem_ofPred_eq] at hx'
      change ∑ j : Fin m, ((x' j).toNat : ℝ) ≤ (m : ℝ) * ((pHalf : ℝ) - δ1)
      have hcard_eq : (∑ j : Fin m, ((x' j).toNat : ℝ)) =
          ((Finset.univ.filter fun j : Fin m ↦ x' j = true).card : ℝ) := by
        rw [Finset.card_filter]; push_cast
        exact Finset.sum_congr rfl fun j _ ↦ by cases x' j <;> simp
      rw [hcard_eq, hx', coe_pHalf]
      have hfloor : (k : ℝ) ≤ α * ((m + 1 : ℕ) : ℝ) :=
        Nat.floor_le (mul_nonneg hα_pos.le (Nat.cast_nonneg _))
      have hm_le : α ≤ δ1 * (m : ℝ) :=
        ((div_le_iff₀ hδ1).mp (hN₂.trans (Nat.cast_le.mpr hm_geN2))).trans_eq (mul_comm _ _)
      have hk_cast : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      push_cast at hfloor ⊢; dsimp only [δ1] at hm_le ⊢; linarith
    refine (measureReal_mono hB_sub).trans
      ((bernoulliHomMeasure_sum_true_tail (n := m) pHalf hδ1.le).2.trans ?_)
    rw [Real.exp_le_exp]
    have hm2 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
      push_cast; linarith
    dsimp only [c]; nlinarith [sq_nonneg δ1]
  have hsum_le : totalInfProduct pHalf (thresholdEvent (m + 1) k) (thresholdEvent (m + 1) k) ≤
      ((m + 1 : ℕ) : ℝ) * Real.exp (-2 * c * ((m + 1 : ℕ) : ℝ)) := by
    rw [totalInfProduct_def]
    calc
      ∑ i : Fin (m + 1),
          coordInf pHalf (thresholdEvent (m + 1) k) i *
          coordInf pHalf (thresholdEvent (m + 1) k) i
          ≤ ∑ _i : Fin (m + 1), Real.exp (-c * ((m + 1 : ℕ) : ℝ)) *
              Real.exp (-c * ((m + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦
          mul_self_le_mul_self (coordInf_nonneg _ _ _) (hcoord_le i)
      _ = ((m + 1 : ℕ) : ℝ) * Real.exp (-2 * c * ((m + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Real.exp_add]
        congr 2; ring
  exact hsum_le.trans (hN₃ (m + 1) hn3)

/-- Exponential decay of $\|\pi(H_n, H_n)\|_2$ for $3/8 < \alpha < 1/2$ and
$H_n = H_{n, \lfloor \alpha n \rfloor}$ under $p = 1/2$. -/
theorem global_obstruction_pi_exp_decay {α : ℝ} (hα_lo : 3 / 8 < α) (hα_hi : α < 1 / 2) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      piL2Norm pHalf (thresholdEvent n ⌊α * (n : ℝ)⌋₊)
        (thresholdEvent n ⌊α * (n : ℝ)⌋₊) ≤ Real.exp (-c * (n : ℝ)) := by
  have hα_pos : 0 < α := by linarith
  let δ2 : ℝ := (2 * α - 3 / 4) / 2
  have hδ2 : 0 < δ2 := by dsimp only [δ2]; linarith
  let c : ℝ := δ2 ^ 2 / 2
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (1 / α)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (3 / δ2)
  obtain ⟨N₃, hN₃⟩ := nat_mul_exp_neg_two_le_exp_neg hc
  refine ⟨c, hc, max (max N₁ (N₂ + 1)) (max 2 N₃), fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : N₂ + 1 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_two : 2 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn3 : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hm_ge1 : 1 ≤ m := by omega
  have hm_geN2 : N₂ ≤ m := by omega
  set k := ⌊α * ((m + 1 : ℕ) : ℝ)⌋₊
  have hk_ge1 : 1 ≤ k := by
    rw [Nat.one_le_floor_iff]
    exact ((div_le_iff₀ hα_pos).mp (hN₁.trans (Nat.cast_le.mpr hn1))).trans_eq (mul_comm _ _)
  have hpi_le : ∀ i : Fin (m + 1),
      symmDisjointPivotProb pHalf (thresholdEvent (m + 1) k) (thresholdEvent (m + 1) k) i ≤
        Real.exp (-2 * c * ((m + 1 : ℕ) : ℝ)) := by
    intro i
    have hrelabel : symmDisjointPivotProb pHalf (thresholdEvent (m + 1) k)
          (thresholdEvent (m + 1) k) i =
        symmDisjointPivotProb pHalf (thresholdEvent (m + 1) k)
          (thresholdEvent (m + 1) k) (Fin.last m) := by
      have hi : Equiv.swap i (Fin.last m) i = Fin.last m := Equiv.swap_apply_left _ _
      rw [← hi, ← symmDisjointPivotProb_relabelEvent, relabelEvent_thresholdEvent]
    rw [hrelabel, symmDisjointPivotProb_def]
    let E : Set ((Fin m → Bool) × (Fin m → Bool)) :=
      {z | k ≤ (Finset.univ.filter fun j : Fin m ↦ z.1 j = true).card ∧
        k ≤ (Finset.univ.filter fun j : Fin m ↦ z.2 j = true).card ∧
        (Finset.univ.filter fun j : Fin m ↦ z.1 j = true ∨ z.2 j = true).card = 2 * k - 1}
    have hsec : ∀ b₁ b₂ : Bool,
        prodLastSection
          (symmDisjointPivot (thresholdEvent (m + 1) k) (thresholdEvent (m + 1) k) (Fin.last m))
          b₁ b₂ = E := fun b₁ b₂ ↦ by
      ext ⟨x', y'⟩
      rw [mem_prodLastSection, mem_symmDisjointPivot_thresholdEvent hk_ge1]
      dsimp only
      rw [card_filter_erase_last, card_filter_erase_last, card_filter_erase_last]
      simp only [Fin.snoc_castSucc, E, Set.mem_ofPred_eq]
    rw [prod_bernoulliHomMeasure_real_eq_prodLastSection, hsec false false, hsec true false,
      hsec false true, hsec true true]
    let νm := (bernoulliHomMeasure (Fin m) pHalf).prod (bernoulliHomMeasure (Fin m) pHalf)
    rw [show (1 - (pHalf : ℝ)) ^ 2 * νm.real E + (pHalf : ℝ) * (1 - (pHalf : ℝ)) * νm.real E +
        (pHalf : ℝ) * (1 - (pHalf : ℝ)) * νm.real E + (pHalf : ℝ) ^ 2 * νm.real E = νm.real E
      by ring]
    have hE_sub : E ⊆ {z : (Fin m → Bool) × (Fin m → Bool) | (m : ℝ) * (3 / 4 + δ2) ≤
        ∑ j : Fin m, if z.1 j = true ∨ z.2 j = true then (1 : ℝ) else 0} := by
      rintro ⟨x', y'⟩ ⟨_, _, hU⟩
      change (m : ℝ) * (3 / 4 + δ2) ≤
        ∑ j : Fin m, if x' j = true ∨ y' j = true then (1 : ℝ) else 0
      have hcard_eq :
          ((Finset.univ.filter fun j : Fin m ↦ x' j = true ∨ y' j = true).card : ℝ) =
            ∑ j : Fin m, if x' j = true ∨ y' j = true then (1 : ℝ) else 0 := by
        rw [Finset.card_filter]; push_cast; rfl
      rw [← hcard_eq, hU]
      have hlt : α * ((m + 1 : ℕ) : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm_le : 3 ≤ δ2 * (m : ℝ) :=
        ((div_le_iff₀ hδ2).mp (hN₂.trans (Nat.cast_le.mpr hm_geN2))).trans_eq (mul_comm _ _)
      have hk_cast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
        have hk2 : 1 ≤ 2 * k := by omega
        rw [Nat.cast_sub hk2]; push_cast; rfl
      rw [hk_cast]; push_cast at hlt ⊢; dsimp only [δ2] at hm_le ⊢; linarith
    refine (measureReal_mono hE_sub).trans
      ((prod_bernoulliHomMeasure_union_tail (n := m) hδ2.le).1.trans ?_)
    rw [Real.exp_le_exp]
    have hm2 : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
      push_cast; linarith
    have hc_eq : -2 * c = -(δ2 ^ 2) := by dsimp only [c]; ring
    rw [hc_eq]; nlinarith [sq_nonneg δ2]
  have hnorm_le : piL2Norm pHalf (thresholdEvent (m + 1) k) (thresholdEvent (m + 1) k) ≤
      Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.exp (-2 * c * ((m + 1 : ℕ) : ℝ)) := by
    rw [piL2Norm_def]
    calc
      Real.sqrt (∑ i : Fin (m + 1),
          symmDisjointPivotProb pHalf (thresholdEvent (m + 1) k)
            (thresholdEvent (m + 1) k) i ^ 2)
          ≤ Real.sqrt (∑ _i : Fin (m + 1), (Real.exp (-2 * c * ((m + 1 : ℕ) : ℝ))) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (symmDisjointPivotProb_nonneg _ _ _ _) (hpi_le i) 2)
      _ = Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.exp (-2 * c * ((m + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  have hsqrt_le : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
    nlinarith
  calc
    piL2Norm pHalf (thresholdEvent (m + 1) k) (thresholdEvent (m + 1) k)
        ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.exp (-2 * c * ((m + 1 : ℕ) : ℝ)) := hnorm_le
    _ ≤ ((m + 1 : ℕ) : ℝ) * Real.exp (-2 * c * ((m + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos _).le
    _ ≤ Real.exp (-c * ((m + 1 : ℕ) : ℝ)) := hN₃ (m + 1) hn3

/-- Exponential decay of $\|\rho(H_n, H_n)\|_2$ for $3/8 < \alpha < 1/2$ and
$H_n = H_{n, \lfloor \alpha n \rfloor}$ under $p = 1/2$. -/
theorem global_obstruction_rho_exp_decay {α : ℝ} (hα_lo : 3 / 8 < α) (hα_hi : α < 1 / 2) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      rhoL2Norm pHalf (thresholdEvent n ⌊α * (n : ℝ)⌋₊)
        (thresholdEvent n ⌊α * (n : ℝ)⌋₊) ≤ 2 * Real.exp (-c * (n : ℝ)) := by
  obtain ⟨c₁, hc₁, N₁, hI⟩ := global_obstruction_influence_exp_decay hα_lo hα_hi
  obtain ⟨c₂, hc₂, N₂, hπ⟩ := global_obstruction_pi_exp_decay hα_lo hα_hi
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max N₁ N₂, fun n hn ↦ ?_⟩
  have hI_n : totalInfProduct pHalf (thresholdEvent n ⌊α * (n : ℝ)⌋₊)
      (thresholdEvent n ⌊α * (n : ℝ)⌋₊) ≤ Real.exp (-min c₁ c₂ * (n : ℝ)) :=
    (hI n (le_trans (le_max_left _ _) hn)).trans
      (Real.exp_le_exp.mpr (by nlinarith [min_le_left c₁ c₂, Nat.cast_nonneg (α := ℝ) n]))
  have hπ_n : piL2Norm pHalf (thresholdEvent n ⌊α * (n : ℝ)⌋₊)
      (thresholdEvent n ⌊α * (n : ℝ)⌋₊) ≤ Real.exp (-min c₁ c₂ * (n : ℝ)) :=
    (hπ n (le_trans (le_max_right _ _) hn)).trans
      (Real.exp_le_exp.mpr (by nlinarith [min_le_right c₁ c₂, Nat.cast_nonneg (α := ℝ) n]))
  calc
    rhoL2Norm pHalf (thresholdEvent n ⌊α * (n : ℝ)⌋₊) (thresholdEvent n ⌊α * (n : ℝ)⌋₊)
        ≤ totalInfProduct pHalf (thresholdEvent n ⌊α * (n : ℝ)⌋₊)
            (thresholdEvent n ⌊α * (n : ℝ)⌋₊) +
          piL2Norm pHalf (thresholdEvent n ⌊α * (n : ℝ)⌋₊) (thresholdEvent n ⌊α * (n : ℝ)⌋₊) :=
      rhoL2Norm_le_totalInfProduct_add_piL2Norm pHalf _ _
    _ ≤ Real.exp (-min c₁ c₂ * (n : ℝ)) + Real.exp (-min c₁ c₂ * (n : ℝ)) :=
      add_le_add hI_n hπ_n
    _ = 2 * Real.exp (-min c₁ c₂ * (n : ℝ)) := by ring

end GlobalObstruction

end Papers.arxiv_2610_32658
