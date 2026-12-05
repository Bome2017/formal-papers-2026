module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "TV between Bernoulli
   products, up to constants", arXiv:2609.19222, https://arxiv.org/abs/2609.19222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19222.Defs
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction

/-!
# Upper Bound on Total Variation Between Bernoulli Products

This module formalizes Section 2 of Gleb Smirnov's paper
*TV between Bernoulli products, up to constants* (`arXiv:2609.19222`):
1. The doubling inequality $d_{\mathrm{TV}}(P, Q) \le d_{\mathrm{TV}}(P \otimes Q, Q \otimes P)
   \le 2\, d_{\mathrm{TV}}(P, Q)$ (`doubling_bounds`).
2. Le Cam's Hellinger affinity bound $d_{\mathrm{TV}}(\mu, \nu) \le
   \sqrt{1 - \mathrm{BC}(\mu, \nu)^2}$ (`lecam_hellinger_bound`).
3. The coordinatewise CNOT/XOR coupling bijection $(x, y) \mapsto (x, x \oplus y)$
   (`cnotMeasurableEquiv`, `probTvDist_prod_bernoulliProd_eq_map_cnot`).
4. The exact joint law factorization of $(X, X \oplus Y)$ and $(X', X' \oplus Y')$ and the
   conditional mirror-pair expectation identity $\widehat{d} = \mathbb{E}[d_{\mathrm{TV}}(R_D^+,
   R_D^-)]$ (`map_cnot_real_singleton_left`, `map_cnot_real_singleton_right`,
   `probTvDist_prod_bernoulliProd_eq_integral_condMirror`).
5. The Bhattacharyya upper envelope $\Delta_d \le \min\{1, \sqrt{G(d)}\}$
   (`hellingerAffinity_condMirror_eq`, `probTvDist_condMirror_le_condUpperEnvelope`,
   `one_sub_prod_one_sub_le_min_one_sum`, `condUpperEnvelope_le_min_one_sqrt`).
6. The complete upper bound chain $d_{\mathrm{TV}}(\mathrm{Ber}(p), \mathrm{Ber}(q)) \le
   \mathbb{E}[\min\{1, \sqrt{G(D)}\}]$ (`probTvDist_bernoulliProd_le`).

## Source correspondence

* `main.tex` (`arXiv:2609.19222`, Section 2, lines 245–477):
  Lemma 2, Lemma 3, `\label{upper_chain}`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped unitInterval BigOperators

namespace Papers.arxiv_2609_19222

/-! ### Doubling inequality and Le Cam's Hellinger bound -/

section DoublingAndLeCam

private lemma probTvDist_prod_left_le {E : Type*} [MeasurableSpace E]
    (P Q R : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] :
    probTvDist (P.prod R) (Q.prod R) ≤ probTvDist P Q := by
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB]
    have hPR : (P.prod R).real B = ∫ y, P.real ((fun x ↦ (x, y)) ⁻¹' B) ∂R := by
      rw [measureReal_def, Measure.prod_apply_symm hB, integral_eq_lintegral_of_nonneg_ae]
      · simp [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
      · exact ae_of_all _ fun _ ↦ measureReal_nonneg
      · exact (measurable_measure_prodMk_right hB).ennreal_toReal.aestronglyMeasurable
    have hQR : (Q.prod R).real B = ∫ y, Q.real ((fun x ↦ (x, y)) ⁻¹' B) ∂R := by
      rw [measureReal_def, Measure.prod_apply_symm hB, integral_eq_lintegral_of_nonneg_ae]
      · simp [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top Q _)]
      · exact ae_of_all _ fun _ ↦ measureReal_nonneg
      · exact (measurable_measure_prodMk_right hB).ennreal_toReal.aestronglyMeasurable
    have hIntP : Integrable (fun y ↦ P.real ((fun x ↦ (x, y)) ⁻¹' B)) R :=
      Integrable.of_bound (measurable_measure_prodMk_right hB).ennreal_toReal.aestronglyMeasurable
        1 (ae_of_all _ fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq (by simp))
    have hIntQ : Integrable (fun y ↦ Q.real ((fun x ↦ (x, y)) ⁻¹' B)) R :=
      Integrable.of_bound (measurable_measure_prodMk_right hB).ennreal_toReal.aestronglyMeasurable
        1 (ae_of_all _ fun _ ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact (measureReal_mono (Set.subset_univ _) (measure_ne_top Q _)).trans_eq (by simp))
    calc
      |(P.prod R).real B - (Q.prod R).real B|
        = |∫ y, (P.real ((fun x ↦ (x, y)) ⁻¹' B) - Q.real ((fun x ↦ (x, y)) ⁻¹' B)) ∂R| := by
          rw [hPR, hQR, ← integral_sub hIntP hIntQ]
      _ ≤ ∫ y, |P.real ((fun x ↦ (x, y)) ⁻¹' B) - Q.real ((fun x ↦ (x, y)) ⁻¹' B)| ∂R :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : E, probTvDist P Q ∂R :=
          integral_mono (hIntP.sub hIntQ).abs (integrable_const _) fun y ↦
            abs_measureReal_sub_le_probTvDist P Q (measurable_prodMk_right hB)
      _ = probTvDist P Q := by simp
  · simp [hB, probTvDist_nonneg]

private lemma probTvDist_prod_right_le {E : Type*} [MeasurableSpace E]
    (P Q R : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] :
    probTvDist (R.prod P) (R.prod Q) ≤ probTvDist P Q := by
  have hswapP : (P.prod R).map MeasurableEquiv.prodComm = R.prod P := Measure.prod_swap
  have hswapQ : (Q.prod R).map MeasurableEquiv.prodComm = R.prod Q := Measure.prod_swap
  rw [← hswapP, ← hswapQ]
  rw [probTvDist_map_eq_of_measurableEquiv MeasurableEquiv.prodComm]
  exact probTvDist_prod_left_le P Q R

/-- **Doubling inequality**: for probability measures $P, Q$,
$d_{\mathrm{TV}}(P, Q) \le d_{\mathrm{TV}}(P \otimes Q, Q \otimes P)
\le 2\, d_{\mathrm{TV}}(P, Q)$. -/
theorem doubling_bounds {E : Type*} [MeasurableSpace E] (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTvDist P Q ≤ probTvDist (P.prod Q) (Q.prod P) ∧
      probTvDist (P.prod Q) (Q.prod P) ≤ 2 * probTvDist P Q := by
  constructor
  · have hfstP : (P.prod Q).map Prod.fst = P := by simp [Measure.map_fst_prod]
    have hfstQ : (Q.prod P).map Prod.fst = Q := by simp [Measure.map_fst_prod]
    calc
      probTvDist P Q
        = probTvDist ((P.prod Q).map Prod.fst) ((Q.prod P).map Prod.fst) := by
          rw [hfstP, hfstQ]
      _ ≤ probTvDist (P.prod Q) (Q.prod P) :=
          probTvDist_map_le measurable_fst (P.prod Q) (Q.prod P)
  · calc
      probTvDist (P.prod Q) (Q.prod P)
        ≤ probTvDist (P.prod Q) (Q.prod Q) + probTvDist (Q.prod Q) (Q.prod P) :=
          probTvDist_triangle (P.prod Q) (Q.prod Q) (Q.prod P)
      _ ≤ probTvDist P Q + probTvDist Q P :=
          add_le_add (probTvDist_prod_left_le P Q Q) (probTvDist_prod_right_le Q P Q)
      _ = 2 * probTvDist P Q := by
          rw [probTvDist_comm Q P]
          ring

/-- **Le Cam's Hellinger bound**: for probability measures $\mu, \nu$,
$d_{\mathrm{TV}}(\mu, \nu) \le \sqrt{1 - \mathrm{BC}(\mu, \nu)^2}$. -/
theorem lecam_hellinger_bound {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist μ ν ≤ Real.sqrt (1 - hellingerAffinity μ ν ^ 2) := by
  have hsq : probTvDist μ ν ^ 2 ≤ 1 - hellingerAffinity μ ν ^ 2 := by
    have htv := tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity μ ν
    rw [probTvDist_def]
    linarith
  calc
    probTvDist μ ν = Real.sqrt (probTvDist μ ν ^ 2) :=
      (Real.sqrt_sq (probTvDist_nonneg μ ν)).symm
    _ ≤ Real.sqrt (1 - hellingerAffinity μ ν ^ 2) :=
      Real.sqrt_le_sqrt hsq

end DoublingAndLeCam

/-! ### Coordinatewise CNOT / XOR coupling bijection -/

section CnotCoupling

private def cnotFun {n : ℕ} (z : (Fin n → Bool) × (Fin n → Bool)) :
    (Fin n → Bool) × (Fin n → Bool) :=
  (z.1, fun i ↦ Bool.xor (z.1 i) (z.2 i))

private lemma cnotFun_involutive (n : ℕ) : Function.Involutive (cnotFun (n := n)) := by
  intro ⟨x, y⟩
  ext i
  · rfl
  · simp only [cnotFun]
    cases x i <;> cases y i <;> rfl

private lemma measurable_cnotFun (n : ℕ) : Measurable (cnotFun (n := n)) := by
  refine Measurable.prodMk measurable_fst (Measurable.of_eval fun i ↦ ?_)
  have h1 : Measurable fun z : (Fin n → Bool) × (Fin n → Bool) ↦ z.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have h2 : Measurable fun z : (Fin n → Bool) × (Fin n → Bool) ↦ z.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  exact (Measurable.of_discrete (f := fun b : Bool × Bool ↦ Bool.xor b.1 b.2)).comp
    (h1.prodMk h2)

/-- The involutive measurable bijection $(x, y) \mapsto (x, x \oplus y)$ on
$\{0, 1\}^n \times \{0, 1\}^n$ transforming independent Bernoulli samples into $(X, D)$. -/
def cnotMeasurableEquiv (n : ℕ) :
    (Fin n → Bool) × (Fin n → Bool) ≃ᵐ (Fin n → Bool) × (Fin n → Bool) where
  toEquiv := (cnotFun_involutive n).toPerm
  measurable_toFun := measurable_cnotFun n
  measurable_invFun := measurable_cnotFun n

/-- Evaluation of `cnotMeasurableEquiv`. -/
@[simp, grind =]
theorem cnotMeasurableEquiv_apply (n : ℕ) (x y : Fin n → Bool) :
    cnotMeasurableEquiv n (x, y) = (x, fun i ↦ Bool.xor (x i) (y i)) := by
  unfold cnotMeasurableEquiv cnotFun
  rfl

/-- Evaluation of the inverse of `cnotMeasurableEquiv` (which coincides with itself). -/
@[simp, grind =]
theorem cnotMeasurableEquiv_symm_apply (n : ℕ) (x d : Fin n → Bool) :
    (cnotMeasurableEquiv n).symm (x, d) = (x, fun i ↦ Bool.xor (x i) (d i)) := by
  unfold cnotMeasurableEquiv cnotFun
  rfl

/-- Pushforward invariance of total variation under the CNOT/XOR coupling bijection:
$d_{\mathrm{TV}}(P \otimes Q, Q \otimes P) = d_{\mathrm{TV}}(\mathrm{law}(X, D),
\mathrm{law}(X', D'))$. -/
theorem probTvDist_prod_bernoulliProd_eq_map_cnot {n : ℕ} (p q : Fin n → unitInterval) :
    probTvDist ((bernoulliProdMeasure p).prod (bernoulliProdMeasure q))
      ((bernoulliProdMeasure q).prod (bernoulliProdMeasure p)) =
      probTvDist
        (((bernoulliProdMeasure p).prod (bernoulliProdMeasure q)).map (cnotMeasurableEquiv n))
        (((bernoulliProdMeasure q).prod (bernoulliProdMeasure p)).map (cnotMeasurableEquiv n)) :=
  (probTvDist_map_eq_of_measurableEquiv (cnotMeasurableEquiv n) _ _).symm

end CnotCoupling

/-! ### Joint law table and conditional mirror decomposition -/

section ConditionalMirrorDecomposition

private noncomputable def agreeBitWeight (u v : unitInterval) (b : Bool) : ℝ :=
  if b then (u : ℝ) * (v : ℝ) else (1 - (u : ℝ)) * (1 - (v : ℝ))

private lemma agreeBitWeight_nonneg (u v : unitInterval) (b : Bool) :
    0 ≤ agreeBitWeight u v b := by
  unfold agreeBitWeight
  have hu0 : 0 ≤ (u : ℝ) := u.2.1
  have hu1 : (u : ℝ) ≤ 1 := u.2.2
  have hv0 : 0 ≤ (v : ℝ) := v.2.1
  have hv1 : (v : ℝ) ≤ 1 := v.2.2
  split_ifs <;> positivity

private lemma agreeBitWeight_comm (u v : unitInterval) (b : Bool) :
    agreeBitWeight u v b = agreeBitWeight v u b := by
  unfold agreeBitWeight
  split_ifs <;> ring

private lemma agreeBitWeight_sum_bool (u v : unitInterval) :
    (∑ b : Bool, agreeBitWeight u v b) = 1 - (disagreementProb u v : ℝ) := by
  simp only [Fintype.sum_bool, agreeBitWeight, coe_disagreementProb]
  norm_num
  ring

private lemma joint_bit_false_eq (u v : unitInterval) (b : Bool) :
    (if b then (u : ℝ) else 1 - (u : ℝ)) *
      (if Bool.xor b false then (v : ℝ) else 1 - (v : ℝ)) =
      agreeBitWeight u v b := by
  cases b <;> simp [agreeBitWeight]

private lemma coe_mirrorBiasUnitInterval_pos (u v : unitInterval) :
    (mirrorBiasUnitInterval (mirrorBias u v)
      (abs_le.mp (abs_mirrorBias_le_one u v)) : ℝ) =
      (1 + mirrorBias u v) / 2 :=
  coe_mirrorBiasUnitInterval _ _

private lemma coe_mirrorBiasUnitInterval_neg (u v : unitInterval) :
    (mirrorBiasUnitInterval (-mirrorBias u v)
      ⟨by linarith [(abs_le.mp (abs_mirrorBias_le_one u v)).2],
       by linarith [(abs_le.mp (abs_mirrorBias_le_one u v)).1]⟩ : ℝ) =
      (1 - mirrorBias u v) / 2 := by
  have hmem : -mirrorBias u v ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [(abs_le.mp (abs_mirrorBias_le_one u v)).2],
     by linarith [(abs_le.mp (abs_mirrorBias_le_one u v)).1]⟩
  rw [coe_mirrorBiasUnitInterval _ hmem]
  ring

private lemma joint_bit_true_plus_eq (u v : unitInterval) (b : Bool) :
    (if b then (u : ℝ) else 1 - (u : ℝ)) *
      (if Bool.xor b true then (v : ℝ) else 1 - (v : ℝ)) =
      (disagreementProb u v : ℝ) *
        (if b then (mirrorBiasUnitInterval (mirrorBias u v)
            (abs_le.mp (abs_mirrorBias_le_one u v)) : ℝ)
         else 1 - (mirrorBiasUnitInterval (mirrorBias u v)
            (abs_le.mp (abs_mirrorBias_le_one u v)) : ℝ)) := by
  by_cases hpos : 0 < (disagreementProb u v : ℝ)
  · have hne : (disagreementProb u v : ℝ) ≠ 0 := ne_of_gt hpos
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
      rw [coe_mirrorBiasUnitInterval_pos]
      have hsub : 1 - (1 + mirrorBias u v) / 2 = (1 - mirrorBias u v) / 2 := by ring
      rw [hsub, half_one_sub_mirrorBias_eq hpos, mul_div_cancel₀ _ hne]
    · simp only [↓reduceIte, Bool.xor_self, Bool.false_eq_true]
      rw [coe_mirrorBiasUnitInterval_pos, half_one_add_mirrorBias_eq hpos, mul_div_cancel₀ _ hne]
  · have h0 : (disagreementProb u v : ℝ) = 0 :=
      le_antisymm (not_lt.mp hpos) (disagreementProb u v).2.1
    rw [h0, zero_mul]
    rcases (disagreementProb_eq_zero_iff u v).mp (Subtype.ext h0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases b <;> simp
    · cases b <;> simp

private lemma joint_bit_true_minus_eq (u v : unitInterval) (b : Bool) :
    (if b then (v : ℝ) else 1 - (v : ℝ)) *
      (if Bool.xor b true then (u : ℝ) else 1 - (u : ℝ)) =
      (disagreementProb u v : ℝ) *
        (if b then (mirrorBiasUnitInterval (-mirrorBias u v)
            ⟨by linarith [(abs_le.mp (abs_mirrorBias_le_one u v)).2],
             by linarith [(abs_le.mp (abs_mirrorBias_le_one u v)).1]⟩ : ℝ)
         else 1 - (mirrorBiasUnitInterval (-mirrorBias u v)
            ⟨by linarith [(abs_le.mp (abs_mirrorBias_le_one u v)).2],
             by linarith [(abs_le.mp (abs_mirrorBias_le_one u v)).1]⟩ : ℝ)) := by
  by_cases hpos : 0 < (disagreementProb u v : ℝ)
  · have hne : (disagreementProb u v : ℝ) ≠ 0 := ne_of_gt hpos
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
      rw [coe_mirrorBiasUnitInterval_neg]
      have hadd : 1 - (1 - mirrorBias u v) / 2 = (1 + mirrorBias u v) / 2 := by ring
      rw [hadd, half_one_add_mirrorBias_eq hpos, mul_div_cancel₀ _ hne]
      ring
    · simp only [↓reduceIte, Bool.xor_self, Bool.false_eq_true]
      rw [coe_mirrorBiasUnitInterval_neg, half_one_sub_mirrorBias_eq hpos, mul_div_cancel₀ _ hne]
      ring
  · have h0 : (disagreementProb u v : ℝ) = 0 :=
      le_antisymm (not_lt.mp hpos) (disagreementProb u v).2.1
    rw [h0, zero_mul]
    rcases (disagreementProb_eq_zero_iff u v).mp (Subtype.ext h0) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases b <;> simp
    · cases b <;> simp

private lemma map_cnot_real_singleton_aux {n : ℕ} (p q : Fin n → unitInterval)
    (x d : Fin n → Bool) :
    (((bernoulliProdMeasure p).prod (bernoulliProdMeasure q)).map
      (cnotMeasurableEquiv n)).real {(x, d)} =
      ∏ i : Fin n,
        ((if x i then (p i : ℝ) else 1 - (p i : ℝ)) *
          (if Bool.xor (x i) (d i) then (q i : ℝ) else 1 - (q i : ℝ))) := by
  have hpre :
      (cnotMeasurableEquiv n) ⁻¹' {(x, d)} = {(x, fun i ↦ Bool.xor (x i) (d i))} := by
    ext ⟨u, v⟩
    simp only [mem_preimage, mem_singleton_iff, cnotMeasurableEquiv_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      refine ⟨rfl, funext fun i ↦ ?_⟩
      dsimp
      cases u i <;> cases v i <;> rfl
    · rintro ⟨rfl, rfl⟩
      refine ⟨rfl, funext fun i ↦ ?_⟩
      dsimp
      cases u i <;> cases d i <;> rfl
  rw [measureReal_def,
    Measure.map_apply (cnotMeasurableEquiv n).measurable (measurableSet_singleton _),
    hpre, ← singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def, bernoulliProdMeasure_real_singleton, bernoulliProdMeasure_real_singleton,
    ← Finset.prod_mul_distrib]

/-- Exact joint probability table of $(X, D) = (X, X \oplus Y)$ under $P \otimes Q$:
agreeing coordinates carry the shared weight $(1 - p_i)(1 - q_i)$ or $p_i q_i$, while
disagreeing coordinates factor into $\lambda_i$ times the conditional mirror law $R_d^+$. -/
theorem map_cnot_real_singleton_left {n : ℕ} (p q : Fin n → unitInterval)
    (x d : Fin n → Bool) :
    (((bernoulliProdMeasure p).prod (bernoulliProdMeasure q)).map
      (cnotMeasurableEquiv n)).real {(x, d)} =
      (∏ i : {i : Fin n // d i = true}, (disagreementProb (p i.1) (q i.1) : ℝ)) *
        (∏ i : {i : Fin n // ¬d i = true},
          if x i.1 then (p i.1 : ℝ) * (q i.1 : ℝ)
          else (1 - (p i.1 : ℝ)) * (1 - (q i.1 : ℝ))) *
        (condMirrorPlus p q d).real {fun j : {i : Fin n // d i = true} ↦ x j.1} := by
  rw [map_cnot_real_singleton_aux,
    ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin n ↦ d i = true)]
  rw [condMirrorPlus_def, bernoulliProdMeasure_real_singleton]
  have htrue :
      (∏ i : {i : Fin n // d i = true},
        (if x i.1 then (p i.1 : ℝ) else 1 - (p i.1 : ℝ)) *
          (if Bool.xor (x i.1) (d i.1) then (q i.1 : ℝ) else 1 - (q i.1 : ℝ))) =
        (∏ i : {i : Fin n // d i = true}, (disagreementProb (p i.1) (q i.1) : ℝ)) *
          (∏ j : {i : Fin n // d i = true},
            if x j.1 then
              (mirrorBiasUnitInterval (mirrorBias (p j.1) (q j.1))
                (abs_le.mp (abs_mirrorBias_le_one (p j.1) (q j.1))) : ℝ)
            else
              1 - (mirrorBiasUnitInterval (mirrorBias (p j.1) (q j.1))
                (abs_le.mp (abs_mirrorBias_le_one (p j.1) (q j.1))) : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hdj : d j.1 = true := j.2
    rw [hdj]
    exact joint_bit_true_plus_eq (p j.1) (q j.1) (x j.1)
  have hfalse :
      (∏ i : {i : Fin n // ¬d i = true},
        (if x i.1 then (p i.1 : ℝ) else 1 - (p i.1 : ℝ)) *
          (if Bool.xor (x i.1) (d i.1) then (q i.1 : ℝ) else 1 - (q i.1 : ℝ))) =
        ∏ i : {i : Fin n // ¬d i = true},
          if x i.1 then (p i.1 : ℝ) * (q i.1 : ℝ)
          else (1 - (p i.1 : ℝ)) * (1 - (q i.1 : ℝ)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hdj : d j.1 = false := Bool.eq_false_iff.mpr j.2
    rw [hdj]
    exact joint_bit_false_eq (p j.1) (q j.1) (x j.1)
  rw [htrue, hfalse]
  ring

/-- Exact joint probability table of $(X', D') = (X', X' \oplus Y')$ under $Q \otimes P$:
agreeing coordinates carry the exact same shared weight as under $P \otimes Q$, while
disagreeing coordinates factor into $\lambda_i$ times the mirror law $R_d^-$. -/
theorem map_cnot_real_singleton_right {n : ℕ} (p q : Fin n → unitInterval)
    (x d : Fin n → Bool) :
    (((bernoulliProdMeasure q).prod (bernoulliProdMeasure p)).map
      (cnotMeasurableEquiv n)).real {(x, d)} =
      (∏ i : {i : Fin n // d i = true}, (disagreementProb (p i.1) (q i.1) : ℝ)) *
        (∏ i : {i : Fin n // ¬d i = true},
          if x i.1 then (p i.1 : ℝ) * (q i.1 : ℝ)
          else (1 - (p i.1 : ℝ)) * (1 - (q i.1 : ℝ))) *
        (condMirrorMinus p q d).real {fun j : {i : Fin n // d i = true} ↦ x j.1} := by
  rw [map_cnot_real_singleton_aux,
    ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin n ↦ d i = true)]
  rw [condMirrorMinus_def, bernoulliProdMeasure_real_singleton]
  have htrue :
      (∏ i : {i : Fin n // d i = true},
        (if x i.1 then (q i.1 : ℝ) else 1 - (q i.1 : ℝ)) *
          (if Bool.xor (x i.1) (d i.1) then (p i.1 : ℝ) else 1 - (p i.1 : ℝ))) =
        (∏ i : {i : Fin n // d i = true}, (disagreementProb (p i.1) (q i.1) : ℝ)) *
          (∏ j : {i : Fin n // d i = true},
            if x j.1 then
              (mirrorBiasUnitInterval (-mirrorBias (p j.1) (q j.1))
                ⟨by linarith [(abs_le.mp (abs_mirrorBias_le_one (p j.1) (q j.1))).2],
                 by linarith [(abs_le.mp (abs_mirrorBias_le_one (p j.1) (q j.1))).1]⟩ : ℝ)
            else
              1 - (mirrorBiasUnitInterval (-mirrorBias (p j.1) (q j.1))
                ⟨by linarith [(abs_le.mp (abs_mirrorBias_le_one (p j.1) (q j.1))).2],
                 by linarith [(abs_le.mp (abs_mirrorBias_le_one (p j.1) (q j.1))).1]⟩ : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hdj : d j.1 = true := j.2
    rw [hdj]
    exact joint_bit_true_minus_eq (p j.1) (q j.1) (x j.1)
  have hfalse :
      (∏ i : {i : Fin n // ¬d i = true},
        (if x i.1 then (q i.1 : ℝ) else 1 - (q i.1 : ℝ)) *
          (if Bool.xor (x i.1) (d i.1) then (p i.1 : ℝ) else 1 - (p i.1 : ℝ))) =
        ∏ i : {i : Fin n // ¬d i = true},
          if x i.1 then (p i.1 : ℝ) * (q i.1 : ℝ)
          else (1 - (p i.1 : ℝ)) * (1 - (q i.1 : ℝ)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hdj : d j.1 = false := Bool.eq_false_iff.mpr j.2
    rw [hdj]
    calc
      (if x j.1 then (q j.1 : ℝ) else 1 - (q j.1 : ℝ)) *
          (if Bool.xor (x j.1) false then (p j.1 : ℝ) else 1 - (p j.1 : ℝ))
        = agreeBitWeight (q j.1) (p j.1) (x j.1) := joint_bit_false_eq (q j.1) (p j.1) (x j.1)
      _ = agreeBitWeight (p j.1) (q j.1) (x j.1) := agreeBitWeight_comm (q j.1) (p j.1) (x j.1)
  rw [htrue, hfalse]
  ring

private def restrictSplitEquiv {n : ℕ} (d : Fin n → Bool) :
    (Fin n → Bool) ≃ ({i : Fin n // d i = true} → Bool) × ({i : Fin n // ¬d i = true} → Bool) where
  toFun x := (fun j ↦ x j.1, fun j ↦ x j.1)
  invFun z i := if h : d i = true then z.1 ⟨i, h⟩ else z.2 ⟨i, h⟩
  left_inv x := by
    ext i
    by_cases h : d i = true <;> simp [h]
  right_inv z := by
    ext ⟨i, hi⟩
    · simp [hi]
    · simp [hi]

private lemma sum_abs_map_cnot_slice {n : ℕ} (p q : Fin n → unitInterval) (d : Fin n → Bool) :
    (1 / 2 : ℝ) * ∑ x : Fin n → Bool,
      |(((bernoulliProdMeasure p).prod (bernoulliProdMeasure q)).map
          (cnotMeasurableEquiv n)).real {(x, d)} -
        (((bernoulliProdMeasure q).prod (bernoulliProdMeasure p)).map
          (cnotMeasurableEquiv n)).real {(x, d)}| =
      (bernoulliProdMeasure (disagreementVec p q)).real {d} *
        probTvDist (condMirrorPlus p q d) (condMirrorMinus p q d) := by
  let cTrue : ℝ := ∏ i : {i : Fin n // d i = true}, (disagreementProb (p i.1) (q i.1) : ℝ)
  let wFalse : ({i : Fin n // ¬d i = true} → Bool) → ℝ := fun x₀ ↦
    ∏ i : {i : Fin n // ¬d i = true}, agreeBitWeight (p i.1) (q i.1) (x₀ i)
  have hcTrue_nn : 0 ≤ cTrue :=
    Finset.prod_nonneg fun i _ ↦ (disagreementProb (p i.1) (q i.1)).2.1
  have hwFalse_nn : ∀ x₀, 0 ≤ wFalse x₀ := fun x₀ ↦
    Finset.prod_nonneg fun i _ ↦ agreeBitWeight_nonneg (p i.1) (q i.1) (x₀ i)
  have hterm (x : Fin n → Bool) :
      |(((bernoulliProdMeasure p).prod (bernoulliProdMeasure q)).map
          (cnotMeasurableEquiv n)).real {(x, d)} -
        (((bernoulliProdMeasure q).prod (bernoulliProdMeasure p)).map
          (cnotMeasurableEquiv n)).real {(x, d)}| =
        (cTrue * wFalse (restrictSplitEquiv d x).2) *
          |(condMirrorPlus p q d).real {(restrictSplitEquiv d x).1} -
            (condMirrorMinus p q d).real {(restrictSplitEquiv d x).1}| := by
    rw [map_cnot_real_singleton_left, map_cnot_real_singleton_right]
    have hrew :
        (∏ i : {i : Fin n // ¬d i = true},
          if x i.1 then (p i.1 : ℝ) * (q i.1 : ℝ)
          else (1 - (p i.1 : ℝ)) * (1 - (q i.1 : ℝ))) =
          wFalse (restrictSplitEquiv d x).2 := rfl
    rw [hrew, ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hcTrue_nn (hwFalse_nn _))]
    rfl
  simp_rw [hterm]
  rw [← Equiv.sum_comp (restrictSplitEquiv d).symm]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  have hfactor :
      (∑ x₁ : {i : Fin n // d i = true} → Bool,
        ∑ x₀ : {i : Fin n // ¬d i = true} → Bool,
          (cTrue * wFalse x₀) *
            |(condMirrorPlus p q d).real {x₁} - (condMirrorMinus p q d).real {x₁}|) =
        (cTrue * ∑ x₀ : {i : Fin n // ¬d i = true} → Bool, wFalse x₀) *
          (∑ x₁ : {i : Fin n // d i = true} → Bool,
            |(condMirrorPlus p q d).real {x₁} - (condMirrorMinus p q d).real {x₁}|) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.mul_sum, ← mul_assoc]
  rw [hfactor]
  have hsumFalse :
      (∑ x₀ : {i : Fin n // ¬d i = true} → Bool, wFalse x₀) =
        ∏ i : {i : Fin n // ¬d i = true}, (1 - (disagreementProb (p i.1) (q i.1) : ℝ)) := by
    dsimp [wFalse]
    rw [← Fintype.prod_sum]
    refine Finset.prod_congr rfl fun i _ ↦ agreeBitWeight_sum_bool (p i.1) (q i.1)
  have hd_law :
      cTrue * (∏ i : {i : Fin n // ¬d i = true}, (1 - (disagreementProb (p i.1) (q i.1) : ℝ))) =
        (bernoulliProdMeasure (disagreementVec p q)).real {d} := by
    rw [bernoulliProdMeasure_real_singleton,
      ← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin n ↦ d i = true)]
    dsimp [cTrue]
    congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [j.2]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hdj : d j.1 = false := Bool.eq_false_iff.mpr j.2
      simp [hdj]
  rw [hsumFalse, hd_law, probTvDist_eq_half_sum_abs]
  ring

/-- **Conditional mirror decomposition**:
$d_{\mathrm{TV}}(P \otimes Q, Q \otimes P) = \mathbb{E}_{D \sim \mathrm{Ber}(\lambda)}
[d_{\mathrm{TV}}(R_D^+, R_D^-)]$. -/
theorem probTvDist_prod_bernoulliProd_eq_integral_condMirror {n : ℕ}
    (p q : Fin n → unitInterval) :
    probTvDist ((bernoulliProdMeasure p).prod (bernoulliProdMeasure q))
      ((bernoulliProdMeasure q).prod (bernoulliProdMeasure p)) =
      ∫ d, probTvDist (condMirrorPlus p q d) (condMirrorMinus p q d)
        ∂(bernoulliProdMeasure (disagreementVec p q)) := by
  rw [probTvDist_prod_bernoulliProd_eq_map_cnot, probTvDist_eq_half_sum_abs, Fintype.sum_prod_type]
  have hswap :
      (∑ x : Fin n → Bool, ∑ d : Fin n → Bool,
        |(((bernoulliProdMeasure p).prod (bernoulliProdMeasure q)).map
            (cnotMeasurableEquiv n)).real {(x, d)} -
          (((bernoulliProdMeasure q).prod (bernoulliProdMeasure p)).map
            (cnotMeasurableEquiv n)).real {(x, d)}|) =
        ∑ d : Fin n → Bool, ∑ x : Fin n → Bool,
          |(((bernoulliProdMeasure p).prod (bernoulliProdMeasure q)).map
              (cnotMeasurableEquiv n)).real {(x, d)} -
            (((bernoulliProdMeasure q).prod (bernoulliProdMeasure p)).map
              (cnotMeasurableEquiv n)).real {(x, d)}| :=
    Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  simp_rw [sum_abs_map_cnot_slice]
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [smul_eq_mul]

end ConditionalMirrorDecomposition

/-! ### Bhattacharyya upper envelope and full upper bound chain -/

section BhattacharyyaUpperChain

private lemma single_mirror_hellinger_term (u v : unitInterval) (b : Bool) :
    Real.sqrt
      ((if b then (mirrorBiasUnitInterval (mirrorBias u v)
          (abs_le.mp (abs_mirrorBias_le_one u v)) : ℝ)
        else 1 - (mirrorBiasUnitInterval (mirrorBias u v)
          (abs_le.mp (abs_mirrorBias_le_one u v)) : ℝ)) *
       (if b then (mirrorBiasUnitInterval (-mirrorBias u v)
          ⟨by linarith [(abs_le.mp (abs_mirrorBias_le_one u v)).2],
           by linarith [(abs_le.mp (abs_mirrorBias_le_one u v)).1]⟩ : ℝ)
        else 1 - (mirrorBiasUnitInterval (-mirrorBias u v)
          ⟨by linarith [(abs_le.mp (abs_mirrorBias_le_one u v)).2],
           by linarith [(abs_le.mp (abs_mirrorBias_le_one u v)).1]⟩ : ℝ))) =
      (1 / 2 : ℝ) * Real.sqrt (1 - mirrorAmp u v ^ 2) := by
  have hsq : mirrorAmp u v ^ 2 = mirrorBias u v ^ 2 := by
    rw [mirrorAmp_eq_abs_mirrorBias, sq_abs]
  have hid :
      ((if b then (mirrorBiasUnitInterval (mirrorBias u v)
          (abs_le.mp (abs_mirrorBias_le_one u v)) : ℝ)
        else 1 - (mirrorBiasUnitInterval (mirrorBias u v)
          (abs_le.mp (abs_mirrorBias_le_one u v)) : ℝ)) *
       (if b then (mirrorBiasUnitInterval (-mirrorBias u v)
          ⟨by linarith [(abs_le.mp (abs_mirrorBias_le_one u v)).2],
           by linarith [(abs_le.mp (abs_mirrorBias_le_one u v)).1]⟩ : ℝ)
        else 1 - (mirrorBiasUnitInterval (-mirrorBias u v)
          ⟨by linarith [(abs_le.mp (abs_mirrorBias_le_one u v)).2],
           by linarith [(abs_le.mp (abs_mirrorBias_le_one u v)).1]⟩ : ℝ))) =
        (1 / 2 : ℝ) ^ 2 * (1 - mirrorAmp u v ^ 2) := by
    rw [hsq]
    cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, coe_mirrorBiasUnitInterval_pos,
        coe_mirrorBiasUnitInterval_neg] <;> ring
  rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]

/-- Exact Bhattacharyya coefficient of the conditional mirror-pair products:
$\mathrm{BC}(R_d^+, R_d^-) = \sqrt{\prod_{i=1}^n (1 - a_i^2)^{d_i}}$. -/
theorem hellingerAffinity_condMirror_eq {n : ℕ} (p q : Fin n → unitInterval)
    (d : Fin n → Bool) :
    hellingerAffinity (condMirrorPlus p q d) (condMirrorMinus p q d) =
      Real.sqrt (∏ i : Fin n, if d i then 1 - mirrorAmp (p i) (q i) ^ 2 else 1) := by
  rw [hellingerAffinity_eq_sum_sqrt]
  have hterm (x : {i : Fin n // d i = true} → Bool) :
      Real.sqrt ((condMirrorPlus p q d).real {x} * (condMirrorMinus p q d).real {x}) =
        ∏ j : {i : Fin n // d i = true},
          ((1 / 2 : ℝ) * Real.sqrt (1 - mirrorAmp (p j.1) (q j.1) ^ 2)) := by
    rw [condMirrorPlus_def, condMirrorMinus_def, bernoulliProdMeasure_real_singleton,
      bernoulliProdMeasure_real_singleton, ← Finset.prod_mul_distrib,
      Real.sqrt_prod _ (fun _ _ ↦ mul_nonneg
        (by split_ifs <;> [exact (mirrorBiasUnitInterval _ _).2.1;
          exact sub_nonneg.mpr (mirrorBiasUnitInterval _ _).2.2])
        (by split_ifs <;> [exact (mirrorBiasUnitInterval _ _).2.1;
          exact sub_nonneg.mpr (mirrorBiasUnitInterval _ _).2.2]))]
    refine Finset.prod_congr rfl fun j _ ↦ single_mirror_hellinger_term (p j.1) (q j.1) (x j)
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (fun (j : {i : Fin n // d i = true}) (_ : Bool) ↦
      (1 / 2 : ℝ) * Real.sqrt (1 - mirrorAmp (p j.1) (q j.1) ^ 2))]
  have hbool :
      (∏ j : {i : Fin n // d i = true},
        ∑ _ : Bool, (1 / 2 : ℝ) * Real.sqrt (1 - mirrorAmp (p j.1) (q j.1) ^ 2)) =
        ∏ j : {i : Fin n // d i = true}, Real.sqrt (1 - mirrorAmp (p j.1) (q j.1) ^ 2) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Fintype.sum_bool]
    ring
  rw [hbool, ← Real.sqrt_prod _ (fun j _ ↦ ?_)]
  · congr 1
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin n ↦ d i = true)]
    have h1 :
        (∏ j : {i : Fin n // d i = true},
          if d j.1 then 1 - mirrorAmp (p j.1) (q j.1) ^ 2 else 1) =
          ∏ j : {i : Fin n // d i = true}, (1 - mirrorAmp (p j.1) (q j.1) ^ 2) :=
      Finset.prod_congr rfl fun j _ ↦ by simp [j.2]
    have h2 :
        (∏ j : {i : Fin n // ¬d i = true},
          if d j.1 then 1 - mirrorAmp (p j.1) (q j.1) ^ 2 else 1) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by simp [j.2]
    rw [h1, h2, mul_one]
  · have ha0 : 0 ≤ mirrorAmp (p j.1) (q j.1) := mirrorAmp_nonneg _ _
    have ha1 : mirrorAmp (p j.1) (q j.1) ≤ 1 := mirrorAmp_le_one _ _
    nlinarith

/-- Conditional Bhattacharyya upper bound $d_{\mathrm{TV}}(R_d^+, R_d^-) \le \Delta_d$. -/
theorem probTvDist_condMirror_le_condUpperEnvelope {n : ℕ} (p q : Fin n → unitInterval)
    (d : Fin n → Bool) :
    probTvDist (condMirrorPlus p q d) (condMirrorMinus p q d) ≤ condUpperEnvelope p q d := by
  have hprod_nn :
      0 ≤ ∏ i : Fin n, if d i then 1 - mirrorAmp (p i) (q i) ^ 2 else 1 := by
    refine Finset.prod_nonneg fun i _ ↦ ?_
    split_ifs
    · have ha0 : 0 ≤ mirrorAmp (p i) (q i) := mirrorAmp_nonneg _ _
      have ha1 : mirrorAmp (p i) (q i) ≤ 1 := mirrorAmp_le_one _ _
      nlinarith
    · exact zero_le_one
  calc
    probTvDist (condMirrorPlus p q d) (condMirrorMinus p q d)
      ≤ Real.sqrt
          (1 - hellingerAffinity (condMirrorPlus p q d) (condMirrorMinus p q d) ^ 2) :=
        lecam_hellinger_bound (condMirrorPlus p q d) (condMirrorMinus p q d)
    _ = condUpperEnvelope p q d := by
        rw [hellingerAffinity_condMirror_eq, Real.sq_sqrt hprod_nn, condUpperEnvelope_def]

/-- Elementary product inequality $1 - \prod_{i \in s} (1 - x_i) \le \min\{1, \sum_{i \in s} x_i\}$
for $x_i \in [0, 1]$. -/
theorem one_sub_prod_one_sub_le_min_one_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∏ i ∈ s, (1 - x i) ≤ min 1 (∑ i ∈ s, x i) := by
  classical
  have hmain :
      0 ≤ ∏ i ∈ s, (1 - x i) ∧ (∏ i ∈ s, (1 - x i)) ≤ 1 ∧
        1 - ∏ i ∈ s, (1 - x i) ≤ ∑ i ∈ s, x i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hxa0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a s)
      have hxa1 : x a ≤ 1 := hx1 a (Finset.mem_insert_self a s)
      have hs0 : ∀ i ∈ s, 0 ≤ x i := fun i hi ↦ hx0 i (Finset.mem_insert_of_mem hi)
      have hs1 : ∀ i ∈ s, x i ≤ 1 := fun i hi ↦ hx1 i (Finset.mem_insert_of_mem hi)
      obtain ⟨hprod_nn, hprod_le, hih⟩ := ih hs0 hs1
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  exact le_min (by linarith [hmain.1]) hmain.2.2

/-- Pointwise bound $\Delta_d \le \min\{1, \sqrt{G(d)}\}$ on the conditional Bhattacharyya
envelope. -/
theorem condUpperEnvelope_le_min_one_sqrt {n : ℕ} (p q : Fin n → unitInterval)
    (d : Fin n → Bool) :
    condUpperEnvelope p q d ≤ min 1 (Real.sqrt (weightedDisagreementSum p q d)) := by
  let x : Fin n → ℝ := fun i ↦ if d i then mirrorAmp (p i) (q i) ^ 2 else 0
  have hx0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ x i := fun i _ ↦ by
    dsimp [x]
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have hx1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), x i ≤ 1 := fun i _ ↦ by
    dsimp [x]
    split_ifs
    · have ha0 : 0 ≤ mirrorAmp (p i) (q i) := mirrorAmp_nonneg _ _
      have ha1 : mirrorAmp (p i) (q i) ≤ 1 := mirrorAmp_le_one _ _
      nlinarith
    · exact zero_le_one
  have hprod_eq :
      (∏ i : Fin n, if d i then 1 - mirrorAmp (p i) (q i) ^ 2 else 1) =
        ∏ i : Fin n, (1 - x i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [x]
    split_ifs <;> ring
  have hsum_eq : (∑ i : Fin n, x i) = weightedDisagreementSum p q d := by
    rw [weightedDisagreementSum_def]
  have hmin :
      1 - ∏ i : Fin n, (1 - x i) ≤ min 1 (weightedDisagreementSum p q d) := by
    rw [← hsum_eq]
    exact one_sub_prod_one_sub_le_min_one_sum Finset.univ x hx0 hx1
  rw [condUpperEnvelope_def, hprod_eq]
  refine le_min ?_ ?_
  · calc
      Real.sqrt (1 - ∏ i : Fin n, (1 - x i))
        ≤ Real.sqrt (min 1 (weightedDisagreementSum p q d)) := Real.sqrt_le_sqrt hmin
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (min_le_left _ _)
      _ = 1 := Real.sqrt_one
  · calc
      Real.sqrt (1 - ∏ i : Fin n, (1 - x i))
        ≤ Real.sqrt (min 1 (weightedDisagreementSum p q d)) := Real.sqrt_le_sqrt hmin
      _ ≤ Real.sqrt (weightedDisagreementSum p q d) := Real.sqrt_le_sqrt (min_le_right _ _)

/-- **Upper bound on total variation between Bernoulli products**:
$d_{\mathrm{TV}}(\mathrm{Ber}(p), \mathrm{Ber}(q)) \le \mathbb{E}_{D \sim \mathrm{Ber}(\lambda)}
[\min\{1, \sqrt{G(D)}\}]$. -/
theorem probTvDist_bernoulliProd_le {n : ℕ} (p q : Fin n → unitInterval) :
    probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q) ≤
      ∫ d, min 1 (Real.sqrt (weightedDisagreementSum p q d))
        ∂(bernoulliProdMeasure (disagreementVec p q)) := by
  calc
    probTvDist (bernoulliProdMeasure p) (bernoulliProdMeasure q)
      ≤ probTvDist ((bernoulliProdMeasure p).prod (bernoulliProdMeasure q))
          ((bernoulliProdMeasure q).prod (bernoulliProdMeasure p)) :=
        (doubling_bounds (bernoulliProdMeasure p) (bernoulliProdMeasure q)).1
    _ = ∫ d, probTvDist (condMirrorPlus p q d) (condMirrorMinus p q d)
          ∂(bernoulliProdMeasure (disagreementVec p q)) :=
        probTvDist_prod_bernoulliProd_eq_integral_condMirror p q
    _ ≤ ∫ d, condUpperEnvelope p q d ∂(bernoulliProdMeasure (disagreementVec p q)) :=
        integral_mono_of_nonneg (ae_of_all _ fun d ↦ probTvDist_nonneg _ _)
          Integrable.of_finite
          (ae_of_all _ fun d ↦ probTvDist_condMirror_le_condUpperEnvelope p q d)
    _ ≤ ∫ d, min 1 (Real.sqrt (weightedDisagreementSum p q d))
          ∂(bernoulliProdMeasure (disagreementVec p q)) :=
        integral_mono_of_nonneg
          (ae_of_all _ fun d ↦ by rw [condUpperEnvelope_def]; exact Real.sqrt_nonneg _)
          Integrable.of_finite (ae_of_all _ fun d ↦ condUpperEnvelope_le_min_one_sqrt p q d)

end BhattacharyyaUpperChain

end Papers.arxiv_2609_19222
