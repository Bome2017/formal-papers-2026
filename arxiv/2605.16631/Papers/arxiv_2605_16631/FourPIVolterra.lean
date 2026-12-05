module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danilo Braghini, Eduardo S. Tognetti,
   Matthew M. Peet, "Static Output Feedback Stabilization of Linear Systems with Multiple
   Delays", arXiv:2605.16631 (v1), https://arxiv.org/abs/2605.16631v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16631.FourPIAlgebra

/-!
# Volterra Kernel Fubini Identities for 4-PI Composition

Iterated Volterra integral Fubini identities over $[-1, 0]$ used to prove composition closure of
4-PI operators in Braghini, Tognetti, and Peet (`arXiv:2605.16631v1`).
-/

namespace Papers.arxiv_2605_16631

open MeasureTheory Set Filter
open scoped InnerProductSpace Polynomial

private lemma evalPoly2_eq (r : Polynomial (Polynomial ℝ)) (s θ : ℝ) :
    evalPoly2 r s θ = (r.eval (Polynomial.C s)).eval θ := rfl

private lemma mkRL2_eq {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (f : L2Vec n) :
    mkRL2 x f = WithLp.toLp 2 (x, f) := rfl

private lemma pieT_eq (K m : ℕ) : pieT K m = (pieTParams K m).toCLM := rfl

private lemma pieA_eq {K m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ) (τ : Fin K → ℝ) :
    pieA A Aᵢ τ = (pieAParams A Aᵢ τ).toCLM := rfl

private lemma pieB_eq (K : ℕ) {m n_u : ℕ} (B : Matrix (Fin m) (Fin n_u) ℝ) :
    pieB K B =
      (pieBParams K B).toCLM.comp (rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap := rfl

private lemma pieC_eq {K m n_y : ℕ} (C : Matrix (Fin n_y) (Fin m) ℝ)
    (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ) :
    pieC C Cᵢ =
      (rl2ZeroEquiv n_y).symm.toLinearIsometry.toContinuousLinearMap.comp (pieCParams C Cᵢ).toCLM :=
  rfl

private lemma pieTParams_eq (K m : ℕ) :
    pieTParams K m = ⟨1, 0, fun idx j => if (finProdFinEquiv.symm idx).1 = j then 1 else 0,
      0, 0, fun idx₁ idx₂ => if idx₁ = idx₂ then -1 else 0⟩ := rfl

private lemma pieAParams_eq {K m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ) (τ : Fin K → ℝ) :
    pieAParams A Aᵢ τ = ⟨A + ∑ k : Fin K, Aᵢ k,
      fun i idx => let rk := finProdFinEquiv.symm idx; Polynomial.C (-Aᵢ rk.2 i rk.1),
      0, fun idx₁ idx₂ =>
        if idx₁ = idx₂ then Polynomial.C ((τ (finProdFinEquiv.symm idx₁).2)⁻¹) else 0,
      0, 0⟩ := rfl

private lemma pieBParams_eq (K : ℕ) {m n_u : ℕ} (B : Matrix (Fin m) (Fin n_u) ℝ) :
    pieBParams K B = ⟨B, 0, 0, 0, 0, 0⟩ := rfl

private lemma pieCParams_eq {K m n_y : ℕ} (C : Matrix (Fin n_y) (Fin m) ℝ)
    (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ) :
    pieCParams C Cᵢ = ⟨C + ∑ k : Fin K, Cᵢ k,
      fun i idx => let rk := finProdFinEquiv.symm idx; Polynomial.C (-Cᵢ rk.2 i rk.1),
      0, 0, 0, 0⟩ := rfl

private lemma poly_eval_finset_sum {ι : Type*} {R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma evalPoly2_sum_expansion (r : Polynomial (Polynomial ℝ)) (s θ : ℝ) :
    evalPoly2 r s θ = ∑ k ∈ r.support, ∑ l ∈ (r.coeff k).support,
      (r.coeff k).coeff l * s ^ k * θ ^ l := by
  rw [evalPoly2_eq, Polynomial.eval_eq_sum (p := r), Polynomial.sum_def]
  simp only [poly_eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

private lemma continuous_euclid_coord {n : ℕ} (j : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => x.ofLp j) :=
  (continuous_apply j).comp
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.continuous

private lemma coord_abs_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |x.ofLp j| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j

private lemma continuous_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (μ : Measure ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

public section

lemma poly1_bound_on_unit (q : Polynomial ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ ∈ Set.Icc (-1 : ℝ) 0, |q.eval θ| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn q.continuous.continuousOn
  exact ⟨max M 0, le_max_right M 0, fun θ hθ =>
    le_trans (by simpa [Real.norm_eq_abs] using hM θ hθ) (le_max_left M 0)⟩

private lemma poly2_continuous (r : Polynomial (Polynomial ℝ)) :
    Continuous (fun p : ℝ × ℝ => evalPoly2 r p.1 p.2) := by
  simp_rw [evalPoly2_sum_expansion]
  exact continuous_sum _ _ fun k _ => continuous_sum _ _ fun l _ =>
    (continuous_const.mul (continuous_fst.pow k)).mul (continuous_snd.pow l)

private lemma poly2_eval_fst_continuous (r : Polynomial (Polynomial ℝ)) (s : ℝ) :
    Continuous (fun θ => evalPoly2 r s θ) :=
  (poly2_continuous r).comp (continuous_const.prodMk continuous_id)

private lemma poly2_measurable (r : Polynomial (Polynomial ℝ)) :
    Measurable (fun p : ℝ × ℝ => evalPoly2 r p.1 p.2) :=
  (poly2_continuous r).measurable

private lemma poly2_bound_on_unit (r : Polynomial (Polynomial ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (-1 : ℝ) 0, ∀ θ ∈ Set.Icc (-1 : ℝ) 0,
      |evalPoly2 r s θ| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (poly2_continuous r).continuousOn
  exact ⟨max M 0, le_max_right M 0, fun s hs θ hθ =>
    le_trans (by simpa [Real.norm_eq_abs] using hM (s, θ) ⟨hs, hθ⟩) (le_max_left M 0)⟩

lemma integrable_unit_poly1_coord {n : ℕ} (q : Polynomial ℝ) (f : L2Vec n) (j : Fin n) :
    Integrable (fun θ => q.eval θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ j) unitMeasure := by
  obtain ⟨M, hM0, hM⟩ := poly1_bound_on_unit q
  have hf2 : MemLp (f : ℝ → EuclideanSpace ℝ (Fin n)) 2 unitMeasure := Lp.memLp f
  refine ((hf2.integrable one_le_two).norm.const_mul M).mono'
    (q.continuous.aestronglyMeasurable.mul
      ((continuous_euclid_coord j).comp_aestronglyMeasurable hf2.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hM θ hθ) (coord_abs_le_norm _ j) (abs_nonneg _) hM0

lemma integrable_unit_poly2_coord {n : ℕ} (r : Polynomial (Polynomial ℝ))
    (f : L2Vec n) (j : Fin n) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    Integrable (fun θ => evalPoly2 r s θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ j)
      unitMeasure := by
  obtain ⟨M, hM0, hM⟩ := poly2_bound_on_unit r
  have hf2 : MemLp (f : ℝ → EuclideanSpace ℝ (Fin n)) 2 unitMeasure := Lp.memLp f
  refine ((hf2.integrable one_le_two).norm.const_mul M).mono'
    ((poly2_eval_fst_continuous r s).aestronglyMeasurable.mul
      ((continuous_euclid_coord j).comp_aestronglyMeasurable hf2.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hM s hs θ hθ) (coord_abs_le_norm _ j) (abs_nonneg _) hM0

lemma integrable_unit_poly1_coord_mul_coord {m n : ℕ} (q : Polynomial ℝ)
    (f : L2Vec m) (i : Fin m) (g : L2Vec n) (j : Fin n) :
    Integrable (fun s => q.eval s * (f : ℝ → EuclideanSpace ℝ (Fin m)) s i *
      (g : ℝ → EuclideanSpace ℝ (Fin n)) s j) unitMeasure := by
  obtain ⟨M, hM0, hM⟩ := poly1_bound_on_unit q
  have hf2 : MemLp (f : ℝ → EuclideanSpace ℝ (Fin m)) 2 unitMeasure := Lp.memLp f
  have hg2 : MemLp (g : ℝ → EuclideanSpace ℝ (Fin n)) 2 unitMeasure := Lp.memLp g
  refine ((hf2.norm.integrable_mul hg2.norm).const_mul M).mono'
    (((q.continuous.aestronglyMeasurable.mul
      ((continuous_euclid_coord i).comp_aestronglyMeasurable hf2.aestronglyMeasurable)).mul
      ((continuous_euclid_coord j).comp_aestronglyMeasurable hg2.aestronglyMeasurable))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |q.eval s| * |(f : ℝ → EuclideanSpace ℝ (Fin m)) s i| *
        |(g : ℝ → EuclideanSpace ℝ (Fin n)) s j|
      ≤ M * ‖(f : ℝ → EuclideanSpace ℝ (Fin m)) s‖ *
          ‖(g : ℝ → EuclideanSpace ℝ (Fin n)) s‖ := by
        gcongr
        · exact hM s hs
        · exact coord_abs_le_norm _ i
        · exact coord_abs_le_norm _ j
    _ = M * ((fun x => ‖(f : ℝ → EuclideanSpace ℝ (Fin m)) x‖) *
          (fun x => ‖(g : ℝ → EuclideanSpace ℝ (Fin n)) x‖)) s := by
        simp [Pi.mul_apply, mul_assoc]

private lemma vol_restrict_ioc_left {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) s) =
      unitMeasure.restrict (Set.Ioc (-1 : ℝ) s) := by
  rw [unitMeasure_def, unitIntervalNeg_def, Measure.restrict_restrict measurableSet_Ioc]
  congr 1
  exact (Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans
    (Set.Icc_subset_Icc_right hs.2))).symm

private lemma vol_restrict_ioc_right {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    MeasureTheory.volume.restrict (Set.Ioc s 0) =
      unitMeasure.restrict (Set.Ioc s 0) := by
  rw [unitMeasure_def, unitIntervalNeg_def, Measure.restrict_restrict measurableSet_Ioc]
  congr 1
  exact (Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans
    (Set.Icc_subset_Icc_left hs.1))).symm

private lemma unitMeasure_ne_pt (c : ℝ) : ∀ᵐ x ∂unitMeasure, x ≠ c := by
  rw [ae_iff]
  have hsub : {x : ℝ | ¬x ≠ c} = {c} := by ext x; simp
  rw [hsub, unitMeasure_def]
  exact le_antisymm (Measure.restrict_apply_le _ _ |>.trans_eq (measure_singleton c)) bot_le

private lemma measurableSet_volterra_left :
    MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc (-1 : ℝ) p.1} := by
  simp only [Set.mem_Ioc]
  exact (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst)

private lemma measurableSet_volterra_right :
    MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc p.1 0} := by
  simp only [Set.mem_Ioc]
  exact (measurableSet_lt measurable_fst measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)

private lemma ae_prod_mem_Icc :
    ∀ᵐ p : ℝ × ℝ ∂(unitMeasure.prod unitMeasure),
      p.1 ∈ Set.Icc (-1 : ℝ) 0 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 0 := by
  rw [MeasureTheory.ae_iff]
  have hsub : {p : ℝ × ℝ | ¬(p.1 ∈ Set.Icc (-1 : ℝ) 0 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 0)} ⊆
      ({x : ℝ | x ∉ Set.Icc (-1 : ℝ) 0} ×ˢ Set.univ) ∪
      (Set.univ ×ˢ {y : ℝ | y ∉ Set.Icc (-1 : ℝ) 0}) := by
    rintro ⟨x, y⟩ hxy
    simp only [not_and_or, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and,
      Set.mem_ofPred_eq] at hxy ⊢
    exact hxy
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · have h0 : unitMeasure {x : ℝ | x ∉ Set.Icc (-1 : ℝ) 0} = 0 :=
      ae_iff.mp (ae_restrict_mem measurableSet_Icc)
    rw [Measure.prod_prod, h0, zero_mul]
  · have h0 : unitMeasure {y : ℝ | y ∉ Set.Icc (-1 : ℝ) 0} = 0 :=
      ae_iff.mp (ae_restrict_mem measurableSet_Icc)
    rw [Measure.prod_prod, h0, mul_zero]

/-! ### Composition Fubini Helpers -/

private lemma integrable_prod_poly_poly_coord {n : ℕ} (P Q : Polynomial (Polynomial ℝ))
    (f : L2Vec n) (l : Fin n) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    Integrable
      (fun p : ℝ × ℝ => evalPoly2 P s p.1 * evalPoly2 Q p.1 p.2 *
        (f : ℝ → EuclideanSpace ℝ (Fin n)) p.2 l)
      (unitMeasure.prod unitMeasure) := by
  obtain ⟨MP, hMP0, hMP⟩ := poly2_bound_on_unit P
  obtain ⟨MQ, hMQ0, hMQ⟩ := poly2_bound_on_unit Q
  have hf2 : MemLp (f : ℝ → EuclideanSpace ℝ (Fin n)) 2 unitMeasure := Lp.memLp f
  have hprod : Integrable
      (fun p : ℝ × ℝ => (MP * MQ) * ‖(f : ℝ → EuclideanSpace ℝ (Fin n)) p.2‖)
      (unitMeasure.prod unitMeasure) :=
    ((hf2.integrable one_le_two).norm.const_mul (MP * MQ)).comp_snd unitMeasure
  refine hprod.mono'
    ((((poly2_eval_fst_continuous P s).measurable.comp measurable_fst).aestronglyMeasurable.mul
      (poly2_measurable Q).aestronglyMeasurable).mul
      ((continuous_euclid_coord l).comp_aestronglyMeasurable
        hf2.aestronglyMeasurable).comp_snd) ?_
  filter_upwards [ae_prod_mem_Icc] with p ⟨hp1, hp2⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |evalPoly2 P s p.1| * |evalPoly2 Q p.1 p.2| *
        |(f : ℝ → EuclideanSpace ℝ (Fin n)) p.2 l|
      ≤ MP * MQ * ‖(f : ℝ → EuclideanSpace ℝ (Fin n)) p.2‖ := by
        gcongr
        · exact hMP s hs p.1 hp1
        · exact hMQ p.1 hp1 p.2 hp2
        · exact coord_abs_le_norm _ l

lemma integrable_comp_volterra_left {n : ℕ} (P Q : Polynomial (Polynomial ℝ))
    (f : L2Vec n) (l : Fin n) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    Integrable (fun ξ => evalPoly2 P s ξ *
      ∫ θ in Set.Ioc (-1 : ℝ) ξ, evalPoly2 Q ξ θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l)
      unitMeasure := by
  have hint_p : Integrable (fun p : ℝ × ℝ => Set.indicator (Set.Ioc (-1 : ℝ) p.1)
      (fun θ => evalPoly2 P s p.1 * evalPoly2 Q p.1 θ *
        (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) p.2)
      (unitMeasure.prod unitMeasure) :=
    ((integrable_prod_poly_poly_coord P Q f l s hs).indicator measurableSet_volterra_left).congr
      (ae_of_all _ fun p => by
        by_cases hp : p.2 ∈ Set.Ioc (-1 : ℝ) p.1
        · dsimp only
          rw [Set.indicator_of_mem hp,
            Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 ∈ Set.Ioc (-1 : ℝ) p.1} from hp)]
        · dsimp only
          rw [Set.indicator_of_notMem hp,
            Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 ∈ Set.Ioc (-1 : ℝ) p.1} from hp)])
  refine hint_p.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
  rw [vol_restrict_ioc_left hξ, ← integral_const_mul, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  by_cases hθ : θ ∈ Set.Ioc (-1 : ℝ) ξ
  · simp only [Set.indicator_of_mem hθ]; ring
  · simp only [Set.indicator_of_notMem hθ]

lemma integrable_comp_volterra_right {n : ℕ} (P Q : Polynomial (Polynomial ℝ))
    (f : L2Vec n) (l : Fin n) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    Integrable (fun ξ => evalPoly2 P s ξ *
      ∫ θ in Set.Ioc ξ 0, evalPoly2 Q ξ θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l)
      unitMeasure := by
  have hint_p : Integrable (fun p : ℝ × ℝ => Set.indicator (Set.Ioc p.1 0)
      (fun θ => evalPoly2 P s p.1 * evalPoly2 Q p.1 θ *
        (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) p.2)
      (unitMeasure.prod unitMeasure) :=
    ((integrable_prod_poly_poly_coord P Q f l s hs).indicator measurableSet_volterra_right).congr
      (ae_of_all _ fun p => by
        by_cases hp : p.2 ∈ Set.Ioc p.1 0
        · dsimp only
          rw [Set.indicator_of_mem hp,
            Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 ∈ Set.Ioc p.1 0} from hp)]
        · dsimp only
          rw [Set.indicator_of_notMem hp,
            Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 ∈ Set.Ioc p.1 0} from hp)])
  refine hint_p.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
  rw [vol_restrict_ioc_right hξ, ← integral_const_mul, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  by_cases hθ : θ ∈ Set.Ioc ξ 0
  · simp only [Set.indicator_of_mem hθ]; ring
  · simp only [Set.indicator_of_notMem hθ]

private lemma comp_fubini_gen {n : ℕ} (P Q : Polynomial (Polynomial ℝ))
    (f : L2Vec n) (l : Fin n) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0)
    (S₁ S₂ : ℝ → Set ℝ)
    (hS₁_meas : MeasurableSet {p : ℝ × ℝ | p.2 ∈ S₁ p.1})
    (hS₂_meas : MeasurableSet {p : ℝ × ℝ | p.2 ∈ S₂ p.1})
    (hS₁_sub : ∀ ξ ∈ Set.Icc (-1 : ℝ) 0, S₁ ξ ⊆ Set.Icc (-1 : ℝ) 0)
    (hS₂_sub : ∀ θ ∈ Set.Icc (-1 : ℝ) 0, S₂ θ ⊆ Set.Icc (-1 : ℝ) 0)
    (hiff : ∀ ξ ∈ Set.Icc (-1 : ℝ) 0, ∀ θ ∈ Set.Icc (-1 : ℝ) 0,
      ξ ≠ -1 → θ ≠ -1 → ξ ≠ θ → ξ ≠ s → θ ≠ s → (θ ∈ S₁ ξ ↔ ξ ∈ S₂ θ)) :
    (∫ ξ, evalPoly2 P s ξ *
      (∫ θ in S₁ ξ, evalPoly2 Q ξ θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) ∂unitMeasure) =
    (∫ θ, (∫ ξ in S₂ θ, evalPoly2 P s ξ * evalPoly2 Q ξ θ) *
      (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l ∂unitMeasure) := by
  have hint_p : Integrable
      (fun p : ℝ × ℝ => Set.indicator (S₁ p.1)
        (fun θ => evalPoly2 P s p.1 * evalPoly2 Q p.1 θ *
          (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) p.2)
      (unitMeasure.prod unitMeasure) :=
    ((integrable_prod_poly_poly_coord P Q f l s hs).indicator hS₁_meas).congr
      (ae_of_all _ fun p => by
        by_cases hp : p.2 ∈ S₁ p.1
        · dsimp only
          rw [Set.indicator_of_mem hp,
            Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.2 ∈ S₁ p.1} from hp)]
        · dsimp only
          rw [Set.indicator_of_notMem hp,
            Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.2 ∈ S₁ p.1} from hp)])
  have hae_icc : ∀ᵐ x ∂unitMeasure, x ∈ Set.Icc (-1 : ℝ) 0 := by
    rw [unitMeasure_def, unitIntervalNeg_def]; exact ae_restrict_mem measurableSet_Icc
  have h1 : (∫ ξ, evalPoly2 P s ξ *
      (∫ θ in S₁ ξ, evalPoly2 Q ξ θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) ∂unitMeasure) =
      ∫ ξ, ∫ θ, Set.indicator (S₁ ξ)
        (fun θ => evalPoly2 P s ξ * evalPoly2 Q ξ θ *
          (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) θ ∂unitMeasure ∂unitMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hae_icc] with ξ hξ
    have hS₁_ξ : MeasurableSet (S₁ ξ) := hS₁_meas.preimage (measurable_const.prodMk measurable_id)
    have hrest : MeasureTheory.volume.restrict (S₁ ξ) = unitMeasure.restrict (S₁ ξ) := by
      rw [unitMeasure_def, unitIntervalNeg_def, Measure.restrict_restrict hS₁_ξ]
      congr 1; exact (Set.inter_eq_left.mpr (hS₁_sub ξ hξ)).symm
    rw [hrest, ← integral_const_mul, ← integral_indicator hS₁_ξ]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    by_cases hθ : θ ∈ S₁ ξ
    · simp only [Set.indicator_of_mem hθ]; ring
    · simp only [Set.indicator_of_notMem hθ]
  have h2 : (∫ θ, (∫ ξ in S₂ θ, evalPoly2 P s ξ * evalPoly2 Q ξ θ) *
      (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l ∂unitMeasure) =
      ∫ θ, ∫ ξ, Set.indicator (S₂ θ)
        (fun ξ => evalPoly2 P s ξ * evalPoly2 Q ξ θ *
          (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) ξ ∂unitMeasure ∂unitMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hae_icc] with θ hθ
    have hS₂_θ : MeasurableSet (S₂ θ) := hS₂_meas.preimage (measurable_const.prodMk measurable_id)
    have hrest : MeasureTheory.volume.restrict (S₂ θ) = unitMeasure.restrict (S₂ θ) := by
      rw [unitMeasure_def, unitIntervalNeg_def, Measure.restrict_restrict hS₂_θ]
      congr 1; exact (Set.inter_eq_left.mpr (hS₂_sub θ hθ)).symm
    rw [hrest, ← integral_mul_const, ← integral_indicator hS₂_θ]
  rw [h1, h2, MeasureTheory.integral_integral_swap hint_p]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, unitMeasure_ne_pt (-1),
    unitMeasure_ne_pt s] with θ hθ hθm1 hθs
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, unitMeasure_ne_pt (-1),
    unitMeasure_ne_pt θ, unitMeasure_ne_pt s] with ξ hξ hξm1 hξθ hξs
  have hmem_iff := hiff ξ hξ θ hθ hξm1 hθm1 hξθ hξs hθs
  by_cases hmem : θ ∈ S₁ ξ
  · simp [hmem, hmem_iff.mp hmem]
  · simp [hmem, mt hmem_iff.mpr hmem]

lemma comp_fubini_Q1_R1 {n : ℕ} (q : Polynomial ℝ) (r : Polynomial (Polynomial ℝ))
    (f : L2Vec n) (l : Fin n) :
    (∫ ξ, q.eval ξ * (∫ θ in Set.Ioc (-1 : ℝ) ξ,
      evalPoly2 r ξ θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) ∂unitMeasure) =
    ∫ θ, (∫ ξ in θ..(0 : ℝ), q.eval ξ * evalPoly2 r ξ θ) *
      (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l ∂unitMeasure := by
  have h := comp_fubini_gen (liftPolySnd q) r f l (s := 0) (by norm_num)
    (fun ξ => Set.Ioc (-1 : ℝ) ξ) (fun θ => Set.Ioc θ 0)
    measurableSet_volterra_left measurableSet_volterra_right
    (fun ξ hξ => Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hξ.2))
    (fun θ hθ => Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hθ.1))
    (fun ξ hξ θ hθ _ hθm1 hξθ _ _ => by
      simp only [Set.mem_Ioc] at hξ hθ ⊢
      exact ⟨fun ⟨_, hθξ⟩ => ⟨lt_of_le_of_ne hθξ hξθ.symm, hξ.2⟩,
        fun ⟨hθξ, _⟩ => ⟨lt_of_le_of_ne hθ.1 hθm1.symm, le_of_lt hθξ⟩⟩)
  simp only [evalPoly2_liftPolySnd] at h; rw [h]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  rw [intervalIntegral.integral_of_le hθ.2]

lemma comp_fubini_Q1_R2 {n : ℕ} (q : Polynomial ℝ) (r : Polynomial (Polynomial ℝ))
    (f : L2Vec n) (l : Fin n) :
    (∫ ξ, q.eval ξ * (∫ θ in Set.Ioc ξ 0,
      evalPoly2 r ξ θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) ∂unitMeasure) =
    ∫ θ, (∫ ξ in (-1 : ℝ)..θ, q.eval ξ * evalPoly2 r ξ θ) *
      (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l ∂unitMeasure := by
  have h := comp_fubini_gen (liftPolySnd q) r f l (s := 0) (by norm_num)
    (fun ξ => Set.Ioc ξ 0) (fun θ => Set.Ioc (-1 : ℝ) θ)
    measurableSet_volterra_right measurableSet_volterra_left
    (fun ξ hξ => Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hξ.1))
    (fun θ hθ => Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hθ.2))
    (fun ξ hξ θ hθ hξm1 _ hξθ _ _ => by
      simp only [Set.mem_Ioc] at hξ hθ ⊢
      exact ⟨fun ⟨hξθ', _⟩ => ⟨lt_of_le_of_ne hξ.1 hξm1.symm, le_of_lt hξθ'⟩,
        fun ⟨_, hξθ'⟩ => ⟨lt_of_le_of_ne hξθ' hξθ, hθ.2⟩⟩)
  simp only [evalPoly2_liftPolySnd] at h; rw [h]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  rw [intervalIntegral.integral_of_le hθ.1]

private lemma comp_fubini_volterra {n : ℕ} (P Q : Polynomial (Polynomial ℝ))
    (f : L2Vec n) (l : Fin n) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0)
    (A : Set ℝ) (B : ℝ → Set ℝ) (C₁ C₂ : ℝ → Set ℝ)
    (u₁ v₁ u₂ v₂ : Polynomial (Polynomial ℝ))
    (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Set.Icc (-1 : ℝ) 0)
    (hB_meas : MeasurableSet {p : ℝ × ℝ | p.2 ∈ B p.1})
    (hC₁_meas : MeasurableSet {p : ℝ × ℝ | p.2 ∈ C₁ p.1})
    (hC₂_meas : MeasurableSet {p : ℝ × ℝ | p.2 ∈ C₂ p.1})
    (hB_sub : ∀ ξ ∈ A, B ξ ⊆ Set.Icc (-1 : ℝ) 0)
    (hC₁_sub : ∀ θ ∈ Set.Ioc (-1 : ℝ) s, C₁ θ ⊆ Set.Icc (-1 : ℝ) 0)
    (hC₂_sub : ∀ θ ∈ Set.Ioc s 0, C₂ θ ⊆ Set.Icc (-1 : ℝ) 0)
    (hC₁_int : ∀ θ ∈ Set.Ioc (-1 : ℝ) s,
      (∫ ξ in C₁ θ, evalPoly2 P s ξ * evalPoly2 Q ξ θ) =
      ∫ ξ in (evalPoly2 u₁ s θ)..(evalPoly2 v₁ s θ), evalPoly2 P s ξ * evalPoly2 Q ξ θ)
    (hC₂_int : ∀ θ ∈ Set.Ioc s 0,
      (∫ ξ in C₂ θ, evalPoly2 P s ξ * evalPoly2 Q ξ θ) =
      ∫ ξ in (evalPoly2 u₂ s θ)..(evalPoly2 v₂ s θ), evalPoly2 P s ξ * evalPoly2 Q ξ θ)
    (hiff : ∀ ξ ∈ Set.Icc (-1 : ℝ) 0, ∀ θ ∈ Set.Icc (-1 : ℝ) 0,
      ξ ≠ -1 → θ ≠ -1 → ξ ≠ θ → ξ ≠ s → θ ≠ s →
      ((ξ ∈ A ∧ θ ∈ B ξ) ↔
        ((θ ∈ Set.Ioc (-1 : ℝ) s ∧ ξ ∈ C₁ θ) ∨ (θ ∈ Set.Ioc s 0 ∧ ξ ∈ C₂ θ)))) :
    (∫ ξ in A, evalPoly2 P s ξ *
      ∫ θ in B ξ, evalPoly2 Q ξ θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) =
    (∫ θ in Set.Ioc (-1 : ℝ) s,
      (∫ ξ in (evalPoly2 u₁ s θ)..(evalPoly2 v₁ s θ), evalPoly2 P s ξ * evalPoly2 Q ξ θ) *
      (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) +
    (∫ θ in Set.Ioc s 0,
      (∫ ξ in (evalPoly2 u₂ s θ)..(evalPoly2 v₂ s θ), evalPoly2 P s ξ * evalPoly2 Q ξ θ) *
      (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) := by
  classical
  have hrestA : MeasureTheory.volume.restrict A = unitMeasure.restrict A := by
    rw [unitMeasure_def, unitIntervalNeg_def, Measure.restrict_restrict hA_meas]
    congr 1; exact (Set.inter_eq_left.mpr hA_sub).symm
  have h1 : (∫ ξ in A, evalPoly2 P s ξ *
      ∫ θ in B ξ, evalPoly2 Q ξ θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) =
      ∫ ξ, evalPoly2 P s ξ *
        (∫ θ in (if ξ ∈ A then B ξ else ∅),
          evalPoly2 Q ξ θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) ∂unitMeasure := by
    rw [hrestA, ← integral_indicator hA_meas]
    have hfun : (Set.indicator A fun ξ => evalPoly2 P s ξ *
        ∫ θ in B ξ, evalPoly2 Q ξ θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) =
        fun ξ => evalPoly2 P s ξ *
          (∫ θ in (if ξ ∈ A then B ξ else ∅),
            evalPoly2 Q ξ θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) := by
      funext ξ
      by_cases hξ : ξ ∈ A
      · simp only [Set.indicator_of_mem hξ, hξ, ite_true]
      · simp only [Set.indicator_of_notMem hξ, hξ, ite_false,
          Measure.restrict_empty, integral_zero_measure, mul_zero]
    rw [hfun]
  let S₂ : ℝ → Set ℝ := fun θ =>
    if θ ∈ Set.Ioc (-1 : ℝ) s then C₁ θ else if θ ∈ Set.Ioc s 0 then C₂ θ else ∅
  have h2 : (∫ θ in Set.Ioc (-1 : ℝ) s,
      (∫ ξ in (evalPoly2 u₁ s θ)..(evalPoly2 v₁ s θ), evalPoly2 P s ξ * evalPoly2 Q ξ θ) *
      (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) +
    (∫ θ in Set.Ioc s 0,
      (∫ ξ in (evalPoly2 u₂ s θ)..(evalPoly2 v₂ s θ), evalPoly2 P s ξ * evalPoly2 Q ξ θ) *
      (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) =
      ∫ θ, (∫ ξ in S₂ θ, evalPoly2 P s ξ * evalPoly2 Q ξ θ) *
        (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l ∂unitMeasure := by
    rw [vol_restrict_ioc_left hs, vol_restrict_ioc_right hs,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
      ← integral_add]
    · refine integral_congr_ae (ae_of_all _ fun θ => ?_)
      dsimp only [S₂]
      by_cases hθ1 : θ ∈ Set.Ioc (-1 : ℝ) s
      · have hθ2 : θ ∉ Set.Ioc s 0 :=
          fun h => not_lt_of_ge (Set.mem_Ioc.mp hθ1).2 (Set.mem_Ioc.mp h).1
        simp [hθ1, hθ2, hC₁_int θ hθ1]
      · simp only [hθ1, Set.indicator_of_notMem, not_false_eq_true, zero_add, ite_false]
        by_cases hθ2 : θ ∈ Set.Ioc s 0
        · simp [hθ2, hC₂_int θ hθ2]
        · simp [hθ2]
    · exact ((integrable_unit_poly2_coord (volterraKernelProd P Q u₁ v₁) f l s hs).congr
        (ae_of_all _ fun θ => by
          dsimp only; rw [evalPoly2_volterraKernelProd])).indicator measurableSet_Ioc
    · exact ((integrable_unit_poly2_coord (volterraKernelProd P Q u₂ v₂) f l s hs).congr
        (ae_of_all _ fun θ => by
          dsimp only; rw [evalPoly2_volterraKernelProd])).indicator measurableSet_Ioc
  rw [h1, h2]
  refine comp_fubini_gen P Q f l hs _ S₂ ?_ ?_ ?_ ?_ ?_
  · have hm : MeasurableSet ((Prod.fst ⁻¹' A) ∩ {p : ℝ × ℝ | p.2 ∈ B p.1}) :=
      (hA_meas.preimage measurable_fst).inter hB_meas
    convert hm using 1; ext p; by_cases hp : p.1 ∈ A <;> simp [hp]
  · have hm : MeasurableSet
        (((Prod.fst ⁻¹' Set.Ioc (-1 : ℝ) s) ∩ {p : ℝ × ℝ | p.2 ∈ C₁ p.1}) ∪
         ((Prod.fst ⁻¹' Set.Ioc s 0) ∩ {p : ℝ × ℝ | p.2 ∈ C₂ p.1})) :=
      ((measurableSet_Ioc.preimage measurable_fst).inter hC₁_meas).union
      ((measurableSet_Ioc.preimage measurable_fst).inter hC₂_meas)
    convert hm using 1; ext p; dsimp only [S₂]
    by_cases hp1 : p.1 ∈ Set.Ioc (-1 : ℝ) s
    · have hp2 : p.1 ∉ Set.Ioc s 0 :=
        fun h => not_lt_of_ge (Set.mem_Ioc.mp hp1).2 (Set.mem_Ioc.mp h).1
      simp only [hp1, hp2, ite_true, ite_false, Set.mem_union, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_ofPred_eq, true_and, false_and, or_false]
    · by_cases hp2 : p.1 ∈ Set.Ioc s 0 <;>
        simp only [hp1, hp2, ite_true, ite_false, Set.mem_union, Set.mem_inter_iff,
          Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          true_and, false_and, or_false, false_or]
  · intro ξ _; by_cases h : ξ ∈ A
    · simp only [h, ite_true]; exact hB_sub ξ h
    · simp only [h, ite_false, Set.empty_subset]
  · intro θ _; dsimp only [S₂]
    by_cases h1' : θ ∈ Set.Ioc (-1 : ℝ) s
    · simp only [h1', ite_true]; exact hC₁_sub θ h1'
    · by_cases h2' : θ ∈ Set.Ioc s 0
      · simp only [h1', h2', ite_false, ite_true]; exact hC₂_sub θ h2'
      · simp only [h1', h2', ite_false, Set.empty_subset]
  · intro ξ hξ θ hθ hξm1 hθm1 hξθ hξs hθs; dsimp only [S₂]
    have h0 := hiff ξ hξ θ hθ hξm1 hθm1 hξθ hξs hθs
    by_cases hξA : ξ ∈ A
    · by_cases hθ1 : θ ∈ Set.Ioc (-1 : ℝ) s
      · have hθ2 : θ ∉ Set.Ioc s 0 :=
          fun h => not_lt_of_ge (Set.mem_Ioc.mp hθ1).2 (Set.mem_Ioc.mp h).1
        simp only [hξA, hθ1, hθ2, ite_true, ite_false, true_and, false_and, or_false] at h0 ⊢
        exact h0
      · by_cases hθ2 : θ ∈ Set.Ioc s 0
        · simp only [hξA, hθ1, hθ2, ite_true, ite_false, true_and, false_and, false_or] at h0 ⊢
          exact h0
        · simp only [hξA, hθ1, hθ2, ite_true, ite_false, Set.mem_empty_iff_false,
            true_and, false_and, false_or] at h0 ⊢
          exact h0
    · by_cases hθ1 : θ ∈ Set.Ioc (-1 : ℝ) s
      · have hθ2 : θ ∉ Set.Ioc s 0 :=
          fun h => not_lt_of_ge (Set.mem_Ioc.mp hθ1).2 (Set.mem_Ioc.mp h).1
        simp only [hξA, hθ1, hθ2, ite_true, ite_false, true_and, false_and, or_false] at h0 ⊢
        exact h0
      · by_cases hθ2 : θ ∈ Set.Ioc s 0
        · simp only [hξA, hθ1, hθ2, ite_true, ite_false, true_and, false_and, false_or] at h0 ⊢
          exact h0
        · simp only [hξA, hθ1, hθ2, ite_false, Set.mem_empty_iff_false]

private lemma integral_measure_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (μ : Measure ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_sum s f μ fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

lemma setIntegral_sum_poly2_mul_coord {n q : ℕ}
    (R : Fin q → Polynomial (Polynomial ℝ)) (f : L2Vec n) (l : Fin n)
    {S : Set ℝ} (hS : S ⊆ Set.Icc (-1 : ℝ) 0) (hS_meas : MeasurableSet S)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 0) :
    (∑ k : Fin q, ∫ θ in S, evalPoly2 (R k) t θ *
      (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) =
    ∫ θ in S, (∑ k : Fin q, evalPoly2 (R k) t θ) *
      (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l := by
  have hrest : MeasureTheory.volume.restrict S = unitMeasure.restrict S := by
    rw [unitMeasure_def, unitIntervalNeg_def, Measure.restrict_restrict hS_meas]
    congr 1; exact (Set.inter_eq_left.mpr hS).symm
  rw [hrest, ← integral_measure_sum _ _ _ fun k _ =>
    (integrable_unit_poly2_coord (R k) f l t ht).restrict]
  exact integral_congr_ae (ae_of_all _ fun _ => by simp only [Finset.sum_mul])

private lemma setIntegral_add_fun {f g : ℝ → ℝ} {S : Set ℝ} {μ : Measure ℝ}
    (hf : Integrable f (μ.restrict S)) (hg : Integrable g (μ.restrict S)) :
    (∫ θ in S, (f θ + g θ) ∂μ) = (∫ θ in S, f θ ∂μ) + (∫ θ in S, g θ ∂μ) :=
  integral_add hf hg

lemma setIntegral_sum6_mul_coord {n : ℕ}
    (R₁ R₂ R₃ R₄ R₅ R₆ : Polynomial (Polynomial ℝ)) (f : L2Vec n) (l : Fin n)
    {S : Set ℝ} (hS : S ⊆ Set.Icc (-1 : ℝ) 0) (hS_meas : MeasurableSet S)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 0) :
    (∫ θ in S, (evalPoly2 R₁ t θ + evalPoly2 R₂ t θ + evalPoly2 R₃ t θ +
      evalPoly2 R₄ t θ + evalPoly2 R₅ t θ + evalPoly2 R₆ t θ) *
      (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) =
    (∫ θ in S, evalPoly2 R₁ t θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) +
    (∫ θ in S, evalPoly2 R₂ t θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) +
    (∫ θ in S, evalPoly2 R₃ t θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) +
    (∫ θ in S, evalPoly2 R₄ t θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) +
    (∫ θ in S, evalPoly2 R₅ t θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) +
    (∫ θ in S, evalPoly2 R₆ t θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) := by
  have hrest : MeasureTheory.volume.restrict S = unitMeasure.restrict S := by
    rw [unitMeasure_def, unitIntervalNeg_def, Measure.restrict_restrict hS_meas]
    congr 1; exact (Set.inter_eq_left.mpr hS).symm
  let g : Polynomial (Polynomial ℝ) → ℝ → ℝ := fun R θ =>
    evalPoly2 R t θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l
  have hi (R : Polynomial (Polynomial ℝ)) : Integrable (g R) (unitMeasure.restrict S) :=
    (integrable_unit_poly2_coord R f l t ht).restrict
  rw [hrest]
  simp only [add_mul]
  have h6 : (∫ θ in S, (g R₁ θ + g R₂ θ + g R₃ θ + g R₄ θ + g R₅ θ + g R₆ θ) ∂unitMeasure) =
      (∫ θ in S, (g R₁ θ + g R₂ θ + g R₃ θ + g R₄ θ + g R₅ θ) ∂unitMeasure) +
      (∫ θ in S, g R₆ θ ∂unitMeasure) :=
    integral_add (((((hi R₁).add (hi R₂)).add (hi R₃)).add (hi R₄)).add (hi R₅)) (hi R₆)
  have h5 : (∫ θ in S, (g R₁ θ + g R₂ θ + g R₃ θ + g R₄ θ + g R₅ θ) ∂unitMeasure) =
      (∫ θ in S, (g R₁ θ + g R₂ θ + g R₃ θ + g R₄ θ) ∂unitMeasure) +
      (∫ θ in S, g R₅ θ ∂unitMeasure) :=
    integral_add ((((hi R₁).add (hi R₂)).add (hi R₃)).add (hi R₄)) (hi R₅)
  have h4 : (∫ θ in S, (g R₁ θ + g R₂ θ + g R₃ θ + g R₄ θ) ∂unitMeasure) =
      (∫ θ in S, (g R₁ θ + g R₂ θ + g R₃ θ) ∂unitMeasure) +
      (∫ θ in S, g R₄ θ ∂unitMeasure) :=
    integral_add (((hi R₁).add (hi R₂)).add (hi R₃)) (hi R₄)
  have h3 : (∫ θ in S, (g R₁ θ + g R₂ θ + g R₃ θ) ∂unitMeasure) =
      (∫ θ in S, (g R₁ θ + g R₂ θ) ∂unitMeasure) +
      (∫ θ in S, g R₃ θ ∂unitMeasure) :=
    integral_add ((hi R₁).add (hi R₂)) (hi R₃)
  have h2 : (∫ θ in S, (g R₁ θ + g R₂ θ) ∂unitMeasure) =
      (∫ θ in S, g R₁ θ ∂unitMeasure) + (∫ θ in S, g R₂ θ ∂unitMeasure) :=
    integral_add (hi R₁) (hi R₂)
  dsimp only [g] at h6 h5 h4 h3 h2
  linarith

private lemma comp_bot_volterra_left {n : ℕ} (P Q₁ Q₂ : Polynomial (Polynomial ℝ))
    (f : L2Vec n) (l : Fin n) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    (∫ ξ in Set.Ioc (-1 : ℝ) s, evalPoly2 P s ξ *
      ∫ θ in Set.Ioc (-1 : ℝ) ξ, evalPoly2 Q₁ ξ θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) +
    (∫ ξ in Set.Ioc (-1 : ℝ) s, evalPoly2 P s ξ *
      ∫ θ in Set.Ioc ξ 0, evalPoly2 Q₂ ξ θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) =
    (∫ θ in Set.Ioc (-1 : ℝ) s,
      (∫ ξ in θ..s, evalPoly2 P s ξ * evalPoly2 Q₁ ξ θ) *
      (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) +
    (∫ θ in Set.Ioc (-1 : ℝ) s,
      (∫ ξ in (-1 : ℝ)..θ, evalPoly2 P s ξ * evalPoly2 Q₂ ξ θ) *
      (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) +
    (∫ θ in Set.Ioc s 0,
      (∫ ξ in (-1 : ℝ)..s, evalPoly2 P s ξ * evalPoly2 Q₂ ξ θ) *
      (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) := by
  have h1 := comp_fubini_volterra P Q₁ f l hs (Set.Ioc (-1 : ℝ) s)
    (fun ξ => Set.Ioc (-1 : ℝ) ξ) (fun θ => Set.Ioc θ s) (fun _ => ∅)
    (Polynomial.C Polynomial.X) Polynomial.X 0 0 measurableSet_Ioc
    (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hs.2))
    measurableSet_volterra_left
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))
    (by simp)
    (fun ξ hξ => Set.Ioc_subset_Icc_self.trans
      (Set.Icc_subset_Icc_right (le_trans hξ.2 hs.2)))
    (fun θ hθ => Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (le_of_lt hθ.1) hs.2))
    (fun _ _ => by simp)
    (fun θ hθ => by
      simp only [evalPoly2_eq, Polynomial.eval_X, Polynomial.eval_C]
      exact (intervalIntegral.integral_of_le (Set.mem_Ioc.mp hθ).2).symm)
    (fun θ hθ => by
      simp only [evalPoly2_zero, intervalIntegral.integral_same,
        Measure.restrict_empty, integral_zero_measure])
    (fun ξ hξ θ hθ _ hθm1 hξθ hξs _ => by
      simp only [Set.mem_Ioc, Set.mem_empty_iff_false, and_false, or_false]
        at hs hξ hθ ⊢
      constructor
      · rintro ⟨⟨_, hξs'⟩, ⟨_, hθξ⟩⟩
        exact ⟨⟨lt_of_le_of_ne hθ.1 hθm1.symm, le_trans hθξ hξs'⟩,
          ⟨lt_of_le_of_ne hθξ hξθ.symm, hξs'⟩⟩
      · rintro ⟨⟨_, hθs'⟩, ⟨hθξ, hξs'⟩⟩
        exact ⟨⟨lt_of_le_of_ne hξ.1 (by linarith), hξs'⟩,
          ⟨lt_of_le_of_ne hθ.1 hθm1.symm, le_of_lt hθξ⟩⟩)
  have h2 := comp_fubini_volterra P Q₂ f l hs (Set.Ioc (-1 : ℝ) s)
    (fun ξ => Set.Ioc ξ 0) (fun θ => Set.Ioc (-1 : ℝ) θ) (fun _ => Set.Ioc (-1 : ℝ) s)
    (Polynomial.C (Polynomial.C (-1 : ℝ))) (Polynomial.C Polynomial.X)
    (Polynomial.C (Polynomial.C (-1 : ℝ))) Polynomial.X
    measurableSet_Ioc (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hs.2))
    measurableSet_volterra_right measurableSet_volterra_left
    (measurableSet_Ioc.preimage measurable_snd)
    (fun ξ hξ => Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left (le_of_lt hξ.1)))
    (fun θ hθ => Set.Ioc_subset_Icc_self.trans
      (Set.Icc_subset_Icc_right (le_trans hθ.2 hs.2)))
    (fun _ _ => Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hs.2))
    (fun θ hθ => by
      simp only [evalPoly2_eq, Polynomial.eval_X, Polynomial.eval_C]
      exact (intervalIntegral.integral_of_le (le_of_lt (Set.mem_Ioc.mp hθ).1)).symm)
    (fun _ _ => by
      simp only [evalPoly2_eq, Polynomial.eval_X, Polynomial.eval_C]
      exact (intervalIntegral.integral_of_le hs.1).symm)
    (fun ξ hξ θ hθ hξm1 _ hξθ _ hθs => by
      simp only [Set.mem_Ioc] at hs hξ hθ ⊢
      constructor
      · rintro ⟨⟨hξ1, hξs'⟩, ⟨hξθ', _⟩⟩
        by_cases hθs' : θ ≤ s
        · exact Or.inl ⟨⟨lt_of_le_of_ne hθ.1 (by linarith), hθs'⟩,
            ⟨lt_of_le_of_ne (le_of_lt hξ1) hξm1.symm, le_of_lt hξθ'⟩⟩
        · exact Or.inr ⟨⟨not_le.mp hθs', hθ.2⟩,
            ⟨lt_of_le_of_ne (le_of_lt hξ1) hξm1.symm, hξs'⟩⟩
      · rintro (⟨⟨_, hθs'⟩, ⟨hξ1, hξθ'⟩⟩ | ⟨⟨hsθ, _⟩, ⟨hξ1, hξs'⟩⟩)
        · exact ⟨⟨hξ1, le_trans hξθ' hθs'⟩,
            ⟨lt_of_le_of_ne hξθ' hξθ, hθ.2⟩⟩
        · exact ⟨⟨hξ1, hξs'⟩, ⟨lt_of_le_of_ne (le_trans hξs' hsθ.le) (by linarith), hθ.2⟩⟩)
  have h1' : (∫ ξ in Set.Ioc (-1 : ℝ) s, evalPoly2 P s ξ *
      ∫ θ in Set.Ioc (-1 : ℝ) ξ, evalPoly2 Q₁ ξ θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) =
      ∫ θ in Set.Ioc (-1 : ℝ) s,
        (∫ ξ in θ..s, evalPoly2 P s ξ * evalPoly2 Q₁ ξ θ) *
          (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l := by
    rw [h1]
    have hzero : (∫ θ in Set.Ioc s 0,
        (∫ ξ in evalPoly2 (0 : Polynomial (Polynomial ℝ)) s θ..
            evalPoly2 (0 : Polynomial (Polynomial ℝ)) s θ,
          evalPoly2 P s ξ * evalPoly2 Q₁ ξ θ) *
        (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) = 0 := by
      simp [intervalIntegral.integral_same]
    rw [hzero, add_zero]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    rw [show evalPoly2 (Polynomial.C Polynomial.X) s θ = θ by simp [evalPoly2_eq],
      show evalPoly2 Polynomial.X s θ = s by simp [evalPoly2_eq]]
  have h2' : (∫ ξ in Set.Ioc (-1 : ℝ) s, evalPoly2 P s ξ *
      ∫ θ in Set.Ioc ξ 0, evalPoly2 Q₂ ξ θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) =
      (∫ θ in Set.Ioc (-1 : ℝ) s,
        (∫ ξ in (-1 : ℝ)..θ, evalPoly2 P s ξ * evalPoly2 Q₂ ξ θ) *
          (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) +
      (∫ θ in Set.Ioc s 0,
        (∫ ξ in (-1 : ℝ)..s, evalPoly2 P s ξ * evalPoly2 Q₂ ξ θ) *
          (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) := by
    rw [h2]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      rw [show evalPoly2 (Polynomial.C (Polynomial.C (-1 : ℝ))) s θ = -1 by simp [evalPoly2_eq],
        show evalPoly2 (Polynomial.C Polynomial.X) s θ = θ by simp [evalPoly2_eq]]
    · refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      rw [show evalPoly2 (Polynomial.C (Polynomial.C (-1 : ℝ))) s θ = -1 by simp [evalPoly2_eq],
        show evalPoly2 Polynomial.X s θ = s by simp [evalPoly2_eq]]
  rw [h1', h2']
  ring

private lemma comp_bot_volterra_right {n : ℕ} (P Q₁ Q₂ : Polynomial (Polynomial ℝ))
    (f : L2Vec n) (l : Fin n) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    (∫ ξ in Set.Ioc s 0, evalPoly2 P s ξ *
      ∫ θ in Set.Ioc (-1 : ℝ) ξ, evalPoly2 Q₁ ξ θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) +
    (∫ ξ in Set.Ioc s 0, evalPoly2 P s ξ *
      ∫ θ in Set.Ioc ξ 0, evalPoly2 Q₂ ξ θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) =
    (∫ θ in Set.Ioc (-1 : ℝ) s,
      (∫ ξ in s..(0 : ℝ), evalPoly2 P s ξ * evalPoly2 Q₁ ξ θ) *
      (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) +
    (∫ θ in Set.Ioc s 0,
      (∫ ξ in θ..(0 : ℝ), evalPoly2 P s ξ * evalPoly2 Q₁ ξ θ) *
      (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) +
    (∫ θ in Set.Ioc s 0,
      (∫ ξ in s..θ, evalPoly2 P s ξ * evalPoly2 Q₂ ξ θ) *
      (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) := by
  have h1 := comp_fubini_volterra P Q₁ f l hs (Set.Ioc s 0)
    (fun ξ => Set.Ioc (-1 : ℝ) ξ) (fun _ => Set.Ioc s 0) (fun θ => Set.Ioc θ 0)
    Polynomial.X 0 (Polynomial.C Polynomial.X) 0 measurableSet_Ioc
    (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hs.1))
    measurableSet_volterra_left
    (measurableSet_Ioc.preimage measurable_snd)
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))
    (fun ξ hξ => Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hξ.2))
    (fun _ _ => Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hs.1))
    (fun θ hθ => Set.Ioc_subset_Icc_self.trans
      (Set.Icc_subset_Icc_left (b := 0) (le_trans hs.1 (le_of_lt hθ.1))))
    (fun _ _ => by
      simp only [evalPoly2_eq, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero]
      exact (intervalIntegral.integral_of_le hs.2).symm)
    (fun θ hθ => by
      simp only [evalPoly2_eq, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero]
      exact (intervalIntegral.integral_of_le (Set.mem_Ioc.mp hθ).2).symm)
    (fun ξ hξ θ hθ _ hθm1 hξθ _ hθs => by
      simp only [Set.mem_Ioc] at hs hξ hθ ⊢
      constructor
      · rintro ⟨⟨hsξ, hξ0⟩, ⟨_, hθξ⟩⟩
        by_cases hθs' : θ ≤ s
        · exact Or.inl ⟨⟨lt_of_le_of_ne hθ.1 hθm1.symm, hθs'⟩, ⟨hsξ, hξ0⟩⟩
        · exact Or.inr ⟨⟨not_le.mp hθs', hθ.2⟩, ⟨lt_of_le_of_ne hθξ hξθ.symm, hξ0⟩⟩
      · rintro (⟨⟨_, hθs'⟩, ⟨hsξ, hξ0⟩⟩ | ⟨⟨hsθ, _⟩, ⟨hθξ, hξ0⟩⟩)
        · exact ⟨⟨hsξ, hξ0⟩, ⟨lt_of_le_of_ne hθ.1 hθm1.symm, le_trans hθs' (le_of_lt hsξ)⟩⟩
        · exact ⟨⟨lt_trans hsθ hθξ, hξ0⟩,
            ⟨lt_of_le_of_ne hθ.1 hθm1.symm, le_of_lt hθξ⟩⟩)
  have h2 := comp_fubini_volterra P Q₂ f l hs (Set.Ioc s 0)
    (fun ξ => Set.Ioc ξ 0) (fun _ => ∅) (fun θ => Set.Ioc s θ)
    0 0 Polynomial.X (Polynomial.C Polynomial.X) measurableSet_Ioc
    (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hs.1))
    measurableSet_volterra_right
    (by simp)
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst))
    (fun ξ hξ => Set.Ioc_subset_Icc_self.trans
      (Set.Icc_subset_Icc_left (b := 0) (le_trans hs.1 (le_of_lt hξ.1))))
    (by simp)
    (fun θ hθ => Set.Ioc_subset_Icc_self.trans
      (Set.Icc_subset_Icc hs.1 hθ.2))
    (fun _ _ => by simp)
    (fun θ hθ => by
      simp only [evalPoly2_eq, Polynomial.eval_X, Polynomial.eval_C]
      exact (intervalIntegral.integral_of_le (le_of_lt (Set.mem_Ioc.mp hθ).1)).symm)
    (fun ξ hξ θ hθ _ _ hξθ hξs _ => by
      simp only [Set.mem_Ioc, Set.mem_empty_iff_false, and_false, false_or]
        at hs hξ hθ ⊢
      constructor
      · rintro ⟨⟨hsξ, _⟩, ⟨hξθ', hθ0⟩⟩
        exact ⟨⟨lt_trans hsξ hξθ', hθ0⟩, ⟨hsξ, le_of_lt hξθ'⟩⟩
      · rintro ⟨⟨_, hθ0⟩, ⟨hsξ, hξθ'⟩⟩
        exact ⟨⟨hsξ, le_trans hξθ' hθ0⟩, ⟨lt_of_le_of_ne hξθ' hξθ, hθ0⟩⟩)
  have h1' : (∫ ξ in Set.Ioc s 0, evalPoly2 P s ξ *
      ∫ θ in Set.Ioc (-1 : ℝ) ξ, evalPoly2 Q₁ ξ θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) =
      (∫ θ in Set.Ioc (-1 : ℝ) s,
        (∫ ξ in s..(0 : ℝ), evalPoly2 P s ξ * evalPoly2 Q₁ ξ θ) *
          (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) +
      (∫ θ in Set.Ioc s 0,
        (∫ ξ in θ..(0 : ℝ), evalPoly2 P s ξ * evalPoly2 Q₁ ξ θ) *
          (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) := by
    rw [h1]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      rw [show evalPoly2 Polynomial.X s θ = s by simp [evalPoly2_eq],
        show evalPoly2 (0 : Polynomial (Polynomial ℝ)) s θ = 0 by simp]
    · refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      rw [show evalPoly2 (Polynomial.C Polynomial.X) s θ = θ by simp [evalPoly2_eq],
        show evalPoly2 (0 : Polynomial (Polynomial ℝ)) s θ = 0 by simp]
  have h2' : (∫ ξ in Set.Ioc s 0, evalPoly2 P s ξ *
      ∫ θ in Set.Ioc ξ 0, evalPoly2 Q₂ ξ θ * (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) =
      ∫ θ in Set.Ioc s 0,
        (∫ ξ in s..θ, evalPoly2 P s ξ * evalPoly2 Q₂ ξ θ) *
          (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l := by
    rw [h2]
    have hzero : (∫ θ in Set.Ioc (-1 : ℝ) s,
        (∫ ξ in evalPoly2 (0 : Polynomial (Polynomial ℝ)) s θ..
            evalPoly2 (0 : Polynomial (Polynomial ℝ)) s θ,
          evalPoly2 P s ξ * evalPoly2 Q₂ ξ θ) *
        (f : ℝ → EuclideanSpace ℝ (Fin n)) θ l) = 0 := by
      simp [intervalIntegral.integral_same]
    rw [hzero, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    rw [show evalPoly2 Polynomial.X s θ = s by simp [evalPoly2_eq],
      show evalPoly2 (Polynomial.C Polynomial.X) s θ = θ by simp [evalPoly2_eq]]
  rw [h1', h2']

private lemma volterra_single_Q2_left (P : Polynomial (Polynomial ℝ)) (q : Polynomial ℝ)
    (c : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    (∫ ξ in Set.Ioc (-1 : ℝ) s, evalPoly2 P s ξ * (q.eval ξ * c)) =
      (poly2EvalSnd (volterraKernelProd P (swapPoly2 (liftPolySnd q))
        (Polynomial.C (Polynomial.C (-1))) Polynomial.X) 0).eval s * c := by
  rw [eval_poly2EvalSnd, evalPoly2_volterraKernelProd,
    show evalPoly2 (Polynomial.C (Polynomial.C (-1))) s 0 = -1 by
      simp [evalPoly2_eq],
    show evalPoly2 Polynomial.X s 0 = s by simp [evalPoly2_eq],
    intervalIntegral.integral_of_le hs.1, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ => ?_
  simp only [evalPoly2_swapPoly2, evalPoly2_liftPolySnd]; ring

private lemma volterra_single_Q2_right (P : Polynomial (Polynomial ℝ)) (q : Polynomial ℝ)
    (c : ℝ) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    (∫ ξ in Set.Ioc s 0, evalPoly2 P s ξ * (q.eval ξ * c)) =
      (poly2EvalSnd (volterraKernelProd P (swapPoly2 (liftPolySnd q))
        Polynomial.X 0) 0).eval s * c := by
  rw [eval_poly2EvalSnd, evalPoly2_volterraKernelProd,
    show evalPoly2 Polynomial.X s 0 = s by simp [evalPoly2_eq],
    show evalPoly2 (0 : Polynomial (Polynomial ℝ)) s 0 = 0 by simp,
    intervalIntegral.integral_of_le hs.2, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ => ?_
  simp only [evalPoly2_swapPoly2, evalPoly2_liftPolySnd]; ring

lemma bot_outer_R1_expand {k m n l : ℕ}
    (P : Polynomial (Polynomial ℝ)) (b : FourPIParams k l m n)
    (r : Fin l) (v : RL2 m n) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    (∫ ξ in Set.Ioc (-1 : ℝ) s, evalPoly2 P s ξ *
      ((b.toCLM v).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin l)) ξ r) =
    (∑ j : Fin m,
      (poly2EvalSnd (volterraKernelProd P (swapPoly2 (liftPolySnd (b.Q₂ r j)))
        (Polynomial.C (Polynomial.C (-1))) Polynomial.X) 0).eval s * v.ofLp.1.ofLp j) +
    (∑ j : Fin n, ∫ θ in Set.Ioc (-1 : ℝ) s,
      evalPoly2 (P * liftPolySnd (b.R₀ r j)) s θ *
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
    (∑ j : Fin n, ∫ θ in Set.Ioc (-1 : ℝ) s,
      evalPoly2 (volterraKernelProd P (b.R₁ r j) (Polynomial.C Polynomial.X) Polynomial.X) s θ *
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
    (∑ j : Fin n, ∫ θ in Set.Ioc (-1 : ℝ) s,
      evalPoly2 (volterraKernelProd P (b.R₂ r j)
        (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) s θ *
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
    (∑ j : Fin n, ∫ θ in Set.Ioc s 0,
      evalPoly2 (volterraKernelProd P (b.R₂ r j)
        (Polynomial.C (Polynomial.C (-1))) Polynomial.X) s θ *
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) := by
  have hrest := vol_restrict_ioc_left hs
  have hae := FourPIParams.toCLM_apply_snd_ae b v
  have hcongr : (∫ ξ in Set.Ioc (-1 : ℝ) s, evalPoly2 P s ξ *
      ((b.toCLM v).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin l)) ξ r) =
      ∫ ξ in Set.Ioc (-1 : ℝ) s,
        ((∑ j : Fin m, evalPoly2 P s ξ * ((b.Q₂ r j).eval ξ * v.ofLp.1.ofLp j)) +
         (∑ j : Fin n, evalPoly2 P s ξ *
           ((b.R₀ r j).eval ξ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) ξ j)) +
         (∑ j : Fin n, evalPoly2 P s ξ *
           ∫ θ in Set.Ioc (-1 : ℝ) ξ, evalPoly2 (b.R₁ r j) ξ θ *
             (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
         (∑ j : Fin n, evalPoly2 P s ξ *
           ∫ θ in Set.Ioc ξ 0, evalPoly2 (b.R₂ r j) ξ θ *
             (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)) := by
    rw [hrest]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hae] with ξ hξ _
    rw [hξ]
    simp only [mul_add, Finset.mul_sum]
  rw [hcongr]
  have hiQ2 : ∀ j : Fin m, Integrable (fun ξ =>
      evalPoly2 P s ξ * ((b.Q₂ r j).eval ξ * v.ofLp.1.ofLp j))
      (MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) s)) := by
    intro j
    obtain ⟨MP, hMP0, hMP⟩ := poly2_bound_on_unit P
    obtain ⟨MQ, hMQ0, hMQ⟩ := poly1_bound_on_unit (b.Q₂ r j)
    have hsub : Set.Ioc (-1 : ℝ) s ⊆ Set.Icc (-1 : ℝ) 0 :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hs.2)
    have hfin : MeasureTheory.volume (Set.Ioc (-1 : ℝ) s) < ⊤ := measure_Ioc_lt_top
    refine IntegrableOn.integrable ?_
    refine MeasureTheory.IntegrableOn.of_bound hfin ?_
      (MP * MQ * |v.ofLp.1.ofLp j|) ?_
    · exact (((poly2_eval_fst_continuous P s).mul
        ((b.Q₂ r j).continuous.mul continuous_const))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
      rw [Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hMP s hs ξ (hsub hξ)) (hMQ ξ (hsub hξ)) (abs_nonneg _) hMP0)
        (abs_nonneg _)
  have hiR0 : ∀ j : Fin n, Integrable (fun ξ =>
      evalPoly2 P s ξ * ((b.R₀ r j).eval ξ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) ξ j))
      (MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) s)) := by
    intro j
    rw [hrest]
    let hprod : Polynomial (Polynomial ℝ) := P * liftPolySnd (b.R₀ r j)
    refine (integrable_unit_poly2_coord hprod v.ofLp.2 j s hs).restrict.congr ?_
    refine ae_of_all _ fun ξ => ?_
    dsimp only [hprod]
    rw [evalPoly2_eq, Polynomial.eval_mul, Polynomial.eval_mul,
      ← evalPoly2_eq, ← evalPoly2_eq, evalPoly2_liftPolySnd]; ring
  have hiR1 : ∀ j : Fin n, Integrable (fun ξ =>
      evalPoly2 P s ξ * ∫ θ in Set.Ioc (-1 : ℝ) ξ,
        evalPoly2 (b.R₁ r j) ξ θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)
      (MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) s)) := by
    intro j; rw [hrest]; exact (integrable_comp_volterra_left P (b.R₁ r j) v.ofLp.2 j hs).restrict
  have hiR2 : ∀ j : Fin n, Integrable (fun ξ =>
      evalPoly2 P s ξ * ∫ θ in Set.Ioc ξ 0,
        evalPoly2 (b.R₂ r j) ξ θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)
      (MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) s)) := by
    intro j; rw [hrest]; exact (integrable_comp_volterra_right P (b.R₂ r j) v.ofLp.2 j hs).restrict
  have H1 := integrable_sum Finset.univ _ _ fun j _ => hiQ2 j
  have H2 := integrable_sum Finset.univ _ _ fun j _ => hiR0 j
  have H3 := integrable_sum Finset.univ _ _ fun j _ => hiR1 j
  have H4 := integrable_sum Finset.univ _ _ fun j _ => hiR2 j
  have H12 : Integrable (fun ξ =>
      (∑ j : Fin m, evalPoly2 P s ξ * ((b.Q₂ r j).eval ξ * v.ofLp.1.ofLp j)) +
      (∑ j : Fin n, evalPoly2 P s ξ *
        ((b.R₀ r j).eval ξ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) ξ j)))
      (MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) s)) := H1.add H2
  have H123 : Integrable (fun ξ =>
      (∑ j : Fin m, evalPoly2 P s ξ * ((b.Q₂ r j).eval ξ * v.ofLp.1.ofLp j)) +
      (∑ j : Fin n, evalPoly2 P s ξ *
        ((b.R₀ r j).eval ξ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) ξ j)) +
      (∑ j : Fin n, evalPoly2 P s ξ *
        ∫ θ in Set.Ioc (-1 : ℝ) ξ, evalPoly2 (b.R₁ r j) ξ θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j))
      (MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) s)) := H12.add H3
  rw [integral_add H123 H4, integral_add H12 H3, integral_add H1 H2,
    integral_measure_sum Finset.univ _ _ fun j _ => hiQ2 j,
    integral_measure_sum Finset.univ _ _ fun j _ => hiR0 j,
    integral_measure_sum Finset.univ _ _ fun j _ => hiR1 j,
    integral_measure_sum Finset.univ _ _ fun j _ => hiR2 j]
  have hQ2_eq : (∑ j : Fin m, ∫ ξ in Set.Ioc (-1 : ℝ) s,
      evalPoly2 P s ξ * ((b.Q₂ r j).eval ξ * v.ofLp.1.ofLp j)) =
      ∑ j : Fin m, (poly2EvalSnd (volterraKernelProd P (swapPoly2 (liftPolySnd (b.Q₂ r j)))
        (Polynomial.C (Polynomial.C (-1))) Polynomial.X) 0).eval s * v.ofLp.1.ofLp j :=
    Finset.sum_congr rfl fun j _ => volterra_single_Q2_left P (b.Q₂ r j) _ hs
  have hR0_eq : (∑ j : Fin n, ∫ ξ in Set.Ioc (-1 : ℝ) s,
      evalPoly2 P s ξ * ((b.R₀ r j).eval ξ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) ξ j)) =
      ∑ j : Fin n, ∫ θ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 (P * liftPolySnd (b.R₀ r j)) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j := by
    refine Finset.sum_congr rfl fun j _ => setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    rw [show evalPoly2 (P * liftPolySnd (b.R₀ r j)) s θ =
      evalPoly2 P s θ * (b.R₀ r j).eval θ by
        rw [evalPoly2_eq, Polynomial.eval_mul, Polynomial.eval_mul,
          ← evalPoly2_eq, ← evalPoly2_eq, evalPoly2_liftPolySnd]]
    ring
  have hV_eq : (∑ j : Fin n, ∫ ξ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 P s ξ * ∫ θ in Set.Ioc (-1 : ℝ) ξ,
          evalPoly2 (b.R₁ r j) ξ θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
      (∑ j : Fin n, ∫ ξ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 P s ξ * ∫ θ in Set.Ioc ξ 0,
          evalPoly2 (b.R₂ r j) ξ θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) =
      (∑ j : Fin n, ∫ θ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 (volterraKernelProd P (b.R₁ r j) (Polynomial.C Polynomial.X) Polynomial.X) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
      (∑ j : Fin n, ∫ θ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 (volterraKernelProd P (b.R₂ r j)
          (Polynomial.C (Polynomial.C (-1))) (Polynomial.C Polynomial.X)) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
      (∑ j : Fin n, ∫ θ in Set.Ioc s 0,
        evalPoly2 (volterraKernelProd P (b.R₂ r j)
          (Polynomial.C (Polynomial.C (-1))) Polynomial.X) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [comp_bot_volterra_left P (b.R₁ r j) (b.R₂ r j) v.ofLp.2 j hs]
    congr 1
    · congr 1
      · refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
        rw [evalPoly2_volterraKernelProd]
        simp [evalPoly2_eq]
      · refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
        rw [evalPoly2_volterraKernelProd]
        simp [evalPoly2_eq]
    · refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      rw [evalPoly2_volterraKernelProd]
      simp [evalPoly2_eq]
  rw [hQ2_eq, hR0_eq, add_assoc ((∑ j, _) + (∑ j, _)), hV_eq]
  ring

lemma bot_outer_R2_expand {k m n l : ℕ}
    (P : Polynomial (Polynomial ℝ)) (b : FourPIParams k l m n)
    (r : Fin l) (v : RL2 m n) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    (∫ ξ in Set.Ioc s 0, evalPoly2 P s ξ *
      ((b.toCLM v).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin l)) ξ r) =
    (∑ j : Fin m,
      (poly2EvalSnd (volterraKernelProd P (swapPoly2 (liftPolySnd (b.Q₂ r j)))
        Polynomial.X 0) 0).eval s * v.ofLp.1.ofLp j) +
    (∑ j : Fin n, ∫ θ in Set.Ioc s 0,
      evalPoly2 (P * liftPolySnd (b.R₀ r j)) s θ *
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
    (∑ j : Fin n, ∫ θ in Set.Ioc (-1 : ℝ) s,
      evalPoly2 (volterraKernelProd P (b.R₁ r j) Polynomial.X 0) s θ *
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
    (∑ j : Fin n, ∫ θ in Set.Ioc s 0,
      evalPoly2 (volterraKernelProd P (b.R₁ r j) (Polynomial.C Polynomial.X) 0) s θ *
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
    (∑ j : Fin n, ∫ θ in Set.Ioc s 0,
      evalPoly2 (volterraKernelProd P (b.R₂ r j) Polynomial.X (Polynomial.C Polynomial.X)) s θ *
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) := by
  have hrest := vol_restrict_ioc_right hs
  have hae := FourPIParams.toCLM_apply_snd_ae b v
  have hcongr : (∫ ξ in Set.Ioc s 0, evalPoly2 P s ξ *
      ((b.toCLM v).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin l)) ξ r) =
      ∫ ξ in Set.Ioc s 0,
        ((∑ j : Fin m, evalPoly2 P s ξ * ((b.Q₂ r j).eval ξ * v.ofLp.1.ofLp j)) +
         (∑ j : Fin n, evalPoly2 P s ξ *
           ((b.R₀ r j).eval ξ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) ξ j)) +
         (∑ j : Fin n, evalPoly2 P s ξ *
           ∫ θ in Set.Ioc (-1 : ℝ) ξ, evalPoly2 (b.R₁ r j) ξ θ *
             (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
         (∑ j : Fin n, evalPoly2 P s ξ *
           ∫ θ in Set.Ioc ξ 0, evalPoly2 (b.R₂ r j) ξ θ *
             (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)) := by
    rw [hrest]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hae] with ξ hξ _
    rw [hξ]
    simp only [mul_add, Finset.mul_sum]
  rw [hcongr]
  have hiQ2 : ∀ j : Fin m, Integrable (fun ξ =>
      evalPoly2 P s ξ * ((b.Q₂ r j).eval ξ * v.ofLp.1.ofLp j))
      (MeasureTheory.volume.restrict (Set.Ioc s 0)) := by
    intro j
    obtain ⟨MP, hMP0, hMP⟩ := poly2_bound_on_unit P
    obtain ⟨MQ, hMQ0, hMQ⟩ := poly1_bound_on_unit (b.Q₂ r j)
    have hsub : Set.Ioc s 0 ⊆ Set.Icc (-1 : ℝ) 0 :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left (b := 0) hs.1)
    have hfin : MeasureTheory.volume (Set.Ioc s 0) < ⊤ := measure_Ioc_lt_top
    refine IntegrableOn.integrable ?_
    refine MeasureTheory.IntegrableOn.of_bound hfin ?_
      (MP * MQ * |v.ofLp.1.ofLp j|) ?_
    · exact (((poly2_eval_fst_continuous P s).mul
        ((b.Q₂ r j).continuous.mul continuous_const))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ξ hξ
      rw [Real.norm_eq_abs, abs_mul, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hMP s hs ξ (hsub hξ)) (hMQ ξ (hsub hξ)) (abs_nonneg _) hMP0)
        (abs_nonneg _)
  have hiR0 : ∀ j : Fin n, Integrable (fun ξ =>
      evalPoly2 P s ξ * ((b.R₀ r j).eval ξ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) ξ j))
      (MeasureTheory.volume.restrict (Set.Ioc s 0)) := by
    intro j
    rw [hrest]
    let hprod : Polynomial (Polynomial ℝ) := P * liftPolySnd (b.R₀ r j)
    refine (integrable_unit_poly2_coord hprod v.ofLp.2 j s hs).restrict.congr ?_
    refine ae_of_all _ fun ξ => ?_
    dsimp only [hprod]
    rw [evalPoly2_eq, Polynomial.eval_mul, Polynomial.eval_mul,
      ← evalPoly2_eq, ← evalPoly2_eq, evalPoly2_liftPolySnd]; ring
  have hiR1 : ∀ j : Fin n, Integrable (fun ξ =>
      evalPoly2 P s ξ * ∫ θ in Set.Ioc (-1 : ℝ) ξ,
        evalPoly2 (b.R₁ r j) ξ θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)
      (MeasureTheory.volume.restrict (Set.Ioc s 0)) := by
    intro j; rw [hrest]; exact (integrable_comp_volterra_left P (b.R₁ r j) v.ofLp.2 j hs).restrict
  have hiR2 : ∀ j : Fin n, Integrable (fun ξ =>
      evalPoly2 P s ξ * ∫ θ in Set.Ioc ξ 0,
        evalPoly2 (b.R₂ r j) ξ θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j)
      (MeasureTheory.volume.restrict (Set.Ioc s 0)) := by
    intro j; rw [hrest]; exact (integrable_comp_volterra_right P (b.R₂ r j) v.ofLp.2 j hs).restrict
  have H1 := integrable_sum Finset.univ _ _ fun j _ => hiQ2 j
  have H2 := integrable_sum Finset.univ _ _ fun j _ => hiR0 j
  have H3 := integrable_sum Finset.univ _ _ fun j _ => hiR1 j
  have H4 := integrable_sum Finset.univ _ _ fun j _ => hiR2 j
  have H12 : Integrable (fun ξ =>
      (∑ j : Fin m, evalPoly2 P s ξ * ((b.Q₂ r j).eval ξ * v.ofLp.1.ofLp j)) +
      (∑ j : Fin n, evalPoly2 P s ξ *
        ((b.R₀ r j).eval ξ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) ξ j)))
      (MeasureTheory.volume.restrict (Set.Ioc s 0)) := H1.add H2
  have H123 : Integrable (fun ξ =>
      (∑ j : Fin m, evalPoly2 P s ξ * ((b.Q₂ r j).eval ξ * v.ofLp.1.ofLp j)) +
      (∑ j : Fin n, evalPoly2 P s ξ *
        ((b.R₀ r j).eval ξ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) ξ j)) +
      (∑ j : Fin n, evalPoly2 P s ξ *
        ∫ θ in Set.Ioc (-1 : ℝ) ξ, evalPoly2 (b.R₁ r j) ξ θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j))
      (MeasureTheory.volume.restrict (Set.Ioc s 0)) := H12.add H3
  rw [integral_add H123 H4, integral_add H12 H3, integral_add H1 H2,
    integral_measure_sum Finset.univ _ _ fun j _ => hiQ2 j,
    integral_measure_sum Finset.univ _ _ fun j _ => hiR0 j,
    integral_measure_sum Finset.univ _ _ fun j _ => hiR1 j,
    integral_measure_sum Finset.univ _ _ fun j _ => hiR2 j]
  have hQ2_eq : (∑ j : Fin m, ∫ ξ in Set.Ioc s 0,
      evalPoly2 P s ξ * ((b.Q₂ r j).eval ξ * v.ofLp.1.ofLp j)) =
      ∑ j : Fin m,
        (poly2EvalSnd (volterraKernelProd P (swapPoly2 (liftPolySnd (b.Q₂ r j)))
          Polynomial.X 0) 0).eval s * v.ofLp.1.ofLp j :=
    Finset.sum_congr rfl fun j _ => volterra_single_Q2_right P (b.Q₂ r j) _ hs
  have hR0_eq : (∑ j : Fin n, ∫ ξ in Set.Ioc s 0,
      evalPoly2 P s ξ * ((b.R₀ r j).eval ξ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) ξ j)) =
      ∑ j : Fin n, ∫ θ in Set.Ioc s 0,
        evalPoly2 (P * liftPolySnd (b.R₀ r j)) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j := by
    refine Finset.sum_congr rfl fun j _ => setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    rw [show evalPoly2 (P * liftPolySnd (b.R₀ r j)) s θ =
      evalPoly2 P s θ * (b.R₀ r j).eval θ by
        rw [evalPoly2_eq, Polynomial.eval_mul, Polynomial.eval_mul,
          ← evalPoly2_eq, ← evalPoly2_eq, evalPoly2_liftPolySnd]]
    ring
  have hV_eq : (∑ j : Fin n, ∫ ξ in Set.Ioc s 0,
        evalPoly2 P s ξ * ∫ θ in Set.Ioc (-1 : ℝ) ξ,
          evalPoly2 (b.R₁ r j) ξ θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
      (∑ j : Fin n, ∫ ξ in Set.Ioc s 0,
        evalPoly2 P s ξ * ∫ θ in Set.Ioc ξ 0,
          evalPoly2 (b.R₂ r j) ξ θ * (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) =
      (∑ j : Fin n, ∫ θ in Set.Ioc (-1 : ℝ) s,
        evalPoly2 (volterraKernelProd P (b.R₁ r j) Polynomial.X 0) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
      (∑ j : Fin n, ∫ θ in Set.Ioc s 0,
        evalPoly2 (volterraKernelProd P (b.R₁ r j) (Polynomial.C Polynomial.X) 0) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) +
      (∑ j : Fin n, ∫ θ in Set.Ioc s 0,
        evalPoly2 (volterraKernelProd P (b.R₂ r j) Polynomial.X (Polynomial.C Polynomial.X)) s θ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin n)) θ j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [comp_bot_volterra_right P (b.R₁ r j) (b.R₂ r j) v.ofLp.2 j hs]
    congr 1
    · congr 1
      · refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
        rw [evalPoly2_volterraKernelProd]
        simp [evalPoly2_eq]
      · refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
        rw [evalPoly2_volterraKernelProd]
        simp [evalPoly2_eq]
    · refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
      rw [evalPoly2_volterraKernelProd]
      simp [evalPoly2_eq]
  rw [hQ2_eq, hR0_eq, add_assoc ((∑ j, _) + (∑ j, _)), hV_eq]
  ring

end

end Papers.arxiv_2605_16631
