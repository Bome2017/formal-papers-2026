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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Injectivity of the PIE State Operator and Resolvent Pencil Invertibility

Injectivity of $\mathcal{T}$ and $\mathcal{T}^*$, together with invertibility of the closed-loop
PIE operator pencil $\mu \mathcal{T} - (\mathcal{A} + \mathcal{B} K)$ for sufficiently large
$\mu > 0$, supporting the PIE well-posedness and stabilization results of Braghini, Tognetti,
and Peet (`arXiv:2605.16631v1`).

## Main declarations

- `Papers.arxiv_2605_16631.pieT_injective`: injectivity of `pieT K m`.
- `Papers.arxiv_2605_16631.pieT_adjoint_injective`: injectivity of `(pieT K m).adjoint`.
- `Papers.arxiv_2605_16631.exists_isUnit_piePencil`: existence of $\mu > 0$ such that
  $\mu \mathcal{T} - (\mathcal{A} + \mathcal{B} K)$ is a unit in $\mathcal{L}(\mathbb{R}L_2)$.
-/

namespace Papers.arxiv_2605_16631

open MeasureTheory Set Filter
open scoped InnerProductSpace Polynomial Topology

/-! ### Measure-Theoretic Helpers on $[-1, 0]$ -/

private lemma mkRL2_fst' {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (f : L2Vec n) :
    WithLp.fst (mkRL2 x f) = x := rfl

private lemma mkRL2_snd' {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (f : L2Vec n) :
    WithLp.snd (mkRL2 x f) = f := rfl

private lemma evalPoly2_neg_one (s θ : ℝ) :
    evalPoly2 (-1 : Polynomial (Polynomial ℝ)) s θ = -1 := by
  change (((-1 : Polynomial (Polynomial ℝ)).eval (Polynomial.C s)).eval θ) = -1; simp

private lemma vol_restrict_ioc_right {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    volume.restrict (Set.Ioc s 0) = unitMeasure.restrict (Set.Ioc s 0) := by
  rw [unitMeasure_def, unitIntervalNeg_def, Measure.restrict_restrict measurableSet_Ioc]
  congr 1
  exact (Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hs.1))).symm

private lemma integrable_coord_unit {n : ℕ} (f : L2Vec n) (j : Fin n) :
    Integrable (fun θ => (f : ℝ → EuclideanSpace ℝ (Fin n)) θ j) unitMeasure := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) => x.ofLp j) :=
    (continuous_apply j).comp
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.continuous
  refine ((Lp.memLp f).integrable one_le_two).norm.mono'
    (hcont.comp_aestronglyMeasurable (Lp.memLp f).aestronglyMeasurable) (ae_of_all _ fun θ => ?_)
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((f : ℝ → EuclideanSpace ℝ (Fin n)) θ) j

private lemma l2vec_eq_zero_of_coords {n : ℕ} {f : L2Vec n}
    (h : ∀ j : Fin n, (fun θ => (f : ℝ → EuclideanSpace ℝ (Fin n)) θ j) =ᵐ[unitMeasure] 0) :
    f = 0 := by
  rw [Lp.ext_iff]
  filter_upwards [ae_all_iff.mpr h, Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 unitMeasure] with
    s hs hs0
  rw [hs0]; ext j; exact hs j

private lemma l2_norm_sq_eq {n : ℕ} (f : L2Vec n) :
    ‖f‖ ^ 2 = ∫ s, ‖(f : ℝ → EuclideanSpace ℝ (Fin n)) s‖ ^ 2 ∂unitMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ => real_inner_self_eq_norm_sq _)

private lemma l2_norm_sq_toLp {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : MemLp f 2 unitMeasure) : ‖hf.toLp f‖ ^ 2 = ∫ s, ‖f s‖ ^ 2 ∂unitMeasure := by
  rw [l2_norm_sq_eq]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with s hs; rw [hs]

private lemma integrable_and_integral_unit_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) unitMeasure) :
    Integrable (fun x => ∑ i ∈ s, f i x) unitMeasure ∧
      ∫ x, (∑ i ∈ s, f i x) ∂unitMeasure = ∑ i ∈ s, ∫ x, f i x ∂unitMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
      funext fun x => Finset.sum_insert ha
    obtain ⟨ht_int, ht_eq⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have ha_int := hf a (Finset.mem_insert_self a t)
    rw [hsum, Finset.sum_insert ha]
    exact ⟨ha_int.add ht_int, by rw [integral_add ha_int ht_int, ht_eq]⟩

private lemma eq_zero_on_Icc_of_continuousOn_ae_zero {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Set.Icc (-1 : ℝ) 0)) (hae : ∀ᵐ s ∂unitMeasure, F s = 0) :
    ∀ s ∈ Set.Icc (-1 : ℝ) 0, F s = 0 := by
  intro s₀ hs₀; by_contra hne
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (hcont s₀ hs₀ (isOpen_ne.mem_nhds hne))
  set a := max (-1 : ℝ) (s₀ - δ / 2); set b := min (0 : ℝ) (s₀ + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨by norm_num, by linarith [hs₀.2]⟩, ⟨by linarith [hs₀.1], by linarith⟩⟩
  have hIoo_sub : Set.Ioo a b ⊆ Set.Icc (-1 : ℝ) 0 := fun s hs =>
    ⟨le_trans (le_max_left _ _) (le_of_lt hs.1), le_trans (le_of_lt hs.2) (min_le_left _ _)⟩
  have h0 : unitMeasure (Set.Ioo a b) = 0 := measure_mono_null (fun s hs => hsub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right (-1 : ℝ) (s₀ - δ / 2), hs.1],
      by linarith [min_le_right (0 : ℝ) (s₀ + δ / 2), hs.2]⟩, hIoo_sub hs⟩) (ae_iff.mp hae)
  have hpos : 0 < unitMeasure (Set.Ioo a b) := by
    rw [unitMeasure_def, unitIntervalNeg_def, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr hIoo_sub, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact (ne_of_gt hpos) h0

private lemma ae_eq_zero_of_forall_Icc_int_zero {g : ℝ → ℝ} (hg : Integrable g unitMeasure)
    (hIcc : ∀ x ∈ Set.Icc (-1 : ℝ) 0, ∫ θ in (-1 : ℝ)..x, g θ = 0) : g =ᵐ[unitMeasure] 0 := by
  have hIic : ∀ x : ℝ, ∫ θ in Set.Iic x, g θ ∂unitMeasure = 0 := fun x => by
    rw [unitMeasure_def, unitIntervalNeg_def, Measure.restrict_restrict measurableSet_Iic]
    rcases lt_or_ge x (-1) with hx1 | hx1
    · rw [show Set.Iic x ∩ Set.Icc (-1 : ℝ) 0 = ∅ by
        ext θ; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
          iff_false, not_and]; intro h1 h2 _; linarith, Measure.restrict_empty,
        integral_zero_measure]
    · rcases le_or_gt x 0 with hx0 | hx0
      · rw [show Set.Iic x ∩ Set.Icc (-1 : ℝ) 0 = Set.Icc (-1 : ℝ) x by
          ext θ; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
          exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, le_trans h2 hx0⟩⟩,
          Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hx1]
        exact hIcc x ⟨hx1, hx0⟩
      · have hinter : Set.Iic x ∩ Set.Icc (-1 : ℝ) 0 = Set.Icc (-1 : ℝ) 0 :=
          Set.inter_eq_right.mpr fun θ hθ => le_trans hθ.2 (le_of_lt hx0)
        rw [hinter, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
        exact hIcc 0 ⟨by norm_num, le_rfl⟩
  let gpos : ℝ → ℝ := fun θ => max (g θ) 0; let gneg : ℝ → ℝ := fun θ => max (-g θ) 0
  have hgpos : Integrable gpos unitMeasure := hg.pos_part
  have hgneg : Integrable gneg unitMeasure := hg.neg.pos_part
  have hg_sub : ∀ θ, g θ = gpos θ - gneg θ := fun θ => by
    dsimp [gpos, gneg]; rcases le_total (g θ) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  let μpos := unitMeasure.withDensity fun θ => ENNReal.ofReal (gpos θ)
  let μneg := unitMeasure.withDensity fun θ => ENNReal.ofReal (gneg θ)
  have : IsFiniteMeasure μpos := isFiniteMeasure_withDensity_ofReal hgpos.2
  have : IsFiniteMeasure μneg := isFiniteMeasure_withDensity_ofReal hgneg.2
  have hmeas : ∀ s : Set ℝ, MeasurableSet s →
      μpos s = ENNReal.ofReal (∫ θ in s, gpos θ ∂unitMeasure) ∧
      μneg s = ENNReal.ofReal (∫ θ in s, gneg θ ∂unitMeasure) := fun s hs =>
    ⟨by rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hgpos.integrableOn
          (ae_of_all _ fun _ => le_max_right _ _)],
     by rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hgneg.integrableOn
          (ae_of_all _ fun _ => le_max_right _ _)]⟩
  have hsub : ∀ s : Set ℝ, ∫ θ in s, g θ ∂unitMeasure =
      (∫ θ in s, gpos θ ∂unitMeasure) - ∫ θ in s, gneg θ ∂unitMeasure := fun s => by
    rw [← integral_sub hgpos.integrableOn hgneg.integrableOn]
    exact integral_congr_ae (ae_of_all _ hg_sub)
  have hμ_eq : μpos = μneg := Measure.ext_of_Iic μpos μneg fun x => by
    rw [(hmeas _ measurableSet_Iic).1, (hmeas _ measurableSet_Iic).2]
    congr 1; linarith [hIic x, hsub (Set.Iic x)]
  refine hg.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => ?_
  have h1 := congrArg (fun m : Measure ℝ => m s) hμ_eq
  rw [(hmeas s hs).1, (hmeas s hs).2] at h1
  have hpeq : ∫ θ in s, gpos θ ∂unitMeasure = ∫ θ in s, gneg θ ∂unitMeasure :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => le_max_right _ _)
      (integral_nonneg fun _ => le_max_right _ _)).mp h1
  linarith [hsub s, hpeq]

private lemma ae_eq_zero_of_tail_zero {g : ℝ → ℝ} (hg : Integrable g unitMeasure)
    (h0 : ∀ᵐ s ∂unitMeasure, ∫ θ in Set.Ioc s 0, g θ = 0) : g =ᵐ[unitMeasure] 0 := by
  have hg_icc : IntegrableOn g (Set.uIcc (-1 : ℝ) 0) volume := by
    rw [Set.uIcc_of_le (by norm_num)]; exact hg
  have hF0 : ∀ s ∈ Set.Icc (-1 : ℝ) 0, ∫ θ in s..0, g θ = 0 :=
    eq_zero_on_Icc_of_continuousOn_ae_zero
    (by simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] using
      intervalIntegral.continuousOn_primitive_interval_left hg_icc) (by
    filter_upwards [h0, ae_restrict_mem measurableSet_Icc] with s hs hsIcc
    rw [intervalIntegral.integral_of_le hsIcc.2]; exact hs)
  refine ae_eq_zero_of_forall_Icc_int_zero hg fun x hx => ?_
  have hi1 : IntervalIntegrable g volume (-1) x := (hg_icc.mono_set (by
    rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc_right hx.2)).intervalIntegrable
  have hi2 : IntervalIntegrable g volume x 0 := (hg_icc.mono_set (by
    rw [Set.uIcc_of_le hx.2, Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc_left hx.1)).intervalIntegrable
  linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    hF0 (-1) ⟨le_rfl, by norm_num⟩, hF0 x hx]

private lemma ae_eq_zero_of_head_zero {h : ℝ → ℝ} (hh : Integrable h unitMeasure)
    (h0 : ∀ᵐ s ∂unitMeasure, ∫ θ in Set.Ioc (-1 : ℝ) s, h θ = 0) : h =ᵐ[unitMeasure] 0 := by
  have hh_icc : IntegrableOn h (Set.uIcc (-1 : ℝ) 0) volume := by
    rw [Set.uIcc_of_le (by norm_num)]; exact hh
  refine ae_eq_zero_of_forall_Icc_int_zero hh (eq_zero_on_Icc_of_continuousOn_ae_zero
    (by simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] using
      intervalIntegral.continuousOn_primitive_interval hh_icc) ?_)
  filter_upwards [h0, ae_restrict_mem measurableSet_Icc] with s hs hsIcc
  rw [intervalIntegral.integral_of_le hsIcc.1]; exact hs

/-! ### Coordinate Formulas for `pieT`, `pieA`, and `pieB` -/

private lemma pieT_apply_fst (K m : ℕ) (v : RL2 m (m * K)) : (pieT K m v).ofLp.1 = v.ofLp.1 := by
  rw [pieT_def, FourPIParams.toCLM_apply_fst, pieTParams_def]; ext i; simp [Matrix.one_apply]

private lemma pieT_apply_snd_ae (K m : ℕ) (v : RL2 m (m * K)) :
    ∀ᵐ s ∂unitMeasure, ((pieT K m v).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) s =
      WithLp.toLp 2 fun idx => v.ofLp.1.ofLp (finProdFinEquiv.symm idx).1 -
        ∫ θ in Set.Ioc s 0, (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx := by
  rw [pieT_def]
  filter_upwards [FourPIParams.toCLM_apply_snd_ae (pieTParams K m) v] with s hs
  rw [hs, pieTParams_def]; ext idx
  simp only [Pi.zero_apply, Polynomial.eval_zero, zero_mul, Finset.sum_const_zero,
    evalPoly2_zero, integral_zero, add_zero]
  rw [Finset.sum_eq_single (finProdFinEquiv.symm idx).1 (fun j _ hj => by
      rw [ite_eq_right_iff.mpr fun h => absurd h.symm hj]; simp)
        (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single idx (fun idx₂ _ hne => by simp [Ne.symm hne])
      (fun h => absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, Polynomial.eval_one, one_mul, evalPoly2_neg_one, neg_one_mul, integral_neg,
    sub_eq_add_neg]

private lemma pieA_apply_snd_ae {K m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ) (τ : Fin K → ℝ) (v : RL2 m (m * K)) :
    ∀ᵐ s ∂unitMeasure, ((pieA A Aᵢ τ v).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) s =
      WithLp.toLp 2 fun idx => (τ (finProdFinEquiv.symm idx).2)⁻¹ *
        (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) s idx := by
  rw [pieA_def]
  filter_upwards [FourPIParams.toCLM_apply_snd_ae (pieAParams A Aᵢ τ) v] with s hs
  rw [hs, pieAParams_def]; ext idx
  simp only [Pi.zero_apply, Polynomial.eval_zero, zero_mul, Finset.sum_const_zero,
    evalPoly2_zero, integral_zero, add_zero, zero_add]
  rw [Finset.sum_eq_single idx (fun _ _ hne => by simp [Ne.symm hne])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

private lemma pieB_apply_snd (K : ℕ) {m n_u : ℕ} (B : Matrix (Fin m) (Fin n_u) ℝ)
    (u : EuclideanSpace ℝ (Fin n_u)) : (pieB K B u).ofLp.2 = 0 := by
  rw [pieB_def, ContinuousLinearMap.comp_apply, Lp.ext_iff]
  filter_upwards [FourPIParams.toCLM_apply_snd_ae (pieBParams K B)
    ((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap u),
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin (m * K))) 2 unitMeasure] with s hs hs0
  rw [hs, hs0, pieBParams_def]; ext idx; simp

/-! ### Exponential Volterra Calculus -/

private noncomputable def volterraExp (a : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ θ in Set.Ioc s 0, Real.exp (a * (s - θ)) * f θ

private lemma integral_exp_mul_sub {a s r : ℝ} (ha : a ≠ 0) :
    ∫ θ in s..r, Real.exp (a * (θ - r)) = (1 - Real.exp (a * (s - r))) / a := by
  have hderiv : ∀ θ ∈ Set.uIcc s r,
      HasDerivAt (fun t => Real.exp (a * (t - r)) / a) (Real.exp (a * (θ - r))) θ := fun θ _ => by
    convert (by simpa using ((hasDerivAt_id θ).sub_const r).const_mul a :
      HasDerivAt (fun t => a * (t - r)) a θ).exp.div_const a using 1; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (continuous_id.sub continuous_const)).rexp.intervalIntegrable s r)]
  simp only [sub_self, mul_zero, Real.exp_zero]; ring

private lemma integral_exp_mul_tail {a s : ℝ} (hs : s ≤ 0) :
    ∫ θ in Set.Ioc s 0, a * Real.exp (a * θ) = 1 - Real.exp (a * s) := by
  rw [← intervalIntegral.integral_of_le hs]
  have hderiv : ∀ θ ∈ Set.uIcc s 0,
      HasDerivAt (fun t => Real.exp (a * t)) (a * Real.exp (a * θ)) θ := fun θ _ => by
    simpa [mul_comm] using (by simpa using (hasDerivAt_id θ).const_mul a :
      HasDerivAt (fun t => a * t) a θ).exp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (continuous_const.mul continuous_id).rexp).intervalIntegrable s 0)]
  simp

private lemma integral_exp_mul_sq_le {a : ℝ} (ha : 0 < a) :
    ∫ s, (a * Real.exp (a * s)) ^ 2 ∂unitMeasure ≤ a / 2 := by
  rw [unitMeasure_def, unitIntervalNeg_def, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
  have hderiv : ∀ s ∈ Set.uIcc (-1 : ℝ) 0,
      HasDerivAt (fun t => (a / 2) * Real.exp (2 * a * t)) ((a * Real.exp (a * s)) ^ 2) s :=
    fun s _ => by
      convert (by simpa using (hasDerivAt_id s).const_mul (2 * a) :
        HasDerivAt (fun t => 2 * a * t) (2 * a) s).exp.const_mul (a / 2) using 1
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.mul (continuous_const.mul continuous_id).rexp).pow 2).intervalIntegrable
      (-1) 0)]
  simp only [mul_zero, Real.exp_zero, mul_one]
  linarith [mul_nonneg (show 0 ≤ a / 2 by linarith) (le_of_lt (Real.exp_pos (2 * a * -1)))]

private lemma volterraExp_continuousOn {a : ℝ} {f : ℝ → ℝ} (hf : Integrable f unitMeasure) :
    ContinuousOn (volterraExp a f) (Set.Icc (-1 : ℝ) 0) := by
  have hc1 : Continuous (fun θ : ℝ => Real.exp (-a * θ)) :=
    (continuous_const.mul continuous_id).rexp
  have hc2 : Continuous (fun s : ℝ => Real.exp (a * s)) := (continuous_const.mul continuous_id).rexp
  have hg_int : IntegrableOn (fun θ => Real.exp (-a * θ) * f θ) (Set.uIcc (-1 : ℝ) 0) volume := by
    rw [Set.uIcc_of_le (by norm_num)]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1.continuousOn
    refine (hf.norm.const_mul (max M 0)).mono'
      (hc1.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (le_trans (by simpa [Real.norm_eq_abs] using hM θ hθ) (le_max_left M 0))
      le_rfl (abs_nonneg _) (le_max_right M 0)
  have hprim : ContinuousOn (fun s => ∫ θ in s..0, Real.exp (-a * θ) * f θ) (Set.Icc (-1 : ℝ) 0) :=
    by simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] using
      intervalIntegral.continuousOn_primitive_interval_left hg_int
  refine (hc2.continuousOn.mul hprim).congr fun s hs => ?_
  simp only [volterraExp, Pi.mul_apply, intervalIntegral.integral_of_le hs.2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma volterraExp_integrand_integrable {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Integrable f unitMeasure) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    Integrable (fun θ => Real.exp (a * (s - θ)) * f θ) (volume.restrict (Set.Ioc s 0)) := by
  rw [vol_restrict_ioc_right hs]
  refine hf.norm.restrict.mono'
    ((continuous_const.mul (continuous_const.sub continuous_id)).rexp.aestronglyMeasurable.mul
      hf.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (a * (s - θ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha) (by linarith [hθ.1]))
  simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right hexp (abs_nonneg (f θ))

private lemma volterraExp_integral_identity {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : Integrable f unitMeasure) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    a * ∫ θ in Set.Ioc s 0, volterraExp a f θ = (∫ θ in Set.Ioc s 0, f θ) - volterraExp a f s := by
  set μs : Measure ℝ := volume.restrict (Set.Ioc s 0)
  have : IsFiniteMeasure μs := ⟨by simp [μs]⟩
  have hf_s : Integrable f μs := by
    rw [show μs = unitMeasure.restrict (Set.Ioc s 0) from vol_restrict_ioc_right hs]
    exact hf.restrict
  let K : ℝ → ℝ → ℝ := fun θ r => if θ < r then Real.exp (a * (θ - r)) * f r else 0
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μs.prod μs) := by
    rw [show Function.uncurry K = Set.indicator {p : ℝ × ℝ | p.1 < p.2} fun p =>
        Real.exp (a * (p.1 - p.2)) * f p.2 by ext ⟨θ, r⟩; by_cases h : θ < r <;> simp [K, h]]
    exact (((continuous_const.mul
      (continuous_fst.sub continuous_snd)).rexp.aestronglyMeasurable).mul
      hf_s.aestronglyMeasurable.comp_snd).indicator
      (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hK_int : Integrable (Function.uncurry K) (μs.prod μs) := by
    refine (by simpa using (integrable_const (1 : ℝ) (μ := μs)).mul_prod hf_s.norm :
        Integrable (fun p : ℝ × ℝ => ‖f p.2‖) (μs.prod μs)).mono' hK_meas (ae_of_all _ fun p => ?_)
    dsimp only [Function.uncurry, K]; split_ifs with hp
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (a * (p.1 - p.2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha) (by linarith))
      simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right hexp (abs_nonneg (f p.2))
    · simp
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hlhs : (∫ θ, ∫ r, K θ r ∂μs ∂μs) = ∫ θ in Set.Ioc s 0, volterraExp a f θ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
    rw [show (fun r => K θ r) = Set.indicator (Set.Ioi θ) (fun r => Real.exp (a * (θ - r)) * f r)
        by ext r; by_cases hr : θ < r <;> simp [K, hr],
      setIntegral_indicator measurableSet_Ioi,
      show Set.Ioc s 0 ∩ Set.Ioi θ = Set.Ioc θ 0 by
        ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
        exact ⟨fun ⟨⟨_, hr0⟩, hθr⟩ => ⟨hθr, hr0⟩, fun ⟨hθr, hr0⟩ => ⟨⟨lt_trans hθ.1 hθr, hr0⟩,
          hθr⟩⟩]
    rfl
  have hrhs : (∫ r, ∫ θ, K θ r ∂μs ∂μs) =
      ∫ r in Set.Ioc s 0, ((1 - Real.exp (a * (s - r))) / a) * f r := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    rw [show (fun θ => K θ r) = Set.indicator (Set.Iio r) (fun θ => Real.exp (a * (θ - r)) * f r)
        by ext θ; by_cases hθ : θ < r <;> simp [K, hθ],
      setIntegral_indicator measurableSet_Iio,
      show Set.Ioc s 0 ∩ Set.Iio r = Set.Ioo s r by
        ext θ; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
        exact ⟨fun ⟨⟨hsθ, _⟩, hθr⟩ => ⟨hsθ, hθr⟩,
          fun ⟨hsθ, hθr⟩ => ⟨⟨hsθ, le_trans (le_of_lt hθr) hr.2⟩, hθr⟩⟩,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, integral_mul_const,
      ← intervalIntegral.integral_of_le (le_of_lt hr.1), integral_exp_mul_sub (ne_of_gt ha)]
  rw [hlhs, hrhs] at hswap
  have hmul : a * ∫ θ in Set.Ioc s 0, volterraExp a f θ =
      ∫ r in Set.Ioc s 0, (f r - Real.exp (a * (s - r)) * f r) := by
    rw [hswap, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
    have ha0 : a ≠ 0 := ne_of_gt ha; field_simp
  rw [hmul, integral_sub hf_s (volterraExp_integrand_integrable ha hf hs)]; rfl

private lemma volterra_unique_ae {a : ℝ} {w : ℝ → ℝ} (hw : Integrable w unitMeasure)
    (h0 : ∀ᵐ s ∂unitMeasure, w s + a * ∫ θ in Set.Ioc s 0, w θ = 0) : w =ᵐ[unitMeasure] 0 := by
  let W : ℝ → ℝ := fun s => ∫ θ in s..0, w θ
  have hw_icc : IntegrableOn w (Set.uIcc (-1 : ℝ) 0) volume := by
    rw [Set.uIcc_of_le (by norm_num)]; exact hw
  have hW_cont : ContinuousOn W (Set.Icc (-1 : ℝ) 0) := by
    simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] using
      intervalIntegral.continuousOn_primitive_interval_left hw_icc
  have hw_ae : ∀ᵐ s ∂unitMeasure, w s = -a * W s := by
    filter_upwards [h0, ae_restrict_mem measurableSet_Icc] with s hs hsIcc
    rw [unitIntervalNeg_def] at hsIcc
    have hWs : W s = ∫ θ in Set.Ioc s 0, w θ := intervalIntegral.integral_of_le hsIcc.2
    rw [← hWs] at hs; linarith
  have hW_eq : ∀ s ∈ Set.Icc (-1 : ℝ) 0, W s = ∫ θ in s..0, (-a * W θ) := fun s hs => by
    dsimp only [W]
    rw [intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_of_le hs.2,
      vol_restrict_ioc_right hs]
    exact integral_congr_ae (ae_restrict_of_ae hw_ae)
  let G : ℝ → ℝ := fun s => Real.exp (-a * s) * W s
  have hG_deriv : ∀ s ∈ Set.Ioo (-1 : ℝ) 0, HasDerivAt G 0 s := fun s hs => by
    have hW_d : HasDerivAt W (a * W s) s := by
      have hEv : W =ᶠ[𝓝 s] fun t => ∫ θ in t..0, (-a * W θ) :=
        Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) hW_eq
      have hcont_at : ContinuousAt (fun θ => -a * W θ) s :=
        continuousAt_const.mul (hW_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
      simpa using (intervalIntegral.integral_hasDerivAt_left
        ((continuousOn_const.mul
          (hW_cont.mono (Set.Icc_subset_Icc_left (le_of_lt hs.1)))).intervalIntegrable_of_Icc
          (le_of_lt hs.2))
        ((continuousOn_const.mul (hW_cont.mono Set.Ioo_subset_Icc_self)).stronglyMeasurableAtFilter
          isOpen_Ioo s hs) hcont_at).congr_of_eventuallyEq hEv
    have hexp_d : HasDerivAt (fun t => Real.exp (-a * t)) (-a * Real.exp (-a * s)) s := by
      simpa [mul_comm] using (by simpa using (hasDerivAt_id s).const_mul (-a) :
        HasDerivAt (fun t => -a * t) (-a) s).exp
    convert hexp_d.mul hW_d using 1; ring
  have hW_zero : ∀ s ∈ Set.Icc (-1 : ℝ) 0, W s = 0 := fun s hs => by
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · simp [W]
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope G (fun _ => 0) hs_lt
        ((((continuous_const.mul continuous_id).rexp.continuousOn).mul hW_cont).mono
          (Set.Icc_subset_Icc_left hs.1))
        (fun x hx => hG_deriv x ⟨lt_of_le_of_lt hs.1 hx.1, hx.2⟩)
      have hGs : G s = 0 := by
        rw [show G 0 = 0 by simp [G, W], zero_sub] at hslope
        have := (div_eq_zero_iff.mp hslope.symm).resolve_right (by linarith : (0 : ℝ) - s ≠ 0)
        linarith
      exact (mul_eq_zero.mp hGs).resolve_left (ne_of_gt (Real.exp_pos _))
  filter_upwards [hw_ae, ae_restrict_mem measurableSet_Icc] with s hs hsIcc
  rw [unitIntervalNeg_def] at hsIcc; simp [hs, hW_zero s hsIcc]

/-! ### Bounded Volterra Inverse Operators and Schur Complement -/

private noncomputable def inlRL2 (m n : ℕ) : EuclideanSpace ℝ (Fin m) →L[ℝ] RL2 m n :=
  LinearMap.mkContinuous
    ⟨⟨fun x => mkRL2 x 0, fun _ _ => rl2_ext rfl (by simp [mkRL2_snd'])⟩,
      fun _ _ => rl2_ext rfl (by simp [mkRL2_snd'])⟩ 1 fun x => by
    have hsq : ‖mkRL2 x (0 : L2Vec n)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_rl2_sq, mkRL2_fst, mkRL2_snd]; simp
    simp [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]

private noncomputable def inrRL2 (m n : ℕ) : L2Vec n →L[ℝ] RL2 m n :=
  LinearMap.mkContinuous
    ⟨⟨fun g => mkRL2 0 g, fun _ _ => rl2_ext (by simp [mkRL2_fst']) rfl⟩,
      fun _ _ => rl2_ext (by simp [mkRL2_fst']) rfl⟩ 1 fun g => by
    have hsq : ‖mkRL2 (0 : EuclideanSpace ℝ (Fin m)) g‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [norm_rl2_sq, mkRL2_fst, mkRL2_snd]; simp
    simp [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]

private noncomputable def fstRL2 (m n : ℕ) : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.mkContinuous ⟨⟨fun v => v.ofLp.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun v => by
    have hsq : ‖v.ofLp.1‖ ^ 2 ≤ ‖v‖ ^ 2 := by rw [norm_rl2_sq]; linarith [sq_nonneg ‖v.ofLp.2‖]
    simpa using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def sndRL2 (m n : ℕ) : RL2 m n →L[ℝ] L2Vec n :=
  LinearMap.mkContinuous ⟨⟨fun v => v.ofLp.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun v => by
    have hsq : ‖v.ofLp.2‖ ^ 2 ≤ ‖v‖ ^ 2 := by rw [norm_rl2_sq]; linarith [sq_nonneg ‖v.ofLp.1‖]
    simpa using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma integral_norm_le_l2_norm {n : ℕ} (h : L2Vec n) :
    ∫ θ, ‖(h : ℝ → EuclideanSpace ℝ (Fin n)) θ‖ ∂unitMeasure ≤ ‖h‖ := by
  have h1 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all unitMeasure fun θ => norm_nonneg ((h : ℝ → EuclideanSpace ℝ (Fin n)) θ))
    (ae_of_all unitMeasure fun _ => zero_le_one)
    (by simpa using (Lp.memLp h).norm) (by simpa using memLp_const (1 : ℝ))
  have hunit : unitMeasure.real Set.univ = 1 := by
    simp [Measure.real, unitMeasure_def, unitIntervalNeg_def]
  have hnorm : (∫ θ, ‖(h : ℝ →
    EuclideanSpace ℝ (Fin n)) θ‖ ^ 2 ∂unitMeasure) ^ (2⁻¹ : ℝ) = ‖h‖ := by
    rw [← l2_norm_sq_eq h, show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (norm_nonneg h)]
  simpa [Real.rpow_two, hunit, hnorm] using h1

private noncomputable def pieERaw {K m : ℕ} (τ : Fin K → ℝ) (μ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin m)) (s : ℝ) : EuclideanSpace ℝ (Fin (m * K)) :=
  WithLp.toLp 2 fun idx =>
    μ * τ (finProdFinEquiv.symm idx).2 * Real.exp (μ * τ (finProdFinEquiv.symm idx).2 * s) *
      x₀.ofLp (finProdFinEquiv.symm idx).1

private lemma memLp_pieERaw {K m : ℕ} (τ : Fin K → ℝ) (μ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin m)) : MemLp (pieERaw τ μ x₀) 2 unitMeasure := by
  have hcont : Continuous (pieERaw τ μ x₀) :=
    (WithLp.linearEquiv 2 ℝ (Fin (m * K) → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
      (continuous_pi fun _ =>
        (continuous_const.mul (continuous_const.mul continuous_id).rexp).mul continuous_const)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  exact MemLp.of_bound hcont.aestronglyMeasurable M (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact hM s hs)

private lemma pieERaw_l2_norm_le {K m : ℕ} (τ : Fin K → ℝ) (hτ : ∀ k, 0 < τ k)
    {μ : ℝ} (hμ : 0 < μ) (x₀ : EuclideanSpace ℝ (Fin m)) :
    ‖(memLp_pieERaw τ μ x₀).toLp (pieERaw τ μ x₀)‖ ≤
      Real.sqrt (∑ k : Fin K, τ k / 2) * Real.sqrt μ * ‖x₀‖ := by
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _))).mp ?_
  rw [l2_norm_sq_toLp]
  have hpt : ∀ s : ℝ, ‖pieERaw τ μ x₀ s‖ ^ 2 = ∑ idx : Fin (m * K),
      (x₀.ofLp (finProdFinEquiv.symm idx).1) ^ 2 *
        (μ * τ (finProdFinEquiv.symm idx).2 *
          Real.exp (μ * τ (finProdFinEquiv.symm idx).2 * s)) ^ 2 := fun s => by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun idx _ => by simp only [pieERaw, Real.norm_eq_abs, sq_abs]; ring
  simp_rw [hpt]
  rw [(integrable_and_integral_unit_sum Finset.univ (fun idx s =>
      (x₀.ofLp (finProdFinEquiv.symm idx).1) ^ 2 *
        (μ * τ (finProdFinEquiv.symm idx).2 *
          Real.exp (μ * τ (finProdFinEquiv.symm idx).2 * s)) ^ 2) fun idx _ => by
    have hcont : Continuous (fun s => (x₀.ofLp (finProdFinEquiv.symm idx).1) ^ 2 *
        (μ * τ (finProdFinEquiv.symm idx).2 *
          Real.exp (μ * τ (finProdFinEquiv.symm idx).2 * s)) ^ 2) :=
      continuous_const.mul ((continuous_const.mul (continuous_const.mul continuous_id).rexp).pow 2)
    exact hcont.continuousOn.integrableOn_Icc).2]
  have hle : (∑ idx : Fin (m * K), ∫ s, (x₀.ofLp (finProdFinEquiv.symm idx).1) ^ 2 *
        (μ * τ (finProdFinEquiv.symm idx).2 *
          Real.exp (μ * τ (finProdFinEquiv.symm idx).2 * s)) ^ 2 ∂unitMeasure) ≤
      ∑ idx : Fin (m * K),
        (x₀.ofLp (finProdFinEquiv.symm idx).1) ^ 2 * (μ * τ (finProdFinEquiv.symm idx).2 / 2) :=
    Finset.sum_le_sum fun idx _ => by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_exp_mul_sq_le (mul_pos hμ (hτ (finProdFinEquiv.symm idx).2))) (sq_nonneg _)
  refine le_trans hle ?_
  have hreindex : (∑ idx : Fin (m * K),
        (x₀.ofLp (finProdFinEquiv.symm idx).1) ^ 2 * (μ * τ (finProdFinEquiv.symm idx).2 / 2)) =
      (∑ j : Fin m, (x₀.ofLp j) ^ 2) * (μ * ∑ k : Fin K, τ k / 2) := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have hx0_sq : ∑ j : Fin m, (x₀.ofLp j) ^ 2 = ‖x₀‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ => by simp [Real.norm_eq_abs]
  rw [hreindex, hx0_sq, mul_pow, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun k _ => by linarith [hτ k]), Real.sq_sqrt (le_of_lt hμ)]
  ring_nf; exact le_rfl

private noncomputable def pieE {K m : ℕ} (τ : Fin K → ℝ) (hτ : ∀ k, 0 < τ k)
    {μ : ℝ} (hμ : 0 < μ) : EuclideanSpace ℝ (Fin m) →L[ℝ] L2Vec (m * K) :=
  LinearMap.mkContinuous
    ⟨⟨fun x₀ => (memLp_pieERaw τ μ x₀).toLp (pieERaw τ μ x₀), fun x₁ x₂ => by
        rw [Lp.ext_iff]
        filter_upwards [(memLp_pieERaw τ μ (x₁ + x₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_pieERaw τ μ x₁).toLp _) ((memLp_pieERaw τ μ x₂).toLp _),
          (memLp_pieERaw τ μ x₁).coeFn_toLp, (memLp_pieERaw τ μ x₂).coeFn_toLp] with s h12 ha h1 h2
        rw [h12, ha, Pi.add_apply, h1, h2]; ext idx; simp [pieERaw]; ring⟩,
      fun c x₀ => by
        rw [Lp.ext_iff]; simp only [RingHom.id_apply]
        filter_upwards [(memLp_pieERaw τ μ (c • x₀)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_pieERaw τ μ x₀).toLp _),
          (memLp_pieERaw τ μ x₀).coeFn_toLp] with s hc hsm h1
        rw [hc, hsm, Pi.smul_apply, h1]; ext idx; simp [pieERaw]; ring⟩
    (Real.sqrt (∑ k : Fin K, τ k / 2) * Real.sqrt μ) (pieERaw_l2_norm_le τ hτ hμ)

private noncomputable def pieV1CLM {K m : ℕ} (τ : Fin K → ℝ) :
    EuclideanSpace ℝ (Fin (m * K)) →L[ℝ] EuclideanSpace ℝ (Fin (m * K)) :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun v => WithLp.toLp 2 fun idx => -τ (finProdFinEquiv.symm idx).2 * v.ofLp idx,
      fun _ _ => by ext idx; simp [mul_add]⟩,
      fun c _ => by ext idx; simp [RingHom.id_apply]; ring⟩

private lemma volterraExp_abs_le {a : ℝ} (ha : 0 < a) {n : ℕ} (h : L2Vec n) (idx : Fin n)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    |volterraExp a (fun θ => (h : ℝ → EuclideanSpace ℝ (Fin n)) θ idx) s| ≤ ‖h‖ := by
  have hf_int : Integrable (fun θ => ‖(h : ℝ → EuclideanSpace ℝ (Fin n)) θ‖)
      (volume.restrict (Set.Ioc s 0)) := by
    rw [vol_restrict_ioc_right hs]; exact ((Lp.memLp h).integrable one_le_two).norm.restrict
  calc |volterraExp a (fun θ => (h : ℝ → EuclideanSpace ℝ (Fin n)) θ idx) s|
      = ‖∫ θ in Set.Ioc s 0, Real.exp (a * (s - θ)) *
          (h : ℝ → EuclideanSpace ℝ (Fin n)) θ idx‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ θ in Set.Ioc s 0, ‖Real.exp (a * (s - θ)) *
          (h : ℝ → EuclideanSpace ℝ (Fin n)) θ idx‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ θ in Set.Ioc s 0, ‖(h : ℝ → EuclideanSpace ℝ (Fin n)) θ‖ := by
        refine integral_mono_ae (volterraExp_integrand_integrable ha
          (integrable_coord_unit h idx) hs).norm hf_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (a * (s - θ)) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha) (by linarith [hθ.1]))
        calc Real.exp _ * |(h : ℝ → EuclideanSpace ℝ (Fin n)) θ idx|
            ≤ 1 * ‖(h : ℝ → EuclideanSpace ℝ (Fin n)) θ‖ :=
              mul_le_mul hexp (by simpa [Real.norm_eq_abs] using
                PiLp.norm_apply_le ((h : ℝ → EuclideanSpace ℝ (Fin n)) θ) idx)
                (abs_nonneg _) zero_le_one
          _ = ‖(h : ℝ → EuclideanSpace ℝ (Fin n)) θ‖ := one_mul _
    _ ≤ ∫ θ, ‖(h : ℝ → EuclideanSpace ℝ (Fin n)) θ‖ ∂unitMeasure := by
        rw [vol_restrict_ioc_right hs]
        exact setIntegral_le_integral ((Lp.memLp h).integrable one_le_two).norm
          (ae_of_all _ fun _ => norm_nonneg _)
    _ ≤ ‖h‖ := integral_norm_le_l2_norm h

private noncomputable def pieV2Raw {K m : ℕ} (τ : Fin K → ℝ) (μ : ℝ) (h : L2Vec (m * K)) (s : ℝ) :
    EuclideanSpace ℝ (Fin (m * K)) :=
  WithLp.toLp 2 fun idx =>
    let c := τ (finProdFinEquiv.symm idx).2
    μ * c ^ 2 * volterraExp (μ * c) (fun θ => (h : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx) s

private lemma pieV2Raw_norm_le {K m : ℕ} (τ : Fin K → ℝ) (hτ : ∀ k, 0 < τ k)
    {μ : ℝ} (hμ : 0 < μ) (h : L2Vec (m * K)) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    ‖pieV2Raw τ μ h s‖ ≤ Real.sqrt (m * K : ℕ) * (μ * (∑ k : Fin K, τ k) ^ 2) * ‖h‖ := by
  set C := ∑ k : Fin K, τ k
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun k _ => le_of_lt (hτ k)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (le_of_lt hμ) (sq_nonneg C))) (norm_nonneg h))).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hcoord : ∀ idx : Fin (m * K), ‖(pieV2Raw τ μ h s).ofLp idx‖ ^ 2 ≤ (μ * C ^ 2 * ‖h‖) ^ 2 := by
    intro idx
    have hk := hτ (finProdFinEquiv.symm idx).2
    have hc : τ (finProdFinEquiv.symm idx).2 ≤ C :=
      Finset.single_le_sum (fun k _ => le_of_lt (hτ k)) (Finset.mem_univ _)
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg (le_of_lt hμ) (sq_nonneg C)) (norm_nonneg h))).mpr ?_
    simp only [pieV2Raw, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg (le_of_lt hμ) (sq_nonneg _))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (le_of_lt hk) hC0).mpr hc)
      (le_of_lt hμ)) (volterraExp_abs_le (mul_pos hμ hk) h idx hs) (abs_nonneg _)
      (mul_nonneg (le_of_lt hμ) (sq_nonneg C))
  have hsq_mk : Real.sqrt (m * K : ℕ) ^ 2 = (m * K : ℕ) := Real.sq_sqrt (Nat.cast_nonneg _)
  calc ∑ idx : Fin (m * K), ‖(pieV2Raw τ μ h s).ofLp idx‖ ^ 2
      ≤ ∑ _idx : Fin (m * K), (μ * C ^ 2 * ‖h‖) ^ 2 := Finset.sum_le_sum fun idx _ => hcoord idx
    _ = ((m * K : ℕ) : ℝ) * (μ * C ^ 2 * ‖h‖) ^ 2 := by simp
    _ = (Real.sqrt (m * K : ℕ) * (μ * C ^ 2) * ‖h‖) ^ 2 := by
        rw [show (Real.sqrt (m * K : ℕ) * (μ * C ^ 2) * ‖h‖) ^ 2 =
          Real.sqrt (m * K : ℕ) ^ 2 * (μ * C ^ 2 * ‖h‖) ^ 2 by ring, hsq_mk]

private lemma memLp_pieV2Raw {K m : ℕ} (τ : Fin K → ℝ) (hτ : ∀ k, 0 < τ k)
    {μ : ℝ} (hμ : 0 < μ) (h : L2Vec (m * K)) : MemLp (pieV2Raw τ μ h) 2 unitMeasure := by
  have hcont : ContinuousOn (pieV2Raw τ μ h) (Set.Icc (-1 : ℝ) 0) :=
    (WithLp.linearEquiv 2 ℝ (Fin (m * K) →
      ℝ)).symm.toContinuousLinearEquiv.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun idx =>
        continuousOn_const.mul (volterraExp_continuousOn (integrable_coord_unit h idx)))
  refine MemLp.of_bound (hcont.aestronglyMeasurable measurableSet_Icc)
    (Real.sqrt (m * K : ℕ) * (μ * (∑ k : Fin K, τ k) ^ 2) * ‖h‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact pieV2Raw_norm_le τ hτ hμ h hs

private lemma pieV2_add {K m : ℕ} (τ : Fin K → ℝ) (hτ : ∀ k, 0 < τ k)
    {μ : ℝ} (hμ : 0 < μ) (h₁ h₂ : L2Vec (m * K)) :
    (memLp_pieV2Raw τ hτ hμ (h₁ + h₂)).toLp (pieV2Raw τ μ (h₁ + h₂)) =
    (memLp_pieV2Raw τ hτ hμ h₁).toLp (pieV2Raw τ μ h₁) +
      (memLp_pieV2Raw τ hτ hμ h₂).toLp (pieV2Raw τ μ h₂) := by
  rw [Lp.ext_iff]
  filter_upwards [(memLp_pieV2Raw τ hτ hμ (h₁ + h₂)).coeFn_toLp,
    Lp.coeFn_add ((memLp_pieV2Raw τ hτ hμ h₁).toLp _) ((memLp_pieV2Raw τ hτ hμ h₂).toLp _),
    (memLp_pieV2Raw τ hτ hμ h₁).coeFn_toLp, (memLp_pieV2Raw τ hτ hμ h₂).coeFn_toLp,
    ae_restrict_mem measurableSet_Icc] with s h12 ha h1 h2 hsIcc
  rw [h12, ha, Pi.add_apply, h1, h2]; ext idx
  simp only [pieV2Raw, WithLp.ofLp_add, Pi.add_apply, volterraExp]
  have hk := hτ (finProdFinEquiv.symm idx).2
  rw [← mul_add, ← integral_add
    (volterraExp_integrand_integrable (mul_pos hμ hk) (integrable_coord_unit h₁ idx) hsIcc)
    (volterraExp_integrand_integrable (mul_pos hμ hk) (integrable_coord_unit h₂ idx) hsIcc),
    vol_restrict_ioc_right hsIcc]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_add h₁ h₂)] with θ hθ
  rw [hθ, Pi.add_apply, WithLp.ofLp_add, Pi.add_apply, mul_add]

private lemma pieV2_smul {K m : ℕ} (τ : Fin K → ℝ) (hτ : ∀ k, 0 < τ k)
    {μ : ℝ} (hμ : 0 < μ) (c : ℝ) (h : L2Vec (m * K)) :
    (memLp_pieV2Raw τ hτ hμ (c • h)).toLp (pieV2Raw τ μ (c • h)) =
    c • (memLp_pieV2Raw τ hτ hμ h).toLp (pieV2Raw τ μ h) := by
  rw [Lp.ext_iff]
  filter_upwards [(memLp_pieV2Raw τ hτ hμ (c • h)).coeFn_toLp,
    Lp.coeFn_smul c ((memLp_pieV2Raw τ hτ hμ h).toLp _),
    (memLp_pieV2Raw τ hτ hμ h).coeFn_toLp,
    ae_restrict_mem measurableSet_Icc] with s hc hsm h1 hsIcc
  rw [hc, hsm, Pi.smul_apply, h1]; ext idx
  simp only [pieV2Raw, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, volterraExp,
    vol_restrict_ioc_right hsIcc]
  rw [mul_left_comm]; congr 1; rw [← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c h)] with θ hθ
  rw [hθ, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring

private lemma pieV2_norm_le {K m : ℕ} (τ : Fin K → ℝ) (hτ : ∀ k, 0 < τ k)
    {μ : ℝ} (hμ : 0 < μ) (h : L2Vec (m * K)) :
    ‖(memLp_pieV2Raw τ hτ hμ h).toLp (pieV2Raw τ μ h)‖ ≤
      Real.sqrt (m * K : ℕ) * (μ * (∑ k : Fin K, τ k) ^ 2) * ‖h‖ := by
  set B := Real.sqrt (m * K : ℕ) * (μ * (∑ k : Fin K, τ k) ^ 2) * ‖h‖
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (le_of_lt hμ) (sq_nonneg _))) (norm_nonneg h)
  refine (sq_le_sq₀ (norm_nonneg _) hB0).mp ?_
  rw [l2_norm_sq_toLp, ← show ∫ _s, B ^ 2 ∂unitMeasure = B ^ 2 by
    simp [unitMeasure_def, unitIntervalNeg_def]]
  refine integral_mono_ae (memLp_pieV2Raw τ hτ hμ h).norm.integrable_sq (integrable_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (sq_le_sq₀ (norm_nonneg _) hB0).mpr (pieV2Raw_norm_le τ hτ hμ h hs)

private noncomputable def pieV {K m : ℕ} (τ : Fin K → ℝ) (hτ : ∀ k, 0 < τ k)
    {μ : ℝ} (hμ : 0 < μ) : L2Vec (m * K) →L[ℝ] L2Vec (m * K) :=
  (pieV1CLM τ).compLpL 2 unitMeasure +
    LinearMap.mkContinuous
      ⟨⟨fun h => (memLp_pieV2Raw τ hτ hμ h).toLp (pieV2Raw τ μ h), pieV2_add τ hτ hμ⟩,
        fun c h => pieV2_smul τ hτ hμ c h⟩
      (Real.sqrt (m * K : ℕ) * (μ * (∑ k : Fin K, τ k) ^ 2)) (pieV2_norm_le τ hτ hμ)

private lemma piePencil_apply_snd_ae {K m n_u : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n_u) ℝ) (τ : Fin K → ℝ)
    (K_op : RL2 m (m * K) →L[ℝ] EuclideanSpace ℝ (Fin n_u)) (μ : ℝ) (v : RL2 m (m * K)) :
    ∀ᵐ s ∂unitMeasure,
      (((μ • pieT K m - (pieA A Aᵢ τ + (pieB K B).comp K_op)) v).ofLp.2 :
        ℝ → EuclideanSpace ℝ (Fin (m * K))) s =
      WithLp.toLp 2 fun idx =>
        μ * (v.ofLp.1.ofLp (finProdFinEquiv.symm idx).1 -
          ∫ θ in Set.Ioc s 0, (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx) -
        (τ (finProdFinEquiv.symm idx).2)⁻¹ *
          (v.ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) s idx := by
  have hsnd_eq : ((μ • pieT K m - (pieA A Aᵢ τ + (pieB K B).comp K_op)) v).ofLp.2 =
      μ • (pieT K m v).ofLp.2 - (pieA A Aᵢ τ v).ofLp.2 := by
    change μ • (pieT K m v).ofLp.2 - ((pieA A Aᵢ τ v).ofLp.2 + (pieB K B (K_op v)).ofLp.2) = _
    rw [pieB_apply_snd, add_zero]
  rw [hsnd_eq]
  filter_upwards [Lp.coeFn_sub (μ • (pieT K m v).ofLp.2) (pieA A Aᵢ τ v).ofLp.2,
    Lp.coeFn_smul μ (pieT K m v).ofLp.2,
    pieT_apply_snd_ae K m v, pieA_apply_snd_ae A Aᵢ τ v] with s hsub hsm ht ha
  rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, ht, ha]; ext idx; simp [smul_eq_mul]

private lemma volterra_right_inv_scalar {μ c x₀ : ℝ} (hμ : 0 < μ) (hc : 0 < c) {f : ℝ → ℝ}
    (hf : Integrable f unitMeasure) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    ∫ θ in Set.Ioc s 0,
      ((μ * c * Real.exp (μ * c * θ) * x₀) +
        ((-c * f θ) + (μ * c ^ 2 * volterraExp (μ * c) f θ))) =
    (1 - Real.exp (μ * c * s)) * x₀ - c * volterraExp (μ * c) f s := by
  rw [vol_restrict_ioc_right hs]
  have hi1 : Integrable (fun θ => μ * c * Real.exp (μ * c * θ) * x₀)
      (unitMeasure.restrict (Set.Ioc s 0)) :=
    ((continuous_const.mul (continuous_const.mul continuous_id).rexp).mul
      continuous_const).continuousOn.integrableOn_Icc.mono_set
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hs.1))
  have hi2 : Integrable (fun θ => -c * f θ) (unitMeasure.restrict (Set.Ioc s 0)) :=
    (hf.const_mul (-c)).restrict
  have hi3 : Integrable (fun θ => μ * c ^ 2 * volterraExp (μ * c) f θ)
      (unitMeasure.restrict (Set.Ioc s 0)) :=
    (continuousOn_const.mul (volterraExp_continuousOn hf)).integrableOn_Icc.mono_set
      (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hs.1))
  have hi23 : Integrable (fun θ => (-c * f θ) + (μ * c ^ 2 * volterraExp (μ * c) f θ))
      (unitMeasure.restrict (Set.Ioc s 0)) := hi2.add hi3
  rw [integral_add hi1 hi23, integral_add hi2 hi3, ← vol_restrict_ioc_right hs,
    integral_mul_const, integral_exp_mul_tail hs.2, integral_const_mul, integral_const_mul]
  have hvol := volterraExp_integral_identity (mul_pos hμ hc) hf hs
  nlinarith

private lemma piePencil_snd_right_inv {K m n_u : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n_u) ℝ) (τ : Fin K → ℝ) (hτ : ∀ k, 0 < τ k)
    (K_op : RL2 m (m * K) →L[ℝ] EuclideanSpace ℝ (Fin n_u)) {μ : ℝ} (hμ : 0 < μ)
    (x₀ : EuclideanSpace ℝ (Fin m)) (h : L2Vec (m * K)) :
    ((μ • pieT K m - (pieA A Aᵢ τ + (pieB K B).comp K_op))
      (mkRL2 x₀ (pieE τ hτ hμ x₀ + pieV τ hτ hμ h))).ofLp.2 = h := by
  set g := pieE τ hτ hμ x₀ + pieV τ hτ hμ h
  have hg_ae : ∀ᵐ s ∂unitMeasure, (g : ℝ → EuclideanSpace ℝ (Fin (m * K))) s =
      pieERaw τ μ x₀ s + (pieV1CLM τ ((h : ℝ → EuclideanSpace ℝ (Fin (m * K))) s) +
        pieV2Raw τ μ h s) := by
    set v1 := (pieV1CLM (m := m) τ).compLpL 2 unitMeasure h
    set v2 := (memLp_pieV2Raw τ hτ hμ h).toLp (pieV2Raw τ μ h)
    filter_upwards [Lp.coeFn_add (pieE τ hτ hμ x₀) (pieV τ hτ hμ h), Lp.coeFn_add v1 v2,
      (memLp_pieERaw τ μ x₀).coeFn_toLp,
      (pieV1CLM (m := m) τ).coeFn_compLpL (p := 2) (μ := unitMeasure) h,
      (memLp_pieV2Raw τ hτ hμ h).coeFn_toLp] with s ha1 ha2 he h1 h2
    rw [ha1, Pi.add_apply, show pieV τ hτ hμ h = v1 + v2 from rfl, ha2, Pi.add_apply,
      show pieE τ hτ hμ x₀ = (memLp_pieERaw τ μ x₀).toLp _ from rfl, he, h1, h2]
  rw [Lp.ext_iff]
  filter_upwards [piePencil_apply_snd_ae A Aᵢ B τ K_op μ (mkRL2 x₀ g),
    hg_ae, ae_restrict_mem measurableSet_Icc] with s hpen hg_s hsIcc
  rw [unitIntervalNeg_def] at hsIcc; rw [hpen]; ext idx
  have hc0 : 0 < τ (finProdFinEquiv.symm idx).2 := hτ _
  have hint_g : ∫ θ in Set.Ioc s 0, (g : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ idx =
      (1 - Real.exp (μ * τ (finProdFinEquiv.symm idx).2 * s)) *
        x₀.ofLp (finProdFinEquiv.symm idx).1 -
      τ (finProdFinEquiv.symm idx).2 * volterraExp (μ * τ (finProdFinEquiv.symm idx).2)
        (fun r => (h : ℝ → EuclideanSpace ℝ (Fin (m * K))) r idx) s := by
    rw [← volterra_right_inv_scalar hμ hc0 (integrable_coord_unit h idx) hsIcc,
      vol_restrict_ioc_right hsIcc]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hg_ae] with θ hθ
    rw [hθ]; simp [pieERaw, pieV1CLM, pieV2Raw]
  have hgs : (g : ℝ → EuclideanSpace ℝ (Fin (m * K))) s idx =
      μ * τ (finProdFinEquiv.symm idx).2 * Real.exp (μ * τ (finProdFinEquiv.symm idx).2 * s) *
        x₀.ofLp (finProdFinEquiv.symm idx).1 +
      (-τ (finProdFinEquiv.symm idx).2 * (h : ℝ → EuclideanSpace ℝ (Fin (m * K))) s idx +
        μ * (τ (finProdFinEquiv.symm idx).2) ^ 2 *
          volterraExp (μ * τ (finProdFinEquiv.symm idx).2)
            (fun r => (h : ℝ → EuclideanSpace ℝ (Fin (m * K))) r idx) s) := by
    rw [hg_s]; simp [pieERaw, pieV1CLM, pieV2Raw]
  simp only [mkRL2_fst, mkRL2_snd]; rw [hint_g, hgs]
  have hcne : τ (finProdFinEquiv.symm idx).2 ≠ 0 := ne_of_gt hc0
  field_simp; ring

private lemma piePencil_snd_unique {K m n_u : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n_u) ℝ) (τ : Fin K → ℝ) (hτ : ∀ k, 0 < τ k)
    (K_op : RL2 m (m * K) →L[ℝ] EuclideanSpace ℝ (Fin n_u)) {μ : ℝ} (hμ : 0 < μ)
    (v : RL2 m (m * K)) :
    v.ofLp.2 = pieE τ hτ hμ v.ofLp.1 +
      pieV τ hτ hμ ((μ • pieT K m - (pieA A Aᵢ τ + (pieB K B).comp K_op)) v).ofLp.2 := by
  set L := μ • pieT K m - (pieA A Aᵢ τ + (pieB K B).comp K_op)
  set g' := pieE τ hτ hμ v.ofLp.1 + pieV τ hτ hμ (L v).ofLp.2
  set w := v.ofLp.2 - g'
  suffices hw0 : w = 0 from sub_eq_zero.mp hw0
  have hLw : (L (mkRL2 0 w)).ofLp.2 = 0 := by
    rw [show mkRL2 (0 : EuclideanSpace ℝ (Fin m)) w = v - mkRL2 v.ofLp.1 g' from
      rl2_ext (by simp [mkRL2_fst']) (by simp [mkRL2_snd', w]), map_sub]
    change (L v).ofLp.2 - (L (mkRL2 v.ofLp.1 g')).ofLp.2 = 0
    rw [piePencil_snd_right_inv A Aᵢ B τ hτ K_op hμ v.ofLp.1 (L v).ofLp.2, sub_self]
  refine l2vec_eq_zero_of_coords fun idx => volterra_unique_ae
    (a := μ * τ (finProdFinEquiv.symm idx).2) (integrable_coord_unit w idx) ?_
  filter_upwards [piePencil_apply_snd_ae A Aᵢ B τ K_op μ (mkRL2 0 w),
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin (m * K))) 2 unitMeasure] with s hs hs0
  have hidx := congrArg (fun z : EuclideanSpace ℝ (Fin (m * K)) => z.ofLp idx)
    ((show ((L (mkRL2 0 w)).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) s = 0 by
      rw [hLw]; exact hs0).symm.trans hs)
  simp only [WithLp.ofLp_zero, Pi.zero_apply, mkRL2_fst, mkRL2_snd, zero_sub] at hidx
  have hc0 : τ (finProdFinEquiv.symm idx).2 ≠ 0 := ne_of_gt (hτ _)
  have := congrArg (fun t => -τ (finProdFinEquiv.symm idx).2 * t) hidx.symm
  field_simp [hc0] at this; linarith

/-! ### Main Public Theorems -/

public section

/-- The PIE state operator $\mathcal{T} \in \mathcal{L}(\mathbb{R}L_2^{m, mK})$ is injective. -/
theorem pieT_injective (K m : ℕ) : Function.Injective (pieT K m) := by
  intro x y hxy
  have hsub : pieT K m (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  suffices h0 : x - y = 0 from sub_eq_zero.mp h0
  have h1 : (x - y).ofLp.1 = 0 := by
    have := congrArg (fun v : RL2 m (m * K) => v.ofLp.1) hsub; rwa [pieT_apply_fst] at this
  have h2 : (x - y).ofLp.2 = 0 := by
    have hsnd : (pieT K m (x - y)).ofLp.2 = 0 := congrArg (fun v => v.ofLp.2) hsub
    refine l2vec_eq_zero_of_coords fun idx =>
      ae_eq_zero_of_tail_zero (integrable_coord_unit (x - y).ofLp.2 idx) ?_
    filter_upwards [pieT_apply_snd_ae K m (x - y),
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin (m * K))) 2 unitMeasure] with s hs hs0
    have hidx := congrArg (fun z : EuclideanSpace ℝ (Fin (m * K)) => z.ofLp idx)
      ((show ((pieT K m (x - y)).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) s = 0 by
        rw [hsnd]; exact hs0).symm.trans hs)
    simp only [WithLp.ofLp_zero, Pi.zero_apply, h1, zero_sub] at hidx
    exact neg_eq_zero.mp hidx.symm
  exact rl2_ext h1 h2

/-- The Hilbert-space adjoint $\mathcal{T}^* \in \mathcal{L}(\mathbb{R}L_2^{m, mK})$ is
injective. -/
theorem pieT_adjoint_injective (K m : ℕ) : Function.Injective (pieT K m).adjoint := by
  intro x y hxy
  have hsub : (pieT K m).adjoint (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  suffices h0 : x - y = 0 from sub_eq_zero.mp h0
  rw [pieT_def, ← FourPIParams.adjointParams_toCLM] at hsub
  have h2 : (x - y).ofLp.2 = 0 := by
    have hsnd : ((pieTParams K m).adjointParams.toCLM (x - y)).ofLp.2 = 0 :=
      congrArg (fun v => v.ofLp.2) hsub
    refine l2vec_eq_zero_of_coords fun idx =>
      ae_eq_zero_of_head_zero (integrable_coord_unit (x - y).ofLp.2 idx) ?_
    filter_upwards [FourPIParams.toCLM_apply_snd_ae (pieTParams K m).adjointParams (x - y),
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin (m * K))) 2 unitMeasure] with s hs hs0
    have hidx := congrArg (fun z : EuclideanSpace ℝ (Fin (m * K)) => z.ofLp idx)
      ((show (((pieTParams K m).adjointParams.toCLM (x - y)).ofLp.2 :
        ℝ → EuclideanSpace ℝ (Fin (m * K))) s = 0 by rw [hsnd]; exact hs0).symm.trans hs)
    simp only [FourPIParams.adjointParams_Q₂, FourPIParams.adjointParams_R₀,
      FourPIParams.adjointParams_R₁, FourPIParams.adjointParams_R₂,
      WithLp.ofLp_zero, Pi.zero_apply, evalPoly2_swapPoly2] at hidx
    rw [pieTParams_def] at hidx
    simp only [Pi.zero_apply, Polynomial.eval_zero, zero_mul, Finset.sum_const_zero,
      evalPoly2_zero, integral_zero, zero_add, add_zero] at hidx
    rw [Finset.sum_eq_single idx (fun _ _ hne => by simp [hne])
      (fun h => absurd (Finset.mem_univ _) h)] at hidx
    simp only [↓reduceIte, evalPoly2_neg_one, neg_one_mul, integral_neg] at hidx; linarith
  have h1 : (x - y).ofLp.1 = 0 := by
    have hfst := congrArg (fun v : RL2 m (m * K) => v.ofLp.1) hsub
    rw [FourPIParams.toCLM_apply_fst] at hfst; ext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin m) => z.ofLp i) hfst
    simp only [FourPIParams.adjointParams_P, FourPIParams.adjointParams_Q₁, WithLp.ofLp_zero] at hi
    rw [pieTParams_def] at hi; simp only [Matrix.transpose_one, Matrix.one_apply] at hi
    have hq0 : ∀ j : Fin (m * K), ∫ θ,
        (if (finProdFinEquiv.symm j).1 = i then (1 : Polynomial ℝ) else 0).eval θ *
          ((x - y).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ j ∂unitMeasure = 0 := fun j => by
      have h0 : (fun θ =>
          (if (finProdFinEquiv.symm j).1 = i then (1 : Polynomial ℝ) else 0).eval θ *
            ((x - y).ofLp.2 : ℝ → EuclideanSpace ℝ (Fin (m * K))) θ j) =ᵐ[unitMeasure] 0 := by
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin (m * K))) 2 unitMeasure] with θ hθ
        rw [h2, hθ]; simp
      rw [integral_congr_ae h0]; simp
    simp_rw [hq0, Finset.sum_const_zero, add_zero] at hi
    rw [Finset.sum_eq_single i (fun _ _ hji => by simp [Ne.symm hji])
      (fun h => absurd (Finset.mem_univ _) h)] at hi
    simpa using hi
  exact rl2_ext h1 h2

/-- For any multi-delay PIE system and bounded state-feedback operator `K_op`, there exists
$\mu > 0$ such that the closed-loop pencil $\mu \mathcal{T} - (\mathcal{A} + \mathcal{B} K)$
is invertible in $\mathcal{L}(\mathbb{R}L_2^{m, mK})$. -/
theorem exists_isUnit_piePencil {K m n_u : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n_u) ℝ) (τ : Fin K → ℝ) (hτ : ∀ k : Fin K, 0 < τ k)
    (K_op : RL2 m (m * K) →L[ℝ] EuclideanSpace ℝ (Fin n_u)) :
    ∃ μ : ℝ, 0 < μ ∧ IsUnit (μ • pieT K m - (pieA A Aᵢ τ + (pieB K B).comp K_op)) := by
  set A_cl := pieA A Aᵢ τ + (pieB K B).comp K_op
  set C_τ := Real.sqrt (∑ k : Fin K, τ k / 2)
  set M := ‖A_cl‖ * (1 + C_τ) + 1
  set μ := M ^ 2 + 1
  have hM0 : 0 < M := by linarith [mul_nonneg (norm_nonneg A_cl) (show 0 ≤ 1 + C_τ by positivity)]
  have hμ : 0 < μ := by linarith [sq_nonneg M]
  have hsqrt1 : 1 ≤ Real.sqrt μ := by simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ μ by nlinarith)
  have hM_le : M ≤ Real.sqrt μ := by
    simpa [Real.sqrt_sq (le_of_lt hM0)] using Real.sqrt_le_sqrt (show M ^ 2 ≤ μ by linarith)
  set E := pieE τ hτ hμ
  set V : L2Vec (m * K) →L[ℝ] L2Vec (m * K) := pieV τ hτ hμ
  set L := μ • pieT K m - A_cl
  set F : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (fstRL2 m (m * K)).comp (A_cl.comp (inlRL2 m (m * K) + (inrRL2 m (m * K)).comp E))
  have hFapp : ∀ x₀, F x₀ = (A_cl (mkRL2 x₀ (E x₀))).ofLp.1 := fun x₀ => by
    have hin : (inlRL2 m (m * K) + (inrRL2 m (m * K)).comp E) x₀ = mkRL2 x₀ (E x₀) :=
      rl2_ext (by simp [inlRL2, inrRL2, mkRL2_fst'])
        (by simp [inlRL2, inrRL2, mkRL2_snd'])
    change (A_cl ((inlRL2 m (m * K) + (inrRL2 m (m * K)).comp E) x₀)).ofLp.1 = _; rw [hin]
  have hF_norm : ‖F‖ ≤ ‖A_cl‖ * (1 + C_τ * Real.sqrt μ) := by
    refine ContinuousLinearMap.opNorm_le_bound F (mul_nonneg (norm_nonneg _) (by positivity))
      fun x₀ => ?_
    rw [hFapp]
    have hfst : ‖(A_cl (mkRL2 x₀ (E x₀))).ofLp.1‖ ≤ ‖A_cl (mkRL2 x₀ (E x₀))‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [norm_rl2_sq]; linarith [sq_nonneg ‖(A_cl (mkRL2 x₀ (E x₀))).ofLp.2‖])
    have hmk : ‖mkRL2 x₀ (E x₀)‖ ≤ ‖x₀‖ + ‖E x₀‖ :=
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp (by
        rw [norm_rl2_sq, mkRL2_fst, mkRL2_snd, add_sq]
        linarith [mul_nonneg (norm_nonneg x₀) (norm_nonneg (E x₀))])
    calc ‖(A_cl (mkRL2 x₀ (E x₀))).ofLp.1‖ ≤ ‖A_cl (mkRL2 x₀ (E x₀))‖ := hfst
      _ ≤ ‖A_cl‖ * ‖mkRL2 x₀ (E x₀)‖ := A_cl.le_opNorm _
      _ ≤ ‖A_cl‖ * (‖x₀‖ + C_τ * Real.sqrt μ * ‖x₀‖) := mul_le_mul_of_nonneg_left
          (le_trans hmk (add_le_add le_rfl (pieERaw_l2_norm_le τ hτ hμ x₀))) (norm_nonneg _)
      _ = ‖A_cl‖ * (1 + C_τ * Real.sqrt μ) * ‖x₀‖ := by ring
  have hT_lt : ‖μ⁻¹ • F‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hμ))]
    have h1 := mul_le_mul_of_nonneg_left (show 1 + C_τ * Real.sqrt μ ≤ (1 + C_τ) * Real.sqrt μ by
      nlinarith) (norm_nonneg A_cl)
    have h2 : ‖A_cl‖ * (1 + C_τ) * Real.sqrt μ < M * Real.sqrt μ :=
      mul_lt_mul_of_pos_right (by dsimp [M]; linarith) (Real.sqrt_pos.mpr hμ)
    have h3 : M * Real.sqrt μ ≤ μ :=
      le_trans (mul_le_mul_of_nonneg_right hM_le (Real.sqrt_nonneg _))
        (Real.mul_self_sqrt (le_of_lt hμ)).le
    exact (inv_mul_lt_one₀ hμ).mpr (by linarith)
  set U := Units.oneSub (μ⁻¹ • F) hT_lt
  set S : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) := μ⁻¹ • (↑U⁻¹ : _ →L[ℝ] _)
  have hSR : ∀ z, μ • S z - F (S z) = z := fun z => by
    have hApp := congrArg (fun T : _ →L[ℝ] _ => T z) U.mul_inv
    change ((1 - μ⁻¹ • F) ((↑U⁻¹ : _ →L[ℝ] _) z)) = z at hApp
    change μ • (μ⁻¹ • (↑U⁻¹ : _ →L[ℝ] _) z) - F (μ⁻¹ • (↑U⁻¹ : _ →L[ℝ] _) z) = z
    rw [map_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hμ), one_smul]; exact hApp
  have hSL : ∀ x₀, S (μ • x₀ - F x₀) = x₀ := fun x₀ => by
    have hApp := congrArg (fun T : _ →L[ℝ] _ => T x₀) U.inv_mul
    change ((↑U⁻¹ : _ →L[ℝ] _) ((1 - μ⁻¹ • F) x₀)) = x₀ at hApp
    rw [show S (μ • x₀ - F x₀) = (↑U⁻¹ : _ →L[ℝ] _) (μ⁻¹ • (μ • x₀ - F x₀)) by simp [S, map_smul],
      smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hμ), one_smul]; exact hApp
  set G : L2Vec (m * K) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (fstRL2 m (m * K)).comp (A_cl.comp ((inrRL2 m (m * K)).comp V))
  set X_inv := S.comp (fstRL2 m (m * K) + G.comp (sndRL2 m (m * K)))
  set L_inv := (inlRL2 m (m * K)).comp X_inv +
    (inrRL2 m (m * K)).comp (E.comp X_inv + V.comp (sndRL2 m (m * K)))
  have hLinv_app : ∀ y, L_inv y = mkRL2 (X_inv y) (E (X_inv y) + V y.ofLp.2) := fun y =>
    rl2_ext (by simp [L_inv, inlRL2, inrRL2, mkRL2_fst'])
      (by simp [L_inv, inlRL2, inrRL2, sndRL2, mkRL2_snd'])
  have hright : L * L_inv = 1 := by
    ext1 y; change L (L_inv y) = y; rw [hLinv_app]
    refine rl2_ext ?_ (piePencil_snd_right_inv A Aᵢ B τ hτ K_op hμ (X_inv y) y.ofLp.2)
    have hL1 : (L (mkRL2 (X_inv y) (E (X_inv y) + V y.ofLp.2))).ofLp.1 =
        μ • X_inv y - (A_cl (mkRL2 (X_inv y) (E (X_inv y) + V y.ofLp.2))).ofLp.1 := by
      have h1 : (L (mkRL2 (X_inv y) (E (X_inv y) + V y.ofLp.2))).ofLp.1 =
          μ • (pieT K m (mkRL2 (X_inv y) (E (X_inv y) + V y.ofLp.2))).ofLp.1 -
          (A_cl (mkRL2 (X_inv y) (E (X_inv y) + V y.ofLp.2))).ofLp.1 := rfl
      rw [h1, pieT_apply_fst, mkRL2_fst]
    have hFG : (A_cl (mkRL2 (X_inv y) (E (X_inv y) + V y.ofLp.2))).ofLp.1 =
        F (X_inv y) + G y.ofLp.2 := by
      rw [show mkRL2 (X_inv y) (E (X_inv y) + V y.ofLp.2) =
          mkRL2 (X_inv y) (E (X_inv y)) + mkRL2 0 (V y.ofLp.2) from
        rl2_ext (by simp [mkRL2_fst']) (by simp [mkRL2_snd']), map_add, hFapp]; rfl
    rw [hL1, hFG, sub_add_eq_sub_sub, show X_inv y = S (y.ofLp.1 + G y.ofLp.2) from rfl,
      hSR (y.ofLp.1 + G y.ofLp.2), add_sub_cancel_right]
  have hleft : L_inv * L = 1 := by
    ext1 x; change L_inv (L x) = x; rw [hLinv_app]
    have hx2 : x.ofLp.2 = E x.ofLp.1 + V (L x).ofLp.2 :=
      piePencil_snd_unique A Aᵢ B τ hτ K_op hμ x
    have hX : X_inv (L x) = x.ofLp.1 := by
      have hL1 : (L x).ofLp.1 = μ • x.ofLp.1 - (A_cl x).ofLp.1 := by
        have h1 : (L x).ofLp.1 = μ • (pieT K m x).ofLp.1 - (A_cl x).ofLp.1 := rfl
        rw [h1, pieT_apply_fst]
      have hA1 : (A_cl x).ofLp.1 = F x.ofLp.1 + G (L x).ofLp.2 := by
        conv_lhs => rw [show x = mkRL2 x.ofLp.1 (E x.ofLp.1) + mkRL2 0 (V (L x).ofLp.2) from
          rl2_ext (by simp [mkRL2_fst']) (by simpa [mkRL2_snd'] using hx2)]
        rw [map_add, hFapp]; rfl
      have harg : (fstRL2 m (m * K) + G.comp (sndRL2 m (m * K))) (L x) =
          μ • x.ofLp.1 - F x.ofLp.1 := by
        change (L x).ofLp.1 + G (L x).ofLp.2 = _; rw [hL1, hA1]; abel
      change S ((fstRL2 m (m * K) + G.comp (sndRL2 m (m * K))) (L x)) = x.ofLp.1
      rw [harg, hSL]
    exact rl2_ext (by rw [mkRL2_fst, hX]) (by rw [mkRL2_snd, hX, ← hx2])
  exact ⟨μ, hμ, ⟨⟨L, L_inv, hright, hleft⟩, rfl⟩⟩

end

end Papers.arxiv_2605_16631
