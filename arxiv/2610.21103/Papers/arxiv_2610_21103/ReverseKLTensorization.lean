module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuka Eshima, Amedeo Roberto Esposito,
   Andrea Paudice, "A One-Sided McDiarmid-Type Inequality for Heavy Tails via Reverse KL
   Tensorization", arXiv:2610.21103, https://arxiv.org/abs/2610.21103. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2610_21103.SubsetProjections
public import Papers.arxiv_2610_21103.VariationalEntropy
public import TauCeti.MeasureTheory.Integral.Pi

import Mathlib.Data.Finset.Powerset

/-!
# Reverse Kullback–Leibler Tensorization

This module formalizes the reverse Kullback–Leibler tensorization inequality for product measures
and mutually independent random variables from `arXiv:2610.21103`, formalized in Lean under
standard Lean axioms.

For `Measure.pi P` (and mutually independent `X : Fin n → Ω → 𝒳`) and measurable `h ≤ 0` almost
surely with `h ∈ L¹`, `klDiv (Measure.pi P) ((Measure.pi P).tilted h)` is bounded above by the
essential supremum of the sum of coordinatewise reverse divergences, together with the log-moment
generating function and real-valued essential supremum forms.

## Main declarations

* `Papers.arxiv_2610_21103.klDiv_tilted_le_essSup_sum_condTilted`,
  `Papers.arxiv_2610_21103.ofReal_log_integral_exp_sub_integral_le_essSup`,
  `Papers.arxiv_2610_21103.log_integral_exp_sub_integral_le_toReal_essSup`,
  `Papers.arxiv_2610_21103.klDiv_map_tilted_le_essSup`,
  `Papers.arxiv_2610_21103.ofReal_log_integral_exp_sub_integral_map_le_essSup`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2610.21103`): `\label{thm:reverse-kl}`
  and `\label{app:rKL_rigorous}`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real InformationTheory Set Filter Function
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2610_21103

section ReverseKLTensorization

private lemma measurable_update_right {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (x : Fin n → 𝒳) (k : Fin n) : Measurable (fun z ↦ Function.update x k z) := by
  refine Measurable.of_eval fun i ↦ ?_; by_cases hik : i = k
  · subst hik; simp only [Function.update_self]; exact measurable_id
  · simpa only [Function.update_of_ne hik] using measurable_const

private lemma integrable_of_integral_eq_one' {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {f : Ω → ℝ} (hf_int1 : ∫ x, f x ∂μ = 1) : Integrable f μ := by
  by_contra h; rw [integral_undef h] at hf_int1; norm_num at hf_int1

private lemma withDensity_finset_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (w : ι → ℝ≥0) (f : ι → α → ℝ)
    (hf_meas : ∀ i ∈ s, Measurable (f i)) (hf_nonneg : ∀ i ∈ s, ∀ x, 0 ≤ f i x) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (∑ i ∈ s, (w i : ℝ) * f i x)) =
      ∑ i ∈ s, w i • μ.withDensity (fun x ↦ ENNReal.ofReal (f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa_m := hf_meas a (Finset.mem_insert_self a s)
    have hfa_nn := hf_nonneg a (Finset.mem_insert_self a s)
    have hfs_m : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ hf_meas i (Finset.mem_insert_of_mem hi)
    have hfs_nn : ∀ i ∈ s, ∀ x, 0 ≤ f i x := fun i hi ↦ hf_nonneg i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ENNReal.ofReal (∑ i ∈ insert a s, (w i : ℝ) * f i x)) =
        (fun x ↦ (w a : ℝ≥0∞) * ENNReal.ofReal (f a x)) +
          (fun x ↦ ENNReal.ofReal (∑ i ∈ s, (w i : ℝ) * f i x)) := by
      ext x; rw [Finset.sum_insert ha, Pi.add_apply,
        ENNReal.ofReal_add (mul_nonneg (w a).coe_nonneg (hfa_nn x))
          (Finset.sum_nonneg fun i hi ↦ mul_nonneg (w i).coe_nonneg (hfs_nn i hi x)),
        ENNReal.ofReal_mul (w a).coe_nonneg, ENNReal.ofReal_coe_nnreal]
    have hsmul : (fun x ↦ (w a : ℝ≥0∞) * ENNReal.ofReal (f a x)) =
        (w a : ℝ≥0∞) • (fun x ↦ ENNReal.ofReal (f a x)) := rfl
    rw [heq, withDensity_add_left (hfa_m.ennreal_ofReal.const_mul _), hsmul,
      withDensity_smul (w a : ℝ≥0∞) hfa_m.ennreal_ofReal, Measure.coe_nnreal_smul,
      ih hfs_m hfs_nn, Finset.sum_insert ha]

private lemma integrable_of_pos_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ x, 0 < f x) {C : ℝ} (hf_le : ∀ x, f x ≤ C) : Integrable f μ :=
  Integrable.of_bound hf_meas.aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_pos (hf_pos x)]; exact hf_le x)

private lemma integrable_mul_of_nonneg_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a f : α → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {C : ℝ}
    (ha_le : ∀ x, a x ≤ C) (hf : Integrable f μ) : Integrable (fun x ↦ a x * f x) μ := by
  refine (hf.norm.const_mul C).mono' (ha_meas.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nn x), ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (ha_le x) (norm_nonneg _)

private lemma integrable_mul_log_of_pos_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ x, 0 < f x) {C : ℝ} (hC_pos : 0 < C) (hf_le : ∀ x, f x ≤ C) :
    Integrable (fun x ↦ f x * Real.log (f x)) μ := by
  refine integrable_of_le_of_le (hf_meas.mul hf_meas.log).aestronglyMeasurable
    (ae_of_all _ fun x ↦ neg_inv_exp_one_le_mul_log (hf_pos x).le) (ae_of_all _ fun x ↦ ?_)
    (integrable_const (-(Real.exp 1)⁻¹)) (integrable_const (C * max (Real.log C) 0))
  rcases le_total (Real.log (f x)) 0 with hlog | hlog
  · exact (mul_nonpos_of_nonneg_of_nonpos (hf_pos x).le hlog).trans
      (mul_nonneg hC_pos.le (le_max_right _ _))
  · exact mul_le_mul (hf_le x) ((Real.log_le_log (hf_pos x) (hf_le x)).trans (le_max_left _ _))
      hlog hC_pos.le

private lemma measurable_integral_update {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (k : Fin n) {f : (Fin n → 𝒳) → ℝ} (hf : Measurable f) :
    Measurable (fun x ↦ ∫ z, f (Function.update x k z) ∂Q) := by
  have hm : StronglyMeasurable (Function.uncurry fun (x : Fin n → 𝒳) (z : 𝒳) ↦
      f (Function.update x k z)) := (hf.comp measurable_update').stronglyMeasurable
  exact hm.integral_prod_right.measurable

private lemma klDiv_subsetCondProj_insert_eq {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (P k)]
    {u : (Fin n → 𝒳) → ℝ} (hu_meas : Measurable u)
    (hu_pos : ∀ x, 0 < u x) {C : ℝ} (hC_pos : 0 < C) (hu_le : ∀ x, u x ≤ C)
    (hu_int1 : ∫ x, u x ∂(Measure.pi P) = 1) (k : Fin n) (S : Finset (Fin n)) :
    InformationTheory.klDiv
        ((Measure.pi P).withDensity fun x ↦ ENNReal.ofReal (subsetCondProj P (insert k S) u x))
        ((Measure.pi P).withDensity fun x ↦ ENNReal.ofReal (subsetCondProj P S u x)) =
      ENNReal.ofReal ((Measure.pi P).entropy (subsetCondProj P (insert k S) u) -
        (Measure.pi P).entropy (subsetCondProj P S u)) ∧
    0 ≤ (Measure.pi P).entropy (subsetCondProj P (insert k S) u) -
      (Measure.pi P).entropy (subsetCondProj P S u) := by
  let μ := Measure.pi P; have hu_int := integrable_of_integral_eq_one' hu_int1
  have hg_meas : ∀ T, Measurable (subsetCondProj P T u) :=
    fun T ↦ measurable_subsetCondProj P T hu_meas
  have hg_bnd : ∀ T x, 0 < subsetCondProj P T u x ∧ subsetCondProj P T u x ≤ C :=
    fun T x ↦ subsetCondProj_pos_and_le P T hu_meas (fun z ↦ ⟨hu_pos z, hu_le z⟩) x
  have hg_int1 : ∀ T, ∫ x, subsetCondProj P T u x ∂μ = 1 :=
    fun T ↦ (integral_subsetCondProj P T hu_meas hu_int).trans hu_int1
  have hg_log : ∀ T, Integrable (fun x ↦ subsetCondProj P T u x *
      Real.log (subsetCondProj P T u x)) μ :=
    fun T ↦ integrable_mul_log_of_pos_le (hg_meas T) (fun x ↦ (hg_bnd T x).1)
      hC_pos (fun x ↦ (hg_bnd T x).2)
  have hg_cond : μ[subsetCondProj P (insert k S) u | subsetSigmaAlgebra S] =ᵐ[μ]
      subsetCondProj P S u :=
    ((condExp_congr_ae (subsetCondProj_ae_eq_condExp P (insert k S) hu_meas hu_int)).trans
      (condExp_condExp_of_le (subsetSigmaAlgebra_mono (Finset.subset_insert k S))
        (subsetSigmaAlgebra_le (insert k S)))).trans
      (subsetCondProj_ae_eq_condExp P S hu_meas hu_int).symm
  have hQS_eq : (μ.withDensity fun x ↦ ENNReal.ofReal (subsetCondProj P S u x)) =
      μ.withDensity fun x ↦
        ENNReal.ofReal ((μ[subsetCondProj P (insert k S) u | subsetSigmaAlgebra S]) x) :=
    withDensity_congr_ae (hg_cond.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hent_eq : μ.entropy (μ[subsetCondProj P (insert k S) u | subsetSigmaAlgebra S]) =
      μ.entropy (subsetCondProj P S u) := by
    have h1 : ∫ x, (μ[subsetCondProj P (insert k S) u | subsetSigmaAlgebra S]) x *
        Real.log ((μ[subsetCondProj P (insert k S) u | subsetSigmaAlgebra S]) x) ∂μ =
        ∫ x, subsetCondProj P S u x * Real.log (subsetCondProj P S u x) ∂μ :=
      integral_congr_ae (hg_cond.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [Measure.entropy_def, h1, integral_congr_ae hg_cond]
    exact (Measure.entropy_def μ (subsetCondProj P S u)).symm
  have h_kl_S := klDiv_withDensity_condExp_eq_entropy_sub (hg_meas (insert k S))
    (ae_of_all _ fun x ↦ (hg_bnd (insert k S) x).1.le) (hg_int1 (insert k S))
    (hg_log (insert k S)) (subsetSigmaAlgebra_le S)
  have h_toReal_S := toReal_klDiv_withDensity_condExp_eq_entropy_sub (hg_meas (insert k S))
    (ae_of_all _ fun x ↦ (hg_bnd (insert k S) x).1.le) (hg_int1 (insert k S))
    (hg_log (insert k S)) (subsetSigmaAlgebra_le S)
  rw [← hQS_eq, hent_eq] at h_kl_S h_toReal_S; exact ⟨h_kl_S, h_toReal_S ▸ ENNReal.toReal_nonneg⟩

private lemma finset_weighted_sum_le {ι α : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → α → ℝ)
    {B : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hf : ∀ i ∈ s, ∀ x, f i x ≤ B)
    (x : α) : ∑ i ∈ s, w i * f i x ≤ B :=
  (Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hf i hi x) (hw i hi)).trans_eq
    (by rw [← Finset.sum_mul, hsum, one_mul])

private lemma integral_finset_weighted_sum_eq_one {ι α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (w : ι → ℝ) (f : ι → α → ℝ)
    (hint : ∀ i ∈ s, Integrable (f i) μ) (hi1 : ∀ i ∈ s, ∫ x, f i x ∂μ = 1)
    (hsum : ∑ i ∈ s, w i = 1) : ∫ x, ∑ i ∈ s, w i * f i x ∂μ = 1 := by
  rw [integral_finsetSum s fun i hi ↦ (hint i hi).const_mul _]; simp_rw [integral_const_mul]
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hi1 i hi, mul_one], hsum]

private lemma integrable_bk_log_div {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure (Fin n → 𝒳)) [IsProbabilityMeasure μ] (k : Fin n) {Z : ℝ} (hZ_pos : 0 < Z)
    (hZ_le : Z ≤ 1) {bk ℓk : (Fin n → 𝒳) → ℝ} (hbk_meas : Measurable bk)
    (hℓk_meas : Measurable ℓk) (hbk_pos : ∀ x, 0 < bk x) (hbk_le : ∀ x, bk x ≤ Z⁻¹)
    (hℓk_low : ∀ x, (n : ℝ)⁻¹ ≤ ℓk x) (hℓk_le : ∀ x, ℓk x ≤ Z⁻¹) :
    Integrable (fun x ↦ bk x * Real.log (bk x / ℓk x)) μ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 k.pos
  have hlogZ_inv_nn : 0 ≤ Real.log Z⁻¹ := by
    rw [Real.log_inv]; exact neg_nonneg.2 (Real.log_nonpos hZ_pos.le hZ_le)
  refine integrable_of_le_of_le (hbk_meas.mul (hbk_meas.div hℓk_meas).log).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    (integrable_const (-(Real.exp 1)⁻¹ - Z⁻¹ * Real.log Z⁻¹))
    (integrable_const (Z⁻¹ * Real.log Z⁻¹ + Z⁻¹ * Real.log n))
  · have hℓ_pos' : 0 < ℓk x := lt_of_lt_of_le (inv_pos.2 hn_pos) (hℓk_low x)
    dsimp only; rw [Real.log_div (hbk_pos x).ne' hℓ_pos'.ne', mul_sub]
    have h1 := neg_inv_exp_one_le_mul_log (hbk_pos x).le
    have h2 : bk x * Real.log (ℓk x) ≤ Z⁻¹ * Real.log Z⁻¹ :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hℓ_pos' (hℓk_le x)) (hbk_pos x).le).trans
        (mul_le_mul_of_nonneg_right (hbk_le x) hlogZ_inv_nn)
    linarith
  · have hℓ_pos' : 0 < ℓk x := lt_of_lt_of_le (inv_pos.2 hn_pos) (hℓk_low x)
    dsimp only; rw [Real.log_div (hbk_pos x).ne' hℓ_pos'.ne', mul_sub]
    have h1 : bk x * Real.log (bk x) ≤ Z⁻¹ * Real.log Z⁻¹ :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log (hbk_pos x) (hbk_le x))
        (hbk_pos x).le).trans (mul_le_mul_of_nonneg_right (hbk_le x) hlogZ_inv_nn)
    have h2 : -(Z⁻¹ * Real.log n) ≤ bk x * Real.log (ℓk x) := by
      have hlog_ge : -Real.log n ≤ Real.log (ℓk x) := by
        rw [← Real.log_inv]; exact Real.log_le_log (inv_pos.2 hn_pos) (hℓk_low x)
      have hmul := mul_le_mul_of_nonneg_left hlog_ge (hbk_pos x).le
      have hmul2 : bk x * Real.log n ≤ Z⁻¹ * Real.log n :=
        mul_le_mul_of_nonneg_right (hbk_le x) (Real.log_nonneg (by exact_mod_cast k.pos))
      linarith
    linarith

private lemma coord_dv_slice_ineq {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (P k)]
    {h u : (Fin n → 𝒳) → ℝ} (hh_meas : Measurable h) (hh_nonpos : ∀ x, h x ≤ 0)
    (hu_meas : Measurable u)
    (hu_pos : ∀ x, 0 < u x) {Z : ℝ} (hZ_pos : 0 < Z) (hu_le : ∀ x, u x ≤ Z⁻¹)
    (k : Fin n) (ℓk bk ψ : (Fin n → 𝒳) → ℝ)
    (hℓk_def : ℓk = fun x ↦ ∑ S ∈ (Finset.univ.erase k).powerset,
      permPrecedingWeight n S * subsetCondProj P S u x)
    (hbk_def : bk = fun x ↦ ∑ S ∈ (Finset.univ.erase k).powerset,
      permPrecedingWeight n S * subsetCondProj P (insert k S) u x)
    (hψ_def : ψ = fun x ↦ Real.log (∫ z, Real.exp (h (Function.update x k z)) ∂(P k)) -
      ∫ z, h (Function.update x k z) ∂(P k))
    (hℓk_meas : Measurable ℓk) (hbk_meas : Measurable bk)
    (hℓk_low : ∀ x, (n : ℝ)⁻¹ ≤ ℓk x) (hℓk_le : ∀ x, ℓk x ≤ Z⁻¹)
    (hbk_pos : ∀ x, 0 < bk x) (hbk_le : ∀ x, bk x ≤ Z⁻¹)
    (h_diff_int : Integrable (fun x ↦ (bk x - ℓk x) * h x) (Measure.pi P))
    (h_bk_log_int : Integrable (fun x ↦ bk x * Real.log (bk x / ℓk x)) (Measure.pi P))
    (h_slice_h_int : ∀ᵐ x ∂(Measure.pi P), Integrable (fun z ↦ h (Function.update x k z)) (P k))
    (hψ_int : Integrable ψ (Measure.pi P)) :
    ∫ x, (bk x - ℓk x) * h x ∂(Measure.pi P) ≤
      ∫ x, bk x * Real.log (bk x / ℓk x) ∂(Measure.pi P) +
        ∫ x, ℓk x * ψ x ∂(Measure.pi P) := by
  subst hℓk_def hbk_def hψ_def
  let μ := Measure.pi P; let U := (Finset.univ.erase k).powerset
  let g : Finset (Fin n) → (Fin n → 𝒳) → ℝ := fun S ↦ subsetCondProj P S u
  have hg_meas : ∀ S, Measurable (g S) := fun S ↦ measurable_subsetCondProj P S hu_meas
  have hg_bnd : ∀ S x, 0 < g S x ∧ g S x ≤ Z⁻¹ := fun S x ↦
    subsetCondProj_pos_and_le P S hu_meas (fun z ↦ ⟨hu_pos z, hu_le z⟩) x
  have h_slice_ineq : ∀ᵐ x ∂μ,
      ∫ z, ((∑ S ∈ U, permPrecedingWeight n S * g (insert k S) (Function.update x k z)) -
        (∑ S ∈ U, permPrecedingWeight n S * g S (Function.update x k z))) *
        h (Function.update x k z) ∂(P k) ≤
      (∫ z, (∑ S ∈ U, permPrecedingWeight n S * g (insert k S) (Function.update x k z)) *
        Real.log ((∑ S ∈ U, permPrecedingWeight n S * g (insert k S) (Function.update x k z)) /
          (∑ S ∈ U, permPrecedingWeight n S * g S (Function.update x k z))) ∂(P k)) +
        (∑ S ∈ U, permPrecedingWeight n S * g S x) *
          (Real.log (∫ z, Real.exp (h (Function.update x k z)) ∂(P k)) -
            ∫ z, h (Function.update x k z) ∂(P k)) := by
    filter_upwards [h_slice_h_int] with x hx_int
    set ℓx := ∑ S ∈ U, permPrecedingWeight n S * g S x
    have hℓ_const : ∀ z, (∑ S ∈ U, permPrecedingWeight n S * g S (Function.update x k z)) = ℓx :=
      fun z ↦ Finset.sum_congr rfl fun S hS ↦ by
        dsimp only [g]
        rw [subsetCondProj_update_of_notMem P (Finset.subset_erase.1 (Finset.mem_powerset.1 hS)).2]
    have hℓ_pos' : 0 < ℓx := lt_of_lt_of_le (inv_pos.2 (Nat.cast_pos.2 k.pos)) (hℓk_low x)
    let ρ : 𝒳 → ℝ := fun z ↦
      (∑ S ∈ U, permPrecedingWeight n S * g (insert k S) (Function.update x k z)) / ℓx
    have hρ_meas : Measurable ρ := (hbk_meas.comp (measurable_update_right x k)).div_const _
    have hρ_nn : ∀ z, 0 ≤ ρ z := fun z ↦ div_nonneg (hbk_pos _).le hℓ_pos'.le
    have hρ_int1 : ∫ z, ρ z ∂(P k) = 1 := by
      have hint_bk_term : ∀ S ∈ U, Integrable
          (fun z ↦ permPrecedingWeight n S * g (insert k S) (Function.update x k z)) (P k) :=
        fun S _ ↦ (integrable_of_pos_le ((hg_meas (insert k S)).comp (measurable_update_right x k))
          (fun z ↦ (hg_bnd (insert k S) _).1) (fun z ↦ (hg_bnd (insert k S) _).2)).const_mul _
      have h_int_bk : ∫ z,
          (∑ S ∈ U, permPrecedingWeight n S * g (insert k S) (Function.update x k z)) ∂(P k) =
          ℓx := by
        rw [integral_finsetSum U hint_bk_term]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        dsimp only [g]
        rw [integral_const_mul, coordSliceIntegral_subsetCondProj_insert P
          (Finset.subset_erase.1 (Finset.mem_powerset.1 hS)).2 hu_meas
          (fun z ↦ ⟨(hu_pos z).le, hu_le z⟩)]
      rw [integral_div, h_int_bk, div_self hℓ_pos'.ne']
    have hρh_int : Integrable (fun z ↦ ρ z * h (Function.update x k z)) (P k) :=
      integrable_mul_of_nonneg_le hρ_meas hρ_nn
        (fun z ↦ div_le_div_of_nonneg_right (hbk_le _) hℓ_pos'.le) hx_int
    have hρlog_int : Integrable (fun z ↦ ρ z * Real.log (ρ z)) (P k) :=
      integrable_mul_log_of_pos_le hρ_meas (fun z ↦ div_pos (hbk_pos _) hℓ_pos')
        (div_pos (inv_pos.2 hZ_pos) (inv_pos.2 (Nat.cast_pos.2 k.pos)))
        (fun z ↦ div_le_div₀ (inv_nonneg.2 hZ_pos.le) (hbk_le _)
          (inv_pos.2 (Nat.cast_pos.2 k.pos)) (hℓk_low x))
    have hexp_int : Integrable (fun z ↦ Real.exp (h (Function.update x k z))) (P k) :=
      integrable_of_pos_le (hh_meas.comp (measurable_update_right x k)).exp
        (fun z ↦ Real.exp_pos _) (fun z ↦ Real.exp_le_one_iff.2 (hh_nonpos _))
    have h_dv := donskerVaradhan_density_le hexp_int hρ_nn hρ_int1 hρh_int hρlog_int
    have h_sub_dv : ∫ z, (ρ z - 1) * h (Function.update x k z) ∂(P k) ≤
        ∫ z, ρ z * Real.log (ρ z) ∂(P k) +
          (Real.log (∫ z, Real.exp (h (Function.update x k z)) ∂(P k)) -
            ∫ z, h (Function.update x k z) ∂(P k)) := by
      have heq1 : (fun z ↦ (ρ z - 1) * h (Function.update x k z)) =
          fun z ↦ ρ z * h (Function.update x k z) - h (Function.update x k z) := by ext z; ring
      rw [heq1, integral_sub hρh_int hx_int]; linarith
    have h_mul_dv := mul_le_mul_of_nonneg_left h_sub_dv hℓ_pos'.le
    rw [mul_add, ← integral_const_mul, ← integral_const_mul] at h_mul_dv
    have h_lhs_eq : (fun z ↦ ℓx * ((ρ z - 1) * h (Function.update x k z))) =
        fun z ↦ ((∑ S ∈ U, permPrecedingWeight n S * g (insert k S) (Function.update x k z)) -
          (∑ S ∈ U, permPrecedingWeight n S * g S (Function.update x k z))) *
          h (Function.update x k z) := by ext z; rw [hℓ_const z]; dsimp [ρ]; field_simp
    have h_rhs_eq : (fun z ↦ ℓx * (ρ z * Real.log (ρ z))) =
        fun z ↦ (∑ S ∈ U, permPrecedingWeight n S * g (insert k S) (Function.update x k z)) *
          Real.log ((∑ S ∈ U, permPrecedingWeight n S * g (insert k S) (Function.update x k z)) /
            (∑ S ∈ U, permPrecedingWeight n S * g S (Function.update x k z))) := by
      ext z; rw [hℓ_const z]; dsimp [ρ]; field_simp
    rwa [h_lhs_eq, h_rhs_eq] at h_mul_dv
  have hint_f1 : Integrable (fun x ↦ ∫ z,
      ((∑ S ∈ U, permPrecedingWeight n S * g (insert k S) (Function.update x k z)) -
        (∑ S ∈ U, permPrecedingWeight n S * g S (Function.update x k z))) *
      h (Function.update x k z) ∂(P k)) μ := by
    simpa only [Function.comp_apply] using
      ((TauCeti.measurePreserving_update_prod_pi P k).integrable_comp_of_integrable
        h_diff_int).integral_prod_left
  have hint_f2 : Integrable (fun x ↦ ∫ z,
      (∑ S ∈ U, permPrecedingWeight n S * g (insert k S) (Function.update x k z)) *
      Real.log ((∑ S ∈ U, permPrecedingWeight n S * g (insert k S) (Function.update x k z)) /
        (∑ S ∈ U, permPrecedingWeight n S * g S (Function.update x k z))) ∂(P k)) μ := by
    simpa only [Function.comp_apply] using
      ((TauCeti.measurePreserving_update_prod_pi P k).integrable_comp_of_integrable
        h_bk_log_int).integral_prod_left
  have hint_f3 := integrable_mul_of_nonneg_le hℓk_meas
    (fun x ↦ (lt_of_lt_of_le (inv_pos.2 (Nat.cast_pos.2 k.pos)) (hℓk_low x)).le) hℓk_le hψ_int
  have hmono := integral_mono_ae hint_f1 (hint_f2.add hint_f3) h_slice_ineq
  simp only [Pi.add_apply] at hmono
  rw [integral_add hint_f2 hint_f3, TauCeti.integral_integral_update_pi P k h_diff_int,
    TauCeti.integral_integral_update_pi P k h_bk_log_int] at hmono
  exact hmono

private lemma kl_mixture_entropy_le {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (P k)]
    {u : (Fin n → 𝒳) → ℝ} (hu_meas : Measurable u) (hu_pos : ∀ x, 0 < u x)
    {Z : ℝ} (hZ_pos : 0 < Z) (hu_le : ∀ x, u x ≤ Z⁻¹)
    (hu_int1 : ∫ x, u x ∂(Measure.pi P) = 1)
    (ℓk bk : Fin n → (Fin n → 𝒳) → ℝ)
    (hℓk_def : ∀ k, ℓk k = fun x ↦ ∑ S ∈ (Finset.univ.erase k).powerset,
      permPrecedingWeight n S * subsetCondProj P S u x)
    (hbk_def : ∀ k, bk k = fun x ↦ ∑ S ∈ (Finset.univ.erase k).powerset,
      permPrecedingWeight n S * subsetCondProj P (insert k S) u x)
    (hℓk_meas : ∀ k, Measurable (ℓk k)) (hbk_meas : ∀ k, Measurable (bk k))
    (hℓk_low : ∀ k x, (n : ℝ)⁻¹ ≤ ℓk k x) (hbk_pos : ∀ k x, 0 < bk k x)
    (h_bk_log_int : ∀ k, Integrable (fun x ↦ bk k x * Real.log (bk k x / ℓk k x)) (Measure.pi P)) :
    ∑ k : Fin n, ∫ x, bk k x * Real.log (bk k x / ℓk k x) ∂(Measure.pi P) ≤
      (Measure.pi P).entropy u := by
  let μ := Measure.pi P
  let U : Fin n → Finset (Finset (Fin n)) := fun k ↦ (Finset.univ.erase k).powerset
  let g : Finset (Fin n) → (Fin n → 𝒳) → ℝ := fun S ↦ subsetCondProj P S u
  have hu_int := integrable_of_integral_eq_one' hu_int1
  have hg_meas : ∀ S, Measurable (g S) := fun S ↦ measurable_subsetCondProj P S hu_meas
  have hg_bnd : ∀ S x, 0 < g S x ∧ g S x ≤ Z⁻¹ := fun S x ↦
    subsetCondProj_pos_and_le P S hu_meas (fun z ↦ ⟨hu_pos z, hu_le z⟩) x
  have hg_int : ∀ S, Integrable (g S) μ :=
    fun S ↦ integrable_of_pos_le (hg_meas S) (fun x ↦ (hg_bnd S x).1) (fun x ↦ (hg_bnd S x).2)
  have hg_int1 : ∀ S, ∫ x, g S x ∂μ = 1 :=
    fun S ↦ (integral_subsetCondProj P S hu_meas hu_int).trans hu_int1
  let Q : Finset (Fin n) → Measure (Fin n → 𝒳) :=
    fun T ↦ μ.withDensity fun x ↦ ENNReal.ofReal (g T x)
  have hQ_prob : ∀ T, IsProbabilityMeasure (Q T) := fun T ↦ ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hg_int T) (ae_of_all _ fun x ↦ (hg_bnd T x).1.le),
      hg_int1 T, ENNReal.ofReal_one]⟩
  have h_term_le : ∀ k : Fin n, ∫ x, bk k x * Real.log (bk k x / ℓk k x) ∂μ ≤
      ∑ S ∈ U k, permPrecedingWeight n S * (μ.entropy (g (insert k S)) - μ.entropy (g S)) := by
    intro k
    have hℓk_pos' : ∀ x, 0 < ℓk k x :=
      fun x ↦ lt_of_lt_of_le (inv_pos.2 (Nat.cast_pos.2 k.pos)) (hℓk_low k x)
    have hbk_int1 : ∫ x, bk k x ∂μ = 1 := (hbk_def k) ▸ integral_finset_weighted_sum_eq_one μ (U k)
      (permPrecedingWeight n) (fun S ↦ g (insert k S)) (fun S _ ↦ hg_int (insert k S))
      (fun S _ ↦ hg_int1 (insert k S)) (sum_permPrecedingWeight_eq_one k)
    have hℓk_int1 : ∫ x, ℓk k x ∂μ = 1 := (hℓk_def k) ▸ integral_finset_weighted_sum_eq_one μ (U k)
      (permPrecedingWeight n) g (fun S _ ↦ hg_int S) (fun S _ ↦ hg_int1 S)
      (sum_permPrecedingWeight_eq_one k)
    have h_kl_eq := (klDiv_withDensity_div_eq_ofReal μ (hbk_meas k) (hℓk_meas k)
      (ae_of_all _ fun x ↦ (hbk_pos k x).le) (ae_of_all _ fun x ↦ (hℓk_pos' x).le)
      hbk_int1 hℓk_int1 (ae_of_all _ fun x hx ↦ absurd hx (hℓk_pos' x).not_ge)
      (h_bk_log_int k)).1
    let w : Finset (Fin n) → ℝ≥0 := fun S ↦
      ⟨permPrecedingWeight n S, permPrecedingWeight_nonneg n S⟩
    have hw_sum : ∑ S ∈ U k, w S = 1 := by ext1; push_cast; exact sum_permPrecedingWeight_eq_one k
    have hνb_sum : (μ.withDensity fun x ↦ ENNReal.ofReal (bk k x)) =
        ∑ S ∈ U k, w S • Q (insert k S) := (hbk_def k) ▸ withDensity_finset_sum μ (U k) w
      (fun S ↦ g (insert k S)) (fun S _ ↦ hg_meas (insert k S))
      (fun S _ x ↦ (hg_bnd (insert k S) x).1.le)
    have hνℓ_sum : (μ.withDensity fun x ↦ ENNReal.ofReal (ℓk k x)) = ∑ S ∈ U k, w S • Q S :=
      (hℓk_def k) ▸ withDensity_finset_sum μ (U k) w g
        (fun S _ ↦ hg_meas S) (fun S _ x ↦ (hg_bnd S x).1.le)
    have h_jcvx := InformationTheory.klDiv_finset_sum_le hw_sum
      (μ := fun S ↦ Q (insert k S)) (ν := fun S ↦ Q S)
    rw [← hνb_sum, ← hνℓ_sum, h_kl_eq] at h_jcvx
    have h_pyth := fun S (_ : S ∈ U k) ↦
      klDiv_subsetCondProj_insert_eq P hu_meas hu_pos (inv_pos.2 hZ_pos) hu_le hu_int1 k S
    have h_enn_sum : ENNReal.ofReal (∫ x, bk k x * Real.log (bk k x / ℓk k x) ∂μ) ≤
        ENNReal.ofReal (∑ S ∈ U k,
          permPrecedingWeight n S * (μ.entropy (g (insert k S)) - μ.entropy (g S))) := by
      refine h_jcvx.trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun S hS ↦
        mul_nonneg (permPrecedingWeight_nonneg n S) (h_pyth S hS).2]
      exact Finset.sum_congr rfl fun S hS ↦ by
        rw [(h_pyth S hS).1, ENNReal.ofReal_mul (permPrecedingWeight_nonneg n S),
          ← ENNReal.ofReal_coe_nnreal]; rfl
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun S hS ↦
      mul_nonneg (permPrecedingWeight_nonneg n S) (h_pyth S hS).2)).1 h_enn_sum
  calc ∑ k : Fin n, ∫ x, bk k x * Real.log (bk k x / ℓk k x) ∂μ
      ≤ ∑ k : Fin n, ∑ S ∈ U k, permPrecedingWeight n S *
          (μ.entropy (g (insert k S)) - μ.entropy (g S)) := Finset.sum_le_sum fun k _ ↦ h_term_le k
    _ = μ.entropy (g Finset.univ) - μ.entropy (g ∅) :=
        sum_permPrecedingWeight_sub_eq (fun S ↦ μ.entropy (g S))
    _ = μ.entropy u := by
        have hg_univ : g Finset.univ = u := funext (subsetCondProj_univ P u)
        have hg_empty : g ∅ = fun _ ↦ (1 : ℝ) :=
          funext fun x ↦ (subsetCondProj_empty P u x).trans hu_int1
        have hent0 : μ.entropy (fun _ : Fin n → 𝒳 ↦ (1 : ℝ)) = 0 := by simp [Measure.entropy_def]
        rw [hg_univ, hg_empty, hent0, sub_zero]

private lemma tilt_slice_integral_eq {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (P k)]
    {u : (Fin n → 𝒳) → ℝ} (hu_meas : Measurable u)
    (hu_pos : ∀ x, 0 < u x) {C : ℝ} (hu_le : ∀ x, u x ≤ C) (k : Fin n) (x : Fin n → 𝒳) :
    ∫ z, (∑ T : Finset (Fin n),
        subsetTiltWeight n T * subsetCondProj P T u (Function.update x k z)) ∂(P k) =
      ∑ S ∈ (Finset.univ.erase k).powerset, permPrecedingWeight n S * subsetCondProj P S u x := by
  let U := (Finset.univ.erase k).powerset; let g := fun S ↦ subsetCondProj P S u
  have hg_meas : ∀ S, Measurable (g S) := fun S ↦ measurable_subsetCondProj P S hu_meas
  have hg_bnd : ∀ S y, 0 < g S y ∧ g S y ≤ C := fun S y ↦
    subsetCondProj_pos_and_le P S hu_meas (fun z ↦ ⟨hu_pos z, hu_le z⟩) y
  have h_split : ∀ y, (∑ T : Finset (Fin n), subsetTiltWeight n T * subsetCondProj P T u y) =
      ∑ S ∈ U, (subsetTiltWeight n S * g S y +
        subsetTiltWeight n (insert k S) * g (insert k S) y) := fun y ↦ by
    have huniv : (Finset.univ : Finset (Fin n)) = insert k (Finset.univ.erase k) :=
      (Finset.insert_erase (Finset.mem_univ k)).symm
    have hpow : (Finset.univ : Finset (Finset (Fin n))) = U ∪ (U.image (insert k)) := by
      rw [← Finset.powerset_univ, huniv]; exact Finset.powerset_insert (Finset.univ.erase k) k
    have hdisj : Disjoint U (U.image (insert k)) := by
      rw [Finset.disjoint_left]; intro T hT1 hT2
      rcases Finset.mem_image.1 hT2 with ⟨S, _, rfl⟩
      exact Finset.notMem_erase k _ (Finset.mem_powerset.1 hT1 (Finset.mem_insert_self k S))
    dsimp only [g]
    rw [hpow, Finset.sum_union hdisj, Finset.sum_image (fun S₁ hS₁ S₂ hS₂ heq ↦ by
      have hk1 := (Finset.subset_erase.1 (Finset.mem_powerset.1 hS₁)).2
      have hk2 := (Finset.subset_erase.1 (Finset.mem_powerset.1 hS₂)).2
      rw [← Finset.erase_insert hk1, heq, Finset.erase_insert hk2]), ← Finset.sum_add_distrib]
  simp_rw [h_split]
  have hintS : ∀ S, Integrable (fun z ↦ subsetTiltWeight n S * g S (Function.update x k z)) (P k) :=
    fun S ↦ (integrable_of_pos_le ((hg_meas S).comp (measurable_update_right x k))
      (fun z ↦ (hg_bnd S _).1) (fun z ↦ (hg_bnd S _).2)).const_mul _
  have hint_pair : ∀ S ∈ U, Integrable (fun z ↦ subsetTiltWeight n S * g S (Function.update x k z) +
      subsetTiltWeight n (insert k S) * g (insert k S) (Function.update x k z)) (P k) :=
    fun S _ ↦ (hintS S).add (hintS (insert k S))
  rw [integral_finsetSum U hint_pair]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hkS : k ∉ S := (Finset.subset_erase.1 (Finset.mem_powerset.1 hS)).2
  rw [integral_add (hintS S) (hintS (insert k S)), integral_const_mul, integral_const_mul]
  have hg_const : ∀ z, g S (Function.update x k z) = g S x :=
    fun z ↦ subsetCondProj_update_of_notMem P hkS u x z
  rw [integral_congr_ae (ae_of_all _ hg_const), integral_const, probReal_univ, smul_eq_mul,
    one_mul]
  change subsetTiltWeight n S * subsetCondProj P S u x + subsetTiltWeight n (insert k S) *
    ∫ z, subsetCondProj P (insert k S) u (Function.update x k z) ∂(P k) =
    permPrecedingWeight n S * subsetCondProj P S u x
  rw [coordSliceIntegral_subsetCondProj_insert P hkS hu_meas
    (fun z ↦ ⟨(hu_pos z).le, hu_le z⟩), ← add_mul, subsetTiltWeight_add_insert_eq hkS]

private lemma ofReal_log_integral_exp_sub_integral_le_essSup_of_nonpos
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} [∀ k, IsProbabilityMeasure (P k)]
    {h : (Fin n → 𝒳) → ℝ} (hh_meas : Measurable h)
    (hh_nonpos : ∀ x, h x ≤ 0) (hh_int : Integrable h (Measure.pi P)) :
    ENNReal.ofReal (Real.log (∫ x, Real.exp (h x) ∂(Measure.pi P)) -
        ∫ x, h x ∂(Measure.pi P)) ≤
      essSup (fun x ↦ ∑ k : Fin n,
        ENNReal.ofReal (Real.log (∫ z, Real.exp (h (Function.update x k z)) ∂(P k)) -
          ∫ z, h (Function.update x k z) ∂(P k)))
        (Measure.pi P) := by
  let μ := Measure.pi P
  let ψ : Fin n → (Fin n → 𝒳) → ℝ := fun k x ↦
    Real.log (∫ z, Real.exp (h (Function.update x k z)) ∂(P k)) -
      ∫ z, h (Function.update x k z) ∂(P k)
  let M : ℝ≥0∞ := essSup (fun x ↦ ∑ k : Fin n, ENNReal.ofReal (ψ k x)) μ
  change ENNReal.ofReal (Real.log (∫ x, Real.exp (h x) ∂μ) - ∫ x, h x ∂μ) ≤ M
  rcases eq_or_ne M ⊤ with hM_top | hM_ne_top
  · simp [hM_top]
  have he_int : Integrable (fun x ↦ Real.exp (h x)) μ := integrable_of_pos_le hh_meas.exp
    (fun x ↦ Real.exp_pos (h x)) (fun x ↦ Real.exp_le_one_iff.2 (hh_nonpos x))
  set Z : ℝ := ∫ x, Real.exp (h x) ∂μ
  have hZ_pos : 0 < Z := integral_exp_pos he_int
  have hZ_le : Z ≤ 1 := (integral_mono_ae he_int (integrable_const 1)
    (ae_of_all _ fun x ↦ Real.exp_le_one_iff.2 (hh_nonpos x))).trans_eq (by simp)
  let u : (Fin n → 𝒳) → ℝ := fun x ↦ Real.exp (h x) / Z
  have hu_meas : Measurable u := hh_meas.exp.div_const Z
  have hu_pos : ∀ x, 0 < u x := fun x ↦ div_pos (Real.exp_pos _) hZ_pos
  have hu_le : ∀ x, u x ≤ Z⁻¹ := fun x ↦ by
    dsimp [u]; rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 hZ_pos.le) (Real.exp_le_one_iff.2 (hh_nonpos x))
  have hu_int : Integrable u μ := he_int.div_const Z
  have hu_int1 : ∫ x, u x ∂μ = 1 := by rw [integral_div, div_self hZ_pos.ne']
  have huh_int := integrable_mul_of_nonneg_le hu_meas (fun x ↦ (hu_pos x).le) hu_le hh_int
  have hent_u : μ.entropy u = ∫ x, u x * h x ∂μ - Real.log Z := by
    have hlog_eq : (fun x ↦ u x * Real.log (u x)) = fun x ↦ u x * h x - Real.log Z * u x := by
      ext x; rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]; ring
    rw [Measure.entropy_def, hu_int1, Real.log_one, mul_zero, sub_zero, hlog_eq,
      integral_sub huh_int (hu_int.const_mul _), integral_const_mul, hu_int1, mul_one]
  let g : Finset (Fin n) → (Fin n → 𝒳) → ℝ := fun S ↦ subsetCondProj P S u
  have hg_meas : ∀ S, Measurable (g S) := fun S ↦ measurable_subsetCondProj P S hu_meas
  have hg_bnd : ∀ S x, 0 < g S x ∧ g S x ≤ Z⁻¹ := fun S x ↦
    subsetCondProj_pos_and_le P S hu_meas (fun z ↦ ⟨hu_pos z, hu_le z⟩) x
  have hg_int : ∀ S, Integrable (g S) μ :=
    fun S ↦ integrable_of_pos_le (hg_meas S) (fun x ↦ (hg_bnd S x).1) (fun x ↦ (hg_bnd S x).2)
  have hg_int1 : ∀ S, ∫ x, g S x ∂μ = 1 := fun S ↦
    (integral_subsetCondProj P S hu_meas hu_int).trans hu_int1
  let U : Fin n → Finset (Finset (Fin n)) := fun k ↦ (Finset.univ.erase k).powerset
  let ℓk : Fin n → (Fin n → 𝒳) → ℝ := fun k x ↦ ∑ S ∈ U k, permPrecedingWeight n S * g S x
  let bk : Fin n → (Fin n → 𝒳) → ℝ :=
    fun k x ↦ ∑ S ∈ U k, permPrecedingWeight n S * g (insert k S) x
  let ℓ : (Fin n → 𝒳) → ℝ := fun x ↦ ∑ T : Finset (Fin n), subsetTiltWeight n T * g T x
  have hℓk_meas : ∀ k, Measurable (ℓk k) :=
    fun k ↦ Finset.measurable_sum _ fun S _ ↦ (hg_meas S).const_mul _
  have hbk_meas : ∀ k, Measurable (bk k) :=
    fun k ↦ Finset.measurable_sum _ fun S _ ↦ (hg_meas (insert k S)).const_mul _
  have hℓ_meas : Measurable ℓ := Finset.measurable_sum _ fun T _ ↦ (hg_meas T).const_mul _
  have hℓk_low : ∀ k x, (n : ℝ)⁻¹ ≤ ℓk k x := fun k x ↦ by
    have h_single : permPrecedingWeight n ∅ * g ∅ x ≤ ℓk k x := Finset.single_le_sum
      (fun S _ ↦ mul_nonneg (permPrecedingWeight_nonneg n S) (hg_bnd S x).1.le)
      (Finset.empty_mem_powerset _)
    have hw0 : permPrecedingWeight n ∅ = (n : ℝ)⁻¹ := by
      rw [permPrecedingWeight_apply, Finset.card_empty, Nat.factorial_zero, one_mul, Nat.sub_zero]
      have hfac : (n ! : ℝ) = ((n - 1)! : ℝ) * (n : ℝ) := by
        conv_lhs => rw [(Nat.sub_add_cancel k.pos).symm, Nat.factorial_succ]
        push_cast; rw [Nat.cast_sub k.pos, Nat.cast_one]; ring
      rw [hfac, div_mul_cancel_left₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n - 1)))]
    dsimp only [g] at h_single
    rwa [(subsetCondProj_empty P u x).trans hu_int1, mul_one, hw0] at h_single
  have hℓk_le : ∀ k x, ℓk k x ≤ Z⁻¹ := fun k x ↦
    finset_weighted_sum_le (U k) (permPrecedingWeight n) g
      (fun S _ ↦ permPrecedingWeight_nonneg n S) (sum_permPrecedingWeight_eq_one k)
      (fun S _ z ↦ (hg_bnd S z).2) x
  have hbk_pos : ∀ k x, 0 < bk k x := fun k x ↦
    lt_of_lt_of_le (mul_pos (by rw [permPrecedingWeight_apply]; positivity)
      (hg_bnd (insert k ∅) x).1)
      (Finset.single_le_sum (fun S _ ↦ mul_nonneg (permPrecedingWeight_nonneg n S)
        (hg_bnd (insert k S) x).1.le) (Finset.empty_mem_powerset _))
  have hbk_le : ∀ k x, bk k x ≤ Z⁻¹ := fun k x ↦
    finset_weighted_sum_le (U k) (permPrecedingWeight n) (fun S ↦ g (insert k S))
      (fun S _ ↦ permPrecedingWeight_nonneg n S) (sum_permPrecedingWeight_eq_one k)
      (fun S _ z ↦ (hg_bnd (insert k S) z).2) x
  have hℓ_pos : ∀ x, 0 < ℓ x := fun x ↦
    lt_of_lt_of_le (mul_pos (by rw [subsetTiltWeight_apply]; positivity) (hg_bnd ∅ x).1)
      (Finset.single_le_sum (fun T _ ↦ mul_nonneg (subsetTiltWeight_nonneg n T) (hg_bnd T x).1.le)
        (Finset.mem_univ ∅))
  have hℓ_le : ∀ x, ℓ x ≤ Z⁻¹ := fun x ↦ finset_weighted_sum_le Finset.univ (subsetTiltWeight n) g
    (fun T _ ↦ subsetTiltWeight_nonneg n T) (sum_subsetTiltWeight_eq_one n)
    (fun T _ z ↦ (hg_bnd T z).2) x
  have hℓ_int : Integrable ℓ μ := integrable_of_pos_le hℓ_meas hℓ_pos hℓ_le
  have hℓ_int1 : ∫ x, ℓ x ∂μ = 1 :=
    integral_finset_weighted_sum_eq_one μ Finset.univ (subsetTiltWeight n) g (fun T _ ↦ hg_int T)
      (fun T _ ↦ hg_int1 T) (sum_subsetTiltWeight_eq_one n)
  have h_sum_ak : ∀ x, ∑ k : Fin n, (bk k x - ℓk k x) = u x - 1 := fun x ↦ by
    have hsub : ∀ k : Fin n, bk k x - ℓk k x =
        ∑ S ∈ U k, permPrecedingWeight n S * (g (insert k S) x - g S x) := fun k ↦ by
      dsimp [bk, ℓk]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun S _ ↦ by ring
    simp_rw [hsub]; rw [sum_permPrecedingWeight_sub_eq (fun S ↦ g S x)]
    change subsetCondProj P Finset.univ u x - subsetCondProj P ∅ u x = u x - 1
    rw [subsetCondProj_univ P u x, subsetCondProj_empty P u x, hu_int1]
  have h_diff_int : ∀ k, Integrable (fun x ↦ (bk k x - ℓk k x) * h x) μ := fun k ↦ by
    have heq : (fun x ↦ (bk k x - ℓk k x) * h x) = fun x ↦ bk k x * h x - ℓk k x * h x := by
      ext x; ring
    exact heq ▸ (integrable_mul_of_nonneg_le (hbk_meas k) (fun x ↦ (hbk_pos k x).le)
      (hbk_le k) hh_int).sub (integrable_mul_of_nonneg_le (hℓk_meas k)
      (fun x ↦ (lt_of_lt_of_le (inv_pos.2 (Nat.cast_pos.2 k.pos)) (hℓk_low k x)).le)
      (hℓk_le k) hh_int)
  have h_int_uh_sub : ∫ x, (u x - 1) * h x ∂μ = ∑ k : Fin n, ∫ x, (bk k x - ℓk k x) * h x ∂μ := by
    have heq : (fun x ↦ (u x - 1) * h x) = fun x ↦ ∑ k : Fin n, (bk k x - ℓk k x) * h x := by
      ext x; rw [← h_sum_ak x, Finset.sum_mul]
    rw [heq, integral_finsetSum _ fun k _ ↦ h_diff_int k]
  have h_bk_log_int := fun k ↦ integrable_bk_log_div μ k hZ_pos hZ_le (hbk_meas k) (hℓk_meas k)
    (hbk_pos k) (hbk_le k) (hℓk_low k) (hℓk_le k)
  have h_slice_h_int : ∀ k, ∀ᵐ x ∂μ, Integrable (fun z ↦ h (Function.update x k z)) (P k) :=
    fun k ↦ (TauCeti.measurePreserving_update_prod_pi P k).integrable_comp_of_integrable
      hh_int |>.prod_right_ae
  have hψ_meas : ∀ k, Measurable (ψ k) := fun k ↦
    (measurable_integral_update (P k) k hh_meas.exp).log.sub
      (measurable_integral_update (P k) k hh_meas)
  have hψ_bounds : ∀ k, ∀ᵐ x ∂μ, 0 ≤ ψ k x ∧ ψ k x ≤ - ∫ z, h (Function.update x k z) ∂(P k) :=
    fun k ↦ (h_slice_h_int k).mono fun x hx_int ↦ by
      have hexp_int : Integrable (fun z ↦ Real.exp (h (Function.update x k z))) (P k) :=
        integrable_of_pos_le (hh_meas.comp (measurable_update_right x k)).exp
          (fun z ↦ Real.exp_pos _) (fun z ↦ Real.exp_le_one_iff.2 (hh_nonpos _))
      have h_dv1 := donskerVaradhan_density_le hexp_int (fun _ ↦ zero_le_one) (by simp)
        (by simpa using hx_int) (by simp)
      simp only [one_mul, Real.log_one, mul_zero, integral_zero, sub_zero] at h_dv1
      have hexp_le1 : ∫ z, Real.exp (h (Function.update x k z)) ∂(P k) ≤ 1 := (integral_mono_ae
        hexp_int (integrable_const 1)
        (ae_of_all _ fun z ↦ Real.exp_le_one_iff.2 (hh_nonpos _))).trans_eq (by simp)
      have hlog_le0 : Real.log (∫ z, Real.exp (h (Function.update x k z)) ∂(P k)) ≤ 0 :=
        Real.log_nonpos (integral_exp_pos hexp_int).le hexp_le1
      refine ⟨sub_nonneg.2 h_dv1, ?_⟩; dsimp [ψ]; linarith
  have hψ_int : ∀ k, Integrable (ψ k) μ := fun k ↦ integrable_of_le_of_le
    (hψ_meas k).aestronglyMeasurable ((hψ_bounds k).mono fun _ hx ↦ hx.1)
    ((hψ_bounds k).mono fun _ hx ↦ hx.2) (integrable_const 0)
    ((TauCeti.measurePreserving_update_prod_pi P k).integrable_comp_of_integrable
      hh_int).integral_prod_left.neg
  have h_coord_dv := fun k ↦ coord_dv_slice_ineq P hh_meas hh_nonpos hu_meas hu_pos hZ_pos
    hu_le k (ℓk k) (bk k) (ψ k) rfl rfl rfl (hℓk_meas k) (hbk_meas k) (hℓk_low k) (hℓk_le k)
    (hbk_pos k) (hbk_le k) (h_diff_int k) (h_bk_log_int k) (h_slice_h_int k) (hψ_int k)
  have h_kl_sum_le : ∑ k : Fin n, ∫ x, bk k x * Real.log (bk k x / ℓk k x) ∂μ ≤
      ∫ x, u x * h x ∂μ - Real.log Z :=
    (kl_mixture_entropy_le P hu_meas hu_pos hZ_pos hu_le hu_int1 ℓk bk (fun _ ↦ rfl) (fun _ ↦ rfl)
      hℓk_meas hbk_meas hℓk_low hbk_pos h_bk_log_int).trans_eq hent_u
  have h_ell_eq : ∀ k : Fin n, ∫ x, ℓk k x * ψ k x ∂μ = ∫ x, ℓ x * ψ k x ∂μ := fun k ↦ by
    have hℓψ_int := integrable_mul_of_nonneg_le hℓ_meas (fun x ↦ (hℓ_pos x).le) hℓ_le (hψ_int k)
    symm; rw [← TauCeti.integral_integral_update_pi P k hℓψ_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hψ_const : ∀ z, ψ k (Function.update x k z) = ψ k x := fun z ↦ by
      dsimp [ψ]; simp_rw [Function.update_idem]
    simp_rw [hψ_const, integral_mul_const]
    exact congrArg (· * ψ k x) (tilt_slice_integral_eq P hu_meas hu_pos hu_le k x)
  have h_ess_bound : ∑ k : Fin n, ∫ x, ℓk k x * ψ k x ∂μ ≤ M.toReal := by
    simp_rw [h_ell_eq]
    have h_ae_le : ∀ᵐ x ∂μ, ∑ k : Fin n, ENNReal.ofReal (ψ k x) ≤ M := ENNReal.ae_le_essSup _
    have h_all_nn : ∀ᵐ x ∂μ, ∀ k : Fin n, 0 ≤ ψ k x :=
      ae_all_iff.2 fun k ↦ (hψ_bounds k).mono fun _ hx ↦ hx.1
    have h_prod_le : ∀ᵐ x ∂μ, ℓ x * (∑ k : Fin n, ψ k x) ≤ M.toReal * ℓ x := by
      filter_upwards [h_ae_le, h_all_nn] with x hx_le hx_nn
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hx_nn k)] at hx_le; rw [mul_comm M.toReal (ℓ x)]
      exact mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_iff_le_toReal hM_ne_top).1 hx_le)
        (hℓ_pos x).le
    have hint_lhs : Integrable (fun x ↦ ℓ x * ∑ k : Fin n, ψ k x) μ :=
      integrable_mul_of_nonneg_le hℓ_meas (fun x ↦ (hℓ_pos x).le) hℓ_le
        (integrable_finsetSum _ fun k _ ↦ hψ_int k)
    calc ∑ k : Fin n, ∫ x, ℓ x * ψ k x ∂μ
        = ∫ x, ∑ k : Fin n, ℓ x * ψ k x ∂μ := (integral_finsetSum _ fun k _ ↦
            integrable_mul_of_nonneg_le hℓ_meas (fun x ↦ (hℓ_pos x).le) hℓ_le (hψ_int k)).symm
      _ = ∫ x, ℓ x * ∑ k : Fin n, ψ k x ∂μ :=
          integral_congr_ae (ae_of_all _ fun x ↦ (Finset.mul_sum _ _ _).symm)
      _ ≤ ∫ x, M.toReal * ℓ x ∂μ := integral_mono_ae hint_lhs (hℓ_int.const_mul _) h_prod_le
      _ = M.toReal := by rw [integral_const_mul, hℓ_int1, mul_one]
  have h_uh_eq : ∫ x, (u x - 1) * h x ∂μ = ∫ x, u x * h x ∂μ - ∫ x, h x ∂μ := by
    have heq : (fun x ↦ (u x - 1) * h x) = fun x ↦ u x * h x - h x := by ext x; ring
    rw [heq, integral_sub huh_int hh_int]
  have h_total_real : Real.log Z - ∫ x, h x ∂μ ≤ M.toReal := by
    have h1 := h_int_uh_sub
    have h2 : ∑ k : Fin n, ∫ x, (bk k x - ℓk k x) * h x ∂μ ≤
        (∑ k : Fin n, ∫ x, bk k x * Real.log (bk k x / ℓk k x) ∂μ) +
        (∑ k : Fin n, ∫ x, ℓk k x * ψ k x ∂μ) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun k _ ↦ h_coord_dv k
    linarith
  exact (ENNReal.ofReal_le_ofReal h_total_real).trans_eq (ENNReal.ofReal_toReal hM_ne_top)

/-- **Reverse KL tensorization (log-MGF form)**: for a product probability measure `Measure.pi P`
and a measurable function `h ≤ 0` a.e. with `h ∈ L¹(Measure.pi P)`,
`ENNReal.ofReal (log ∫ exp h d(Measure.pi P) - ∫ h d(Measure.pi P))` is bounded above by the
essential supremum of `∑ k, ENNReal.ofReal (log ∫ exp (h (update x k ·)) d(P k) - ∫ ...)`. -/
theorem ofReal_log_integral_exp_sub_integral_le_essSup
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} [∀ k, IsProbabilityMeasure (P k)]
    {h : (Fin n → 𝒳) → ℝ} (hh_meas : Measurable h)
    (hh_nonpos : ∀ᵐ x ∂(Measure.pi P), h x ≤ 0) (hh_int : Integrable h (Measure.pi P)) :
    ENNReal.ofReal (Real.log (∫ x, Real.exp (h x) ∂(Measure.pi P)) -
        ∫ x, h x ∂(Measure.pi P)) ≤
      essSup (fun x ↦ ∑ k : Fin n,
        ENNReal.ofReal (Real.log (∫ z, Real.exp (h (Function.update x k z)) ∂(P k)) -
          ∫ z, h (Function.update x k z) ∂(P k)))
        (Measure.pi P) := by
  let μ := Measure.pi P; let h' : (Fin n → 𝒳) → ℝ := fun x ↦ min (h x) 0
  have hh'_ae : h' =ᵐ[μ] h := hh_nonpos.mono fun x hx ↦ min_eq_left hx
  have h_base := ofReal_log_integral_exp_sub_integral_le_essSup_of_nonpos
    (hh_meas.min measurable_const) (fun x ↦ min_le_right _ _) (hh_int.congr hh'_ae.symm)
  have h_lhs_eq : ∫ x, h' x ∂μ = ∫ x, h x ∂μ := integral_congr_ae hh'_ae
  have h_exp_eq : ∫ x, Real.exp (h' x) ∂μ = ∫ x, Real.exp (h x) ∂μ :=
    integral_congr_ae (hh'_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have h_slice_ae : ∀ k : Fin n, ∀ᵐ x ∂μ,
      (fun z ↦ h' (Function.update x k z)) =ᵐ[P k] (fun z ↦ h (Function.update x k z)) :=
    fun k ↦ Measure.ae_ae_of_ae_prod
      ((TauCeti.measurePreserving_update_prod_pi P k).quasiMeasurePreserving.ae_eq_comp hh'_ae)
  have h_rhs_ae : (fun x ↦ ∑ k : Fin n,
      ENNReal.ofReal (Real.log (∫ z, Real.exp (h' (Function.update x k z)) ∂(P k)) -
        ∫ z, h' (Function.update x k z) ∂(P k))) =ᵐ[μ]
      fun x ↦ ∑ k : Fin n,
        ENNReal.ofReal (Real.log (∫ z, Real.exp (h (Function.update x k z)) ∂(P k)) -
          ∫ z, h (Function.update x k z) ∂(P k)) := by
    filter_upwards [ae_all_iff.2 h_slice_ae] with x hx
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : ∫ z, Real.exp (h' (Function.update x k z)) ∂(P k) =
        ∫ z, Real.exp (h (Function.update x k z)) ∂(P k) :=
      integral_congr_ae ((hx k).mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz])
    have h2 : ∫ z, h' (Function.update x k z) ∂(P k) =
        ∫ z, h (Function.update x k z) ∂(P k) := integral_congr_ae (hx k)
    rw [h1, h2]
  rwa [h_lhs_eq, h_exp_eq, essSup_congr_ae h_rhs_ae] at h_base

/-- **Reverse KL tensorization (divergence form)**: for a product probability measure `Measure.pi P`
and a measurable function `h ≤ 0` a.e. with `h ∈ L¹(Measure.pi P)`,
`klDiv (Measure.pi P) ((Measure.pi P).tilted h)` is bounded above by the essential supremum of
the sum of coordinatewise reverse KL divergences
`klDiv (P k) ((P k).tilted fun z ↦ h (Function.update x k z))`. -/
theorem klDiv_tilted_le_essSup_sum_condTilted
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} [∀ k, IsProbabilityMeasure (P k)]
    {h : (Fin n → 𝒳) → ℝ} (hh_meas : Measurable h)
    (hh_nonpos : ∀ᵐ x ∂(Measure.pi P), h x ≤ 0) (hh_int : Integrable h (Measure.pi P)) :
    InformationTheory.klDiv (Measure.pi P) ((Measure.pi P).tilted h) ≤
      essSup (fun x ↦ ∑ k : Fin n,
        InformationTheory.klDiv (P k) ((P k).tilted fun z ↦ h (Function.update x k z)))
        (Measure.pi P) := by
  let μ := Measure.pi P
  have h_lhs := klDiv_self_tilted_eq_ofReal μ hh_meas hh_nonpos hh_int
  have h_slice_nonpos : ∀ k : Fin n, ∀ᵐ x ∂μ,
      ∀ᵐ z ∂(P k), h (Function.update x k z) ≤ 0 := fun k ↦ Measure.ae_ae_of_ae_prod
    ((TauCeti.measurePreserving_update_prod_pi P k).quasiMeasurePreserving.ae hh_nonpos)
  have h_slice_int : ∀ k : Fin n, ∀ᵐ x ∂μ,
      Integrable (fun z ↦ h (Function.update x k z)) (P k) :=
    fun k ↦ (TauCeti.measurePreserving_update_prod_pi P k).integrable_comp_of_integrable
      hh_int |>.prod_right_ae
  have h_rhs_ae : (fun x ↦ ∑ k : Fin n,
      InformationTheory.klDiv (P k) ((P k).tilted fun z ↦ h (Function.update x k z))) =ᵐ[μ]
      fun x ↦ ∑ k : Fin n,
        ENNReal.ofReal (Real.log (∫ z, Real.exp (h (Function.update x k z)) ∂(P k)) -
          ∫ z, h (Function.update x k z) ∂(P k)) := by
    filter_upwards [ae_all_iff.2 h_slice_nonpos, ae_all_iff.2 h_slice_int] with x hx_np hx_int
    exact Finset.sum_congr rfl fun k _ ↦ klDiv_self_tilted_eq_ofReal (P k)
      (hh_meas.comp (measurable_update_right x k)) (hx_np k) (hx_int k)
  rw [h_lhs, essSup_congr_ae h_rhs_ae]
  exact ofReal_log_integral_exp_sub_integral_le_essSup hh_meas hh_nonpos hh_int

/-- **Reverse KL tensorization (real-valued essential supremum form)**: when the essential supremum
of the coordinatewise reverse KL divergences is finite (`< ⊤`),
`log ∫ exp h d(Measure.pi P) - ∫ h d(Measure.pi P)` is bounded above by its `.toReal`. -/
theorem log_integral_exp_sub_integral_le_toReal_essSup
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Fin n → Measure 𝒳} [∀ k, IsProbabilityMeasure (P k)]
    {h : (Fin n → 𝒳) → ℝ} (hh_meas : Measurable h)
    (hh_nonpos : ∀ᵐ x ∂(Measure.pi P), h x ≤ 0) (hh_int : Integrable h (Measure.pi P))
    (h_lt_top : essSup (fun x ↦ ∑ k : Fin n,
      ENNReal.ofReal (Real.log (∫ z, Real.exp (h (Function.update x k z)) ∂(P k)) -
        ∫ z, h (Function.update x k z) ∂(P k)))
      (Measure.pi P) < ⊤) :
    Real.log (∫ x, Real.exp (h x) ∂(Measure.pi P)) - ∫ x, h x ∂(Measure.pi P) ≤
      (essSup (fun x ↦ ∑ k : Fin n,
        ENNReal.ofReal (Real.log (∫ z, Real.exp (h (Function.update x k z)) ∂(P k)) -
          ∫ z, h (Function.update x k z) ∂(P k)))
        (Measure.pi P)).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal h_lt_top.ne).1
    (ofReal_log_integral_exp_sub_integral_le_essSup hh_meas hh_nonpos hh_int)

/-- **Reverse KL tensorization for mutually independent random variables**: given independent
random variables `X : Fin n → Ω → 𝒳` on `(Ω, mΩ, μ)` and a measurable `h : (Fin n → 𝒳) → ℝ` with
`h (X ·) ≤ 0` `μ`-a.e. and `h (X ·) ∈ L¹(μ)`, `klDiv μ (μ.tilted (fun ω ↦ h (fun k ↦ X k ω)))`
is bounded above by the `μ`-essential supremum of `∑ k, klDiv (μ.map (X k)) ((μ.map (X k)).tilted
(fun z ↦ h (Function.update (fun j ↦ X j ω) k z)))`. -/
theorem klDiv_map_tilted_le_essSup
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {X : Fin n → Ω → 𝒳} (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    {h : (Fin n → 𝒳) → ℝ} (hh_meas : Measurable h)
    (hh_nonpos : ∀ᵐ ω ∂μ, h (fun k ↦ X k ω) ≤ 0)
    (hh_int : Integrable (fun ω ↦ h (fun k ↦ X k ω)) μ) :
    InformationTheory.klDiv μ (μ.tilted fun ω ↦ h (fun k ↦ X k ω)) ≤
      essSup (fun ω ↦ ∑ k : Fin n,
        InformationTheory.klDiv (μ.map (X k))
          ((μ.map (X k)).tilted fun z ↦ h (Function.update (fun j ↦ X j ω) k z))) μ := by
  let P : Fin n → Measure 𝒳 := fun k ↦ μ.map (X k)
  have hP_prob : ∀ k, IsProbabilityMeasure (P k) := fun k ↦ ⟨by
    rw [Measure.map_apply_of_aemeasurable (hX_meas k).aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let Xvec : Ω → (Fin n → 𝒳) := fun ω k ↦ X k ω
  have hXvec_meas : Measurable Xvec := Measurable.of_eval hX_meas
  have hmap_eq : μ.map Xvec = Measure.pi P :=
    hX_indep.map_fun_eq_pi_map (fun k ↦ (hX_meas k).aemeasurable)
  have hh_pi_nonpos : ∀ᵐ x ∂(Measure.pi P), h x ≤ 0 := by
    rw [← hmap_eq, ae_map_iff hXvec_meas.aemeasurable (measurableSet_le hh_meas measurable_const)]
    exact hh_nonpos
  have hh_pi_int : Integrable h (Measure.pi P) := by
    rw [← hmap_eq]
    exact (integrable_map_measure hh_meas.aestronglyMeasurable hXvec_meas.aemeasurable).2 hh_int
  have h_lhs_eq : InformationTheory.klDiv μ (μ.tilted fun ω ↦ h (Xvec ω)) =
      InformationTheory.klDiv (Measure.pi P) ((Measure.pi P).tilted h) := by
    change InformationTheory.klDiv μ (μ.tilted (h ∘ Xvec)) =
      InformationTheory.klDiv (Measure.pi P) ((Measure.pi P).tilted h)
    rw [klDiv_self_tilted_eq_ofReal μ (hh_meas.comp hXvec_meas) hh_nonpos hh_int,
      klDiv_self_tilted_eq_ofReal (Measure.pi P) hh_meas hh_pi_nonpos hh_pi_int, ← hmap_eq,
      integral_map hXvec_meas.aemeasurable hh_meas.aestronglyMeasurable,
      integral_map hXvec_meas.aemeasurable hh_meas.exp.aestronglyMeasurable]
    rfl
  let G : (Fin n → 𝒳) → ℝ≥0∞ := fun x ↦ ∑ k : Fin n,
    InformationTheory.klDiv (P k) ((P k).tilted fun z ↦ h (Function.update x k z))
  have hG_aemeas : AEMeasurable G (Measure.pi P) := by
    have h_slice_nonpos : ∀ k : Fin n, ∀ᵐ x ∂(Measure.pi P),
        ∀ᵐ z ∂(P k), h (Function.update x k z) ≤ 0 := fun k ↦ Measure.ae_ae_of_ae_prod
      ((TauCeti.measurePreserving_update_prod_pi P k).quasiMeasurePreserving.ae hh_pi_nonpos)
    have h_slice_int : ∀ k : Fin n, ∀ᵐ x ∂(Measure.pi P),
        Integrable (fun z ↦ h (Function.update x k z)) (P k) :=
      fun k ↦ (TauCeti.measurePreserving_update_prod_pi P k).integrable_comp_of_integrable
        hh_pi_int |>.prod_right_ae
    let G₀ : (Fin n → 𝒳) → ℝ≥0∞ := ∑ k : Fin n, fun x ↦
      ENNReal.ofReal (Real.log (∫ z, Real.exp (h (Function.update x k z)) ∂(P k)) -
        ∫ z, h (Function.update x k z) ∂(P k))
    have hG_ae : G₀ =ᵐ[Measure.pi P] G := by
      filter_upwards [ae_all_iff.2 h_slice_nonpos, ae_all_iff.2 h_slice_int] with x hx_np hx_int
      simp only [G₀, G, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ (klDiv_self_tilted_eq_ofReal (P k)
        (hh_meas.comp (measurable_update_right x k)) (hx_np k) (hx_int k)).symm
    have hG₀_aemeas : AEMeasurable G₀ (Measure.pi P) := by
      refine Finset.aemeasurable_sum _ fun k _ ↦ ?_
      have hint1 : AEMeasurable (fun x ↦ ∫ z, Real.exp (h (Function.update x k z)) ∂(P k))
          (Measure.pi P) := by
        let h' : (Fin n → 𝒳) → ℝ := fun x ↦ min (h x) 0
        have hae1 : (fun x ↦ ∫ z, Real.exp (h' (Function.update x k z)) ∂(P k)) =ᵐ[Measure.pi P]
            fun x ↦ ∫ z, Real.exp (h (Function.update x k z)) ∂(P k) := by
          have hp :=
            (TauCeti.measurePreserving_update_prod_pi P k).quasiMeasurePreserving.ae_eq_comp
              (hh_pi_nonpos.mono fun _ hx ↦ min_eq_left hx)
          filter_upwards [Measure.ae_ae_of_ae_prod hp] with x hx
          exact integral_congr_ae (hx.mono fun z hz ↦ by
            change h' (Function.update x k z) = h (Function.update x k z) at hz
            dsimp only; rw [hz])
        exact (measurable_integral_update (P k) k
          (hh_meas.min measurable_const).exp).aemeasurable.congr hae1
      have hint2 : AEMeasurable (fun x ↦ ∫ z, h (Function.update x k z) ∂(P k)) (Measure.pi P) :=
        ((TauCeti.measurePreserving_update_prod_pi P k).integrable_comp_of_integrable
          hh_pi_int).integral_prod_left.aestronglyMeasurable.aemeasurable
      exact (hint1.log.sub hint2).ennreal_ofReal
    exact hG₀_aemeas.congr hG_ae
  rw [h_lhs_eq]
  refine (klDiv_tilted_le_essSup_sum_condTilted hh_meas hh_pi_nonpos hh_pi_int).trans_eq ?_
  rw [← hmap_eq]
  exact essSup_map_measure (hmap_eq ▸ hG_aemeas) hXvec_meas.aemeasurable

/-- **Log-MGF form of reverse KL tensorization for mutually independent random variables**. -/
theorem ofReal_log_integral_exp_sub_integral_map_le_essSup
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {X : Fin n → Ω → 𝒳} (hX_meas : ∀ k, Measurable (X k))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    {h : (Fin n → 𝒳) → ℝ} (hh_meas : Measurable h)
    (hh_nonpos : ∀ᵐ ω ∂μ, h (fun k ↦ X k ω) ≤ 0)
    (hh_int : Integrable (fun ω ↦ h (fun k ↦ X k ω)) μ) :
    ENNReal.ofReal (Real.log (∫ ω, Real.exp (h (fun k ↦ X k ω)) ∂μ) -
        ∫ ω, h (fun k ↦ X k ω) ∂μ) ≤
      essSup (fun ω ↦ ∑ k : Fin n,
        ENNReal.ofReal
          (Real.log (∫ z, Real.exp (h (Function.update (fun j ↦ X j ω) k z)) ∂(μ.map (X k))) -
            ∫ z, h (Function.update (fun j ↦ X j ω) k z) ∂(μ.map (X k)))) μ := by
  let P : Fin n → Measure 𝒳 := fun k ↦ μ.map (X k)
  have hP_prob : ∀ k, IsProbabilityMeasure (P k) := fun k ↦ ⟨by
    rw [Measure.map_apply_of_aemeasurable (hX_meas k).aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let Xvec : Ω → (Fin n → 𝒳) := fun ω k ↦ X k ω
  have hXvec_meas : Measurable Xvec := Measurable.of_eval hX_meas
  have hmap_eq : μ.map Xvec = Measure.pi P :=
    hX_indep.map_fun_eq_pi_map (fun k ↦ (hX_meas k).aemeasurable)
  have hh_pi_nonpos : ∀ᵐ x ∂(Measure.pi P), h x ≤ 0 := by
    rw [← hmap_eq, ae_map_iff hXvec_meas.aemeasurable (measurableSet_le hh_meas measurable_const)]
    exact hh_nonpos
  have hh_pi_int : Integrable h (Measure.pi P) := by
    rw [← hmap_eq]
    exact (integrable_map_measure hh_meas.aestronglyMeasurable hXvec_meas.aemeasurable).2 hh_int
  have h_lhs : ENNReal.ofReal (Real.log (∫ ω, Real.exp (h (Xvec ω)) ∂μ) - ∫ ω, h (Xvec ω) ∂μ) =
      ENNReal.ofReal (Real.log (∫ x, Real.exp (h x) ∂(Measure.pi P)) -
        ∫ x, h x ∂(Measure.pi P)) := by
    rw [← hmap_eq, integral_map hXvec_meas.aemeasurable hh_meas.aestronglyMeasurable,
      integral_map hXvec_meas.aemeasurable hh_meas.exp.aestronglyMeasurable]
  let G₀ : (Fin n → 𝒳) → ℝ≥0∞ := ∑ k : Fin n, fun x ↦
    ENNReal.ofReal (Real.log (∫ z, Real.exp (h (Function.update x k z)) ∂(P k)) -
      ∫ z, h (Function.update x k z) ∂(P k))
  have hG₀_eq : G₀ = fun x ↦ ∑ k : Fin n,
      ENNReal.ofReal (Real.log (∫ z, Real.exp (h (Function.update x k z)) ∂(P k)) -
        ∫ z, h (Function.update x k z) ∂(P k)) := by ext x; simp [G₀]
  have hG₀_aemeas : AEMeasurable G₀ (Measure.pi P) := by
    refine Finset.aemeasurable_sum _ fun k _ ↦ ?_
    have hint1 : AEMeasurable (fun x ↦ ∫ z, Real.exp (h (Function.update x k z)) ∂(P k))
        (Measure.pi P) := by
      let h' : (Fin n → 𝒳) → ℝ := fun x ↦ min (h x) 0
      have hae1 : (fun x ↦ ∫ z, Real.exp (h' (Function.update x k z)) ∂(P k)) =ᵐ[Measure.pi P]
          fun x ↦ ∫ z, Real.exp (h (Function.update x k z)) ∂(P k) := by
        have hp :=
          (TauCeti.measurePreserving_update_prod_pi P k).quasiMeasurePreserving.ae_eq_comp
            (hh_pi_nonpos.mono fun _ hx ↦ min_eq_left hx)
        filter_upwards [Measure.ae_ae_of_ae_prod hp] with x hx
        exact integral_congr_ae (hx.mono fun z hz ↦ by
          change h' (Function.update x k z) = h (Function.update x k z) at hz
          dsimp only; rw [hz])
      exact (measurable_integral_update (P k) k
        (hh_meas.min measurable_const).exp).aemeasurable.congr hae1
    have hint2 : AEMeasurable (fun x ↦ ∫ z, h (Function.update x k z) ∂(P k)) (Measure.pi P) :=
      ((TauCeti.measurePreserving_update_prod_pi P k).integrable_comp_of_integrable
        hh_pi_int).integral_prod_left.aestronglyMeasurable.aemeasurable
    exact (hint1.log.sub hint2).ennreal_ofReal
  rw [hG₀_eq] at hG₀_aemeas
  rw [h_lhs]
  refine (ofReal_log_integral_exp_sub_integral_le_essSup hh_meas hh_pi_nonpos hh_pi_int).trans_eq ?_
  rw [← hmap_eq]
  exact essSup_map_measure (hmap_eq ▸ hG₀_aemeas) hXvec_meas.aemeasurable

end ReverseKLTensorization

end Papers.arxiv_2610_21103
