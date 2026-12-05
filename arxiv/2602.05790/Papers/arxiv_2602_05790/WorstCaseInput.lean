module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Harbuzova, Or Ordentlich, Yury
   Polyanskiy, "Price of metric universality in vector quantization is at most 0.11 bit",
   arXiv:2602.05790 (v2), https://arxiv.org/abs/2602.05790. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05790.CodewordSlack
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Quantile

/-!
# Universal Quantization Scheme and Theorem B.1

This module formalizes the universal random-coding quantization scheme and the worst-case input
rate-distortion guarantee (Theorem B.1 and its $\alpha < 1/4$ remark) from `arXiv:2602.05790v2`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_05790.sum_sq_mulVec_transpose_eq_norm_sq`
* `Papers.arxiv_2602_05790.quadDistortion_le_trace_mul_norm_sq`
* `Papers.arxiv_2602_05790.memLp_two_norm_sq_stdGaussian`
* `Papers.arxiv_2602_05790.integral_rcDistortionVec_stdGaussian`
* `Papers.arxiv_2602_05790.continuous_quadDistortion_pair`
* `Papers.arxiv_2602_05790.finArgmin`
* `Papers.arxiv_2602_05790.tauGridVal`
* `Papers.arxiv_2602_05790.tauGridIdx`
* `Papers.arxiv_2602_05790.tauClampedPSD`
* `Papers.arxiv_2602_05790.universalCodebookReconstruct`
* `Papers.arxiv_2602_05790.universalScheme`
* `Papers.arxiv_2602_05790.exists_measurable_gaussianCodebookMap`
* `Papers.arxiv_2602_05790.universalScheme_fixed_sigma_poly_pi`
* `Papers.arxiv_2602_05790.universalScheme_fixed_sigma_poly`
* `Papers.arxiv_2602_05790.fixed_sigma_guarantee_of_lt`
* `Papers.arxiv_2602_05790.fixed_sigma_remark_alpha_lt`
* `Papers.arxiv_2602_05790.fixed_sigma_guarantee`

## Source correspondence

* `random_coding_general.tex` (`\label{thm:fixed_sigma}`,
  lines 28–151).
* `ProofSketch.tex` (line 110).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_05790

open MeasureTheory ProbabilityTheory Matrix Real BigOperators
open scoped RealInnerProductSpace NNReal ENNReal

/-! ### Private Helpers -/

private lemma integrable_sum_and_integral_sum_wc {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    simp only [Finset.sum_insert ha]; exact ⟨ha'.add h1, by rw [integral_add ha' h1, h2]⟩

private lemma continuous_sum_fin {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_nat_mul_rpow_le_exp_rpow {A p b q : ℝ} (hb : 0 < b) (hq : 0 < q) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A * (n : ℝ) ^ p ≤ Real.exp (b * (n : ℝ) ^ q) := by
  have h0 : (fun x : ℝ ↦ A * x ^ p) =o[Filter.atTop] fun x ↦ Real.exp (b * x ^ q) := by
    refine (((isLittleO_rpow_exp_pos_mul_atTop (p / q) hb).comp_tendsto
      (tendsto_rpow_atTop hq)).const_mul_left A).congr' ?_ (.of_forall fun _ ↦ rfl)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    simp only [Function.comp_apply]; rw [← Real.rpow_mul (by linarith), mul_div_cancel₀ _ hq.ne']
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((h0.bound zero_lt_one).mono fun x hx ↦ by
    have h1 := (le_abs_self _).trans hx
    rwa [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1)
  exact ⟨max 1 (Nat.ceil N), fun n hn ↦
    hN (n : ℝ) ((Nat.le_ceil N).trans (by exact_mod_cast le_trans (le_max_right _ _) hn))⟩

private lemma exists_nat_mul_rpow_le_two_rpow {A p a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A * (n : ℝ) ^ p ≤ (2 : ℝ) ^ (a * (n : ℝ) ^ q) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_mul_rpow_le_exp_rpow (A := A) (p := p)
    (mul_pos ha (Real.log_pos (by norm_num : (1 : ℝ) < 2))) hq
  exact ⟨n₀, fun n hn ↦ (hn₀ n hn).trans_eq
    (by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring)⟩

private lemma exists_nat_mul_rpow_mul_exp_neg_le {A p b q eps : ℝ}
    (hb : 0 < b) (hq : 0 < q) (heps : 0 < eps) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A * (n : ℝ) ^ p * Real.exp (-(b * (n : ℝ) ^ q)) ≤ eps := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_mul_rpow_le_exp_rpow (A := A / eps) (p := p) hb hq
  exact ⟨n₀, fun n hn ↦ ((mul_le_mul_of_nonneg_left ((div_le_one (Real.exp_pos _)).mpr
    (hn₀ n hn)) heps.le).trans_eq' (by rw [Real.exp_neg]; field_simp [heps.ne'])).trans_eq
    (mul_one eps)⟩

private lemma exists_nat_rpow_ge {A q : ℝ} (hq : 0 < q) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A ≤ (n : ℝ) ^ q := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_rpow_atTop hq).eventually_ge_atTop A)
  exact ⟨Nat.ceil N, fun n hn ↦ hN (n : ℝ) ((Nat.le_ceil N).trans (by exact_mod_cast hn))⟩

private lemma rpow_two_mul_eq_sq {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : x ^ (2 * y) = (x ^ y) ^ 2 := by
  rw [← Real.rpow_natCast (x ^ y) 2, ← Real.rpow_mul hx, mul_comm y (2 : ℕ)]; norm_cast

private lemma mul_rpow_sub_one_le_half {n c q : ℝ} (hn : 0 < n) (hq : 2 * c ≤ n ^ q) :
    c * n ^ (-q) ≤ 1 / 2 := by
  rw [Real.rpow_neg hn.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hn _)]; linarith

theorem sum_sq_mulVec_transpose_eq_norm_sq {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, (Uᵀ *ᵥ x.ofLp) i ^ 2 = ‖x‖ ^ 2 := by
  have hU_mul : U * Uᵀ = 1 := by simpa [Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]
  simpa [dotProduct, sq] using show dotProduct (Uᵀ *ᵥ x.ofLp) (Uᵀ *ᵥ x.ofLp) =
    dotProduct x.ofLp x.ofLp by rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hU_mul,
    one_mulVec]

private lemma quadDistortion_smul_sub_eq' {n : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ)
    (a b : ℝ) (c : EuclideanSpace ℝ (Fin n)) :
    quadDistortion SigmaX (a • c) (b • c) = (b - a) ^ 2 * quadDistortion SigmaX 0 c := by
  rw [show quadDistortion SigmaX (a • c) (b • c) =
      quadDistortion SigmaX ((b - a) • 0) ((b - a) • c) by
    simp only [quadDistortion_eq_dotProduct]; congr 1
    · { ext i; simp; ring }; · { congr 1; ext i; simp; ring }, quadDistortion_smul_vectors]

theorem quadDistortion_le_trace_mul_norm_sq {n : ℕ} {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosSemidef) (htr : SigmaX.trace = (n : ℝ))
    (w c : EuclideanSpace ℝ (Fin n)) :
    quadDistortion SigmaX w c ≤ 2 * (n : ℝ) * ‖w‖ ^ 2 + 2 * (n : ℝ) * ‖c‖ ^ 2 := by
  obtain ⟨U, hU, hSigma_eq⟩ := exists_orthogonal_diagonal_symmSpectrum hSigma.isHermitian
  set lam := symmSpectrum SigmaX; have hlam := symmSpectrum_nonneg hSigma
  have hlam_le : ∀ i : Fin n, lam i ≤ (n : ℝ) := fun i ↦
    ((sum_symmSpectrum_eq_trace hSigma.isHermitian).trans htr) ▸
      Finset.single_le_sum (fun j _ ↦ hlam j) (Finset.mem_univ i)
  rw [hSigma_eq, quadDistortion_orthogonal_diagonal]
  have h1 : ∑ i : Fin n, lam i * ((Uᵀ *ᵥ w.ofLp) i - (Uᵀ *ᵥ c.ofLp) i) ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n, (2 * (Uᵀ *ᵥ w.ofLp) i ^ 2 + 2 * (Uᵀ *ᵥ c.ofLp) i ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ mul_le_mul (hlam_le i)
      (by nlinarith [sq_nonneg ((Uᵀ *ᵥ w.ofLp) i + (Uᵀ *ᵥ c.ofLp) i)]) (sq_nonneg _)
      (Nat.cast_nonneg n)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_sq_mulVec_transpose_eq_norm_sq hU] at h1
  linarith

private lemma integrable_pow_eval_pi (n k : ℕ) (hk : 0 < k) (j : Fin n) :
    Integrable (fun y : Fin n → ℝ ↦ y j ^ k) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
  (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j).integrable_comp_of_integrable
    (g := fun x : ℝ ↦ x ^ k)
    (((memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)).integrable_norm_pow
      (by exact_mod_cast hk.ne')).mono' (continuous_pow k).aestronglyMeasurable
      (.of_forall fun x ↦ by simp [Real.norm_eq_abs]))

theorem memLp_two_norm_sq_stdGaussian (n : ℕ) :
    MemLp (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w‖ ^ 2) 2
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  rw [show (fun w : EuclideanSpace ℝ (Fin n) ↦ (‖w‖ ^ 2) ^ 2) = fun w ↦ ‖w‖ ^ 4 by ext w; ring,
    ← map_pi_eq_stdGaussian]
  refine (integrable_map_measure (continuous_norm.pow 4).aestronglyMeasurable
    (PiLp.continuous_toLp 2 _).measurable.aemeasurable).mpr ?_
  have hnorm4 : ((fun a : EuclideanSpace ℝ (Fin n) ↦ ‖a‖) ^ 4) ∘ WithLp.toLp 2 =
      fun y : Fin n → ℝ ↦ (∑ j : Fin n, y j ^ 2) ^ 2 := by
    ext y; simp only [Function.comp_apply, Pi.pow_apply]
    rw [show ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ^ 4 =
      (‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ 2 by ring, PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm4]
  refine ((integrable_sum_and_integral_sum_wc Finset.univ _
      fun j _ ↦ integrable_pow_eval_pi n 4 (by norm_num) j).1.const_mul (n : ℝ)).mono'
    ((continuous_sum_fin Finset.univ (fun j (y : Fin n → ℝ) ↦ y j ^ 2)
      fun j _ ↦ (continuous_apply j).pow 2).pow 2).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ))
    (fun j ↦ y j ^ 2)
  have hnn : 0 ≤ (∑ j : Fin n, y j ^ 2) ^ 2 := sq_nonneg _
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    Real.norm_eq_abs] at hcs ⊢
  rw [abs_of_nonneg hnn]
  exact hcs.trans_eq (by congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring)

theorem integral_rcDistortionVec_stdGaussian {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (lam : Fin n → ℝ) (Rstar : ℝ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦
        rcDistortionVec lam (Uᵀ *ᵥ w.ofLp) Rstar) (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
      (∫ w : EuclideanSpace ℝ (Fin n), rcDistortionVec lam (Uᵀ *ᵥ w.ofLp) Rstar
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))) = rcDistortion lam Rstar := by
  set μW := stdGaussian (EuclideanSpace ℝ (Fin n)); set T := rcParamOfRate lam Rstar
  have hmeas_mul : Measurable (fun w : EuclideanSpace ℝ (Fin n) ↦ Uᵀ *ᵥ w.ofLp) := by fun_prop
  have hw2_int : ∀ j : Fin n,
      Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ ((Uᵀ *ᵥ w.ofLp) j) ^ 2) μW := fun j ↦
    (integrable_map_measure (show Continuous fun y : Fin n → ℝ ↦ y j ^ 2 from
      (continuous_apply j).pow 2).aestronglyMeasurable hmeas_mul.aemeasurable).mp
      ((map_mulVec_transpose_stdGaussian hU).symm ▸ integrable_pow_eval_pi n 2 (by norm_num) j)
  have hw2_eval : ∀ j : Fin n,
      (∫ w : EuclideanSpace ℝ (Fin n), ((Uᵀ *ᵥ w.ofLp) j) ^ 2 ∂μW) = 1 := fun j ↦ by
    have h1 := integral_map (μ := μW) hmeas_mul.aemeasurable
      (f := fun y : Fin n → ℝ ↦ y j ^ 2) ((continuous_apply j).pow 2).aestronglyMeasurable
    have h2 := integral_map (μ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (measurable_pi_apply j).aemeasurable (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    rw [map_mulVec_transpose_stdGaussian hU] at h1
    rw [(measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j).map_eq] at h2
    rw [← h1, ← h2]; simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  rw [show (fun w : EuclideanSpace ℝ (Fin n) ↦ rcDistortionVec lam (Uᵀ *ᵥ w.ofLp) Rstar) =
      fun w ↦ (1 / (n : ℝ)) * ∑ j : Fin n, (lam j / (1 + lam j * T)) * ((Uᵀ *ᵥ w.ofLp) j) ^ 2
      by ext w; rw [rcDistortionVec_def, rcDistortionVecParam_apply]
         congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_sum_and_integral_sum_wc (P := μW) Finset.univ
    (fun j w ↦ (lam j / (1 + lam j * T)) * ((Uᵀ *ᵥ w.ofLp) j) ^ 2)
    fun j _ ↦ (hw2_int j).const_mul _
  refine ⟨hsum_int.const_mul _, ?_⟩
  rw [integral_const_mul, hsum_eq]; simp_rw [integral_const_mul, hw2_eval, mul_one]
  rw [rcDistortion_def, rcDistortionParam_apply]

private lemma measurable_apply_fin {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {M : ℕ} {idx : Ω → Fin M} (hidx : Measurable idx) {g : Ω → Fin M → E}
    (hg : ∀ i : Fin M, Measurable fun ω ↦ g ω i) : Measurable fun ω ↦ g ω (idx ω) := by
  intro s _; rw [show (fun ω ↦ g ω (idx ω)) ⁻¹' s =
    ⋃ i : Fin M, (idx ⁻¹' {i}) ∩ ((fun ω ↦ g ω i) ⁻¹' s) by ext ω; simp]
  exact MeasurableSet.iUnion fun i ↦ (hidx (measurableSet_singleton i)).inter ((hg i) ‹_›)

/-! ### Section 1: Universal Quantization Scheme (`random_coding_general.tex`, lines 48–70) -/

private lemma finArgmin_nonempty {M : ℕ} (hM : 0 < M) (f : Fin M → ℝ) :
    (Finset.univ.filter fun i : Fin M ↦ ∀ j : Fin M, f i ≤ f j).Nonempty := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ f ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hi₀ j (Finset.mem_univ j)⟩⟩

/-- Canonical argmin index over `Fin M` (`0 < M`), breaking ties by choosing the smallest
index minimizing `f`. -/
noncomputable def finArgmin {M : ℕ} (hM : 0 < M) (f : Fin M → ℝ) : Fin M := by
  classical
  exact (Finset.univ.filter fun i : Fin M ↦ ∀ j : Fin M, f i ≤ f j).min' (finArgmin_nonempty hM f)

theorem finArgmin_le {M : ℕ} (hM : 0 < M) (f : Fin M → ℝ) (j : Fin M) :
    f (finArgmin hM f) ≤ f j := by
  classical exact (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun i : Fin M ↦ ∀ k : Fin M, f i ≤ f k) (finArgmin_nonempty hM f))).2 j

theorem finArgmin_eq_iff {M : ℕ} (hM : 0 < M) (f : Fin M → ℝ) (k : Fin M) :
    finArgmin hM f = k ↔ (∀ j : Fin M, j < k → f k < f j) ∧ (∀ j : Fin M, f k ≤ f j) := by
  classical
  let S := Finset.univ.filter fun i : Fin M ↦ ∀ j : Fin M, f i ≤ f j
  have hS : S.Nonempty := finArgmin_nonempty hM f; change S.min' hS = k ↔ _
  refine ⟨fun heq ↦ ?_, fun ⟨hstrict, hk_min⟩ ↦ le_antisymm
    (Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_min⟩))
    (Finset.le_min' S hS k fun i hi ↦ by
      by_contra! hik; linarith [hstrict i hik, (Finset.mem_filter.mp hi).2 k])⟩
  have hk := (Finset.mem_filter.mp (heq ▸ Finset.min'_mem S hS)).2
  refine ⟨fun j hjk ↦ ?_, hk⟩; by_contra! hle
  have hle' := Finset.min'_le S j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m ↦ hle.trans (hk m)⟩)
  rw [heq] at hle'; exact not_lt_of_ge hle' hjk

theorem measurable_finArgmin {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} (hM : 0 < M)
    {F : Ω → Fin M → ℝ} (hF : ∀ i : Fin M, Measurable fun ω ↦ F ω i) :
    Measurable fun ω ↦ finArgmin hM (F ω) := by
  intro s _
  rw [show (fun ω ↦ finArgmin hM (F ω)) ⁻¹' s = ⋃ k ∈ s, {ω : Ω | finArgmin hM (F ω) = k} by
    ext ω; simp]
  refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
  rw [show {ω : Ω | finArgmin hM (F ω) = k} =
      (⋂ j : Fin M, if j < k then {ω : Ω | F ω k < F ω j} else Set.univ) ∩
        (⋂ j : Fin M, {ω : Ω | F ω k ≤ F ω j}) by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, finArgmin_eq_iff hM]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ by split_ifs with hjk; exacts [h1 j hjk, trivial], h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun j hjk ↦ by simpa [hjk] using h1 j, h2⟩⟩]
  exact (MeasurableSet.iInter fun j ↦
    by by_cases hjk : j < k <;> simp [hjk, measurableSet_lt (hF k) (hF j)]).inter
    (MeasurableSet.iInter fun j ↦ measurableSet_le (hF k) (hF j))

/-- Uniform grid point on $[0, n^\alpha]$ indexed by `k : Fin (K + 1)`. -/
noncomputable def tauGridVal (n : ℕ) (α : ℝ) (K : ℕ) (k : Fin (K + 1)) : ℝ :=
  if K = 0 then 0 else ((k : ℕ) : ℝ) / (K : ℝ) * (n : ℝ) ^ α

theorem tauGridVal_def (n : ℕ) (α : ℝ) (K : ℕ) (k : Fin (K + 1)) :
    tauGridVal n α K k = if K = 0 then 0 else ((k : ℕ) : ℝ) / (K : ℝ) * (n : ℝ) ^ α := by rfl

@[simp]
theorem tauGridVal_apply (n : ℕ) (α : ℝ) (K : ℕ) (k : Fin (K + 1)) :
    tauGridVal n α K k = if K = 0 then 0 else ((k : ℕ) : ℝ) / (K : ℝ) * (n : ℝ) ^ α := by rfl

theorem tauGridVal_nonneg (n : ℕ) (α : ℝ) (K : ℕ) (k : Fin (K + 1)) :
    0 ≤ tauGridVal n α K k := by rw [tauGridVal_def]; split_ifs; exacts [le_rfl, by positivity]

theorem tauGridVal_le (n : ℕ) (α : ℝ) (K : ℕ) (k : Fin (K + 1)) :
    tauGridVal n α K k ≤ (n : ℝ) ^ α := by
  rw [tauGridVal_def]; split_ifs with hK
  · exact Real.rpow_nonneg (Nat.cast_nonneg n) α
  · exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) α)
      ((div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK))).mpr
        (by exact_mod_cast Nat.le_of_lt_succ k.isLt))

/-- Grid index in `Fin (K + 1)` approximating a clamped scaling factor `tau ∈ [0, n^α]`. -/
noncomputable def tauGridIdx (n : ℕ) (α : ℝ) (K : ℕ) (tau : ℝ) : Fin (K + 1) :=
  if K = 0 then 0
  else ⟨min K (Nat.floor (tau / (n : ℝ) ^ α * (K : ℝ))), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

theorem tauGridIdx_def (n : ℕ) (α : ℝ) (K : ℕ) (tau : ℝ) :
    tauGridIdx n α K tau = if K = 0 then 0 else ⟨min K (Nat.floor (tau / (n : ℝ) ^ α * (K : ℝ))),
      Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ := by rfl

@[simp]
theorem tauGridIdx_apply (n : ℕ) (α : ℝ) (K : ℕ) (tau : ℝ) :
    tauGridIdx n α K tau = if K = 0 then 0 else ⟨min K (Nat.floor (tau / (n : ℝ) ^ α * (K : ℝ))),
      Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ := by rfl

theorem tauGridVal_tauGridIdx_sub_le {n K : ℕ} (hn : 0 < n) (hK : 0 < K) (α : ℝ) {tau : ℝ}
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ (n : ℝ) ^ α) :
    |tauGridVal n α K (tauGridIdx n α K tau) - tau| ≤ (n : ℝ) ^ α / (K : ℝ) := by
  have hn_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set u : ℝ := tau / (n : ℝ) ^ α * (K : ℝ); have hu0 : 0 ≤ u := by positivity
  have huK : u ≤ (K : ℝ) := by
    simpa [u] using mul_le_of_le_one_left hK_pos.le ((div_le_one hn_pos).mpr htau1)
  have hidx : (tauGridIdx n α K tau : ℕ) = Nat.floor u := by
    rw [tauGridIdx_def, ite_eq_right_iff.mpr fun h ↦ absurd h hK.ne']
    exact min_eq_right (Nat.lt_succ_iff.mp ((Nat.floor_lt hu0).mpr (by push_cast; linarith)))
  rw [tauGridVal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hK.ne', hidx,
    show ((Nat.floor u : ℝ) / (K : ℝ)) * (n : ℝ) ^ α - tau =
        ((Nat.floor u : ℝ) - u) * ((n : ℝ) ^ α / (K : ℝ)) by
      simp only [u]; field_simp [hn_pos.ne', hK_pos.ne'],
    abs_mul, abs_of_nonneg (div_nonneg hn_pos.le hK_pos.le),
    abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hu0)), neg_sub]
  exact mul_le_of_le_one_left (div_nonneg hn_pos.le hK_pos.le)
    (by linarith [Nat.lt_floor_add_one u])

theorem measurable_tauGridIdx (n : ℕ) (α : ℝ) (K : ℕ) : Measurable (tauGridIdx n α K) := by
  rw [show tauGridIdx n α K = fun tau ↦ if K = 0 then 0 else ⟨min K
    (Nat.floor (tau / (n : ℝ) ^ α * (K : ℝ))), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ from
      funext (tauGridIdx_def n α K)]
  by_cases hK : K = 0
  · simp [hK]
  · simp only [hK, ↓reduceIte]
    exact Measurable.comp (fun _ _ ↦ MeasurableSet.of_discrete : Measurable fun k : ℕ ↦
        (⟨min K k, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ : Fin (K + 1)))
      (Nat.measurable_floor.comp ((measurable_id.div_const _).mul_const _))

theorem continuous_tauMatrix_of_posSemidef {n : ℕ} {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosSemidef) (Rstar : ℝ) :
    Continuous fun w : EuclideanSpace ℝ (Fin n) ↦ tauMatrix w SigmaX Rstar := by
  obtain ⟨U, hU, hSigma_eq⟩ := exists_orthogonal_diagonal_symmSpectrum hSigma.isHermitian
  set lam := symmSpectrum SigmaX; set T := rcParamOfRate lam Rstar
  rw [show (fun w : EuclideanSpace ℝ (Fin n) ↦ tauMatrix w SigmaX Rstar) = fun w ↦
      √(T * ∑ j : Fin n, ((Uᵀ *ᵥ w.ofLp) j) ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2) /
        √(∑ j : Fin n, lam j / (1 + lam j * T)) from funext fun w ↦ by
    conv_lhs => rw [hSigma_eq]
    rw [tauMatrix_eq_tauVec_of_orthogonal_diagonal w hU (symmSpectrum_nonneg hSigma) Rstar,
      tauVec_def]]
  have hV : Continuous fun w : EuclideanSpace ℝ (Fin n) ↦ Uᵀ *ᵥ w.ofLp := continuous_pi fun i ↦
    continuous_sum_fin Finset.univ (fun j (w : EuclideanSpace ℝ (Fin n)) ↦ (Uᵀ i j) * w.ofLp j)
      fun j _ ↦ continuous_const.mul (PiLp.continuous_apply 2 _ j)
  exact (Continuous.sqrt (continuous_const.mul (continuous_sum_fin Finset.univ
    (fun j (w : EuclideanSpace ℝ (Fin n)) ↦
      ((Uᵀ *ᵥ w.ofLp) j) ^ 2 * lam j ^ 2 / (1 + lam j * T) ^ 2) fun j _ ↦
    ((((continuous_apply j).comp hV).pow 2).mul continuous_const).div_const _))).div_const _

theorem continuous_tauClamped_of_posSemidef {n : ℕ} (α : ℝ) {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosSemidef) (Rstar : ℝ) :
    Continuous fun w : EuclideanSpace ℝ (Fin n) ↦ tauClamped α w SigmaX Rstar := by
  rw [show (fun w : EuclideanSpace ℝ (Fin n) ↦ tauClamped α w SigmaX Rstar) =
      fun w ↦ min (tauMatrix w SigmaX Rstar) ((n : ℝ) ^ α) from
      funext fun w ↦ tauClamped_def α w _ _]
  exact (continuous_tauMatrix_of_posSemidef hSigma Rstar).min continuous_const

/-- Positive-semidefinite totalization of `tauClamped` (matching `tauClamped` for all
$\Sigma_X \succeq 0$ and returning $0$ otherwise), ensuring continuity in $w$ for every matrix
`SigmaX`. -/
noncomputable def tauClampedPSD {n : ℕ} (α : ℝ) (w : EuclideanSpace ℝ (Fin n))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) (Rstar : ℝ) : ℝ := by
  classical exact if SigmaX.PosSemidef then tauClamped α w SigmaX Rstar else 0

theorem tauClampedPSD_def {n : ℕ} (α : ℝ) (w : EuclideanSpace ℝ (Fin n))
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) (Rstar : ℝ) : tauClampedPSD α w SigmaX Rstar =
    by classical exact if SigmaX.PosSemidef then tauClamped α w SigmaX Rstar else 0 := by rfl

theorem tauClampedPSD_of_posSemidef {n : ℕ} (α : ℝ) (w : EuclideanSpace ℝ (Fin n))
    {SigmaX : Matrix (Fin n) (Fin n) ℝ} (hSigma : SigmaX.PosSemidef) (Rstar : ℝ) :
    tauClampedPSD α w SigmaX Rstar = tauClamped α w SigmaX Rstar := by
  classical rw [tauClampedPSD_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hSigma h

theorem continuous_tauClampedPSD {n : ℕ} (α : ℝ) (SigmaX : Matrix (Fin n) (Fin n) ℝ) (Rstar : ℝ) :
    Continuous fun w : EuclideanSpace ℝ (Fin n) ↦ tauClampedPSD α w SigmaX Rstar := by
  classical by_cases hSigma : SigmaX.PosSemidef
  · rw [show (fun w ↦ tauClampedPSD α w SigmaX Rstar) = fun w ↦ tauClamped α w SigmaX Rstar from
      funext fun w ↦ tauClampedPSD_of_posSemidef α w hSigma Rstar]
    exact continuous_tauClamped_of_posSemidef α hSigma Rstar
  · rw [show (fun w ↦ tauClampedPSD α w SigmaX Rstar) = fun _ ↦ 0 from funext fun w ↦ by
      simp [tauClampedPSD_def, hSigma]]
    exact continuous_const

theorem continuous_quadDistortion_pair {n : ℕ} (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      quadDistortion SigmaX p.1 p.2 := by
  rw [show (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      quadDistortion SigmaX p.1 p.2) = fun p ↦
      ⟪p.1 - p.2, LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin SigmaX)
        (p.1 - p.2)⟫ by ext p; rw [quadDistortion_apply, LinearMap.coe_toContinuousLinearMap']]
  fun_prop

private lemma measurable_tauGridVal_comp {Ω : Type*} [MeasurableSpace Ω] (n K : ℕ) (α Rstar : ℝ)
    (SigmaX : Matrix (Fin n) (Fin n) ℝ) {f : Ω → EuclideanSpace ℝ (Fin n)} (hf : Measurable f) :
    Measurable fun ω ↦
      tauGridVal n α K (tauGridIdx n α K (tauClampedPSD α (f ω) SigmaX Rstar)) :=
  (Measurable.of_discrete (f := tauGridVal n α K)).comp
    ((measurable_tauGridIdx n α K).comp
      ((continuous_tauClampedPSD α SigmaX Rstar).measurable.comp hf))

/-- Codebook-level reconstruction corresponding to `universalScheme` evaluated on a codebook
`cbook : Fin M_code → EuclideanSpace ℝ (Fin n)`. -/
noncomputable def universalCodebookReconstruct (n M_code K : ℕ) (hM : 0 < M_code)
    (α Rstar : ℝ) (cbook : Fin M_code → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  let q := tauGridVal n α K (tauGridIdx n α K (tauClampedPSD α w SigmaX Rstar))
  q • cbook (finArgmin hM (fun i ↦ quadDistortion SigmaX w (q • cbook i)))

theorem universalCodebookReconstruct_def (n M_code K : ℕ) (hM : 0 < M_code)
    (α Rstar : ℝ) (cbook : Fin M_code → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    universalCodebookReconstruct n M_code K hM α Rstar cbook w SigmaX =
      let q := tauGridVal n α K (tauGridIdx n α K (tauClampedPSD α w SigmaX Rstar))
      q • cbook (finArgmin hM (fun i ↦ quadDistortion SigmaX w (q • cbook i))) := by rfl

theorem measurable_universalCodebookReconstruct (n M_code K : ℕ) (hM : 0 < M_code)
    (α Rstar : ℝ) (SigmaX : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin n) × (Fin M_code → EuclideanSpace ℝ (Fin n)) ↦
      universalCodebookReconstruct n M_code K hM α Rstar p.2 p.1 SigmaX := by
  have hq := measurable_tauGridVal_comp n K α Rstar SigmaX
    (measurable_fst : Measurable fun p : EuclideanSpace ℝ (Fin n) ×
      (Fin M_code → EuclideanSpace ℝ (Fin n)) ↦ p.1)
  have hc : ∀ i : Fin M_code, Measurable fun p :
      EuclideanSpace ℝ (Fin n) × (Fin M_code → EuclideanSpace ℝ (Fin n)) ↦ p.2 i :=
    fun i ↦ (measurable_pi_apply i).comp measurable_snd
  exact hq.smul (measurable_apply_fin (measurable_finArgmin hM fun i ↦
    (continuous_quadDistortion_pair SigmaX).measurable.comp
      (measurable_fst.prodMk (hq.smul (hc i)))) hc)

/-- Universal shared-randomness quantization scheme (`random_coding_general.tex`, lines 48–70;
`random_coding_gaussian.tex`, lines 53–78). -/
noncomputable def universalScheme (n M_code K : ℕ) (hM : 0 < M_code) (α Rstar : ℝ)
    (C : ℝ → Fin M_code → EuclideanSpace ℝ (Fin n)) (hC : Measurable C) :
    SharedUniversalQuantizer n (M_code * (K + 1)) where
  enc w SigmaX s :=
    let k := tauGridIdx n α K (tauClampedPSD α w SigmaX Rstar)
    finProdFinEquiv
      (finArgmin hM (fun i ↦ quadDistortion SigmaX w (tauGridVal n α K k • C s i)), k)
  dec m s := tauGridVal n α K (finProdFinEquiv.symm m).2 • C s (finProdFinEquiv.symm m).1
  measurable_enc SigmaX := by
    have hk : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        tauGridIdx n α K (tauClampedPSD α p.1 SigmaX Rstar) :=
      (measurable_tauGridIdx n α K).comp
        ((continuous_tauClampedPSD α SigmaX Rstar).measurable.comp measurable_fst)
    have hq := measurable_tauGridVal_comp n K α Rstar SigmaX
      (measurable_fst : Measurable fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1)
    exact Measurable.comp (fun _ _ ↦ MeasurableSet.of_discrete : Measurable (finProdFinEquiv :
        Fin M_code × Fin (K + 1) → Fin (M_code * (K + 1))))
      ((measurable_finArgmin hM fun i ↦ (continuous_quadDistortion_pair SigmaX).measurable.comp
        (measurable_fst.prodMk (hq.smul ((measurable_pi_apply i).comp
          (hC.comp measurable_snd))))).prodMk hk)
  measurable_dec m := (measurable_const : Measurable fun _ : ℝ ↦
      tauGridVal n α K (finProdFinEquiv.symm m).2).smul
    ((measurable_pi_apply (finProdFinEquiv.symm m).1).comp hC)

theorem universalScheme_enc_apply (n M_code K : ℕ) (hM : 0 < M_code) (α Rstar : ℝ)
    (C : ℝ → Fin M_code → EuclideanSpace ℝ (Fin n)) (hC : Measurable C)
    (w : EuclideanSpace ℝ (Fin n)) (SigmaX : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    (universalScheme n M_code K hM α Rstar C hC).enc w SigmaX s = finProdFinEquiv
      (finArgmin hM (fun i ↦ quadDistortion SigmaX w
        (tauGridVal n α K (tauGridIdx n α K (tauClampedPSD α w SigmaX Rstar)) • C s i)),
       tauGridIdx n α K (tauClampedPSD α w SigmaX Rstar)) := by rfl

theorem universalScheme_dec_apply (n M_code K : ℕ) (hM : 0 < M_code) (α Rstar : ℝ)
    (C : ℝ → Fin M_code → EuclideanSpace ℝ (Fin n)) (hC : Measurable C)
    (m : Fin (M_code * (K + 1))) (s : ℝ) :
    (universalScheme n M_code K hM α Rstar C hC).dec m s =
      tauGridVal n α K (finProdFinEquiv.symm m).2 • C s (finProdFinEquiv.symm m).1 := by rfl

theorem universalScheme_reconstruct_eq (n M_code K : ℕ) (hM : 0 < M_code) (α Rstar : ℝ)
    (C : ℝ → Fin M_code → EuclideanSpace ℝ (Fin n)) (hC : Measurable C)
    (w : EuclideanSpace ℝ (Fin n)) (SigmaX : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    (universalScheme n M_code K hM α Rstar C hC).reconstruct w SigmaX s =
      tauGridVal n α K (tauGridIdx n α K (tauClampedPSD α w SigmaX Rstar)) • C s (finArgmin hM
        (fun i ↦ quadDistortion SigmaX w
          (tauGridVal n α K (tauGridIdx n α K (tauClampedPSD α w SigmaX Rstar)) • C s i))) := by
  rw [SharedUniversalQuantizer.reconstruct_apply, universalScheme_enc_apply,
    universalScheme_dec_apply, finProdFinEquiv.symm_apply_apply]

theorem universalScheme_reconstruct_eq_of_posSemidef (n M_code K : ℕ) (hM : 0 < M_code)
    (α Rstar : ℝ) (C : ℝ → Fin M_code → EuclideanSpace ℝ (Fin n)) (hC : Measurable C)
    (w : EuclideanSpace ℝ (Fin n)) {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosSemidef) (s : ℝ) :
    (universalScheme n M_code K hM α Rstar C hC).reconstruct w SigmaX s =
      tauGridVal n α K (tauGridIdx n α K (tauClamped α w SigmaX Rstar)) • C s (finArgmin hM
        (fun i ↦ quadDistortion SigmaX w
          (tauGridVal n α K (tauGridIdx n α K (tauClamped α w SigmaX Rstar)) • C s i))) := by
  rw [universalScheme_reconstruct_eq, tauClampedPSD_of_posSemidef α w hSigma Rstar]

theorem universalScheme_reconstruct_eq_codebook (n M_code K : ℕ) (hM : 0 < M_code) (α Rstar : ℝ)
    (C : ℝ → Fin M_code → EuclideanSpace ℝ (Fin n)) (hC : Measurable C)
    (w : EuclideanSpace ℝ (Fin n)) (SigmaX : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    (universalScheme n M_code K hM α Rstar C hC).reconstruct w SigmaX s =
      universalCodebookReconstruct n M_code K hM α Rstar (C s) w SigmaX := by
  rw [universalScheme_reconstruct_eq, universalCodebookReconstruct_def]

theorem quadDistortion_universalScheme_reconstruct_le (n M_code K : ℕ) (hM : 0 < M_code)
    (α Rstar : ℝ) (C : ℝ → Fin M_code → EuclideanSpace ℝ (Fin n)) (hC : Measurable C)
    (w : EuclideanSpace ℝ (Fin n)) {SigmaX : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : SigmaX.PosSemidef) (s : ℝ) (i₀ : Fin M_code) :
    quadDistortion SigmaX w
        ((universalScheme n M_code K hM α Rstar C hC).reconstruct w SigmaX s) ≤
      quadDistortion SigmaX w
        (tauGridVal n α K (tauGridIdx n α K (tauClamped α w SigmaX Rstar)) • C s i₀) := by
  rw [universalScheme_reconstruct_eq_of_posSemidef n M_code K hM α Rstar C hC w hSigma s]
  exact finArgmin_le hM (fun i ↦ quadDistortion SigmaX w
    (tauGridVal n α K (tauGridIdx n α K (tauClamped α w SigmaX Rstar)) • C s i)) i₀

/-! ### Section 2: Shared Randomness Map from `volume.restrict (Set.Icc 0 1)` -/

private lemma exists_measurable_map_volume_Icc_eq {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] (μ : Measure S) [IsProbabilityMeasure μ] :
    ∃ η : ℝ → S, Measurable η ∧ (volume.restrict (Set.Icc (0 : ℝ) 1)).map η = μ := by
  classical
  let f : S → ℝ := MeasureTheory.embeddingReal S
  have hf : MeasurableEmbedding f := MeasureTheory.measurableEmbedding_embeddingReal S
  let ν : Measure ℝ := μ.map f
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
  let g : ℝ → S := fun y ↦
    if hy : y ∈ Set.range f then (Equiv.ofInjective f hf.injective).symm ⟨y, hy⟩
    else Classical.arbitrary S
  have hg_comp : g ∘ f = id := by
    ext x
    simp only [Function.comp_apply, id_eq, g]
    split_ifs with h
    · exact (Equiv.ofInjective f hf.injective).symm_apply_apply x
    · exact absurd (Set.mem_range_self x) h
  have hg_meas : Measurable g := by
    intro s hs
    have hpre : g ⁻¹' s =
        if Classical.arbitrary S ∈ s then (f '' s) ∪ (Set.range f)ᶜ else f '' s := by
      split_ifs with ha
      · ext y
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_compl_iff, g]
        split_ifs with hy
        · constructor
          · intro hmem
            left
            refine ⟨(Equiv.ofInjective f hf.injective).symm ⟨y, hy⟩, hmem, ?_⟩
            exact congrArg Subtype.val
              ((Equiv.ofInjective f hf.injective).apply_symm_apply ⟨y, hy⟩)
          · rintro (⟨x, hx, rfl⟩ | hnot)
            · rw [show (Equiv.ofInjective f hf.injective).symm ⟨f x, hy⟩ = x from
                (Equiv.ofInjective f hf.injective).symm_apply_apply x]
              exact hx
            · exact absurd hy hnot
        · simp only [ha, true_iff]
          exact Or.inr hy
      · ext y
        simp only [Set.mem_preimage, Set.mem_image, g]
        split_ifs with hy
        · constructor
          · intro hmem
            refine ⟨(Equiv.ofInjective f hf.injective).symm ⟨y, hy⟩, hmem, ?_⟩
            exact congrArg Subtype.val
              ((Equiv.ofInjective f hf.injective).apply_symm_apply ⟨y, hy⟩)
          · rintro ⟨x, hx, rfl⟩
            rw [show (Equiv.ofInjective f hf.injective).symm ⟨f x, hy⟩ = x from
              (Equiv.ofInjective f hf.injective).symm_apply_apply x]
            exact hx
        · simp only [ha, false_iff, not_exists, not_and]
          exact fun x _ hfx ↦ hy ⟨x, hfx⟩
    rw [hpre]
    split_ifs
    · exact (hf.measurableSet_image.mpr hs).union hf.measurableSet_range.compl
    · exact hf.measurableSet_image.mpr hs
  let η : ℝ → S := g ∘ ν.quantile
  refine ⟨η, hg_meas.comp (Measure.measurable_quantile ν), ?_⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
    ← Measure.map_map hg_meas (Measure.measurable_quantile ν), Measure.map_quantile_volume_Ioo ν]
  change (μ.map f).map g = μ
  rw [Measure.map_map hg_meas hf.measurable, hg_comp, Measure.map_id]

/-- Existence of a Borel measurable map pushing `Unif([0, 1])` forward to the i.i.d. standard
Gaussian codebook distribution of size `M_code` in dimension `n`. -/
theorem exists_measurable_gaussianCodebookMap (n M_code : ℕ) :
    ∃ C : ℝ → Fin M_code → EuclideanSpace ℝ (Fin n), Measurable C ∧
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map C =
        Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n)) :=
  exists_measurable_map_volume_Icc_eq
    (Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n)))

/-! ### Section 3: Theorem B.1 (`\label{thm:fixed_sigma}` and Remark) -/

private lemma sqrt_add_le_wc {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x + y) ≤ √x + √y := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))]
  exact Real.sqrt_le_sqrt (by
    rw [add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    nlinarith [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)])

private lemma isAdmissibleWSigma_smul_rpow {n : ℕ} {α β : ℝ} (hn : 0 < n)
    {W : EuclideanSpace ℝ (Fin n)} {SigmaX U : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hAdm : IsAdmissibleWSigma α W SigmaX U lam) :
    IsAdmissibleWSigma (α - β) ((n : ℝ) ^ (-β) • W) SigmaX U lam := by
  rcases (isAdmissibleWSigma_iff α W SigmaX U lam).mp hAdm with ⟨hU, hlam, hsum, hSigma, hnorm⟩
  refine (isAdmissibleWSigma_iff _ _ _ _ _).mpr ⟨hU, hlam, hsum, hSigma, ?_⟩
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow_pos : 0 < (n : ℝ) ^ (-β) := Real.rpow_pos_of_pos hn_pos (-β)
  rw [show Uᵀ *ᵥ ((n : ℝ) ^ (-β) • W).ofLp = (n : ℝ) ^ (-β) • (Uᵀ *ᵥ W.ofLp) from
    Matrix.mulVec_smul _ _ _, norm_smul, Real.norm_of_nonneg hpow_pos.le]
  exact (mul_le_mul_of_nonneg_left hnorm hpow_pos.le).trans_eq
    (by rw [← Real.rpow_add hn_pos]; congr 1; ring)

private lemma rcDistortionVec_le_of_isAdmissible {n : ℕ} (hn : 0 < n) {α Rstar : ℝ}
    (hR : 0 < Rstar) {W : EuclideanSpace ℝ (Fin n)} {SigmaX U : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hAdm : IsAdmissibleWSigma α W SigmaX U lam) :
    rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar ≤ (n : ℝ) ^ (2 * α) / (2 * Real.log 2 * Rstar) := by
  rcases (isAdmissibleWSigma_iff α W SigmaX U lam).mp hAdm with ⟨_, hlam, hsum, _, hnorm⟩
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set T := rcParamOfRate lam Rstar
  have hT_lb : 2 * Real.log 2 * Rstar ≤ T := (rcParamOfRate_bounds_of_sum_eq_n hn hlam hsum hR).1
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT_lb
  rw [rcDistortionVec_def, rcDistortionVecParam_apply]
  have hsum_le : ∑ j : Fin n, (Uᵀ *ᵥ W.ofLp) j ^ 2 * lam j / (1 + lam j * T) ≤
      (n : ℝ) * ((n : ℝ) ^ (2 * α) / T) := (Finset.sum_le_sum
    (g := fun _ : Fin n ↦ (n : ℝ) ^ (2 * α) / T) fun j _ ↦ by
      have h1p : 0 < 1 + lam j * T := by nlinarith [hlam j]
      have hWj : (Uᵀ *ᵥ W.ofLp) j ^ 2 ≤ (n : ℝ) ^ (2 * α) := by
        simpa [Real.norm_eq_abs, sq_abs, ← rpow_two_mul_eq_sq hn_pos.le α] using
          pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (Uᵀ *ᵥ W.ofLp) j).trans hnorm) 2
      have hrat : lam j / (1 + lam j * T) ≤ 1 / T := by rw [div_le_div_iff₀ h1p hT_pos]; nlinarith
      exact ((mul_le_mul hWj hrat (div_nonneg (hlam j) h1p.le) (by positivity)).trans_eq'
        (by ring)).trans_eq (by ring)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  exact ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
    (by field_simp [hn_pos.ne'])).trans
    (div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le _) (by positivity) hT_lb)

private lemma poly_codebook_size_bounds {n : ℕ} {Rstar eps0 p : ℝ} (hn : 1 ≤ n)
    (hR : 0 < Rstar) (hε : 0 < eps0) (hp : 0 < p)
    (hpow_ub : 8 * (n : ℝ) ^ p ≤ (2 : ℝ) ^ ((n : ℝ) * (eps0 / 2))) :
    let K := Nat.ceil ((n : ℝ) ^ p) + 1
    let M_code := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0))) / (K + 1)
    0 < M_code ∧ (M_code * (K + 1) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) ∧
      (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) / (8 * (n : ℝ) ^ p) ≤ (M_code : ℝ) ∧
      (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0 / 2)) ≤ (M_code : ℝ) := by
  intro K M_code
  have hnp_ge1 : 1 ≤ (n : ℝ) ^ p := Real.one_le_rpow (by exact_mod_cast hn) hp.le
  have hK_lt : (K : ℝ) < (n : ℝ) ^ p + 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ p by positivity)
    change ((Nat.ceil ((n : ℝ) ^ p) + 1 : ℕ) : ℝ) < _; push_cast; linarith
  set X : ℝ := (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)); set D : ℝ := (K : ℝ) + 1
  have hD_pos : 0 < D := by positivity
  have hD_le : 2 * D ≤ 8 * (n : ℝ) ^ p := by linarith
  have h2D_le_X : 2 * D ≤ X := hD_le.trans (hpow_ub.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)))
  set M_tot := Nat.floor X
  have hMtot_lt : X < ((M_code : ℝ) + 1) * D := by
    have hdiv := Nat.div_add_mod M_tot (K + 1)
    have hmod : M_tot % (K + 1) < K + 1 := Nat.mod_lt M_tot (Nat.succ_pos K)
    have h1 : M_tot + 1 ≤ (M_code + 1) * (K + 1) := by
      change M_tot + 1 ≤ (M_tot / (K + 1) + 1) * (K + 1)
      rw [add_mul, one_mul, mul_comm (M_tot / (K + 1))]; omega
    exact (Nat.lt_floor_add_one X).trans_le (by
      simpa [D] using (by exact_mod_cast h1 : ((M_tot + 1 : ℕ) : ℝ) ≤ ((M_code + 1) * (K + 1) : ℕ)))
  have hM_pos : 0 < M_code := by
    by_contra! h0; have : M_code = 0 := Nat.eq_zero_of_le_zero h0
    rw [this, Nat.cast_zero, zero_add, one_mul] at hMtot_lt; linarith
  have hX2D : X / (2 * D) < (M_code : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    have hM1 : (M_code : ℝ) + 1 ≤ 2 * (M_code : ℝ) := by
      have : (1 : ℝ) ≤ (M_code : ℝ) := by exact_mod_cast hM_pos
      linarith
    exact hMtot_lt.trans_le (by nlinarith [hD_pos])
  refine ⟨hM_pos, (by exact_mod_cast Nat.div_mul_le_self M_tot (K + 1) :
      (M_code * (K + 1) : ℝ) ≤ (M_tot : ℝ)).trans (Nat.floor_le (by positivity)),
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hD_le).trans hX2D.le, ?_⟩
  rw [show (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0 / 2)) = X / (2 : ℝ) ^ ((n : ℝ) * (eps0 / 2)) by
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]; congr 1; ring]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (hD_le.trans hpow_ub)).trans
    hX2D.le

private lemma fixed_sigma_rpow_M_lb {n M_code : ℕ} {p Rstar eps0 γ : ℝ} (c₀ Cnorm : ℝ)
    (hn : 0 < (n : ℝ)) (hε : 0 < eps0)
    (h8np : (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) / (8 * (n : ℝ) ^ p) ≤ (M_code : ℝ))
    (h8np2 : 8 * (n : ℝ) ^ p ≤ (2 : ℝ) ^ (eps0 * (n : ℝ) ^ γ))
    (hc₀ : c₀ = 1 + (Rstar / eps0) * Cnorm) :
    (2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c₀ * (n : ℝ) ^ (γ - 1))) ≤
      (M_code : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * Rstar * (1 + Cnorm * (n : ℝ) ^ (γ - 1))) := by
  have hM_lb : (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0) - eps0 * (n : ℝ) ^ γ) ≤ (M_code : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_div_of_nonneg_left (by positivity)
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos hn p)) h8np2).trans h8np
  have hpow : (n : ℝ) ^ γ = (n : ℝ) * (n : ℝ) ^ (γ - 1) := by
    conv_lhs => rw [show γ = 1 + (γ - 1) by ring]; rw [Real.rpow_add hn, Real.rpow_one]
  rw [show (n : ℝ) * eps0 * (1 - c₀ * (n : ℝ) ^ (γ - 1)) =
      ((n : ℝ) * (Rstar + eps0) - eps0 * (n : ℝ) ^ γ) + -(n : ℝ) * Rstar *
        (1 + Cnorm * (n : ℝ) ^ (γ - 1)) by rw [hpow, hc₀]; field_simp [hε.ne']; ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right hM_lb (by positivity)

private lemma universalScheme_prob_ge_of_pi {n M_code K : ℕ} (hM_pos : 0 < M_code)
    (α Rstar : ℝ) (C_map : ℝ → Fin M_code → EuclideanSpace ℝ (Fin n)) (hC_meas : Measurable C_map)
    (hC_map : (volume.restrict (Set.Icc (0 : ℝ) 1)).map C_map =
      Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n)))
    {W : EuclideanSpace ℝ (Fin n)} {SigmaX : Matrix (Fin n) (Fin n) ℝ} {bound p_lb : ℝ}
    (hp_lb : p_lb ≤ (Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {cbook | (1 / (n : ℝ)) * quadDistortion SigmaX W
        (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook W SigmaX) ≤ bound}) :
    p_lb ≤ (volume.restrict (Set.Icc (0 : ℝ) 1)).real
      {s | (1 / (n : ℝ)) * quadDistortion SigmaX W
          ((universalScheme n M_code K hM_pos α Rstar C_map hC_meas).reconstruct W SigmaX s) ≤
        bound} := by
  have hrec_meas : Measurable fun cbook : Fin M_code → EuclideanSpace ℝ (Fin n) ↦
      universalCodebookReconstruct n M_code K hM_pos α Rstar cbook W SigmaX := by
    simpa only [Function.comp_def, id_eq] using
      (measurable_universalCodebookReconstruct n M_code K hM_pos α Rstar SigmaX).comp
        ((measurable_const (a := W)).prodMk measurable_id)
  have hS_meas : MeasurableSet {cbook : Fin M_code → EuclideanSpace ℝ (Fin n) |
      (1 / (n : ℝ)) * quadDistortion SigmaX W
        (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook W SigmaX) ≤ bound} :=
    measurableSet_le (measurable_const.mul ((continuous_quadDistortion_pair SigmaX).measurable.comp
      ((measurable_const (a := W)).prodMk hrec_meas))) measurable_const
  rw [← hC_map, map_measureReal_apply hC_meas hS_meas] at hp_lb
  simpa only [Set.preimage_ofPred_eq, universalScheme_reconstruct_eq_codebook] using hp_lb

private lemma one_sub_exp_neg_le_of_le {a b : ℝ} (h : a ≤ b) :
    1 - Real.exp (-a) ≤ 1 - Real.exp (-b) := by linarith [Real.exp_le_exp.mpr (neg_le_neg h)]

private lemma fixed_sigma_codebook_mono_of_prob {n M_code K : ℕ} (hM_pos : 0 < M_code)
    {Rstar eta0 α p C_err p_lb : ℝ} (hn_pos_nat : 0 < n) (hR : 0 < Rstar) (hη : 0 < eta0)
    (hα : 0 < α) (hp : 2 * α + 5 ≤ p) (hK_ge : (n : ℝ) ^ p ≤ (K : ℝ))
    (hC_err : C_err = 512 / √(2 * Real.log 2 * Rstar) + 512 * √(eta0 / 2) + 65536)
    (hn4 : 2 * C_err / eta0 ≤ (n : ℝ) ^ (4 : ℝ))
    {W : EuclideanSpace ℝ (Fin n)} {SigmaX U : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hAdm : IsAdmissibleWSigma α W SigmaX U lam) {β : ℝ} (hβ : 0 ≤ β)
    (hp_lb : p_lb ≤ (Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {cbook | ∃ i₀ : Fin M_code,
        (1 / (n : ℝ)) * quadDistortion SigmaX ((n : ℝ) ^ (-β) • W)
            (tauMatrix ((n : ℝ) ^ (-β) • W) SigmaX Rstar • cbook i₀) ≤
          rcDistortionVec lam (Uᵀ *ᵥ ((n : ℝ) ^ (-β) • W).ofLp) Rstar + eta0 / 2 ∧
        quadDistortion SigmaX 0 (cbook i₀) ≤ 65536 * (n : ℝ) ^ 3}) :
    p_lb ≤ (Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {cbook | (1 / (n : ℝ)) * quadDistortion SigmaX W
            (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook W SigmaX) ≤
          rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + (n : ℝ) ^ (2 * β) * eta0} := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hK_pos : 0 < K := Nat.cast_pos.mp (lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos p) hK_ge)
  refine hp_lb.trans (measureReal_mono (fun cbook ⟨i₀, hi₀, hc_norm⟩ ↦ ?_) (measure_ne_top _ _))
  have hPSD := hAdm.posSemidef
  have hrec_le : quadDistortion SigmaX W
      (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook W SigmaX) ≤
      quadDistortion SigmaX W
        (tauGridVal n α K (tauGridIdx n α K (tauClamped α W SigmaX Rstar)) • cbook i₀) := by
    rw [universalCodebookReconstruct_def, tauClampedPSD_of_posSemidef α W hPSD Rstar]
    exact finArgmin_le hM_pos (fun i ↦ quadDistortion SigmaX W
      (tauGridVal n α K (tauGridIdx n α K (tauClamped α W SigmaX Rstar)) • cbook i)) i₀
  refine (mul_le_mul_of_nonneg_left hrec_le (by positivity)).trans ?_
  set τ := tauMatrix W SigmaX Rstar; set W' := (n : ℝ) ^ (-β) • W
  obtain ⟨hτ_nn, hτ_norm, hnorm_α, hclamped_eq⟩ :=
    tauMatrix_bounds_of_isAdmissibleWSigma hAdm Rstar
  have hW'_ofLp : Uᵀ *ᵥ W'.ofLp = (n : ℝ) ^ (-β) • (Uᵀ *ᵥ W.ofLp) := Matrix.mulVec_smul _ _ _
  have hτ'_eq : tauMatrix W' SigmaX Rstar = (n : ℝ) ^ (-β) * τ := by
    rcases (isAdmissibleWSigma_iff α W SigmaX U lam).mp hAdm with ⟨hU, hlam, _, hSig, _⟩
    rw [hSig, tauMatrix_eq_tauVec_of_orthogonal_diagonal W' hU hlam Rstar, hW'_ofLp]
    conv_rhs => rw [show τ = tauMatrix W SigmaX Rstar from rfl, hSig,
      tauMatrix_eq_tauVec_of_orthogonal_diagonal W hU hlam Rstar]
    exact tauVec_smul_vec lam (Real.rpow_nonneg hn_pos.le (-β)) (Uᵀ *ᵥ W.ofLp) Rstar
  have h2β_pos : 0 < (n : ℝ) ^ (2 * β) := Real.rpow_pos_of_pos hn_pos (2 * β)
  have hpow_inv : ((n : ℝ) ^ (-β)) ^ 2 * (n : ℝ) ^ (2 * β) = 1 := by
    rw [← rpow_two_mul_eq_sq hn_pos.le (-β), ← Real.rpow_add hn_pos]; simp
  set q := tauGridVal n α K (tauGridIdx n α K (tauClamped α W SigmaX Rstar))
  set d₁ := (1 / (n : ℝ)) * quadDistortion SigmaX W (τ • cbook i₀)
  set d₂ := (1 / (n : ℝ)) * quadDistortion SigmaX W (q • cbook i₀)
  set d₃ := (1 / (n : ℝ)) * quadDistortion SigmaX (τ • cbook i₀) (q • cbook i₀)
  have hd₁ : d₁ ≤ rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + (n : ℝ) ^ (2 * β) * (eta0 / 2) := by
    rw [hτ'_eq, mul_smul, quadDistortion_smul_vectors, hW'_ofLp, rcDistortionVec_smul_vec] at hi₀
    have hmul := mul_le_mul_of_nonneg_left hi₀ h2β_pos.le
    calc d₁ = (n : ℝ) ^ (2 * β) * ((1 / (n : ℝ)) *
          (((n : ℝ) ^ (-β)) ^ 2 * quadDistortion SigmaX W (τ • cbook i₀))) := by
          linear_combination -d₁ * hpow_inv
      _ ≤ (n : ℝ) ^ (2 * β) *
          (((n : ℝ) ^ (-β)) ^ 2 * rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + eta0 / 2) := hmul
      _ = rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + (n : ℝ) ^ (2 * β) * (eta0 / 2) := by
          linear_combination (rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar) * hpow_inv
  have hq_diff : |q - τ| ≤ (n : ℝ) ^ (α - p) := by
    have h1 := tauGridVal_tauGridIdx_sub_le hn_pos_nat hK_pos α hτ_nn (hτ_norm.trans hnorm_α)
    rw [show q = tauGridVal n α K (tauGridIdx n α K (tauMatrix W SigmaX Rstar)) from
      by simp only [q, hclamped_eq]]
    exact h1.trans ((div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le α)
      (Real.rpow_pos_of_pos hn_pos p) hK_ge).trans_eq (Real.rpow_sub hn_pos α p).symm)
  have hd₃_ub : d₃ ≤ 65536 * (n : ℝ) ^ (-2 * α - 8) := by
    have hq_sq : |q - τ| ^ 2 ≤ (n : ℝ) ^ (2 * α - 2 * p) := by
      simpa [← rpow_two_mul_eq_sq hn_pos.le (α - p), show 2 * (α - p) = 2 * α - 2 * p by ring]
        using pow_le_pow_left₀ (abs_nonneg _) hq_diff 2
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul hq_sq hc_norm
      (quadDistortion_nonneg hPSD 0 _) (by positivity)) (by positivity : 0 ≤ 1 / (n : ℝ))
    rw [sq_abs, ← quadDistortion_smul_sub_eq'] at hmul
    have heq : (1 / (n : ℝ)) * ((n : ℝ) ^ (2 * α - 2 * p) * (65536 * (n : ℝ) ^ 3)) =
        65536 * (n : ℝ) ^ (2 * α - 2 * p + 2) := by
      rw [show (n : ℝ) ^ (2 * α - 2 * p + 2) = (n : ℝ) ^ (2 * α - 2 * p) * (n : ℝ) ^ (2 : ℕ) by
        rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]; norm_num]; field_simp [hn_pos.ne']
    exact hmul.trans (heq.le.trans (by gcongr; linarith))
  have hsqrt_d₃ : √d₃ ≤ 256 * (n : ℝ) ^ (-α - 4) := (Real.sqrt_le_sqrt hd₃_ub).trans_eq
    ((show 65536 * (n : ℝ) ^ (-2 * α - 8) = (256 * (n : ℝ) ^ (-α - 4)) ^ 2 by
      rw [mul_pow, ← rpow_two_mul_eq_sq hn_pos.le (-α - 4)]; norm_num; congr 1; ring) ▸
      Real.sqrt_sq (by positivity))
  have hsqrt_d₁ : √d₁ ≤ (n : ℝ) ^ α / √(2 * Real.log 2 * Rstar) + (n : ℝ) ^ β * √(eta0 / 2) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine (Real.sqrt_le_sqrt (hd₁.trans (add_le_add
      (rcDistortionVec_le_of_isAdmissible hn_pos_nat hR hAdm) le_rfl))).trans
      ((sqrt_add_le_wc (by positivity) (by positivity)).trans ?_)
    rw [Real.sqrt_div (Real.rpow_nonneg hn_pos.le _), rpow_two_mul_eq_sq hn_pos.le α,
      Real.sqrt_sq (Real.rpow_nonneg hn_pos.le _), Real.sqrt_mul (Real.rpow_nonneg hn_pos.le _),
      rpow_two_mul_eq_sq hn_pos.le β, Real.sqrt_sq (Real.rpow_nonneg hn_pos.le _)]
  have h1_le_2β : (1 : ℝ) ≤ (n : ℝ) ^ (2 * β) := Real.one_le_rpow hn_ge1 (by linarith)
  have hd₂_le : d₂ ≤ d₁ + 2 * √d₁ * √d₃ + d₃ := by
    have htri : √d₂ ≤ √d₁ + √d₃ := by
      simpa only [d₁, d₂, d₃, mul_add, ← Real.sqrt_mul (by positivity : 0 ≤ 1 / (n : ℝ))] using
        mul_le_mul_of_nonneg_left (sqrt_quadDistortion_triangle hPSD W (τ • cbook i₀)
          (q • cbook i₀)) (Real.sqrt_nonneg (1 / (n : ℝ)))
    have hd₂_nn : 0 ≤ d₂ := mul_nonneg (by positivity) (quadDistortion_nonneg hPSD _ _)
    have hd₁_nn : 0 ≤ d₁ := mul_nonneg (by positivity) (quadDistortion_nonneg hPSD _ _)
    have hd₃_nn : 0 ≤ d₃ := mul_nonneg (by positivity) (quadDistortion_nonneg hPSD _ _)
    rw [← Real.sq_sqrt hd₂_nn]
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2).trans_eq
      (by rw [add_sq, Real.sq_sqrt hd₁_nn, Real.sq_sqrt hd₃_nn])
  have hcross_d₃ : 2 * √d₁ * √d₃ + d₃ ≤ (n : ℝ) ^ (2 * β) * (C_err * (n : ℝ) ^ (-4 : ℝ)) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_d₁ (by norm_num : (0 : ℝ) ≤ 2))
      hsqrt_d₃ (Real.sqrt_nonneg _) (by positivity)
    have hpa : (n : ℝ) ^ α * (n : ℝ) ^ (-α - 4) = (n : ℝ) ^ (-4 : ℝ) := by
      rw [← Real.rpow_add hn_pos, show α + (-α - 4) = (-4 : ℝ) by ring]
    have hpb : (n : ℝ) ^ β * (n : ℝ) ^ (-α - 4) ≤ (n : ℝ) ^ (2 * β) * (n : ℝ) ^ (-4 : ℝ) := by
      gcongr <;> linarith
    have ht1 : (512 / √(2 * Real.log 2 * Rstar)) * (n : ℝ) ^ (-4 : ℝ) ≤
        (n : ℝ) ^ (2 * β) * ((512 / √(2 * Real.log 2 * Rstar)) * (n : ℝ) ^ (-4 : ℝ)) :=
      le_mul_of_one_le_left (by positivity) h1_le_2β
    have ht2 : 512 * √(eta0 / 2) * ((n : ℝ) ^ β * (n : ℝ) ^ (-α - 4)) ≤
        (n : ℝ) ^ (2 * β) * (512 * √(eta0 / 2) * (n : ℝ) ^ (-4 : ℝ)) := by
      nlinarith [Real.sqrt_nonneg (eta0 / 2)]
    have ht3 : d₃ ≤ (n : ℝ) ^ (2 * β) * (65536 * (n : ℝ) ^ (-4 : ℝ)) := hd₃_ub.trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
        (by norm_num)).trans (le_mul_of_one_le_left (by positivity) h1_le_2β))
    have h2 : 2 * ((n : ℝ) ^ α / √(2 * Real.log 2 * Rstar) + (n : ℝ) ^ β * √(eta0 / 2)) *
        (256 * (n : ℝ) ^ (-α - 4)) = (512 / √(2 * Real.log 2 * Rstar)) * (n : ℝ) ^ (-4 : ℝ) +
          512 * √(eta0 / 2) * ((n : ℝ) ^ β * (n : ℝ) ^ (-α - 4)) := by rw [← hpa]; ring
    rw [hC_err]; linarith
  have hCerr_n : C_err * (n : ℝ) ^ (-4 : ℝ) ≤ eta0 / 2 := by
    rw [Real.rpow_neg hn_pos.le 4, ← div_eq_mul_inv,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos 4) (by norm_num)]
    linarith [(div_le_iff₀ hη).mp hn4]
  linarith [mul_le_mul_of_nonneg_left hCerr_n h2β_pos.le]

private lemma fixed_sigma_codebook_step {n M_code K : ℕ} (hM_pos : 0 < M_code)
    {Rstar eta0 α p C_err : ℝ} (hn_pos_nat : 0 < n) (hR : 0 < Rstar) (hη : 0 < eta0)
    (hα : 0 < α) (hp : 2 * α + 5 ≤ p) (hK_ge : (n : ℝ) ^ p ≤ (K : ℝ)) (hnR : 1 ≤ (n : ℝ) * Rstar)
    (hC_err : C_err = 512 / √(2 * Real.log 2 * Rstar) + 512 * √(eta0 / 2) + 65536)
    (hn4 : 2 * C_err / eta0 ≤ (n : ℝ) ^ (4 : ℝ))
    {W : EuclideanSpace ℝ (Fin n)} {SigmaX U : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hAdm : IsAdmissibleWSigma α W SigmaX U lam) {β : ℝ} (hβ : 0 ≤ β) :
    1 - Real.exp (-((M_code : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * Rstar *
        (1 + codewordSuccessNormConst Rstar (eta0 / 2) * (n : ℝ) ^ (4 * (α - β) - 1))))) ≤
      (Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {cbook | (1 / (n : ℝ)) * quadDistortion SigmaX W
            (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook W SigmaX) ≤
          rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + (n : ℝ) ^ (2 * β) * eta0} :=
  fixed_sigma_codebook_mono_of_prob hM_pos hn_pos_nat hR hη hα hp hK_ge hC_err hn4 hAdm hβ
    (codebook_success_norm_prob_ge_raw (M := M_code) hnR hR (half_pos hη)
      (isAdmissibleWSigma_smul_rpow (β := β) hn_pos_nat hAdm))

/-- Codebook-measure flexible polynomial-grid guarantee for `universalCodebookReconstruct` and
arbitrary scaling parameter `β ≥ 0`, with `n₀` independent of `β`, `W`, `SigmaX`, `U`, `lam`. -/
theorem universalScheme_fixed_sigma_poly_pi {Rstar eps0 eta0 α p : ℝ}
    (hR : 0 < Rstar) (hε : 0 < eps0) (hη : 0 < eta0) (hα : 0 < α) (hp : 2 * α + 5 ≤ p) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      let K := Nat.ceil ((n : ℝ) ^ p) + 1
      let M_code := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0))) / (K + 1)
      ∃ hM_pos : 0 < M_code,
        (M_code * (K + 1) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) ∧
        (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) / (8 * (n : ℝ) ^ p) ≤ (M_code : ℝ) ∧
        (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0 / 2)) ≤ (M_code : ℝ) ∧
        ∀ (W : EuclideanSpace ℝ (Fin n)) (SigmaX U : Matrix (Fin n) (Fin n) ℝ)
          (lam : Fin n → ℝ), IsAdmissibleWSigma α W SigmaX U lam → ∀ β : ℝ, 0 ≤ β →
          1 - Real.exp (-((M_code : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * Rstar *
              (1 + codewordSuccessNormConst Rstar (eta0 / 2) * (n : ℝ) ^ (4 * (α - β) - 1))))) ≤
            (Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n))).real
              {cbook | (1 / (n : ℝ)) * quadDistortion SigmaX W
                  (universalCodebookReconstruct n M_code K hM_pos α Rstar cbook W SigmaX) ≤
                rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + (n : ℝ) ^ (2 * β) * eta0} := by
  obtain ⟨n₁, hn₁⟩ := exists_nat_mul_rpow_le_two_rpow (A := 8) (p := p) (half_pos hε) one_pos
  set C_err : ℝ := 512 / √(2 * Real.log 2 * Rstar) + 512 * √(eta0 / 2) + 65536
  obtain ⟨n₂, hn₂⟩ := exists_nat_rpow_ge (A := 2 * C_err / eta0) (q := 4) (by norm_num)
  refine ⟨max 1 (max (Nat.ceil (1 / Rstar) + 1) (max n₁ n₂)), by omega, fun n hn ↦ ?_⟩
  have hn_pos_nat : 0 < n := by omega
  have hnR : 1 ≤ (n : ℝ) * Rstar := (div_le_iff₀ hR).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (1 / Rstar) ≤ n)))
  have hpow_ub : 8 * (n : ℝ) ^ p ≤ (2 : ℝ) ^ ((n : ℝ) * (eps0 / 2)) := by
    simpa [Real.rpow_one, mul_comm (eps0 / 2)] using hn₁ n (by omega)
  obtain ⟨hM_pos, hprod_le, h8np, hhalf⟩ :=
    poly_codebook_size_bounds hn_pos_nat hR hε (by linarith : 0 < p) hpow_ub
  refine ⟨hM_pos, hprod_le, h8np, hhalf, fun W SigmaX U lam hAdm β hβ ↦ ?_⟩
  have hK_ge : (n : ℝ) ^ p ≤ ((Nat.ceil ((n : ℝ) ^ p) + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil ((n : ℝ) ^ p); push_cast; linarith
  exact fixed_sigma_codebook_step hM_pos hn_pos_nat hR hη hα hp hK_ge hnR rfl
    (hn₂ n (by omega)) hAdm hβ

/-- Flexible polynomial-grid Theorem B.1 helper (`universalScheme_fixed_sigma_poly`) returning a
shared-randomness universal quantizer with `K = ⌈n^p⌉ + 1`, `M_code = ⌊2^{n(R_* + ε_0)}⌋ / (K+1)`,
`M = M_code * (K + 1) ≤ 2^{n(R_* + ε_0)}`, and `eps0 / 2` codebook rate exponent uniform over all
`β ≥ 0` (plus the raw `M_code` bound for literal `eps0` specialization). -/
theorem universalScheme_fixed_sigma_poly {Rstar eps0 eta0 α p : ℝ}
    (hR : 0 < Rstar) (hε : 0 < eps0) (hη : 0 < eta0) (hα : 0 < α) (hp : 2 * α + 5 ≤ p) :
    ∃ (n₀ : ℕ) (c : ℝ), 0 < n₀ ∧ 0 < c ∧ ∀ n : ℕ, n₀ ≤ n →
      let K := Nat.ceil ((n : ℝ) ^ p) + 1
      let M_code := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0))) / (K + 1)
      ∃ (hM_pos : 0 < M_code) (C_map : ℝ → Fin M_code → EuclideanSpace ℝ (Fin n))
        (hC_meas : Measurable C_map),
        (M_code * (K + 1) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) ∧
        (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) / (8 * (n : ℝ) ^ p) ≤ (M_code : ℝ) ∧
        (volume.restrict (Set.Icc (0 : ℝ) 1)).map C_map =
          (Measure.pi fun _ : Fin M_code ↦ stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
        let Q := universalScheme n M_code K hM_pos α Rstar C_map hC_meas
        ∀ (W : EuclideanSpace ℝ (Fin n)) (SigmaX U : Matrix (Fin n) (Fin n) ℝ)
          (lam : Fin n → ℝ), IsAdmissibleWSigma α W SigmaX U lam → ∀ β : ℝ, 0 ≤ β →
          1 - Real.exp (-(2 : ℝ) ^ ((n : ℝ) * (eps0 / 2) *
              (1 - c * (n : ℝ) ^ (4 * (α - β) - 1)))) ≤
            (volume.restrict (Set.Icc (0 : ℝ) 1)).real
              {s | (1 / (n : ℝ)) * quadDistortion SigmaX W (Q.reconstruct W SigmaX s) ≤
                rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + (n : ℝ) ^ (2 * β) * eta0} := by
  obtain ⟨n₀, hn₀_pos, hn₀⟩ := universalScheme_fixed_sigma_poly_pi hR hε hη hα hp
  set c : ℝ := (Rstar / (eps0 / 2)) * codewordSuccessNormConst Rstar (eta0 / 2)
  refine ⟨n₀, c, hn₀_pos,
    mul_pos (div_pos hR (half_pos hε)) (codewordSuccessNormConst_pos hR (half_pos hη)),
    fun n hn ↦ ?_⟩
  set K := Nat.ceil ((n : ℝ) ^ p) + 1
  set M_code := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0))) / (K + 1)
  obtain ⟨hM_pos, hprod_le, h8np, hhalf, hpi⟩ := hn₀ n hn
  obtain ⟨C_map, hC_meas, hC_map⟩ := exists_measurable_gaussianCodebookMap n M_code
  refine ⟨hM_pos, C_map, hC_meas, hprod_le, h8np, hC_map, fun W SigmaX U lam hAdm β hβ ↦ ?_⟩
  have hexp_le : (2 : ℝ) ^ ((n : ℝ) * (eps0 / 2) * (1 - c * (n : ℝ) ^ (4 * (α - β) - 1))) ≤
      (M_code : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * Rstar *
        (1 + codewordSuccessNormConst Rstar (eta0 / 2) * (n : ℝ) ^ (4 * (α - β) - 1))) := by
    rw [show (n : ℝ) * (eps0 / 2) * (1 - c * (n : ℝ) ^ (4 * (α - β) - 1)) =
      (n : ℝ) * (Rstar + eps0 / 2) + -(n : ℝ) * Rstar *
        (1 + codewordSuccessNormConst Rstar (eta0 / 2) * (n : ℝ) ^ (4 * (α - β) - 1)) by
      simp only [c]; field_simp [hε.ne']; ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right hhalf (by positivity)
  exact universalScheme_prob_ge_of_pi hM_pos α Rstar C_map hC_meas hC_map
    ((one_sub_exp_neg_le_of_le hexp_le).trans (hpi W SigmaX U lam hAdm β hβ))

/-- Theorem B.1 with literal `eps0` failure exponent when `0 ≤ β < α`.
Here `c` depends on `(eps0, eta0, Rstar, α, α - β)` (and hence only on `(eps0, eta0, Rstar, α)`
when `β = 0`). -/
theorem fixed_sigma_guarantee_of_lt {Rstar eps0 eta0 α β : ℝ}
    (hR : 0 < Rstar) (hε : 0 < eps0) (hη : 0 < eta0) (hα : 0 < α) (hβ₀ : 0 ≤ β) (hβα : β < α) :
    ∃ (n₀ : ℕ) (c : ℝ), 0 < n₀ ∧ 0 < c ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (M : ℕ) (Q : SharedUniversalQuantizer n M),
        0 < M ∧ (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) ∧
        ∀ (W : EuclideanSpace ℝ (Fin n)) (SigmaX U : Matrix (Fin n) (Fin n) ℝ)
          (lam : Fin n → ℝ), IsAdmissibleWSigma α W SigmaX U lam →
          1 - Real.exp (-(2 : ℝ) ^ ((n : ℝ) * eps0 *
              (1 - c * (n : ℝ) ^ (4 * (α - β) - 1)))) ≤
            (volume.restrict (Set.Icc (0 : ℝ) 1)).real
              {s | (1 / (n : ℝ)) * quadDistortion SigmaX W (Q.reconstruct W SigmaX s) ≤
                rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + (n : ℝ) ^ (2 * β) * eta0} := by
  set p : ℝ := 2 * α + 5
  obtain ⟨n₁, hn₁_pos, hn₁⟩ := universalScheme_fixed_sigma_poly_pi hR hε hη hα (le_refl p)
  obtain ⟨n₂, hn₂⟩ :=
    exists_nat_mul_rpow_le_two_rpow (A := 8) (p := p) hε (by linarith : 0 < 4 * (α - β))
  set c : ℝ := 1 + (Rstar / eps0) * codewordSuccessNormConst Rstar (eta0 / 2)
  have hc_pos : 0 < c := by have := codewordSuccessNormConst_pos hR (half_pos hη); positivity
  refine ⟨max n₁ n₂, c, lt_of_lt_of_le hn₁_pos (le_max_left _ _), hc_pos, fun n hn ↦ ?_⟩
  set K := Nat.ceil ((n : ℝ) ^ p) + 1
  set M_code := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0))) / (K + 1)
  obtain ⟨hM_pos, hprod_le, h8np, _, hpi⟩ := hn₁ n (le_trans (le_max_left _ _) hn)
  obtain ⟨C_map, hC_meas, hC_map⟩ := exists_measurable_gaussianCodebookMap n M_code
  refine ⟨M_code * (K + 1), universalScheme n M_code K hM_pos α Rstar C_map hC_meas,
    Nat.mul_pos hM_pos (Nat.succ_pos K), by exact_mod_cast hprod_le, fun W SigmaX U lam hAdm ↦ ?_⟩
  have hn_pos : 0 < (n : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hn₁_pos (le_trans (le_max_left _ _) hn))
  have hexp_le := fixed_sigma_rpow_M_lb c (codewordSuccessNormConst Rstar (eta0 / 2))
    hn_pos hε h8np (hn₂ n (le_trans (le_max_right _ _) hn)) rfl
  exact universalScheme_prob_ge_of_pi hM_pos α Rstar C_map hC_meas hC_map
    ((one_sub_exp_neg_le_of_le hexp_le).trans (hpi W SigmaX U lam hAdm β hβ₀))

/-- Remark after Theorem B.1 (`random_coding_general.tex`, lines 41–43): when `0 < α < 1/4`
(`β = 0`), the distortion bound simplifies to `rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + eta0`
with literal `eps0` exponent and positive rate factor `1 - c * n^{4α - 1} ≥ 1/2`. -/
theorem fixed_sigma_remark_alpha_lt {Rstar eps0 eta0 α : ℝ}
    (hR : 0 < Rstar) (hε : 0 < eps0) (hη : 0 < eta0) (hα₀ : 0 < α) (hα₁ : α < 1 / 4) :
    ∃ (n₀ : ℕ) (c : ℝ), 0 < n₀ ∧ 0 < c ∧ ∀ n : ℕ, n₀ ≤ n →
      1 / 2 ≤ 1 - c * (n : ℝ) ^ (4 * α - 1) ∧
      ∃ (M : ℕ) (Q : SharedUniversalQuantizer n M),
        0 < M ∧ (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) ∧
        ∀ (W : EuclideanSpace ℝ (Fin n)) (SigmaX U : Matrix (Fin n) (Fin n) ℝ)
          (lam : Fin n → ℝ), IsAdmissibleWSigma α W SigmaX U lam →
          1 - Real.exp (-(2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c * (n : ℝ) ^ (4 * α - 1)))) ≤
            (volume.restrict (Set.Icc (0 : ℝ) 1)).real
              {s | (1 / (n : ℝ)) * quadDistortion SigmaX W (Q.reconstruct W SigmaX s) ≤
                rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + eta0} := by
  obtain ⟨n₁, c, hn₁, hc, hmain⟩ := fixed_sigma_guarantee_of_lt hR hε hη hα₀ le_rfl hα₀
  obtain ⟨n₂, hn₂⟩ := exists_nat_rpow_ge (A := 2 * c) (by linarith : 0 < 1 - 4 * α)
  refine ⟨max n₁ n₂, c, lt_of_lt_of_le hn₁ (le_max_left _ _), hc, fun n hn ↦ ?_⟩
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_half : c * (n : ℝ) ^ (4 * α - 1) ≤ 1 / 2 := by
    rw [show 4 * α - 1 = -(1 - 4 * α) by ring]
    exact mul_rpow_sub_one_le_half hn_pos (hn₂ n (le_trans (le_max_right _ _) hn))
  obtain ⟨M, Q, hM, hM_ub, hQ⟩ := hmain n (le_trans (le_max_left _ _) hn)
  exact ⟨by linarith, M, Q, hM, hM_ub,
    fun W SigmaX U lam hAdm ↦ by simpa using hQ W SigmaX U lam hAdm⟩

/-- **Theorem B.1** (`\label{thm:fixed_sigma}`, `random_coding_general.tex`, lines 28–40):
nonasymptotic universal random-coding guarantee with `(n₀, c, Q)` depending only on
`(eps0, eta0, Rstar, α)`, uniform over all admissible `(W, SigmaX, U, lam)` and all `β` with
`β > α - 1/4` (when `α ≥ 1/4`) or `β = 0` (when `α < 1/4`). -/
theorem fixed_sigma_guarantee {Rstar eps0 eta0 α : ℝ}
    (hR : 0 < Rstar) (hε : 0 < eps0) (hη : 0 < eta0) (hα : 0 < α) :
    ∃ (n₀ : ℕ) (c : ℝ), 0 < n₀ ∧ 0 < c ∧ ∀ n : ℕ, n₀ ≤ n →
      ∃ (M : ℕ) (Q : SharedUniversalQuantizer n M),
        0 < M ∧ (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) ∧
        ∀ (W : EuclideanSpace ℝ (Fin n)) (SigmaX U : Matrix (Fin n) (Fin n) ℝ)
          (lam : Fin n → ℝ), IsAdmissibleWSigma α W SigmaX U lam → ∀ β : ℝ,
          (if 1 / 4 ≤ α then α - 1 / 4 < β else β = 0) →
          1 - Real.exp (-(2 : ℝ) ^ ((n : ℝ) * eps0 *
              (1 - c * (n : ℝ) ^ (4 * (α - β) - 1)))) ≤
            (volume.restrict (Set.Icc (0 : ℝ) 1)).real
              {s | (1 / (n : ℝ)) * quadDistortion SigmaX W (Q.reconstruct W SigmaX s) ≤
                rcDistortionVec lam (Uᵀ *ᵥ W.ofLp) Rstar + (n : ℝ) ^ (2 * β) * eta0} := by
  by_cases hα_lt : α < 1 / 4
  · obtain ⟨n₀, c, hn₀, hc, hrem⟩ := fixed_sigma_remark_alpha_lt hR hε hη hα hα_lt
    refine ⟨n₀, c, hn₀, hc, fun n hn ↦ ?_⟩
    obtain ⟨_, M, Q, hM, hM_ub, hQ⟩ := hrem n hn
    refine ⟨M, Q, hM, hM_ub, fun W SigmaX U lam hAdm β hβ ↦ ?_⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hα_lt)] at hβ; subst hβ
    simpa using hQ W SigmaX U lam hAdm
  · have hα_ge : 1 / 4 ≤ α := not_lt.mp hα_lt
    set p : ℝ := 2 * α + 5
    have hp_pos : 0 < p := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set M₀ : ℝ := (3 + p) / (eps0 * Real.log 2) + 1
    have hM₀_pos : 0 < M₀ := by positivity
    set c : ℝ := 1 + (Rstar / eps0) * codewordSuccessNormConst Rstar (eta0 / 2)
    have hc_pos : 0 < c := by have := codewordSuccessNormConst_pos hR (half_pos hη); positivity
    obtain ⟨n₁, hn₁⟩ := exists_nat_mul_rpow_le_two_rpow (A := 8) (p := p) (half_pos hε) one_pos
    set C_err : ℝ := 512 / √(2 * Real.log 2 * Rstar) + 512 * √(eta0 / 2) + 65536
    obtain ⟨n₂, hn₂⟩ := exists_nat_rpow_ge (A := 2 * C_err / eta0) (q := 4) (by norm_num)
    obtain ⟨n₃, _, hsmall_prob⟩ :=
      codebook_success_norm_prob_ge_of_small_norm (p := p) hR (half_pos hη) hM₀_pos hp_pos.le
    refine ⟨max 10 (max (Nat.ceil (1 / Rstar) + 1) (max n₁ (max n₂ n₃))), c, by omega, hc_pos,
      fun n hn ↦ ?_⟩
    have hn_pos_nat : 0 < n := by omega
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    have hnR : 1 ≤ (n : ℝ) * Rstar := (div_le_iff₀ hR).mp
      ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (1 / Rstar) ≤ n)))
    have hpow_ub : 8 * (n : ℝ) ^ p ≤ (2 : ℝ) ^ ((n : ℝ) * (eps0 / 2)) := by
      simpa [Real.rpow_one, mul_comm (eps0 / 2)] using hn₁ n (by omega)
    set K := Nat.ceil ((n : ℝ) ^ p) + 1
    set M_code := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0))) / (K + 1)
    obtain ⟨hM_pos, hprod_le, h8np, _⟩ :=
      poly_codebook_size_bounds hn_pos_nat hR hε hp_pos hpow_ub
    obtain ⟨C_map, hC_meas, hC_map⟩ := exists_measurable_gaussianCodebookMap n M_code
    refine ⟨M_code * (K + 1), universalScheme n M_code K hM_pos α Rstar C_map hC_meas,
      Nat.mul_pos hM_pos (Nat.succ_pos K), by exact_mod_cast hprod_le,
      fun W SigmaX U lam hAdm β hβ ↦ ?_⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hα_ge h] at hβ
    have hβ_nn : 0 ≤ β := by linarith
    have hK_ge : (n : ℝ) ^ p ≤ (K : ℝ) := by
      have := Nat.le_ceil ((n : ℝ) ^ p); dsimp [K]; push_cast; linarith
    set W' := (n : ℝ) ^ (-β) • W
    have hAdm' := isAdmissibleWSigma_smul_rpow (β := β) hn_pos_nat hAdm
    rcases (isAdmissibleWSigma_iff (α - β) W' SigmaX U lam).mp hAdm' with
      ⟨hU, hlam, hsum, hSig, hnorm'⟩
    refine universalScheme_prob_ge_of_pi hM_pos α Rstar C_map hC_meas hC_map
      (fixed_sigma_codebook_mono_of_prob hM_pos hn_pos_nat hR hη hα (le_refl p) hK_ge rfl
        (hn₂ n (by omega)) hAdm hβ_nn ?_)
    by_cases hsmall : ‖Uᵀ *ᵥ W'.ofLp‖ ^ 4 ≤ M₀ * Real.log (n : ℝ)
    · have hexp_le : (2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c * (n : ℝ) ^ (4 * (α - β) - 1))) ≤
          (M_code : ℝ) * (8 * (n : ℝ) ^ p * (2 : ℝ) ^ (-(n : ℝ) * Rstar)) := by
        have h1 : (2 : ℝ) ^ ((n : ℝ) * eps0 * (1 - c * (n : ℝ) ^ (4 * (α - β) - 1))) ≤
            (2 : ℝ) ^ ((n : ℝ) * eps0) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : 0 ≤ (n : ℝ) * eps0 * (c * (n : ℝ) ^ (4 * (α - β) - 1)) := by positivity
          linarith)
        have h2 : (2 : ℝ) ^ ((n : ℝ) * eps0) ≤
            (M_code : ℝ) * (8 * (n : ℝ) ^ p * (2 : ℝ) ^ (-(n : ℝ) * Rstar)) := by
          have hm := mul_le_mul_of_nonneg_right h8np
            (mul_nonneg (by positivity : 0 ≤ 8 * (n : ℝ) ^ p)
              (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(n : ℝ) * Rstar)))
          calc (2 : ℝ) ^ ((n : ℝ) * eps0)
            _ = (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) * (2 : ℝ) ^ (-(n : ℝ) * Rstar) := by
                rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
            _ = (2 : ℝ) ^ ((n : ℝ) * (Rstar + eps0)) / (8 * (n : ℝ) ^ p) *
                  (8 * (n : ℝ) ^ p * (2 : ℝ) ^ (-(n : ℝ) * Rstar)) := by
                rw [← mul_assoc, div_mul_cancel₀ _ (by positivity : 8 * (n : ℝ) ^ p ≠ 0)]
            _ ≤ (M_code : ℝ) * (8 * (n : ℝ) ^ p * (2 : ℝ) ^ (-(n : ℝ) * Rstar)) := hm
        exact h1.trans h2
      exact (one_sub_exp_neg_le_of_le hexp_le).trans
        (hsmall_prob n M_code (by omega) W' hU hlam hsum hSig hsmall)
    · push Not at hsmall
      have h8np2 : 8 * (n : ℝ) ^ p ≤ (2 : ℝ) ^ (eps0 * (n : ℝ) ^ (4 * (α - β))) := by
        have hnorm4 : M₀ * Real.log (n : ℝ) < (n : ℝ) ^ (4 * (α - β)) := by
          have h4 := pow_le_pow_left₀ (norm_nonneg _) hnorm' 4
          have hrp : ((n : ℝ) ^ (α - β)) ^ (4 : ℕ) = (n : ℝ) ^ (4 * (α - β)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num; congr 1; ring
          exact hsmall.trans_le (hrp ▸ h4)
        have hlog2_le_n : Real.log 2 ≤ Real.log (n : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
        have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlog2_le_n
        have hM0_mul : (3 + p) * Real.log (n : ℝ) <
            eps0 * Real.log 2 * (n : ℝ) ^ (4 * (α - β)) := by
          have h1 := mul_lt_mul_of_pos_left hnorm4 (mul_pos hε hlog2_pos)
          have h2 : (3 + p) * Real.log (n : ℝ) ≤
              eps0 * Real.log 2 * (M₀ * Real.log (n : ℝ)) := by
            have hM : (3 + p) / (eps0 * Real.log 2) ≤ M₀ := by simp only [M₀]; linarith
            calc (3 + p) * Real.log (n : ℝ)
                = eps0 * Real.log 2 * ((3 + p) / (eps0 * Real.log 2) * Real.log (n : ℝ)) := by
                  field_simp [hε.ne', hlog2_pos.ne']
              _ ≤ eps0 * Real.log 2 * (M₀ * Real.log (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM hlogn_pos.le)
                    (mul_nonneg hε.le hlog2_pos.le)
          linarith
        have hlog_lhs : Real.log (8 * (n : ℝ) ^ p) = 3 * Real.log 2 + p * Real.log (n : ℝ) := by
          rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hn_pos p).ne',
            show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow, Real.log_rpow hn_pos]
          norm_num
        have hlog_rhs : Real.log ((2 : ℝ) ^ (eps0 * (n : ℝ) ^ (4 * (α - β)))) =
            eps0 * Real.log 2 * (n : ℝ) ^ (4 * (α - β)) := by
          rw [Real.log_rpow (by norm_num)]; ring
        rw [← Real.exp_log (by positivity : 0 < 8 * (n : ℝ) ^ p),
          ← Real.exp_log (by positivity : 0 < (2 : ℝ) ^ (eps0 * (n : ℝ) ^ (4 * (α - β))))]
        refine Real.exp_le_exp.mpr ?_
        rw [hlog_lhs, hlog_rhs]
        have h3 : 3 * Real.log 2 + p * Real.log (n : ℝ) ≤ (3 + p) * Real.log (n : ℝ) := by
          linarith
        exact h3.trans hM0_mul.le
      have hexp_le := fixed_sigma_rpow_M_lb c (codewordSuccessNormConst Rstar (eta0 / 2))
        hn_pos hε h8np h8np2 rfl
      exact (one_sub_exp_neg_le_of_le hexp_le).trans
        (codebook_success_norm_prob_ge_raw (M := M_code) hnR hR (half_pos hη) hAdm')

end Papers.arxiv_2602_05790
