module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Winkle, "Minimal-Norm Extensions of
   Stationary Kernels on Subgroups of Locally Compact Abelian Groups and Gaussian Conditioning",
   arXiv:2608.04853v1, https://arxiv.org/abs/2608.04853v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04853.InterpolationSpaces

import Mathlib.Analysis.Complex.Hadamard

/-!
# Operator Interpolation Between Stationary RKHS and L²

This module proves Corollary `cor:Interpolation` (`prelim.tex` lines 135–140) from Daniel Winkle,
*"Minimal-Norm Extensions of Stationary Kernels on Subgroups of Locally Compact Abelian Groups and
Gaussian Conditioning"* (`arXiv:2608.04853v1`), establishing the interpolation operator bound
`‖T_θ‖ ≤ ‖T_0‖ ^ (1 - θ) * ‖T_1‖ ^ θ` between `\mathcal{N}(H)_\theta` and `\mathcal{N}(G)_\theta`
via Hadamard three-lines interpolation under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2608_04853.interpolatedOperator`: interpolated bounded linear operator
  `InterpolationRKHS hk₁ θ →L[ℝ] InterpolationRKHS hk₂ θ` for `θ ∈ [0, 1]`.
- `Papers.arxiv_2608_04853.interpolation_operator_bound`: operator norm inequality
  `‖T_θ‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ` (`cor:Interpolation`).
- `Papers.arxiv_2608_04853.subgroup_interpolation_operator_bound`: specialization of
  `interpolation_operator_bound` to a subgroup duality pair `sys : SubgroupFourierDuality G H`.

## Source correspondence

- `prelim.tex` lines 135–140: `interpolatedOperator`,
  `interpolation_operator_bound`, `subgroup_interpolation_operator_bound`.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2608_04853

/-! ### 2. Operator Interpolation Between Stationary RKHS and `L²` -/

section OperatorInterpolation

section SinglePairHelpers

universe u v

variable {A : Type u} {Dual : Type v}
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [MeasurableSpace A] [BorelSpace A]
  [CommGroup Dual] [TopologicalSpace Dual] [IsTopologicalGroup Dual]
  [MeasurableSpace Dual] [BorelSpace Dual]
  {pair : A → Dual → Circle} {sys : FourierDualityPair A Dual pair}
  {k : A → A → ℝ} {kHat : Dual → ℝ}

private def kHatSymm (hk : IsStationaryKernel sys k kHat) (ξ : Dual) : ℝ :=
  max 0 ((hk.memLp_one.aestronglyMeasurable.mk kHat ξ +
    hk.memLp_one.aestronglyMeasurable.mk kHat ξ⁻¹) / 2)

private lemma measurable_kHatSymm (hk : IsStationaryKernel sys k kHat) :
    Measurable (kHatSymm hk) :=
  let hm := hk.memLp_one.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  measurable_const.max ((hm.add (hm.comp continuous_inv.measurable)).div_const 2)

private lemma kHatSymm_nonneg (hk : IsStationaryKernel sys k kHat) (ξ : Dual) :
    0 ≤ kHatSymm hk ξ :=
  le_max_left _ _

private lemma kHatSymm_inv (hk : IsStationaryKernel sys k kHat) (ξ : Dual) :
    kHatSymm hk ξ⁻¹ = kHatSymm hk ξ := by
  dsimp only [kHatSymm]
  rw [inv_inv, add_comm]

private lemma kHatSymm_ae_eq (hk : IsStationaryKernel sys k kHat) :
    kHatSymm hk =ᵐ[sys.μDual] kHat := by
  let _ := sys.instInvInvariantDual
  have hmp : MeasurePreserving Inv.inv sys.μDual sys.μDual :=
    Measure.measurePreserving_inv sys.μDual
  have hmk := hk.memLp_one.aestronglyMeasurable.ae_eq_mk
  have hmk_inv := hmk.comp_tendsto hmp.quasiMeasurePreserving.tendsto_ae
  filter_upwards [hmk, hmk_inv, hk.ae_inv, hk.ae_nonneg] with ξ h1 h2 hinv hnn
  rw [Pi.zero_apply] at hnn
  dsimp only [Function.comp_def] at h2
  dsimp only [kHatSymm]
  have havg : (kHat ξ + kHat ξ) / 2 = kHat ξ := by ring
  rw [← h1, ← h2, hinv, havg, max_eq_right hnn]

private def truncSet (hk : IsStationaryKernel sys k kHat) (n : ℕ) : Set Dual :=
  {ξ : Dual | ((n : ℝ) + 1)⁻¹ ≤ kHatSymm hk ξ ∧ kHatSymm hk ξ ≤ (n : ℝ) + 1}

private lemma measurableSet_truncSet (hk : IsStationaryKernel sys k kHat) (n : ℕ) :
    MeasurableSet (truncSet hk n) :=
  (measurableSet_le measurable_const (measurable_kHatSymm hk)).inter
    (measurableSet_le (measurable_kHatSymm hk) measurable_const)

private lemma mem_truncSet_inv (hk : IsStationaryKernel sys k kHat) (n : ℕ) (ξ : Dual) :
    ξ⁻¹ ∈ truncSet hk n ↔ ξ ∈ truncSet hk n := by
  simp only [truncSet, Set.mem_ofPred_eq, kHatSymm_inv]

private lemma monotone_truncSet (hk : IsStationaryKernel sys k kHat) :
    Monotone (truncSet hk) := by
  intro k m hkm ξ hξ
  have hkm' : (k : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkm 1
  exact ⟨(inv_anti₀ (by positivity) hkm').trans hξ.1, hξ.2.trans hkm'⟩

private lemma abs_log_kHatSymm_le (hk : IsStationaryKernel sys k kHat) (n : ℕ) (ξ : Dual)
    (hξ : ξ ∈ truncSet hk n) :
    |Real.log (kHatSymm hk ξ)| ≤ Real.log ((n : ℝ) + 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpos : 0 < kHatSymm hk ξ := (inv_pos.mpr hn1).trans_le hξ.1
  refine abs_le.mpr ⟨?_, Real.log_le_log hpos hξ.2⟩
  rw [← Real.log_inv]
  exact Real.log_le_log (inv_pos.mpr hn1) hξ.1

private lemma exists_mem_truncSet_of_pos {x : ℝ} (hx : 0 < x) :
    ∃ N : ℕ, ∀ n ≥ N, ((n : ℝ) + 1)⁻¹ ≤ x ∧ x ≤ (n : ℝ) + 1 := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hx
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge x
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 : (N₁ : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right ((le_max_left N₁ N₂).trans hn) 1
  have h2 : (N₂ : ℝ) ≤ (n : ℝ) + 1 := by
    have : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₁ N₂).trans hn
    linarith
  rw [one_div] at hN₁
  exact ⟨(inv_anti₀ (by positivity) h1).trans hN₁.le, hN₂.trans h2⟩

private lemma norm_sq_lpRealToComplex_add_I (sys : FourierDualityPair A Dual pair)
    (a b : Lp ℝ 2 sys.μA) :
    ‖sys.lpRealToComplex a + Complex.I • sys.lpRealToComplex b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner _ _),
    ← real_inner_self_eq_norm_sq a, ← real_inner_self_eq_norm_sq b,
    MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
    ← integral_add (MeasureTheory.L2.integrable_inner _ _)
      (MeasureTheory.L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (sys.lpRealToComplex a) (Complex.I • sys.lpRealToComplex b),
    Lp.coeFn_smul Complex.I (sys.lpRealToComplex b),
    sys.lpRealToComplex_ae_eq a, sys.lpRealToComplex_ae_eq b] with x hsum hsm ha hb
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ), hsum, Pi.add_apply, hsm, Pi.smul_apply, ha, hb,
    smul_eq_mul, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, one_mul, zero_add]

private lemma decomp_re_im_lp (sys : FourierDualityPair A Dual pair) (F : Lp ℂ 2 sys.μA) :
    F = sys.lpRealToComplex (Complex.reCLM.compLp F) +
      Complex.I • sys.lpRealToComplex (Complex.imCLM.compLp F) := by
  ext1
  filter_upwards [Lp.coeFn_add (sys.lpRealToComplex (Complex.reCLM.compLp F))
      (Complex.I • sys.lpRealToComplex (Complex.imCLM.compLp F)),
    Lp.coeFn_smul Complex.I (sys.lpRealToComplex (Complex.imCLM.compLp F)),
    sys.lpRealToComplex_ae_eq (Complex.reCLM.compLp F),
    sys.lpRealToComplex_ae_eq (Complex.imCLM.compLp F),
    Complex.reCLM.coeFn_compLp F, Complex.imCLM.coeFn_compLp F]
    with x hsum hsm hreC himC hre him
  rw [hsum, Pi.add_apply, hsm, Pi.smul_apply, hreC, himC, hre, him, smul_eq_mul]
  exact Complex.ext (by simp) (by simp)

end SinglePairHelpers

section MultiplierFamily

private lemma complex_herm_parallelogram (a b : ℂ) :
    ‖(a + b) / 2‖ ^ 2 + ‖(a - b) / (2 * Complex.I)‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  have hI : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
  rw [norm_div, norm_div, hI, Complex.norm_ofNat, div_pow, div_pow, ← add_div,
    Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

private lemma complex_add_I_parallelogram (a b : ℂ) :
    ‖a + Complex.I * b‖ ^ 2 + ‖star a + Complex.I * star b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [RCLike.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, zero_mul, one_mul, zero_add]
  ring

section ExpMul

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private def expMulFun (E : Set X) (c : X → ℂ) (b : X → ℝ) (w : ℂ) (v : Lp ℂ 2 μ) (x : X) : ℂ :=
  E.indicator (fun x ↦ c x * Complex.exp (w * (b x : ℂ)) * (v : X → ℂ) x) x

private lemma memLp_and_norm_expMulFun {E : Set X} (hEm : MeasurableSet E)
    {c : X → ℂ} (hc_meas : Measurable c) {b : X → ℝ} (hb_meas : Measurable b)
    {K : ℝ} (hK : 0 ≤ K) (w : ℂ)
    (hbd : ∀ x ∈ E, ‖c x * Complex.exp (w * (b x : ℂ))‖ ≤ K) (v : Lp ℂ 2 μ) :
    MemLp (expMulFun E c b w v) 2 μ ∧
      ‖(show MemLp (expMulFun E c b w v) 2 μ from
        by
          have hm : AEStronglyMeasurable
              (E.indicator fun x ↦ c x * Complex.exp (w * (b x : ℂ))) μ :=
            ((hc_meas.mul (Complex.continuous_exp.measurable.comp
              (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
                hb_meas)))).indicator hEm).aestronglyMeasurable
          have hv_int : Integrable (fun x ↦ ‖(v : X → ℂ) x‖ ^ 2) μ :=
            (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
          have hfn_meas : AEStronglyMeasurable (expMulFun E c b w v) μ :=
            (hm.mul (Lp.aestronglyMeasurable v)).congr (Filter.Eventually.of_forall fun x ↦ by
              by_cases hx : x ∈ E <;> simp [expMulFun, hx])
          refine (memLp_two_iff_integrable_sq_norm hfn_meas).mpr
            ((hv_int.const_mul (K ^ 2)).mono' (hfn_meas.norm.pow 2)
              (Filter.Eventually.of_forall fun x ↦ ?_))
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases hx : x ∈ E
          · simp only [expMulFun, Set.indicator_of_mem hx]
            rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hbd x hx) 2) (sq_nonneg _)
          · simp only [expMulFun, Set.indicator_of_notMem hx, norm_zero, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            exact mul_nonneg (sq_nonneg K) (sq_nonneg _)).toLp (expMulFun E c b w v)‖ ≤
        K * ‖v‖ := by
  have hm : AEStronglyMeasurable (E.indicator fun x ↦ c x * Complex.exp (w * (b x : ℂ))) μ :=
    ((hc_meas.mul (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        hb_meas)))).indicator hEm).aestronglyMeasurable
  have hv_int : Integrable (fun x ↦ ‖(v : X → ℂ) x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hfn_meas : AEStronglyMeasurable (expMulFun E c b w v) μ :=
    (hm.mul (Lp.aestronglyMeasurable v)).congr (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ E <;> simp [expMulFun, hx])
  have hmem : MemLp (expMulFun E c b w v) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm hfn_meas).mpr
      ((hv_int.const_mul (K ^ 2)).mono' (hfn_meas.norm.pow 2)
        (Filter.Eventually.of_forall fun x ↦ ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ E
    · simp only [expMulFun, Set.indicator_of_mem hx]
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hbd x hx) 2) (sq_nonneg _)
    · simp only [expMulFun, Set.indicator_of_notMem hx, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (sq_nonneg K) (sq_nonneg _)
  refine ⟨hmem, ?_⟩
  have hsq : ‖hmem.toLp (expMulFun E c b w v)‖ ^ 2 ≤ (K * ‖v‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
      ← integral_re (MeasureTheory.L2.integrable_inner _ _),
      ← integral_re (MeasureTheory.L2.integrable_inner _ _), ← integral_const_mul]
    refine integral_mono_ae (MeasureTheory.L2.integrable_inner _ _).re
      ((MeasureTheory.L2.integrable_inner _ _).re.const_mul (K ^ 2)) ?_
    filter_upwards [hmem.coeFn_toLp] with x hx_eq
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ), hx_eq]
    by_cases hx : x ∈ E
    · simp only [expMulFun, Set.indicator_of_mem hx]
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hbd x hx) 2) (sq_nonneg _)
    · simp only [expMulFun, Set.indicator_of_notMem hx, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (sq_nonneg K) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp hsq

private def expMulGenCLM {E : Set X} (hEm : MeasurableSet E)
    {c : X → ℂ} (hc_meas : Measurable c) {b : X → ℝ} (hb_meas : Measurable b)
    {Mc Mb : ℝ} (hMc : 0 ≤ Mc) (hc_bd : ∀ x ∈ E, ‖c x‖ ≤ Mc) (hb_bd : ∀ x ∈ E, |b x| ≤ Mb)
    (w : ℂ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := by
  have hpt (x : X) (hx : x ∈ E) :
      ‖c x * Complex.exp (w * (b x : ℂ))‖ ≤ Mc * Real.exp (|w.re| * Mb) := by
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact mul_le_mul (hc_bd x hx) (Real.exp_le_exp.mpr ((le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb_bd x hx) (abs_nonneg _))))
      (Real.exp_pos _).le hMc
  have hstep (v : Lp ℂ 2 μ) :=
    memLp_and_norm_expMulFun hEm hc_meas hb_meas (mul_nonneg hMc (Real.exp_pos _).le) w hpt v
  refine LinearMap.mkContinuous
    { toFun v := (hstep v).1.toLp (expMulFun E c b w v)
      map_add' u v := by
        ext1
        filter_upwards [(hstep (u + v)).1.coeFn_toLp,
          Lp.coeFn_add ((hstep u).1.toLp _) ((hstep v).1.toLp _),
          (hstep u).1.coeFn_toLp, (hstep v).1.coeFn_toLp, Lp.coeFn_add u v]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hx : x ∈ E
        · simp only [expMulFun, Set.indicator_of_mem hx, h5, Pi.add_apply]
          ring
        · simp [expMulFun, hx]
      map_smul' a v := by
        ext1
        filter_upwards [(hstep (a • v)).1.coeFn_toLp,
          Lp.coeFn_smul a ((hstep v).1.toLp _),
          (hstep v).1.coeFn_toLp, Lp.coeFn_smul a v] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
        by_cases hx : x ∈ E
        · simp only [expMulFun, Set.indicator_of_mem hx, h4, Pi.smul_apply, smul_eq_mul]
          ring
        · simp [expMulFun, hx] }
    (Mc * Real.exp (|w.re| * Mb)) (fun v ↦ (hstep v).2)

private lemma coeFn_expMulGenCLM {E : Set X} (hEm : MeasurableSet E)
    {c : X → ℂ} (hc_meas : Measurable c) {b : X → ℝ} (hb_meas : Measurable b)
    {Mc Mb : ℝ} (hMc : 0 ≤ Mc) (hc_bd : ∀ x ∈ E, ‖c x‖ ≤ Mc) (hb_bd : ∀ x ∈ E, |b x| ≤ Mb)
    (w : ℂ) (v : Lp ℂ 2 μ) :
    (expMulGenCLM hEm hc_meas hb_meas hMc hc_bd hb_bd w v : X → ℂ) =ᵐ[μ] expMulFun E c b w v := by
  dsimp only [expMulGenCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

private lemma norm_expMulGenCLM_apply_le {E : Set X} (hEm : MeasurableSet E)
    {c : X → ℂ} (hc_meas : Measurable c) {b : X → ℝ} (hb_meas : Measurable b)
    {Mc Mb : ℝ} (hMc : 0 ≤ Mc) (hc_bd : ∀ x ∈ E, ‖c x‖ ≤ Mc) (hb_bd : ∀ x ∈ E, |b x| ≤ Mb)
    (w : ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hbd : ∀ x ∈ E, ‖c x * Complex.exp (w * (b x : ℂ))‖ ≤ K) (v : Lp ℂ 2 μ) :
    ‖expMulGenCLM hEm hc_meas hb_meas hMc hc_bd hb_bd w v‖ ≤ K * ‖v‖ := by
  have hstep := memLp_and_norm_expMulFun hEm hc_meas hb_meas hK w hbd v
  have heq : expMulGenCLM hEm hc_meas hb_meas hMc hc_bd hb_bd w v =
      hstep.1.toLp (expMulFun E c b w v) := by
    ext1
    exact (coeFn_expMulGenCLM hEm hc_meas hb_meas hMc hc_bd hb_bd w v).trans
      hstep.1.coeFn_toLp.symm
  rw [heq]
  exact hstep.2

private lemma differentiable_expMulGenCLM {E : Set X} (hEm : MeasurableSet E)
    {c : X → ℂ} (hc_meas : Measurable c) {b : X → ℝ} (hb_meas : Measurable b)
    {Mc Mb : ℝ} (hMc : 0 ≤ Mc) (hMb : 0 ≤ Mb)
    (hc_bd : ∀ x ∈ E, ‖c x‖ ≤ Mc) (hb_bd : ∀ x ∈ E, |b x| ≤ Mb) :
    Differentiable ℂ
      (expMulGenCLM (μ := μ) hEm hc_meas hb_meas hMc hc_bd hb_bd) := fun z ↦ by
  have hcb_meas : Measurable (fun x ↦ c x * (b x : ℂ)) :=
    hc_meas.mul (Complex.continuous_ofReal.measurable.comp hb_meas)
  have hcb_bd : ∀ x ∈ E, ‖c x * (b x : ℂ)‖ ≤ Mc * Mb := fun x hx ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hc_bd x hx) (hb_bd x hx) (abs_nonneg _) hMc
  let M := expMulGenCLM (μ := μ) hEm hc_meas hb_meas hMc hc_bd hb_bd
  let M' := expMulGenCLM (μ := μ) hEm hcb_meas hb_meas (mul_nonneg hMc hMb) hcb_bd hb_bd
  refine HasDerivAt.differentiableAt (f' := M' z)
    (hasDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_))
  let C : ℝ := Mc * Real.exp (|z.re| * Mb) * Mb ^ 2
  have hC1 : 0 < C + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr (show 0 < Mb + 1 by linarith)),
    Metric.ball_mem_nhds (0 : ℂ) (div_pos hε hC1)] with w hw1 hw2
  rw [Metric.mem_ball, dist_zero_right] at hw1 hw2
  have hwMb : ‖w‖ * Mb ≤ 1 := by
    have := (mul_le_mul_of_nonneg_right hw1.le (show 0 ≤ Mb + 1 by linarith)).trans_eq
      (inv_mul_cancel₀ (by linarith))
    nlinarith [norm_nonneg w]
  have hop : ‖M (z + w) - M z - w • M' z‖ ≤ C * ‖w‖ ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    let rem (x : X) : ℂ := c x * Complex.exp (z * (b x : ℂ)) *
      (Complex.exp (w * (b x : ℂ)) - 1 - w * (b x : ℂ))
    have hrem_bd : ∀ x ∈ E, ‖rem x * Complex.exp ((0 : ℂ) * (b x : ℂ))‖ ≤ C * ‖w‖ ^ 2 := by
      intro x hx
      rw [zero_mul, Complex.exp_zero, mul_one]
      have hwb : ‖w * (b x : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hb_bd x hx) (norm_nonneg w)).trans hwMb
      have hexp := Complex.norm_exp_sub_one_sub_id_le hwb
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow] at hexp
      have hcz : ‖c x * Complex.exp (z * (b x : ℂ))‖ ≤ Mc * Real.exp (|z.re| * Mb) := by
        rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        exact mul_le_mul (hc_bd x hx) (Real.exp_le_exp.mpr ((le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb_bd x hx) (abs_nonneg _))))
          (Real.exp_pos _).le hMc
      dsimp only [rem, C]
      rw [norm_mul]
      calc ‖c x * Complex.exp (z * (b x : ℂ))‖ *
            ‖Complex.exp (w * (b x : ℂ)) - 1 - w * (b x : ℂ)‖
          ≤ (Mc * Real.exp (|z.re| * Mb)) * (‖w‖ ^ 2 * |b x| ^ 2) :=
            mul_le_mul hcz hexp (norm_nonneg _) (by positivity)
        _ ≤ (Mc * Real.exp (|z.re| * Mb)) * (‖w‖ ^ 2 * Mb ^ 2) := by
            gcongr
            exact hb_bd x hx
        _ = Mc * Real.exp (|z.re| * Mb) * Mb ^ 2 * ‖w‖ ^ 2 := by ring
    have hrem_meas : Measurable rem :=
      (hc_meas.mul (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hb_meas)))).mul
        (((Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hb_meas))).sub
            measurable_const).sub
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hb_meas)))
    have hstep := memLp_and_norm_expMulFun hEm hrem_meas hb_meas (by positivity) 0 hrem_bd v
    have hae : ((M (z + w) - M z - w • M' z) v : X → ℂ) =ᵐ[μ]
        expMulFun E rem b 0 v := by
      filter_upwards [Lp.coeFn_sub (M (z + w) v - M z v) (w • M' z v),
        Lp.coeFn_sub (M (z + w) v) (M z v), Lp.coeFn_smul w (M' z v),
        coeFn_expMulGenCLM hEm hc_meas hb_meas hMc hc_bd hb_bd (z + w) v,
        coeFn_expMulGenCLM hEm hc_meas hb_meas hMc hc_bd hb_bd z v,
        coeFn_expMulGenCLM hEm hcb_meas hb_meas (mul_nonneg hMc hMb) hcb_bd hb_bd z v]
        with x h1 h2 h3 h4 h5 h6
      simp only [sub_apply, smul_apply]
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, h6]
      by_cases hx : x ∈ E
      · simp only [expMulFun, Set.indicator_of_mem hx, rem, smul_eq_mul, add_mul,
          Complex.exp_add, zero_mul, Complex.exp_zero, mul_one]
        ring
      · simp [expMulFun, hx]
    have heq : (M (z + w) - M z - w • M' z) v = hstep.1.toLp (expMulFun E rem b 0 v) := by
      ext1
      exact hae.trans hstep.1.coeFn_toLp.symm
    rw [heq]
    exact hstep.2
  have h2 : (C + 1) * ‖w‖ ≤ ε :=
    (mul_le_mul_of_nonneg_left hw2.le hC1.le).trans_eq (mul_div_cancel₀ _ hC1.ne')
  exact hop.trans (by nlinarith [norm_nonneg w])

end ExpMul

end MultiplierFamily

section MainTheorem

universe u₁ v₁ u₂ v₂

variable
  {A₁ : Type u₁} {Dual₁ : Type v₁}
  [AddCommGroup A₁] [TopologicalSpace A₁] [IsTopologicalAddGroup A₁]
  [MeasurableSpace A₁] [BorelSpace A₁]
  [CommGroup Dual₁] [TopologicalSpace Dual₁] [IsTopologicalGroup Dual₁]
  [MeasurableSpace Dual₁] [BorelSpace Dual₁]
  {pair₁ : A₁ → Dual₁ → Circle} {sys₁ : FourierDualityPair A₁ Dual₁ pair₁}
  {k₁ : A₁ → A₁ → ℝ} {kHat₁ : Dual₁ → ℝ} {hk₁ : IsStationaryKernel sys₁ k₁ kHat₁}
  {A₂ : Type u₂} {Dual₂ : Type v₂}
  [AddCommGroup A₂] [TopologicalSpace A₂] [IsTopologicalAddGroup A₂]
  [MeasurableSpace A₂] [BorelSpace A₂]
  [CommGroup Dual₂] [TopologicalSpace Dual₂] [IsTopologicalGroup Dual₂]
  [MeasurableSpace Dual₂] [BorelSpace Dual₂]
  {pair₂ : A₂ → Dual₂ → Circle} {sys₂ : FourierDualityPair A₂ Dual₂ pair₂}
  {k₂ : A₂ → A₂ → ℝ} {kHat₂ : Dual₂ → ℝ} {hk₂ : IsStationaryKernel sys₂ k₂ kHat₂}

private lemma vanish_ae_of_compat
    (T₀ : StationaryRKHS hk₁ →L[ℝ] StationaryRKHS hk₂)
    (T₁ : Lp ℝ 2 sys₁.μA →L[ℝ] Lp ℝ 2 sys₂.μA)
    (hcompat : ∀ g : StationaryRKHS hk₁, (T₀ g).toLp = T₁ g.toLp)
    (u : Lp ℝ 2 sys₁.μA)
    (hu : ∀ᵐ ξ ∂sys₁.μDual, kHat₁ ξ = 0 → (sys₁.plancherelReal u : Dual₁ → ℂ) ξ = 0) :
    ∀ᵐ ξ ∂sys₂.μDual, kHat₂ ξ = 0 → (sys₂.plancherelReal (T₁ u) : Dual₂ → ℂ) ξ = 0 := by
  let _ := sys₁.instInvInvariantDual
  have hmp₁ : MeasurePreserving Inv.inv sys₁.μDual sys₁.μDual :=
    Measure.measurePreserving_inv sys₁.μDual
  let φ : Lp ℂ 2 sys₁.μDual := sys₁.plancherelReal u
  let φn (n : ℕ) : Dual₁ → ℂ := (truncSet hk₁ n).indicator (φ : Dual₁ → ℂ)
  have hφn_mem (n : ℕ) : MemLp (φn n) 2 sys₁.μDual :=
    MemLp.indicator (measurableSet_truncSet hk₁ n).nullMeasurableSet (Lp.memLp φ)
  have hφn_inv (n : ℕ) :
      (fun ξ ↦ ((hφn_mem n).toLp (φn n) : Dual₁ → ℂ) ξ⁻¹) =ᵐ[sys₁.μDual]
        fun ξ ↦ star (((hφn_mem n).toLp (φn n) : Dual₁ → ℂ) ξ) := by
    have hcoe_inv :=
      (hφn_mem n).coeFn_toLp.comp_tendsto hmp₁.quasiMeasurePreserving.tendsto_ae
    filter_upwards [hcoe_inv, (hφn_mem n).coeFn_toLp, sys₁.plancherelReal_inv_ae_eq_star u]
      with ξ h1 h2 hsym
    dsimp only [Function.comp_def] at h1
    rw [h1, h2]
    by_cases hξ : ξ ∈ truncSet hk₁ n
    · have hξi : ξ⁻¹ ∈ truncSet hk₁ n := (mem_truncSet_inv hk₁ n ξ).mpr hξ
      simp only [φn, Set.indicator_of_mem hξ, Set.indicator_of_mem hξi, φ, hsym]
    · have hξi : ξ⁻¹ ∉ truncSet hk₁ n := mt (mem_truncSet_inv hk₁ n ξ).mp hξ
      simp [φn, hξ, hξi]
  let un (n : ℕ) : Lp ℝ 2 sys₁.μA :=
    Classical.choose (sys₁.exists_plancherelReal_eq_of_inv_ae_eq_star
      ((hφn_mem n).toLp (φn n)) (hφn_inv n))
  have hun (n : ℕ) : sys₁.plancherelReal (un n) = (hφn_mem n).toLp (φn n) :=
    Classical.choose_spec (sys₁.exists_plancherelReal_eq_of_inv_ae_eq_star
      ((hφn_mem n).toLp (φn n)) (hφn_inv n))
  have hgn_van (n : ℕ) :
      ∀ᵐ ξ ∂sys₁.μDual, kHat₁ ξ = 0 → (sys₁.plancherelReal (un n) : Dual₁ → ℂ) ξ = 0 := by
    filter_upwards [(hφn_mem n).coeFn_toLp, kHatSymm_ae_eq hk₁] with ξ hcoe hsym hk0
    rw [hun n, hcoe]
    have hnot : ξ ∉ truncSet hk₁ n := by
      intro hmem
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      linarith [hmem.1, hsym.trans hk0]
    exact Set.indicator_of_notMem hnot _
  have hgn_div (n : ℕ) :
      Integrable (fun ξ ↦ ‖(sys₁.plancherelReal (un n) : Dual₁ → ℂ) ξ‖ ^ 2 / kHat₁ ξ)
        sys₁.μDual := by
    have hφ_int : Integrable (fun ξ ↦ ‖(φ : Dual₁ → ℂ) ξ‖ ^ 2) sys₁.μDual :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable φ)).mp (Lp.memLp φ)
    have hm : AEStronglyMeasurable
        (fun ξ ↦ ‖(sys₁.plancherelReal (un n) : Dual₁ → ℂ) ξ‖ ^ 2 / kHat₁ ξ) sys₁.μDual :=
      ((measurable_fst.div measurable_snd).comp_aemeasurable
        (((Lp.aestronglyMeasurable _).norm.pow 2).aemeasurable.prodMk
          hk₁.memLp_one.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    refine (hφ_int.const_mul ((n : ℝ) + 1)).mono' hm ?_
    filter_upwards [(hφn_mem n).coeFn_toLp, kHatSymm_ae_eq hk₁, hk₁.ae_nonneg]
      with ξ hcoe hsym hnn
    rw [Pi.zero_apply] at hnn
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hnn), hun n, hcoe]
    by_cases hξ : ξ ∈ truncSet hk₁ n
    · simp only [φn, Set.indicator_of_mem hξ]
      have hk_ge : ((n : ℝ) + 1)⁻¹ ≤ kHat₁ ξ := hsym ▸ hξ.1
      have hk_pos : 0 < kHat₁ ξ := (inv_pos.mpr (by positivity)).trans_le hk_ge
      rw [div_le_iff₀ hk_pos]
      have h1 : 1 ≤ ((n : ℝ) + 1) * kHat₁ ξ := by
        have := mul_le_mul_of_nonneg_left hk_ge (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
        rwa [mul_inv_cancel₀ (by positivity)] at this
      nlinarith [sq_nonneg ‖(φ : Dual₁ → ℂ) ξ‖]
    · simp only [φn, Set.indicator_of_notMem hξ, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div]
      exact mul_nonneg (by positivity) (sq_nonneg _)
  let gn (n : ℕ) : StationaryRKHS hk₁ := ⟨⟨un n, hgn_van n, hgn_div n⟩⟩
  have hun_tend : Filter.Tendsto un Filter.atTop (𝓝 u) := by
    rw [Metric.tendsto_nhds]
    have hsq_tend : Filter.Tendsto (fun n ↦ ‖un n - u‖ ^ 2) Filter.atTop (𝓝 0) := by
      have h_eq (n : ℕ) : ‖un n - u‖ ^ 2 = ∫ ξ, ‖φn n ξ - (φ : Dual₁ → ℂ) ξ‖ ^ 2 ∂sys₁.μDual := by
        rw [← sys₁.plancherelReal.norm_map (un n - u), map_sub, hun n,
          norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
          ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hφn_mem n).toLp (φn n)) φ,
          (hφn_mem n).coeFn_toLp] with ξ hsub hcoe
        rw [← norm_sq_eq_re_inner (𝕜 := ℂ), hsub, Pi.sub_apply, hcoe]
      simp_rw [h_eq]
      have hφ_int : Integrable (fun ξ ↦ ‖(φ : Dual₁ → ℂ) ξ‖ ^ 2) sys₁.μDual :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable φ)).mp (Lp.memLp φ)
      have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
        (F := fun n ξ ↦ ‖φn n ξ - (φ : Dual₁ → ℂ) ξ‖ ^ 2)
        (f := fun _ ↦ (0 : ℝ))
        (fun ξ ↦ ‖(φ : Dual₁ → ℂ) ξ‖ ^ 2)
        (fun n ↦ (((hφn_mem n).aestronglyMeasurable.sub
          (Lp.aestronglyMeasurable φ)).norm.pow 2))
        hφ_int
        (fun n ↦ Filter.Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases hξ : ξ ∈ truncSet hk₁ n <;> simp [φn, hξ])
        (by
          filter_upwards [hu, kHatSymm_ae_eq hk₁, hk₁.ae_nonneg] with ξ hvan hsym hnn
          rw [Pi.zero_apply] at hnn
          by_cases hk0 : kHat₁ ξ = 0
          · have hv : (φ : Dual₁ → ℂ) ξ = 0 := hvan hk0
            have h0 : (fun n ↦ ‖φn n ξ - (φ : Dual₁ → ℂ) ξ‖ ^ 2) = fun _ ↦ 0 := funext fun n ↦ by
              by_cases hξ : ξ ∈ truncSet hk₁ n <;> simp [φn, hξ, hv]
            rw [h0]
            exact tendsto_const_nhds
          · have hpos : 0 < kHatSymm hk₁ ξ := by
              rw [hsym]
              exact lt_of_le_of_ne hnn (Ne.symm hk0)
            obtain ⟨N, hN⟩ := exists_mem_truncSet_of_pos hpos
            refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
            have hmem : ξ ∈ truncSet hk₁ n := hN n hn
            simp [φn, Set.indicator_of_mem hmem])
      rwa [integral_zero] at hdom
    intro ε hε
    filter_upwards [hsq_tend (Metric.ball_mem_nhds 0 (sq_pos_of_pos hε))] with n hn
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)] at hn
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hn
  have hT₁_tend : Filter.Tendsto (fun n ↦ sys₂.plancherelReal (T₁ (un n))) Filter.atTop
      (𝓝 (sys₂.plancherelReal (T₁ u))) :=
    ((sys₂.plancherelReal.continuous.comp T₁.continuous).tendsto u).comp hun_tend
  obtain ⟨ns, -, hns_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hT₁_tend).exists_seq_tendsto_ae
  have hae_n : ∀ᵐ ξ ∂sys₂.μDual, ∀ k : ℕ,
      kHat₂ ξ = 0 → (sys₂.plancherelReal (T₁ (un (ns k))) : Dual₂ → ℂ) ξ = 0 :=
    ae_all_iff.mpr fun k ↦ by
      have h1 : T₁ (un (ns k)) = (T₀ (gn (ns k))).toLp := by
        rw [hcompat (gn (ns k))]
        congr 1
        rw [StationaryRKHS.toLp_def]
      rw [h1, StationaryRKHS.toLp_def]
      exact (T₀ (gn (ns k))).toSpectral.vanish_ae
  filter_upwards [hns_ae, hae_n] with ξ hlim hv hk0
  have h0 : (fun k ↦ (sys₂.plancherelReal (T₁ (un (ns k))) : Dual₂ → ℂ) ξ) = fun _ ↦ 0 :=
    funext fun k ↦ hv k hk0
  rw [h0] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private def complexifyLpCLM (T₁ : Lp ℝ 2 sys₁.μA →L[ℝ] Lp ℝ 2 sys₂.μA) :
    Lp ℂ 2 sys₁.μA →L[ℂ] Lp ℂ 2 sys₂.μA :=
  LinearMap.mkContinuous
    { toFun F := sys₂.lpRealToComplex (T₁ (Complex.reCLM.compLp F)) +
          Complex.I • sys₂.lpRealToComplex (T₁ (Complex.imCLM.compLp F))
      map_add' F G := by
        have hre : Complex.reCLM.compLp (F + G) =
            Complex.reCLM.compLp F + Complex.reCLM.compLp G := by
          ext1
          filter_upwards [Complex.reCLM.coeFn_compLp (F + G),
            Lp.coeFn_add (Complex.reCLM.compLp F) (Complex.reCLM.compLp G),
            Complex.reCLM.coeFn_compLp F, Complex.reCLM.coeFn_compLp G,
            Lp.coeFn_add F G] with x h1 h2 h3 h4 h5
          rw [h1, h5, Pi.add_apply, map_add, h2, Pi.add_apply, h3, h4]
        have him : Complex.imCLM.compLp (F + G) =
            Complex.imCLM.compLp F + Complex.imCLM.compLp G := by
          ext1
          filter_upwards [Complex.imCLM.coeFn_compLp (F + G),
            Lp.coeFn_add (Complex.imCLM.compLp F) (Complex.imCLM.compLp G),
            Complex.imCLM.coeFn_compLp F, Complex.imCLM.coeFn_compLp G,
            Lp.coeFn_add F G] with x h1 h2 h3 h4 h5
          rw [h1, h5, Pi.add_apply, map_add, h2, Pi.add_apply, h3, h4]
        rw [hre, him, map_add, map_add, map_add, map_add, smul_add]
        abel
      map_smul' c F := by
        have hre : Complex.reCLM.compLp (c • F) =
            c.re • Complex.reCLM.compLp F - c.im • Complex.imCLM.compLp F := by
          ext1
          filter_upwards [Complex.reCLM.coeFn_compLp (c • F),
            Lp.coeFn_sub (c.re • Complex.reCLM.compLp F) (c.im • Complex.imCLM.compLp F),
            Lp.coeFn_smul c.re (Complex.reCLM.compLp F),
            Lp.coeFn_smul c.im (Complex.imCLM.compLp F),
            Complex.reCLM.coeFn_compLp F, Complex.imCLM.coeFn_compLp F,
            Lp.coeFn_smul c F] with x h1 h2 h3 h4 h5 h6 h7
          rw [h1, h7, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, h4, Pi.smul_apply,
            Pi.smul_apply, h5, h6]
          exact Complex.mul_re c _
        have him : Complex.imCLM.compLp (c • F) =
            c.re • Complex.imCLM.compLp F + c.im • Complex.reCLM.compLp F := by
          ext1
          filter_upwards [Complex.imCLM.coeFn_compLp (c • F),
            Lp.coeFn_add (c.re • Complex.imCLM.compLp F) (c.im • Complex.reCLM.compLp F),
            Lp.coeFn_smul c.re (Complex.imCLM.compLp F),
            Lp.coeFn_smul c.im (Complex.reCLM.compLp F),
            Complex.imCLM.coeFn_compLp F, Complex.reCLM.coeFn_compLp F,
            Lp.coeFn_smul c F] with x h1 h2 h3 h4 h5 h6 h7
          rw [h1, h7, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3, h4, Pi.smul_apply,
            Pi.smul_apply, h5, h6]
          exact Complex.mul_im c _
        rw [RingHom.id_apply, hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
          map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        set A := sys₂.lpRealToComplex (T₁ (Complex.reCLM.compLp F))
        set B := sys₂.lpRealToComplex (T₁ (Complex.imCLM.compLp F))
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
        have hrA : c.re • A = (c.re : ℂ) • A := by rw [← algebraMap_smul ℂ]; rfl
        have hiA : c.im • A = (c.im : ℂ) • A := by rw [← algebraMap_smul ℂ]; rfl
        have hrB : c.re • B = (c.re : ℂ) • B := by rw [← algebraMap_smul ℂ]; rfl
        have hiB : c.im • B = (c.im : ℂ) • B := by rw [← algebraMap_smul ℂ]; rfl
        rw [hrA, hiA, hrB, hiB]
        conv_rhs => rw [hc]
        rw [add_smul, smul_add, smul_add, mul_smul, smul_add, smul_smul Complex.I Complex.I B,
          Complex.I_mul_I, neg_one_smul, smul_add, smul_neg, smul_comm Complex.I (c.im : ℂ) A,
          smul_comm Complex.I (c.re : ℂ) B]
        abel }
    ‖T₁‖
    (fun F ↦ by
      have hsq : ‖sys₂.lpRealToComplex (T₁ (Complex.reCLM.compLp F)) +
            Complex.I • sys₂.lpRealToComplex (T₁ (Complex.imCLM.compLp F))‖ ^ 2 ≤
          (‖T₁‖ * ‖F‖) ^ 2 := by
        have hF_norm : ‖F‖ ^ 2 =
            ‖Complex.reCLM.compLp F‖ ^ 2 + ‖Complex.imCLM.compLp F‖ ^ 2 := by
          conv_lhs => rw [decomp_re_im_lp sys₁ F]
          exact norm_sq_lpRealToComplex_add_I sys₁ _ _
        rw [norm_sq_lpRealToComplex_add_I sys₂, mul_pow, hF_norm, mul_add]
        have h1 : ‖T₁ (Complex.reCLM.compLp F)‖ ^ 2 ≤
            ‖T₁‖ ^ 2 * ‖Complex.reCLM.compLp F‖ ^ 2 := by
          simpa only [mul_pow] using
            pow_le_pow_left₀ (norm_nonneg _) (T₁.le_opNorm _) 2
        have h2 : ‖T₁ (Complex.imCLM.compLp F)‖ ^ 2 ≤
            ‖T₁‖ ^ 2 * ‖Complex.imCLM.compLp F‖ ^ 2 := by
          simpa only [mul_pow] using
            pow_le_pow_left₀ (norm_nonneg _) (T₁.le_opNorm _) 2
        exact add_le_add h1 h2
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq)

private lemma complexifyLpCLM_lpRealToComplex (T₁ : Lp ℝ 2 sys₁.μA →L[ℝ] Lp ℝ 2 sys₂.μA)
    (u : Lp ℝ 2 sys₁.μA) :
    complexifyLpCLM T₁ (sys₁.lpRealToComplex u) = sys₂.lpRealToComplex (T₁ u) := by
  have hre : Complex.reCLM.compLp (sys₁.lpRealToComplex u) = u := by
    ext1
    filter_upwards [Complex.reCLM.coeFn_compLp (sys₁.lpRealToComplex u),
      sys₁.lpRealToComplex_ae_eq u] with x h1 h2
    rw [h1, h2]
    exact Complex.ofReal_re _
  have him : Complex.imCLM.compLp (sys₁.lpRealToComplex u) = 0 := by
    ext1
    filter_upwards [Complex.imCLM.coeFn_compLp (sys₁.lpRealToComplex u),
      sys₁.lpRealToComplex_ae_eq u, Lp.coeFn_zero ℝ 2 sys₁.μA] with x h1 h2 h3
    rw [h1, h2, h3, Pi.zero_apply]
    exact Complex.ofReal_im (u x)
  change sys₂.lpRealToComplex (T₁ (Complex.reCLM.compLp (sys₁.lpRealToComplex u))) +
      Complex.I • sys₂.lpRealToComplex (T₁ (Complex.imCLM.compLp (sys₁.lpRealToComplex u))) = _
  rw [hre, him, map_zero, map_zero, smul_zero, add_zero]

private def plancherelConjCLM (T₁ : Lp ℝ 2 sys₁.μA →L[ℝ] Lp ℝ 2 sys₂.μA) :
    Lp ℂ 2 sys₁.μDual →L[ℂ] Lp ℂ 2 sys₂.μDual :=
  sys₂.plancherel.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((complexifyLpCLM T₁).comp
      sys₁.plancherel.symm.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma norm_plancherelConjCLM_apply_le (T₁ : Lp ℝ 2 sys₁.μA →L[ℝ] Lp ℝ 2 sys₂.μA)
    (φ : Lp ℂ 2 sys₁.μDual) :
    ‖plancherelConjCLM T₁ φ‖ ≤ ‖T₁‖ * ‖φ‖ := by
  change ‖sys₂.plancherel (complexifyLpCLM T₁ (sys₁.plancherel.symm φ))‖ ≤ ‖T₁‖ * ‖φ‖
  rw [sys₂.plancherel.norm_map]
  have hle := (complexifyLpCLM T₁).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (norm_nonneg T₁) _) (sys₁.plancherel.symm φ)
  rwa [sys₁.plancherel.symm.norm_map] at hle

private lemma plancherelConjCLM_plancherelReal (T₁ : Lp ℝ 2 sys₁.μA →L[ℝ] Lp ℝ 2 sys₂.μA)
    (u : Lp ℝ 2 sys₁.μA) :
    plancherelConjCLM T₁ (sys₁.plancherelReal u) = sys₂.plancherelReal (T₁ u) := by
  change sys₂.plancherel (complexifyLpCLM T₁ (sys₁.plancherel.symm (sys₁.plancherelReal u))) =
    sys₂.plancherelReal (T₁ u)
  rw [sys₁.plancherelReal_def, sys₁.plancherel.symm_apply_apply,
    complexifyLpCLM_lpRealToComplex, ← sys₂.plancherelReal_def]

private lemma rkhs_complex_bound
    (T₀ : StationaryRKHS hk₁ →L[ℝ] StationaryRKHS hk₂)
    (T₁ : Lp ℝ 2 sys₁.μA →L[ℝ] Lp ℝ 2 sys₂.μA)
    (hcompat : ∀ g : StationaryRKHS hk₁, (T₀ g).toLp = T₁ g.toLp)
    (φ₀ : Lp ℂ 2 sys₁.μDual)
    (hvan₀ : ∀ᵐ ξ₁ ∂sys₁.μDual, kHat₁ ξ₁ = 0 → (φ₀ : Dual₁ → ℂ) ξ₁ = 0)
    (hint₀ : Integrable (fun ξ₁ ↦ ‖(φ₀ : Dual₁ → ℂ) ξ₁‖ ^ 2 / kHat₁ ξ₁) sys₁.μDual) :
    Integrable (fun ξ₂ ↦ ‖(plancherelConjCLM T₁ φ₀ : Dual₂ → ℂ) ξ₂‖ ^ 2 / kHat₂ ξ₂)
      sys₂.μDual ∧
    ∫ ξ₂, ‖(plancherelConjCLM T₁ φ₀ : Dual₂ → ℂ) ξ₂‖ ^ 2 / kHat₂ ξ₂ ∂sys₂.μDual ≤
      ‖T₀‖ ^ 2 * ∫ ξ₁, ‖(φ₀ : Dual₁ → ℂ) ξ₁‖ ^ 2 / kHat₁ ξ₁ ∂sys₁.μDual := by
  let _ := sys₁.instInvInvariantDual
  let _ := sys₂.instInvInvariantDual
  have hmp₁ : MeasurePreserving Inv.inv sys₁.μDual sys₁.μDual :=
    Measure.measurePreserving_inv sys₁.μDual
  have hmp₂ : MeasurePreserving Inv.inv sys₂.μDual sys₂.μDual :=
    Measure.measurePreserving_inv sys₂.μDual
  let φ_inv : Lp ℂ 2 sys₁.μDual :=
    Complex.conjCLE.toContinuousLinearMap.compLp (Lp.compMeasurePreserving Inv.inv hmp₁ φ₀)
  have hφ_inv_ae : (φ_inv : Dual₁ → ℂ) =ᵐ[sys₁.μDual] fun ξ ↦ star ((φ₀ : Dual₁ → ℂ) ξ⁻¹) := by
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp
        (Lp.compMeasurePreserving Inv.inv hmp₁ φ₀),
      Lp.coeFn_compMeasurePreserving φ₀ hmp₁] with ξ h1 h2
    dsimp only [Function.comp_def] at h2
    rw [h1, h2]
    rfl
  let φ_re : Lp ℂ 2 sys₁.μDual := ((1 / 2 : ℂ)) • (φ₀ + φ_inv)
  let φ_im : Lp ℂ 2 sys₁.μDual := ((1 / (2 * Complex.I) : ℂ)) • (φ₀ - φ_inv)
  have hφ_decomp : φ_re + Complex.I • φ_im = φ₀ := by
    dsimp only [φ_re, φ_im]
    rw [smul_smul, smul_add, smul_sub]
    have hc1 : (1 / 2 : ℂ) + Complex.I * (1 / (2 * Complex.I)) = 1 := by
      field_simp [Complex.I_ne_zero]
      ring
    have hc2 : (1 / 2 : ℂ) - Complex.I * (1 / (2 * Complex.I)) = 0 := by
      field_simp [Complex.I_ne_zero]
      ring
    rw [← add_sub_assoc, add_right_comm, ← add_smul, hc1, one_smul, sub_eq_add_neg,
      add_assoc, ← neg_smul, ← add_smul, ← sub_eq_add_neg, hc2, zero_smul, add_zero]
  have hφ_re_ae : (φ_re : Dual₁ → ℂ) =ᵐ[sys₁.μDual]
      fun ξ ↦ ((φ₀ : Dual₁ → ℂ) ξ + star ((φ₀ : Dual₁ → ℂ) ξ⁻¹)) / 2 := by
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℂ) (φ₀ + φ_inv), Lp.coeFn_add φ₀ φ_inv,
      hφ_inv_ae] with ξ h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, smul_eq_mul]
    ring
  have hφ_im_ae : (φ_im : Dual₁ → ℂ) =ᵐ[sys₁.μDual]
      fun ξ ↦ ((φ₀ : Dual₁ → ℂ) ξ - star ((φ₀ : Dual₁ → ℂ) ξ⁻¹)) / (2 * Complex.I) := by
    filter_upwards [Lp.coeFn_smul (1 / (2 * Complex.I) : ℂ) (φ₀ - φ_inv),
      Lp.coeFn_sub φ₀ φ_inv, hφ_inv_ae] with ξ h1 h2 h3
    rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, smul_eq_mul]
    ring
  have hφ_re_sym : (fun ξ ↦ (φ_re : Dual₁ → ℂ) ξ⁻¹) =ᵐ[sys₁.μDual]
      fun ξ ↦ star ((φ_re : Dual₁ → ℂ) ξ) := by
    filter_upwards [hφ_re_ae.comp_tendsto hmp₁.quasiMeasurePreserving.tendsto_ae,
      hφ_re_ae] with ξ h1 h2
    dsimp only [Function.comp_def] at h1
    rw [h1, h2, inv_inv, RCLike.star_def, map_div₀, map_add, Complex.conj_ofNat,
      ← RCLike.star_def, star_star, add_comm]
  have hφ_im_sym : (fun ξ ↦ (φ_im : Dual₁ → ℂ) ξ⁻¹) =ᵐ[sys₁.μDual]
      fun ξ ↦ star ((φ_im : Dual₁ → ℂ) ξ) := by
    filter_upwards [hφ_im_ae.comp_tendsto hmp₁.quasiMeasurePreserving.tendsto_ae,
      hφ_im_ae] with ξ h1 h2
    dsimp only [Function.comp_def] at h1
    rw [h1, h2, inv_inv, RCLike.star_def, map_div₀, map_sub, map_mul, Complex.conj_ofNat,
      Complex.conj_I, ← RCLike.star_def, star_star, mul_neg, div_neg, ← neg_div, neg_sub]
  have hint₀_inv : Integrable
      (fun ξ₁ ↦ ‖(φ₀ : Dual₁ → ℂ) ξ₁⁻¹‖ ^ 2 / kHat₁ ξ₁⁻¹) sys₁.μDual :=
    (hmp₁.integrable_comp hint₀.1).mpr hint₀
  have hdom₁ : Integrable
      (fun ξ₁ ↦ (‖(φ₀ : Dual₁ → ℂ) ξ₁‖ ^ 2 / kHat₁ ξ₁ +
        ‖(φ₀ : Dual₁ → ℂ) ξ₁⁻¹‖ ^ 2 / kHat₁ ξ₁⁻¹) / 2) sys₁.μDual :=
    (hint₀.add hint₀_inv).div_const 2
  have hsum_ae₁ : ∀ᵐ ξ₁ ∂sys₁.μDual,
      ‖(φ_re : Dual₁ → ℂ) ξ₁‖ ^ 2 / kHat₁ ξ₁ + ‖(φ_im : Dual₁ → ℂ) ξ₁‖ ^ 2 / kHat₁ ξ₁ =
        (‖(φ₀ : Dual₁ → ℂ) ξ₁‖ ^ 2 / kHat₁ ξ₁ +
          ‖(φ₀ : Dual₁ → ℂ) ξ₁⁻¹‖ ^ 2 / kHat₁ ξ₁⁻¹) / 2 := by
    filter_upwards [hφ_re_ae, hφ_im_ae, hk₁.ae_inv] with ξ hre him hkinv
    have hpar := complex_herm_parallelogram ((φ₀ : Dual₁ → ℂ) ξ) (star ((φ₀ : Dual₁ → ℂ) ξ⁻¹))
    rw [norm_star] at hpar
    rw [hre, him, ← add_div, hpar, hkinv, ← add_div, div_right_comm]
  have hm_div₁ (ψ : Lp ℂ 2 sys₁.μDual) : AEStronglyMeasurable
      (fun ξ₁ ↦ ‖(ψ : Dual₁ → ℂ) ξ₁‖ ^ 2 / kHat₁ ξ₁) sys₁.μDual :=
    ((measurable_fst.div measurable_snd).comp_aemeasurable
      (((Lp.aestronglyMeasurable ψ).norm.pow 2).aemeasurable.prodMk
        hk₁.memLp_one.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  have hint_re : Integrable (fun ξ₁ ↦ ‖(φ_re : Dual₁ → ℂ) ξ₁‖ ^ 2 / kHat₁ ξ₁) sys₁.μDual := by
    refine hdom₁.mono' (hm_div₁ φ_re) ?_
    filter_upwards [hsum_ae₁, hk₁.ae_nonneg] with ξ hsum hnn
    rw [Pi.zero_apply] at hnn
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hnn), ← hsum]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hnn)
  have hint_im : Integrable (fun ξ₁ ↦ ‖(φ_im : Dual₁ → ℂ) ξ₁‖ ^ 2 / kHat₁ ξ₁) sys₁.μDual := by
    refine hdom₁.mono' (hm_div₁ φ_im) ?_
    filter_upwards [hsum_ae₁, hk₁.ae_nonneg] with ξ hsum hnn
    rw [Pi.zero_apply] at hnn
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hnn), ← hsum]
    exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) hnn)
  obtain ⟨u, hu⟩ := sys₁.exists_plancherelReal_eq_of_inv_ae_eq_star φ_re hφ_re_sym
  obtain ⟨v, hv⟩ := sys₁.exists_plancherelReal_eq_of_inv_ae_eq_star φ_im hφ_im_sym
  have hvan_inv := hmp₁.quasiMeasurePreserving.tendsto_ae.eventually hvan₀
  have hu_van : ∀ᵐ ξ₁ ∂sys₁.μDual, kHat₁ ξ₁ = 0 →
      (sys₁.plancherelReal u : Dual₁ → ℂ) ξ₁ = 0 := by
    filter_upwards [hφ_re_ae, hvan₀, hvan_inv, hk₁.ae_inv] with ξ hre hv₀ hv_inv hkinv hk0
    rw [hu, hre, hv₀ hk0, hv_inv (hkinv.trans hk0), star_zero, add_zero, zero_div]
  have hv_van : ∀ᵐ ξ₁ ∂sys₁.μDual, kHat₁ ξ₁ = 0 →
      (sys₁.plancherelReal v : Dual₁ → ℂ) ξ₁ = 0 := by
    filter_upwards [hφ_im_ae, hvan₀, hvan_inv, hk₁.ae_inv] with ξ him hv₀ hv_inv hkinv hk0
    rw [hv, him, hv₀ hk0, hv_inv (hkinv.trans hk0), star_zero, sub_zero, zero_div]
  let u₀ : StationaryRKHS hk₁ := ⟨⟨u, hu_van, by rwa [hu]⟩⟩
  let v₀ : StationaryRKHS hk₁ := ⟨⟨v, hv_van, by rwa [hv]⟩⟩
  have hnorm_sum₁ : ‖u₀‖ ^ 2 + ‖v₀‖ ^ 2 =
      ∫ ξ₁, ‖(φ₀ : Dual₁ → ℂ) ξ₁‖ ^ 2 / kHat₁ ξ₁ ∂sys₁.μDual := by
    rw [StationaryRKHS.norm_sq_eq_integral, StationaryRKHS.norm_sq_eq_integral]
    have hu_hat : (u₀.toSpectral.fHat : Dual₁ → ℂ) = φ_re := by
      rw [SpectralRKHS.fHat_def, hu]
    have hv_hat : (v₀.toSpectral.fHat : Dual₁ → ℂ) = φ_im := by
      rw [SpectralRKHS.fHat_def, hv]
    rw [StationaryRKHS.fHat_def, StationaryRKHS.fHat_def, hu_hat, hv_hat,
      ← integral_add hint_re hint_im, integral_congr_ae hsum_ae₁, integral_div,
      integral_add hint₀ hint₀_inv,
      integral_inv_eq_self (fun ξ₁ ↦ ‖(φ₀ : Dual₁ → ℂ) ξ₁‖ ^ 2 / kHat₁ ξ₁) sys₁.μDual]
    ring
  have hU_eq : plancherelConjCLM T₁ φ₀ =
      sys₂.plancherelReal (T₀ u₀).toLp + Complex.I • sys₂.plancherelReal (T₀ v₀).toLp := by
    have hu_eq : u₀.toLp = u := by rw [StationaryRKHS.toLp_def]
    have hv_eq : v₀.toLp = v := by rw [StationaryRKHS.toLp_def]
    conv_lhs => rw [← hφ_decomp]
    rw [map_add, ← hu, ← hv, map_smul, plancherelConjCLM_plancherelReal,
      plancherelConjCLM_plancherelReal, ← hu_eq, ← hv_eq, hcompat u₀, hcompat v₀]
  let ψu := sys₂.plancherelReal (T₀ u₀).toLp
  let ψv := sys₂.plancherelReal (T₀ v₀).toLp
  have hψu_int : Integrable (fun ξ₂ ↦ ‖(ψu : Dual₂ → ℂ) ξ₂‖ ^ 2 / kHat₂ ξ₂) sys₂.μDual := by
    simpa only [ψu, StationaryRKHS.toLp_def] using (T₀ u₀).toSpectral.integrable_div
  have hψv_int : Integrable (fun ξ₂ ↦ ‖(ψv : Dual₂ → ℂ) ξ₂‖ ^ 2 / kHat₂ ξ₂) sys₂.μDual := by
    simpa only [ψv, StationaryRKHS.toLp_def] using (T₀ v₀).toSpectral.integrable_div
  let w₂ := plancherelConjCLM T₁ φ₀
  have hw₂_ae : (w₂ : Dual₂ → ℂ) =ᵐ[sys₂.μDual]
      fun ξ₂ ↦ (ψu : Dual₂ → ℂ) ξ₂ + Complex.I * (ψv : Dual₂ → ℂ) ξ₂ := by
    rw [show w₂ = ψu + Complex.I • ψv from hU_eq]
    filter_upwards [Lp.coeFn_add ψu (Complex.I • ψv), Lp.coeFn_smul Complex.I ψv]
      with ξ h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
  have hw₂_inv_ae := hw₂_ae.comp_tendsto hmp₂.quasiMeasurePreserving.tendsto_ae
  have hpar₂ : ∀ᵐ ξ₂ ∂sys₂.μDual,
      ‖(w₂ : Dual₂ → ℂ) ξ₂‖ ^ 2 / kHat₂ ξ₂ + ‖(w₂ : Dual₂ → ℂ) ξ₂⁻¹‖ ^ 2 / kHat₂ ξ₂⁻¹ =
        2 * (‖(ψu : Dual₂ → ℂ) ξ₂‖ ^ 2 / kHat₂ ξ₂ +
          ‖(ψv : Dual₂ → ℂ) ξ₂‖ ^ 2 / kHat₂ ξ₂) := by
    filter_upwards [hw₂_ae, hw₂_inv_ae, sys₂.plancherelReal_inv_ae_eq_star (T₀ u₀).toLp,
      sys₂.plancherelReal_inv_ae_eq_star (T₀ v₀).toLp, hk₂.ae_inv]
      with ξ hw hwi hu_s hv_s hkinv
    dsimp only [Function.comp_def] at hwi
    rw [hw, hwi, hu_s, hv_s, hkinv, ← add_div, complex_add_I_parallelogram, ← add_div,
      mul_div_assoc]
  have hw₂_int : Integrable (fun ξ₂ ↦ ‖(w₂ : Dual₂ → ℂ) ξ₂‖ ^ 2 / kHat₂ ξ₂) sys₂.μDual := by
    have hm : AEStronglyMeasurable
        (fun ξ₂ ↦ ‖(w₂ : Dual₂ → ℂ) ξ₂‖ ^ 2 / kHat₂ ξ₂) sys₂.μDual :=
      ((measurable_fst.div measurable_snd).comp_aemeasurable
        (((Lp.aestronglyMeasurable w₂).norm.pow 2).aemeasurable.prodMk
          hk₂.memLp_one.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    refine ((hψu_int.add hψv_int).const_mul 2).mono' hm ?_
    filter_upwards [hpar₂, hk₂.ae_nonneg,
      hmp₂.quasiMeasurePreserving.tendsto_ae.eventually hk₂.ae_nonneg]
      with ξ hpar hnn hnni
    rw [Pi.zero_apply] at hnn hnni
    rw [Pi.add_apply, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hnn), ← hpar]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hnni)
  refine ⟨hw₂_int, ?_⟩
  have hw₂_int_inv :
      Integrable (fun ξ₂ ↦ ‖(w₂ : Dual₂ → ℂ) ξ₂⁻¹‖ ^ 2 / kHat₂ ξ₂⁻¹) sys₂.μDual :=
    (hmp₂.integrable_comp hw₂_int.1).mpr hw₂_int
  have h2_int :
      2 * ∫ ξ₂, ‖(w₂ : Dual₂ → ℂ) ξ₂‖ ^ 2 / kHat₂ ξ₂ ∂sys₂.μDual =
        2 * (‖T₀ u₀‖ ^ 2 + ‖T₀ v₀‖ ^ 2) := by
    have hlhs : 2 * ∫ ξ₂, ‖(w₂ : Dual₂ → ℂ) ξ₂‖ ^ 2 / kHat₂ ξ₂ ∂sys₂.μDual =
        ∫ ξ₂, (‖(w₂ : Dual₂ → ℂ) ξ₂‖ ^ 2 / kHat₂ ξ₂ +
          ‖(w₂ : Dual₂ → ℂ) ξ₂⁻¹‖ ^ 2 / kHat₂ ξ₂⁻¹) ∂sys₂.μDual := by
      rw [integral_add hw₂_int hw₂_int_inv,
        integral_inv_eq_self (fun ξ₂ ↦ ‖(w₂ : Dual₂ → ℂ) ξ₂‖ ^ 2 / kHat₂ ξ₂) sys₂.μDual, two_mul]
    rw [hlhs, integral_congr_ae hpar₂, integral_const_mul, integral_add hψu_int hψv_int,
      StationaryRKHS.norm_sq_eq_integral, StationaryRKHS.norm_sq_eq_integral]
    congr 2 <;>
    · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ₂ ↦ ?_)
      rw [StationaryRKHS.fHat_def, SpectralRKHS.fHat_def, ← StationaryRKHS.toLp_def]
  have hle_op : ‖T₀ u₀‖ ^ 2 + ‖T₀ v₀‖ ^ 2 ≤ ‖T₀‖ ^ 2 * (‖u₀‖ ^ 2 + ‖v₀‖ ^ 2) := by
    rw [mul_add]
    exact add_le_add
      (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T₀.le_opNorm u₀) 2)
      (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T₀.le_opNorm v₀) 2)
  dsimp only [w₂] at h2_int
  rw [hnorm_sum₁] at hle_op
  linarith [h2_int, hle_op]

private lemma interp_integrable_and_bound_of_lt_one
    (T₀ : StationaryRKHS hk₁ →L[ℝ] StationaryRKHS hk₂)
    (T₁ : Lp ℝ 2 sys₁.μA →L[ℝ] Lp ℝ 2 sys₂.μA)
    (hcompat : ∀ g : StationaryRKHS hk₁, (T₀ g).toLp = T₁ g.toLp)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (f : InterpolationRKHS hk₁ θ) :
    Integrable
      (fun ξ₂ ↦ ‖(sys₂.plancherelReal (T₁ f.toLp) : Dual₂ → ℂ) ξ₂‖ ^ 2 / |kHat₂ ξ₂| ^ (1 - θ))
      sys₂.μDual ∧
    ∫ ξ₂, ‖(sys₂.plancherelReal (T₁ f.toLp) : Dual₂ → ℂ) ξ₂‖ ^ 2 / |kHat₂ ξ₂| ^ (1 - θ)
        ∂sys₂.μDual ≤
      (‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ * ‖f‖) ^ 2 := by
  let ψ₁ : Lp ℂ 2 sys₁.μDual := f.toWeightedLp
  have hψ₁_norm : ‖ψ₁‖ = ‖f‖ := (InterpolationRKHS.norm_eq_toWeightedLp f).symm
  let U := plancherelConjCLM T₁
  let w₂ : Lp ℂ 2 sys₂.μDual := sys₂.plancherelReal (T₁ f.toLp)
  have hw₂_van : ∀ᵐ ξ₂ ∂sys₂.μDual, kHat₂ ξ₂ = 0 → (w₂ : Dual₂ → ℂ) ξ₂ = 0 :=
    vanish_ae_of_compat T₀ T₁ hcompat f.toLp (f.vanish_ae hθ1.ne)
  let b₁ (ξ₁ : Dual₁) : ℝ := Real.log (kHatSymm hk₁ ξ₁)
  let b₂ (ξ₂ : Dual₂) : ℝ := Real.log (kHatSymm hk₂ ξ₂)
  have hb₁_meas : Measurable b₁ := Real.measurable_log.comp (measurable_kHatSymm hk₁)
  have hb₂_meas : Measurable b₂ := Real.measurable_log.comp (measurable_kHatSymm hk₂)
  let c₁ : Dual₁ → ℂ := fun _ ↦ 1
  let c₂ : Dual₂ → ℂ := fun _ ↦ 1
  have hstep_mn (m n : ℕ) :
      let B₁ := Real.log ((n : ℝ) + 1)
      let B₂ := Real.log ((m : ℝ) + 1)
      have hB₁ : 0 ≤ B₁ := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hB₂ : 0 ≤ B₂ := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
      let M₁ := expMulGenCLM (μ := sys₁.μDual) (measurableSet_truncSet hk₁ n) measurable_const
        hb₁_meas zero_le_one (fun _ _ ↦ norm_one.le) (abs_log_kHatSymm_le hk₁ n)
      let M₂ := expMulGenCLM (μ := sys₂.μDual) (measurableSet_truncSet hk₂ m) measurable_const
        hb₂_meas zero_le_one (fun _ _ ↦ norm_one.le) (abs_log_kHatSymm_le hk₂ m)
      ‖M₂ (((θ : ℂ) - 1) / 2) (U (M₁ ((1 - (θ : ℂ)) / 2) ψ₁))‖ ≤
        ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ * ‖ψ₁‖ := by
    intro B₁ B₂ hB₁ hB₂ M₁ M₂
    let F (z : ℂ) : Lp ℂ 2 sys₂.μDual := M₂ ((z - 1) / 2) (U (M₁ ((1 - z) / 2) ψ₁))
    have hM₁_diff : Differentiable ℂ M₁ :=
      differentiable_expMulGenCLM (measurableSet_truncSet hk₁ n) measurable_const hb₁_meas
        zero_le_one hB₁ (fun _ _ ↦ norm_one.le) (abs_log_kHatSymm_le hk₁ n)
    have hM₂_diff : Differentiable ℂ M₂ :=
      differentiable_expMulGenCLM (measurableSet_truncSet hk₂ m) measurable_const hb₂_meas
        zero_le_one hB₂ (fun _ _ ↦ norm_one.le) (abs_log_kHatSymm_le hk₂ m)
    have hF_diff : Differentiable ℂ F := by
      have h1 : Differentiable ℂ (fun z : ℂ ↦ M₁ ((1 - z) / 2) ψ₁) :=
        (hM₁_diff.comp (by fun_prop)).clm_apply (differentiable_const ψ₁)
      exact (hM₂_diff.comp (by fun_prop)).clm_apply (U.differentiable.comp h1)
    have hBdd : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
      refine ⟨Real.exp B₂ * (‖T₁‖ * (Real.exp B₁ * ‖ψ₁‖)), ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hz_re : 0 ≤ z.re ∧ z.re ≤ 1 := hz
      have hbd₁ : ∀ ξ₁ ∈ truncSet hk₁ n,
          ‖c₁ ξ₁ * Complex.exp (((1 - z) / 2) * (b₁ ξ₁ : ℂ))‖ ≤ Real.exp B₁ := by
        intro ξ₁ hξ₁
        rw [one_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        have hre : ((1 - z) / 2).re = (1 - z.re) / 2 := by simp [sub_div]
        rw [hre]
        refine Real.exp_le_exp.mpr ?_
        calc (1 - z.re) / 2 * b₁ ξ₁ ≤ (1 - z.re) / 2 * |b₁ ξ₁| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
          _ ≤ 1 * B₁ := mul_le_mul (by linarith) (abs_log_kHatSymm_le hk₁ n ξ₁ hξ₁)
              (abs_nonneg _) zero_le_one
          _ = B₁ := one_mul _
      have hbd₂ : ∀ ξ₂ ∈ truncSet hk₂ m,
          ‖c₂ ξ₂ * Complex.exp (((z - 1) / 2) * (b₂ ξ₂ : ℂ))‖ ≤ Real.exp B₂ := by
        intro ξ₂ hξ₂
        rw [one_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        have hre : ((z - 1) / 2).re = (z.re - 1) / 2 := by simp [sub_div]
        rw [hre]
        refine Real.exp_le_exp.mpr ?_
        calc (z.re - 1) / 2 * b₂ ξ₂ = (1 - z.re) / 2 * (-b₂ ξ₂) := by ring
          _ ≤ (1 - z.re) / 2 * |b₂ ξ₂| :=
              mul_le_mul_of_nonneg_left (neg_le_abs _) (by linarith)
          _ ≤ 1 * B₂ := mul_le_mul (by linarith) (abs_log_kHatSymm_le hk₂ m ξ₂ hξ₂)
              (abs_nonneg _) zero_le_one
          _ = B₂ := one_mul _
      have h1 := norm_expMulGenCLM_apply_le (measurableSet_truncSet hk₁ n) measurable_const
        hb₁_meas zero_le_one (fun _ _ ↦ norm_one.le) (abs_log_kHatSymm_le hk₁ n)
        ((1 - z) / 2) (Real.exp_pos _).le hbd₁ ψ₁
      have h2 := (norm_plancherelConjCLM_apply_le T₁ (M₁ ((1 - z) / 2) ψ₁)).trans
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg T₁))
      exact (norm_expMulGenCLM_apply_le (measurableSet_truncSet hk₂ m) measurable_const
        hb₂_meas zero_le_one (fun _ _ ↦ norm_one.le) (abs_log_kHatSymm_le hk₂ m)
        ((z - 1) / 2) (Real.exp_pos _).le hbd₂ _).trans
        (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    have h_edge₁ : ∀ z ∈ Complex.re ⁻¹' {1}, ‖F z‖ ≤ ‖T₁‖ * ‖ψ₁‖ := by
      intro z hz
      have hz1 : z.re = 1 := hz
      have hbd₁ : ∀ ξ₁ ∈ truncSet hk₁ n,
          ‖c₁ ξ₁ * Complex.exp (((1 - z) / 2) * (b₁ ξ₁ : ℂ))‖ ≤ 1 := by
        intro ξ₁ _
        have hre : ((1 - z) / 2).re = 0 := by simp [sub_div, hz1]
        rw [one_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, hre, zero_mul, Real.exp_zero]
      have hbd₂ : ∀ ξ₂ ∈ truncSet hk₂ m,
          ‖c₂ ξ₂ * Complex.exp (((z - 1) / 2) * (b₂ ξ₂ : ℂ))‖ ≤ 1 := by
        intro ξ₂ _
        have hre : ((z - 1) / 2).re = 0 := by simp [sub_div, hz1]
        rw [one_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, hre, zero_mul, Real.exp_zero]
      have h1 := norm_expMulGenCLM_apply_le (measurableSet_truncSet hk₁ n) measurable_const
        hb₁_meas zero_le_one (fun _ _ ↦ norm_one.le) (abs_log_kHatSymm_le hk₁ n)
        ((1 - z) / 2) zero_le_one hbd₁ ψ₁
      rw [one_mul] at h1
      have h2 := (norm_plancherelConjCLM_apply_le T₁ (M₁ ((1 - z) / 2) ψ₁)).trans
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg T₁))
      have h3 := norm_expMulGenCLM_apply_le (measurableSet_truncSet hk₂ m) measurable_const
        hb₂_meas zero_le_one (fun _ _ ↦ norm_one.le) (abs_log_kHatSymm_le hk₂ m)
        ((z - 1) / 2) zero_le_one hbd₂ (U (M₁ ((1 - z) / 2) ψ₁))
      rw [one_mul] at h3
      exact h3.trans h2
    have h_edge₀ : ∀ z ∈ Complex.re ⁻¹' {0}, ‖F z‖ ≤ ‖T₀‖ * ‖ψ₁‖ := by
      intro z hz
      have hz0 : z.re = 0 := hz
      let φ₀ := M₁ ((1 - z) / 2) ψ₁
      have hφ₀_coe := coeFn_expMulGenCLM (measurableSet_truncSet hk₁ n) measurable_const
        hb₁_meas zero_le_one (fun _ _ ↦ norm_one.le) (abs_log_kHatSymm_le hk₁ n)
        ((1 - z) / 2) ψ₁
      have hφ₀_van : ∀ᵐ ξ₁ ∂sys₁.μDual, kHat₁ ξ₁ = 0 → (φ₀ : Dual₁ → ℂ) ξ₁ = 0 := by
        filter_upwards [hφ₀_coe, kHatSymm_ae_eq hk₁] with ξ₁ hcoe hsym hk0
        rw [hcoe]
        have hnot : ξ₁ ∉ truncSet hk₁ n := by
          intro hmem
          have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
          linarith [hmem.1, hsym.trans hk0]
        simp [expMulFun, hnot]
      have hψ₁_int : Integrable (fun ξ₁ ↦ ‖(ψ₁ : Dual₁ → ℂ) ξ₁‖ ^ 2) sys₁.μDual :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ₁)).mp (Lp.memLp ψ₁)
      have hφ₀_le : ∀ᵐ ξ₁ ∂sys₁.μDual,
          ‖(φ₀ : Dual₁ → ℂ) ξ₁‖ ^ 2 / kHat₁ ξ₁ ≤ ‖(ψ₁ : Dual₁ → ℂ) ξ₁‖ ^ 2 := by
        filter_upwards [hφ₀_coe, kHatSymm_ae_eq hk₁] with ξ₁ hcoe hsym
        rw [hcoe]
        by_cases hξ₁ : ξ₁ ∈ truncSet hk₁ n
        · have hpos : 0 < kHatSymm hk₁ ξ₁ := (inv_pos.mpr (by positivity)).trans_le hξ₁.1
          have hre : ((1 - z) / 2).re = 1 / 2 := by simp [sub_div, hz0]
          simp only [expMulFun, Set.indicator_of_mem hξ₁, one_mul, norm_mul,
            Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero, hre, mul_pow, ← Real.exp_nat_mul]
          have hexp : Real.exp ((2 : ℕ) * (1 / 2 * b₁ ξ₁)) = kHatSymm hk₁ ξ₁ := by
            have h2 : (2 : ℝ) * (1 / 2 * b₁ ξ₁) = Real.log (kHatSymm hk₁ ξ₁) := by
              dsimp only [b₁]; ring
            rw [Nat.cast_ofNat, h2, Real.exp_log hpos]
          rw [hexp, hsym, mul_div_cancel_left₀ _ (hsym ▸ hpos.ne')]
        · simp [expMulFun, hξ₁]
      have hφ₀_int : Integrable (fun ξ₁ ↦ ‖(φ₀ : Dual₁ → ℂ) ξ₁‖ ^ 2 / kHat₁ ξ₁) sys₁.μDual := by
        have hm : AEStronglyMeasurable
            (fun ξ₁ ↦ ‖(φ₀ : Dual₁ → ℂ) ξ₁‖ ^ 2 / kHat₁ ξ₁) sys₁.μDual :=
          ((measurable_fst.div measurable_snd).comp_aemeasurable
            (((Lp.aestronglyMeasurable φ₀).norm.pow 2).aemeasurable.prodMk
              hk₁.memLp_one.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
        refine hψ₁_int.mono' hm ?_
        filter_upwards [hφ₀_le, hk₁.ae_nonneg] with ξ₁ hle hnn
        rw [Pi.zero_apply] at hnn
        rwa [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hnn)]
      obtain ⟨hU_int, hU_bd⟩ := rkhs_complex_bound T₀ T₁ hcompat φ₀ hφ₀_van hφ₀_int
      have hF_sq : ‖F z‖ ^ 2 ≤ (‖T₀‖ * ‖ψ₁‖) ^ 2 := by
        have hF_coe := coeFn_expMulGenCLM (measurableSet_truncSet hk₂ m) measurable_const
          hb₂_meas zero_le_one (fun _ _ ↦ norm_one.le) (abs_log_kHatSymm_le hk₂ m)
          ((z - 1) / 2) (U φ₀)
        have h1 : ‖F z‖ ^ 2 ≤ ∫ ξ₂, ‖(U φ₀ : Dual₂ → ℂ) ξ₂‖ ^ 2 / kHat₂ ξ₂ ∂sys₂.μDual := by
          rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
            ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
          refine integral_mono_ae (MeasureTheory.L2.integrable_inner _ _).re hU_int ?_
          filter_upwards [hF_coe, kHatSymm_ae_eq hk₂, hk₂.ae_nonneg] with ξ₂ hcoe hsym hnn
          rw [Pi.zero_apply] at hnn
          rw [← norm_sq_eq_re_inner (𝕜 := ℂ), hcoe]
          by_cases hξ₂ : ξ₂ ∈ truncSet hk₂ m
          · have hpos : 0 < kHatSymm hk₂ ξ₂ := (inv_pos.mpr (by positivity)).trans_le hξ₂.1
            have hre : ((z - 1) / 2).re = -1 / 2 := by simp [sub_div, hz0]; norm_num
            simp only [expMulFun, Set.indicator_of_mem hξ₂, one_mul, norm_mul,
              Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              mul_zero, sub_zero, hre, mul_pow, ← Real.exp_nat_mul]
            have hexp : Real.exp ((2 : ℕ) * (-1 / 2 * b₂ ξ₂)) = (kHatSymm hk₂ ξ₂)⁻¹ := by
              have h2 : (2 : ℝ) * (-1 / 2 * b₂ ξ₂) = -Real.log (kHatSymm hk₂ ξ₂) := by
                dsimp only [b₂]; ring
              rw [Nat.cast_ofNat, h2, Real.exp_neg, Real.exp_log hpos]
            rw [hexp, hsym, inv_mul_eq_div]
          · simp only [expMulFun, Set.indicator_of_notMem hξ₂, norm_zero, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            exact div_nonneg (sq_nonneg _) hnn
        have h2 : ∫ ξ₁, ‖(φ₀ : Dual₁ → ℂ) ξ₁‖ ^ 2 / kHat₁ ξ₁ ∂sys₁.μDual ≤ ‖ψ₁‖ ^ 2 := by
          have hψ_sq : ‖ψ₁‖ ^ 2 = ∫ ξ₁, ‖(ψ₁ : Dual₁ → ℂ) ξ₁‖ ^ 2 ∂sys₁.μDual := by
            rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
              ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
            exact integral_congr_ae (Filter.Eventually.of_forall fun ξ₁ ↦
              (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm)
          rw [hψ_sq]
          exact integral_mono_ae hφ₀_int hψ₁_int hφ₀_le
        rw [mul_pow]
        exact h1.trans (hU_bd.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)))
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hF_sq
    have hz_mem : (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 :=
      ⟨by simpa using hθ0, by simpa using hθ1.le⟩
    have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F hz_mem
      hF_diff.diffContOnCl hBdd h_edge₀ h_edge₁
    simp only [Complex.ofReal_re] at hhad
    by_cases hψ0 : ‖ψ₁‖ = 0
    · have hψz : ψ₁ = 0 := norm_eq_zero.mp hψ0
      simp only [hψz, map_zero, norm_zero, mul_zero, le_refl]
    · have hψpos : 0 < ‖ψ₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hψ0)
      calc ‖F θ‖ ≤ (‖T₀‖ * ‖ψ₁‖) ^ (1 - θ) * (‖T₁‖ * ‖ψ₁‖) ^ θ := hhad
        _ = ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ * (‖ψ₁‖ ^ (1 - θ) * ‖ψ₁‖ ^ θ) := by
            rw [Real.mul_rpow (norm_nonneg _) hψpos.le,
              Real.mul_rpow (norm_nonneg _) hψpos.le]
            ring
        _ = ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ * ‖ψ₁‖ := by
            rw [← Real.rpow_add hψpos, sub_add_cancel, Real.rpow_one]
  have hm_bound (m : ℕ) :
      let M₂ := expMulGenCLM (μ := sys₂.μDual) (measurableSet_truncSet hk₂ m) measurable_const
        hb₂_meas zero_le_one (fun _ _ ↦ norm_one.le) (abs_log_kHatSymm_le hk₂ m)
      ‖M₂ (((θ : ℂ) - 1) / 2) w₂‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ * ‖ψ₁‖ := by
    intro M₂
    let seq (n : ℕ) : Lp ℂ 2 sys₁.μDual :=
      expMulGenCLM (μ := sys₁.μDual) (measurableSet_truncSet hk₁ n) measurable_const
        hb₁_meas zero_le_one (fun _ _ ↦ norm_one.le) (abs_log_kHatSymm_le hk₁ n)
        ((1 - (θ : ℂ)) / 2) ψ₁
    have hseq_tend : Filter.Tendsto seq Filter.atTop (𝓝 (sys₁.plancherelReal f.toLp)) := by
      rw [Metric.tendsto_nhds]
      have hsq_tend : Filter.Tendsto (fun n ↦ ‖seq n - sys₁.plancherelReal f.toLp‖ ^ 2)
          Filter.atTop (𝓝 0) := by
        have h_eq (n : ℕ) : ‖seq n - sys₁.plancherelReal f.toLp‖ ^ 2 =
            ∫ ξ₁, ‖(truncSet hk₁ n).indicator f.fHat ξ₁ - f.fHat ξ₁‖ ^ 2 ∂sys₁.μDual := by
          rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
            ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (seq n) (sys₁.plancherelReal f.toLp),
            coeFn_expMulGenCLM (measurableSet_truncSet hk₁ n) measurable_const hb₁_meas
              zero_le_one (fun _ _ ↦ norm_one.le) (abs_log_kHatSymm_le hk₁ n)
              ((1 - (θ : ℂ)) / 2) ψ₁,
            f.toWeightedLp_ae_eq, kHatSymm_ae_eq hk₁] with ξ₁ hsub hcoe hw hsym
          rw [← norm_sq_eq_re_inner (𝕜 := ℂ), hsub, Pi.sub_apply, hcoe, ← f.fHat_apply]
          congr 2
          by_cases hξ₁ : ξ₁ ∈ truncSet hk₁ n
          · have hpos : 0 < kHatSymm hk₁ ξ₁ := (inv_pos.mpr (by positivity)).trans_le hξ₁.1
            simp only [expMulFun, Set.indicator_of_mem hξ₁, one_mul, ψ₁, hw,
              InterpolationRKHS.weightedFun_apply]
            have hexp : Complex.exp ((1 - (θ : ℂ)) / 2 * (b₁ ξ₁ : ℂ)) =
                ((|kHat₁ ξ₁| ^ ((1 - θ) / 2) : ℝ) : ℂ) := by
              have hc_eq : (1 - (θ : ℂ)) / 2 * (b₁ ξ₁ : ℂ) =
                  (((1 - θ) / 2 * Real.log (kHatSymm hk₁ ξ₁) : ℝ) : ℂ) := by
                dsimp only [b₁]; push_cast; ring
              rw [hc_eq, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos hpos, hsym,
                abs_of_pos (hsym ▸ hpos)]
            rw [hexp, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr
              (Real.rpow_pos_of_pos (abs_pos.mpr (hsym ▸ hpos.ne')) _).ne')]
          · simp [expMulFun, hξ₁]
        simp_rw [h_eq]
        have hfHat_int : Integrable (fun ξ₁ ↦ ‖f.fHat ξ₁‖ ^ 2) sys₁.μDual := by
          simp_rw [InterpolationRKHS.fHat_apply]
          exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
            (Lp.memLp (sys₁.plancherelReal f.toLp))
        have hfHat_meas : AEStronglyMeasurable f.fHat sys₁.μDual := by
          rw [InterpolationRKHS.fHat_def]
          exact Lp.aestronglyMeasurable _
        have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
          (F := fun n ξ₁ ↦ ‖(truncSet hk₁ n).indicator f.fHat ξ₁ - f.fHat ξ₁‖ ^ 2)
          (f := fun _ ↦ (0 : ℝ))
          (fun ξ₁ ↦ ‖f.fHat ξ₁‖ ^ 2)
          (fun n ↦ (((hfHat_meas.indicator (measurableSet_truncSet hk₁ n)).sub
            hfHat_meas).norm.pow 2))
          hfHat_int
          (fun n ↦ Filter.Eventually.of_forall fun ξ₁ ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            by_cases hξ₁ : ξ₁ ∈ truncSet hk₁ n <;> simp [hξ₁])
          (by
            filter_upwards [f.vanish_ae hθ1.ne, kHatSymm_ae_eq hk₁, hk₁.ae_nonneg]
              with ξ₁ hvan hsym hnn
            rw [Pi.zero_apply] at hnn
            by_cases hk0 : kHat₁ ξ₁ = 0
            · have hv : f.fHat ξ₁ = 0 := by rw [InterpolationRKHS.fHat_apply]; exact hvan hk0
              have h0 : ∀ n, ‖(truncSet hk₁ n).indicator f.fHat ξ₁ - f.fHat ξ₁‖ ^ 2 = 0 := by
                intro n
                by_cases hm : ξ₁ ∈ truncSet hk₁ n
                · simp [Set.indicator_of_mem hm]
                · rw [Set.indicator_of_notMem hm, hv]; simp
              simp_rw [h0]
              exact tendsto_const_nhds
            · have hpos : 0 < kHatSymm hk₁ ξ₁ := by
                rw [hsym]; exact lt_of_le_of_ne hnn (Ne.symm hk0)
              obtain ⟨N, hN⟩ := exists_mem_truncSet_of_pos hpos
              refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
              have hmem : ξ₁ ∈ truncSet hk₁ n := hN n hn
              simp [Set.indicator_of_mem hmem])
        rwa [integral_zero] at hdom
      intro ε hε
      filter_upwards [hsq_tend (Metric.ball_mem_nhds 0 (sq_pos_of_pos hε))] with n hn
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right,
        Real.norm_of_nonneg (sq_nonneg _)] at hn
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hn
    have hU_eq : U (sys₁.plancherelReal f.toLp) = w₂ :=
      plancherelConjCLM_plancherelReal T₁ f.toLp
    have hlim : Filter.Tendsto (fun n ↦ ‖M₂ (((θ : ℂ) - 1) / 2) (U (seq n))‖)
        Filter.atTop (𝓝 ‖M₂ (((θ : ℂ) - 1) / 2) w₂‖) := by
      rw [← hU_eq]
      exact ((continuous_norm.comp ((M₂ (((θ : ℂ) - 1) / 2)).continuous.comp U.continuous)).tendsto
        _).comp hseq_tend
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ hstep_mn m n)
  let K : ℝ := ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ * ‖f‖
  have hK0 : 0 ≤ K := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
    (norm_nonneg _)
  let g_div (ξ₂ : Dual₂) : ℝ := ‖(w₂ : Dual₂ → ℂ) ξ₂‖ ^ 2 / |kHat₂ ξ₂| ^ (1 - θ)
  let g_sym (ξ₂ : Dual₂) : ℝ := ‖(w₂ : Dual₂ → ℂ) ξ₂‖ ^ 2 / (kHatSymm hk₂ ξ₂) ^ (1 - θ)
  let w₂_mk : Dual₂ → ℂ := (Lp.aestronglyMeasurable w₂).mk w₂
  let g_mk (ξ₂ : Dual₂) : ℝ := ‖w₂_mk ξ₂‖ ^ 2 / (kHatSymm hk₂ ξ₂) ^ (1 - θ)
  have hg_mk_meas : Measurable g_mk :=
    (((Lp.aestronglyMeasurable w₂).stronglyMeasurable_mk.norm.pow 2).measurable).div
      ((measurable_kHatSymm hk₂).pow_const _)
  have hg_ae : g_div =ᵐ[sys₂.μDual] g_mk := by
    filter_upwards [(Lp.aestronglyMeasurable w₂).ae_eq_mk, kHatSymm_ae_eq hk₂, hk₂.ae_nonneg]
      with ξ₂ hw hsym hnn
    rw [Pi.zero_apply] at hnn
    dsimp only [g_div, g_mk]
    rw [hw, hsym, abs_of_nonneg hnn]
  have hlin_m (m : ℕ) :
      ∫⁻ ξ₂, (truncSet hk₂ m).indicator (fun ξ₂ ↦ ENNReal.ofReal (g_mk ξ₂)) ξ₂ ∂sys₂.μDual ≤
        ENNReal.ofReal (K ^ 2) := by
    let M₂ := expMulGenCLM (μ := sys₂.μDual) (measurableSet_truncSet hk₂ m) measurable_const
      hb₂_meas zero_le_one (fun _ _ ↦ norm_one.le) (abs_log_kHatSymm_le hk₂ m)
    have hnorm_m : ‖M₂ (((θ : ℂ) - 1) / 2) w₂‖ ^ 2 ≤ K ^ 2 := by
      have hm := hm_bound m
      rw [hψ₁_norm] at hm
      exact pow_le_pow_left₀ (norm_nonneg _) hm 2
    have hint_eq : ∫ ξ₂, ‖(M₂ (((θ : ℂ) - 1) / 2) w₂ : Dual₂ → ℂ) ξ₂‖ ^ 2 ∂sys₂.μDual =
        ‖M₂ (((θ : ℂ) - 1) / 2) w₂‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def,
        ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ norm_sq_eq_re_inner (𝕜 := ℂ) _)
    have hae_eq : (fun ξ₂ ↦ (truncSet hk₂ m).indicator (fun ξ₂ ↦ ENNReal.ofReal (g_mk ξ₂)) ξ₂)
        =ᵐ[sys₂.μDual]
        fun ξ₂ ↦ ENNReal.ofReal ‖(M₂ (((θ : ℂ) - 1) / 2) w₂ : Dual₂ → ℂ) ξ₂‖ ^ 2 := by
      filter_upwards [coeFn_expMulGenCLM (measurableSet_truncSet hk₂ m) measurable_const hb₂_meas
          zero_le_one (fun _ _ ↦ norm_one.le) (abs_log_kHatSymm_le hk₂ m)
          (((θ : ℂ) - 1) / 2) w₂,
        (Lp.aestronglyMeasurable w₂).ae_eq_mk] with ξ₂ hcoe hw_mk
      rw [← ENNReal.ofReal_pow (norm_nonneg _), hcoe]
      by_cases hξ₂ : ξ₂ ∈ truncSet hk₂ m
      · have hpos : 0 < kHatSymm hk₂ ξ₂ := (inv_pos.mpr (by positivity)).trans_le hξ₂.1
        have hre : (((θ : ℂ) - 1) / 2).re = -(1 - θ) / 2 := by
          simp only [sub_div, Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re,
            Complex.one_re]
          ring
        simp only [Set.indicator_of_mem hξ₂, expMulFun, one_mul, norm_mul,
          Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, hre, mul_pow, ← Real.exp_nat_mul, g_mk]
        have hexp : Real.exp ((2 : ℕ) * (-(1 - θ) / 2 * b₂ ξ₂)) =
            ((kHatSymm hk₂ ξ₂) ^ (1 - θ))⁻¹ := by
          have h2 : (2 : ℝ) * (-(1 - θ) / 2 * b₂ ξ₂) =
              -(Real.log (kHatSymm hk₂ ξ₂) * (1 - θ)) := by
            dsimp only [b₂]; ring
          rw [Nat.cast_ofNat, h2, Real.exp_neg, ← Real.rpow_def_of_pos hpos]
        dsimp only [w₂_mk]
        rw [hexp, inv_mul_eq_div, ← hw_mk]
      · simp [hξ₂, expMulFun]
    rw [lintegral_congr_ae hae_eq]
    have hM_int : Integrable (fun ξ₂ ↦ ‖(M₂ (((θ : ℂ) - 1) / 2) w₂ : Dual₂ → ℂ) ξ₂‖ ^ 2)
        sys₂.μDual :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
        (Lp.memLp (M₂ (((θ : ℂ) - 1) / 2) w₂))
    have hlin_int : ∫⁻ ξ₂, ENNReal.ofReal (‖(M₂ (((θ : ℂ) - 1) / 2) w₂ : Dual₂ → ℂ) ξ₂‖ ^ 2)
        ∂sys₂.μDual = ENNReal.ofReal (‖M₂ (((θ : ℂ) - 1) / 2) w₂‖ ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hM_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), hint_eq]
    have hcongr : (fun ξ₂ : Dual₂ ↦ ENNReal.ofReal ‖(M₂ (((θ : ℂ) - 1) / 2) w₂ : Dual₂ → ℂ) ξ₂‖ ^ 2)
        = fun ξ₂ ↦ ENNReal.ofReal (‖(M₂ (((θ : ℂ) - 1) / 2) w₂ : Dual₂ → ℂ) ξ₂‖ ^ 2) :=
      funext fun _ ↦ (ENNReal.ofReal_pow (norm_nonneg _) 2).symm
    rw [hcongr, hlin_int]
    exact ENNReal.ofReal_le_ofReal hnorm_m
  have hmono : Monotone (fun m ξ₂ ↦
      (truncSet hk₂ m).indicator (fun ξ₂ ↦ ENNReal.ofReal (g_mk ξ₂)) ξ₂) := by
    intro a b hab ξ₂
    dsimp only
    by_cases hξ : ξ₂ ∈ truncSet hk₂ a
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem (monotone_truncSet hk₂ hab hξ)]
    · simp [Set.indicator_of_notMem hξ]
  have hsup_ae : (fun ξ₂ ↦ ENNReal.ofReal (g_div ξ₂)) =ᵐ[sys₂.μDual]
      fun ξ₂ ↦ ⨆ m : ℕ, (truncSet hk₂ m).indicator (fun ξ₂ ↦ ENNReal.ofReal (g_mk ξ₂)) ξ₂ := by
    filter_upwards [hg_ae, hw₂_van, kHatSymm_ae_eq hk₂, hk₂.ae_nonneg] with ξ₂ hgeq hvan hsym hnn
    rw [Pi.zero_apply] at hnn
    rw [hgeq]
    by_cases hk0 : kHat₂ ξ₂ = 0
    · have hg0 : g_mk ξ₂ = 0 := by
        rw [← hgeq]
        dsimp only [g_div]
        rw [hvan hk0, norm_zero, zero_pow two_ne_zero, zero_div]
      have h0 : ∀ m, (truncSet hk₂ m).indicator (fun ξ₂ ↦ ENNReal.ofReal (g_mk ξ₂)) ξ₂ = 0 := by
        intro m
        by_cases hm : ξ₂ ∈ truncSet hk₂ m
        · simp [Set.indicator_of_mem hm, hg0]
        · simp [Set.indicator_of_notMem hm]
      simp_rw [h0]
      simp [hg0]
    · have hpos : 0 < kHatSymm hk₂ ξ₂ := by
        rw [hsym]; exact lt_of_le_of_ne hnn (Ne.symm hk0)
      obtain ⟨N, hN⟩ := exists_mem_truncSet_of_pos hpos
      have hN' : ξ₂ ∈ truncSet hk₂ N := hN N le_rfl
      refine le_antisymm (le_iSup_of_le N (by simp [Set.indicator_of_mem hN']))
        (iSup_le fun m ↦ ?_)
      by_cases hm : ξ₂ ∈ truncSet hk₂ m <;> simp [hm]
  have hlin_le : ∫⁻ ξ₂, ENNReal.ofReal (g_div ξ₂) ∂sys₂.μDual ≤ ENNReal.ofReal (K ^ 2) := by
    rw [lintegral_congr_ae hsup_ae, lintegral_iSup
      (fun m ↦ hg_mk_meas.ennreal_ofReal.indicator (measurableSet_truncSet hk₂ m)) hmono]
    exact iSup_le hlin_m
  have hg_div_nn : ∀ ξ₂, 0 ≤ g_div ξ₂ := fun ξ₂ ↦
    div_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hg_div_meas : AEStronglyMeasurable g_div sys₂.μDual :=
    hg_mk_meas.aestronglyMeasurable.congr hg_ae.symm
  have hg_int : Integrable g_div sys₂.μDual :=
    ⟨hg_div_meas, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hg_div_nn)).mpr
      (hlin_le.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hg_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg_div_nn) hg_div_meas]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_le).trans_eq
    (ENNReal.toReal_ofReal (sq_nonneg K))

private def interpolatedOperatorFun
    (T₀ : StationaryRKHS hk₁ →L[ℝ] StationaryRKHS hk₂)
    (T₁ : Lp ℝ 2 sys₁.μA →L[ℝ] Lp ℝ 2 sys₂.μA)
    (hcompat : ∀ f : StationaryRKHS hk₁, (T₀ f).toLp = T₁ f.toLp)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (f : InterpolationRKHS hk₁ θ) : InterpolationRKHS hk₂ θ where
  toLp := T₁ f.toLp
  vanish_ae hθ1 := vanish_ae_of_compat T₀ T₁ hcompat f.toLp (f.vanish_ae hθ1)
  integrable_div := by
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt
    · have h2 : Integrable
          (fun ξ₂ ↦ ‖(sys₂.plancherelReal (T₁ f.toLp) : Dual₂ → ℂ) ξ₂‖ ^ 2) sys₂.μDual :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
          (Lp.memLp (sys₂.plancherelReal (T₁ f.toLp)))
      exact h2.congr (Filter.Eventually.of_forall fun ξ₂ ↦ by simp)
    · exact (interp_integrable_and_bound_of_lt_one T₀ T₁ hcompat hθ.1 hlt f).1

/-- Explicit bounded interpolated operator
`T_θ : InterpolationRKHS hk₁ θ →L[ℝ] InterpolationRKHS hk₂ θ` induced by compatible endpoint
operators `T₀ : StationaryRKHS hk₁ →L[ℝ] StationaryRKHS hk₂` and
`T₁ : Lp ℝ 2 sys₁.μA →L[ℝ] Lp ℝ 2 sys₂.μA` for `θ ∈ [0, 1]`. -/
def interpolatedOperator
    (T₀ : StationaryRKHS hk₁ →L[ℝ] StationaryRKHS hk₂)
    (T₁ : Lp ℝ 2 sys₁.μA →L[ℝ] Lp ℝ 2 sys₂.μA)
    (hcompat : ∀ f : StationaryRKHS hk₁, (T₀ f).toLp = T₁ f.toLp)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    InterpolationRKHS hk₁ θ →L[ℝ] InterpolationRKHS hk₂ θ :=
  LinearMap.mkContinuous
    { toFun := interpolatedOperatorFun T₀ T₁ hcompat hθ
      map_add' f g := InterpolationRKHS.ext_toLp (by
        change T₁ (f + g).toLp = (interpolatedOperatorFun T₀ T₁ hcompat hθ f).toLp +
          (interpolatedOperatorFun T₀ T₁ hcompat hθ g).toLp
        rw [InterpolationRKHS.toLp_add, T₁.map_add]; rfl)
      map_smul' c f := InterpolationRKHS.ext_toLp (by
        change T₁ (c • f).toLp = (c • interpolatedOperatorFun T₀ T₁ hcompat hθ f).toLp
        rw [InterpolationRKHS.toLp_smul, T₁.map_smul]; rfl) }
    (‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ)
    (fun f ↦ by
      have hK0 : 0 ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ :=
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rcases eq_or_lt_of_le hθ.2 with rfl | hlt
      · have hnorm_out : ‖interpolatedOperatorFun T₀ T₁ hcompat hθ f‖ = ‖T₁ f.toLp‖ := by
          rw [← InterpolationRKHS.equivOne.norm_map, InterpolationRKHS.equivOne_apply]
          rfl
        have hnorm_in : ‖f‖ = ‖f.toLp‖ := by
          rw [← InterpolationRKHS.equivOne.norm_map, InterpolationRKHS.equivOne_apply]
        rw [hnorm_out, hnorm_in, sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
        exact T₁.le_opNorm f.toLp
      · have hsq : ‖interpolatedOperatorFun T₀ T₁ hcompat hθ f‖ ^ 2 ≤
            (‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ * ‖f‖) ^ 2 := by
          rw [InterpolationRKHS.norm_sq_eq_integral]
          simp_rw [InterpolationRKHS.fHat_apply]
          exact (interp_integrable_and_bound_of_lt_one T₀ T₁ hcompat hθ.1 hlt f).2
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK0 (norm_nonneg _))).mp hsq)

@[simp]
theorem interpolatedOperator_toLp
    (T₀ : StationaryRKHS hk₁ →L[ℝ] StationaryRKHS hk₂)
    (T₁ : Lp ℝ 2 sys₁.μA →L[ℝ] Lp ℝ 2 sys₂.μA)
    (hcompat : ∀ f : StationaryRKHS hk₁, (T₀ f).toLp = T₁ f.toLp)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (f : InterpolationRKHS hk₁ θ) :
    (interpolatedOperator T₀ T₁ hcompat hθ f).toLp = T₁ f.toLp := by rfl

@[simp]
theorem interpolatedOperator_ofStationaryRKHS
    (T₀ : StationaryRKHS hk₁ →L[ℝ] StationaryRKHS hk₂)
    (T₁ : Lp ℝ 2 sys₁.μA →L[ℝ] Lp ℝ 2 sys₂.μA)
    (hcompat : ∀ f : StationaryRKHS hk₁, (T₀ f).toLp = T₁ f.toLp)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (f : StationaryRKHS hk₁) :
    interpolatedOperator T₀ T₁ hcompat hθ (InterpolationRKHS.ofStationaryRKHS hθ f) =
      InterpolationRKHS.ofStationaryRKHS hθ (T₀ f) :=
  InterpolationRKHS.ext_toLp (by simp [hcompat])

/-- Exact operator norm bound `‖interpolatedOperator T₀ T₁ hcompat hθ‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ`
for `θ ∈ [0, 1]`. -/
theorem norm_interpolatedOperator_le
    (T₀ : StationaryRKHS hk₁ →L[ℝ] StationaryRKHS hk₂)
    (T₁ : Lp ℝ 2 sys₁.μA →L[ℝ] Lp ℝ 2 sys₂.μA)
    (hcompat : ∀ f : StationaryRKHS hk₁, (T₀ f).toLp = T₁ f.toLp)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖interpolatedOperator T₀ T₁ hcompat hθ‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- Given bounded linear operators `T₀ : StationaryRKHS hk₁ →L[ℝ] StationaryRKHS hk₂` and
`T₁ : Lp ℝ 2 sys₁.μA →L[ℝ] Lp ℝ 2 sys₂.μA` agreeing in `L²` on `StationaryRKHS hk₁`, for every
`θ ∈ [0, 1]` there exists a bounded linear operator
`Tθ : InterpolationRKHS hk₁ θ →L[ℝ] InterpolationRKHS hk₂ θ` agreeing with `T₁` in `L²`, extending
`T₀` along `InterpolationRKHS.ofStationaryRKHS hθ`, and satisfying
`‖Tθ‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ`. -/
theorem interpolation_operator_bound
    (T₀ : StationaryRKHS hk₁ →L[ℝ] StationaryRKHS hk₂)
    (T₁ : Lp ℝ 2 sys₁.μA →L[ℝ] Lp ℝ 2 sys₂.μA)
    (hcompat : ∀ f : StationaryRKHS hk₁, (T₀ f).toLp = T₁ f.toLp)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ Tθ : InterpolationRKHS hk₁ θ →L[ℝ] InterpolationRKHS hk₂ θ,
      (∀ f : InterpolationRKHS hk₁ θ, (Tθ f).toLp = T₁ f.toLp) ∧
      (∀ f : StationaryRKHS hk₁,
        Tθ (InterpolationRKHS.ofStationaryRKHS hθ f) =
          InterpolationRKHS.ofStationaryRKHS hθ (T₀ f)) ∧
      ‖Tθ‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ :=
  ⟨interpolatedOperator T₀ T₁ hcompat hθ,
    interpolatedOperator_toLp T₀ T₁ hcompat hθ,
    interpolatedOperator_ofStationaryRKHS T₀ T₁ hcompat hθ,
    norm_interpolatedOperator_le T₀ T₁ hcompat hθ⟩

end MainTheorem

section SubgroupCorollary

universe u

variable {G : Type u} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {H : AddSubgroup G}
  [MeasurableSpace (PontryaginDual (Multiplicative G))]
  [BorelSpace (PontryaginDual (Multiplicative G))]
  [MeasurableSpace (PontryaginDual.dualAnnihilator H.toSubgroup)]
  [BorelSpace (PontryaginDual.dualAnnihilator H.toSubgroup)]
  [MeasurableSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]
  [BorelSpace
    (PontryaginDual (Multiplicative G) ⧸ PontryaginDual.dualAnnihilator H.toSubgroup)]

/-- Specialization of `interpolation_operator_bound` to a locally compact abelian group `G` and
closed subgroup `H` equipped with `sys : SubgroupFourierDuality G H`: compatible bounded operators
`T₀ : \mathcal{N}(H) →L[ℝ] \mathcal{N}(G)` and `T₁ : L²(H) →L[ℝ] L²(G)` induce a bounded operator
`Tθ : \mathcal{N}(H)_θ →L[ℝ] \mathcal{N}(G)_θ` for `θ ∈ [0, 1]` extending `T₀` and satisfying
`‖Tθ‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ`. -/
theorem subgroup_interpolation_operator_bound
    (sys : SubgroupFourierDuality G H)
    {kG : G → G → ℝ} {kHatG : PontryaginDual (Multiplicative G) → ℝ}
    {hkG : IsStationaryKernel sys.systemG kG kHatG}
    {kH : H → H → ℝ}
    {kHatH : (PontryaginDual (Multiplicative G) ⧸
      PontryaginDual.dualAnnihilator H.toSubgroup) → ℝ}
    {hkH : IsStationaryKernel sys.systemH kH kHatH}
    (T₀ : StationaryRKHS hkH →L[ℝ] StationaryRKHS hkG)
    (T₁ : Lp ℝ 2 sys.systemH.μA →L[ℝ] Lp ℝ 2 sys.systemG.μA)
    (hcompat : ∀ f : StationaryRKHS hkH, (T₀ f).toLp = T₁ f.toLp)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ Tθ : InterpolationRKHS hkH θ →L[ℝ] InterpolationRKHS hkG θ,
      (∀ f : InterpolationRKHS hkH θ, (Tθ f).toLp = T₁ f.toLp) ∧
      (∀ f : StationaryRKHS hkH,
        Tθ (InterpolationRKHS.ofStationaryRKHS hθ f) =
          InterpolationRKHS.ofStationaryRKHS hθ (T₀ f)) ∧
      ‖Tθ‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ :=
  interpolation_operator_bound T₀ T₁ hcompat hθ

end SubgroupCorollary

end OperatorInterpolation

end Papers.arxiv_2608_04853
