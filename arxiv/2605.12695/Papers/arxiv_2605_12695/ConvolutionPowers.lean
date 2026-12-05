module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Bychkov, V. V. Ryzhikov, "Singular
   geometric averages for ergodic multiflows", arXiv:2605.12695,
   https://arxiv.org/abs/2605.12695v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2605_12695.UniversalAveraging
public import TauCeti.MeasureTheory.Group.Convolution.Power

import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.MeasureTheory.Group.AddCircle

/-!
# Descent of Universality from Convolution Powers (Theorems 2 & 3)

Operator-theoretic descent of universality from convolution powers $\nu_j^{\ast n}$ and
$\nu^{\ast n}$ to $\nu_j$ and $\nu$, following I. V. Bychkov and V. V. Ryzhikov,
*Singular geometric averages for ergodic multiflows*, `arXiv:2605.12695v1`:

1. **Theorem 3** (`univ11111.tex`, lines 63–66 / 158–161): if a
   convolution power $\nu_j^{\ast n}$ of a sequence of probability measures on a commutative
   additive group forms a universal sequence, then $(\nu_j)$ is universal.
2. **Theorem 2** (lines 53 / 143): if some convolution power $\nu^{\ast n}$ of a Borel probability
   measure $\nu$ on $\mathbb{R}^d$ is universal, then $\nu$ is universal.
3. **Sharpness in dimension $d \ge 1$**: the Dirac point mass $\delta_0$ on $\mathbb{R}^d$ is
   universal if and only if $d = 0$, and the constant sequence $\nu_j = \delta_0$ on $\mathbb{Z}$
   is not universal.
-/

public section

namespace Papers.arxiv_2605_12695

open Filter Function MeasureTheory PaperLib.MeasureTheory Set
open scoped ENNReal NNReal Pointwise symmDiff Topology

universe u v

section ConvolutionPowers

private lemma norm_pow_two_pow_le_pow {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A B : H →L[ℝ] H)
    (hadj : ∀ u v : H, inner ℝ (A u) v = inner ℝ u (B v))
    (hcomm : Commute A B) (hcontr : ∀ u : H, ‖A u‖ ≤ ‖u‖) (n : ℕ) (x : H) :
    ‖A x‖ ^ (2 ^ n) ≤ ‖x‖ ^ (2 ^ n - 1) * ‖(A ^ n) x‖ := by
  have hstep : ∀ (C D : H →L[ℝ] H), (∀ u v : H, inner ℝ (C u) v = inner ℝ u (D v)) →
      Commute C D → ∀ y : H, ‖C y‖ ^ 2 ≤ ‖y‖ * ‖(C ^ 2) y‖ := fun C D hadjCD hcommCD y ↦ by
    have hadj_symm : ∀ u v : H, inner ℝ (D u) v = inner ℝ u (C v) := fun u v ↦ by
      rw [real_inner_comm, ← hadjCD v u, real_inner_comm]
    have hnorm_sq : ‖D (C y)‖ ^ 2 = ‖C (C y)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hadj_symm (C y) (D (C y)),
        show C (D (C y)) = D (C (C y)) from DFunLike.congr_fun hcommCD (C y),
        ← hadjCD (C y) (C (C y)), real_inner_self_eq_norm_sq]
    have hnorm_eq : ‖D (C y)‖ = ‖(C ^ 2) y‖ := by
      simpa [sq, ContinuousLinearMap.mul_def] using
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq
    calc ‖C y‖ ^ 2 = inner ℝ (C y) (C y) := (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ y (D (C y)) := hadjCD y (C y)
      _ ≤ ‖y‖ * ‖D (C y)‖ := real_inner_le_norm y (D (C y))
      _ = ‖y‖ * ‖(C ^ 2) y‖ := by rw [hnorm_eq]
  have hadj_pow : ∀ m : ℕ, ∀ u v : H, inner ℝ ((A ^ m) u) v = inner ℝ u ((B ^ m) v) := fun m ↦ by
    induction m with
    | zero => intro u v; simp
    | succ m ih =>
      intro u v
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hadj, ih,
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ]
  have hdyad : ∀ k : ℕ, ‖A x‖ ^ (2 ^ k) ≤ ‖x‖ ^ (2 ^ k - 1) * ‖(A ^ (2 ^ k)) x‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hbase := hstep (A ^ (2 ^ k)) (B ^ (2 ^ k)) (hadj_pow (2 ^ k)) (hcomm.pow_pow _ _) x
      rw [← pow_mul, ← pow_succ] at hbase
      have h_exp : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ]; omega
      calc ‖A x‖ ^ (2 ^ (k + 1)) = (‖A x‖ ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≤ (‖x‖ ^ (2 ^ k - 1) * ‖(A ^ (2 ^ k)) x‖) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih 2
        _ = ‖x‖ ^ (2 * (2 ^ k - 1)) * ‖(A ^ (2 ^ k)) x‖ ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm (2 ^ k - 1) 2]
        _ ≤ ‖x‖ ^ (2 * (2 ^ k - 1)) * (‖x‖ * ‖(A ^ (2 ^ (k + 1))) x‖) :=
            mul_le_mul_of_nonneg_left hbase (pow_nonneg (norm_nonneg _) _)
        _ = ‖x‖ ^ (2 ^ (k + 1) - 1) * ‖(A ^ (2 ^ (k + 1))) x‖ := by
            rw [← mul_assoc, ← pow_succ, h_exp]
  have hcontr_pow : ∀ (m : ℕ) (u : H), ‖(A ^ m) u‖ ≤ ‖u‖ := fun m ↦ by
    induction m with
    | zero => intro u; simp
    | succ m ih =>
      intro u; rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact (hcontr _).trans (ih u)
  have hle : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
  have hmon : ‖(A ^ (2 ^ n)) x‖ ≤ ‖(A ^ n) x‖ := by
    conv_lhs => rw [show 2 ^ n = (2 ^ n - n) + n by omega, pow_add, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
    exact hcontr_pow (2 ^ n - n) ((A ^ n) x)
  exact (hdyad n).trans (mul_le_mul_of_nonneg_left hmon (pow_nonneg (norm_nonneg _) _))

section L2Operator

variable {G X : Type*} [MeasurableSpace G] [MeasurableSpace X] {μ : Measure X} {T : G → X → X}

private noncomputable def addActionMeasureAvgLM [AddMonoid G] [IsProbabilityMeasure μ]
    (σ : Measure G) [IsProbabilityMeasure σ] (hT : IsMeasurePreservingAddAction T μ) :
    Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun u := (memLp_two_addActionMeasureAvg (ν := σ) hT (Lp.memLp u)).toLp
    (addActionMeasureAvg σ T u)
  map_add' u v := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_two_addActionMeasureAvg (ν := σ) hT (Lp.memLp (u + v))).coeFn_toLp,
      Lp.coeFn_add ((memLp_two_addActionMeasureAvg (ν := σ) hT (Lp.memLp u)).toLp _)
        ((memLp_two_addActionMeasureAvg (ν := σ) hT (Lp.memLp v)).toLp _),
      (memLp_two_addActionMeasureAvg (ν := σ) hT (Lp.memLp u)).coeFn_toLp,
      (memLp_two_addActionMeasureAvg (ν := σ) hT (Lp.memLp v)).coeFn_toLp,
      addActionMeasureAvg_congr_ae (ν := σ) hT (Lp.coeFn_add u v),
      addActionMeasureAvg_add_ae (ν := σ) hT ((Lp.memLp u).integrable one_le_two)
        ((Lp.memLp v).integrable one_le_two)] with x h1 h2 h3 h4 h5 h6
    rw [h1, h5, h6, Pi.add_apply, h2, Pi.add_apply, h3, h4]
  map_smul' c u := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_two_addActionMeasureAvg (ν := σ) hT (Lp.memLp (c • u))).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_two_addActionMeasureAvg (ν := σ) hT (Lp.memLp u)).toLp _),
      (memLp_two_addActionMeasureAvg (ν := σ) hT (Lp.memLp u)).coeFn_toLp,
      addActionMeasureAvg_congr_ae (ν := σ) hT (Lp.coeFn_smul c u)] with x h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h4, addActionMeasureAvg_smul, h2, Pi.smul_apply, smul_eq_mul, h3]

private noncomputable def addActionMeasureAvgCLM [AddMonoid G] [IsProbabilityMeasure μ]
    (σ : Measure G) [IsProbabilityMeasure σ] (hT : IsMeasurePreservingAddAction T μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous (addActionMeasureAvgLM σ hT) 1 fun u ↦ by
    have hcoe : ((addActionMeasureAvgLM σ hT u : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
        addActionMeasureAvg σ T u :=
      (memLp_two_addActionMeasureAvg (ν := σ) hT (Lp.memLp u)).coeFn_toLp
    rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hcoe]
    exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_lt_top.ne
      (eLpNorm_two_addActionMeasureAvg_le hT (Lp.aestronglyMeasurable u))

private lemma coeFn_addActionMeasureAvgCLM [AddMonoid G] [IsProbabilityMeasure μ]
    (σ : Measure G) [IsProbabilityMeasure σ] (hT : IsMeasurePreservingAddAction T μ)
    (u : Lp ℝ 2 μ) : (addActionMeasureAvgCLM σ hT u : X → ℝ) =ᵐ[μ] addActionMeasureAvg σ T u :=
  (memLp_two_addActionMeasureAvg (ν := σ) hT (Lp.memLp u)).coeFn_toLp

private lemma norm_addActionMeasureAvgCLM_le [AddMonoid G] [IsProbabilityMeasure μ]
    (σ : Measure G) [IsProbabilityMeasure σ] (hT : IsMeasurePreservingAddAction T μ)
    (u : Lp ℝ 2 μ) : ‖addActionMeasureAvgCLM σ hT u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_addActionMeasureAvgCLM σ hT u)]
  exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_lt_top.ne
    (eLpNorm_two_addActionMeasureAvg_le hT (Lp.aestronglyMeasurable u))

private lemma addActionMeasureAvg_conv_ae [AddMonoid G] [MeasurableAdd₂ G] [SFinite μ]
    (σ₁ σ₂ : Measure G) [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂]
    (hT : IsMeasurePreservingAddAction T μ) {f : X → ℝ} (hf : Integrable f μ) :
    addActionMeasureAvg (σ₁ ∗ σ₂) T f =ᵐ[μ]
      addActionMeasureAvg σ₂ T (addActionMeasureAvg σ₁ T f) := by
  let f₀ := hf.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_int : Integrable f₀ μ := hf.congr hf.aestronglyMeasurable.ae_eq_mk
  have hlhs := addActionMeasureAvg_congr_ae (ν := σ₁ ∗ σ₂) hT hf.aestronglyMeasurable.ae_eq_mk
  have hrhs := addActionMeasureAvg_congr_ae (ν := σ₂) hT
    (addActionMeasureAvg_congr_ae (ν := σ₁) hT hf.aestronglyMeasurable.ae_eq_mk.symm)
  have hprod_int : Integrable (fun q : (G × G) × X ↦ f₀ (T (q.1.1 + q.1.2) q.2))
      ((σ₁.prod σ₂).prod μ) := by
    have hmeas : Measurable (fun q : (G × G) × X ↦ f₀ (T (q.1.1 + q.1.2) q.2)) :=
      hf₀_meas.comp (hT.measurable_uncurry.comp
        ((measurable_fst.comp measurable_fst).add (measurable_snd.comp measurable_fst)
          |>.prodMk measurable_snd))
    refine ⟨hmeas.stronglyMeasurable.aestronglyMeasurable, ?_⟩
    change ∫⁻ q : (G × G) × X, ‖f₀ (T (q.1.1 + q.1.2) q.2)‖ₑ ∂((σ₁.prod σ₂).prod μ) < ∞
    rw [lintegral_prod _ hmeas.eNorm.aemeasurable]
    have hin : ∀ p : G × G, ∫⁻ x, ‖f₀ (T (p.1 + p.2) x)‖ₑ ∂μ = ∫⁻ x, ‖f₀ x‖ₑ ∂μ := fun p ↦ by
      rw [← lintegral_map hf₀_meas.eNorm (hT.measurable_apply (p.1 + p.2)),
        (hT.measurePreserving (p.1 + p.2)).map_eq]
    simp_rw [hin, lintegral_const]
    exact ENNReal.mul_lt_top hf₀_int.hasFiniteIntegral (measure_lt_top (σ₁.prod σ₂) univ)
  have hmid : addActionMeasureAvg (σ₁ ∗ σ₂) T f₀ =ᵐ[μ]
      addActionMeasureAvg σ₂ T (addActionMeasureAvg σ₁ T f₀) := by
    filter_upwards [hprod_int.prod_left_ae] with x hx
    rw [addActionMeasureAvg_def, Measure.conv,
      integral_map measurable_add.aemeasurable (f := fun g ↦ f₀ (T g x))
        (hf₀_meas.comp (hT.measurable_uncurry.comp
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable,
      integral_prod_symm _ hx]
    simp_rw [hT.map_add]; rfl
  exact hlhs.trans (hmid.trans hrhs)

private lemma addActionMeasureAvgCLM_conv [AddMonoid G] [MeasurableAdd₂ G] [IsProbabilityMeasure μ]
    (σ₁ σ₂ : Measure G) [IsProbabilityMeasure σ₁] [IsProbabilityMeasure σ₂]
    (hT : IsMeasurePreservingAddAction T μ) :
    addActionMeasureAvgCLM (σ₁ ∗ σ₂) hT =
      (addActionMeasureAvgCLM σ₂ hT).comp (addActionMeasureAvgCLM σ₁ hT) := by
  ext1 u; rw [Lp.ext_iff]
  exact (coeFn_addActionMeasureAvgCLM (σ₁ ∗ σ₂) hT u).trans <|
    (addActionMeasureAvg_conv_ae σ₁ σ₂ hT ((Lp.memLp u).integrable one_le_two)).trans <|
      (addActionMeasureAvg_congr_ae hT (coeFn_addActionMeasureAvgCLM σ₁ hT u).symm).trans
        (coeFn_addActionMeasureAvgCLM σ₂ hT _).symm

private lemma addActionMeasureAvgCLM_convolutionPower [AddMonoid G] [MeasurableAdd₂ G]
    [IsProbabilityMeasure μ] (σ : Measure G) [IsProbabilityMeasure σ]
    (hT : IsMeasurePreservingAddAction T μ) (n : ℕ) :
    addActionMeasureAvgCLM (σ.convolutionPower n) hT = (addActionMeasureAvgCLM σ hT) ^ n := by
  induction n with
  | zero =>
    ext1 u; rw [Lp.ext_iff]
    let u₀ := (Lp.aestronglyMeasurable u).mk u
    have hu₀_meas : Measurable u₀ := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
    refine (coeFn_addActionMeasureAvgCLM (σ.convolutionPower 0) hT u).trans ?_
    rw [Measure.convolutionPower_zero]
    refine (addActionMeasureAvg_congr_ae hT (Lp.aestronglyMeasurable u).ae_eq_mk).trans ?_
    have hdir : ∀ x : X, addActionMeasureAvg (Measure.dirac (0 : G)) T u₀ x = u₀ x := fun x ↦ by
      rw [addActionMeasureAvg_dirac 0 T u₀ x
        (hu₀_meas.comp (hT.measurable_uncurry.comp
          (measurable_id.prodMk measurable_const))).stronglyMeasurable, hT.map_zero]
    exact (EventuallyEq.of_eq (funext hdir)).trans (Lp.aestronglyMeasurable u).ae_eq_mk.symm
  | succ n ih =>
    have hsucc : addActionMeasureAvgCLM (σ.convolutionPower (n + 1)) hT =
        (addActionMeasureAvgCLM σ hT).comp (addActionMeasureAvgCLM (σ.convolutionPower n) hT) := by
      simpa only [Measure.convolutionPower_succ] using
        addActionMeasureAvgCLM_conv (σ.convolutionPower n) σ hT
    rw [hsucc, ih, pow_succ', ContinuousLinearMap.mul_def]

private lemma integrable_mul_uncurry_of_memLp [AddMonoid G] [IsProbabilityMeasure μ] (σ : Measure G)
    [IsProbabilityMeasure σ] (hT : IsMeasurePreservingAddAction T μ)
    {u₀ v₀ : X → ℝ} (hu_meas : Measurable u₀) (hv_meas : Measurable v₀)
    (hu_lp : MemLp u₀ 2 μ) (hv_lp : MemLp v₀ 2 μ) :
    Integrable (fun p : G × X ↦ u₀ (T p.1 p.2) * v₀ p.2) (σ.prod μ) := by
  have hmeas : Measurable (fun p : G × X ↦ u₀ (T p.1 p.2) * v₀ p.2) :=
    (hu_meas.comp hT.measurable_uncurry).mul (hv_meas.comp measurable_snd)
  refine ⟨hmeas.stronglyMeasurable.aestronglyMeasurable, ?_⟩
  change ∫⁻ p : G × X, ‖u₀ (T p.1 p.2) * v₀ p.2‖ₑ ∂(σ.prod μ) < ∞
  rw [lintegral_prod _ hmeas.eNorm.aemeasurable]
  have hbound : ∀ g : G, ∫⁻ x, ‖u₀ (T g x) * v₀ x‖ₑ ∂μ ≤ eLpNorm u₀ 2 μ * eLpNorm v₀ 2 μ :=
    fun g ↦ by
      have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
        (hu_meas.comp (hT.measurable_apply g)).eNorm.aemeasurable hv_meas.eNorm.aemeasurable
      have hnorm_u : (∫⁻ x, ‖u₀ (T g x)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = eLpNorm u₀ 2 μ := by
        rw [← lintegral_map (hu_meas.eNorm.pow_const _) (hT.measurable_apply g),
          (hT.measurePreserving g).map_eq,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.coe_ne_top
            hu_meas.aestronglyMeasurable]; simp
      have hnorm_v : (∫⁻ x, ‖v₀ x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = eLpNorm v₀ 2 μ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.coe_ne_top
          hv_meas.aestronglyMeasurable]; simp
      simp_rw [eNorm_mul]
      exact (lintegral_congr fun _ ↦ rfl).trans_le
        (hcs.trans_eq (by dsimp only [comp_apply]; rw [hnorm_u, hnorm_v]))
  refine (lintegral_mono hbound).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hu_lp.eLpNorm_lt_top hv_lp.eLpNorm_lt_top)
    (measure_lt_top σ univ)

private lemma addActionMeasureAvgCLM_congr_measure [AddMonoid G] [IsProbabilityMeasure μ]
    {σ₁ σ₂ : Measure G} [IsProbabilityMeasure σ₁] [IsProbabilityMeasure σ₂]
    (hσ : σ₁ = σ₂) (hT : IsMeasurePreservingAddAction T μ) :
    addActionMeasureAvgCLM σ₁ hT = addActionMeasureAvgCLM σ₂ hT := by subst hσ; rfl

private lemma inner_addActionMeasureAvgCLM_eq [AddGroup G] [MeasurableNeg G]
    [IsProbabilityMeasure μ] (σ : Measure G) [IsProbabilityMeasure σ]
    (hT : IsMeasurePreservingAddAction T μ) (u v : Lp ℝ 2 μ) :
    inner ℝ (addActionMeasureAvgCLM σ hT u) v =
      inner ℝ u (addActionMeasureAvgCLM (σ.map Neg.neg) hT v) := by
  let u₀ := (Lp.aestronglyMeasurable u).mk u
  let v₀ := (Lp.aestronglyMeasurable v).mk v
  have hu₀_meas : Measurable u₀ := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable
  have hv₀_meas : Measurable v₀ := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
  have hu₀_lp : MemLp u₀ 2 μ := (Lp.memLp u).ae_eq (Lp.aestronglyMeasurable u).ae_eq_mk
  have hv₀_lp : MemLp v₀ 2 μ := (Lp.memLp v).ae_eq (Lp.aestronglyMeasurable v).ae_eq_mk
  have hprod_int1 := integrable_mul_uncurry_of_memLp σ hT hu₀_meas hv₀_meas hu₀_lp hv₀_lp
  have hprod_int2 := integrable_mul_uncurry_of_memLp (σ.map Neg.neg) hT hv₀_meas hu₀_meas hv₀_lp
    hu₀_lp
  rw [L2.inner_def, L2.inner_def]
  have hlhs : ∫ x, inner ℝ ((addActionMeasureAvgCLM σ hT u : X → ℝ) x) ((v : X → ℝ) x) ∂μ =
      ∫ x, (∫ g, u₀ (T g x) * v₀ x ∂σ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_addActionMeasureAvgCLM σ hT u,
      addActionMeasureAvg_congr_ae (ν := σ) hT (Lp.aestronglyMeasurable u).ae_eq_mk,
      (Lp.aestronglyMeasurable v).ae_eq_mk] with x h1 h2 h3
    simp only [inner, RCLike.re_to_real, star_trivial]
    rw [h1, h2, h3, mul_comm (v₀ x), addActionMeasureAvg_def, ← integral_mul_const]
  have hrhs : ∫ x, inner ℝ ((u : X → ℝ) x)
        ((addActionMeasureAvgCLM (σ.map Neg.neg) hT v : X → ℝ) x) ∂μ =
      ∫ x, (∫ g, v₀ (T g x) * u₀ x ∂(σ.map Neg.neg)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_addActionMeasureAvgCLM (σ.map Neg.neg) hT v,
      addActionMeasureAvg_congr_ae (ν := σ.map Neg.neg) hT (Lp.aestronglyMeasurable v).ae_eq_mk,
      (Lp.aestronglyMeasurable u).ae_eq_mk] with x h1 h2 h3
    simp only [inner, RCLike.re_to_real, star_trivial]
    rw [h1, h2, h3, addActionMeasureAvg_def, ← integral_mul_const]
  rw [hlhs, hrhs, ← integral_integral_swap hprod_int1]
  conv_rhs =>
    rw [← integral_integral_swap hprod_int2,
      integral_map measurable_neg.aemeasurable (f := fun g ↦ ∫ x, v₀ (T g x) * u₀ x ∂μ)
        ((hv₀_meas.comp hT.measurable_uncurry).mul (hu₀_meas.comp
          measurable_snd)).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  dsimp only
  have hmap := (hT.measurePreserving (-g)).map_eq
  have htr := integral_map (μ := μ) (φ := T (-g)) (hT.measurable_apply (-g)).aemeasurable
    (f := fun x ↦ u₀ (T g x) * v₀ x) (by
      rw [hmap]; exact ((hu₀_meas.comp (hT.measurable_apply g)).mul hv₀_meas).aestronglyMeasurable)
  rw [hmap] at htr; rw [htr]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [← hT.map_add, add_neg_cancel, hT.map_zero, mul_comm]

end L2Operator

/-- **Theorem 3** (`arXiv:2605.12695v1`, lines 63–66 / 158–161): if for a sequence of probability
measures $(\nu_j)$ on a measurable commutative additive group and some $n \in \mathbb{N}$ the
convolution-power sequence $(\nu_j^{\ast n})$ is universal for ergodic actions of $G$, then
$(\nu_j)$ itself is a universal sequence. -/
theorem isUniversalMeasureSeq_of_convolutionPower {G : Type v}
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (ν : ℕ → Measure G) [∀ j, IsProbabilityMeasure (ν j)] {n : ℕ}
    (hconv : IsUniversalMeasureSeq.{u, v} (fun j ↦ (ν j).convolutionPower n)) :
    IsUniversalMeasureSeq.{u, v} ν := by
  rw [isUniversalMeasureSeq_iff.{u, v}]
  refine ⟨inferInstance, fun {X} _ μ _ T hT herg f hf ↦ ?_⟩
  refine tendsto_l1_avg_of_forall_bdd hT (fun g M _ hg_meas hg_bdd ↦ ?_) hf
  let g₀ : X → ℝ := fun x ↦ g x - ∫ y, g y ∂μ
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable M (Eventually.of_forall hg_bdd)
  have hg₀_bdd : ∀ x : X, |g₀ x| ≤ 2 * M := fun x ↦ by
    have hint_le : |∫ y, g y ∂μ| ≤ M :=
      ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm g).trans
        (integral_mono hg_int.abs (integrable_const M) hg_bdd)).trans_eq (by simp)
    linarith [abs_sub (g x) (∫ y, g y ∂μ), hg_bdd x]
  have hg₀_lp : MemLp g₀ 2 μ :=
    MemLp.of_bound (hg_meas.sub measurable_const).aestronglyMeasurable (2 * M)
      (Eventually.of_forall hg₀_bdd)
  have hg₀_int_zero : ∫ y, g₀ y ∂μ = 0 := by simp [g₀, integral_sub hg_int (integrable_const _)]
  have havg_g₀ : ∀ (σ : Measure G) [IsProbabilityMeasure σ],
      addActionMeasureAvg σ T g₀ =ᵐ[μ] fun x ↦ addActionMeasureAvg σ T g x - ∫ y, g y ∂μ :=
    fun σ _ ↦ (addActionMeasureAvg_sub_ae (ν := σ) hT hg_int (integrable_const _)).mono
      fun x hx ↦ by rw [Pi.sub_apply, addActionMeasureAvg_const] at hx; exact hx
  have hl1_pow : Tendsto
      (fun j : ℕ ↦ ∫ x, |addActionMeasureAvg ((ν j).convolutionPower n) T g₀ x| ∂μ)
      atTop (𝓝 0) := by
    simpa [hg₀_int_zero] using hconv.tendsto_l1 hT herg (hg₀_lp.integrable one_le_two)
  let u₀ : Lp ℝ 2 μ := hg₀_lp.toLp g₀
  have hpow_of_root : ∀ {m : ℕ} {w : ℕ → ℝ}, m ≠ 0 → (∀ j, 0 ≤ w j) →
      Tendsto (fun j ↦ w j ^ m) atTop (𝓝 0) → Tendsto w atTop (𝓝 0) := fun {m w} hm hw hlim ↦ by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hlim) (ε ^ m) (pow_pos hε m)] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (hw j) m)] at hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hw j)]
    exact lt_of_pow_lt_pow_left₀ m hε.le hj
  have hpow_norm : Tendsto
      (fun j : ℕ ↦ ‖((addActionMeasureAvgCLM (ν j) hT) ^ n) u₀‖) atTop (𝓝 0) := by
    refine hpow_of_root two_ne_zero (fun _ ↦ norm_nonneg _) <|
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun j ↦ ?_) (by simpa using hl1_pow.const_mul (2 * M))
    rw [← addActionMeasureAvgCLM_convolutionPower (ν j) hT n,
      ← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcoe := (coeFn_addActionMeasureAvgCLM ((ν j).convolutionPower n) hT u₀).trans
      (addActionMeasureAvg_congr_ae hT hg₀_lp.coeFn_toLp)
    have hcongr : ∫ x, inner ℝ
        ((addActionMeasureAvgCLM ((ν j).convolutionPower n) hT u₀ : X → ℝ) x)
        ((addActionMeasureAvgCLM ((ν j).convolutionPower n) hT u₀ : X → ℝ) x) ∂μ =
        ∫ x, |addActionMeasureAvg ((ν j).convolutionPower n) T g₀ x| ^ 2 ∂μ :=
      integral_congr_ae (hcoe.mono fun _ hx ↦ by simp [inner, hx, sq])
    rw [hcongr, ← integral_const_mul]
    have havg_bdd : ∀ x : X, |addActionMeasureAvg ((ν j).convolutionPower n) T g₀ x| ≤ 2 * M :=
      fun x ↦ by
        rw [addActionMeasureAvg_def]
        exact ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
          (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const _) (Eventually.of_forall fun r ↦ hg₀_bdd (T r x)))).trans_eq (by simp)
    have hint_abs := (integrable_addActionMeasureAvg (ν := (ν j).convolutionPower n) hT
      (hg₀_lp.integrable one_le_two)).abs
    exact integral_mono (hint_abs.bdd_mul hint_abs.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using havg_bdd x)
        |>.congr (Eventually.of_forall fun x ↦ (sq _).symm))
      (hint_abs.const_mul (2 * M)) fun x ↦ by
        rw [sq, mul_comm]; exact mul_le_mul_of_nonneg_right (havg_bdd x) (abs_nonneg _)
  have h1_norm : Tendsto (fun j : ℕ ↦ ‖addActionMeasureAvgCLM (ν j) hT u₀‖) atTop (𝓝 0) := by
    refine hpow_of_root (by positivity : 2 ^ n ≠ 0) (fun _ ↦ norm_nonneg _) <|
      squeeze_zero (fun _ ↦ pow_nonneg (norm_nonneg _) _) (fun j ↦ ?_)
        (by simpa using hpow_norm.const_mul (‖u₀‖ ^ (2 ^ n - 1)))
    let σ_neg := (ν j).map Neg.neg
    have hcomm : Commute (addActionMeasureAvgCLM (ν j) hT) (addActionMeasureAvgCLM σ_neg hT) := by
      rw [Commute, SemiconjBy, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ← addActionMeasureAvgCLM_conv σ_neg (ν j) hT, ← addActionMeasureAvgCLM_conv (ν j) σ_neg hT]
      exact addActionMeasureAvgCLM_congr_measure (Measure.conv_comm σ_neg (ν j)) hT
    exact norm_pow_two_pow_le_pow (addActionMeasureAvgCLM (ν j) hT)
      (addActionMeasureAvgCLM σ_neg hT) (inner_addActionMeasureAvgCLM_eq (ν j) hT) hcomm
      (norm_addActionMeasureAvgCLM_le (ν j) hT) n u₀
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun j ↦ ?_) h1_norm
  have hcoe := (coeFn_addActionMeasureAvgCLM (ν j) hT u₀).trans
    ((addActionMeasureAvg_congr_ae hT hg₀_lp.coeFn_toLp).trans (havg_g₀ (ν j)))
  have h1 := ofReal_integral_abs_eq_eLpNorm_one
    ((integrable_addActionMeasureAvg (ν := ν j) hT hg_int).sub (integrable_const (∫ y, g y ∂μ)) :
      Integrable (fun x ↦ addActionMeasureAvg (ν j) T g x - ∫ y, g y ∂μ) μ)
  have h2 : eLpNorm (fun x ↦ addActionMeasureAvg (ν j) T g x - ∫ y, g y ∂μ) 1 μ ≤
      eLpNorm (addActionMeasureAvgCLM (ν j) hT u₀ : X → ℝ) 2 μ := by
    rw [← eLpNorm_congr_ae hcoe]; exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  have h3 : eLpNorm (addActionMeasureAvgCLM (ν j) hT u₀ : X → ℝ) 2 μ =
      ENNReal.ofReal ‖addActionMeasureAvgCLM (ν j) hT u₀‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp _).eLpNorm_lt_top.ne]
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp (h1.trans_le (h2.trans_eq h3))

private def scaleAddHom (d : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin d) →+ EuclideanSpace ℝ (Fin d) :=
  AddMonoidHom.mk' (fun r ↦ t • r) (smul_add t)

/-- **Theorem 2** (`arXiv:2605.12695v1`, line 53 / 143): if a convolution power $\nu^{\ast n}$
($n \in \mathbb{N}$) of a Borel probability measure $\nu$ on $\mathbb{R}^d$ is universal for
ergodic multiflows, then $\nu$ itself is universal. -/
theorem isUniversalMeasure_of_convolutionPower {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {n : ℕ} (hconv : IsUniversalMeasure.{u} (ν.convolutionPower n)) :
    IsUniversalMeasure.{u} ν := by
  rw [isUniversalMeasure_iff_forall_seq] at hconv ⊢
  refine ⟨inferInstance, fun t ht ↦
    isUniversalMeasureSeq_of_convolutionPower (fun j ↦ ν.map (fun r ↦ t j • r)) (n := n) ?_⟩
  have heq : (fun j ↦ (ν.map (fun r ↦ t j • r)).convolutionPower n) =
      fun j ↦ (ν.convolutionPower n).map (fun r ↦ t j • r) :=
    funext fun j ↦ (Measure.map_convolutionPower ν (scaleAddHom d (t j))
      (measurable_const_smul (t j)) n).symm
  exact heq ▸ hconv.2 t ht

/-! ### Non-Universality of Point Masses in Positive Dimension -/

/-- For $d \ge 1$, the point mass $\delta_0$ on $\mathbb{R}^d$ is not a universal measure at any
universe `u`. -/
theorem not_isUniversalMeasure_dirac_zero {d : ℕ} (hd : 1 ≤ d) :
    ¬ IsUniversalMeasure.{u} (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) := by
  intro huniv
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let X : Type u := ULift.{u} (AddCircle (1 : ℝ))
  let e : X ≃ᵐ AddCircle (1 : ℝ) := MeasurableEquiv.ulift
  let μ₀ : Measure (AddCircle (1 : ℝ)) := volume
  have : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, AddCircle.measure_univ]⟩
  let μ : Measure X := μ₀.map e.symm
  have he_mp : MeasurePreserving e μ μ₀ :=
    ⟨e.measurable, by rw [Measure.map_map e.measurable e.symm.measurable]; simp⟩
  have he_symm_mp : MeasurePreserving e.symm μ₀ μ := ⟨e.symm.measurable, rfl⟩
  let π : EuclideanSpace ℝ (Fin d) →+ AddCircle (1 : ℝ) :=
    (QuotientAddGroup.mk' _).comp
      { toFun := fun r ↦ r ⟨0, by omega⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hπ_meas : Measurable π :=
    (AddCircle.continuous_mk' (1 : ℝ)).measurable.comp ((PiLp.continuous_apply 2 _ _).measurable)
  have hπ_surj : Surjective π := fun z ↦ by
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨WithLp.toLp 2 (fun _ ↦ c), rfl⟩
  let T₀ : AddCircle (1 : ℝ) → X → X := fun a x ↦ e.symm (a + e x)
  have hT₀_mp : IsMeasurePreservingAddAction T₀ μ :=
    ⟨fun x ↦ by simp [T₀], fun a b x ↦ by simp [T₀, add_assoc],
      e.symm.measurable.comp (measurable_add.comp (measurable_fst.prodMk
        (e.measurable.comp measurable_snd))),
      fun a ↦ he_symm_mp.comp ((measurePreserving_add_left μ₀ a).comp he_mp)⟩
  have hT₀_erg : IsErgodicAddAction T₀ μ := by
    rw [isErgodicAddAction_def]; intro s hs
    rw [measurableSet_addActionInvariantSigma_iff] at hs
    obtain ⟨hs, hinv⟩ := hs
    let s₀ : Set (AddCircle (1 : ℝ)) := e.symm ⁻¹' s
    have hs₀_meas : MeasurableSet s₀ := hs.preimage e.symm.measurable
    have hs₀_pre : e ⁻¹' s₀ = s := by ext x; change e.symm (e x) ∈ s ↔ x ∈ s; simp
    have hs₀_inv : ∀ a : AddCircle (1 : ℝ), μ₀ (s₀ ∆ ((a + ·) ⁻¹' s₀)) = 0 := fun a ↦ by
      have hpre : e ⁻¹' (s₀ ∆ ((a + ·) ⁻¹' s₀)) = s ∆ (T₀ a ⁻¹' s) := by
        ext x; simp only [mem_preimage, mem_symmDiff, s₀, T₀, MeasurableEquiv.symm_apply_apply]
      rw [← he_mp.measure_preimage (hs₀_meas.symmDiff
        (hs₀_meas.preimage (measurable_const_add a))).nullMeasurableSet, hpre]
      exact hinv a
    have herg₀ : IsErgodicAddAction (fun (a : AddCircle (1 : ℝ)) (z : AddCircle (1 : ℝ)) ↦ a + z)
        μ₀ := (ergodicVAdd_iff_isErgodicAddAction (AddCircle (1 : ℝ))).mp inferInstance
    rw [isErgodicAddAction_def] at herg₀
    rcases herg₀ (measurableSet_addActionInvariantSigma_iff.mpr ⟨hs₀_meas, hs₀_inv⟩) with h0 | h1
    · left; rw [← hs₀_pre, he_mp.measure_preimage hs₀_meas.nullMeasurableSet]; exact h0
    · right
      have hs₀_compl : e ⁻¹' s₀ᶜ = sᶜ := by rw [preimage_compl, hs₀_pre]
      rw [← hs₀_compl, he_mp.measure_preimage hs₀_meas.compl.nullMeasurableSet]; exact h1
  let T : EuclideanSpace ℝ (Fin d) → X → X := T₀ ∘ π
  have hT_mp : IsMeasurePreservingAddAction T μ := hT₀_mp.comp_addMonoidHom hπ_meas
  have hT_erg : IsErgodicAddAction T μ := by
    rw [isErgodicAddAction_def, addActionInvariantSigma_comp_of_surjective hπ_surj]; exact hT₀_erg
  let B : Set (AddCircle (1 : ℝ)) := Metric.ball 0 (1 / 4)
  have hB_vol : μ₀ B = ENNReal.ofReal (1 / 2) := by
    rw [← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall]; norm_num
  let f₀ : AddCircle (1 : ℝ) → ℝ := B.indicator (fun _ ↦ 1)
  let f : X → ℝ := f₀ ∘ e
  have hf_meas : Measurable f :=
    (measurable_const.indicator Metric.isOpen_ball.measurableSet).comp e.measurable
  have hf_int : Integrable f μ := Integrable.of_bound hf_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by by_cases hx : e x ∈ B <;> simp [f, f₀, hx])
  have hint_f : ∫ y, f y ∂μ = 1 / 2 := by
    have htr := integral_map e.measurable.aemeasurable (μ := μ) (f := f₀)
      (measurable_const.indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable
    rw [he_mp.map_eq] at htr; change ∫ y, f₀ (e y) ∂μ = 1 / 2
    rw [← htr, integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, Measure.real,
      hB_vol, smul_eq_mul, mul_one, ENNReal.toReal_ofReal (by norm_num)]
  have hconst_err : ∀ t : ℝ,
      ∫ x, |dilatedMeasureAvg (Measure.dirac 0) T t f x - ∫ y, f y ∂μ| ∂μ = 1 / 2 := fun t ↦ by
    have havg : ∀ x : X, dilatedMeasureAvg (Measure.dirac 0) T t f x = f x := fun x ↦ by
      rw [dilatedMeasureAvg_def, integral_dirac' (fun r ↦ f (T (t • r) x)) 0
        (hf_meas.comp (hT_mp.measurable_uncurry.comp
          ((measurable_const_smul t).prodMk measurable_const))).stronglyMeasurable,
        smul_zero, hT_mp.map_zero]
    have habs : ∀ x : X, |f x - 1 / 2| = 1 / 2 := fun x ↦ by
      by_cases hx : e x ∈ B
      · simp [f, f₀, hx]; norm_num
      · simp [f, f₀, hx]
    simp_rw [havg, hint_f, habs, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      one_smul]
  have hlim := huniv.tendsto_l1 hT_mp hT_erg hf_int
  simp_rw [hconst_err] at hlim
  linarith [tendsto_nhds_unique hlim tendsto_const_nhds]

/-- On $\mathbb{R}^d$, the point mass $\delta_0$ is universal iff $d = 0$. -/
theorem isUniversalMeasure_dirac_zero_iff {d : ℕ} :
    IsUniversalMeasure.{u} (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) ↔ d = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun _ ↦ rfl, fun _ ↦ isUniversalMeasure_of_absolutelyContinuous _ ?_⟩
    rw [volume_euclideanSpace_eq_dirac]
  · exact ⟨fun h ↦ False.elim (not_isUniversalMeasure_dirac_zero hd h), fun h ↦ by omega⟩

/-- The constant point-mass sequence $\nu_j = \delta_0$ on $\mathbb{Z}$ is not a universal measure
sequence. -/
theorem not_isUniversalMeasureSeq_dirac_zero :
    ¬ IsUniversalMeasureSeq.{0, 0} (fun _ : ℕ ↦ Measure.dirac (0 : ℤ)) := by
  intro huniv
  let f : Fin 2 → ℝ := fun x ↦ if x = 1 then 1 else 0
  have hf_int : Integrable f finTwoFlipProb :=
    Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by fin_cases x <;> simp [f])
  have hint : ∫ y, f y ∂finTwoFlipProb = 1 / 2 := by
    rw [finTwoFlipProb_def, integral_smul_measure, smul_eq_mul, integral_count]; simp [f]
  have herr : ∀ j : ℕ, ∫ x, |addActionMeasureAvg (Measure.dirac (0 : ℤ)) finTwoFlipAction f x -
      ∫ y, f y ∂finTwoFlipProb| ∂finTwoFlipProb = 1 / 2 := fun _ ↦ by
    have havg : ∀ x : Fin 2,
        addActionMeasureAvg (Measure.dirac (0 : ℤ)) finTwoFlipAction f x = f x := fun x ↦ by
      rw [addActionMeasureAvg_dirac 0 _ _ _ (measurable_of_countable _).stronglyMeasurable,
        isMeasurePreservingAddAction_finTwoFlip.map_zero]
    have habs : ∀ x : Fin 2, |f x - 1 / 2| = 1 / 2 := fun x ↦ by
      fin_cases x
      · simp [f]
      · simp [f]; norm_num
    simp_rw [havg, hint, habs, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      one_smul]
  have hlim := huniv.tendsto_l1 isMeasurePreservingAddAction_finTwoFlip
    isErgodicAddAction_finTwoFlip hf_int
  rw [funext herr] at hlim
  linarith [tendsto_nhds_unique hlim tendsto_const_nhds]

end ConvolutionPowers

end Papers.arxiv_2605_12695
