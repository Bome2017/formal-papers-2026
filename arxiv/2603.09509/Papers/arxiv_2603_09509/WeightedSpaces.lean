module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, A. Habbal, M. Jahid, L.
   Maniar, A. Ratnani, "Backward problem for a degenerate viscous Hamilton-Jacobi equation:
   stability and numerical identification", arXiv:2603.09509v1, https://arxiv.org/abs/2603.09509v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Degenerate Weighted Lebesgue and First-Order Sobolev Spaces

Weighted Lebesgue and first-order Sobolev spaces $L^2_{1/a}(0,1)$ and $H^1_{1/a}(0,1)$ under
Assumption I from Sections 1–2 of `arXiv:2603.09509`, together with continuous embeddings into
$L^2(0,1)$, boundary traces, Hardy/Poincaré inequalities, completeness, and test-function density.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_09509

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal Topology InnerProductSpace Distributions

/-! ### Domain and Assumption I -/

/-- The spatial domain $\Omega = (0, 1)$. -/
abbrev omega01 : Opens ℝ := ⟨Set.Ioo 0 1, isOpen_Ioo⟩

@[simp]
theorem coe_omega01 : (omega01 : Set ℝ) = Set.Ioo 0 1 := rfl

/-- Assumption I (`Identication_HJ.tex:106-111`): `a ∈ C([0,1])`, `a(x) > 0` on `(0,1)`, and
`a(0) = a(1) = 0`. -/
structure IsDegenerateWeight (a : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn a (Set.Icc 0 1)
  pos : ∀ x ∈ Set.Ioo 0 1, 0 < a x
  zero_left : a 0 = 0
  zero_right : a 1 = 0

theorem isDegenerateWeight_iff (a : ℝ → ℝ) :
    IsDegenerateWeight a ↔
      ContinuousOn a (Set.Icc 0 1) ∧ (∀ x ∈ Set.Ioo 0 1, 0 < a x) ∧ a 0 = 0 ∧ a 1 = 0 :=
  ⟨fun h ↦ ⟨h.continuousOn, h.pos, h.zero_left, h.zero_right⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

namespace IsDegenerateWeight

theorem nonneg {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    ∀ x ∈ Set.Icc 0 1, 0 ≤ a x := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | h0
  · rw [ha.zero_left]
  · rcases eq_or_lt_of_le hx.2 with rfl | h1
    · rw [ha.zero_right]
    · exact (ha.pos x ⟨h0, h1⟩).le

theorem exists_pos_max {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Set.Icc 0 1, a x ≤ M := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, left_mem_Icc.mpr zero_le_one⟩ : (Set.Icc (0 : ℝ) 1).Nonempty) ha.continuousOn
  have hmid : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hmid_pos : 0 < a (1 / 2) := ha.pos (1 / 2) ⟨by norm_num, by norm_num⟩
  exact ⟨a x₀, lt_of_lt_of_le hmid_pos (hx₀ hmid), fun x hx ↦ hx₀ hx⟩

theorem exists_pos_minOn_Icc {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) (hd : d < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Icc c d, δ ≤ a x := by
  have hsub : Set.Icc c d ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc hc.le hd.le
  obtain ⟨x₀, hx₀mem, hx₀⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hcd) (ha.continuousOn.mono hsub)
  refine ⟨a x₀, ha.pos x₀ ⟨lt_of_lt_of_le hc hx₀mem.1, lt_of_le_of_lt hx₀mem.2 hd⟩,
    fun x hx ↦ hx₀ hx⟩

theorem aemeasurable_inv {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    AEMeasurable (fun x ↦ (a x)⁻¹) (volume.restrict (Set.Ioo 0 1)) :=
  (ha.continuousOn.mono Set.Ioo_subset_Icc_self).inv₀
    (fun x hx ↦ (ha.pos x hx).ne') |>.aemeasurable measurableSet_Ioo

end IsDegenerateWeight

/-! ### The weighted space $L^2_{1/a}(0,1)$ -/

/-- The weighted Lebesgue measure `(a x)⁻¹ dx` on `(0, 1)`. -/
def invWeightMeasure (a : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo 0 1)).withDensity (fun x ↦ ENNReal.ofReal (a x)⁻¹)

theorem invWeightMeasure_def (a : ℝ → ℝ) :
    invWeightMeasure a =
      (volume.restrict (Set.Ioo 0 1)).withDensity (fun x ↦ ENNReal.ofReal (a x)⁻¹) := by
  unfold invWeightMeasure; rfl

/-- The weighted Hilbert space $L^2_{1/a}(0,1)$. -/
abbrev L2InvWeight (a : ℝ → ℝ) := MeasureTheory.Lp ℝ 2 (invWeightMeasure a)

theorem invWeightMeasure_absolutelyContinuous (a : ℝ → ℝ) :
    invWeightMeasure a ≪ volume.restrict (Set.Ioo 0 1) := by
  rw [invWeightMeasure_def]
  exact withDensity_absolutelyContinuous _ _

theorem IsDegenerateWeight.volume_restrict_absolutelyContinuous {a : ℝ → ℝ}
    (ha : IsDegenerateWeight a) :
    volume.restrict (Set.Ioo 0 1) ≪ invWeightMeasure a := by
  intro s hs
  obtain ⟨t, hst, htmeas, ht0⟩ := exists_measurable_superset_of_null hs
  have ht0' : ∫⁻ x in t, ENNReal.ofReal (a x)⁻¹ ∂(volume.restrict (Set.Ioo 0 1)) = 0 := by
    unfold invWeightMeasure at ht0
    rwa [← withDensity_apply _ htmeas]
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (a x)⁻¹)
      ((volume.restrict (Set.Ioo 0 1)).restrict t) :=
    (ENNReal.continuous_ofReal.measurable.comp_aemeasurable ha.aemeasurable_inv).restrict
  have hae : (fun x ↦ ENNReal.ofReal (a x)⁻¹) =ᵐ[(volume.restrict (Set.Ioo 0 1)).restrict t] 0 :=
    (lintegral_eq_zero_iff' hmeas).mp ht0'
  have hpos : ∀ᵐ x ∂((volume.restrict (Set.Ioo 0 1)).restrict t),
      0 < ENNReal.ofReal (a x)⁻¹ := by
    rw [Measure.restrict_restrict htmeas]
    filter_upwards [ae_restrict_mem (htmeas.inter measurableSet_Ioo)] with x hx
    exact ENNReal.ofReal_pos.mpr (inv_pos.mpr (ha.pos x hx.2))
  have hzero_t : (volume.restrict (Set.Ioo 0 1)) t = 0 := by
    rw [← Measure.restrict_apply_univ t]
    have hnone : ∀ᵐ x ∂((volume.restrict (Set.Ioo 0 1)).restrict t), False := by
      filter_upwards [hae, hpos] with x hx1 hx2
      simp only [Pi.zero_apply] at hx1
      exact (hx1 ▸ hx2).false
    simpa using ae_iff.mp hnone
  exact measure_mono_null hst hzero_t

theorem IsDegenerateWeight.ae_invWeightMeasure_iff {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {P : ℝ → Prop} :
    (∀ᵐ x ∂invWeightMeasure a, P x) ↔ ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), P x :=
  ⟨fun h ↦ ha.volume_restrict_absolutelyContinuous.ae_le h,
   fun h ↦ (invWeightMeasure_absolutelyContinuous a).ae_le h⟩

theorem IsDegenerateWeight.smul_volume_restrict_le {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {M : ℝ} (hM : ∀ x ∈ Set.Icc 0 1, a x ≤ M) :
    ENNReal.ofReal M⁻¹ • volume.restrict (Set.Ioo 0 1) ≤ invWeightMeasure a := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  unfold invWeightMeasure
  rw [withDensity_apply _ hs]
  have hconst : ENNReal.ofReal M⁻¹ * (volume.restrict (Set.Ioo 0 1)) s =
      ∫⁻ _ in s, ENNReal.ofReal M⁻¹ ∂(volume.restrict (Set.Ioo 0 1)) := by
    rw [setLIntegral_const]
  rw [hconst]
  exact setLIntegral_mono_ae' hs (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx _
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ (ha.pos x hx) (hM x (Ioo_subset_Icc_self hx))))

private theorem integral_invWeightMeasure {a : ℝ → ℝ} (g : ℝ → ℝ) :
    ∫ x, g x ∂(invWeightMeasure a) =
      ∫ x, g x ∂((volume.restrict (Set.Ioo 0 1)).withDensity
        (fun x ↦ ENNReal.ofReal (a x)⁻¹)) := by
  unfold invWeightMeasure
  rfl

theorem IsDegenerateWeight.inner_eq_integral {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (u v : L2InvWeight a) :
    ⟪u, v⟫_ℝ = ∫ x in Set.Ioo 0 1, u x * v x / a x := by
  rw [MeasureTheory.L2.inner_def, integral_invWeightMeasure]
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (a x)⁻¹) (volume.restrict (Set.Ioo 0 1)) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable ha.aemeasurable_inv
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards with x hx
  have hnonneg : 0 ≤ (a x)⁻¹ := (inv_pos.mpr (ha.pos x hx)).le
  rw [ENNReal.toReal_ofReal hnonneg, smul_eq_mul, real_inner_eq_re_inner, RCLike.re_to_real]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem IsDegenerateWeight.norm_sq_eq_integral {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (u : L2InvWeight a) :
    ‖u‖ ^ 2 = ∫ x in Set.Ioo 0 1, (u x) ^ 2 / a x := by
  rw [← real_inner_self_eq_norm_sq, ha.inner_eq_integral]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards with x _
  ring

theorem IsDegenerateWeight.eLpNorm_volume_le {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {M : ℝ} (_hMpos : 0 < M) (hM : ∀ x ∈ Set.Icc 0 1, a x ≤ M) (u : L2InvWeight a) :
    (ENNReal.ofReal M⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal *
        eLpNorm (u : ℝ → ℝ) 2 (volume.restrict (Set.Ioo 0 1)) ≤
      ‖u‖ₑ := by
  have haes : AEStronglyMeasurable (u : ℝ → ℝ) (volume.restrict (Set.Ioo 0 1)) :=
    (Lp.aestronglyMeasurable u).mono_ac ha.volume_restrict_absolutelyContinuous
  have hmono : eLpNorm (u : ℝ → ℝ) 2 (ENNReal.ofReal M⁻¹ • volume.restrict (Set.Ioo 0 1)) ≤
      eLpNorm (u : ℝ → ℝ) 2 (invWeightMeasure a) :=
    eLpNorm_mono_measure (u : ℝ → ℝ) (ha.smul_volume_restrict_le hM)
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num) (u : ℝ → ℝ) _ haes, smul_eq_mul] at hmono
  exact hmono.trans_eq (Lp.eNorm_def u).symm

theorem IsDegenerateWeight.memLp_two_of_L2InvWeight {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (u : L2InvWeight a) :
    MemLp (u : ℝ → ℝ) 2 (volume.restrict (Set.Ioo 0 1)) := by
  obtain ⟨M, hMpos, hM⟩ := ha.exists_pos_max
  have hbound : (ENNReal.ofReal M⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal *
      eLpNorm (u : ℝ → ℝ) 2 (volume.restrict (Set.Ioo 0 1)) < ⊤ :=
    (ha.eLpNorm_volume_le hMpos hM u).trans_lt eNorm_lt_top
  have hcpow : (ENNReal.ofReal M⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr hMpos)) ENNReal.ofReal_ne_top).ne'
  rw [MemLp, lt_top_iff_ne_top]
  intro htop
  rw [htop, ENNReal.mul_top hcpow] at hbound
  exact (lt_irrefl ⊤) hbound

/-- Canonical continuous embedding $L^2_{1/a}(0,1) \hookrightarrow L^2(0,1)$. -/
def L2InvWeight.toL2 {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    L2InvWeight a →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  let M := Classical.choose ha.exists_pos_max
  have hM := Classical.choose_spec ha.exists_pos_max
  LinearMap.mkContinuous
    ({ toFun := fun u ↦ MemLp.toLp (u : ℝ → ℝ) (ha.memLp_two_of_L2InvWeight u)
       map_add' := fun u v ↦ Lp.ext (by
         filter_upwards [(ha.memLp_two_of_L2InvWeight (u + v)).coeFn_toLp,
           (ha.memLp_two_of_L2InvWeight u).coeFn_toLp,
           (ha.memLp_two_of_L2InvWeight v).coeFn_toLp,
           ha.volume_restrict_absolutelyContinuous.ae_le (Lp.coeFn_add u v),
           Lp.coeFn_add (MemLp.toLp (u : ℝ → ℝ) (ha.memLp_two_of_L2InvWeight u))
             (MemLp.toLp (v : ℝ → ℝ) (ha.memLp_two_of_L2InvWeight v))] with x h1 h2 h3 h4 h5
         simp only [Pi.add_apply] at h4 h5 ⊢
         rw [h1, h4, h5, h2, h3])
       map_smul' := fun c u ↦ Lp.ext (by
         filter_upwards [(ha.memLp_two_of_L2InvWeight (c • u)).coeFn_toLp,
           (ha.memLp_two_of_L2InvWeight u).coeFn_toLp,
           ha.volume_restrict_absolutelyContinuous.ae_le (Lp.coeFn_smul c u),
           Lp.coeFn_smul c (MemLp.toLp (u : ℝ → ℝ) (ha.memLp_two_of_L2InvWeight u))]
           with x h1 h2 h3 h4
         simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h3 h4 ⊢
         rw [h1, h3, h4, h2]) } :
       L2InvWeight a →ₗ[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (Real.sqrt M) fun u ↦ by
      have hbound := ha.eLpNorm_volume_le hM.1 hM.2 u
      have hreal := ENNReal.toReal_mono eNorm_ne_top hbound
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (inv_pos.mpr hM.1).le,
        show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_inv, toReal_eNorm,
        ← Lp.norm_toLp (u : ℝ → ℝ) (ha.memLp_two_of_L2InvWeight u)] at hreal
      change (Real.sqrt M)⁻¹ * ‖MemLp.toLp (u : ℝ → ℝ) (ha.memLp_two_of_L2InvWeight u)‖ ≤
        ‖u‖ at hreal
      have hinv := (inv_mul_le_iff₀ (Real.sqrt_pos.mpr hM.1)).mp hreal
      simpa [M] using hinv

theorem L2InvWeight.toL2_ae_eq {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (u : L2InvWeight a) :
    (L2InvWeight.toL2 ha u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)] u := by
  unfold L2InvWeight.toL2
  exact (ha.memLp_two_of_L2InvWeight u).coeFn_toLp

theorem L2InvWeight.toL2_injective {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    Function.Injective (L2InvWeight.toL2 ha) := by
  intro u v huv
  apply Lp.ext
  change ∀ᵐ x ∂invWeightMeasure a, (u : ℝ → ℝ) x = (v : ℝ → ℝ) x
  rw [ha.ae_invWeightMeasure_iff]
  have h1 := L2InvWeight.toL2_ae_eq ha u
  have h2 := L2InvWeight.toL2_ae_eq ha v
  filter_upwards [h1, h2] with x hx1 hx2
  rw [← hx1, huv, hx2]

theorem L2InvWeight.norm_toL2_le {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {M : ℝ} (hMpos : 0 < M) (hM : ∀ x ∈ Set.Icc 0 1, a x ≤ M) (u : L2InvWeight a) :
    ‖L2InvWeight.toL2 ha u‖ ≤ Real.sqrt M * ‖u‖ := by
  have hbound := ha.eLpNorm_volume_le hMpos hM u
  have hreal := ENNReal.toReal_mono eNorm_ne_top hbound
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (inv_pos.mpr hMpos).le,
    show (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
    Real.sqrt_inv, toReal_eNorm] at hreal
  have hnorm : ‖L2InvWeight.toL2 ha u‖ =
      (eLpNorm (u : ℝ → ℝ) 2 (volume.restrict (Set.Ioo 0 1))).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (L2InvWeight.toL2_ae_eq ha u)]
  rw [← hnorm] at hreal
  exact (inv_mul_le_iff₀ (Real.sqrt_pos.mpr hMpos)).mp hreal

/-! ### The weighted Sobolev space $H^1_{1/a}(0,1)$ -/

/-- Ambient $L^2$-jet space carrying the $H^1_{1/a}(0,1)$ inner product and norm. -/
abbrev H1InvJet (a : ℝ → ℝ) :=
  WithLp 2 (L2InvWeight a × Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))

/-- The subspace $H^1_{1/a}(0,1) = L^2_{1/a}(0,1) \cap H^1_0(0,1)$ inside `H1InvJet a`. -/
def h1InvWeightSubmodule (a : ℝ → ℝ) : Submodule ℝ (H1InvJet a) where
  carrier := { z | ∃ w : TauCeti.W1p0 volume omega01 2,
    (z.fst : ℝ → ℝ) =ᵐ[invWeightMeasure a]
      TauCeti.W1p.value (w : TauCeti.W1p volume omega01 2) ∧
    TauCeti.W1p.gradient (w : TauCeti.W1p volume omega01 2) = z.snd }
  zero_mem' := ⟨0, by
    refine ⟨?_, ?_⟩
    · have h0 : ((0 : L2InvWeight a) : ℝ → ℝ) =ᵐ[invWeightMeasure a] 0 := Lp.coeFn_zero _ _ _
      have h1 : (TauCeti.W1p.value ((0 : TauCeti.W1p0 volume omega01 2) :
          TauCeti.W1p volume omega01 2) : ℝ → ℝ) =ᵐ[invWeightMeasure a] 0 := by
        rw [show ((0 : TauCeti.W1p0 volume omega01 2) : TauCeti.W1p volume omega01 2) = 0 from rfl,
          ← TauCeti.W1p.valueL_apply, map_zero]
        exact (invWeightMeasure_absolutelyContinuous a).ae_le (Lp.coeFn_zero _ _ _)
      exact h0.trans h1.symm
    · rw [show ((0 : TauCeti.W1p0 volume omega01 2) : TauCeti.W1p volume omega01 2) = 0 from rfl,
        ← TauCeti.W1p.gradientL_apply, map_zero]
      rfl⟩
  add_mem' := by
    rintro z₁ z₂ ⟨w₁, hw1v, hw1g⟩ ⟨w₂, hw2v, hw2g⟩
    refine ⟨w₁ + w₂, ?_, ?_⟩
    · have ha1 : ((z₁ + z₂).fst : ℝ → ℝ) =ᵐ[invWeightMeasure a] (z₁.fst : ℝ → ℝ) +
          (z₂.fst : ℝ → ℝ) := Lp.coeFn_add z₁.fst z₂.fst
      have ha2 : (TauCeti.W1p.value ((w₁ + w₂ : TauCeti.W1p0 volume omega01 2) :
          TauCeti.W1p volume omega01 2) : ℝ → ℝ) =ᵐ[invWeightMeasure a]
          (TauCeti.W1p.value (w₁ : TauCeti.W1p volume omega01 2) : ℝ → ℝ) +
          (TauCeti.W1p.value (w₂ : TauCeti.W1p volume omega01 2) : ℝ → ℝ) :=
        (invWeightMeasure_absolutelyContinuous a).ae_le
          (TauCeti.W1p.value_add_ae (w₁ : TauCeti.W1p volume omega01 2)
            (w₂ : TauCeti.W1p volume omega01 2))
      filter_upwards [ha1, ha2, hw1v, hw2v] with x hx1 hx2 hv1 hv2
      simp only [Pi.add_apply] at hx1 hx2 ⊢
      rw [hx1, hx2, hv1, hv2]
    · change TauCeti.W1p.gradient ((w₁ : TauCeti.W1p volume omega01 2) +
          (w₂ : TauCeti.W1p volume omega01 2)) = z₁.snd + z₂.snd
      rw [TauCeti.W1p.gradient_add, hw1g, hw2g]
  smul_mem' := by
    rintro c z ⟨w, hwv, hwg⟩
    refine ⟨c • w, ?_, ?_⟩
    · have hs1 : ((c • z).fst : ℝ → ℝ) =ᵐ[invWeightMeasure a] c • (z.fst : ℝ → ℝ) :=
        Lp.coeFn_smul c z.fst
      have hs2 : (TauCeti.W1p.value ((c • w : TauCeti.W1p0 volume omega01 2) :
          TauCeti.W1p volume omega01 2) : ℝ → ℝ) =ᵐ[invWeightMeasure a]
          c • (TauCeti.W1p.value (w : TauCeti.W1p volume omega01 2) : ℝ → ℝ) :=
        (invWeightMeasure_absolutelyContinuous a).ae_le
          (TauCeti.W1p.value_smul_ae c (w : TauCeti.W1p volume omega01 2))
      filter_upwards [hs1, hs2, hwv] with x hx1 hx2 hv
      simp only [Pi.smul_apply, smul_eq_mul] at hx1 hx2 ⊢
      rw [hx1, hx2, hv]
    · rw [show ((c • w : TauCeti.W1p0 volume omega01 2) : TauCeti.W1p volume omega01 2) =
          c • (w : TauCeti.W1p volume omega01 2) from rfl,
        ← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply, hwg]
      rfl

/-- The weighted Sobolev space $H^1_{1/a}(0,1)$. -/
def H1InvWeight (a : ℝ → ℝ) : Type := h1InvWeightSubmodule a

instance (a : ℝ → ℝ) : NormedAddCommGroup (H1InvWeight a) :=
  inferInstanceAs (NormedAddCommGroup (h1InvWeightSubmodule a))

instance (a : ℝ → ℝ) : InnerProductSpace ℝ (H1InvWeight a) :=
  inferInstanceAs (InnerProductSpace ℝ (h1InvWeightSubmodule a))

namespace H1InvWeight

/-- Projection $H^1_{1/a}(0,1) \to L^2_{1/a}(0,1)$. -/
def toL2InvL {a : ℝ → ℝ} : H1InvWeight a →L[ℝ] L2InvWeight a :=
  (WithLp.fstL 2 ℝ (L2InvWeight a) (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))).comp
    (h1InvWeightSubmodule a).subtypeL

/-- Underlying $L^2_{1/a}(0,1)$ element of `u : H1InvWeight a`. -/
def toL2Inv {a : ℝ → ℝ} (u : H1InvWeight a) : L2InvWeight a := toL2InvL u

@[simp]
theorem toL2InvL_apply {a : ℝ → ℝ} (u : H1InvWeight a) : toL2InvL u = u.toL2Inv := by
  unfold toL2Inv; rfl

/-- Spatial derivative map $u \mapsto u_x \in L^2(0,1)$ on $H^1_{1/a}(0,1)$. -/
def derivL {a : ℝ → ℝ} : H1InvWeight a →L[ℝ] Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (WithLp.sndL 2 ℝ (L2InvWeight a) (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))).comp
    (h1InvWeightSubmodule a).subtypeL

/-- Weak spatial derivative $u_x \in L^2(0,1)$ of `u : H1InvWeight a`. -/
def deriv {a : ℝ → ℝ} (u : H1InvWeight a) : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  derivL u

@[simp]
theorem derivL_apply {a : ℝ → ℝ} (u : H1InvWeight a) : derivL u = u.deriv := by
  unfold deriv; rfl

@[simp]
theorem toL2Inv_zero {a : ℝ → ℝ} : (0 : H1InvWeight a).toL2Inv = 0 := by
  rw [← toL2InvL_apply, map_zero]

@[simp]
theorem deriv_zero {a : ℝ → ℝ} : (0 : H1InvWeight a).deriv = 0 := by
  rw [← derivL_apply, map_zero]

@[simp]
theorem toL2Inv_add {a : ℝ → ℝ} (u v : H1InvWeight a) :
    (u + v).toL2Inv = u.toL2Inv + v.toL2Inv := by
  rw [← toL2InvL_apply, ← toL2InvL_apply, ← toL2InvL_apply, map_add]

@[simp]
theorem deriv_add {a : ℝ → ℝ} (u v : H1InvWeight a) :
    (u + v).deriv = u.deriv + v.deriv := by
  rw [← derivL_apply, ← derivL_apply, ← derivL_apply, map_add]

@[simp]
theorem toL2Inv_sub {a : ℝ → ℝ} (u v : H1InvWeight a) :
    (u - v).toL2Inv = u.toL2Inv - v.toL2Inv := by
  rw [← toL2InvL_apply, ← toL2InvL_apply, ← toL2InvL_apply, map_sub]

@[simp]
theorem deriv_sub {a : ℝ → ℝ} (u v : H1InvWeight a) :
    (u - v).deriv = u.deriv - v.deriv := by
  rw [← derivL_apply, ← derivL_apply, ← derivL_apply, map_sub]

@[simp]
theorem toL2Inv_smul {a : ℝ → ℝ} (c : ℝ) (u : H1InvWeight a) :
    (c • u).toL2Inv = c • u.toL2Inv := by
  rw [← toL2InvL_apply, ← toL2InvL_apply, map_smul]

@[simp]
theorem deriv_smul {a : ℝ → ℝ} (c : ℝ) (u : H1InvWeight a) :
    (c • u).deriv = c • u.deriv := by
  rw [← derivL_apply, ← derivL_apply, map_smul]

theorem norm_sq_eq {a : ℝ → ℝ} (u : H1InvWeight a) :
    ‖u‖ ^ 2 = ‖u.toL2Inv‖ ^ 2 + ‖u.deriv‖ ^ 2 := by
  let u' : h1InvWeightSubmodule a := u
  let z : H1InvJet a := u'
  have h1 : u.toL2Inv = z.ofLp.1 := by unfold toL2Inv toL2InvL; rfl
  have h2 : u.deriv = z.ofLp.2 := by unfold deriv derivL; rfl
  rw [h1, h2]
  exact WithLp.prod_norm_sq_eq_of_L2 z

theorem inner_eq {a : ℝ → ℝ} (u v : H1InvWeight a) :
    ⟪u, v⟫_ℝ = ⟪u.toL2Inv, v.toL2Inv⟫_ℝ + ⟪u.deriv, v.deriv⟫_ℝ := by
  let u' : h1InvWeightSubmodule a := u
  let v' : h1InvWeightSubmodule a := v
  let zu : H1InvJet a := u'
  let zv : H1InvJet a := v'
  have h1u : u.toL2Inv = zu.ofLp.1 := by unfold toL2Inv toL2InvL; rfl
  have h2u : u.deriv = zu.ofLp.2 := by unfold deriv derivL; rfl
  have h1v : v.toL2Inv = zv.ofLp.1 := by unfold toL2Inv toL2InvL; rfl
  have h2v : v.deriv = zv.ofLp.2 := by unfold deriv derivL; rfl
  rw [h1u, h2u, h1v, h2v]
  exact WithLp.prod_inner_apply zu zv

theorem norm_toL2Inv_le {a : ℝ → ℝ} (u : H1InvWeight a) : ‖u.toL2Inv‖ ≤ ‖u‖ := by
  rw [← Real.sqrt_sq (norm_nonneg u.toL2Inv), ← Real.sqrt_sq (norm_nonneg u)]
  exact Real.sqrt_le_sqrt (by rw [norm_sq_eq]; linarith [sq_nonneg ‖u.deriv‖])

theorem norm_deriv_le {a : ℝ → ℝ} (u : H1InvWeight a) : ‖u.deriv‖ ≤ ‖u‖ := by
  rw [← Real.sqrt_sq (norm_nonneg u.deriv), ← Real.sqrt_sq (norm_nonneg u)]
  exact Real.sqrt_le_sqrt (by rw [norm_sq_eq]; linarith [sq_nonneg ‖u.toL2Inv‖])

@[ext]
theorem ext {a : ℝ → ℝ} {u v : H1InvWeight a}
    (h1 : u.toL2Inv = v.toL2Inv) (h2 : u.deriv = v.deriv) : u = v := by
  let u' : h1InvWeightSubmodule a := u
  let v' : h1InvWeightSubmodule a := v
  change u' = v'
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  have h1' : (u' : H1InvJet a).ofLp.1 = (v' : H1InvJet a).ofLp.1 := by
    change u.toL2Inv = v.toL2Inv
    exact h1
  have h2' : (u' : H1InvJet a).ofLp.2 = (v' : H1InvJet a).ofLp.2 := by
    change u.deriv = v.deriv
    exact h2
  exact Prod.ext h1' h2'

/-- Underlying `TauCeti.W1p0` witness of `u : H1InvWeight a`. -/
def toW1p0 {a : ℝ → ℝ} (u : H1InvWeight a) : TauCeti.W1p0 volume omega01 2 :=
  Classical.choose (u : h1InvWeightSubmodule a).property

theorem toW1p0_value_ae_eq {a : ℝ → ℝ} (u : H1InvWeight a) :
    (u.toL2Inv : ℝ → ℝ) =ᵐ[invWeightMeasure a]
      TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume omega01 2) :=
  (Classical.choose_spec (u : h1InvWeightSubmodule a).property).1

theorem toW1p0_gradient {a : ℝ → ℝ} (u : H1InvWeight a) :
    TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume omega01 2) = u.deriv :=
  (Classical.choose_spec (u : h1InvWeightSubmodule a).property).2

theorem toW1p0_eq_of_gradient {a : ℝ → ℝ} {u : H1InvWeight a}
    {w : TauCeti.W1p0 volume omega01 2}
    (hg : TauCeti.W1p.gradient (w : TauCeti.W1p volume omega01 2) = u.deriv) :
    w = u.toW1p0 := by
  apply Subtype.ext
  apply TauCeti.W1p.ext
  · apply Lp.ext
    have h1 := TauCeti.W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule w.property
    have h2 := TauCeti.W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule
      u.toW1p0.property
    rw [hg, ← u.toW1p0_gradient] at h1
    exact h1.trans h2.symm
  · rw [hg, u.toW1p0_gradient]

theorem toW1p0_add {a : ℝ → ℝ} (u v : H1InvWeight a) :
    (u + v).toW1p0 = u.toW1p0 + v.toW1p0 := by
  symm
  apply toW1p0_eq_of_gradient
  change TauCeti.W1p.gradient ((u.toW1p0 : TauCeti.W1p volume omega01 2) +
    (v.toW1p0 : TauCeti.W1p volume omega01 2)) = (u + v).deriv
  rw [TauCeti.W1p.gradient_add, u.toW1p0_gradient, v.toW1p0_gradient, deriv_add]

theorem toW1p0_smul {a : ℝ → ℝ} (c : ℝ) (u : H1InvWeight a) :
    (c • u).toW1p0 = c • u.toW1p0 := by
  symm
  apply toW1p0_eq_of_gradient
  change TauCeti.W1p.gradient (c • (u.toW1p0 : TauCeti.W1p volume omega01 2)) = (c • u).deriv
  rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply,
    u.toW1p0_gradient, deriv_smul]

theorem toL2Inv_ae_eq_value {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (u : H1InvWeight a) :
    (u.toL2Inv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume omega01 2) := by
  change ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1),
    (u.toL2Inv : ℝ → ℝ) x = TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume omega01 2) x
  rw [← ha.ae_invWeightMeasure_iff]
  exact u.toW1p0_value_ae_eq

theorem toL2_eq_value {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (u : H1InvWeight a) :
    L2InvWeight.toL2 ha u.toL2Inv =
      TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume omega01 2) :=
  Lp.ext ((L2InvWeight.toL2_ae_eq ha u.toL2Inv).trans (u.toL2Inv_ae_eq_value ha))

theorem toL2Inv_injective {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    Function.Injective (toL2Inv (a := a)) := by
  intro u v h
  apply ext h
  have hw : (u.toW1p0 : TauCeti.W1p volume omega01 2) = v.toW1p0 :=
    TauCeti.W1p.ext_value (by rw [← u.toL2_eq_value ha, ← v.toL2_eq_value ha, h])
  rw [← u.toW1p0_gradient, ← v.toW1p0_gradient, hw]

/-- Continuous representative on `[0, 1]` of `u : H1InvWeight a`. -/
def continuousRep {a : ℝ → ℝ} (u : H1InvWeight a) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one (u.toW1p0 : TauCeti.W1p volume omega01 2)

theorem continuousRep_zero {a : ℝ → ℝ} (u : H1InvWeight a) :
    u.continuousRep ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := by
  unfold continuousRep
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.toW1p0.property
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  exact congrArg Prod.fst htr

theorem continuousRep_one {a : ℝ → ℝ} (u : H1InvWeight a) :
    u.continuousRep ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0 := by
  unfold continuousRep
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.toW1p0.property
  rw [TauCeti.W1p.intervalTraceL_apply] at htr
  exact congrArg Prod.snd htr

theorem value_ae_eq_continuousRep {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (u : H1InvWeight a) :
    (u.toL2Inv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      fun x ↦ u.continuousRep (projIcc 0 1 zero_le_one x) := by
  unfold continuousRep
  exact (u.toL2Inv_ae_eq_value ha).trans
    (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
      (u.toW1p0 : TauCeti.W1p volume omega01 2))

theorem abs_continuousRep_le_sqrt_mul_norm_deriv {a : ℝ → ℝ} (u : H1InvWeight a)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |u.continuousRep ⟨x, hx⟩| ≤ Real.sqrt x * ‖u.deriv‖ := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one
    (u.toW1p0 : TauCeti.W1p volume omega01 2)
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ ⟨x, hx⟩
  have h0 : u.continuousRep ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := u.continuousRep_zero
  unfold continuousRep at h0 ⊢
  rw [h0, sub_zero, u.toW1p0_gradient] at hftc
  change (∫ r in (0 : ℝ)..x, u.deriv r) =
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (u.toW1p0 : TauCeti.W1p volume omega01 2)
      ⟨x, hx⟩ at hftc
  rw [← hftc, intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo]
  have hsub : Set.Ioo (0 : ℝ) x ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_right hx.2
  have hmem : MemLp (u.deriv : ℝ → ℝ) 2 (volume.restrict (Set.Ioo 0 x)) :=
    (Lp.memLp u.deriv).mono_measure (Measure.restrict_mono hsub le_rfl)
  let g : Lp ℝ 2 (volume.restrict (Set.Ioo 0 x)) := hmem.toLp (u.deriv : ℝ → ℝ)
  have hnorm_g : ‖g‖ ≤ ‖u.deriv‖ := by
    have hle := MeasureTheory.lpNorm_le_norm_of_ae_eq_of_le
      (Measure.restrict_mono hsub le_rfl) (EventuallyEq.rfl : (u.deriv : ℝ → ℝ) =ᵐ[_] u.deriv)
    rwa [← Lp.norm_eq_lpNorm_of_ae_eq (f := g) hmem.coeFn_toLp] at hle
  have hint : |∫ r in Set.Ioo 0 x, u.deriv r| ≤ ∫ r in Set.Ioo 0 x, ‖u.deriv r‖ :=
    (Real.norm_eq_abs _).symm.trans_le
      (MeasureTheory.norm_integral_le_integral_norm (fun r ↦ (u.deriv : ℝ → ℝ) r))
  have hcongr : ∫ r in Set.Ioo 0 x, ‖u.deriv r‖ = ∫ r in Set.Ioo 0 x, ‖g r‖ := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hmem.coeFn_toLp] with r hr hrx
    rw [hr hrx]
  have hL1 := MeasureTheory.Lp.integral_norm_le_mul_norm g
  have hmeas : ((volume.restrict (Set.Ioo (0 : ℝ) x)) Set.univ ^
      (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = Real.sqrt x := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      show (1 - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hx.1, ← Real.sqrt_eq_rpow]
  rw [hmeas] at hL1
  calc |∫ r in Set.Ioo 0 x, u.deriv r| ≤ ∫ r in Set.Ioo 0 x, ‖u.deriv r‖ := hint
    _ = ∫ r in Set.Ioo 0 x, ‖g r‖ := hcongr
    _ ≤ Real.sqrt x * ‖g‖ := hL1
    _ ≤ Real.sqrt x * ‖u.deriv‖ := by gcongr

theorem abs_continuousRep_le_sqrt_one_sub_mul_norm_deriv {a : ℝ → ℝ} (u : H1InvWeight a)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |u.continuousRep ⟨x, hx⟩| ≤ Real.sqrt (1 - x) * ‖u.deriv‖ := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one
    (u.toW1p0 : TauCeti.W1p volume omega01 2)
    ⟨x, hx⟩ ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have h1 : u.continuousRep ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0 := u.continuousRep_one
  unfold continuousRep at h1 ⊢
  rw [h1, zero_sub, u.toW1p0_gradient] at hftc
  have hu : TauCeti.W1p.intervalRepresentativeL zero_lt_one
      (u.toW1p0 : TauCeti.W1p volume omega01 2) ⟨x, hx⟩ = -∫ r in x..1, u.deriv r := by
    change ∫ r in x..1, u.deriv r = _ at hftc
    linarith
  rw [hu, abs_neg, intervalIntegral.integral_of_le hx.2, integral_Ioc_eq_integral_Ioo]
  have hsub : Set.Ioo x 1 ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_left hx.1
  have hmem : MemLp (u.deriv : ℝ → ℝ) 2 (volume.restrict (Set.Ioo x 1)) :=
    (Lp.memLp u.deriv).mono_measure (Measure.restrict_mono hsub le_rfl)
  let g : Lp ℝ 2 (volume.restrict (Set.Ioo x 1)) := hmem.toLp (u.deriv : ℝ → ℝ)
  have hnorm_g : ‖g‖ ≤ ‖u.deriv‖ := by
    have hle := MeasureTheory.lpNorm_le_norm_of_ae_eq_of_le
      (Measure.restrict_mono hsub le_rfl) (EventuallyEq.rfl : (u.deriv : ℝ → ℝ) =ᵐ[_] u.deriv)
    rwa [← Lp.norm_eq_lpNorm_of_ae_eq (f := g) hmem.coeFn_toLp] at hle
  have hint : |∫ r in Set.Ioo x 1, u.deriv r| ≤ ∫ r in Set.Ioo x 1, ‖u.deriv r‖ :=
    (Real.norm_eq_abs _).symm.trans_le
      (MeasureTheory.norm_integral_le_integral_norm (fun r ↦ (u.deriv : ℝ → ℝ) r))
  have hcongr : ∫ r in Set.Ioo x 1, ‖u.deriv r‖ = ∫ r in Set.Ioo x 1, ‖g r‖ := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hmem.coeFn_toLp] with r hr hrx
    rw [hr hrx]
  have hL1 := MeasureTheory.Lp.integral_norm_le_mul_norm g
  have hmeas : ((volume.restrict (Set.Ioo x 1)) Set.univ ^
      (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = Real.sqrt (1 - x) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo,
      show (1 - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2), ← Real.sqrt_eq_rpow]
  rw [hmeas] at hL1
  calc |∫ r in Set.Ioo x 1, u.deriv r| ≤ ∫ r in Set.Ioo x 1, ‖u.deriv r‖ := hint
    _ = ∫ r in Set.Ioo x 1, ‖g r‖ := hcongr
    _ ≤ Real.sqrt (1 - x) * ‖g‖ := hL1
    _ ≤ Real.sqrt (1 - x) * ‖u.deriv‖ := by gcongr

theorem norm_toL2_le_norm_deriv {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (u : H1InvWeight a) :
    ‖L2InvWeight.toL2 ha u.toL2Inv‖ ≤ ‖u.deriv‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg u.deriv)]
  refine Real.sqrt_le_sqrt ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  have hae : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ‖(L2InvWeight.toL2 ha u.toL2Inv) x‖ ^ 2 ≤ ‖u.deriv‖ ^ 2 := by
    filter_upwards [L2InvWeight.toL2_ae_eq ha u.toL2Inv, u.value_ae_eq_continuousRep ha,
      ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
    rw [h1, h2, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx), Real.norm_eq_abs, sq_abs]
    have hbd := u.abs_continuousRep_le_sqrt_mul_norm_deriv (Ioo_subset_Icc_self hx)
    have hsq : (u.continuousRep ⟨x, Ioo_subset_Icc_self hx⟩) ^ 2 ≤
        (Real.sqrt x * ‖u.deriv‖) ^ 2 := by
      rw [← sq_abs (u.continuousRep _)]
      exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
    rw [mul_pow, Real.sq_sqrt hx.1.le] at hsq
    calc (u.continuousRep ⟨x, Ioo_subset_Icc_self hx⟩) ^ 2 ≤ x * ‖u.deriv‖ ^ 2 := hsq
      _ ≤ 1 * ‖u.deriv‖ ^ 2 := by gcongr; exact hx.2.le
      _ = ‖u.deriv‖ ^ 2 := one_mul _
  calc ∫ x in Set.Ioo 0 1, ‖(L2InvWeight.toL2 ha u.toL2Inv) x‖ ^ 2
      ≤ ∫ _ in Set.Ioo (0 : ℝ) 1, ‖u.deriv‖ ^ 2 :=
        integral_mono_ae ((Lp.memLp _).integrable_norm_pow two_ne_zero)
          (integrableOn_const (hs := by simp)) hae
    _ = ‖u.deriv‖ ^ 2 := by simp

theorem isClosed {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    IsClosed (h1InvWeightSubmodule a : Set (H1InvJet a)) := by
  refine isSeqClosed_iff_isClosed.mp fun z z₀ hz htend ↦ ?_
  choose w hwv hwg using hz
  have hz1 : Tendsto (fun n ↦ (z n).fst) atTop (𝓝 z₀.fst) :=
    (WithLp.fstL 2 ℝ (L2InvWeight a)
      (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))).continuous.tendsto z₀ |>.comp htend
  have hz2 : Tendsto (fun n ↦ (z n).snd) atTop (𝓝 z₀.snd) :=
    (WithLp.sndL 2 ℝ (L2InvWeight a)
      (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))).continuous.tendsto z₀ |>.comp htend
  have hval_eq : ∀ n, TauCeti.W1p.value (w n : TauCeti.W1p volume omega01 2) =
      L2InvWeight.toL2 ha (z n).fst := fun n ↦ by
    apply Lp.ext
    have h1 : (TauCeti.W1p.value (w n : TauCeti.W1p volume omega01 2) : ℝ → ℝ) =ᵐ[volume.restrict
        (Set.Ioo 0 1)] ((z n).fst : ℝ → ℝ) :=
      Filter.EventuallyEq.symm (ha.ae_invWeightMeasure_iff.mp (hwv n))
    have h2 : ((z n).fst : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)]
        (L2InvWeight.toL2 ha (z n).fst : ℝ → ℝ) :=
      Filter.EventuallyEq.symm (L2InvWeight.toL2_ae_eq ha (z n).fst)
    exact Filter.EventuallyEq.trans h1 h2
  have hval_tend : Tendsto (fun n ↦ TauCeti.W1p.value (w n : TauCeti.W1p volume omega01 2))
      atTop (𝓝 (L2InvWeight.toL2 ha z₀.fst)) := by
    simp_rw [hval_eq]
    exact (L2InvWeight.toL2 ha).continuous.tendsto z₀.fst |>.comp hz1
  have hgrad_tend : Tendsto (fun n ↦ TauCeti.W1p.gradient (w n : TauCeti.W1p volume omega01 2))
      atTop (𝓝 z₀.snd) := by
    simpa only [hwg] using hz2
  let : NormedAddCommGroup (TauCeti.W1p0 volume omega01 2) :=
    TauCeti.W1p0.instNormedAddCommGroup
  have hcauchy : CauchySeq w := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc1 := hval_tend.cauchySeq
    have hc2 := hgrad_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hc1 hc2
    obtain ⟨N₁, hN₁⟩ := hc1 (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hc2 (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hm₁ := le_trans (le_max_left N₁ N₂) hm
    have hn₁ := le_trans (le_max_left N₁ N₂) hn
    have hm₂ := le_trans (le_max_right N₁ N₂) hm
    have hn₂ := le_trans (le_max_right N₁ N₂) hn
    have d1 := hN₁ m hm₁ n hn₁
    have d2 := hN₂ m hm₂ n hn₂
    rw [dist_eq_norm] at d1 d2 ⊢
    change ‖(w m : TauCeti.W1p volume omega01 2) - (w n : TauCeti.W1p volume omega01 2)‖ < ε
    have hle := TauCeti.W1p.norm_le_norm_value_add_norm_gradient
      ((w m : TauCeti.W1p volume omega01 2) - (w n : TauCeti.W1p volume omega01 2))
    rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.gradient_sub] at hle
    linarith
  obtain ⟨w₀, hw₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hv_lim : TauCeti.W1p.value (w₀ : TauCeti.W1p volume omega01 2) =
      L2InvWeight.toL2 ha z₀.fst := by
    rw [← TauCeti.W1p.valueL_apply]
    have hval_tend' : Tendsto (fun n ↦ TauCeti.W1p.valueL (w n : TauCeti.W1p volume omega01 2))
        atTop (𝓝 (L2InvWeight.toL2 ha z₀.fst)) := by
      simpa only [TauCeti.W1p.valueL_apply] using hval_tend
    apply tendsto_nhds_unique _ hval_tend'
    exact (TauCeti.W1p.valueL.comp
      (TauCeti.w1p0Submodule volume omega01 2).toSubmodule.subtypeL).continuous.tendsto w₀
      |>.comp hw₀
  have hg_lim : TauCeti.W1p.gradient (w₀ : TauCeti.W1p volume omega01 2) = z₀.snd := by
    rw [← TauCeti.W1p.gradientL_apply]
    have hgrad_tend' : Tendsto
        (fun n ↦ TauCeti.W1p.gradientL (w n : TauCeti.W1p volume omega01 2))
        atTop (𝓝 z₀.snd) := by
      simpa only [TauCeti.W1p.gradientL_apply] using hgrad_tend
    apply tendsto_nhds_unique _ hgrad_tend'
    exact (TauCeti.W1p.gradientL.comp
      (TauCeti.w1p0Submodule volume omega01 2).toSubmodule.subtypeL).continuous.tendsto w₀
      |>.comp hw₀
  refine ⟨w₀, ?_, hg_lim⟩
  change ∀ᵐ x ∂invWeightMeasure a,
    (z₀.fst : ℝ → ℝ) x = TauCeti.W1p.value (w₀ : TauCeti.W1p volume omega01 2) x
  rw [ha.ae_invWeightMeasure_iff, hv_lim]
  exact (L2InvWeight.toL2_ae_eq ha z₀.fst).symm

theorem completeSpace {a : ℝ → ℝ} (ha : IsDegenerateWeight a) : CompleteSpace (H1InvWeight a) :=
  (isClosed ha).completeSpace_coe

end H1InvWeight

/-! ### Test-function embedding and density of $H^1_{1/a}(0,1)$ in $L^2_{1/a}(0,1)$ -/

theorem IsDegenerateWeight.exists_pos_minOn_compact {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    {K : Set ℝ} (hKc : IsCompact K) (hKne : K.Nonempty) (hKsub : K ⊆ Set.Ioo 0 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ a x := by
  obtain ⟨x₀, hx₀K, hx₀⟩ := hKc.exists_isMinOn hKne
    (ha.continuousOn.mono (hKsub.trans Set.Ioo_subset_Icc_self))
  exact ⟨a x₀, ha.pos x₀ (hKsub hx₀K), fun x hx ↦ hx₀ hx⟩

theorem IsDegenerateWeight.memLp_two_invWeight_of_tsupport_subset {a : ℝ → ℝ}
    (ha : IsDegenerateWeight a) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1)))
    (hKc : IsCompact (tsupport f)) (hKsub : tsupport f ⊆ Set.Ioo 0 1) :
    MemLp f 2 (invWeightMeasure a) := by
  by_cases hKne : (tsupport f).Nonempty
  · obtain ⟨δ, hδpos, hδ⟩ := ha.exists_pos_minOn_compact hKc hKne hKsub
    have hle : (invWeightMeasure a).restrict (tsupport f) ≤
        ENNReal.ofReal δ⁻¹ • volume.restrict (Set.Ioo 0 1) := by
      refine Measure.le_iff.mpr fun s hs ↦ ?_
      rw [Measure.restrict_apply hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      unfold invWeightMeasure
      rw [withDensity_apply _ (hs.inter hKc.measurableSet)]
      calc ∫⁻ x in s ∩ tsupport f, ENNReal.ofReal (a x)⁻¹ ∂volume.restrict (Set.Ioo 0 1)
          ≤ ∫⁻ _ in s ∩ tsupport f, ENNReal.ofReal δ⁻¹ ∂volume.restrict (Set.Ioo 0 1) :=
            setLIntegral_mono_ae' (hs.inter hKc.measurableSet) (Eventually.of_forall fun x hx ↦
              ENNReal.ofReal_le_ofReal (inv_anti₀ hδpos (hδ x hx.2)))
        _ = ENNReal.ofReal δ⁻¹ * (volume.restrict (Set.Ioo 0 1)) (s ∩ tsupport f) :=
            setLIntegral_const _ _
        _ ≤ ENNReal.ofReal δ⁻¹ * (volume.restrict (Set.Ioo 0 1)) s :=
            mul_le_mul_right (measure_mono Set.inter_subset_left) _
    have hfind : (tsupport f).indicator f = f := by
      ext x
      by_cases hx : x ∈ tsupport f
      · simp [hx]
      · simp [hx, image_eq_zero_of_notMem_tsupport hx]
    have haes : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 1)) := hf.aestronglyMeasurable
    have hnorm : eLpNorm f 2 (invWeightMeasure a) ≤
        (ENNReal.ofReal δ⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal *
          eLpNorm f 2 (volume.restrict (Set.Ioo 0 1)) := by
      calc eLpNorm f 2 (invWeightMeasure a)
          = eLpNorm ((tsupport f).indicator f) 2 (invWeightMeasure a) := by rw [hfind]
        _ = eLpNorm f 2 ((invWeightMeasure a).restrict (tsupport f)) :=
            eLpNorm_indicator_eq_eLpNorm_restrict hKc.measurableSet.nullMeasurableSet
        _ ≤ eLpNorm f 2 (ENNReal.ofReal δ⁻¹ • volume.restrict (Set.Ioo 0 1)) :=
            eLpNorm_mono_measure f hle
        _ = (ENNReal.ofReal δ⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal *
              eLpNorm f 2 (volume.restrict (Set.Ioo 0 1)) :=
            eLpNorm_smul_measure_of_ne_top (by norm_num) f _ haes
    rw [MemLp]
    refine hnorm.trans_lt (ENNReal.mul_lt_top ?_ hf.eLpNorm_lt_top)
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    have hf0 : f = 0 := by
      ext x
      apply image_eq_zero_of_notMem_tsupport
      rw [hKne]
      exact Set.notMem_empty x
    rw [hf0]
    exact MemLp.zero

theorem IsDegenerateWeight.locallyIntegrableOn_div {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (f : L2InvWeight a) :
    LocallyIntegrableOn (fun x ↦ (f : ℝ → ℝ) x / a x) (Set.Ioo 0 1) := by
  intro x hx
  let c : ℝ := x / 2
  let d : ℝ := (x + 1) / 2
  have hc0 : 0 < c := by dsimp only [c]; linarith [hx.1]
  have hcx : c < x := by dsimp only [c]; linarith [hx.1]
  have hxd : x < d := by dsimp only [d]; linarith [hx.2]
  have hd1 : d < 1 := by dsimp only [d]; linarith [hx.2]
  obtain ⟨δ, hδpos, hδ⟩ := ha.exists_pos_minOn_Icc hc0 (hcx.le.trans hxd.le) hd1
  have hf_mem : MemLp (f : ℝ → ℝ) 2 (volume.restrict (Set.Icc c d)) :=
    (ha.memLp_two_of_L2InvWeight f).mono_measure
      (Measure.restrict_mono (Set.Icc_subset_Ioo hc0 hd1) le_rfl)
  have hf_int : IntegrableOn (f : ℝ → ℝ) (Set.Icc c d) := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc c d)) := ⟨by simp⟩
    exact hf_mem.integrable (by norm_num)
  have hdiv_int : IntegrableOn (fun y ↦ (f : ℝ → ℝ) y / a y) (Set.Icc c d) := by
    refine Integrable.mono' (hf_int.norm.const_mul δ⁻¹) ?_ ?_
    · simp_rw [div_eq_mul_inv]
      refine (((Lp.aestronglyMeasurable f).mono_ac
        ha.volume_restrict_absolutelyContinuous).mono_measure
        (Measure.restrict_mono (Set.Icc_subset_Ioo hc0 hd1) le_rfl)).mul ?_
      exact ((ha.continuousOn.mono (Set.Icc_subset_Icc hc0.le hd1.le)).inv₀
        fun y hy ↦ (lt_of_lt_of_le hδpos (hδ y hy)).ne').aestronglyMeasurable
        measurableSet_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le hδpos (hδ y hy)),
        Real.norm_eq_abs, div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hδpos (hδ y hy)) (abs_nonneg _)
  exact ⟨Set.Ioo c d, nhdsWithin_le_nhds (Ioo_mem_nhds hcx hxd),
    hdiv_int.mono_set Set.Ioo_subset_Icc_self⟩

namespace H1InvWeight

private def ofTestFunctionFun {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (φ : 𝓓(omega01, ℝ)) :
    H1InvWeight a :=
  let w : TauCeti.W1p0 volume omega01 2 :=
    ⟨TauCeti.W1p.ofTestFunctionₗ volume omega01 2 φ,
     TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hmem_vol : MemLp (φ : ℝ → ℝ) 2 (volume.restrict (Set.Ioo 0 1)) :=
    (Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p volume omega01 2))).ae_eq
      (TauCeti.W1p.value_ofTestFunctionₗ_ae φ)
  have hmem_inv : MemLp (φ : ℝ → ℝ) 2 (invWeightMeasure a) :=
    ha.memLp_two_invWeight_of_tsupport_subset hmem_vol φ.hasCompactSupport φ.tsupport_subset
  have hmem_sub : WithLp.toLp 2 (hmem_inv.toLp (φ : ℝ → ℝ),
      TauCeti.W1p.gradient (w : TauCeti.W1p volume omega01 2)) ∈ h1InvWeightSubmodule a := by
    refine ⟨w, ?_, rfl⟩
    have h1 : (hmem_inv.toLp (φ : ℝ → ℝ) : ℝ → ℝ) =ᵐ[invWeightMeasure a] (φ : ℝ → ℝ) :=
      hmem_inv.coeFn_toLp
    have h2 : (φ : ℝ → ℝ) =ᵐ[invWeightMeasure a]
        (TauCeti.W1p.value (w : TauCeti.W1p volume omega01 2) : ℝ → ℝ) :=
      (invWeightMeasure_absolutelyContinuous a).ae_le
        (TauCeti.W1p.value_ofTestFunctionₗ_ae φ).symm
    exact h1.trans h2
  (⟨WithLp.toLp 2 (hmem_inv.toLp (φ : ℝ → ℝ),
      TauCeti.W1p.gradient (w : TauCeti.W1p volume omega01 2)), hmem_sub⟩ :
    h1InvWeightSubmodule a)

private theorem ofTestFunctionFun_toL2Inv_ae {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (φ : 𝓓(omega01, ℝ)) :
    ((ofTestFunctionFun ha φ).toL2Inv : ℝ → ℝ) =ᵐ[invWeightMeasure a] (φ : ℝ → ℝ) := by
  have hmem_vol : MemLp (φ : ℝ → ℝ) 2 (volume.restrict (Set.Ioo 0 1)) :=
    (Lp.memLp (TauCeti.W1p.value
      (TauCeti.W1p.ofTestFunctionₗ volume omega01 2 φ))).ae_eq
      (TauCeti.W1p.value_ofTestFunctionₗ_ae φ)
  have hmem_inv : MemLp (φ : ℝ → ℝ) 2 (invWeightMeasure a) :=
    ha.memLp_two_invWeight_of_tsupport_subset hmem_vol φ.hasCompactSupport φ.tsupport_subset
  change (hmem_inv.toLp (φ : ℝ → ℝ) : ℝ → ℝ) =ᵐ[invWeightMeasure a] (φ : ℝ → ℝ)
  exact hmem_inv.coeFn_toLp

private theorem ofTestFunctionFun_deriv {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (φ : 𝓓(omega01, ℝ)) :
    (ofTestFunctionFun ha φ).deriv =
      TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume omega01 2 φ) := by
  unfold deriv derivL ofTestFunctionFun
  rfl

/-- Embedding of smooth compactly supported test functions $\mathcal{D}(0,1)$ into
$H^1_{1/a}(0,1)$. -/
def ofTestFunction {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    𝓓(omega01, ℝ) →ₗ[ℝ] H1InvWeight a where
  toFun := ofTestFunctionFun ha
  map_add' φ ψ := by
    apply ext
    · apply Lp.ext
      filter_upwards [ofTestFunctionFun_toL2Inv_ae ha (φ + ψ),
        ofTestFunctionFun_toL2Inv_ae ha φ, ofTestFunctionFun_toL2Inv_ae ha ψ,
        Lp.coeFn_add (ofTestFunctionFun ha φ).toL2Inv (ofTestFunctionFun ha ψ).toL2Inv]
        with x hsum hφ hψ hadd
      rw [toL2Inv_add]
      change ((ofTestFunctionFun ha (φ + ψ)).toL2Inv : ℝ → ℝ) x =
        ((ofTestFunctionFun ha φ).toL2Inv + (ofTestFunctionFun ha ψ).toL2Inv : L2InvWeight a) x
      rw [hadd, Pi.add_apply, hsum, hφ, hψ]
      rfl
    · rw [deriv_add, ofTestFunctionFun_deriv, ofTestFunctionFun_deriv, ofTestFunctionFun_deriv,
        ← TauCeti.W1p.gradient_add, ← map_add]
  map_smul' c φ := by
    apply ext
    · apply Lp.ext
      filter_upwards [ofTestFunctionFun_toL2Inv_ae ha (c • φ),
        ofTestFunctionFun_toL2Inv_ae ha φ,
        Lp.coeFn_smul c (ofTestFunctionFun ha φ).toL2Inv] with x hsmul hφ hcoe
      rw [toL2Inv_smul]
      change ((ofTestFunctionFun ha (c • φ)).toL2Inv : ℝ → ℝ) x =
        ((c • (ofTestFunctionFun ha φ).toL2Inv : L2InvWeight a)) x
      rw [hcoe, Pi.smul_apply, hsmul, hφ]
      rfl
    · rw [deriv_smul, ofTestFunctionFun_deriv, ofTestFunctionFun_deriv,
        ← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply, ← map_smul, ← map_smul]
      rfl

theorem ofTestFunction_toL2Inv_ae {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (φ : 𝓓(omega01, ℝ)) :
    ((ofTestFunction ha φ).toL2Inv : ℝ → ℝ) =ᵐ[invWeightMeasure a] (φ : ℝ → ℝ) :=
  ofTestFunctionFun_toL2Inv_ae ha φ

theorem ofTestFunction_toL2Inv_ae_volume {a : ℝ → ℝ} (ha : IsDegenerateWeight a)
    (φ : 𝓓(omega01, ℝ)) :
    ((ofTestFunction ha φ).toL2Inv : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)] (φ : ℝ → ℝ) :=
  ha.ae_invWeightMeasure_iff.mp (ofTestFunction_toL2Inv_ae ha φ)

theorem ofTestFunction_deriv {a : ℝ → ℝ} (ha : IsDegenerateWeight a) (φ : 𝓓(omega01, ℝ)) :
    (ofTestFunction ha φ).deriv =
      TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume omega01 2 φ) :=
  ofTestFunctionFun_deriv ha φ

/-- $H^1_{1/a}(0,1)$ is dense in $L^2_{1/a}(0,1)$. -/
theorem denseRange_toL2Inv {a : ℝ → ℝ} (ha : IsDegenerateWeight a) :
    DenseRange (toL2InvL (a := a)) := by
  have hcoe : (LinearMap.range (toL2InvL (a := a) : H1InvWeight a →ₗ[ℝ] L2InvWeight a) :
      Set (L2InvWeight a)) = Set.range (toL2InvL (a := a)) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  rw [DenseRange, ← hcoe, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  apply Lp.ext
  have hzero_vol : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), (f : ℝ → ℝ) x = 0 := by
    have hdiv_zero : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), (f : ℝ → ℝ) x / a x = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (ha.locallyIntegrableOn_div f) fun g hg hgc hgs ↦ ?_
      let φ : 𝓓(omega01, ℝ) := ⟨g, hg, hgc, hgs⟩
      have hinner : ⟪(ofTestFunction ha φ).toL2Inv, f⟫_ℝ = 0 :=
        hf _ ⟨ofTestFunction ha φ, toL2InvL_apply _⟩
      rw [ha.inner_eq_integral] at hinner
      calc ∫ x, g x • ((f : ℝ → ℝ) x / a x)
          = ∫ x in Set.Ioo 0 1, g x * ((f : ℝ → ℝ) x / a x) := by
            rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
            congr 1
            ext x
            by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
            · simp [hx, smul_eq_mul]
            · have hg0 : g x = 0 := by
                by_contra hne
                exact hx (hgs (subset_tsupport g hne))
              simp [hx, hg0]
        _ = ∫ x in Set.Ioo 0 1,
              ((ofTestFunction ha φ).toL2Inv : ℝ → ℝ) x * (f : ℝ → ℝ) x / a x := by
            refine setIntegral_congr_ae measurableSet_Ioo ?_
            filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
              (ofTestFunction_toL2Inv_ae_volume ha φ)] with x hx hmem
            rw [hx hmem]
            change g x * ((f : ℝ → ℝ) x / a x) = g x * (f : ℝ → ℝ) x / a x
            ring
        _ = 0 := hinner
    filter_upwards [hdiv_zero, ae_restrict_mem measurableSet_Ioo] with x hdx hx
    exact (div_eq_zero_iff.mp hdx).resolve_right (ha.pos x hx).ne'
  have hzero_inv : (f : ℝ → ℝ) =ᵐ[invWeightMeasure a] (0 : ℝ → ℝ) :=
    ha.ae_invWeightMeasure_iff.mpr hzero_vol
  exact hzero_inv.trans (Lp.coeFn_zero ℝ 2 (invWeightMeasure a)).symm

/-- Construct an element of $H^1_{1/a}(0,1)$ from $u \in L^2_{1/a}(0,1)$ matching a
`TauCeti.W1p0` function $w$ almost everywhere with respect to `invWeightMeasure a`. -/
def mk {a : ℝ → ℝ} (u : L2InvWeight a) (w : TauCeti.W1p0 volume omega01 2)
    (hw : (u : ℝ → ℝ) =ᵐ[invWeightMeasure a]
      TauCeti.W1p.value (w : TauCeti.W1p volume omega01 2)) : H1InvWeight a :=
  (⟨WithLp.toLp 2 (u, TauCeti.W1p.gradient (w : TauCeti.W1p volume omega01 2)),
    ⟨w, hw, rfl⟩⟩ : h1InvWeightSubmodule a)

@[simp]
theorem toL2Inv_mk {a : ℝ → ℝ} (u : L2InvWeight a) (w : TauCeti.W1p0 volume omega01 2)
    (hw : (u : ℝ → ℝ) =ᵐ[invWeightMeasure a]
      TauCeti.W1p.value (w : TauCeti.W1p volume omega01 2)) :
    (mk u w hw).toL2Inv = u := by
  unfold toL2Inv toL2InvL mk
  rfl

@[simp]
theorem deriv_mk {a : ℝ → ℝ} (u : L2InvWeight a) (w : TauCeti.W1p0 volume omega01 2)
    (hw : (u : ℝ → ℝ) =ᵐ[invWeightMeasure a]
      TauCeti.W1p.value (w : TauCeti.W1p volume omega01 2)) :
    (mk u w hw).deriv = TauCeti.W1p.gradient (w : TauCeti.W1p volume omega01 2) := by
  unfold deriv derivL mk
  rfl

@[simp]
theorem toW1p0_mk {a : ℝ → ℝ} (u : L2InvWeight a) (w : TauCeti.W1p0 volume omega01 2)
    (hw : (u : ℝ → ℝ) =ᵐ[invWeightMeasure a]
      TauCeti.W1p.value (w : TauCeti.W1p volume omega01 2)) :
    (mk u w hw).toW1p0 = w := by
  symm
  exact toW1p0_eq_of_gradient (deriv_mk u w hw).symm

end H1InvWeight

end Papers.arxiv_2603_09509


