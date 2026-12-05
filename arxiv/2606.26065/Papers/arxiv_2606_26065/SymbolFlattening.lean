module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Papers.arxiv_2606_26065.Defs
public import Papers.arxiv_2606_26065.SchattenFlattenings
public import Papers.arxiv_2606_26065.SoftIncidence
import PaperLib.Analysis.LocallyCompactQuantumGroups.FubiniTensor.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2606_26065.OrderZeroAmplitude

/-!
# Order-Zero Symbol Flattening Bounds, Galerkin Truncation, and Hilbert-Tensor $L^2$ Bridge

Formalizes Corollary `cor:symbol-flat`, base kernel flattenings, and the Hilbert-tensor $L^2$
bridge for `arXiv:2606.26065` (`zgq123456.tex:295-303, 766-779, 863-900`; no source discrepancies).
-/

public section
noncomputable section
open scoped ENNReal NNReal Real RealInnerProductSpace TensorProduct Topology
open Filter MeasureTheory Set TauCeti TauCeti.OperatorIdealFamily
namespace Papers.arxiv_2606_26065

/-! ### 1. General $L^2$ Kernel Flattenings and Contractive Multipliers -/
section KernelFlattenings
private abbrev F2 (d : ℕ) := FreqSpace d × FreqSpace d
private abbrev F3 (d : ℕ) := FreqSpace d × F2 d
private abbrev F31 (d : ℕ) := FreqSpace d × F3 d
private abbrev F22 (d : ℕ) := F2 d × F2 d
private abbrev e1 (d : ℕ) : F31 d ≃ᵐ JointFreq d := MeasurableEquiv.prodComm.trans <|
  MeasurableEquiv.prodAssoc.trans <| (MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodAssoc
private abbrev e2 (d : ℕ) : F31 d ≃ᵐ JointFreq d := MeasurableEquiv.prodComm.trans <|
  MeasurableEquiv.prodAssoc.trans <| (MeasurableEquiv.refl _).prodCongr <|
    MeasurableEquiv.prodAssoc.trans <| (MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm
private abbrev e3 (d : ℕ) : F22 d ≃ᵐ JointFreq d := MeasurableEquiv.prodComm.trans <|
  MeasurableEquiv.prodAssoc.trans <| (MeasurableEquiv.refl _).prodCongr <|
  MeasurableEquiv.prodComm.trans <| MeasurableEquiv.prodAssoc.trans <|
    (MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm
private abbrev e4 (d : ℕ) : F22 d ≃ᵐ JointFreq d := MeasurableEquiv.prodAssoc.trans <|
  (MeasurableEquiv.refl _).prodCongr <| MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc
private lemma e1_ap {d : ℕ} (p : F31 d) : e1 d p = (p.2.1, p.2.2.1, p.2.2.2, p.1) := rfl
private lemma e2_ap {d : ℕ} (p : F31 d) : e2 d p = (p.2.1, p.2.2.1, p.1, p.2.2.2) := rfl
private lemma e3_ap {d : ℕ} (p : F22 d) : e3 d p = (p.2.1, p.1.1, p.2.2, p.1.2) := rfl
private lemma e4_ap {d : ℕ} (p : F22 d) : e4 d p = (p.1.1, p.2.1, p.2.2, p.1.2) := rfl
private lemma mp1 (d : ℕ) : MeasurePreserving (e1 d) (volume.prod volume) volume := by
  simp only [Measure.volume_eq_prod, e1]
  exact Measure.measurePreserving_swap.trans <| (measurePreserving_prodAssoc _ _ _).trans <|
    (MeasurePreserving.id _).prod (measurePreserving_prodAssoc _ _ _)
private lemma mp2 (d : ℕ) : MeasurePreserving (e2 d) (volume.prod volume) volume := by
  simp only [Measure.volume_eq_prod, e2]
  exact Measure.measurePreserving_swap.trans <| (measurePreserving_prodAssoc _ _ _).trans <|
    (MeasurePreserving.id _).prod <| (measurePreserving_prodAssoc _ _ _).trans
      ((MeasurePreserving.id _).prod Measure.measurePreserving_swap)
private lemma mp3 (d : ℕ) : MeasurePreserving (e3 d) (volume.prod volume) volume := by
  simp only [Measure.volume_eq_prod, e3]; exact Measure.measurePreserving_swap.trans <|
    (measurePreserving_prodAssoc _ _ _).trans <| (MeasurePreserving.id _).prod <|
      Measure.measurePreserving_swap.trans <| (measurePreserving_prodAssoc _ _ _).trans
        ((MeasurePreserving.id _).prod Measure.measurePreserving_swap)
private lemma mp4 (d : ℕ) : MeasurePreserving (e4 d) (volume.prod volume) volume := by
  simp only [Measure.volume_eq_prod, e4]; exact (measurePreserving_prodAssoc _ _ _).trans <|
    (MeasurePreserving.id _).prod <| Measure.measurePreserving_swap.trans
      (measurePreserving_prodAssoc _ _ _)
private abbrev sGauge (r : ℝ) (hr : 1 ≤ r) {U V : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (T : U →L[ℝ] V) : ℝ := ((schatten ℝ r hr).gauge T).toReal
section
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
private abbrev hsOp {d : ℕ} [SFinite ν] {e : α × β ≃ᵐ JointFreq d}
    (he : MeasurePreserving e (μ.prod ν) volume) {H : JointFreq d → ℝ} (hH : MemLp H 2 volume) :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
  hilbertSchmidtIntegralCLM ((hH.comp_measurePreserving he).toLp (H ∘ e))
private lemma mlMul {φ : α → ℝ} (hφm : AEStronglyMeasurable φ μ) (hφ1 : ∀ x, |φ x| ≤ 1)
    (f : Lp ℝ 2 μ) : MemLp (fun x ↦ φ x * f x) 2 μ := (Lp.memLp f).of_le_mul (c := 1)
  (hφm.mul (Lp.aestronglyMeasurable f)) (.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hφ1 x))
private def mulOp (φ : α → ℝ) (hφm : AEStronglyMeasurable φ μ) (hφ1 : ∀ x, |φ x| ≤ 1) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := LinearMap.mkContinuous {
  toFun f := (mlMul hφm hφ1 f).toLp (fun x ↦ φ x * f x)
  map_add' f g := Lp.ext <| by
    have hm := mlMul hφm hφ1; filter_upwards [(hm _).coeFn_toLp, Lp.coeFn_add f g, Lp.coeFn_add
      ((hm f).toLp _) ((hm g).toLp _), (hm f).coeFn_toLp, (hm g).coeFn_toLp] with x a b c d e
    simp only [Pi.add_apply] at b c ⊢; rw [a, b, c, d, e, mul_add]
  map_smul' c f := Lp.ext <| by
    have hm := mlMul hφm hφ1; filter_upwards [(hm _).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((hm f).toLp _), (hm f).coeFn_toLp] with x a b d e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at b d ⊢; rw [a, b, d, e]; ring
} 1 fun f ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| (mlMul hφm hφ1 f).coeFn_toLp.mono fun x h ↦ by
  rw [LinearMap.coe_mk, AddHom.coe_mk, h, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hφ1 x)).trans_eq (one_mul _).symm
private lemma coeMul (φ : α → ℝ) (hφm : AEStronglyMeasurable φ μ) (hφ1 : ∀ x, |φ x| ≤ 1)
    (f : Lp ℝ 2 μ) : (mulOp φ hφm hφ1 f : α → ℝ) =ᵐ[μ] fun x ↦ φ x * f x :=
  (mlMul hφm hφ1 f).coeFn_toLp
private lemma gaugeHsLt [SFinite ν] {r : ℝ} (hr : 2 ≤ r) (K : Lp ℝ 2 (μ.prod ν)) :
    (schatten ℝ r (by linarith)).gauge (hilbertSchmidtIntegralCLM K) < ∞ := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 ν)
  simpa only [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply] using
    finiteSubmodule_schatten_le_of_le (Lp ℝ 2 ν) (Lp ℝ 2 μ) one_le_two (by linarith) hr
      ((mem_schatten_two_iff_isHilbertSchmidt _).mpr
        ((ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).2
          (hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_ne_top b K)))
private lemma hsUnitBd {d : ℕ} [SFinite ν] {e : α × β ≃ᵐ JointFreq d}
    (he : MeasurePreserving e (μ.prod ν) volume) {r : ℝ} (hr : 1 ≤ r) {H H' : JointFreq d → ℝ}
    (hH : MemLp H 2 volume) (hH' : MemLp H' 2 volume) {φ : α → ℝ} (hφm : AEStronglyMeasurable φ μ)
    (hφ1 : ∀ a, |φ a| ≤ 1) {ψ : β → ℝ} (hψm : AEStronglyMeasurable ψ ν) (hψ1 : ∀ b, |ψ b| ≤ 1)
    (hpt : ∀ p : α × β, H' (e p) = φ p.1 * ψ p.2 * H (e p)) : ‖hsOp he hH'‖ ≤ ‖hsOp he hH‖ ∧
      (schatten ℝ r hr).gauge (hsOp he hH') ≤ (schatten ℝ r hr).gauge (hsOp he hH) := by
  have hA : ‖mulOp φ hφm hφ1‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hB : ‖mulOp ψ hψm hψ1‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have heq : hsOp he hH' = mulOp φ hφm hφ1 ∘L hsOp he hH ∘L mulOp ψ hψm hψ1 := by
    ext1 f; simp only [ContinuousLinearMap.comp_apply]; rw [hilbertSchmidtIntegralCLM_eq_iff]
    let K := (hH.comp_measurePreserving he).toLp (H ∘ e)
    filter_upwards [coeMul φ hφm hφ1 _, coeFn_hilbertSchmidtIntegralCLM K _,
      Measure.ae_ae_of_ae_prod (hH'.comp_measurePreserving he).coeFn_toLp,
      Measure.ae_ae_of_ae_prod (hH.comp_measurePreserving he).coeFn_toLp] with x hm hh h1 h2
    rw [hm, hh, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [h1, h2, coeMul ψ hψm hψ1 f] with y hy1 hy2 hyf
    simp only [Function.comp_apply] at hy1 hy2; rw [hy1, hy2, hyf, hpt]; ring
  rw [heq]; exact ⟨(ContinuousLinearMap.opNorm_comp_le _ _).trans <| (mul_le_of_le_one_left
    (norm_nonneg _) hA).trans <| (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hB), ((schatten ℝ r hr).gauge_comp_left_le_self hA
      _).trans ((schatten ℝ r hr).gauge_comp_right_le_self _ hB)⟩
private lemma hsUnitBdR {d : ℕ} [SFinite ν] {e : α × β ≃ᵐ JointFreq d}
    (he : MeasurePreserving e (μ.prod ν) volume) {r : ℝ} (hr : 2 ≤ r) {H H' : JointFreq d → ℝ}
    (hH : MemLp H 2 volume) (hH' : MemLp H' 2 volume) {φ : α → ℝ} (hφm : AEStronglyMeasurable φ μ)
    (hφ1 : ∀ a, |φ a| ≤ 1) {ψ : β → ℝ} (hψm : AEStronglyMeasurable ψ ν) (hψ1 : ∀ b, |ψ b| ≤ 1)
    (hpt : ∀ p : α × β, H' (e p) = φ p.1 * ψ p.2 * H (e p)) : sGauge r (by linarith)
      (hsOp he hH') ≤ sGauge r (by linarith) (hsOp he hH) := ENNReal.toReal_mono
  (gaugeHsLt hr _).ne (hsUnitBd he (by linarith) hH hH' hφm hφ1 hψm hψ1 hpt).2
private lemma hsSumLe {d : ℕ} {ι : Type*} [SFinite ν] {e : α × β ≃ᵐ JointFreq d}
    (he : MeasurePreserving e (μ.prod ν) volume) {r : ℝ} (hr : 2 ≤ r) (hr1 : 1 ≤ r)
    {H_sym H_mod : JointFreq d → ℝ} (h_sym : MemLp H_sym 2 volume) (h_mod : MemLp H_mod 2 volume)
    {H_p : ι → JointFreq d → ℝ} (h_p : ∀ p, MemLp (H_p p) 2 volume) {a : ι → ℝ} (ha_s : Summable
    fun p ↦ |a p|) (hS : HasSum (fun p ↦ a p • (h_p p).toLp (H_p p)) (h_sym.toLp H_sym))
    {φ : ι → α → ℝ} (hφ : ∀ p, AEStronglyMeasurable (φ p) μ ∧ ∀ x, |φ p x| ≤ 1) {ψ : ι → β → ℝ}
    (hψ : ∀ p, AEStronglyMeasurable (ψ p) ν ∧ ∀ y, |ψ p y| ≤ 1) (hpt : ∀ p (q : α × β),
      H_p p (e q) = φ p q.1 * ψ p q.2 * H_mod (e q)) {T_mod : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ}
    (hT_mod : hsOp he h_mod = T_mod) {B : ℝ} (hB : (∑' p, |a p|) ≤ B) :
    sGauge r hr1 (hsOp he h_sym) ≤ B * sGauge r hr1 T_mod ∧ ‖hsOp he h_sym‖ ≤ B * ‖T_mod‖ := by
  subst T_mod; let Kmap := hilbertSchmidtIntegralCLM.comp
    (Lp.compMeasurePreservingₗᵢ ℝ (⇑e) he).toContinuousLinearMap
  have hKeq H (hH : MemLp H 2 volume) : Kmap (hH.toLp H) = hsOp he hH := congrArg _ <| Lp.ext
    ((Lp.coeFn_compMeasurePreserving (hH.toLp H) he).trans ((he.quasiMeasurePreserving.ae_eq_comp
      hH.coeFn_toLp).trans (hH.comp_measurePreserving he).coeFn_toLp.symm))
  have h_bd p := hsUnitBd he hr1 h_mod (h_p p) (hφ p).1 (hφ p).2 (hψ p).1 (hψ p).2 (hpt p)
  have h_sum : HasSum (fun p ↦ a p • hsOp he (h_p p)) (hsOp he h_sym) := by
    simpa only [map_smul, hKeq] using Kmap.hasSum hS
  have h_ob p : ‖a p • hsOp he (h_p p)‖ ≤ |a p| * ‖hsOp he h_mod‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (h_bd p).1 (abs_nonneg _)
  have hs_op := (ha_s.mul_right ‖hsOp he h_mod‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_ob
  have h_gl : (schatten ℝ r hr1).gauge (hsOp he h_sym) ≤ ENNReal.ofReal B *
      (schatten ℝ r hr1).gauge (hsOp he h_mod) := by
    refine ((lowerSemicontinuous_gauge_schatten r hr1).isClosed_preimage _).mem_of_tendsto h_sum
      (Eventually.of_forall fun s ↦ ((schatten ℝ r hr1).gauge_sum_le s _).trans ?_)
    simp_rw [(schatten ℝ r hr1).gauge_smul, Real.eNorm_eq_ofReal_abs]
    refine (Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (h_bd p).2 zero_le).trans ?_
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      ((ha_s.sum_le_tsum s fun _ _ ↦ abs_nonneg _).trans hB)) zero_le
  exact ⟨(ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (gaugeHsLt hr _)).ne
      h_gl).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ((tsum_nonneg fun _ ↦
        abs_nonneg _).trans hB)]), (h_sum.tsum_eq ▸ (norm_tsum_le_tsum_norm hs_op).trans
        ((hs_op.tsum_le_tsum h_ob (ha_s.mul_right _)).trans_eq tsum_mul_right)).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _))⟩
end
/-- First oriented `L²` flattening `L²_{ℓ,η,q} → L²_n` of `H ∈ L²((ℝ^d)^4)`. -/
def kernelF1 {d : ℕ} (H : JointFreq d → ℝ) (hH : MemLp H 2 volume) : L2Freq3 d →L[ℝ] L2Freq d :=
  hsOp (mp1 d) hH
/-- Second oriented `L²` flattening `L²_{ℓ,η,n} → L²_q` of `H ∈ L²((ℝ^d)^4)`. -/
def kernelF2 {d : ℕ} (H : JointFreq d → ℝ) (hH : MemLp H 2 volume) : L2Freq3 d →L[ℝ] L2Freq d :=
  hsOp (mp2 d) hH
/-- Third oriented `L²` flattening `L²_{ℓ,q} → L²_{η,n}` of `H ∈ L²((ℝ^d)^4)`. -/
def kernelF3 {d : ℕ} (H : JointFreq d → ℝ) (hH : MemLp H 2 volume) : L2Freq2 d →L[ℝ] L2Freq2 d :=
  hsOp (mp3 d) hH
/-- Fourth oriented `L²` flattening `L²_{η,q} → L²_{ℓ,n}` of `H ∈ L²((ℝ^d)^4)`. -/
def kernelF4 {d : ℕ} (H : JointFreq d → ℝ) (hH : MemLp H 2 volume) : L2Freq2 d →L[ℝ] L2Freq2 d :=
  hsOp (mp4 d) hH
private lemma abs_mul_le_one {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u * v| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hv
private lemma mul2U {d : ℕ} {u v : FreqSpace d → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hub : ∀ x, |u x| ≤ 1) (hvb : ∀ x, |v x| ≤ 1) : AEStronglyMeasurable (fun p : F2 d ↦ u p.1 *
      v p.2) volume ∧ ∀ p : F2 d, |u p.1 * v p.2| ≤ 1 := ⟨((hu.comp continuous_fst).mul (hv.comp
  continuous_snd)).aestronglyMeasurable, fun p ↦ abs_mul_le_one (hub p.1) (hvb p.2)⟩
private lemma mul3U {d : ℕ} {u v w : FreqSpace d → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hw : Continuous w) (hub : ∀ x, |u x| ≤ 1) (hvb : ∀ x, |v x| ≤ 1) (hwb : ∀ x, |w x| ≤ 1) :
    AEStronglyMeasurable (fun p : F3 d ↦ u p.1 * v p.2.1 * w p.2.2) volume ∧
      ∀ p : F3 d, |u p.1 * v p.2.1 * w p.2.2| ≤ 1 :=
  ⟨(((hu.comp continuous_fst).mul (hv.comp (continuous_fst.comp continuous_snd))).mul
    (hw.comp (continuous_snd.comp continuous_snd))).aestronglyMeasurable,
    fun p ↦ abs_mul_le_one (abs_mul_le_one (hub p.1) (hvb p.2.1)) (hwb p.2.2)⟩
/-- Combined dyadic Schatten weight. -/
def dyadicFlatScale (d : ℕ) (r : ℝ) (jN jQ jM : ℕ) : ℝ := dyadicScale jN ^ ((d : ℝ) / 2) *
  dyadicScale jQ ^ ((d : ℝ) / 2) * dyadicScale jM ^ ((d : ℝ) / r) + dyadicScale jN ^
  ((d : ℝ) / 2) * dyadicScale jM ^ ((d : ℝ) / 2) * dyadicScale jQ ^ ((d : ℝ) / r) +
  dyadicScale jQ ^ ((d : ℝ) / 2) * dyadicScale jM ^ ((d : ℝ) / 2) * dyadicScale jN ^ ((d : ℝ) / r)
/-- Definitional expansion of `dyadicFlatScale`. -/
lemma dyadicFlatScale_def (d : ℕ) (r : ℝ) (jN jQ jM : ℕ) : dyadicFlatScale d r jN jQ jM =
    dyadicScale jN ^ ((d : ℝ) / 2) * dyadicScale jQ ^ ((d : ℝ) / 2) * dyadicScale jM ^
    ((d : ℝ) / r) + dyadicScale jN ^ ((d : ℝ) / 2) * dyadicScale jM ^ ((d : ℝ) / 2) *
    dyadicScale jQ ^ ((d : ℝ) / r) + dyadicScale jQ ^ ((d : ℝ) / 2) * dyadicScale jM ^
    ((d : ℝ) / 2) * dyadicScale jN ^ ((d : ℝ) / r) := by unfold dyadicFlatScale; rfl
/-- Evaluation of `dyadicFlatScale`. -/
@[simp, grind =] lemma dyadicFlatScale_apply (d : ℕ) (r : ℝ) (jN jQ jM : ℕ) :
    dyadicFlatScale d r jN jQ jM = dyadicScale jN ^ ((d : ℝ) / 2) * dyadicScale jQ ^ ((d : ℝ) / 2)
    * dyadicScale jM ^ ((d : ℝ) / r) + dyadicScale jN ^ ((d : ℝ) / 2) * dyadicScale jM ^
    ((d : ℝ) / 2) * dyadicScale jQ ^ ((d : ℝ) / r) + dyadicScale jQ ^ ((d : ℝ) / 2) *
    dyadicScale jM ^ ((d : ℝ) / 2) * dyadicScale jN ^ ((d : ℝ) / r) := dyadicFlatScale_def ..
end KernelFlattenings

/-! ### 2. Order-Zero Symbol Kernel and Flattening Estimates -/
section SymbolFlattenings
/-- Four-linear kernel with order-zero amplitude `m`. -/
def symbolKernel (d : ℕ) (aN : ℝ) (cs : CutoffSystem d) (sk : SoftIncidenceKernel d)
    (m : JointFreq d → ℝ) (jN jQ jM : ℕ) (x : JointFreq d) : ℝ :=
  aN * rhoScale cs jN x.1 * rhoScale cs jN x.2.1 * chiInScale cs jQ x.2.2.1 *
    chiOutScale cs jM x.2.2.2 * m x * sk.kernel (x.2.2.2 - x.2.2.1 - x.1 - x.2.1)
/-- Definitional expansion of `symbolKernel`. -/
lemma symbolKernel_def (d : ℕ) (aN : ℝ) (cs : CutoffSystem d) (sk : SoftIncidenceKernel d)
    (m : JointFreq d → ℝ) (jN jQ jM : ℕ) : symbolKernel d aN cs sk m jN jQ jM = fun x ↦ aN *
    rhoScale cs jN x.1 * rhoScale cs jN x.2.1 * chiInScale cs jQ x.2.2.1 * chiOutScale cs jM
    x.2.2.2 * m x * sk.kernel (x.2.2.2 - x.2.2.1 - x.1 - x.2.1) := by unfold symbolKernel; rfl
/-- Evaluation of `symbolKernel`. -/
@[simp, grind =] lemma symbolKernel_apply (d : ℕ) (aN : ℝ) (cs : CutoffSystem d)
    (sk : SoftIncidenceKernel d) (m : JointFreq d → ℝ) (jN jQ jM : ℕ) (x : JointFreq d) :
    symbolKernel d aN cs sk m jN jQ jM x = aN * rhoScale cs jN x.1 * rhoScale cs jN x.2.1 *
      chiInScale cs jQ x.2.2.1 * chiOutScale cs jM x.2.2.2 * m x * sk.kernel (x.2.2.2 - x.2.2.1 -
      x.1 - x.2.1) := congrFun (symbolKernel_def d aN cs sk m jN jQ jM) x
private lemma symKerEqMul {d : ℕ} (aN : ℝ) (cs : CutoffSystem d) (sk : SoftIncidenceKernel d)
    (m : JointFreq d → ℝ) (jN jQ jM : ℕ) (x : JointFreq d) :
    symbolKernel d aN cs sk m jN jQ jM x = m x * modelKernel d aN cs sk jN jQ jM x := by
  simp only [symbolKernel_apply, modelKernel_apply]; ring
/-- Square-integrability of `symbolKernel` whenever `m` is measurable and uniformly bounded. -/
lemma memLp_symbolKernel_of_bound {d : ℕ} (aN : ℝ) (cs : CutoffSystem d)
    (sk : SoftIncidenceKernel d) {m : JointFreq d → ℝ} (hm_meas : AEStronglyMeasurable m volume)
    {M : ℝ} (hm_bd : ∀ x, |m x| ≤ M) (jN jQ jM : ℕ) :
    MemLp (symbolKernel d aN cs sk m jN jQ jM) 2 volume := by
  have hmod := memLp_modelKernel d aN cs sk jN jQ jM
  refine (hmod.of_le_mul (c := M) (hm_meas.mul hmod.aestronglyMeasurable) (.of_forall fun x ↦ by
    dsimp only [Pi.mul_apply]; rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hm_bd x) (norm_nonneg _))).ae_eq
    (.of_forall fun x ↦ (symKerEqMul aN cs sk m jN jQ jM x).symm)
/-- Square-integrability of `symbolKernel` for a `C^K` order-zero amplitude `m`. -/
lemma memLp_symbolKernel {d K : ℕ} (aN : ℝ) (cs : CutoffSystem d) (sk : SoftIncidenceKernel d)
    {m : JointFreq d → ℝ} (jN jQ jM : ℕ) (hm : ContDiff ℝ K m) (hm_bdd : ∀ k : Fin (K + 1),
      BddAbove (Set.range fun y ↦ ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM m) y‖)) :
    MemLp (symbolKernel d aN cs sk m jN jQ jM) 2 volume := memLp_symbolKernel_of_bound aN cs sk
  hm.continuous.aestronglyMeasurable (abs_amplitude_le_symbolNorm jN jQ jM hm_bdd) jN jQ jM
/-- First oriented flattening `F₁ : L²_{ℓ,η,q} → L²_n` of `symbolKernel`. -/
def symbolF1 (d : ℕ) (aN : ℝ) (cs : CutoffSystem d) (sk : SoftIncidenceKernel d)
    (m : JointFreq d → ℝ) (jN jQ jM : ℕ) (hH : MemLp (symbolKernel d aN cs sk m jN jQ jM) 2
    volume) : L2Freq3 d →L[ℝ] L2Freq d := kernelF1 (symbolKernel d aN cs sk m jN jQ jM) hH
/-- Second oriented flattening `F₂ : L²_{ℓ,η,n} → L²_q` of `symbolKernel`. -/
def symbolF2 (d : ℕ) (aN : ℝ) (cs : CutoffSystem d) (sk : SoftIncidenceKernel d)
    (m : JointFreq d → ℝ) (jN jQ jM : ℕ) (hH : MemLp (symbolKernel d aN cs sk m jN jQ jM) 2
    volume) : L2Freq3 d →L[ℝ] L2Freq d := kernelF2 (symbolKernel d aN cs sk m jN jQ jM) hH
/-- Third oriented flattening `F₃ : L²_{ℓ,q} → L²_{η,n}` of `symbolKernel`. -/
def symbolF3 (d : ℕ) (aN : ℝ) (cs : CutoffSystem d) (sk : SoftIncidenceKernel d)
    (m : JointFreq d → ℝ) (jN jQ jM : ℕ) (hH : MemLp (symbolKernel d aN cs sk m jN jQ jM) 2
    volume) : L2Freq2 d →L[ℝ] L2Freq2 d := kernelF3 (symbolKernel d aN cs sk m jN jQ jM) hH
/-- Fourth oriented flattening `F₄ : L²_{η,q} → L²_{ℓ,n}` of `symbolKernel`. -/
def symbolF4 (d : ℕ) (aN : ℝ) (cs : CutoffSystem d) (sk : SoftIncidenceKernel d)
    (m : JointFreq d → ℝ) (jN jQ jM : ℕ) (hH : MemLp (symbolKernel d aN cs sk m jN jQ jM) 2
    volume) : L2Freq2 d →L[ℝ] L2Freq2 d := kernelF4 (symbolKernel d aN cs sk m jN jQ jM) hH
private abbrev BddAmp {d : ℕ} (K jN jQ jM : ℕ) (m : JointFreq d → ℝ) : Prop := ∀ k : Fin (K + 1),
  BddAbove (Set.range fun y ↦ ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM m) y‖)
private lemma symNormNN {d K jN jQ jM : ℕ} {m : JointFreq d → ℝ} (hm_bdd : BddAmp K jN jQ jM m) :
    0 ≤ symbolNorm K jN jQ jM m :=
  (abs_nonneg (m 0)).trans (abs_amplitude_le_symbolNorm jN jQ jM hm_bdd 0)
private lemma symFlatBd {d K : ℕ} (hK : 4 * d < K) (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 2 ≤ r) (aN : ℝ) (sk : SoftIncidenceKernel d) (jN jQ jM : ℕ)
      (m : JointFreq d → ℝ) (hm : ContDiff ℝ K m) (hm_bdd : BddAmp K jN jQ jM m),
      let h_sym := memLp_symbolKernel aN cs sk jN jQ jM hm hm_bdd
      let B := C * symbolNorm K jN jQ jM m; let hr1 : 1 ≤ r := by linarith
    let s1 := symbolF1 d aN cs sk m jN jQ jM h_sym; let s2 := symbolF2 d aN cs sk m jN jQ jM h_sym
    let s3 := symbolF3 d aN cs sk m jN jQ jM h_sym; let s4 := symbolF4 d aN cs sk m jN jQ jM h_sym
      sGauge r hr1 s1 ≤ B * sGauge r hr1 (modelF1 d aN cs sk jN jQ jM) ∧ sGauge r hr1 s2 ≤ B *
      sGauge r hr1 (modelF2 d aN cs sk jN jQ jM) ∧ sGauge r hr1 s3 ≤ B * sGauge r hr1
      (modelF3 d aN cs sk jN jQ jM) ∧ sGauge r hr1 s4 ≤ B * sGauge r hr1
      (modelF4 d aN cs sk jN jQ jM) ∧ ‖s1‖ ≤ B * ‖modelF1 d aN cs sk jN jQ jM‖ ∧ ‖s2‖ ≤ B *
      ‖modelF2 d aN cs sk jN jQ jM‖ ∧ ‖s3‖ ≤ B * ‖modelF3 d aN cs sk jN jQ jM‖ ∧ ‖s4‖ ≤ B *
      ‖modelF4 d aN cs sk jN jQ jM‖ := by
  obtain ⟨C, hC0, h_exp⟩ := normalized_real_fourier_expansion hK cs
  refine ⟨C, hC0, fun {r} hr aN sk jN jQ jM m hm hm_bdd ↦ ?_⟩
  obtain ⟨a, w₁, w₂, w₃, w₄, hwc, hwb, ha_s, ha_l1, h_pt⟩ := h_exp jN jQ jM m hm hm_bdd
  have h_sym := memLp_symbolKernel aN cs sk jN jQ jM hm hm_bdd
  have h_mod := memLp_modelKernel d aN cs sk jN jQ jM; have hr1 : 1 ≤ r := by linarith
  let Hp p (x : JointFreq d) := w₁ p x.1 * w₂ p x.2.1 * w₃ p x.2.2.1 * w₄ p x.2.2.2 *
    modelKernel d aN cs sk jN jQ jM x
  have hbd p x : |Hp p x| ≤ |modelKernel d aN cs sk jN jQ jM x| := by
    dsimp only [Hp]; rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _)
      (abs_mul_le_one (abs_mul_le_one (abs_mul_le_one (hwb p _).1 (hwb p _).2.1)
        (hwb p _).2.2.1) (hwb p _).2.2.2)
  have hm_p p : MemLp (Hp p) 2 volume := h_mod.of_le_mul (c := 1)
    ((by rcases hwc p with ⟨_, _, _, _⟩; fun_prop : Continuous fun x : JointFreq d ↦ w₁ p x.1 *
      w₂ p x.2.1 * w₃ p x.2.2.1 * w₄ p x.2.2.2).aestronglyMeasurable.mul h_mod.aestronglyMeasurable)
    (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs, one_mul] using hbd p x)
  have hS : HasSum (fun p ↦ a p • (hm_p p).toLp (Hp p)) (h_sym.toLp (symbolKernel d aN cs sk m jN
      jQ jM)) := lp_hasSum_of_ptwise_dominated hm_p h_sym h_mod ha_s hbd fun x ↦ by
    by_cases hc : rhoScale cs jN x.1 = 0 ∨ rhoScale cs jN x.2.1 = 0 ∨
        chiInScale cs jQ x.2.2.1 = 0 ∨ chiOutScale cs jM x.2.2.2 = 0
    · rcases hc with h | h | h | h <;> simp only [Hp, symbolKernel_apply, modelKernel_apply, h,
        mul_zero, zero_mul, hasSum_zero]
    · push Not at hc; rw [symKerEqMul]; exact ((h_pt x hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).mul_right
        _).congr_fun fun p ↦ by simp only [Hp]; ring
  let b1 p ξ := (hwb p ξ).1; let b2 p ξ := (hwb p ξ).2.1; let b3 p ξ := (hwb p ξ).2.2.1
  let b4 p ξ := (hwb p ξ).2.2.2; let c1 p := (hwc p).1; let c2 p := (hwc p).2.1
  let c3 p := (hwc p).2.2.1; let c4 p := (hwc p).2.2.2
  have h1 := hsSumLe (mp1 d) hr hr1 h_sym h_mod hm_p ha_s hS (fun p ↦ ⟨(c4 p).aestronglyMeasurable,
    b4 p⟩) (fun p ↦ mul3U (c1 p) (c2 p) (c3 p) (b1 p) (b2 p) (b3 p)) (fun p q ↦ by
    simp only [Hp, e1_ap]; ring) (modelF1_eq_hilbertSchmidtIntegralCLM aN cs sk jN jQ jM _
    (h_mod.comp_measurePreserving (mp1 d)).coeFn_toLp).symm ha_l1
  have h2 := hsSumLe (mp2 d) hr hr1 h_sym h_mod hm_p ha_s hS (fun p ↦ ⟨(c3 p).aestronglyMeasurable,
    b3 p⟩) (fun p ↦ mul3U (c1 p) (c2 p) (c4 p) (b1 p) (b2 p) (b4 p)) (fun p q ↦ by
    simp only [Hp, e2_ap]; ring) (modelF2_eq_hilbertSchmidtIntegralCLM aN cs sk jN jQ jM _
    (h_mod.comp_measurePreserving (mp2 d)).coeFn_toLp).symm ha_l1
  have h3 := hsSumLe (mp3 d) hr hr1 h_sym h_mod hm_p ha_s hS (fun p ↦ mul2U (c2 p) (c4 p) (b2 p)
    (b4 p)) (fun p ↦ mul2U (c1 p) (c3 p) (b1 p) (b3 p)) (fun p q ↦ by simp only [Hp, e3_ap]; ring)
    (modelF3_eq_hilbertSchmidtIntegralCLM aN cs sk jN jQ jM _
      (h_mod.comp_measurePreserving (mp3 d)).coeFn_toLp).symm ha_l1
  have h4 := hsSumLe (mp4 d) hr hr1 h_sym h_mod hm_p ha_s hS (fun p ↦ mul2U (c1 p) (c4 p) (b1 p)
    (b4 p)) (fun p ↦ mul2U (c2 p) (c3 p) (b2 p) (b3 p)) (fun p q ↦ by simp only [Hp, e4_ap]; ring)
    (modelF4_eq_hilbertSchmidtIntegralCLM aN cs sk jN jQ jM _
      (h_mod.comp_measurePreserving (mp4 d)).coeFn_toLp).symm ha_l1
  exact ⟨h1.1, h2.1, h3.1, h4.1, h1.2, h2.2, h3.2, h4.2⟩
/-- **Corollary `cor:symbol-flat` (`F₁` Schatten estimate).** -/
theorem schatten_symbolF1_le {d K : ℕ} (hK : 4 * d < K) (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 2 ≤ r) (aN : ℝ) (sk : SoftIncidenceKernel d) (jN jQ jM : ℕ)
      (m : JointFreq d → ℝ) (hm : ContDiff ℝ K m) (hm_bdd : ∀ k : Fin (K + 1), BddAbove
        (Set.range fun y ↦ ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM m) y‖)),
      ((schatten ℝ r (by linarith)).gauge (symbolF1 d aN cs sk m jN jQ jM
        (memLp_symbolKernel aN cs sk jN jQ jM hm hm_bdd))).toReal ≤ C * |aN| * sk.const *
        symbolNorm K jN jQ jM m * (dyadicScale jN) ^ ((d : ℝ) / 2) * (dyadicScale jQ) ^
        ((d : ℝ) / 2) * (dyadicScale jM) ^ ((d : ℝ) / r) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := symFlatBd hK cs; obtain ⟨C₂, _, hC₂⟩ := schatten_modelF1_le cs
  exact ⟨C₁ * C₂, by positivity, fun {r} hr aN sk jN jQ jM m hm hm_bdd ↦ ((hC₁ hr aN sk jN jQ jM
    m hm hm_bdd).1.trans (mul_le_mul_of_nonneg_left (hC₂ hr aN sk jN jQ jM)
    (mul_nonneg hC₁0 (symNormNN hm_bdd)))).trans_eq (by ring)⟩
/-- **Corollary `cor:symbol-flat` (`F₂` Schatten estimate).** -/
theorem schatten_symbolF2_le {d K : ℕ} (hK : 4 * d < K) (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 2 ≤ r) (aN : ℝ) (sk : SoftIncidenceKernel d) (jN jQ jM : ℕ)
      (m : JointFreq d → ℝ) (hm : ContDiff ℝ K m) (hm_bdd : ∀ k : Fin (K + 1), BddAbove
        (Set.range fun y ↦ ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM m) y‖)),
      ((schatten ℝ r (by linarith)).gauge (symbolF2 d aN cs sk m jN jQ jM
        (memLp_symbolKernel aN cs sk jN jQ jM hm hm_bdd))).toReal ≤ C * |aN| * sk.const *
        symbolNorm K jN jQ jM m * (dyadicScale jN) ^ ((d : ℝ) / 2) * (dyadicScale jM) ^
        ((d : ℝ) / 2) * (dyadicScale jQ) ^ ((d : ℝ) / r) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := symFlatBd hK cs; obtain ⟨C₂, _, hC₂⟩ := schatten_modelF2_le cs
  exact ⟨C₁ * C₂, by positivity, fun {r} hr aN sk jN jQ jM m hm hm_bdd ↦ ((hC₁ hr aN sk jN jQ jM
    m hm hm_bdd).2.1.trans (mul_le_mul_of_nonneg_left (hC₂ hr aN sk jN jQ jM)
    (mul_nonneg hC₁0 (symNormNN hm_bdd)))).trans_eq (by ring)⟩
/-- **Corollary `cor:symbol-flat` (`F₃, F₄` Schatten estimate).** -/
theorem schatten_symbolF3_add_F4_le {d K : ℕ} (hK : 4 * d < K) (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 2 ≤ r) (aN : ℝ) (sk : SoftIncidenceKernel d) (jN jQ jM : ℕ)
      (m : JointFreq d → ℝ) (hm : ContDiff ℝ K m) (hm_bdd : ∀ k : Fin (K + 1), BddAbove
        (Set.range fun y ↦ ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM m) y‖)),
      let h_sym := memLp_symbolKernel aN cs sk jN jQ jM hm hm_bdd
      ((schatten ℝ r (by linarith)).gauge (symbolF3 d aN cs sk m jN jQ jM h_sym)).toReal +
        ((schatten ℝ r (by linarith)).gauge (symbolF4 d aN cs sk m jN jQ jM h_sym)).toReal ≤ C *
        |aN| * sk.const * symbolNorm K jN jQ jM m * (dyadicScale jQ) ^ ((d : ℝ) / 2) *
        (dyadicScale jM) ^ ((d : ℝ) / 2) * (dyadicScale jN) ^ ((d : ℝ) / r) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := symFlatBd hK cs; obtain ⟨C₂, _, hC₂⟩ := schatten_modelF3_add_F4_le cs
  exact ⟨C₁ * C₂, by positivity, fun {r} hr aN sk jN jQ jM m hm hm_bdd ↦
    let h := hC₁ hr aN sk jN jQ jM m hm hm_bdd
    ((add_le_add h.2.2.1 h.2.2.2.1).trans_eq (mul_add _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left (hC₂ hr aN sk jN jQ jM) (mul_nonneg hC₁0 (symNormNN
        hm_bdd))).trans_eq (by ring))⟩
/-- **Corollary `cor:symbol-flat` (combined four-flattening Schatten bound).** -/
theorem schatten_symbolFlattening_le {d K : ℕ} (hK : 4 * d < K) (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 2 ≤ r) (aN : ℝ) (sk : SoftIncidenceKernel d) (jN jQ jM : ℕ)
      (m : JointFreq d → ℝ) (hm : ContDiff ℝ K m) (hm_bdd : ∀ k : Fin (K + 1), BddAbove
        (Set.range fun y ↦ ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM m) y‖)),
      let h_sym := memLp_symbolKernel aN cs sk jN jQ jM hm hm_bdd
      ((schatten ℝ r (by linarith)).gauge (symbolF1 d aN cs sk m jN jQ jM h_sym)).toReal +
        ((schatten ℝ r (by linarith)).gauge (symbolF2 d aN cs sk m jN jQ jM h_sym)).toReal +
        ((schatten ℝ r (by linarith)).gauge (symbolF3 d aN cs sk m jN jQ jM h_sym)).toReal +
        ((schatten ℝ r (by linarith)).gauge (symbolF4 d aN cs sk m jN jQ jM h_sym)).toReal ≤
        C * |aN| * sk.const * symbolNorm K jN jQ jM m * dyadicFlatScale d r jN jQ jM := by
  obtain ⟨C₁, _, hC₁⟩ := schatten_symbolF1_le hK cs; obtain ⟨C₂, _, hC₂⟩ :=
    schatten_symbolF2_le hK cs; obtain ⟨C₃, _, hC₃⟩ := schatten_symbolF3_add_F4_le hK cs
  refine ⟨max C₁ (max C₂ C₃), by positivity, fun {r} hr aN sk jN jQ jM m hm hm_bdd ↦ ?_⟩
  have hck : 0 ≤ sk.const := SoftIncidenceKernel.const_def sk ▸
    (integral_nonneg fun _ ↦ abs_nonneg _).trans (le_max_left _ _)
  have hsn := symNormNN hm_bdd; have hdN := (dyadicScale_pos jN).le
  have hdQ := (dyadicScale_pos jQ).le; have hdM := (dyadicScale_pos jM).le
  have h123 := add_le_add (add_le_add (hC₁ hr aN sk jN jQ jM m hm hm_bdd)
    (hC₂ hr aN sk jN jQ jM m hm hm_bdd)) (hC₃ hr aN sk jN jQ jM m hm hm_bdd)
  rw [← add_assoc] at h123; refine h123.trans ?_; rw [dyadicFlatScale_apply, mul_add, mul_add]
  simp only [mul_assoc]; gcongr <;> simp only [le_max_iff, le_refl, true_or, or_true]
/-- **Corollary `cor:symbol-flat` (operator-norm bounds for `symbolF1`--`symbolF4`).** -/
theorem opNorm_symbolFlattening_le {d K : ℕ} (hK : 4 * d < K) (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (aN : ℝ) (sk : SoftIncidenceKernel d) (jN jQ jM : ℕ)
      (m : JointFreq d → ℝ) (hm : ContDiff ℝ K m) (hm_bdd : ∀ k : Fin (K + 1), BddAbove
        (Set.range fun y ↦ ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM m) y‖)),
      let h_sym := memLp_symbolKernel aN cs sk jN jQ jM hm hm_bdd
      let l1 := ∫ z, |sk.kernel z| ∂volume
      ‖symbolF1 d aN cs sk m jN jQ jM h_sym‖ ≤ C * |aN| * l1 * symbolNorm K jN jQ jM m *
        (dyadicScale jN) ^ ((d : ℝ) / 2) * (dyadicScale jQ) ^ ((d : ℝ) / 2) ∧
      ‖symbolF2 d aN cs sk m jN jQ jM h_sym‖ ≤ C * |aN| * l1 * symbolNorm K jN jQ jM m *
        (dyadicScale jN) ^ ((d : ℝ) / 2) * (dyadicScale jM) ^ ((d : ℝ) / 2) ∧
      ‖symbolF3 d aN cs sk m jN jQ jM h_sym‖ + ‖symbolF4 d aN cs sk m jN jQ jM h_sym‖ ≤ C * |aN| *
        l1 * symbolNorm K jN jQ jM m * (dyadicScale jQ) ^ ((d : ℝ) / 2) *
        (dyadicScale jM) ^ ((d : ℝ) / 2) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := symFlatBd hK cs; obtain ⟨C₁, _, hC₁⟩ := opNorm_modelF1_le cs
  obtain ⟨C₂, _, hC₂⟩ := opNorm_modelF2_le cs; obtain ⟨C₃, _, hC₃⟩ := opNorm_modelF3_add_F4_le cs
  let M := max C₁ (max C₂ C₃); refine ⟨C₀ * M, by positivity, fun aN sk jN jQ jM m hm hm_bdd ↦ ?_⟩
  let l1 := ∫ z, |sk.kernel z| ∂volume; have hl1 : 0 ≤ l1 := integral_nonneg fun _ ↦ abs_nonneg _
  have hsn := symNormNN hm_bdd; have hdN := (dyadicScale_pos jN).le
  have hdQ := (dyadicScale_pos jQ).le; have hdM := (dyadicScale_pos jM).le
  obtain ⟨_, _, _, _, hO1, hO2, hO3, hO4⟩ := hC₀ (le_refl (2 : ℝ)) aN sk jN jQ jM m hm hm_bdd
  have h1 : _ ≤ M * |aN| * l1 * dyadicScale jN ^ ((d : ℝ) / 2) * dyadicScale jQ ^ ((d : ℝ) / 2) :=
    (hC₁ aN sk jN jQ jM).trans (by gcongr; exact le_max_left _ _)
  have h2 : _ ≤ M * |aN| * l1 * dyadicScale jN ^ ((d : ℝ) / 2) * dyadicScale jM ^ ((d : ℝ) / 2) :=
    (hC₂ aN sk jN jQ jM).trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  have h3 : _ ≤ M * |aN| * l1 * dyadicScale jQ ^ ((d : ℝ) / 2) * dyadicScale jM ^ ((d : ℝ) / 2) :=
    (hC₃ aN sk jN jQ jM).trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))
  refine ⟨(hO1.trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg hC₀0 hsn))).trans_eq (by ring),
    (hO2.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC₀0 hsn))).trans_eq (by ring),
    ((add_le_add hO3 hO4).trans_eq (mul_add _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left h3 (mul_nonneg hC₀0 hsn)).trans_eq (by ring))⟩
end SymbolFlattenings

/-! ### 3. Galerkin-Truncated Base Kernel Flattenings (`\eqref{eq:base-kernel}`) -/
section BaseFlattenings
/-- Square-integrability of `baseKernel` whenever `m Λ jN jQ jM u` is measurable and bounded. -/
lemma memLp_baseKernel_of_bound {d : ℕ} (kDet : ℕ → ℝ) (cs : CutoffSystem d)
    (gm : GalerkinMultipliers d) (sk : SoftIncidenceKernel d)
    (m : GalerkinCutoff → ℕ → ℕ → ℕ → (ℝ × ℝ) → JointFreq d → ℝ) (Λ : GalerkinCutoff)
    (jN jQ jM : ℕ) (u : ℝ × ℝ) (hm_meas : AEStronglyMeasurable (m Λ jN jQ jM u) volume)
    {M : ℝ} (hm_bd : ∀ x, |m Λ jN jQ jM u x| ≤ M) :
    MemLp (baseKernel kDet cs gm sk m Λ jN jQ jM u) 2 volume := by
  refine MemLp.ae_eq (.of_forall fun x ↦ ?_) (memLp_symbolKernel_of_bound (kDet jN) cs sk
    ((((gm.smooth1 Λ).continuous.comp continuous_fst).mul ((gm.smooth2 Λ).continuous.comp
      (continuous_fst.comp continuous_snd))).aestronglyMeasurable.mul hm_meas)
    (fun x ↦ by dsimp only [Pi.mul_apply, Function.comp_apply]; rw [abs_mul]; exact
      (mul_le_of_le_one_left (abs_nonneg _) (abs_mul_le_one (gm.abs_le_one1 Λ _)
        (gm.abs_le_one2 Λ _))).trans (hm_bd x)) jN jQ jM)
  simp only [symbolKernel_apply, baseKernel_apply, rhoGalerkin1_apply, rhoGalerkin2_apply,
    Pi.mul_apply, Function.comp_apply]; ring
/-- Square-integrability of `baseKernel` for a `C^K` amplitude `m Λ jN jQ jM u`. -/
lemma memLp_baseKernel {d K : ℕ} (kDet : ℕ → ℝ) (cs : CutoffSystem d) (gm : GalerkinMultipliers d)
    (sk : SoftIncidenceKernel d) (m : GalerkinCutoff → ℕ → ℕ → ℕ → (ℝ × ℝ) → JointFreq d → ℝ)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ℝ × ℝ) (hm : ContDiff ℝ K (m Λ jN jQ jM u))
    (hm_bdd : ∀ k : Fin (K + 1), BddAbove (Set.range fun y ↦ ‖iteratedFDeriv ℝ k
      (rescaledAmplitude jN jQ jM (m Λ jN jQ jM u)) y‖)) :
    MemLp (baseKernel kDet cs gm sk m Λ jN jQ jM u) 2 volume := memLp_baseKernel_of_bound kDet cs gm
  sk m Λ jN jQ jM u hm.continuous.aestronglyMeasurable (abs_amplitude_le_symbolNorm jN jQ jM hm_bdd)
/-- First oriented flattening `F₁ : L²_{ℓ,η,q} → L²_n` of `baseKernel`. -/
def baseF1 {d : ℕ} (kDet : ℕ → ℝ) (cs : CutoffSystem d) (gm : GalerkinMultipliers d)
    (sk : SoftIncidenceKernel d) (m : GalerkinCutoff → ℕ → ℕ → ℕ → (ℝ × ℝ) → JointFreq d → ℝ)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ℝ × ℝ) (hB : MemLp (baseKernel kDet cs gm sk m Λ jN
    jQ jM u) 2 volume) : L2Freq3 d →L[ℝ] L2Freq d := kernelF1 _ hB
/-- Second oriented flattening `F₂ : L²_{ℓ,η,n} → L²_q` of `baseKernel`. -/
def baseF2 {d : ℕ} (kDet : ℕ → ℝ) (cs : CutoffSystem d) (gm : GalerkinMultipliers d)
    (sk : SoftIncidenceKernel d) (m : GalerkinCutoff → ℕ → ℕ → ℕ → (ℝ × ℝ) → JointFreq d → ℝ)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ℝ × ℝ) (hB : MemLp (baseKernel kDet cs gm sk m Λ jN
    jQ jM u) 2 volume) : L2Freq3 d →L[ℝ] L2Freq d := kernelF2 _ hB
/-- Third oriented flattening `F₃ : L²_{ℓ,q} → L²_{η,n}` of `baseKernel`. -/
def baseF3 {d : ℕ} (kDet : ℕ → ℝ) (cs : CutoffSystem d) (gm : GalerkinMultipliers d)
    (sk : SoftIncidenceKernel d) (m : GalerkinCutoff → ℕ → ℕ → ℕ → (ℝ × ℝ) → JointFreq d → ℝ)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ℝ × ℝ) (hB : MemLp (baseKernel kDet cs gm sk m Λ jN
    jQ jM u) 2 volume) : L2Freq2 d →L[ℝ] L2Freq2 d := kernelF3 _ hB
/-- Fourth oriented flattening `F₄ : L²_{η,q} → L²_{ℓ,n}` of `baseKernel`. -/
def baseF4 {d : ℕ} (kDet : ℕ → ℝ) (cs : CutoffSystem d) (gm : GalerkinMultipliers d)
    (sk : SoftIncidenceKernel d) (m : GalerkinCutoff → ℕ → ℕ → ℕ → (ℝ × ℝ) → JointFreq d → ℝ)
    (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ℝ × ℝ) (hB : MemLp (baseKernel kDet cs gm sk m Λ jN
    jQ jM u) 2 volume) : L2Freq2 d →L[ℝ] L2Freq2 d := kernelF4 _ hB
/-- Uniform Schatten `r`-norm flattening estimate for `baseKernel` (`\eqref{eq:base-kernel}`). -/
theorem schatten_baseFlattening_le {d K : ℕ} (hK : 4 * d < K) (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 2 ≤ r) (kDet : ℕ → ℝ) (gm : GalerkinMultipliers d)
      (sk : SoftIncidenceKernel d) (m : GalerkinCutoff → ℕ → ℕ → ℕ → (ℝ × ℝ) → JointFreq d → ℝ)
      (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ℝ × ℝ) (hm : ContDiff ℝ K (m Λ jN jQ jM u))
      (hm_bdd : ∀ k : Fin (K + 1), BddAbove (Set.range fun y ↦ ‖iteratedFDeriv ℝ k
        (rescaledAmplitude jN jQ jM (m Λ jN jQ jM u)) y‖)),
      let h_base := memLp_baseKernel kDet cs gm sk m Λ jN jQ jM u hm hm_bdd
      ((schatten ℝ r (by linarith)).gauge (baseF1 kDet cs gm sk m Λ jN jQ jM u h_base)).toReal +
        ((schatten ℝ r (by linarith)).gauge (baseF2 kDet cs gm sk m Λ jN jQ jM u h_base)).toReal +
        ((schatten ℝ r (by linarith)).gauge (baseF3 kDet cs gm sk m Λ jN jQ jM u h_base)).toReal +
        ((schatten ℝ r (by linarith)).gauge (baseF4 kDet cs gm sk m Λ jN jQ jM u h_base)).toReal ≤
        C * |kDet jN| * sk.const * symbolNorm K jN jQ jM (m Λ jN jQ jM u) *
        dyadicFlatScale d r jN jQ jM := by
  obtain ⟨C, hC0, hC⟩ := schatten_symbolFlattening_le hK cs
  refine ⟨C, hC0, fun {r} hr kDet gm sk m Λ jN jQ jM u hm hm_bdd ↦ ?_⟩
  have h_sym := memLp_symbolKernel (kDet jN) cs sk jN jQ jM hm hm_bdd
  have h_base := memLp_baseKernel kDet cs gm sk m Λ jN jQ jM u hm hm_bdd
  have hpt x : baseKernel kDet cs gm sk m Λ jN jQ jM u x = gm.mult1 Λ x.1 * gm.mult2 Λ x.2.1 *
      symbolKernel d (kDet jN) cs sk (m Λ jN jQ jM u) jN jQ jM x := by
    simp only [baseKernel_apply, symbolKernel_apply, rhoGalerkin1_apply, rhoGalerkin2_apply]; ring
  have h12m : AEStronglyMeasurable (fun q : F3 d ↦ gm.mult1 Λ q.1 * gm.mult2 Λ q.2.1) volume :=
    (((gm.smooth1 Λ).continuous.comp continuous_fst).mul ((gm.smooth2 Λ).continuous.comp
      (continuous_fst.comp continuous_snd))).aestronglyMeasurable
  let h12b (q : F3 d) := abs_mul_le_one (gm.abs_le_one1 Λ q.1) (gm.abs_le_one2 Λ q.2.1)
  have gmM {u : FreqSpace d → ℝ} (hu : Continuous u) : AEStronglyMeasurable
      (fun q : F2 d ↦ u q.1) volume := (hu.comp continuous_fst).aestronglyMeasurable
  have h1 := hsUnitBdR (mp1 d) hr h_sym h_base aestronglyMeasurable_const (fun _ ↦ abs_one.le)
    h12m h12b fun p ↦ by rw [hpt, e1_ap]; ring
  have h2 := hsUnitBdR (mp2 d) hr h_sym h_base aestronglyMeasurable_const (fun _ ↦ abs_one.le)
    h12m h12b fun p ↦ by rw [hpt, e2_ap]; ring
  have h3 := hsUnitBdR (mp3 d) hr h_sym h_base (gmM (gm.smooth2 Λ).continuous)
    (fun q ↦ gm.abs_le_one2 Λ q.1) (gmM (gm.smooth1 Λ).continuous) (fun q ↦ gm.abs_le_one1 Λ q.1)
    fun p ↦ by rw [hpt, e3_ap]; ring
  have h4 := hsUnitBdR (mp4 d) hr h_sym h_base (gmM (gm.smooth1 Λ).continuous)
    (fun q ↦ gm.abs_le_one1 Λ q.1) (gmM (gm.smooth2 Λ).continuous) (fun q ↦ gm.abs_le_one2 Λ q.1)
    fun p ↦ by rw [hpt, e4_ap]
  have hsym := hC hr (kDet jN) sk jN jQ jM (m Λ jN jQ jM u) hm hm_bdd
  dsimp only [symbolF1, symbolF2, symbolF3, symbolF4, kernelF1, kernelF2, kernelF3, kernelF4,
    baseF1, baseF2, baseF3, baseF4] at hsym ⊢; linarith
end BaseFlattenings

/-! ### 4. Hilbert-Tensor $L^2$ Bridge and `FourFlatteningSystem` -/
section HilbertTensorBridge
private lemma phtEqTmul {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u : U) (v : V) : pureHilbertTensor u v =
    _root_.HilbertTensor.tmul ℝ u v := by rw [pureHilbertTensor_def, _root_.HilbertTensor.tmul_def]
private abbrev VF (d : ℕ) := (volume : Measure (FreqSpace d))
private lemma mpId2 (d : ℕ) : MeasurePreserving (id : F2 d → _) volume (volume.prod volume) :=
  ⟨measurable_id, by rw [Measure.map_id, Measure.volume_eq_prod]⟩
private lemma mpId2S (d : ℕ) : MeasurePreserving (id : F2 d → _) (volume.prod volume) volume :=
  ⟨measurable_id, by rw [Measure.map_id, ← Measure.volume_eq_prod]⟩
private def lpVol2Equiv (d : ℕ) : Lp ℝ 2 ((VF d).prod (VF d)) ≃ₗᵢ[ℝ] L2Freq2 d :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (mpId2 d) (mpId2S d) (.of_forall fun _ ↦ rfl)
private lemma mpPA3 (d : ℕ) : MeasurePreserving (MeasurableEquiv.prodAssoc : F2 d × FreqSpace d →
    F3 d) (volume.prod volume) volume := by
  simp only [Measure.volume_eq_prod]; exact measurePreserving_prodAssoc _ _ _
private def paL2Equiv (d : ℕ) : Lp ℝ 2 ((volume : Measure (F2 d)).prod (VF d)) ≃ₗᵢ[ℝ] L2Freq3 d :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (mpPA3 d).symm (mpPA3 d) (.of_forall fun _ ↦ rfl)
/-- Unitary identification `HilbertTensor (L2Freq d) (L2Freq d) ≃ₗᵢ[ℝ] L2Freq2 d`. -/
def hilbertTensorL2Equiv (d : ℕ) : HilbertTensor (L2Freq d) (L2Freq d) ≃ₗᵢ[ℝ] L2Freq2 d :=
  (_root_.HilbertTensor.fubiniIsometry ℝ volume volume).trans (lpVol2Equiv d)
/-- Unitary identification `HilbertTensor (HilbertTensor L2 L2) L2 ≃ₗᵢ[ℝ] L2Freq3 d`. -/
def hilbertTensor3L2Equiv (d : ℕ) : HilbertTensor (HilbertTensor (L2Freq d) (L2Freq d))
    (L2Freq d) ≃ₗᵢ[ℝ] L2Freq3 d := (_root_.HilbertTensor.congrIsometry (hilbertTensorL2Equiv d)
  (.refl ℝ (L2Freq d))).trans ((_root_.HilbertTensor.fubiniIsometry ℝ volume volume).trans
    (paL2Equiv d))
/-- Almost-everywhere representative of `hilbertTensorL2Equiv d (pureHilbertTensor a b)`. -/
lemma coeFn_hilbertTensorL2Equiv_pure (d : ℕ) (a b : L2Freq d) : (hilbertTensorL2Equiv d
    (pureHilbertTensor a b) : FreqSpace d × FreqSpace d → ℝ) =ᵐ[volume] fun p ↦ a p.1 * b p.2 := by
  rw [phtEqTmul a b, hilbertTensorL2Equiv, LinearIsometryEquiv.trans_apply,
    _root_.HilbertTensor.fubiniIsometry_tmul]
  exact (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ (mpId2 d) (mpId2S d) (.of_forall fun _ ↦ rfl)
    _).trans ((mpId2 d).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_prodMul a b))
/-- Almost-everywhere representative of `hilbertTensor3L2Equiv d` on pure tensors. -/
lemma coeFn_hilbertTensor3L2Equiv_pure (d : ℕ) (a b c : L2Freq d) : (hilbertTensor3L2Equiv d
    (pureHilbertTensor (pureHilbertTensor a b) c) : FreqSpace d × FreqSpace d × FreqSpace d → ℝ)
    =ᵐ[volume] fun p ↦ a p.1 * b p.2.1 * c p.2.2 := by
  let e₁ := _root_.HilbertTensor.congrIsometry (hilbertTensorL2Equiv d) (.refl ℝ (L2Freq d))
  let e₂ := _root_.HilbertTensor.fubiniIsometry ℝ (volume : Measure (F2 d)) (VF d)
  rw [(congrArg (hilbertTensor3L2Equiv d) (phtEqTmul _ c)).trans <| (LinearIsometryEquiv.trans_apply
    e₁ _ _).trans <| (LinearIsometryEquiv.trans_apply e₂ _ _).trans <| congrArg (paL2Equiv
    d) ((congrArg e₂ ((_root_.HilbertTensor.congrIsometry_tmul (hilbertTensorL2Equiv d) (.refl ℝ
    (L2Freq d)) _ c).trans (by rw [LinearIsometryEquiv.coe_refl, id_eq]))).trans
    (_root_.HilbertTensor.fubiniIsometry_tmul _ c))]
  have hq : (Lp.prodMul (hilbertTensorL2Equiv d (pureHilbertTensor a b)) c : (FreqSpace d ×
      FreqSpace d) × FreqSpace d → ℝ) =ᵐ[volume.prod volume] fun q ↦ a q.1.1 * b q.1.2 * c q.2 := by
    filter_upwards [Lp.coeFn_prodMul _ c, Measure.quasiMeasurePreserving_fst.ae_eq_comp
      (coeFn_hilbertTensorL2Equiv_pure d a b)] with q h1 h2
    dsimp only [Function.comp_apply] at h2; rw [h1, h2]
  exact (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ (mpPA3 d).symm (mpPA3 d) (.of_forall fun _ ↦ rfl)
    _).trans (((mpPA3 d).symm.quasiMeasurePreserving.ae_eq_comp hq).mono fun ⟨_, _, _⟩ h ↦ h)
private def pureHilbertL (U V : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] : U →L[ℝ] V →L[ℝ] HilbertTensor U V :=
  (ContinuousLinearMap.compL ℝ V (U ⊗[ℝ] V) (HilbertTensor U V)
    UniformSpace.Completion.toComplL).comp (TensorProduct.mkL ℝ U V)
/-- Bounded four-linear form `ℋ_H(a, b, c, e) = ∫ H(ℓ, η, q, n) a(ℓ) b(η) c(q) e(n)`. -/
def fourLinearFormOfL2Kernel {d : ℕ} (H : JointFreq d → ℝ) (hH : MemLp H 2 volume) :
    FourLinearForm (L2Freq d) (L2Freq d) (L2Freq d) (L2Freq d) :=
  let H12 := HilbertTensor (L2Freq d) (L2Freq d); let H123 := HilbertTensor H12 (L2Freq d)
  let φ := (innerSL ℝ (E := L2Freq d)).comp (kernelF1 H hH ∘L
    (hilbertTensor3L2Equiv d).toLinearIsometry.toContinuousLinearMap)
  (ContinuousLinearMap.compL ℝ (L2Freq d) H12 (L2Freq d →L[ℝ] L2Freq d →L[ℝ] ℝ)
    ((ContinuousLinearMap.compL ℝ (L2Freq d) H123 (L2Freq d →L[ℝ] ℝ) φ).comp
      (pureHilbertL H12 (L2Freq d)))).comp (pureHilbertL (L2Freq d) (L2Freq d))
private lemma formOfL2EqInner {d : ℕ} (H : JointFreq d → ℝ) (hH : MemLp H 2 volume)
    (a b c e : L2Freq d) : fourLinearFormOfL2Kernel H hH a b c e = ⟪kernelF1 H hH
    (hilbertTensor3L2Equiv d (pureHilbertTensor (pureHilbertTensor a b) c)), e⟫ := by
  simp only [fourLinearFormOfL2Kernel, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, pureHilbertL, pureHilbertTensor_def]; rfl
private lemma innerT3 {d : ℕ} (H : JointFreq d → ℝ) (hH : MemLp H 2 volume)
    {e : F31 d ≃ᵐ JointFreq d} (he : MeasurePreserving e (volume.prod volume) volume)
    (x₁ x₂ x₃ y a b c f : L2Freq d) (hpt : ∀ p, H (e p) * y p.1 * (x₁ p.2.1 * x₂ p.2.2.1 *
      x₃ p.2.2.2) = H (e p) * a (e p).1 * b (e p).2.1 * c (e p).2.2.1 * f (e p).2.2.2) :
    ⟪hsOp he hH (hilbertTensor3L2Equiv d (pureHilbertTensor (pureHilbertTensor x₁ x₂) x₃)), y⟫ =
      ∫ x : JointFreq d, H x * a x.1 * b x.2.1 * c x.2.2.1 * f x.2.2.2 ∂volume := by
  refine Eq.trans ?_ (he.integral_comp' _)
  rw [real_inner_comm, inner_hilbertSchmidtIntegralCLM_right]; refine integral_congr_ae ?_
  filter_upwards [(hH.comp_measurePreserving he).coeFn_toLp, Measure.quasiMeasurePreserving_snd
    |>.ae_eq_comp (coeFn_hilbertTensor3L2Equiv_pure d x₁ x₂ x₃)] with p hp1 hp2
  dsimp only [Function.comp_apply] at hp2; simp only [hp1, hp2, Function.comp_apply,
    starRingEnd_apply, star_trivial]; rw [mul_comm (y p.1)]; exact hpt p
/-- Integral representation of `fourLinearFormOfL2Kernel`. -/
lemma fourLinearFormOfL2Kernel_apply {d : ℕ} (H : JointFreq d → ℝ) (hH : MemLp H 2 volume)
    (a b c e : L2Freq d) : fourLinearFormOfL2Kernel H hH a b c e = ∫ x : JointFreq d, H x * a x.1 *
    b x.2.1 * c x.2.2.1 * e x.2.2.2 ∂volume := by
  rw [formOfL2EqInner]; exact innerT3 H hH (mp1 d) a b c e a b c e fun p ↦ by
    simp only [e1_ap]; ring
/-- Linearity (subtraction) of `fourLinearFormOfL2Kernel` in the kernel `H`. -/
lemma fourLinearFormOfL2Kernel_sub {d : ℕ} {H₁ H₂ : JointFreq d → ℝ}
    (hH₁ : MemLp H₁ 2 volume) (hH₂ : MemLp H₂ 2 volume) :
    fourLinearFormOfL2Kernel (fun x ↦ H₁ x - H₂ x) (hH₁.sub hH₂) =
      fourLinearFormOfL2Kernel H₁ hH₁ - fourLinearFormOfL2Kernel H₂ hH₂ := by
  let hH₁₂ : MemLp (fun x ↦ H₁ x - H₂ x) 2 volume := hH₁.sub hH₂
  have hsub : kernelF1 (fun x ↦ H₁ x - H₂ x) hH₁₂ = kernelF1 H₁ hH₁ - kernelF1 H₂ hH₂ := by
    dsimp only [kernelF1]; rw [← map_sub hilbertSchmidtIntegralCLM]
    refine congrArg hilbertSchmidtIntegralCLM (Lp.ext ?_)
    filter_upwards [(hH₁₂.comp_measurePreserving (mp1 d)).coeFn_toLp, Lp.coeFn_sub
      ((hH₁.comp_measurePreserving (mp1 d)).toLp (H₁ ∘ e1 d)) ((hH₂.comp_measurePreserving
        (mp1 d)).toLp (H₂ ∘ e1 d)), (hH₁.comp_measurePreserving (mp1 d)).coeFn_toLp,
      (hH₂.comp_measurePreserving (mp1 d)).coeFn_toLp] with p h1 h2 h3 h4
    simp only [Pi.sub_apply, Function.comp_apply] at h1 h2 h3 h4 ⊢; rw [h1, h2, h3, h4]
  ext a b c e; simp only [sub_apply, formOfL2EqInner, hsub, inner_sub_left]
private lemma innerT2 {d : ℕ} (H : JointFreq d → ℝ) (hH : MemLp H 2 volume)
    {e : F22 d ≃ᵐ JointFreq d} (he : MeasurePreserving e (volume.prod volume) volume)
    (x₁ x₂ y₁ y₂ a b c f : L2Freq d) (hpt : ∀ p : F22 d, H (e p) * (y₁ p.1.1 * y₂ p.1.2) *
      (x₁ p.2.1 * x₂ p.2.2) = H (e p) * a (e p).1 * b (e p).2.1 * c (e p).2.2.1 *
      f (e p).2.2.2) : ⟪(hilbertTensorL2Equiv d).symm ((hsOp he hH : L2Freq2 d →L[ℝ] L2Freq2 d)
        (hilbertTensorL2Equiv d (pureHilbertTensor x₁ x₂))), pureHilbertTensor y₁ y₂⟫ =
      fourLinearFormOfL2Kernel H hH a b c f := by
  refine (Eq.trans ?_ (he.integral_comp' _)).trans
    (fourLinearFormOfL2Kernel_apply H hH a b c f).symm
  rw [← (hilbertTensorL2Equiv d).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    real_inner_comm, inner_hilbertSchmidtIntegralCLM_right]; refine integral_congr_ae ?_
  filter_upwards [(hH.comp_measurePreserving he).coeFn_toLp, Measure.quasiMeasurePreserving_fst
    |>.ae_eq_comp (coeFn_hilbertTensorL2Equiv_pure d y₁ y₂), Measure.quasiMeasurePreserving_snd
    |>.ae_eq_comp (coeFn_hilbertTensorL2Equiv_pure d x₁ x₂)] with p hp1 hp2 hp3
  dsimp only [Function.comp_apply] at hp2 hp3; simp only [hp1, hp2, hp3, Function.comp_apply,
    starRingEnd_apply, star_trivial]; rw [mul_comm (y₁ p.1.1 * y₂ p.1.2)]; exact hpt p
/-- Canonical `FourFlatteningSystem` associated with a kernel `H ∈ L²((ℝ^d)^4)`. -/
def fourFlatteningSystemOfL2Kernel {d : ℕ} (H : JointFreq d → ℝ) (hH : MemLp H 2 volume) :
    FourFlatteningSystem (fourLinearFormOfL2Kernel H hH) where
  f1 := (kernelF1 H hH) ∘L (hilbertTensor3L2Equiv d).toLinearIsometry.toContinuousLinearMap
  f2 := (kernelF2 H hH) ∘L (hilbertTensor3L2Equiv d).toLinearIsometry.toContinuousLinearMap
  f3 := (hilbertTensorL2Equiv d).symm.toLinearIsometry.toContinuousLinearMap ∘L
    (kernelF3 H hH) ∘L (hilbertTensorL2Equiv d).toLinearIsometry.toContinuousLinearMap
  f4 := (hilbertTensorL2Equiv d).symm.toLinearIsometry.toContinuousLinearMap ∘L
    (kernelF4 H hH) ∘L (hilbertTensorL2Equiv d).toLinearIsometry.toContinuousLinearMap
  inner_f1 a b c e := (formOfL2EqInner H hH a b c e).symm
  inner_f2 a b c e := (innerT3 H hH (mp2 d) a b e c a b c e fun p ↦ by
    simp only [e2_ap]; ring).trans (fourLinearFormOfL2Kernel_apply H hH a b c e).symm
  inner_f3 a b c e := innerT2 H hH (mp3 d) a c b e a b c e fun p ↦ by simp only [e3_ap]; ring
  inner_f4 a b c e := innerT2 H hH (mp4 d) b c a e a b c e fun p ↦ by simp only [e4_ap]; ring
private lemma gaugeCompR {d : ℕ} {r : ℝ} (hr1 : 1 ≤ r) (T : L2Freq3 d →L[ℝ] L2Freq d) :
    (schatten ℝ r hr1).gauge (T ∘L (hilbertTensor3L2Equiv
      d).toLinearIsometry.toContinuousLinearMap) = (schatten ℝ r hr1).gauge T := by
  convert schatten_gauge_comp_linearIsometryEquiv hr1 T (hilbertTensor3L2Equiv d) (.refl ℝ _)
  ext x; simp
/-- Unitary gauge invariance for `fourFlatteningSystemOfL2Kernel`. -/
lemma schatten_gauge_fourFlatteningSystemOfL2Kernel {d : ℕ} {r : ℝ} (hr : 2 ≤ r)
    (H : JointFreq d → ℝ) (hH : MemLp H 2 volume) :
    let F := fourFlatteningSystemOfL2Kernel H hH; let hr1 : 1 ≤ r := by linarith
    (schatten ℝ r hr1).gauge F.f1 = (schatten ℝ r hr1).gauge (kernelF1 H hH) ∧
    (schatten ℝ r hr1).gauge F.f2 = (schatten ℝ r hr1).gauge (kernelF2 H hH) ∧
    (schatten ℝ r hr1).gauge F.f3 = (schatten ℝ r hr1).gauge (kernelF3 H hH) ∧
    (schatten ℝ r hr1).gauge F.f4 = (schatten ℝ r hr1).gauge (kernelF4 H hH) ∧
    (schatten ℝ r hr1).gauge F.f1 ≠ ∞ ∧ (schatten ℝ r hr1).gauge F.f2 ≠ ∞ ∧
    (schatten ℝ r hr1).gauge F.f3 ≠ ∞ ∧ (schatten ℝ r hr1).gauge F.f4 ≠ ∞ := by
  intro F hr1
  have g1 : (schatten ℝ r hr1).gauge F.f1 = (schatten ℝ r hr1).gauge (kernelF1 H hH) :=
    gaugeCompR hr1 _
  have g2 : (schatten ℝ r hr1).gauge F.f2 = (schatten ℝ r hr1).gauge (kernelF2 H hH) :=
    gaugeCompR hr1 _
  have g3 : (schatten ℝ r hr1).gauge F.f3 = (schatten ℝ r hr1).gauge (kernelF3 H hH) :=
    schatten_gauge_comp_linearIsometryEquiv hr1 _ (hilbertTensorL2Equiv d) _
  have g4 : (schatten ℝ r hr1).gauge F.f4 = (schatten ℝ r hr1).gauge (kernelF4 H hH) :=
    schatten_gauge_comp_linearIsometryEquiv hr1 _ (hilbertTensorL2Equiv d) _
  exact ⟨g1, g2, g3, g4, g1.trans_ne (gaugeHsLt hr _).ne, g2.trans_ne (gaugeHsLt hr _).ne,
    g3.trans_ne (gaugeHsLt hr _).ne, g4.trans_ne (gaugeHsLt hr _).ne⟩
private lemma maxFlatLe {d : ℕ} {r : ℝ} (hr : 2 ≤ r) (H : JointFreq d → ℝ) (hH : MemLp H 2 volume) :
    maxFlatteningSchattenNorm r (by linarith) (fourFlatteningSystemOfL2Kernel H hH) ≤
      sGauge r (by linarith) (kernelF1 H hH) + sGauge r (by linarith) (kernelF2 H hH) +
        sGauge r (by linarith) (kernelF3 H hH) + sGauge r (by linarith) (kernelF4 H hH) := by
  have hg := schatten_gauge_fourFlatteningSystemOfL2Kernel hr H hH
  rw [maxFlatteningSchattenNorm_def, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1]
  have f {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : max (max a b)
      (max c d) ≤ a + b + c + d := max_le (max_le (by linarith) (by linarith)) (max_le (by linarith)
    (by linarith))
  exact f ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
/-- Uniform Schatten `r`-norm bound for `fourFlatteningSystemOfL2Kernel` of `baseKernel`. -/
theorem schatten_baseFourFlattening_le {d K : ℕ} (hK : 4 * d < K) (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 2 ≤ r) (kDet : ℕ → ℝ) (gm : GalerkinMultipliers d)
      (sk : SoftIncidenceKernel d) (m : GalerkinCutoff → ℕ → ℕ → ℕ → (ℝ × ℝ) → JointFreq d → ℝ)
      (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u : ℝ × ℝ) (hm : ContDiff ℝ K (m Λ jN jQ jM u))
      (hm_bdd : ∀ k : Fin (K + 1), BddAbove (Set.range fun y ↦ ‖iteratedFDeriv ℝ k
        (rescaledAmplitude jN jQ jM (m Λ jN jQ jM u)) y‖)),
      let h_base := memLp_baseKernel kDet cs gm sk m Λ jN jQ jM u hm hm_bdd
      let F := fourFlatteningSystemOfL2Kernel (baseKernel kDet cs gm sk m Λ jN jQ jM u) h_base
      (schatten ℝ r (by linarith)).gauge F.f1 ≠ ∞ ∧ (schatten ℝ r (by linarith)).gauge F.f2 ≠ ∞ ∧
      (schatten ℝ r (by linarith)).gauge F.f3 ≠ ∞ ∧ (schatten ℝ r (by linarith)).gauge F.f4 ≠ ∞ ∧
      maxFlatteningSchattenNorm r (by linarith) F ≤ C * |kDet jN| * sk.const *
        symbolNorm K jN jQ jM (m Λ jN jQ jM u) * dyadicFlatScale d r jN jQ jM := by
  obtain ⟨C, hC0, hC⟩ := schatten_baseFlattening_le hK cs
  refine ⟨C, hC0, fun {r} hr kDet gm sk m Λ jN jQ jM u hm hm_bdd ↦ ?_⟩
  have h_base := memLp_baseKernel kDet cs gm sk m Λ jN jQ jM u hm hm_bdd
  have hg := schatten_gauge_fourFlatteningSystemOfL2Kernel hr _ h_base
  exact ⟨hg.2.2.2.2.1, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2,
    (maxFlatLe hr _ h_base).trans (hC hr kDet gm sk m Λ jN jQ jM u hm hm_bdd)⟩
private lemma hsCongr {d : ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {e : α × β ≃ᵐ JointFreq d}
    (he : MeasurePreserving e (μ.prod ν) volume) {H₁ H₂ : JointFreq d → ℝ}
    (hH₁ : MemLp H₁ 2 volume) (hH₂ : MemLp H₂ 2 volume) (h : ∀ x, H₁ x = H₂ x) :
    hsOp he hH₁ = hsOp he hH₂ := by have heq : H₁ = H₂ := funext h; subst heq; rfl
/-- Uniform Schatten `r`-norm bound for time/cutoff differences of `baseKernel`. -/
theorem schatten_baseFourFlattening_diff_le {d K : ℕ} (hK : 4 * d < K) (cs : CutoffSystem d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 2 ≤ r) (kDet : ℕ → ℝ) (gm : GalerkinMultipliers d)
      (sk : SoftIncidenceKernel d) (m : GalerkinCutoff → ℕ → ℕ → ℕ → (ℝ × ℝ) → JointFreq d → ℝ)
      (Λ : GalerkinCutoff) (jN jQ jM : ℕ) (u v : ℝ × ℝ) (hmu : ContDiff ℝ K (m Λ jN jQ jM u))
      (hmv : ContDiff ℝ K (m Λ jN jQ jM v)) (hbu : ∀ k : Fin (K + 1), BddAbove (Set.range fun y ↦
        ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM (m Λ jN jQ jM u)) y‖))
      (hbv : ∀ k : Fin (K + 1), BddAbove (Set.range fun y ↦ ‖iteratedFDeriv ℝ k
        (rescaledAmplitude jN jQ jM (m Λ jN jQ jM v)) y‖)),
      let h_u := memLp_baseKernel kDet cs gm sk m Λ jN jQ jM u hmu hbu
      let h_v := memLp_baseKernel kDet cs gm sk m Λ jN jQ jM v hmv hbv
      let F := fourFlatteningSystemOfL2Kernel (fun x ↦ baseKernel kDet cs gm sk m Λ jN jQ jM u x -
        baseKernel kDet cs gm sk m Λ jN jQ jM v x) (h_u.sub h_v)
      (schatten ℝ r (by linarith)).gauge F.f1 ≠ ∞ ∧ (schatten ℝ r (by linarith)).gauge F.f2 ≠ ∞ ∧
      (schatten ℝ r (by linarith)).gauge F.f3 ≠ ∞ ∧ (schatten ℝ r (by linarith)).gauge F.f4 ≠ ∞ ∧
      maxFlatteningSchattenNorm r (by linarith) F ≤ C * |kDet jN| * sk.const * symbolNorm K jN jQ
        jM (fun x ↦ m Λ jN jQ jM u x - m Λ jN jQ jM v x) * dyadicFlatScale d r jN jQ jM := by
  obtain ⟨C, hC0, hC⟩ := schatten_baseFlattening_le hK cs
  refine ⟨C, hC0, fun {r} hr kDet gm sk m Λ jN jQ jM u v hmu hmv hbu hbv ↦ ?_⟩
  let mD (_ : GalerkinCutoff) (_ _ _ : ℕ) (_ : ℝ × ℝ) (x : JointFreq d) :=
    m Λ jN jQ jM u x - m Λ jN jQ jM v x
  let Hd x := baseKernel kDet cs gm sk m Λ jN jQ jM u x -
    baseKernel kDet cs gm sk m Λ jN jQ jM v x
  have hcd := hmu.sub hmv; have hbd := bddAbove_rescaledAmplitude_sub jN jQ jM hmu hmv hbu hbv
  have hs : MemLp Hd 2 volume := (memLp_baseKernel kDet cs gm sk m Λ jN jQ jM u hmu hbu).sub
    (memLp_baseKernel kDet cs gm sk m Λ jN jQ jM v hmv hbv)
  have hmD := memLp_baseKernel kDet cs gm sk mD Λ jN jQ jM u hcd hbd
  have hk : ∀ x, Hd x = baseKernel kDet cs gm sk mD Λ jN jQ jM u x := fun x ↦ by
    simp only [Hd, baseKernel_apply, mD]; ring
  have hgF := schatten_gauge_fourFlatteningSystemOfL2Kernel hr Hd hs
  refine ⟨hgF.2.2.2.2.1, hgF.2.2.2.2.2.1, hgF.2.2.2.2.2.2.1, hgF.2.2.2.2.2.2.2,
    (maxFlatLe hr Hd hs).trans ?_⟩
  dsimp only [kernelF1, kernelF2, kernelF3, kernelF4]; rw [hsCongr (mp1 d) hs hmD hk,
    hsCongr (mp2 d) hs hmD hk, hsCongr (mp3 d) hs hmD hk, hsCongr (mp4 d) hs hmD hk]
  simpa only [baseF1, baseF2, baseF3, baseF4, kernelF1, kernelF2, kernelF3, kernelF4, mD] using
    hC hr kDet gm sk mD Λ jN jQ jM u hcd hbd
end HilbertTensorBridge
end Papers.arxiv_2606_26065
