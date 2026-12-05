module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noé Corneille, Kristin Kirchner, and Pietro
   Pezzoli Frigerio, "Convergence in Hölder norms for Markovian approximations of stochastic
   Volterra equations", arXiv:2609.17472 (v1), https://arxiv.org/abs/2609.17472. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2609_17472.VolterraKernels
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Volterra Star Product, Resolvent Kernels, Neumann Series, and Grönwall's Inequality

Volterra star product, `𝒱(L^∞; J)` bounds/associativity, resolvent a.e. uniqueness, Bielecki
Neumann-series convergence, non-negativity, and Grönwall's inequality (`arXiv:2609.17472v1`,
`\label{eq:def_star}`, `\label{def:resolvent_eqs}`, `\label{prop:k_integrable_resolvent}`,
`\label{eq:neumann_series}`, `\label{rmk:nonnegative_k_r}`, `\label{lem:gronwall_ineq_1var}`).
-/

@[expose] public section

namespace Papers.arxiv_2609_17472

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

local notation "rμ" => Measure.restrict volume
local notation "vTri" => volterraTriangle
local notation "eNorm" => eVolterraLInftyNorm
local notation "vNorm" => volterraLInftyNorm
local notation "mTri" => measurableSet_volterraTriangle
local notation "mIcc" => measurableSet_Icc
local notation "mIoo" => measurableSet_Ioo
local notation "unc" => Function.uncurry
local notation "evAll" => Filter.Eventually.of_forall
local notation "aeEss" => ENNReal.ae_le_essSup
local notation "aeMem" => ae_restrict_mem
local notation "aeIff" => ae_restrict_iff'
local notation "aePr" => Measure.ae_ae_of_ae_prod
local notation "mulL" => mul_le_mul_of_nonneg_left
local notation "VKL" => IsVolterraKernelLInfty
local notation "lintInd" => lintegral_indicator
local notation "intInd" => integral_indicator
private lemma ae_prod_imp {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {P : ℝ × ℝ → Prop} (h : ∀ᵐ p ∂rμ
  S, P p) : ∀ᵐ p ∂volume.prod volume, p ∈ S → P p := by
  rw [← Measure.volume_eq_prod]; exact (aeIff hS).1 h
private lemma ae_swap {P : ℝ × ℝ → Prop} (h : ∀ᵐ p ∂volume.prod volume, P p) : ∀ᵐ p ∂volume.prod
  volume, P p.swap := (Measure.measurePreserving_swap (μ := volume) (ν :=
  volume)).quasiMeasurePreserving.ae h
private lemma ae_tri {J : Set ℝ} {P : ℝ × ℝ → Prop} (h : ∀ᵐ p ∂rμ (J ×ˢ J), P p) : ∀ᵐ p ∂rμ (vTri
  J), P p := ae_restrict_of_ae_restrict_of_subset (volterraTriangle_subset_prod J) h
/-- For a Volterra kernel `κ` on measurable `J`, a.e. `s ∈ J` has `κ · s = 0` a.e. below `s`. -/
theorem IsVolterraKernel.ae_eq_zero_below {J : Set ℝ} (hJ : MeasurableSet J) {κ : ℝ → ℝ → ℝ} (hκ :
  IsVolterraKernel J κ) : ∀ᵐ s ∂volume.restrict J, ∀ᵐ u ∂volume.restrict (J ∩ Iio s), κ u s = 0 :=
  by have hswap := ae_swap (ae_prod_imp ((hJ.prod hJ).diff (mTri hJ)) hκ.2); rw [aeIff hJ];
       filter_upwards [aePr hswap] with s hs hsJ; rw [aeIff (hJ.inter measurableSet_Iio)];
       filter_upwards [hs] with u hu hu_mem; exact hu ⟨⟨hu_mem.1, hsJ⟩, fun h ↦ not_le_of_gt
       hu_mem.2 h.2.2⟩
/-- Volterra star product `(a ⋆ b)(t, s) = ∫ u in Ioo s t, a t u * b u s` on `△J` (`0` off `△J`). -/
noncomputable def volterraStar (J : Set ℝ) (a b : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ := (volterraTriangle
  J).indicator (fun p ↦ ∫ u in Ioo p.2 p.1, a p.1 u * b u p.2) (t, s)
/-- Unfolding equation for `volterraStar`. -/
@[simp, grind =] theorem volterraStar_apply (J : Set ℝ) (a b : ℝ → ℝ → ℝ) (t s : ℝ) : volterraStar J
  a b t s = (volterraTriangle J).indicator (fun p ↦ ∫ u in Ioo p.2 p.1, a p.1 u * b u p.2) (t, s) :=
  rfl
/-- Value of `volterraStar J a b t s` when `(t, s) ∈ volterraTriangle J`. -/
theorem volterraStar_of_mem_volterraTriangle {J : Set ℝ} (a b : ℝ → ℝ → ℝ) {t s : ℝ} (h : (t, s) ∈
  volterraTriangle J) : volterraStar J a b t s = ∫ u in Ioo s t, a t u * b u s := indicator_of_mem h
  _
/-- Value of `volterraStar J a b t s` when `(t, s) ∉ volterraTriangle J`. -/
theorem volterraStar_of_notMem_volterraTriangle {J : Set ℝ} (a b : ℝ → ℝ → ℝ) {t s : ℝ} (h : (t, s)
  ∉ volterraTriangle J) : volterraStar J a b t s = 0 := indicator_of_notMem h _
local notation "vStar" => volterraStar
local notation "vStar_mem" => volterraStar_of_mem_volterraTriangle
local notation "vStar_nmem" => volterraStar_of_notMem_volterraTriangle
private lemma vsIoo {J : Set ℝ} (a b : ℝ → ℝ → ℝ) {t s : ℝ} (ht : t ∈ J) (hs : s ∈ J) : vStar J a b
  t s = ∫ u in Ioo s t, a t u * b u s := by
  by_cases hst : s ≤ t; (· exact vStar_mem a b ⟨ht, hs, hst⟩);
    (· rw [vStar_nmem a b fun h ↦ hst h.2.2, Ioo_eq_empty fun h ↦ hst h.le, setIntegral_empty])
private lemma memIoo {J : Set ℝ} [hJ : OrdConnected J] {s u t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hu : u
  ∈ Ioo s t) : u ∈ J := hJ.out hs ht ⟨hu.1.le, hu.2.le⟩
private lemma aePrR {J : Set ℝ} {P : ℝ × ℝ → Prop} (hP : MeasurableSet {p : ℝ × ℝ | P p}) (h : ∀ᵐ t
  ∂rμ J, ∀ᵐ s ∂rμ J, P (t, s)) : ∀ᵐ p ∂rμ (J ×ˢ J), P p := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact (Measure.ae_prod_iff_ae_ae hP).2 h
private lemma mVS {J : Set ℝ} (hJ : MeasurableSet J) {a b : ℝ → ℝ → ℝ} (ha : Measurable (unc a)) (hb
  : Measurable (unc b)) : Measurable (unc (vStar J a b)) := by
  let S : Set ((ℝ × ℝ) × ℝ) := {q | q.1.2 < q.2 ∧ q.2 < q.1.1}; have hS : MeasurableSet S :=
    (isOpen_lt (continuous_snd.comp continuous_fst) continuous_snd).measurableSet.inter (isOpen_lt
    continuous_snd (continuous_fst.comp continuous_fst)).measurableSet; let F : (ℝ × ℝ) × ℝ → ℝ :=
    S.indicator fun q ↦ a q.1.1 q.2 * b q.2 q.1.2; have hF : Measurable F := ((ha.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul (hb.comp
    (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).indicator hS; have heq : unc
    (vStar J a b) = (vTri J).indicator fun p ↦ ∫ u, F (p, u) := indicator_congr fun _ _ ↦ (intInd
    mIoo).symm; exact heq ▸ (hF.stronglyMeasurable.integral_prod_right' (ν :=
    volume)).measurable.indicator (mTri hJ)
/-- The Volterra star product of two Volterra kernels on measurable `J` is a Volterra kernel. -/
theorem IsVolterraKernel.volterraStar {J : Set ℝ} (hJ : MeasurableSet J) {a b : ℝ → ℝ → ℝ} (ha :
  IsVolterraKernel J a) (hb : IsVolterraKernel J b) : IsVolterraKernel J
  (Papers.arxiv_2609_17472.volterraStar J a b) := ⟨mVS hJ ha.1 hb.1, (aeMem ((hJ.prod hJ).diff
  (mTri hJ))).mono fun _ hp ↦ vStar_nmem a b hp.2⟩
/-- On order-connected `J`, `volterraStar J a b` matches `∫ u in J, a t u * b u s` a.e. -/
theorem volterraStar_ae_eq_setIntegral {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J] {a b : ℝ
  → ℝ → ℝ} (ha : IsVolterraKernel J a) (hb : IsVolterraKernel J b) : (fun p : ℝ × ℝ ↦ volterraStar J
  a b p.1 p.2) =ᵐ[volume.restrict (J ×ˢ J)] fun p : ℝ × ℝ ↦ ∫ u in J, a p.1 u * b u p.2 := by
  let G : (ℝ × ℝ) × ℝ → ℝ := (J.preimage Prod.snd).indicator fun q ↦ a q.1.1 q.2 * b q.2 q.1.2; have
    hG : Measurable G := ((ha.1.comp ((measurable_fst.comp measurable_fst).prodMk
    measurable_snd)).mul (hb.1.comp (measurable_snd.prodMk (measurable_snd.comp
    measurable_fst)))).indicator (hJ.preimage measurable_snd); have hm2 : Measurable fun p : ℝ × ℝ ↦
    ∫ u in J, a p.1 u * b u p.2 := (by
      have heq : (fun p : ℝ × ℝ ↦ ∫ u in J, a p.1 u * b u p.2) = fun p ↦ ∫ u, G (p, u) :=
        (by ext p; rw [← intInd hJ]; rfl); exact heq ▸ (hG.stronglyMeasurable.integral_prod_right'
        (ν := volume)).measurable); refine aePrR (measurableSet_eq_fun (mVS hJ ha.1 hb.1) hm2) ?_;
    filter_upwards [aeMem hJ, ha.ae_eq_zero_above hJ] with t htJ hat; filter_upwards [aeMem hJ,
    hb.ae_eq_zero_below hJ] with s hsJ hbs; rw [vsIoo a b htJ hsJ, ← intInd mIoo, ← intInd hJ];
    refine integral_congr_ae ?_; filter_upwards [(aeIff (hJ.inter measurableSet_Ioi)).1 hat, (aeIff
    (hJ.inter measurableSet_Iio)).1 hbs, ae_iff.2 (by simp : volume {u : ℝ | ¬u ≠ t} = 0), ae_iff.2
    (by simp : volume {u : ℝ | ¬u ≠ s} = 0)] with u hau hbu hut hus; by_cases huIoo : u ∈ Ioo s t;
    (· rw [indicator_of_mem huIoo, indicator_of_mem (memIoo hsJ htJ huIoo)])
  · rw [indicator_of_notMem huIoo]; by_cases huJ : u ∈ J
    · rw [indicator_of_mem huJ]; by_cases hus_lt : u < s; (· simp [hbu ⟨huJ, hus_lt⟩])
      · have htu : t < u := lt_of_le_of_ne (not_lt.1 fun hut_lt ↦ huIoo ⟨lt_of_le_of_ne (not_lt.1
          hus_lt) (Ne.symm hus), hut_lt⟩) (Ne.symm hut); simp [hau ⟨huJ, htu⟩]
    (· simp [huJ])
private lemma mSlc {a b : ℝ → ℝ → ℝ} (ha : Measurable (unc a)) (hb : Measurable (unc b)) :
  Measurable (unc fun t s ↦ ∫⁻ u in Ioo s t, ‖a t u * b u s‖ₑ) := by
  let Q : (ℝ × ℝ) × ℝ → ℝ≥0∞ := {q | q.1.2 < q.2 ∧ q.2 < q.1.1}.indicator fun q ↦ ‖a q.1.1 q.2 * b
    q.2 q.1.2‖ₑ; have hQ : Measurable Q := (((ha.comp ((measurable_fst.comp measurable_fst).prodMk
    measurable_snd)).mul (hb.comp (measurable_snd.prodMk (measurable_snd.comp
    measurable_fst)))).eNorm).indicator ((isOpen_lt (continuous_snd.comp continuous_fst)
    continuous_snd).measurableSet.inter (isOpen_lt continuous_snd (continuous_fst.comp
    continuous_fst)).measurableSet); have heq : (unc fun t s ↦ ∫⁻ u in Ioo s t, ‖a t u * b u s‖ₑ) =
    fun p ↦ ∫⁻ u, Q (p, u) := funext fun ⟨t, s⟩ ↦ (lintInd mIoo _).symm.trans (lintegral_congr fun u
    ↦ (by by_cases hu : u ∈ Ioo s t <;> simp [Q, hu, ← mem_Ioo]))
  exact heq ▸ hQ.lintegral_prod_right'
private lemma slcLe {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J] {a b : ℝ → ℝ → ℝ} (ha :
  Measurable (unc a)) (hb : Measurable (unc b)) {t : ℝ} (htJ : t ∈ J) : (Measurable fun s : ℝ ↦ ∫⁻ u
  in Ioo s t, ‖a t u * b u s‖ₑ) ∧ ∫⁻ s in J, ∫⁻ u in Ioo s t, ‖a t u * b u s‖ₑ ≤ (∫⁻ u in J, ‖a t
  u‖ₑ) * eNorm J b := by
  let H : ℝ × ℝ → ℝ≥0∞ := {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 < t}.indicator fun q ↦ ‖a t q.2 * b q.2
    q.1‖ₑ; have hH_m : Measurable H := (((ha.of_uncurry_left.comp measurable_snd).mul (hb.comp
    (measurable_snd.prodMk measurable_fst))).eNorm).indicator ((isOpen_lt continuous_fst
    continuous_snd).measurableSet.inter (isOpen_lt continuous_snd continuous_const).measurableSet);
    refine ⟨(mSlc ha hb).of_uncurry_left, ?_⟩; have hpt (s : ℝ) (hsJ : s ∈ J) : ∫⁻ u in Ioo s t, ‖a
    t u * b u s‖ₑ ≤ ∫⁻ u in J, H (s, u) := (by
      rw [← lintInd mIoo, ← lintInd hJ]; refine lintegral_mono fun u ↦ ?_; by_cases hu : u ∈ Ioo s
        t; (· simp [H, hu, memIoo hsJ htJ hu, hu.1, hu.2]); (· simp [hu])); have h1 : ∫⁻ s in J, ∫⁻
    u in Ioo s t, ‖a t u * b u s‖ₑ ≤ ∫⁻ u in J, ∫⁻ s in J, H (s, u) := (setLIntegral_mono_ae
    hH_m.lintegral_prod_right'.aemeasurable (evAll hpt)).trans_eq ((lintegral_prod H
    hH_m.aemeasurable).symm.trans (lintegral_prod_symm H hH_m.aemeasurable)); have h2 : ∫⁻ u in J,
    ∫⁻ s in J, H (s, u) ≤ ∫⁻ u in J, ‖a t u‖ₑ * eNorm J b := lintegral_mono_ae ((aeEss fun u ↦ ∫⁻ s
    in J, ‖b u s‖ₑ).mono fun u hu ↦ (lintegral_mono fun s ↦
    (by by_cases hs : s < u ∧ u < t <;> simp [H, hs, eNorm_mul])).trans ((lintegral_const_mul ‖a t
    u‖ₑ (hb.of_uncurry_left (x := u)).eNorm).trans_le (by gcongr; exact hu)))
  exact h1.trans (h2.trans_eq (lintegral_mul_const _ ha.of_uncurry_left.eNorm))
/-- Submultiplicativity of `eVolterraLInftyNorm` under `volterraStar` on order-connected `J`. -/
theorem eVolterraLInftyNorm_volterraStar_le {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J] {a b
  : ℝ → ℝ → ℝ} (ha : IsVolterraKernel J a) (hb : IsVolterraKernel J b) : eVolterraLInftyNorm J
  (volterraStar J a b) ≤ eVolterraLInftyNorm J a * eVolterraLInftyNorm J b := essSup_le_of_ae_le _
  <| by filter_upwards [aeMem hJ, aeEss fun t ↦ ∫⁻ u in J, ‖a t u‖ₑ] with t htJ hat; obtain ⟨hm,
          hle⟩ := slcLe hJ ha.1 hb.1 htJ; refine (setLIntegral_mono_ae hm.aemeasurable (evAll fun s
          hsJ ↦ ?_)).trans (hle.trans (by gcongr; exact hat)); rw [vsIoo a b htJ hsJ]; exact
          eNorm_integral_le_lintegral_eNorm _
local notation "eStarLe" => eVolterraLInftyNorm_volterraStar_le
/-- `IsVolterraKernelLInfty J` is closed under `volterraStar` on order-connected measurable `J`. -/
theorem IsVolterraKernelLInfty.volterraStar {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J] {a b
  : ℝ → ℝ → ℝ} (ha : IsVolterraKernelLInfty J a) (hb : IsVolterraKernelLInfty J b) :
  IsVolterraKernelLInfty J (Papers.arxiv_2609_17472.volterraStar J a b) := ⟨ha.1.volterraStar hJ
  hb.1, (eStarLe hJ ha.1 hb.1).trans_lt (ENNReal.mul_lt_top ha.2 hb.2)⟩
/-- Real-valued Banach-algebra submultiplicativity of `volterraLInftyNorm` under `volterraStar`. -/
theorem volterraLInftyNorm_volterraStar_le {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J] {a b
  : ℝ → ℝ → ℝ} (ha : IsVolterraKernelLInfty J a) (hb : IsVolterraKernelLInfty J b) :
  volterraLInftyNorm J (volterraStar J a b) ≤ volterraLInftyNorm J a * volterraLInftyNorm J b := by
  simp only [volterraLInftyNorm_apply, ← ENNReal.toReal_mul]; exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top ha.2.ne hb.2.ne) (eStarLe hJ ha.1 hb.1)
/-- `volterraStar` respects almost-everywhere equality on `volterraTriangle J`. -/
theorem volterraStar_congr_ae {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J] {a₁ a₂ b₁ b₂ : ℝ →
  ℝ → ℝ} (ha₁ : Measurable (Function.uncurry a₁)) (ha₂ : Measurable (Function.uncurry a₂)) (hb₁ :
  Measurable (Function.uncurry b₁)) (hb₂ : Measurable (Function.uncurry b₂)) (ha : (fun p : ℝ × ℝ ↦
  a₁ p.1 p.2) =ᵐ[volume.restrict (volterraTriangle J)] fun p ↦ a₂ p.1 p.2) (hb : (fun p : ℝ × ℝ ↦ b₁
  p.1 p.2) =ᵐ[volume.restrict (volterraTriangle J)] fun p ↦ b₂ p.1 p.2) : (fun p : ℝ × ℝ ↦
  volterraStar J a₁ b₁ p.1 p.2) =ᵐ[volume.restrict (J ×ˢ J)] fun p ↦ volterraStar J a₂ b₂ p.1 p.2 :=
  by have ha_prod := ae_prod_imp (mTri hJ) ha; have hb_swap := ae_swap (ae_prod_imp (mTri hJ) hb);
       refine aePrR (measurableSet_eq_fun (mVS hJ ha₁ hb₁) (mVS hJ ha₂ hb₂)) ?_; filter_upwards
       [aeMem hJ, ae_restrict_of_ae (aePr ha_prod)] with t htJ hat; filter_upwards [aeMem hJ,
       ae_restrict_of_ae (aePr hb_swap)] with s hsJ hbs; rw [vsIoo a₁ b₁ htJ hsJ, vsIoo a₂ b₂ htJ
       hsJ]; refine setIntegral_congr_ae mIoo ?_; filter_upwards [hat, hbs] with u hau hbu hu; have
       huJ := memIoo hsJ htJ hu; have hbu' : b₁ u s = b₂ u s := hbu ⟨huJ, hsJ, hu.1.le⟩; rw [hau
       ⟨htJ, huJ, hu.2.le⟩, hbu']
private lemma aeIntS {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J] {a b : ℝ → ℝ → ℝ} (ha : VKL
  J a) (hb : VKL J b) : ∀ᵐ t ∂rμ J, ∀ᵐ s ∂rμ J, IntegrableOn (fun u ↦ a t u * b u s) (Ioo s t)
  volume := by
  filter_upwards [aeMem hJ, aeEss fun t ↦ ∫⁻ u in J, ‖a t u‖ₑ] with t htJ hat; obtain ⟨hm, hle⟩ :=
    slcLe hJ ha.1.1 hb.1.1 htJ; have htot := hle.trans_lt (ENNReal.mul_lt_top (hat.trans_lt ha.2)
    hb.2); filter_upwards [ae_lt_top hm htot.ne] with s hs_fin; exact ⟨(ha.1.1.of_uncurry_left.mul
    hb.1.1.of_uncurry_right).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2 hs_fin.lt_top⟩
private lemma vLinL {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J] (q : ℝ) {a₁ a₂ b : ℝ → ℝ →
  ℝ} (ha₁ : VKL J a₁) (ha₂ : VKL J a₂) (hb : VKL J b) : (fun p : ℝ × ℝ ↦ vStar J (fun t s ↦ a₁ t s +
  q * a₂ t s) b p.1 p.2) =ᵐ[rμ (J ×ˢ J)] fun p ↦ vStar J a₁ b p.1 p.2 + q * vStar J a₂ b p.1 p.2 :=
  by
  have hm : Measurable (unc fun t s ↦ a₁ t s + q * a₂ t s) := ha₁.1.1.add (measurable_const.mul
    ha₂.1.1); refine aePrR (measurableSet_eq_fun (mVS hJ hm hb.1.1) ((mVS hJ ha₁.1.1 hb.1.1).add
    (measurable_const.mul (mVS hJ ha₂.1.1 hb.1.1)))) ?_; filter_upwards [aeMem hJ, aeIntS hJ ha₁ hb,
    aeIntS hJ ha₂ hb] with t htJ hi₁ hi₂; filter_upwards [aeMem hJ, hi₁, hi₂] with s hsJ h₁ h₂; rw
    [vsIoo _ b htJ hsJ, vsIoo a₁ b htJ hsJ, vsIoo a₂ b htJ hsJ, ← integral_const_mul, ← integral_add
    h₁ (h₂.const_mul q)]; exact integral_congr_ae (evAll fun _ ↦ (by dsimp only; ring))
private lemma vLinR {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J] (q : ℝ) {a b₁ b₂ : ℝ → ℝ →
  ℝ} (ha : VKL J a) (hb₁ : VKL J b₁) (hb₂ : VKL J b₂) : (fun p : ℝ × ℝ ↦ vStar J a (fun t s ↦ b₁ t s
  + q * b₂ t s) p.1 p.2) =ᵐ[rμ (J ×ˢ J)] fun p ↦ vStar J a b₁ p.1 p.2 + q * vStar J a b₂ p.1 p.2 :=
  by
  have hm : Measurable (unc fun t s ↦ b₁ t s + q * b₂ t s) := hb₁.1.1.add (measurable_const.mul
    hb₂.1.1); refine aePrR (measurableSet_eq_fun (mVS hJ ha.1.1 hm) ((mVS hJ ha.1.1 hb₁.1.1).add
    (measurable_const.mul (mVS hJ ha.1.1 hb₂.1.1)))) ?_; filter_upwards [aeMem hJ, aeIntS hJ ha hb₁,
    aeIntS hJ ha hb₂] with t htJ hi₁ hi₂; filter_upwards [aeMem hJ, hi₁, hi₂] with s hsJ h₁ h₂; rw
    [vsIoo a _ htJ hsJ, vsIoo a b₁ htJ hsJ, vsIoo a b₂ htJ hsJ, ← integral_const_mul, ← integral_add
    h₁ (h₂.const_mul q)]; exact integral_congr_ae (evAll fun _ ↦ (by dsimp only; ring))
/-- Left additivity of `volterraStar` a.e. on `J ×ˢ J` for `IsVolterraKernelLInfty J` kernels. -/
theorem volterraStar_add_left_ae {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J] {a₁ a₂ b : ℝ →
  ℝ → ℝ} (ha₁ : IsVolterraKernelLInfty J a₁) (ha₂ : IsVolterraKernelLInfty J a₂) (hb :
  IsVolterraKernelLInfty J b) : (fun p : ℝ × ℝ ↦ volterraStar J (fun t s ↦ a₁ t s + a₂ t s) b p.1
  p.2) =ᵐ[volume.restrict (J ×ˢ J)] fun p ↦ volterraStar J a₁ b p.1 p.2 + volterraStar J a₂ b p.1
  p.2 := by simpa [one_mul] using vLinL hJ 1 ha₁ ha₂ hb
/-- Right additivity of `volterraStar` a.e. on `J ×ˢ J` for `IsVolterraKernelLInfty J` kernels. -/
theorem volterraStar_add_right_ae {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J] {a b₁ b₂ : ℝ →
  ℝ → ℝ} (ha : IsVolterraKernelLInfty J a) (hb₁ : IsVolterraKernelLInfty J b₁) (hb₂ :
  IsVolterraKernelLInfty J b₂) : (fun p : ℝ × ℝ ↦ volterraStar J a (fun t s ↦ b₁ t s + b₂ t s) p.1
  p.2) =ᵐ[volume.restrict (J ×ˢ J)] fun p ↦ volterraStar J a b₁ p.1 p.2 + volterraStar J a b₂ p.1
  p.2 := by simpa [one_mul] using vLinR hJ 1 ha hb₁ hb₂
/-- Left subtraction distributivity of `volterraStar` a.e. on `J ×ˢ J`. -/
theorem volterraStar_sub_left_ae {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J] {a₁ a₂ b : ℝ →
  ℝ → ℝ} (ha₁ : IsVolterraKernelLInfty J a₁) (ha₂ : IsVolterraKernelLInfty J a₂) (hb :
  IsVolterraKernelLInfty J b) : (fun p : ℝ × ℝ ↦ volterraStar J (fun t s ↦ a₁ t s - a₂ t s) b p.1
  p.2) =ᵐ[volume.restrict (J ×ˢ J)] fun p ↦ volterraStar J a₁ b p.1 p.2 - volterraStar J a₂ b p.1
  p.2 := by simpa [neg_one_mul, ← sub_eq_add_neg] using vLinL hJ (-1) ha₁ ha₂ hb
/-- Right subtraction distributivity of `volterraStar` a.e. on `J ×ˢ J`. -/
theorem volterraStar_sub_right_ae {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J] {a b₁ b₂ : ℝ →
  ℝ → ℝ} (ha : IsVolterraKernelLInfty J a) (hb₁ : IsVolterraKernelLInfty J b₁) (hb₂ :
  IsVolterraKernelLInfty J b₂) : (fun p : ℝ × ℝ ↦ volterraStar J a (fun t s ↦ b₁ t s - b₂ t s) p.1
  p.2) =ᵐ[volume.restrict (J ×ˢ J)] fun p ↦ volterraStar J a b₁ p.1 p.2 - volterraStar J a b₂ p.1
  p.2 := by simpa [neg_one_mul, ← sub_eq_add_neg] using vLinR hJ (-1) ha hb₁ hb₂
private lemma fubVS {J : Set ℝ} [OrdConnected J] {a b : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {t s : ℝ} (ha :
  Measurable (unc a)) (hb : Measurable (unc b)) (hg : AEStronglyMeasurable g (rμ (Ioo s t))) (htJ :
  t ∈ J) (hsJ : s ∈ J) (hfin : ∫⁻ v in Ioo s t, ‖a t v‖ₑ * ∫⁻ u in Ioo s v, ‖b v u * g u‖ₑ < ⊤) :
  IntegrableOn (fun v ↦ a t v * ∫ u in Ioo s v, b v u * g u) (Ioo s t) volume ∧ ∫ v in Ioo s t, a t
  v * (∫ u in Ioo s v, b v u * g u) = ∫ u in Ioo s t, vStar J a b t u * g u := by
  let g₀ := (Ioo s t).indicator g; have hg₀ : AEStronglyMeasurable g₀ volume :=
    (aestronglyMeasurable_indicator_iff mIoo).2 hg; let S_H : Set (ℝ × ℝ) := {q : ℝ × ℝ | s < q.2 ∧
    q.2 < q.1 ∧ q.1 < t}; let H : ℝ × ℝ → ℝ := S_H.indicator fun q ↦ a t q.1 * b q.1 q.2 * g₀ q.2;
    have hSH1 (v u : ℝ) : (v, u) ∈ S_H ↔ v ∈ Ioo s t ∧ u ∈ Ioo s v := ⟨fun h ↦ ⟨⟨h.1.trans h.2.1,
    h.2.2⟩, h.1, h.2.1⟩, fun ⟨hv, hu⟩ ↦ ⟨hu.1, hu.2, hv.2⟩⟩; have hSH2 (v u : ℝ) : (v, u) ∈ S_H ↔ u
    ∈ Ioo s t ∧ v ∈ Ioo u t := ⟨fun h ↦ ⟨⟨h.1, h.2.1.trans h.2.2⟩, h.2.1, h.2.2⟩, fun ⟨hu, hv⟩ ↦
    ⟨hu.1, hv.1, hv.2⟩⟩; have hH1 (v u : ℝ) : H (v, u) = (Ioo s t).indicator (fun v ↦ a t v * (Ioo s
    v).indicator (fun u ↦ b v u * g u) u) v := (by
      by_cases hv : v ∈ Ioo s t
      · by_cases hu : u ∈ Ioo s v
        · have hu' : u ∈ Ioo s t := ⟨hu.1, hu.2.trans hv.2⟩; simp [H, g₀, hv, hu, hu', hSH1,
            mul_assoc]
        (· simp [H, hv, hu, hSH1])
      (· simp [H, hv, hSH1])); have hH_int : Integrable H (volume.prod volume) := (by
      refine ⟨((((ha.of_uncurry_left.comp measurable_fst).mul hb).aestronglyMeasurable.mul
        hg₀.comp_snd)).indicator ((isOpen_lt continuous_const continuous_snd).measurableSet.inter
        ((isOpen_lt continuous_snd continuous_fst).measurableSet.inter (isOpen_lt continuous_fst
        continuous_const).measurableSet)), hasFiniteIntegral_iff_eNorm.2 <| (lintegral_prod_le fun q
        ↦ ‖H q‖ₑ).trans_lt ?_⟩; rw [← lintInd mIoo] at hfin; refine (lintegral_mono fun v ↦
        ?_).trans_lt hfin; by_cases hv : v ∈ Ioo s t
      · rw [indicator_of_mem hv, setLIntegral_congr_fun (f := fun u ↦ ‖b v u * g u‖ₑ) (g := fun u ↦
          ‖b v u * g₀ u‖ₑ) mIoo (fun u hu ↦
          (by simp [g₀, show u ∈ Ioo s t from ⟨hu.1, hu.2.trans hv.2⟩])), ← lintInd mIoo]; refine
          (lintegral_mono fun u ↦ ?_).trans_eq (lintegral_const_mul'' _ ((((hb.of_uncurry_left (x :=
          v)).aestronglyMeasurable.mul hg₀).eNorm).indicator mIoo)); by_cases hu : u ∈ Ioo s v <;>
          simp [H, hv, hu, hSH1, eNorm_mul, mul_assoc]
      (· simp [hH1, hv])); have hH_lhs (v : ℝ) : ∫ u, H (v, u) = (Ioo s t).indicator (fun v ↦ a t v
    * ∫ u in Ioo s v, b v u * g u) v :=
    (by simp_rw [hH1]; by_cases hv : v ∈ Ioo s t <;> simp [hv, integral_const_mul, intInd mIoo])
  have hH_rhs : ∫ u, ∫ v, H (v, u) = ∫ u in Ioo s t, vStar J a b t u * g u := (by
      rw [← intInd mIoo]; refine integral_congr_ae (evAll fun u ↦ ?_); dsimp only; by_cases hu : u ∈
        Ioo s t
      · rw [indicator_of_mem hu, vStar_mem a b ⟨htJ, memIoo hsJ htJ hu, hu.2.le⟩, ←
          integral_mul_const, ← intInd mIoo]; refine integral_congr_ae (evAll fun v ↦ ?_); by_cases
          hv : v ∈ Ioo u t <;> simp [H, g₀, hu, hv, hSH2, mul_assoc]
      (· simp [H, hu, hSH2])); have hint_p : Integrable (fun v ↦ ∫ u, H (v, u)) volume :=
    ⟨hH_int.aestronglyMeasurable.integral_prod_right',
    hH_int.integral_norm_prod_left.hasFiniteIntegral.mono' (evAll fun _ ↦
    norm_integral_le_integral_norm _)⟩; refine ⟨(integrable_indicator_iff mIoo).1 (hint_p.congr
    (evAll hH_lhs)), ?_⟩; rw [← intInd mIoo, integral_congr_ae (evAll fun v ↦ (hH_lhs v).symm), ←
    integral_prod _ hH_int, integral_prod_symm _ hH_int, hH_rhs]
/-- Associativity `(a ⋆ b) ⋆ c = a ⋆ (b ⋆ c)` almost everywhere on `J ×ˢ J`. -/
theorem volterraStar_assoc_ae {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J] {a b c : ℝ → ℝ →
  ℝ} (ha : IsVolterraKernelLInfty J a) (hb : IsVolterraKernelLInfty J b) (hc :
  IsVolterraKernelLInfty J c) : (fun p : ℝ × ℝ ↦ volterraStar J (volterraStar J a b) c p.1 p.2)
  =ᵐ[volume.restrict (J ×ˢ J)] fun p ↦ volterraStar J a (volterraStar J b c) p.1 p.2 := by
  refine aePrR (measurableSet_eq_fun (mVS hJ (mVS hJ ha.1.1 hb.1.1) hc.1.1) (mVS hJ ha.1.1 (mVS hJ
    hb.1.1 hc.1.1))) ?_; let B (s v : ℝ) : ℝ≥0∞ := ∫⁻ u in Ioo s v, ‖b v u * c u s‖ₑ; have hB_m :
    Measurable (unc B) := (mSlc hb.1.1 hc.1.1).comp measurable_swap; have hb_ae : ∀ᵐ v ∂rμ J, ∫⁻ u
    in J, ‖b v u‖ₑ ≤ eNorm J b := aeEss fun v ↦ ∫⁻ u in J, ‖b v u‖ₑ; filter_upwards [aeMem hJ, aeEss
    fun t ↦ ∫⁻ v in J, ‖a t v‖ₑ] with t htJ hat; let F : ℝ × ℝ → ℝ≥0∞ := {p | p.1 < p.2 ∧ p.2 <
    t}.indicator fun p ↦ ‖a t p.2‖ₑ * B p.1 p.2; have hF_m : Measurable F :=
    ((ha.1.1.of_uncurry_left.comp measurable_snd).eNorm.mul hB_m).indicator ((isOpen_lt
    continuous_fst continuous_snd).measurableSet.inter (isOpen_lt continuous_snd
    continuous_const).measurableSet); have htot : ∫⁻ s in J, ∫⁻ v in J, F (s, v) < ⊤ := (by
      rw [(lintegral_prod F hF_m.aemeasurable).symm.trans (lintegral_prod_symm F
        hF_m.aemeasurable)]; have hle : ∫⁻ v in J, ∫⁻ s in J, F (s, v) ≤ ∫⁻ v in J, ‖a t v‖ₑ *
        (eNorm J b * eNorm J c) := (by
          refine lintegral_mono_ae ?_; filter_upwards [aeMem hJ, hb_ae] with v hvJ hbv; have h1 : ∫⁻
            s in J, F (s, v) ≤ ‖a t v‖ₑ * ∫⁻ s in J, B s v := (lintegral_mono fun s ↦
            (by by_cases hs : s < v ∧ v < t <;> simp [F, hs])).trans_eq (lintegral_const_mul _
            hB_m.of_uncurry_right)
          have h2 : ∫⁻ s in J, B s v ≤ eNorm J b * eNorm J c := (slcLe hJ hb.1.1 hc.1.1 hvJ).2.trans
            (by gcongr); exact h1.trans (mulL h2 zero_le)); exact (hle.trans_eq (lintegral_mul_const
        _ ha.1.1.of_uncurry_left.eNorm)).trans_lt (ENNReal.mul_lt_top (hat.trans_lt ha.2)
        (ENNReal.mul_lt_top hb.2 hc.2))); filter_upwards [aeMem hJ, ae_lt_top
    hF_m.lintegral_prod_right' htot.ne] with s hsJ hs_fin; have hfin_st : ∫⁻ v in Ioo s t, ‖a t v‖ₑ
    * ∫⁻ u in Ioo s v, ‖b v u * c u s‖ₑ < ⊤ := (by
      rw [← lintInd mIoo]; rw [← lintInd hJ] at hs_fin; refine (lintegral_mono fun v ↦ ?_).trans_lt
        hs_fin; by_cases hv : v ∈ Ioo s t;
        (· rw [indicator_of_mem hv, indicator_of_mem (memIoo hsJ htJ hv)]; simp [F, B, hv.1, hv.2]);
        (· simp [hv])); rw [vsIoo _ _ htJ hsJ, vsIoo _ _ htJ hsJ, ← (fubVS ha.1.1 hb.1.1
    hc.1.1.of_uncurry_right.aestronglyMeasurable.restrict htJ hsJ hfin_st).2]; exact
    setIntegral_congr_fun mIoo fun v hv ↦ (by rw [vsIoo b c (memIoo hsJ htJ hv) hsJ])
/-- Iterated Volterra star power `volterraIterPow J κ n = κ^{\star (n + 1)}`. -/
noncomputable def volterraIterPow (J : Set ℝ) (κ : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => κ
  | n + 1 => volterraStar J (volterraIterPow J κ n) κ
/-- Base equation `volterraIterPow J κ 0 = κ`. -/
@[simp, grind =] theorem volterraIterPow_zero (J : Set ℝ) (κ : ℝ → ℝ → ℝ) : volterraIterPow J κ 0 =
  κ := rfl
/-- Step equation `volterraIterPow J κ (n + 1) = volterraStar J (volterraIterPow J κ n) κ`. -/
@[simp, grind =] theorem volterraIterPow_succ (J : Set ℝ) (κ : ℝ → ℝ → ℝ) (n : ℕ) : volterraIterPow
  J κ (n + 1) = volterraStar J (volterraIterPow J κ n) κ := rfl
/-- Iterated star powers of a Volterra kernel on measurable `J` are Volterra kernels. -/
theorem IsVolterraKernel.volterraIterPow {J : Set ℝ} (hJ : MeasurableSet J) {κ : ℝ → ℝ → ℝ} (hκ :
  IsVolterraKernel J κ) : ∀ n : ℕ, IsVolterraKernel J (Papers.arxiv_2609_17472.volterraIterPow J κ
  n)
  | 0 => hκ
  | n + 1 => (hκ.volterraIterPow hJ n).volterraStar hJ hκ
/-- Iterated star powers of `κ ∈ 𝒱(L^∞; J)` remain in `𝒱(L^∞; J)` on order-connected `J`. -/
theorem IsVolterraKernelLInfty.volterraIterPow {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J]
  {κ : ℝ → ℝ → ℝ} (hκ : IsVolterraKernelLInfty J κ) : ∀ n : ℕ, IsVolterraKernelLInfty J
  (Papers.arxiv_2609_17472.volterraIterPow J κ n)
  | 0 => hκ
  | n + 1 => (hκ.volterraIterPow hJ n).volterraStar hJ hκ
local notation "vPow" => volterraIterPow
/-- Commutation `κ ⋆ κ^{\star (n + 1)} =ᵐ κ^{\star (n + 2)}` on `J ×ˢ J`. -/
theorem volterraStar_self_volterraIterPow_ae {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J] {κ
  : ℝ → ℝ → ℝ} (hκ : IsVolterraKernelLInfty J κ) : ∀ n : ℕ, (fun p : ℝ × ℝ ↦ volterraStar J κ
  (volterraIterPow J κ n) p.1 p.2) =ᵐ[volume.restrict (J ×ˢ J)] fun p ↦ volterraIterPow J κ (n + 1)
  p.1 p.2
  | 0 => EventuallyEq.rfl
  | n + 1 => (volterraStar_assoc_ae hJ hκ (hκ.volterraIterPow hJ n) hκ).symm.trans
    (volterraStar_congr_ae hJ (hκ.volterraStar hJ (hκ.volterraIterPow hJ n)).1.1 (hκ.volterraIterPow
    hJ (n + 1)).1.1 hκ.1.1 hκ.1.1 (ae_tri (volterraStar_self_volterraIterPow_ae hJ hκ n)) .rfl)
/-- Volterra resolvent `r ∈ 𝒱(L^∞; J)` of `κ` satisfying `r - κ = r ⋆ κ = κ ⋆ r` a.e. on `△J`. -/
def IsVolterraResolvent (J : Set ℝ) (κ r : ℝ → ℝ → ℝ) : Prop := IsVolterraKernelLInfty J r ∧ ((fun p
  : ℝ × ℝ ↦ r p.1 p.2 - κ p.1 p.2) =ᵐ[volume.restrict (volterraTriangle J)] fun p ↦ volterraStar J r
  κ p.1 p.2) ∧ ((fun p : ℝ × ℝ ↦ volterraStar J r κ p.1 p.2) =ᵐ[volume.restrict (volterraTriangle
  J)] fun p ↦ volterraStar J κ r p.1 p.2)
/-- Definitional characterization of `IsVolterraResolvent`. -/
@[simp, grind =] theorem isVolterraResolvent_iff {J : Set ℝ} {κ r : ℝ → ℝ → ℝ} : IsVolterraResolvent
  J κ r ↔ IsVolterraKernelLInfty J r ∧ ((fun p : ℝ × ℝ ↦ r p.1 p.2 - κ p.1 p.2) =ᵐ[volume.restrict
  (volterraTriangle J)] fun p ↦ volterraStar J r κ p.1 p.2) ∧ ((fun p : ℝ × ℝ ↦ volterraStar J r κ
  p.1 p.2) =ᵐ[volume.restrict (volterraTriangle J)] fun p ↦ volterraStar J κ r p.1 p.2) := Iff.rfl
private lemma aeTriD {J : Set ℝ} (hJ : MeasurableSet J) {P : ℝ × ℝ → Prop} (h₁ : ∀ᵐ p ∂rμ (vTri J),
  P p) (h₂ : ∀ᵐ p ∂rμ ((J ×ˢ J) \ vTri J), P p) : ∀ᵐ p ∂rμ (J ×ˢ J), P p := by
  have htri := mTri hJ; rw [aeIff (hJ.prod hJ)]; filter_upwards [(aeIff htri).1 h₁, (aeIff ((hJ.prod
    hJ).diff htri)).1 h₂] with p hp₁ hp₂ hpJ; by_cases hpt : p ∈ vTri J; (· exact hp₁ hpt);
    (· exact hp₂ ⟨hpJ, hpt⟩)
private lemma eAddLe {J : Set ℝ} {f g : ℝ → ℝ → ℝ} (hf : Measurable (unc f)) : eNorm J (fun t s ↦ f
  t s + g t s) ≤ eNorm J f + eNorm J g := by
  refine essSup_le_of_ae_le _ ?_; filter_upwards [aeEss fun t ↦ ∫⁻ s in J, ‖f t s‖ₑ, aeEss fun t ↦
    ∫⁻ s in J, ‖g t s‖ₑ] with t h1 h2; exact ((lintegral_mono fun _ ↦ eNorm_add_le _ _).trans_eq
    (lintegral_add_left hf.of_uncurry_left.eNorm _)).trans (add_le_add h1 h2)
private lemma eSubLe {J : Set ℝ} {f g : ℝ → ℝ → ℝ} (hf : Measurable (unc f)) : eNorm J (fun t s ↦ f
  t s - g t s) ≤ eNorm J f + eNorm J g := by
  simpa only [sub_eq_add_neg, Pi.neg_apply, eVolterraLInftyNorm_apply, eNorm_neg] using eAddLe (g :=
    -g) hf
private lemma vklAdd {J : Set ℝ} {f g : ℝ → ℝ → ℝ} (hf : VKL J f) (hg : VKL J g) : VKL J (fun t s ↦
  f t s + g t s) := ⟨⟨hf.1.1.add hg.1.1,
  (by filter_upwards [hf.1.2, hg.1.2] with _ h1 h2; rw [h1, h2, add_zero])⟩, (eAddLe
  hf.1.1).trans_lt (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩
private lemma vklSub {J : Set ℝ} {f g : ℝ → ℝ → ℝ} (hf : VKL J f) (hg : VKL J g) : VKL J (fun t s ↦
  f t s - g t s) := ⟨⟨hf.1.1.sub hg.1.1,
  (by filter_upwards [hf.1.2, hg.1.2] with _ h1 h2; rw [h1, h2, sub_zero])⟩, (eSubLe
  hf.1.1).trans_lt (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩
/-- Almost-everywhere uniqueness on `J ×ˢ J` of the Volterra resolvent of `κ ∈ 𝒱(L^∞; J)`. -/
theorem isVolterraResolvent_ae_unique {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J] {κ r₁ r₂ :
  ℝ → ℝ → ℝ} (hκ : IsVolterraKernelLInfty J κ) (hr₁ : IsVolterraResolvent J κ r₁) (hr₂ :
  IsVolterraResolvent J κ r₂) : (fun p : ℝ × ℝ ↦ r₁ p.1 p.2) =ᵐ[volume.restrict (J ×ˢ J)] fun p ↦ r₂
  p.1 p.2 := by
  have hκ_r₂ : (fun p : ℝ × ℝ ↦ κ p.1 p.2) =ᵐ[rμ (vTri J)] fun p ↦ r₂ p.1 p.2 - vStar J κ r₂ p.1 p.2
    := (hr₂.2.1.trans hr₂.2.2).mono fun _ hp ↦ (by linarith); have hκr₂_L := hκ.volterraStar hJ
    hr₂.1; have hr₁κ_L := hr₁.1.volterraStar hJ hκ; have htri : (fun p : ℝ × ℝ ↦ r₁ p.1 p.2) =ᵐ[rμ
    (vTri J)] fun p ↦ r₂ p.1 p.2 := (by
      filter_upwards [hr₁.2.1, hr₂.2.1.trans hr₂.2.2, ae_tri (volterraStar_congr_ae hJ hr₁.1.1.1
        hr₁.1.1.1 hκ.1.1 (vklSub hr₂.1 hκr₂_L).1.1 EventuallyEq.rfl hκ_r₂), ae_tri
        (volterraStar_sub_right_ae hJ hr₁.1 hr₂.1 hκr₂_L), ae_tri (volterraStar_assoc_ae hJ hr₁.1 hκ
        hr₂.1), ae_tri (volterraStar_congr_ae hJ hr₁κ_L.1.1 (vklSub hr₁.1 hκ).1.1 hr₂.1.1.1
        hr₂.1.1.1 hr₁.2.1.symm .rfl), ae_tri (volterraStar_sub_left_ae hJ hr₁.1 hκ hr₂.1)] with _ e1
        e2 c1 c2 c3 c4 c5; linarith); refine aeTriD hJ htri ?_; filter_upwards [hr₁.1.1.2,
    hr₂.1.1.2] with _ hp₁ hp₂; rw [hp₁, hp₂]
/-- Pointwise Neumann-series resolvent `∑' n, volterraIterPow J κ n t s` on `△J` (`0` off `△J`). -/
noncomputable def neumannVolterraResolvent (J : Set ℝ) (κ : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  (volterraTriangle J).indicator (fun p ↦ ∑' n : ℕ, volterraIterPow J κ n p.1 p.2) (t, s)
/-- Unfolding equation for `neumannVolterraResolvent`. -/
@[simp, grind =] theorem neumannVolterraResolvent_apply (J : Set ℝ) (κ : ℝ → ℝ → ℝ) (t s : ℝ) :
  neumannVolterraResolvent J κ t s = (volterraTriangle J).indicator (fun p ↦ ∑' n : ℕ,
  volterraIterPow J κ n p.1 p.2) (t, s) := rfl
/-- Value of `neumannVolterraResolvent J κ t s` when `(t, s) ∈ volterraTriangle J`. -/
theorem neumannVolterraResolvent_of_mem_volterraTriangle {J : Set ℝ} (κ : ℝ → ℝ → ℝ) {t s : ℝ} (h :
  (t, s) ∈ volterraTriangle J) : neumannVolterraResolvent J κ t s = ∑' n : ℕ, volterraIterPow J κ n
  t s := indicator_of_mem h _
/-- Value of `neumannVolterraResolvent J κ t s` when `(t, s) ∉ volterraTriangle J`. -/
theorem neumannVolterraResolvent_of_notMem_volterraTriangle {J : Set ℝ} (κ : ℝ → ℝ → ℝ) {t s : ℝ} (h
  : (t, s) ∉ volterraTriangle J) : neumannVolterraResolvent J κ t s = 0 := indicator_of_notMem h _
local notation "nRes" => neumannVolterraResolvent
private noncomputable def bielK (w : ℝ) (κ : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ := Real.exp (-w * (t - s)) * κ
  t s
private lemma vkBiel {J : Set ℝ} (w : ℝ) {κ : ℝ → ℝ → ℝ} (hκ : IsVolterraKernel J κ) :
  IsVolterraKernel J (bielK w κ) := ⟨((Real.measurable_exp.comp (measurable_const.mul
  (measurable_fst.sub measurable_snd)))).mul hκ.1, hκ.2.mono fun _ hp ↦ (by simp [bielK, hp])⟩
private lemma powBiel (J : Set ℝ) (w : ℝ) (κ : ℝ → ℝ → ℝ) : ∀ (n : ℕ) (t s : ℝ), vPow J (bielK w κ)
  n t s = Real.exp (-w * (t - s)) * vPow J κ n t s
  | 0, _, _ => rfl
  | n + 1, t, s => by
    by_cases hp : (t, s) ∈ vTri J
    · rw [volterraIterPow_succ, volterraIterPow_succ, vStar_mem _ _ hp, vStar_mem _ _ hp, ←
        integral_const_mul]; refine integral_congr_ae (evAll fun u ↦ ?_); dsimp only; rw [powBiel J
        w κ n t u, bielK, show (Real.exp (-w * (t - u)) * vPow J κ n t u) * (Real.exp (-w * (u - s))
        * κ u s) = (Real.exp (-w * (t - u)) * Real.exp (-w * (u - s))) * (vPow J κ n t u * κ u s)
        from (by ring), ← Real.exp_add, show -w * (t - u) + -w * (u - s) = -w * (t - s) from
        (by ring)]
    · rw [volterraIterPow_succ, volterraIterPow_succ, vStar_nmem _ _ hp, vStar_nmem _ _ hp,
        mul_zero]
private lemma bielBd {T c α : ℝ} (hT : 0 < T) (hc : 0 < c) (hα : α ∈ Ioc 0 1) {κ : ℝ → ℝ → ℝ} (hκ :
  VKL (Icc 0 T) κ) (hslice : ∀ᵐ t ∂rμ (Icc 0 T), ∀ s ∈ Icc 0 t, ∫ u in Ioo s t, |κ t u| ≤ c * (t -
  s) ^ α) : ∃ w ≥ 0, eNorm (Icc 0 T) (bielK w κ) ≤ ENNReal.ofReal (1 / 2) := by
  have hα0 : 0 < α := (mem_Ioc.1 hα).1; let δ : ℝ := min T ((4 * c) ^ (-1 / α)); have hδ_pos : 0 < δ
    := lt_min hT (Real.rpow_pos_of_pos (by positivity) _); have hpow : ((4 * c) ^ (-1 / α)) ^ α = (4
    * c)⁻¹ :=
    (by rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ (-1) hα0.ne', Real.rpow_neg_one]); have
    hcδ : c * δ ^ α ≤ 1 / 4 := (mulL ((Real.rpow_le_rpow hδ_pos.le (min_le_right _ _)
    hα0.le).trans_eq hpow) hc.le).trans_eq (by field_simp); let w : ℝ := max 0 (Real.log (4 * c * T
    ^ α) / δ); have hlam0 : 0 ≤ w := le_max_left _ _; have hexpB : Real.exp (-w * δ) * (c * T ^ α) ≤
    1 / 4 := (by
      have hpos : 0 < 4 * c * T ^ α := (by positivity); have hle : Real.log (4 * c * T ^ α) ≤ w * δ
        := (div_mul_cancel₀ _ hδ_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right _
        _) hδ_pos.le); have hexp : Real.exp (-w * δ) ≤ (4 * c * T ^ α)⁻¹ := (by
          rw [← Real.exp_log (inv_pos.2 hpos), Real.log_inv]; exact Real.exp_le_exp.2 (by linarith))
      exact (mul_le_mul_of_nonneg_right hexp (by positivity)).trans_eq (by field_simp)); refine ⟨w,
    hlam0, essSup_le_of_ae_le _ ?_⟩; filter_upwards [aeMem mIcc, hκ.1.ae_eq_zero_above mIcc, aeEss
    fun t ↦ ∫⁻ u in Icc 0 T, ‖κ t u‖ₑ, hslice] with t htJ hza hfin hsi; have hfl : ∫⁻ u in Icc 0 T,
    ‖κ t u‖ₑ < ⊤ := hfin.trans_lt hκ.2; have hl_eq (s : ℝ) (hs : s ∈ Icc 0 t) : ∫⁻ u in Ioo s t, ‖κ
    t u‖ₑ ≤ ENNReal.ofReal (c * (t - s) ^ α) := (by
      have hsub : Ioo s t ⊆ Icc 0 T := fun u hu ↦ ⟨hs.1.trans (mem_Ioo.1 hu).1.le, (mem_Ioo.1
        hu).2.le.trans htJ.2⟩; have hint : IntegrableOn (fun u ↦ |κ t u|) (Ioo s t) volume :=
        ⟨hκ.1.1.of_uncurry_left.norm.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.2
        (by simpa using (lintegral_mono_set hsub).trans_lt hfl)⟩; have heq : ∫⁻ u in Ioo s t, ‖κ t
        u‖ₑ = ENNReal.ofReal (∫ u in Ioo s t, |κ t u|) := (by
          rw [ofReal_integral_eq_lintegral_ofReal hint (evAll fun _ ↦ abs_nonneg _)]; exact
            lintegral_congr fun u ↦ Real.eNorm_eq_ofReal_abs (κ t u)); exact heq.trans_le
        (ENNReal.ofReal_le_ofReal (hsi s hs))); let m : ℝ := max 0 (t - δ); have hmm : m ∈ Icc 0 t
    := ⟨le_max_left _ _, max_le htJ.1 (by linarith)⟩; have hsp : ∫⁻ u in Icc 0 T, ‖bielK w κ t u‖ₑ ≤
    (∫⁻ u in Ioo 0 m, ‖bielK w κ t u‖ₑ) + ∫⁻ u in Ioo m t, ‖bielK w κ t u‖ₑ := (by
      have hsub : Icc 0 T ⊆ Icc 0 m ∪ (Icc m t ∪ (Icc 0 T ∩ Ioi t)) := fun u hu ↦ by
        by_cases h1 : u ≤ m; (· exact Or.inl ⟨hu.1, h1⟩);
          (· exact Or.inr ((le_or_gt u t).imp (fun h2 ↦ ⟨le_of_not_ge h1, h2⟩) fun h2 ↦ ⟨hu, h2⟩))
      have hz0 : ∫⁻ u in Icc 0 T ∩ Ioi t, ‖bielK w κ t u‖ₑ = 0 := (lintegral_congr_ae (hza.mono fun
        u hu ↦ (by simp [bielK, hu]))).trans lintegral_zero; simpa [Measure.restrict_congr_set
        Ioo_ae_eq_Icc.symm, hz0] using (lintegral_mono_set (μ := volume) (f := fun u ↦ ‖bielK w κ t
        u‖ₑ) hsub).trans ((lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _
        _ _)))); have hbl (a b r : ℝ) (ha : a ∈ Icc 0 t) (hb : b ≤ t) (hr : ∀ u ∈ Ioo a b, r ≤ t -
    u) : ∫⁻ u in Ioo a b, ‖bielK w κ t u‖ₑ ≤ ENNReal.ofReal (Real.exp (-w * r) * (c * (t - a) ^ α))
    := (by
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; refine ((setLIntegral_mono_ae
        (hκ.1.1.of_uncurry_left.eNorm.const_mul _).aemeasurable (evAll fun u hu ↦ ?_)).trans
        (lintegral_mono_set (Ioo_subset_Ioo_right hb))).trans ((lintegral_const_mul _
        hκ.1.1.of_uncurry_left.eNorm).trans_le (by gcongr; exact hl_eq a ha)); rw [bielK, eNorm_mul,
        Real.eNorm_eq_ofReal (Real.exp_pos _).le]; exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by have := hr u hu; nlinarith))) zero_le);
    have hp2 : ∫⁻ u in Ioo m t, ‖bielK w κ t u‖ₑ ≤ ENNReal.ofReal (1 / 4) := (by
      refine (hbl m t 0 hmm le_rfl fun _ hu ↦ sub_nonneg.2 hu.2.le).trans (ENNReal.ofReal_le_ofReal
        ?_); rw [mul_zero, Real.exp_zero, one_mul]; exact (mulL (Real.rpow_le_rpow (sub_nonneg.2
        hmm.2) (by linarith [le_max_right 0 (t - δ)]) hα0.le) hc.le).trans hcδ); have hp1 : ∫⁻ u in
    Ioo 0 m, ‖bielK w κ t u‖ₑ ≤ ENNReal.ofReal (1 / 4) := (by
      by_cases htδ : t ≤ δ; (· simp [show m = 0 from max_eq_left (by linarith)])
      · have hm_eq : m = t - δ := max_eq_right (by linarith); refine (hbl 0 m δ ⟨le_rfl, htJ.1⟩
          hmm.2 fun _ hu ↦ (by linarith [hu.2, hm_eq])).trans (ENNReal.ofReal_le_ofReal ?_); rw
          [sub_zero]; exact (mulL (mulL (Real.rpow_le_rpow htJ.1 htJ.2 hα0.le) hc.le) (Real.exp_pos
          _).le).trans hexpB); exact hsp.trans ((add_le_add hp1 hp2).trans_eq
    (by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num))
private lemma ePowLe {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J] {a : ℝ → ℝ → ℝ} (ha :
  IsVolterraKernel J a) : ∀ n : ℕ, eNorm J (vPow J a n) ≤ (eNorm J a) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by rw [volterraIterPow_succ, pow_succ]; refine (eStarLe hJ (ha.volterraIterPow hJ n)
                  ha).trans ?_; have ih := ePowLe hJ ha n; gcongr
/-- Summability in `𝒱(L^∞; [0, T])` of the Neumann series `∑' n, ‖κ^{\star (n + 1)}‖`. -/
theorem summable_volterraLInftyNorm_volterraIterPow {T c α : ℝ} (hT : 0 < T) (hc : 0 < c) (hα : α ∈
  Ioc 0 1) {κ : ℝ → ℝ → ℝ} (hκ : IsVolterraKernelLInfty (Icc 0 T) κ) (hslice : ∀ᵐ t ∂volume.restrict
  (Icc 0 T), ∀ s ∈ Icc 0 t, ∫ u in Ioo s t, |κ t u| ≤ c * (t - s) ^ α) : Summable fun n : ℕ ↦
  volterraLInftyNorm (Icc 0 T) (volterraIterPow (Icc 0 T) κ n) := by
  obtain ⟨w, hlam0, hbiel⟩ := bielBd hT hc hα hκ hslice; let K := Real.exp (w * T); have hbd (n : ℕ)
    : eNorm (Icc 0 T) (vPow (Icc 0 T) κ n) ≤ ENNReal.ofReal (K * (1 / 2) ^ (n + 1)) := (by
      have hb_iter := (ePowLe mIcc (vkBiel w hκ.1) n).trans (ENNReal.pow_le_pow_left hbiel); refine
        (essSup_le_of_ae_le (ENNReal.ofReal K * ENNReal.ofReal (1 / 2) ^ (n + 1)) ?_).trans_eq
        (by rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (Real.exp_pos _).le]);
        filter_upwards [aeMem mIcc, aeEss fun t ↦ ∫⁻ s in Icc 0 T, ‖vPow (Icc 0 T) (bielK w κ) n t
        s‖ₑ] with t htJ ht₂; refine ((setLIntegral_mono_ae (((vkBiel w hκ.1).volterraIterPow mIcc
        n).1.of_uncurry_left.eNorm.const_mul _).aemeasurable (evAll fun s hsJ ↦ ?_)).trans_eq
        (lintegral_const_mul _ ((vkBiel w hκ.1).volterraIterPow mIcc
        n).1.of_uncurry_left.eNorm)).trans (mulL (ht₂.trans hb_iter) zero_le); have hid : vPow (Icc
        0 T) κ n t s = Real.exp (w * (t - s)) * vPow (Icc 0 T) (bielK w κ) n t s :=
        (by rw [powBiel, ← mul_assoc, ← Real.exp_add]; simp); rw [hid, eNorm_mul,
        Real.eNorm_eq_ofReal (Real.exp_pos _).le]; exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mulL (by linarith [hsJ.1, htJ.2]) hlam0)))
        zero_le); have hgm : Summable fun n : ℕ ↦ K * (1 / 2 : ℝ) ^ (n + 1) :=
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left (K * (1 /
    2))).congr fun n ↦ (by rw [pow_succ']; ring); refine Summable.of_nonneg_of_le (fun _ ↦
    ENNReal.toReal_nonneg) (fun n ↦ ?_) hgm; rw [volterraLInftyNorm_apply, ← ENNReal.toReal_ofReal
    (by positivity : 0 ≤ K * (1 / 2) ^ (n + 1))]; exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hbd n)
private lemma aeZeroE {d : ℝ → ℝ → ℝ} {J : Set ℝ} (hd : Measurable (unc d)) (h0 : eNorm J d = 0) :
  (fun p : ℝ × ℝ ↦ d p.1 p.2) =ᵐ[rμ (J ×ˢ J)] 0 := by
  rw [eVolterraLInftyNorm_apply, ENNReal.essSup_eq_zero_iff] at h0; refine aePrR
    (measurableSet_eq_fun hd measurable_const) ?_; filter_upwards [h0] with t ht; exact
    ((lintegral_eq_zero_iff hd.of_uncurry_left.eNorm).1 ht).mono fun _ hs ↦ eNorm_eq_zero.1 hs
private lemma vklSum {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J] {κ : ℝ → ℝ → ℝ} (hκ : VKL J
  κ) : ∀ N : ℕ, VKL J (fun t s ↦ ∑ n ∈ Finset.range N, vPow J κ n t s)
  | 0 => ⟨⟨(show (unc fun t s : ℝ ↦ ∑ n ∈ Finset.range 0, vPow J κ n t s) = 0 from funext fun ⟨_, _⟩
    ↦ (by simp)) ▸ measurable_const, evAll fun _ ↦ (by simp)⟩, (essSup_le_of_ae_le 0 (evAll fun _ ↦
    (by simp))).trans_lt ENNReal.zero_lt_top⟩
  | N + 1 => by have heq : (fun t s ↦ ∑ n ∈ Finset.range (N + 1), vPow J κ n t s) = fun t s ↦ (∑ n ∈
                  Finset.range N, vPow J κ n t s) + vPow J κ N t s :=
                  (by ext t s; exact Finset.sum_range_succ _ N); exact heq ▸ vklAdd (vklSum hJ hκ N)
                  (hκ.volterraIterPow hJ N)
private lemma tailOfR {T : ℝ} {κ : ℝ → ℝ → ℝ} (hκ : VKL (Icc 0 T) κ) (hsum : Summable fun n : ℕ ↦
  vNorm (Icc 0 T) (vPow (Icc 0 T) κ n)) (N : ℕ) : (∑' k : ℕ, eNorm (Icc 0 T) (vPow (Icc 0 T) κ (k +
  N))) = ENNReal.ofReal (∑' k : ℕ, vNorm (Icc 0 T) (vPow (Icc 0 T) κ (k + N))) := by
  have he (k : ℕ) : eNorm (Icc 0 T) (vPow (Icc 0 T) κ (k + N)) = ENNReal.ofReal (vNorm (Icc 0 T)
    (vPow (Icc 0 T) κ (k + N))) := (ENNReal.ofReal_toReal (hκ.volterraIterPow mIcc (k +
    N)).2.ne).symm; simp_rw [he]; exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦
    ENNReal.toReal_nonneg) ((summable_nat_add_iff N).2 hsum)).symm
/-- Convergence of Neumann partial sums to `neumannVolterraResolvent (Icc 0 T) κ` in norm. -/
theorem tendsto_volterraLInftyNorm_neumannVolterraResolvent_sub_sum {T c α : ℝ} (hT : 0 < T) (hc : 0
  < c) (hα : α ∈ Ioc 0 1) {κ : ℝ → ℝ → ℝ} (hκ : IsVolterraKernelLInfty (Icc 0 T) κ) (hslice : ∀ᵐ t
  ∂volume.restrict (Icc 0 T), ∀ s ∈ Icc 0 t, ∫ u in Ioo s t, |κ t u| ≤ c * (t - s) ^ α) : (∀ N : ℕ,
  eVolterraLInftyNorm (Icc 0 T) (fun t s ↦ neumannVolterraResolvent (Icc 0 T) κ t s - ∑ n ∈
  Finset.range N, volterraIterPow (Icc 0 T) κ n t s) ≤ ∑' k : ℕ, eVolterraLInftyNorm (Icc 0 T)
  (volterraIterPow (Icc 0 T) κ (k + N))) ∧ Tendsto (fun N : ℕ ↦ volterraLInftyNorm (Icc 0 T) (fun t
  s ↦ neumannVolterraResolvent (Icc 0 T) κ t s - ∑ n ∈ Finset.range N, volterraIterPow (Icc 0 T) κ n
  t s)) atTop (𝓝 0) := by
  let J := Icc 0 T; let IP := vPow J κ; have hsn := summable_volterraLInftyNorm_volterraIterPow hT
    hc hα hκ hslice; have hM_lt : (∑' n : ℕ, eNorm J (IP n)) < ⊤ :=
    (by simpa [add_zero] using (tailOfR hκ hsn 0).trans_lt ENNReal.ofReal_lt_top); have hall_ae : ∀ᵐ
    t ∂rμ J, ∀ n : ℕ, ∫⁻ s in J, ‖IP n t s‖ₑ ≤ eNorm J (IP n) := ae_all_iff.2 fun n ↦ aeEss fun t ↦
    ∫⁻ s in J, ‖IP n t s‖ₑ; have htb (N : ℕ) : eNorm J (fun t s ↦ nRes J κ t s - ∑ n ∈ Finset.range
    N, IP n t s) ≤ ∑' k : ℕ, eNorm J (IP (k + N)) := (by
      refine essSup_le_of_ae_le _ ?_; filter_upwards [aeMem mIcc, hall_ae, hκ.1.ae_eq_zero_above
        mIcc] with t htJ htn hza; have hss : ∫⁻ s in J, ∑' n : ℕ, ‖IP n t s‖ₑ < ⊤ := (by
          rw [lintegral_tsum fun n ↦ (hκ.volterraIterPow mIcc
            n).1.1.of_uncurry_left.eNorm.aemeasurable]; exact (tsum_le_tsum htn).trans_lt hM_lt);
        have hmt : Measurable fun s : ℝ ↦ ∑' n : ℕ, ‖IP n t s‖ₑ := Measurable.tsum fun n ↦
        (hκ.volterraIterPow mIcc n).1.1.of_uncurry_left.eNorm; have hal : ∀ᵐ s ∂rμ J, ‖nRes J κ t s
        - ∑ n ∈ Finset.range N, IP n t s‖ₑ ≤ ∑' k : ℕ, ‖IP (k + N) t s‖ₑ := (by
          rw [aeIff mIcc]; filter_upwards [(aeIff mIcc).1 (ae_lt_top hmt hss.ne), (aeIff
            (measurableSet_Icc.inter measurableSet_Ioi)).1 hza] with s hs_lt hzs hsJ; by_cases hst :
            s ≤ t
          · rw [neumannVolterraResolvent_of_mem_volterraTriangle κ ⟨htJ, hsJ, hst⟩]; have hsub : (∑'
              n : ℕ, IP n t s) - ∑ n ∈ Finset.range N, IP n t s = ∑' k : ℕ, IP (k + N) t s :=
              (by linarith [(Summable.of_eNorm (hs_lt hsJ).ne).sum_add_tsum_nat_add N]); rw [hsub];
              exact eNorm_tsum_le_tsum_eNorm
          · have hnot : (t, s) ∉ vTri J := fun h ↦ hst h.2.2; have hterm : ∀ n : ℕ, IP n t s = 0
              | 0 => hzs ⟨hsJ, lt_of_not_ge hst⟩
              | _ + 1 => vStar_nmem _ _ hnot
            rw [neumannVolterraResolvent_of_notMem_volterraTriangle κ hnot, Finset.sum_eq_zero fun n
              _ ↦ hterm n, sub_zero, eNorm_zero]; exact zero_le); refine (lintegral_mono_ae
        hal).trans ?_; rw [lintegral_tsum fun k ↦ (hκ.volterraIterPow mIcc (k +
        N)).1.1.of_uncurry_left.eNorm.aemeasurable]; exact tsum_le_tsum fun k ↦ htn (k + N)); refine
    ⟨htb, squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun N ↦ ?_) (tendsto_sum_nat_add fun n ↦
    vNorm J (IP n))⟩; have hte := tailOfR hκ hsn N; rw [volterraLInftyNorm_apply]; exact
    (ENNReal.toReal_mono (hte ▸ ENNReal.ofReal_ne_top) (htb N)).trans_eq
    (by rw [hte]; exact ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg))
/-- `neumannVolterraResolvent (Icc 0 T) κ` is a resolvent of `κ` under slice bounds on `[0, T]`. -/
theorem isVolterraResolvent_neumannVolterraResolvent {T c α : ℝ} (hT : 0 < T) (hc : 0 < c) (hα : α ∈
  Ioc 0 1) {κ : ℝ → ℝ → ℝ} (hκ : IsVolterraKernelLInfty (Icc 0 T) κ) (hslice : ∀ᵐ t ∂volume.restrict
  (Icc 0 T), ∀ s ∈ Icc 0 t, ∫ u in Ioo s t, |κ t u| ≤ c * (t - s) ^ α) : IsVolterraResolvent (Icc 0
  T) κ (neumannVolterraResolvent (Icc 0 T) κ) := by
  let J := Icc 0 T; let IP := vPow J κ; let r := nRes J κ; let S (N : ℕ) (t s : ℝ) : ℝ := ∑ n ∈
    Finset.range N, IP n t s; obtain ⟨htail, htend⟩ :=
    tendsto_volterraLInftyNorm_neumannVolterraResolvent_sub_sum hT hc hα hκ hslice; have ht0 : (∑' k
    : ℕ, eNorm J (IP (k + 0))) < ⊤ := (tailOfR hκ (summable_volterraLInftyNorm_volterraIterPow hT hc
    hα hκ hslice) 0).trans_lt ENNReal.ofReal_lt_top; have hr_fin : eNorm J r < ⊤ := (by
      have h0 := htail 0; simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at h0; exact
        h0.trans_lt ht0); have hr_L : VKL J r := ⟨⟨(Measurable.tsum fun n ↦ (hκ.volterraIterPow mIcc
    n).1.1).indicator (mTri mIcc), (aeMem ((measurableSet_Icc.prod mIcc).diff (mTri mIcc))).mono fun
    _ hp ↦ neumannVolterraResolvent_of_notMem_volterraTriangle κ hp.2⟩, hr_fin⟩; have hS_L (N : ℕ) :
    VKL J (S N) := vklSum mIcc hκ N; have hdiff_L (N : ℕ) : VKL J (fun t s ↦ r t s - S N t s) :=
    vklSub hr_L (hS_L N); let tailE (N : ℕ) := eNorm J (fun t s ↦ r t s - S N t s); have hS_rec : ∀
    N : ℕ, ((fun p : ℝ × ℝ ↦ S (N + 1) p.1 p.2 - κ p.1 p.2) =ᵐ[rμ (vTri J)] fun p ↦ vStar J (S N) κ
    p.1 p.2) ∧ ((fun p : ℝ × ℝ ↦ S (N + 1) p.1 p.2 - κ p.1 p.2) =ᵐ[rμ (vTri J)] fun p ↦ vStar J κ (S
    N) p.1 p.2) := (by
      intro N; induction N with
      | zero =>
        refine ⟨(aeMem (mTri mIcc)).mono fun p hp ↦ ?_, (aeMem (mTri mIcc)).mono fun p hp ↦ ?_⟩ <;>
        (· dsimp only; rw [vStar_mem _ _ hp]; simp [S, IP])
      | succ N ih =>
        have hsplit : S (N + 1) = fun t s ↦ S N t s + IP N t s :=
          (by ext t s; exact Finset.sum_range_succ _ N); have hsplit2 (p : ℝ × ℝ) : S (N + 2) p.1
          p.2 - κ p.1 p.2 = (S (N + 1) p.1 p.2 - κ p.1 p.2) + IP (N + 1) p.1 p.2 :=
          (by dsimp only [S]; rw [Finset.sum_range_succ]; ring); have hl_a := ae_tri (hsplit ▸
          volterraStar_add_left_ae mIcc (hS_L N) (hκ.volterraIterPow mIcc N) hκ); have hr_a :=
          ae_tri (hsplit ▸ volterraStar_add_right_ae mIcc hκ (hS_L N) (hκ.volterraIterPow mIcc N));
          have hr_comm := ae_tri (volterraStar_self_volterraIterPow_ae mIcc hκ N); refine ⟨?_, ?_⟩
        · filter_upwards [ih.1, hl_a] with p e2 e4; have e1 := hsplit2 p; rw [show IP (N + 1) =
            vStar J (IP N) κ from rfl] at e1; linarith
        (· filter_upwards [ih.2, hr_a, hr_comm] with p e2 e4 e5; linarith [hsplit2 p])); have hzTri
    {d : ℝ → ℝ → ℝ} (hd_L : VKL J d) (he : ∀ N : ℕ, ∃ g : ℝ → ℝ → ℝ, VKL J g ∧ ((fun p : ℝ × ℝ ↦ d
    p.1 p.2) =ᵐ[rμ (vTri J)] fun p ↦ g p.1 p.2) ∧ eNorm J g ≤ tailE (N + 1) + tailE N * eNorm J κ) :
    (fun p : ℝ × ℝ ↦ d p.1 p.2) =ᵐ[rμ (vTri J)] 0 := (by
      have hle (N : ℕ) : eNorm J d ≤ tailE (N + 1) + tailE N * eNorm J κ := (by
          rcases he N with ⟨g, hg_L, htri, hbd⟩; have hp := ae_prod_imp (measurableSet_Icc.prod
            mIcc) (aeTriD mIcc htri
            (by filter_upwards [hd_L.1.2, hg_L.1.2] with _ h1 h2; rw [h1, h2])); have hcongr : eNorm
            J d = eNorm J g := essSup_congr_ae ((aeIff mIcc).2 <| (aePr hp).mono fun t ht htJ ↦
            lintegral_congr_ae ((aeIff mIcc).2 <| ht.mono fun s hs hsJ ↦ congr_arg (‖·‖ₑ) (hs ⟨htJ,
            hsJ⟩))); exact hcongr ▸ hbd); have htE0 : Tendsto tailE atTop (𝓝 0) := (by
          have h0 : Tendsto (fun N ↦ ENNReal.ofReal (vNorm J (fun t s ↦ r t s - S N t s))) atTop (𝓝
            (ENNReal.ofReal 0)) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend; simpa
            only [ENNReal.ofReal_zero, volterraLInftyNorm_apply, ENNReal.ofReal_toReal (hdiff_L
            _).2.ne] using h0); have hlim : Tendsto (fun N ↦ tailE (N + 1) + tailE N * eNorm J κ)
        atTop (𝓝 0) := (by
          simpa using (htE0.comp (tendsto_add_atTop_nat 1)).add (ENNReal.Tendsto.mul_const htE0
            (Or.inr hκ.2.ne))); exact ae_tri (aeZeroE hd_L.1.1 (nonpos_iff_eq_zero.1 (ge_of_tendsto
        hlim (evAll hle))))); have hd1_eq := hzTri (vklSub (vklSub hr_L hκ) (hr_L.volterraStar mIcc
    hκ)) fun N ↦ ⟨_, vklSub (hdiff_L (N + 1)) ((hdiff_L N).volterraStar mIcc hκ), ((hS_rec N).1.and
    (ae_tri (volterraStar_sub_left_ae mIcc hr_L (hS_L N) hκ))).mono fun _ ⟨e1, e2⟩ ↦ (by linarith),
    (eSubLe (hdiff_L (N + 1)).1.1).trans (add_le_add le_rfl (eStarLe mIcc (hdiff_L N).1 hκ.1))⟩;
    have hd2_eq := hzTri (vklSub (vklSub hr_L hκ) (hκ.volterraStar mIcc hr_L)) fun N ↦ ⟨_, vklSub
    (hdiff_L (N + 1)) (hκ.volterraStar mIcc (hdiff_L N)), ((hS_rec N).2.and (ae_tri
    (volterraStar_sub_right_ae mIcc hκ hr_L (hS_L N)))).mono fun _ ⟨e1, e2⟩ ↦ (by linarith), (eSubLe
    (hdiff_L (N + 1)).1.1).trans (add_le_add le_rfl ((eStarLe mIcc hκ.1 (hdiff_L N).1).trans_eq
    (mul_comm (eNorm J κ) (tailE N))))⟩; refine ⟨hr_L, hd1_eq.mono fun _ hp ↦ sub_eq_zero.1 hp, ?_⟩;
    filter_upwards [hd1_eq, hd2_eq] with _ h1 h2; linarith
/-- Existence and a.e. uniqueness of the Volterra resolvent on `[0, T]` under slice bounds. -/
theorem exists_isVolterraResolvent_and_ae_unique {T c α : ℝ} (hT : 0 < T) (hc : 0 < c) (hα : α ∈ Ioc
  0 1) {κ : ℝ → ℝ → ℝ} (hκ : IsVolterraKernelLInfty (Icc 0 T) κ) (hslice : ∀ᵐ t ∂volume.restrict
  (Icc 0 T), ∀ s ∈ Icc 0 t, ∫ u in Ioo s t, |κ t u| ≤ c * (t - s) ^ α) : ∃ r : ℝ → ℝ → ℝ,
  IsVolterraResolvent (Icc 0 T) κ r ∧ ∀ r' : ℝ → ℝ → ℝ, IsVolterraResolvent (Icc 0 T) κ r' → (fun p
  : ℝ × ℝ ↦ r' p.1 p.2) =ᵐ[volume.restrict (Icc 0 T ×ˢ Icc 0 T)] fun p ↦ r p.1 p.2 := by
  have hr := isVolterraResolvent_neumannVolterraResolvent hT hc hα hκ hslice; exact ⟨_, hr, fun _
    hr' ↦ isVolterraResolvent_ae_unique mIcc hκ hr' hr⟩
/-- If `0 ≤ κ` a.e. on `J ×ˢ J`, then `0 ≤ neumannVolterraResolvent J κ` a.e. on `J ×ˢ J`. -/
theorem neumannVolterraResolvent_ae_nonneg {J : Set ℝ} (hJ : MeasurableSet J) [OrdConnected J] {κ :
  ℝ → ℝ → ℝ} (hκ : IsVolterraKernel J κ) (hnn : ∀ᵐ p ∂volume.restrict (J ×ˢ J), 0 ≤ κ p.1 p.2) : ∀ᵐ
  p ∂volume.restrict (J ×ˢ J), 0 ≤ neumannVolterraResolvent J κ p.1 p.2 := by
  have hsNN {a b : ℝ → ℝ → ℝ} (ha : Measurable (unc a)) (hb : Measurable (unc b)) (ha_nn : ∀ᵐ p ∂rμ
    (J ×ˢ J), 0 ≤ a p.1 p.2) (hb_nn : ∀ᵐ p ∂rμ (J ×ˢ J), 0 ≤ b p.1 p.2) : ∀ᵐ p ∂rμ (J ×ˢ J), 0 ≤
    vStar J a b p.1 p.2 := (by
      have hap := ae_prod_imp (hJ.prod hJ) ha_nn; have hbs := ae_swap (ae_prod_imp (hJ.prod hJ)
        hb_nn); refine aePrR (measurableSet_le measurable_const (mVS hJ ha hb)) ?_; filter_upwards
        [aeMem hJ, ae_restrict_of_ae (aePr hap)] with t htJ hat; filter_upwards [aeMem hJ,
        ae_restrict_of_ae (aePr hbs)] with s hsJ hbs_u; rw [vsIoo a b htJ hsJ]; refine
        integral_nonneg_of_ae ((aeIff mIoo).2 ?_); filter_upwards [hat, hbs_u] with u hau hbu hu;
        exact mul_nonneg (hau ⟨htJ, memIoo hsJ htJ hu⟩) (hbu ⟨memIoo hsJ htJ hu, hsJ⟩)); have hiNN :
    ∀ n : ℕ, ∀ᵐ p ∂rμ (J ×ˢ J), 0 ≤ vPow J κ n p.1 p.2 := (by
      intro n; induction n with
      | zero => exact hnn
      | succ n ih => exact hsNN (hκ.volterraIterPow hJ n).1 hκ.1 ih hnn); filter_upwards
    [ae_all_iff.2 hiNN] with ⟨t, s⟩ hp; by_cases hmem : (t, s) ∈ vTri J;
    (· rw [neumannVolterraResolvent_of_mem_volterraTriangle κ hmem]; exact tsum_nonneg hp);
    (· rw [neumannVolterraResolvent_of_notMem_volterraTriangle κ hmem])
/-- Non-negativity a.e. on `[0, T] × [0, T]` of any Volterra resolvent `r` of a non-negative `κ`. -/
theorem isVolterraResolvent_ae_nonneg {T c α : ℝ} (hT : 0 < T) (hc : 0 < c) (hα : α ∈ Ioc 0 1) {κ r
  : ℝ → ℝ → ℝ} (hκ : IsVolterraKernelLInfty (Icc 0 T) κ) (hnn : ∀ᵐ p ∂volume.restrict (Icc 0 T ×ˢ
  Icc 0 T), 0 ≤ κ p.1 p.2) (hslice : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ s ∈ Icc 0 t, ∫ u in Ioo s t,
  |κ t u| ≤ c * (t - s) ^ α) (hr : IsVolterraResolvent (Icc 0 T) κ r) : ∀ᵐ p ∂volume.restrict (Icc 0
  T ×ˢ Icc 0 T), 0 ≤ r p.1 p.2 := by
  have heq := isVolterraResolvent_ae_unique mIcc hκ hr (isVolterraResolvent_neumannVolterraResolvent
    hT hc hα hκ hslice); filter_upwards [heq, neumannVolterraResolvent_ae_nonneg mIcc hκ.1 hnn] with
    _ hp₁ hp₂ using hp₁ ▸ hp₂
/-- Explicit Volterra Grönwall inequality on `[0, T]` with factor `1 + volterraLInftyNorm _ r`. -/
theorem volterra_gronwall_ineq_explicit {T c α : ℝ} (hT : 0 < T) (hc : 0 < c) (hα : α ∈ Ioc 0 1) {κ
  r : ℝ → ℝ → ℝ} (hκ : IsVolterraKernelLInfty (Icc 0 T) κ) (hκ_nn : ∀ᵐ p ∂volume.restrict (Icc 0 T
  ×ˢ Icc 0 T), 0 ≤ κ p.1 p.2) (hslice : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ s ∈ Icc 0 t, ∫ u in Ioo s
  t, |κ t u| ≤ c * (t - s) ^ α) (hr : IsVolterraResolvent (Icc 0 T) κ r) {f x : ℝ → ℝ} (hf :
  ContinuousOn f (Icc 0 T)) (hx : ContinuousOn x (Icc 0 T)) (hineq : ∀ᵐ t ∂volume.restrict (Icc 0
  T), x t ≤ f t + ∫ u in Ioo 0 t, κ t u * x u) : ∀ t ∈ Icc 0 T, x t ≤ (1 + volterraLInftyNorm (Icc 0
  T) r) * sSup ((fun v ↦ |f v|) '' Icc 0 t) := by
  let J := Icc 0 T; let C : ℝ := 1 + vNorm J r; let supF (b : ℝ) := sSup ((fun v ↦ |f v|) '' Icc 0
    b); have hC_pos : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one ENNReal.toReal_nonneg; have hfB
    (t : ℝ) (ht : t ∈ J) : BddAbove ((fun v ↦ |f v|) '' Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn ((continuous_abs.comp_continuousOn hf).mono
    (Icc_subset_Icc_right ht.2))).bddAbove; let Mx : ℝ := sSup ((fun v ↦ |x v|) '' J); have hrNN :=
    ae_prod_imp (measurableSet_Icc.prod mIcc) (isVolterraResolvent_ae_nonneg hT hc hα hκ hκ_nn
    hslice hr); have hrPr := ae_prod_imp (mTri mIcc) hr.2.1; have haeB : ∀ᵐ t ∂rμ J, x t ≤ C * supF
    t := (by
      filter_upwards [aeMem mIcc, aeEss fun t ↦ ∫⁻ u in J, ‖r t u‖ₑ, aeEss fun t ↦ ∫⁻ u in J, ‖κ t
        u‖ₑ, ae_restrict_of_ae (aePr hrNN), ae_restrict_of_ae (aePr hrPr), hineq] with t htJ hr_t
        hκ_t hr_t_nn hres_t hxt; have hr_fin : ∫⁻ u in J, ‖r t u‖ₑ < ⊤ := hr_t.trans_lt hr.1.2; have
        hκ_fin : ∫⁻ u in J, ‖κ t u‖ₑ < ⊤ := hκ_t.trans_lt hκ.2; have hsub_t : Ioo 0 t ⊆ J := fun _
        hu ↦ ⟨hu.1.le, hu.2.le.trans htJ.2⟩; have hl_mul {a : ℝ → ℝ} (ha_m : Measurable a) {g : ℝ →
        ℝ} (hg : ContinuousOn g J) {s b : ℝ} (hb : b ≤ T) (hsb : s ≤ b) : ∫⁻ u in Ioo 0 s, ‖a u * g
        u‖ₑ ≤ (∫⁻ u in J, ‖a u‖ₑ) * ENNReal.ofReal (sSup ((fun v ↦ |g v|) '' Icc 0 b)) := (by
          have hg_bdd : BddAbove ((fun v ↦ |g v|) '' Icc 0 b) :=
            (isCompact_Icc.image_of_continuousOn ((continuous_abs.comp_continuousOn hg).mono
            (Icc_subset_Icc_right hb))).bddAbove; rw [← lintegral_mul_const _ ha_m.eNorm]; refine
            (setLIntegral_mono_ae (ha_m.eNorm.mul_const _).aemeasurable (evAll fun u hu ↦ ?_)).trans
            (lintegral_mono_set fun _ hu ↦ ⟨hu.1.le, hu.2.le.trans (hsb.trans hb)⟩); rw [eNorm_mul,
            Real.eNorm_eq_ofReal_abs (g u)]; gcongr; exact le_csSup hg_bdd ⟨u, ⟨hu.1.le,
            hu.2.le.trans hsb⟩, rfl⟩); have hiM {a : ℝ → ℝ} (ha_m : Measurable a) (ha_fin : ∫⁻ u in
        J, ‖a u‖ₑ < ⊤) {g : ℝ → ℝ} (hg : ContinuousOn g J) : IntegrableOn (fun u ↦ a u * g u) (Ioo 0
        t) volume := ⟨ha_m.aestronglyMeasurable.mul ((hg.mono hsub_t).aestronglyMeasurable mIoo),
        hasFiniteIntegral_iff_eNorm.2 ((hl_mul ha_m hg le_rfl htJ.2).trans_lt (ENNReal.mul_lt_top
        ha_fin ENNReal.ofReal_lt_top))⟩; have hfF : ∫⁻ v in Ioo 0 t, ‖r t v‖ₑ * ∫⁻ u in Ioo 0 v, ‖κ
        v u * x u‖ₑ < ⊤ := (by
          have hκ_ae : ∀ᵐ v ∂rμ J, ∫⁻ u in J, ‖κ v u‖ₑ ≤ eNorm J κ := aeEss fun v ↦ ∫⁻ u in J, ‖κ v
            u‖ₑ; have hle : ∫⁻ v in Ioo 0 t, ‖r t v‖ₑ * ∫⁻ u in Ioo 0 v, ‖κ v u * x u‖ₑ ≤ ∫⁻ v in J,
            ‖r t v‖ₑ * (eNorm J κ * ENNReal.ofReal Mx) := (by
              refine (setLIntegral_mono_ae (hr.1.1.1.of_uncurry_left.eNorm.mul_const _).aemeasurable
                ?_).trans (lintegral_mono_set hsub_t); filter_upwards [(aeIff mIcc).1 hκ_ae] with v
                hv hvIoo; have hv' := hv (hsub_t hvIoo); exact mulL ((hl_mul hκ.1.1.of_uncurry_left
                hx le_rfl (hvIoo.2.le.trans htJ.2)).trans (by gcongr)) zero_le); exact (hle.trans_eq
            (lintegral_mul_const _ hr.1.1.1.of_uncurry_left.eNorm)).trans_lt (ENNReal.mul_lt_top
            hr_fin (ENNReal.mul_lt_top hκ.2 ENNReal.ofReal_lt_top))); obtain ⟨hirκ, hfub⟩ := fubVS
        hr.1.1.1 hκ.1.1 ((hx.mono hsub_t).aestronglyMeasurable mIoo) htJ ⟨le_rfl, hT.le⟩ hfF; have
        hirx := hiM hr.1.1.1.of_uncurry_left hr_fin hx; have hirf := hiM hr.1.1.1.of_uncurry_left
        hr_fin hf; have hiκx := hiM hκ.1.1.of_uncurry_left hκ_fin hx; have hre : ∫ u in Ioo 0 t,
        vStar J r κ t u * x u = (∫ u in Ioo 0 t, r t u * x u) - ∫ u in Ioo 0 t, κ t u * x u := (by
          have hae : ∀ᵐ u ∂rμ (Ioo 0 t), vStar J r κ t u * x u = r t u * x u - κ t u * x u := (by
              rw [aeIff mIoo]; filter_upwards [hres_t] with u hu huIoo; rw [← sub_mul, hu ⟨htJ,
                hsub_t huIoo, huIoo.2.le⟩]); rw [integral_congr_ae hae, integral_sub hirx hiκx]);
        have hcL : ∫ v in Ioo 0 t, r t v * x v ≤ (∫ v in Ioo 0 t, r t v * f v) + ∫ v in Ioo 0 t, r t
        v * ∫ u in Ioo 0 v, κ v u * x u := (by
          rw [← integral_add hirf hirκ]; refine integral_mono_ae hirx (hirf.add hirκ) ?_;
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_t hineq, ae_restrict_of_ae
            hr_t_nn, aeMem mIoo] with v hv hr_nn hvIoo; rw [← mul_add]; exact mulL hv (hr_nn ⟨htJ,
            hsub_t hvIoo⟩)); let gt := supF t; have hgt_nn : 0 ≤ gt := (abs_nonneg (f 0)).trans
        (le_csSup (hfB t htJ) ⟨0, ⟨le_rfl, htJ.1⟩, rfl⟩); have hft_le : f t ≤ gt := (le_abs_self (f
        t)).trans (le_csSup (hfB t htJ) ⟨t, ⟨htJ.1, le_rfl⟩, rfl⟩); have hrf_le : ∫ v in Ioo 0 t, r
        t v * f v ≤ vNorm J r * gt := (by
          have he : ‖∫ v in Ioo 0 t, r t v * f v‖ₑ ≤ eNorm J r * ENNReal.ofReal gt :=
            (eNorm_integral_le_lintegral_eNorm _).trans ((hl_mul hr.1.1.1.of_uncurry_left hf htJ.2
            le_rfl).trans (by gcongr; exact hr_t)); refine (le_abs_self _).trans ?_; rw
            [Real.eNorm_eq_ofReal_abs] at he; have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top
            hr.1.2.ne ENNReal.ofReal_ne_top) he; rwa [ENNReal.toReal_ofReal (abs_nonneg _),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal hgt_nn, ← volterraLInftyNorm_apply] at hm);
        have hC_gt : gt + vNorm J r * gt = C * gt := (by dsimp [C]; ring); linarith); intro t₀ ht₀;
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_; let gt₀ := supF t₀; have hf0 : |f t₀| ≤ gt₀ :=
    le_csSup (hfB t₀ ht₀) ⟨t₀, ⟨ht₀.1, le_rfl⟩, rfl⟩; obtain ⟨δ₁, hδ₁, hcx⟩ :=
    Metric.continuousWithinAt_iff.1 (hx t₀ ht₀) (ε / 2) (half_pos hε); obtain ⟨δ₂, hδ₂, hcf⟩ :=
    Metric.continuousWithinAt_iff.1 ((continuous_abs.comp_continuousOn hf) t₀ ht₀) (ε / (2 * C))
    (by positivity); let δ := min δ₁ δ₂; let U := Ioo (max 0 (t₀ - δ / 2)) (min T (t₀ + δ / 2));
    have hab : max 0 (t₀ - δ / 2) < min T (t₀ + δ / 2) := lt_min (max_lt hT
    (by linarith [ht₀.2, lt_min hδ₁ hδ₂])) (max_lt (by linarith [ht₀.1, lt_min hδ₁ hδ₂])
    (by linarith [lt_min hδ₁ hδ₂])); have hUs : U ⊆ J := fun _ ht ↦ ⟨(le_max_left _ _).trans
    ht.1.le, ht.2.le.trans (min_le_left _ _)⟩; have : NeZero (rμ U) := ⟨fun h0 ↦
    (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
    (by simpa [U, Real.volume_Ioo] using congr_arg (· univ) h0)⟩; obtain ⟨t, htIoo, ht_le⟩ :=
    ((aeMem mIoo).and (ae_restrict_of_ae_restrict_of_subset hUs haeB)).exists; have htJ : t ∈ J :=
    hUs htIoo; have hdt : dist t t₀ < δ₁ := (by
      rw [Real.dist_eq, abs_lt]; exact
        ⟨(by linarith [le_max_right 0 (t₀ - δ / 2), htIoo.1, min_le_left δ₁ δ₂]),
        (by linarith [min_le_right T (t₀ + δ / 2), htIoo.2, min_le_left δ₁ δ₂])⟩); have hxt₀ : x t₀
    - ε / 2 ≤ x t := (by have hd := hcx htJ hdt; rw [Real.dist_eq, abs_lt] at hd; linarith); have
    hgl : supF t ≤ gt₀ + ε / (2 * C) := (by
      refine csSup_le ⟨|f 0|, 0, ⟨le_rfl, htJ.1⟩, rfl⟩ ?_; rintro _ ⟨v, hv, rfl⟩; by_cases hvt₀ : v
        ≤ t₀
      · exact (le_csSup (hfB t₀ ht₀) ⟨v, ⟨hv.1, hvt₀⟩, rfl⟩).trans (le_add_of_nonneg_right
          (by positivity))
      · push Not at hvt₀; have hdv : dist v t₀ < δ₂ := (by
            rw [Real.dist_eq, abs_lt]; exact ⟨(by linarith),
              (by linarith [hv.2, htIoo.2, min_le_right T (t₀ + δ / 2), min_le_right δ₁ δ₂])⟩); have
          hdf := hcf ⟨hv.1, hv.2.trans htJ.2⟩ hdv; change dist |f v| |f t₀| < ε / (2 * C) at hdf; rw
          [Real.dist_eq, abs_lt] at hdf; linarith [hf0]); have hCm : C * (gt₀ + ε / (2 * C)) = C *
    gt₀ + ε / 2 := (by have hCne : C ≠ 0 := hC_pos.ne'; field_simp); linarith [mulL hgl hC_pos.le]
/-- One-variable Volterra Grönwall inequality on `[0, T]` with uniform constant `C_{κ, T} > 0`. -/
theorem volterra_gronwall_ineq {T c α : ℝ} (hT : 0 < T) (hc : 0 < c) (hα : α ∈ Ioc 0 1) {κ : ℝ → ℝ →
  ℝ} (hκ : IsVolterraKernelLInfty (Icc 0 T) κ) (hκ_nn : ∀ᵐ p ∂volume.restrict (Icc 0 T ×ˢ Icc 0 T),
  0 ≤ κ p.1 p.2) (hslice : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ s ∈ Icc 0 t, ∫ u in Ioo s t, |κ t u| ≤
  c * (t - s) ^ α) : ∃ C > 0, ∀ f x : ℝ → ℝ, ContinuousOn f (Icc 0 T) → ContinuousOn x (Icc 0 T) →
  (∀ᵐ t ∂volume.restrict (Icc 0 T), x t ≤ f t + ∫ u in Ioo 0 t, κ t u * x u) → ∀ t ∈ Icc 0 T, x t ≤
  C * sSup ((fun v ↦ |f v|) '' Icc 0 t) := ⟨1 + vNorm (Icc 0 T) (nRes (Icc 0 T) κ),
  add_pos_of_pos_of_nonneg zero_lt_one ENNReal.toReal_nonneg, fun _ _ hf hx hineq ↦
  volterra_gronwall_ineq_explicit hT hc hα hκ hκ_nn hslice
  (isVolterraResolvent_neumannVolterraResolvent hT hc hα hκ hslice) hf hx hineq⟩

end Papers.arxiv_2609_17472
