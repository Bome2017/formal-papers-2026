module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erich Novak, Friedrich Pillichshammer,
   "Extreme $L_p$ discrepancy, numerical integration and the curse of dimensionality",
   arXiv:2602.19760, https://arxiv.org/abs/2602.19760. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19760.Defs
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discrepancy-Integration Duality for Extreme $L_p$ Discrepancy

Establishes the closed-form initial extreme $L_p$ discrepancy $L_{p,0}^{\mathrm{ext}}$,
analytic and norm properties of the box-indicator representation operator $T_d$ and dual space
$F_{d,q}$ (Remarks 1–2), the Fubini error identity, Theorem 2 (`discrepancy_integration_duality`),
Corollary 1 (minimal worst-case error vs. minimal extreme discrepancy), Proposition 3 (explicit
worst-case function $h_d$ and initial error equality), and Corollary 2 (information complexity vs.
inverse extreme discrepancy).

## Main declarations

- `Papers.arxiv_2602_19760.initialExtremeLpDiscrepancy_eq_rpow`: Closed-form value of
  $L_{p,0}^{\mathrm{ext}}$ for $p \in [1, \infty)$.
- `Papers.arxiv_2602_19760.boxNorm_tensorProd_le`: Submultiplicativity of the box norm on
  rank-one tensor products (Remark 2).
- `Papers.arxiv_2602_19760.discrepancy_integration_duality`: Theorem 2,
  $e(Q_{\mathcal{P},\mathcal{A}}; F_{d,q}) = L_{p,N}^{\mathrm{ext}}(\mathcal{P}, \mathcal{A})$.
- `Papers.arxiv_2602_19760.worstCaseFunction`: Explicit worst-case function $h_d$ for
  integration in $F_{d,q}$ (Proposition 3).

## Source correspondence

- `tractvscurse_v7.tex` (`arXiv:2602.19760`), Sections 2–3,
  Remarks 1–2, Theorem 2 (`thm:main`), Corollary 1 (`cor1`), Proposition 3 (`pr:wc:fct`),
  and Corollary 2 (`cor2`).
-/

public section

namespace Papers.arxiv_2602_19760

open MeasureTheory Set
open scoped ENNReal

/-! ### Reusable $L_p$ norm and simplex domain helpers -/

private lemma memLp_top_of_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {M : ℝ} (hM : 0 ≤ M)
    (hae : ∀ᵐ x ∂μ, |f x| ≤ M) : MemLp f ⊤ μ ∧ (eLpNorm f ⊤ μ).toReal ≤ M := by
  have hess : eLpNormEssSup f μ ≤ ENNReal.ofReal M :=
    eLpNormEssSup_le_of_ae_bound (hae.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)
  rw [memLp_iff, eLpNorm_exponent_top hf]
  exact ⟨lt_of_le_of_lt hess ENNReal.ofReal_lt_top,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hess).trans_eq (ENNReal.toReal_ofReal hM)⟩

private lemma ae_abs_le_eLpNorm_top_toReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f ⊤ μ) : ∀ᵐ x ∂μ, |f x| ≤ (eLpNorm f ⊤ μ).toReal := by
  filter_upwards [eNorm_ae_le_eLpNormEssSup f μ] with x hx
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable, Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_toReal hf.eLpNorm_ne_top] at hx
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hx

private lemma memLp_of_integral_abs_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hint : Integrable (fun x ↦ |f x| ^ q.toReal) μ) : MemLp f q μ := by
  have hq_ne : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq_ne hq_top
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq_ne hq_top hf]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_)
    (hasFiniteIntegral_iff_eNorm.1 hint.hasFiniteIntegral)
  simp_rw [Real.eNorm_eq_ofReal_abs]
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (f x)) q.toReal),
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f x)) hq_pos.le]

private lemma eLpNorm_toReal_eq_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ⊤) {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f q μ).toReal = (∫ x, |f x| ^ q.toReal ∂μ) ^ (1 / q.toReal) := by
  have hq_ne : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq_ne hq_top
  rw [eLpNorm_eq_eLpNorm' hq_ne hq_top hf, eLpNorm'_eq_lintegral_eNorm, ← ENNReal.toReal_rpow]
  congr 1; rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (hf.norm.aemeasurable.pow_const q.toReal).aestronglyMeasurable]
  congr 1; refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]

private lemma eLpNorm_one_toReal_eq_integral_abs {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) : (eLpNorm f 1 μ).toReal = ∫ a, |f a| ∂μ := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf, ← integral_norm_eq_lintegral_eNorm hf]
  simp [Real.norm_eq_abs]

private lemma volume_pi_Ioo_pos {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) :
    0 < (volume : Measure (Fin d → ℝ)) (Set.pi univ fun j ↦ Ioo (a j) (b j)) := by
  rw [volume_pi_pi]; simp only [Real.volume_Ioo]
  exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ ↦
    (ENNReal.ofReal_pos.2 (sub_pos.2 (hab j))).ne')

private noncomputable abbrev simplexMeasure (d : ℕ) : Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
  volume.restrict (simplexDomain d)

private def unitSimplex2D : Set (ℝ × ℝ) := {w : ℝ × ℝ | 0 ≤ w.1 ∧ w.1 ≤ w.2 ∧ w.2 ≤ 1}

private lemma isCompact_unitSimplex2D : IsCompact unitSimplex2D :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    ((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const)))
    fun _ ⟨ha0, hab, hb1⟩ ↦ ⟨⟨ha0, hab.trans hb1⟩, ⟨ha0.trans hab, hb1⟩⟩

private lemma measurableSet_unitSimplex2D : MeasurableSet unitSimplex2D :=
  isCompact_unitSimplex2D.measurableSet

private lemma isCompact_simplexDomain (d : ℕ) : IsCompact (simplexDomain d) :=
  ((QMC.isCompact_unitCube d).prod (QMC.isCompact_unitCube d)).of_isClosed_subset
    (isClosed_simplexDomain d) fun _ hz ↦ ⟨hz.1, hz.2.1⟩

private lemma prod_sub_le_one_of_mem_simplexDomain {d : ℕ} {a b : Fin d → ℝ}
    (hab : (a, b) ∈ simplexDomain d) : ∏ j : Fin d, (b j - a j) ≤ 1 :=
  (Finset.prod_le_prod₀ (fun j _ ↦ sub_nonneg.2 (hab.2.2 j)) (g := fun _ ↦ (1 : ℝ))
    fun j _ ↦ by linarith [(hab.1 j (mem_univ j)).1, (hab.2.1 j (mem_univ j)).2]).trans_eq
    (by simp)

private lemma volume_restrict_simplexDomain_univ_le_one (d : ℕ) :
    (simplexMeasure d).real Set.univ ≤ 1 := by
  rw [Measure.real, Measure.restrict_apply_univ]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (volume_simplexDomain_le_one d)).trans_eq
    ENNReal.toReal_one

private lemma volume_simplexDomain_pos (d : ℕ) :
    0 < (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))) (simplexDomain d) := by
  have hsub : (Set.pi univ fun _ : Fin d ↦ Ioo (0 : ℝ) (1 / 3)) ×ˢ
      (Set.pi univ fun _ : Fin d ↦ Ioo (2 / 3 : ℝ) 1) ⊆ simplexDomain d := fun ⟨a, b⟩ ⟨ha, hb⟩ ↦
    ⟨fun j _ ↦ ⟨(ha j trivial).1.le, by linarith [(ha j trivial).2]⟩,
     fun j _ ↦ ⟨by linarith [(hb j trivial).1], (hb j trivial).2.le⟩,
     fun j ↦ by linarith [(ha j trivial).2, (hb j trivial).1]⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub); rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_pos (volume_pi_Ioo_pos fun _ ↦ by norm_num).ne'
    (volume_pi_Ioo_pos fun _ ↦ by norm_num).ne'

private lemma arrowProd_preimage_simplexDomain (d : ℕ) :
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)) ⁻¹' (simplexDomain d) =
      Set.pi Set.univ (fun _ : Fin d ↦ unitSimplex2D) := by
  ext w; dsimp [MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  simp only [mem_preimage, mem_simplexDomain, QMC.unitCube_def, mem_pi, mem_univ,
    forall_true_left, mem_Icc, unitSimplex2D, mem_ofPred_eq]
  exact ⟨fun ⟨ha, hb, hab⟩ j ↦ ⟨(ha j).1, hab j, (hb j).2⟩, fun h ↦
    ⟨fun j ↦ ⟨(h j).1, (h j).2.1.trans (h j).2.2⟩,
      fun j ↦ ⟨(h j).1.trans (h j).2.1, (h j).2.2⟩, fun j ↦ (h j).2.1⟩⟩

private lemma setIntegral_simplexDomain_prod {d : ℕ} (g : Fin d → ℝ × ℝ → ℝ) :
    ∫ z in simplexDomain d, ∏ j : Fin d, g j (z.1 j, z.2 j) =
      ∏ j : Fin d, ∫ w in unitSimplex2D, g j w := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)
  have h1 := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)).setIntegral_preimage_emb
    e.measurableEmbedding (fun z ↦ ∏ j : Fin d, g j (z.1 j, z.2 j)) (simplexDomain d)
  rw [← h1, arrowProd_preimage_simplexDomain, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (fun j w ↦ g j w)

private lemma setIntegral_simplexDomain_one (g : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ) :
    ∫ z in simplexDomain 1, g z = ∫ w in unitSimplex2D, g (fun _ ↦ w.1, fun _ ↦ w.2) := by
  have h := setIntegral_simplexDomain_prod (d := 1) (fun _ w ↦ g (fun _ ↦ w.1, fun _ ↦ w.2))
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at h
  rw [← h]; refine setIntegral_congr_fun (measurableSet_simplexDomain 1) fun z _ ↦ ?_
  congr 1; ext i <;> fin_cases i <;> rfl

private lemma setIntegral_unitSimplex2D {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f unitSimplex2D volume) :
    ∫ w in unitSimplex2D, f w = ∫ a in (0 : ℝ)..1, ∫ b in a..1, f (a, b) := by
  have hsub : unitSimplex2D ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun _ ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2.trans h3⟩, ⟨h1.trans h2, h3⟩⟩
  have hind : IntegrableOn (unitSimplex2D.indicator f) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod,
      integrableOn_indicator_iff measurableSet_unitSimplex2D.nullMeasurableSet,
      inter_eq_left.2 hsub]
  rw [← inter_eq_right.2 hsub, ← setIntegral_indicator measurableSet_unitSimplex2D,
    Measure.volume_eq_prod, setIntegral_prod _ hind, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  refine intervalIntegral.integral_congr fun a ha ↦ ?_; rw [uIcc_of_le (zero_le_one' ℝ)] at ha
  have hslice : Icc (0 : ℝ) 1 ∩ ((fun b : ℝ ↦ (a, b)) ⁻¹' unitSimplex2D) = Icc a 1 := by
    ext b; simp only [mem_inter_iff, mem_preimage, mem_Icc, unitSimplex2D, mem_ofPred_eq]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨⟨ha.1.trans h.1, h.2⟩, ha.1, h⟩⟩
  rw [show (fun b : ℝ ↦ unitSimplex2D.indicator f (a, b)) =
      ((fun b : ℝ ↦ (a, b)) ⁻¹' unitSimplex2D).indicator (fun b ↦ f (a, b)) from
      funext fun b ↦ by by_cases hb : (a, b) ∈ unitSimplex2D <;> simp [hb],
    setIntegral_indicator (measurableSet_unitSimplex2D.preimage (by fun_prop)), hslice,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha.2]

private lemma intervalIntegral_sub_rpow_right {a u v α : ℝ} (hα : 0 ≤ α) :
    ∫ b in u..v, (b - a) ^ α = ((v - a) ^ (α + 1) - (u - a) ^ (α + 1)) / (α + 1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ α) a,
    integral_rpow (Or.inl (by linarith))]

private lemma intervalIntegral_sub_rpow_left {u v c α : ℝ} (hα : 0 ≤ α) :
    ∫ a in u..v, (c - a) ^ α = ((c - u) ^ (α + 1) - (c - v) ^ (α + 1)) / (α + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ α) c,
    integral_rpow (Or.inl (by linarith))]

private lemma setIntegral_unitSimplex2D_rpow {α : ℝ} (hα : 0 ≤ α) :
    ∫ w in unitSimplex2D, (w.2 - w.1) ^ α = ((α + 1) * (α + 2))⁻¹ := by
  have hcont : ContinuousOn (fun w : ℝ × ℝ ↦ (w.2 - w.1) ^ α) unitSimplex2D :=
    (continuous_snd.sub continuous_fst).continuousOn.rpow_const fun _ _ ↦ Or.inr hα
  rw [setIntegral_unitSimplex2D (hcont.integrableOn_compact isCompact_unitSimplex2D),
    intervalIntegral.integral_congr fun a _ ↦ by
      rw [intervalIntegral_sub_rpow_right hα, sub_self,
        Real.zero_rpow (by linarith : α + 1 ≠ 0), sub_zero],
    intervalIntegral.integral_div, intervalIntegral_sub_rpow_left (by linarith)]
  simp only [sub_zero, sub_self, Real.zero_rpow (by linarith : α + 1 + 1 ≠ 0), Real.one_rpow]
  field_simp [(by linarith : α + 1 ≠ 0), (by linarith : α + 1 + 1 ≠ 0)]; ring

private lemma setIntegral_simplexDomain_rpow_p {p : ℝ} (hp : 0 ≤ p) (d : ℕ) :
    ∫ z in simplexDomain d, ∏ j : Fin d, (z.2 j - z.1 j) ^ p =
      ((p + 1) * (p + 2)) ^ (-(d : ℝ)) := by
  rw [setIntegral_simplexDomain_prod (fun _ w ↦ (w.2 - w.1) ^ p)]
  simp only [setIntegral_unitSimplex2D_rpow hp, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Real.rpow_natCast, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]

/-! ### Initial extreme $L_p$ discrepancy ($L_{p,0}^{\mathrm{ext}}$) -/

private lemma localDiscrepancy_elim0 (d : ℕ) :
    (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ localDiscrepancy Fin.elim0 Fin.elim0 z.1 z.2) =
      -(fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ ∏ j : Fin d, (z.2 j - z.1 j)) := by
  ext z; simp [localDiscrepancy_def]

/-- Closed-form formula $L_{p,0}^{\mathrm{ext}} = ((p+1)(p+2))^{-d/p}$ for $p \in [1, \infty)$
(`tractvscurse_v7.tex`, Section 2). -/
theorem initialExtremeLpDiscrepancy_eq_rpow {p : ℝ} (hp : 1 ≤ p) (d : ℕ) :
    initialExtremeLpDiscrepancy (ENNReal.ofReal p) d = ((p + 1) * (p + 2)) ^ (-(d : ℝ) / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  rw [initialExtremeLpDiscrepancy_def, extremeLpDiscrepancy_def, localDiscrepancy_elim0,
    eLpNorm_neg, eLpNorm_toReal_eq_rpow hp1 ENNReal.ofReal_ne_top
      (Continuous.aestronglyMeasurable (by fun_prop)), ENNReal.toReal_ofReal hp0.le,
    setIntegral_congr_fun (measurableSet_simplexDomain d) fun z hz ↦ by
      rw [abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ sub_nonneg.2 (hz.2.2 j)),
        ← Real.finsetProd_rpow _ _ (fun j _ ↦ sub_nonneg.2 (hz.2.2 j))],
    setIntegral_simplexDomain_rpow_p hp0.le d, ← Real.rpow_mul (by positivity)]
  congr 1; ring

/-- Initial extreme $L_\infty$ discrepancy $L_{\infty,0}^{\mathrm{ext}} = 1$. -/
theorem initialExtremeLpDiscrepancy_top (d : ℕ) : initialExtremeLpDiscrepancy ⊤ d = 1 := by
  rw [initialExtremeLpDiscrepancy_def, extremeLpDiscrepancy_def, localDiscrepancy_elim0,
    eLpNorm_neg, eLpNorm_exponent_top (Continuous.aestronglyMeasurable (by fun_prop))]
  have hle : eLpNormEssSup (fun z ↦ ∏ j : Fin d, (z.2 j - z.1 j)) (simplexMeasure d) ≤ 1 := by
    rw [← ENNReal.ofReal_one]; refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [ae_restrict_mem (measurableSet_simplexDomain d)] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ sub_nonneg.2 (hz.2.2 j))]
    exact prod_sub_le_one_of_mem_simplexDomain hz
  have hge : 1 ≤ eLpNormEssSup (fun z ↦ ∏ j : Fin d, (z.2 j - z.1 j)) (simplexMeasure d) := by
    by_contra! hlt
    set M := eLpNormEssSup (fun z ↦ ∏ j : Fin d, (z.2 j - z.1 j)) (simplexMeasure d)
    have hctop : M ≠ ⊤ := (hlt.trans ENNReal.one_lt_top).ne
    have hcr : M.toReal < 1 := by simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
    have hev : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), M.toReal < (1 - 2 * δ) ^ d ∧ δ < 1 / 4 :=
      (((Continuous.continuousAt (by fun_prop) :
          ContinuousAt (fun δ : ℝ ↦ (1 - 2 * δ) ^ d) 0).tendsto.eventually
        (Ioi_mem_nhds (by simpa using hcr))).and
        (eventually_lt_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds
    obtain ⟨δ, ⟨hδr, hδ4⟩, hδ0⟩ := (hev.and self_mem_nhdsWithin).exists
    let U : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
      (Set.pi univ fun _ ↦ Ioo (0 : ℝ) δ) ×ˢ (Set.pi univ fun _ ↦ Ioo (1 - δ) 1)
    have hU_sub : U ⊆ simplexDomain d := fun ⟨a, b⟩ ⟨ha, hb⟩ ↦
      ⟨fun j _ ↦ ⟨(ha j trivial).1.le, by linarith [(ha j trivial).2]⟩,
       fun j _ ↦ ⟨by linarith [(hb j trivial).1], (hb j trivial).2.le⟩,
       fun j ↦ by linarith [(ha j trivial).2, (hb j trivial).1]⟩
    have hU_pos : 0 < (simplexMeasure d) U := by
      rw [Measure.restrict_apply ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).prod
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)), inter_eq_left.2 hU_sub,
        Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_pos (volume_pi_Ioo_pos fun _ ↦ hδ0).ne'
        (volume_pi_Ioo_pos fun _ ↦ by linarith).ne'
    have hU_gt : ∀ z ∈ U, M < ‖∏ j : Fin d, (z.2 j - z.1 j)‖ₑ := fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ by
      have hprod : (1 - 2 * δ) ^ d ≤ ∏ j : Fin d, (b j - a j) := by
        calc (1 - 2 * δ) ^ d = ∏ _ : Fin d, (1 - 2 * δ) := by simp
          _ ≤ ∏ j : Fin d, (b j - a j) := Finset.prod_le_prod₀ (fun _ _ ↦ by linarith)
              fun j _ ↦ by linarith [(ha j trivial).2, (hb j trivial).1]
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_trans (pow_nonneg (by linarith) d) hprod),
        ← ENNReal.ofReal_toReal hctop]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt (hδr.trans_le hprod))).2
        (hδr.trans_le hprod)
    exact hU_pos.ne' (measure_mono_null (fun z hz ↦ not_le.2 (hU_gt z hz))
      (ae_iff.1 (eNorm_ae_le_eLpNormEssSup _ _)))
  rw [le_antisymm hle hge]; simp

/-- Positivity of the initial extreme $L_p$ discrepancy $L_{p,0}^{\mathrm{ext}} > 0$
for all $p \in [1, \infty]$. -/
theorem initialExtremeLpDiscrepancy_pos {p : ℝ≥0∞} (hp : 1 ≤ p) (d : ℕ) :
    0 < initialExtremeLpDiscrepancy p d := by
  rcases eq_or_ne p ⊤ with rfl | htop
  · rw [initialExtremeLpDiscrepancy_top]; exact zero_lt_one
  · have hp_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono htop hp
    rw [← ENNReal.ofReal_toReal htop, initialExtremeLpDiscrepancy_eq_rpow hp_real]
    exact Real.rpow_pos_of_pos (by positivity) _

/-! ### Measurability and supremum characterization for $p = \infty$ -/

private lemma measurable_boxIncidence (d : ℕ) :
    Measurable (fun p : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) ↦
      (halfOpenBox p.1.1 p.1.2).indicator (fun _ ↦ (1 : ℝ)) p.2) := by
  have hm : MeasurableSet {p : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) |
      p.2 ∈ halfOpenBox p.1.1 p.1.2} := by
    rw [show {p : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) |
          p.2 ∈ halfOpenBox p.1.1 p.1.2} =
        ⋂ j : Fin d, ({p | p.1.1 j ≤ p.2 j} ∩ {p | p.2 j < p.1.2 j}) by
      ext p; simp [mem_halfOpenBox]]
    exact MeasurableSet.iInter fun j ↦
      (measurableSet_le ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))
        ((measurable_pi_apply j).comp measurable_snd)).inter
        (measurableSet_lt ((measurable_pi_apply j).comp measurable_snd)
          ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)))
  rw [show (fun p : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) ↦
        (halfOpenBox p.1.1 p.1.2).indicator (fun _ ↦ (1 : ℝ)) p.2) =
      {p : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) |
        p.2 ∈ halfOpenBox p.1.1 p.1.2}.indicator (fun _ ↦ (1 : ℝ)) by
    ext p; by_cases hp : p.2 ∈ halfOpenBox p.1.1 p.1.2 <;>
      simp only [Set.indicator, Set.mem_ofPred_eq, hp, ↓reduceIte]]
  exact measurable_const.indicator hm

private lemma measurable_boxIndicator_left {d : ℕ} (x : Fin d → ℝ) :
    Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x) :=
  (measurable_boxIncidence d).comp (measurable_id.prodMk measurable_const)

private lemma measurable_localDiscrepancy {d N : ℕ} (pts : Fin N → Fin d → ℝ)
    (weights : Fin N → ℝ) :
    Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ localDiscrepancy pts weights z.1 z.2) :=
  (Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.mul (measurable_boxIndicator_left (pts k))).sub
    (Finset.measurable_prod Finset.univ fun j _ ↦ ((measurable_pi_apply j).comp measurable_snd).sub
        ((measurable_pi_apply j).comp measurable_fst))

private lemma localDiscrepancy_abs_le {d N : ℕ} (pts : Fin N → Fin d → ℝ)
    (weights : Fin N → ℝ) {a b : Fin d → ℝ} (hab : (a, b) ∈ simplexDomain d) :
    |localDiscrepancy pts weights a b| ≤ (∑ k : Fin N, |weights k|) + 1 := by
  rw [localDiscrepancy_def]
  have h1 : |∑ k : Fin N, weights k * (halfOpenBox a b).indicator (fun _ ↦ (1 : ℝ)) (pts k)| ≤
      ∑ k : Fin N, |weights k| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [abs_mul]; by_cases hk : pts k ∈ halfOpenBox a b <;> simp [hk])
  have h2 : |∏ j : Fin d, (b j - a j)| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ sub_nonneg.2 (hab.2.2 j))]
    exact prod_sub_le_one_of_mem_simplexDomain hab
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma memLp_localDiscrepancy {d N : ℕ} (pts : Fin N → Fin d → ℝ)
    (weights : Fin N → ℝ) (p : ℝ≥0∞) :
    MemLp (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ localDiscrepancy pts weights z.1 z.2)
      p (simplexMeasure d) := ((memLp_top_of_ae_abs_le (M := (∑ k : Fin N, |weights k|) + 1)
    (measurable_localDiscrepancy pts weights).aestronglyMeasurable (by positivity)
    (by filter_upwards [ae_restrict_mem (measurableSet_simplexDomain d)] with z hz
        exact localDiscrepancy_abs_le pts weights hz)).1).mono_exponent le_top

private lemma bddAbove_localDiscrepancy_set {d N : ℕ} (pts : Fin N → Fin d → ℝ)
    (weights : Fin N → ℝ) :
    BddAbove {r : ℝ | ∃ a b, (a, b) ∈ simplexDomain d ∧ r = |localDiscrepancy pts weights a b|} :=
  ⟨(∑ k : Fin N, |weights k|) + 1,
    fun _ ⟨_, _, hab, hr⟩ ↦ hr ▸ localDiscrepancy_abs_le pts weights hab⟩

private lemma nonempty_localDiscrepancy_set {d N : ℕ} (pts : Fin N → Fin d → ℝ)
    (weights : Fin N → ℝ) :
    {r : ℝ | ∃ a b, (a, b) ∈ simplexDomain d ∧ r = |localDiscrepancy pts weights a b|}.Nonempty :=
  ⟨|localDiscrepancy pts weights 0 0|, 0, 0,
    ⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ le_rfl⟩, rfl⟩

/-- Upper bound $L_{\infty,N}^{\mathrm{ext}}(\mathcal{P}, \mathcal{A}) \le
\sup_{(\boldsymbol{a},\boldsymbol{b}) \in \mathbb{D}_d}
|\Delta_{\mathcal{P},\mathcal{A}}([\boldsymbol{a},\boldsymbol{b}))|$ for arbitrary point sets
in $[0,1)^d$. -/
theorem extremeLpDiscrepancy_top_le_sSup {d N : ℕ} (pts : Fin N → Fin d → ℝ)
    (weights : Fin N → ℝ) : extremeLpDiscrepancy ⊤ pts weights ≤
      sSup {r : ℝ | ∃ a b, (a, b) ∈ simplexDomain d ∧ r = |localDiscrepancy pts weights a b|} := by
  rw [extremeLpDiscrepancy_def,
    eLpNorm_exponent_top (measurable_localDiscrepancy pts weights).aestronglyMeasurable]
  set S := {r : ℝ | ∃ a b, (a, b) ∈ simplexDomain d ∧ r = |localDiscrepancy pts weights a b|}
  obtain ⟨_, a, b, hab, rfl⟩ := nonempty_localDiscrepancy_set pts weights
  have hS_nonneg : 0 ≤ sSup S := (abs_nonneg _).trans
    (le_csSup (bddAbove_localDiscrepancy_set pts weights) ⟨a, b, hab, rfl⟩)
  have hess : eLpNormEssSup (fun z ↦ localDiscrepancy pts weights z.1 z.2)
      (volume.restrict (simplexDomain d)) ≤ ENNReal.ofReal (sSup S) :=
    eLpNormEssSup_le_of_ae_bound (by
      filter_upwards [ae_restrict_mem (measurableSet_simplexDomain d)] with z hz
      rw [Real.norm_eq_abs]
      exact le_csSup (bddAbove_localDiscrepancy_set pts weights) ⟨z.1, z.2, hz, rfl⟩)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hess).trans_eq (ENNReal.toReal_ofReal hS_nonneg)

/-- Supremum characterization $L_{\infty,N}^{\mathrm{ext}}(\mathcal{P}, \mathcal{A}) =
\sup_{(\boldsymbol{a},\boldsymbol{b}) \in \mathbb{D}_d}
|\Delta_{\mathcal{P},\mathcal{A}}([\boldsymbol{a},\boldsymbol{b}))|$ for interior point sets
in $(0,1)^d$ (where boundary left-continuity jumps at $a_j = x_{k,j} = 0$ do not occur). -/
theorem extremeLpDiscrepancy_top_eq_sSup {d N : ℕ} {pts : Fin N → Fin d → ℝ}
    (hpts : ∀ k j, pts k j ∈ Ioo (0 : ℝ) 1) (weights : Fin N → ℝ) :
    extremeLpDiscrepancy ⊤ pts weights =
      sSup {r : ℝ | ∃ a b, (a, b) ∈ simplexDomain d ∧ r = |localDiscrepancy pts weights a b|} := by
  refine le_antisymm (extremeLpDiscrepancy_top_le_sSup pts weights)
    (csSup_le (nonempty_localDiscrepancy_set pts weights) ?_)
  rintro r ⟨a, b, hab, rfl⟩; rw [extremeLpDiscrepancy_def,
    eLpNorm_exponent_top (measurable_localDiscrepancy pts weights).aestronglyMeasurable]
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · obtain ⟨rfl, rfl⟩ : a = Fin.elim0 ∧ b = Fin.elim0 :=
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    have hvol0 : (simplexMeasure 0) univ = 1 := by
      rw [Measure.restrict_apply_univ, show simplexDomain 0 = univ by
          ext z; simp [mem_simplexDomain, QMC.unitCube_def],
        Measure.volume_eq_prod, Measure.prod_apply MeasurableSet.univ]
      simp [MeasureTheory.volume_pi]
    have hae0 : (fun z ↦ localDiscrepancy pts weights z.1 z.2) =ᵐ[simplexMeasure 0]
        fun _ ↦ localDiscrepancy pts weights Fin.elim0 Fin.elim0 := .of_forall fun z ↦ by
      dsimp only; rw [Subsingleton.elim z.1 Fin.elim0, Subsingleton.elim z.2 Fin.elim0]
    rw [eLpNormEssSup_congr_ae hae0, eLpNormEssSup_const _ fun h ↦ by simp [h] at hvol0,
      Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
  · have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    by_cases hdeg : ∃ j : Fin d, a j = b j
    · obtain ⟨j₀, hj₀⟩ := hdeg
      have hbox : ∀ k, pts k ∉ halfOpenBox a b := fun k hk ↦ by linarith [(hk j₀).1, (hk j₀).2]
      have hprod0 : ∏ j : Fin d, (b j - a j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (sub_eq_zero.2 hj₀.symm)
      rw [show localDiscrepancy pts weights a b = 0 by simp [localDiscrepancy_def, hbox, hprod0],
        abs_zero]; exact ENNReal.toReal_nonneg
    · push Not at hdeg
      have hlt : ∀ j : Fin d, a j < b j := fun j ↦ lt_of_le_of_ne (hab.2.2 j) (hdeg j)
      let M_ess := (eLpNormEssSup (fun z ↦
        localDiscrepancy pts weights z.1 z.2) (simplexMeasure d)).toReal
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [← sub_le_iff_le_add]
      let minPos (f : Fin N → ℝ) : ℝ :=
        (insert (1 : ℝ) (Finset.univ.image f)).min' (Finset.insert_nonempty _ _)
      have hminPos_le : ∀ f k, minPos f ≤ f k := fun f k ↦ Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
      have hminPos_pos : ∀ f, (∀ k, 0 < f k) → 0 < minPos f := fun f hf ↦ by
        rw [Finset.lt_min'_iff]; intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy; · exact zero_lt_one
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hy; exact hf k
      let L_a : Fin d → ℝ := fun j ↦ minPos fun k ↦ if pts k j < a j then a j - pts k j else 1
      let L_b : Fin d → ℝ := fun j ↦ minPos fun k ↦ if pts k j < b j then b j - pts k j else 1
      let P_pos : Fin d → ℝ := fun j ↦ minPos fun k ↦ pts k j
      let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦
        min ((b j - a j) / 4) (min (L_a j) (min (L_b j) (P_pos j)))
      have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦
        lt_min (by linarith [hlt j]) (lt_min (hminPos_pos _ fun _ ↦ by split_ifs <;> linarith)
          (lt_min (hminPos_pos _ fun _ ↦ by split_ifs <;> linarith)
            (hminPos_pos _ fun k ↦ (hpts k j).1)))
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.1
        (Continuous.continuousAt (by fun_prop) : ContinuousAt
          (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ ∏ j : Fin d, (z.2 j - z.1 j)) (a, b)) ε hε
      let δ : ℝ := min (δ₀ / 2) (δ₁ / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hδ₁_pos)
      have hδ_bound : ∀ j : Fin d,
          δ < (b j - a j) / 4 ∧ δ < L_a j ∧ δ < L_b j ∧ δ < P_pos j := fun j ↦ by
        have h : δ < min ((b j - a j) / 4) (min (L_a j) (min (L_b j) (P_pos j))) :=
          lt_of_lt_of_le (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos))
            (Finset.inf'_le _ (Finset.mem_univ j))
        rwa [lt_min_iff, lt_min_iff, lt_min_iff] at h
      let lo_a : Fin d → ℝ := fun j ↦ if a j = 0 then 0 else max 0 (a j - δ)
      let hi_a : Fin d → ℝ := fun j ↦ if a j = 0 then δ else a j
      let U : Set ((Fin d → ℝ) × (Fin d → ℝ)) := (Set.pi univ fun j ↦ Ioo (lo_a j) (hi_a j)) ×ˢ
          (Set.pi univ fun j ↦ Ioo (b j - δ) (b j))
      have hhi_le : ∀ j, hi_a j ≤ a j + δ := fun j ↦ by dsimp [hi_a]; split_ifs <;> linarith
      have hlo_ge : ∀ j, a j - δ ≤ lo_a j := fun j ↦ by
        dsimp [lo_a]; split_ifs with haj <;> [linarith [haj, hδ_pos]; exact le_max_right _ _]
      have hU_sub : U ⊆ simplexDomain d := fun ⟨a', b'⟩ ⟨ha', hb'⟩ ↦
        ⟨fun j _ ↦ ⟨(by dsimp [lo_a]; split_ifs <;> simp : 0 ≤ lo_a j).trans (ha' j trivial).1.le,
            (ha' j trivial).2.le.trans (by
              dsimp [hi_a]; split_ifs <;>
                linarith [(hδ_bound j).1, (hab.2.1 j trivial).2, (hab.1 j trivial).2])⟩,
         fun j _ ↦ ⟨by linarith [(hδ_bound j).1, (hab.1 j trivial).1, (hb' j trivial).1],
            (hb' j trivial).2.le.trans (hab.2.1 j trivial).2⟩,
         fun j ↦ by linarith [(ha' j trivial).2, (hb' j trivial).1, hhi_le j, (hδ_bound j).1]⟩
      have hU_pos : 0 < (simplexMeasure d) U := by
        rw [Measure.restrict_apply ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).prod
            (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)), inter_eq_left.2 hU_sub,
          Measure.volume_eq_prod, Measure.prod_prod]
        refine ENNReal.mul_pos (volume_pi_Ioo_pos fun j ↦ ?_).ne'
          (volume_pi_Ioo_pos fun _ ↦ by linarith).ne'
        dsimp [lo_a, hi_a]; split_ifs with haj
        · simpa using hδ_pos
        · exact max_lt (lt_of_le_of_ne (hab.1 j trivial).1 (Ne.symm haj)) (by linarith)
      have hnot_empty : (U ∩ {z | |localDiscrepancy pts weights z.1 z.2| ≤ M_ess}).Nonempty := by
        by_contra! hempty
        have hae : ∀ᵐ z ∂simplexMeasure d, |localDiscrepancy pts weights z.1 z.2| ≤ M_ess := by
          simpa [M_ess, eLpNorm_exponent_top
            (memLp_localDiscrepancy pts weights ⊤).aestronglyMeasurable]
            using ae_abs_le_eLpNorm_top_toReal (memLp_localDiscrepancy pts weights ⊤)
        exact hU_pos.ne' (measure_mono_null (fun z hz ↦ lt_of_not_ge fun hle ↦
          notMem_empty z (hempty ▸ ⟨hz, hle⟩)) (by simpa [ae_iff] using hae))
      obtain ⟨⟨a', b'⟩, ⟨ha', hb'⟩, hleM⟩ := hnot_empty
      have hbox_eq : ∀ k : Fin N, pts k ∈ halfOpenBox a' b' ↔ pts k ∈ halfOpenBox a b := fun k ↦
        forall_congr' fun j ↦ by
          have hja := ha' j trivial; have hjb := hb' j trivial; constructor
          · rintro ⟨_, h2⟩; refine ⟨?_, lt_trans h2 hjb.2⟩
            dsimp [lo_a, hi_a] at hja; split_ifs at hja with haj
            · rw [haj]; exact (hpts k j).1.le
            · by_contra! hlt_a
              have := lt_of_lt_of_le (hδ_bound j).2.1 (hminPos_le _ k); simp [hlt_a] at this
              linarith [hja.1, le_max_right (0 : ℝ) (a j - δ)]
          · rintro ⟨_, h2⟩; refine ⟨?_, ?_⟩
            · dsimp [lo_a, hi_a] at hja; split_ifs at hja with haj
              · have := lt_of_lt_of_le (hδ_bound j).2.2.2 (hminPos_le _ k); linarith [hja.2]
              · linarith [hja.2]
            · have := lt_of_lt_of_le (hδ_bound j).2.2.1 (hminPos_le _ k); simp [h2] at this
              linarith [hjb.1]
      have hδlt : δ < δ₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₁_pos)
      have hdist : dist (a', b') (a, b) < δ₁ := by
        rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hδ₁_pos, dist_pi_lt_iff hδ₁_pos]
        exact ⟨fun j ↦ by rw [Real.dist_eq, abs_lt]; exact
            ⟨by linarith [(ha' j trivial).1, hlo_ge j], by linarith [(ha' j trivial).2, hhi_le j]⟩,
          fun j ↦ by rw [Real.dist_eq, abs_lt]; exact
            ⟨by linarith [(hb' j trivial).1], by linarith [(hb' j trivial).2]⟩⟩
      have hdiff : |localDiscrepancy pts weights a b - localDiscrepancy pts weights a' b'| < ε := by
        have hsum_eq : (∑ k : Fin N, weights k *
            (halfOpenBox a' b').indicator (fun _ ↦ (1 : ℝ)) (pts k)) =
            ∑ k : Fin N, weights k * (halfOpenBox a b).indicator (fun _ ↦ (1 : ℝ)) (pts k) :=
          Finset.sum_congr rfl fun k _ ↦ by
            by_cases hk : pts k ∈ halfOpenBox a b <;> simp [hk, hbox_eq k]
        rw [localDiscrepancy_def, localDiscrepancy_def, hsum_eq]
        convert (by simpa [Real.dist_eq] using hδ₁ hdist :
          |∏ j : Fin d, (b' j - a' j) - ∏ j : Fin d, (b j - a j)| < ε) using 2; ring
      change |localDiscrepancy pts weights a' b'| ≤ M_ess at hleM
      linarith [abs_sub_abs_le_abs_sub (localDiscrepancy pts weights a b)
        (localDiscrepancy pts weights a' b')]

/-! ### Properties of $T_d$ and the representation space $F_{d,q}$ (Remarks 1–2) -/

/-- Boundary vanishing of $T_d c$: $(T_d c)(\boldsymbol{x}) = 0$ whenever some coordinate
satisfies $x_j \le 0$ or $x_j \ge 1$ (Remark 1, `tractvscurse_v7.tex`, Section 3). -/
theorem boxRepOperator_eq_zero_of_notMem_Ioo {d : ℕ}
    (c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ) {x : Fin d → ℝ} (hx : ∃ j, x j ≤ 0 ∨ 1 ≤ x j) :
    boxRepOperator d c x = 0 := by
  rw [boxRepOperator_def]; obtain ⟨j, hj | hj⟩ := hx
  · have hm : MeasurableSet {z : (Fin d → ℝ) × (Fin d → ℝ) | z.1 j = 0} :=
      measurableSet_eq_fun (f := fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ z.1 j)
        ((measurable_pi_apply j).comp measurable_fst) measurable_const
    have hnull : (simplexMeasure d) {z | z.1 j = 0} = 0 := by
      rw [Measure.restrict_apply hm]; refine measure_mono_null inter_subset_left ?_
      rw [show {z : (Fin d → ℝ) × (Fin d → ℝ) | z.1 j = 0} =
          Prod.fst ⁻¹' {a : Fin d → ℝ | a j = 0} from rfl, Measure.volume_eq_prod,
        ← Measure.map_apply measurable_fst (measurableSet_eq_fun
          (f := fun a : Fin d → ℝ ↦ a j) (measurable_pi_apply j) measurable_const),
        Measure.map_fst_prod, MeasureTheory.volume_pi]
      simp [Measure.pi_hyperplane (fun _ ↦ (volume : Measure ℝ)) j 0]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_simplexDomain d),
      show ∀ᵐ z ∂simplexMeasure d, z.1 j ≠ 0 by rw [ae_iff]; simpa using hnull] with z hz hzj
    simp [show x ∉ halfOpenBox z.1 z.2 from fun hmem ↦ by
      have := lt_of_le_of_ne (hz.1 j trivial).1 (Ne.symm hzj); linarith [(hmem j).1]]
  · refine setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    simp [show x ∉ halfOpenBox z.1 z.2 from
      fun hmem ↦ by linarith [(hz.2.1 j trivial).2, (hmem j).2]]

private lemma integrable_boxKernel_prod {d : ℕ} {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hc : IntegrableOn c (simplexDomain d) volume) :
    Integrable (fun p : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) ↦
        c p.1 * (halfOpenBox p.1.1 p.1.2).indicator (fun _ ↦ (1 : ℝ)) p.2)
      ((simplexMeasure d).prod (volume.restrict (QMC.unitCube d))) := by
  let μQ := (volume : Measure (Fin d → ℝ)).restrict (QMC.unitCube d)
  have : IsFiniteMeasure μQ := ⟨by simp [μQ, QMC.volume_unitCube]⟩
  have hc_prod := hc.comp_fst μQ
  refine hc_prod.norm.mono'
    (hc_prod.aestronglyMeasurable.mul (measurable_boxIncidence d).aestronglyMeasurable) ?_
  filter_upwards with p; rw [Real.norm_eq_abs, abs_mul]
  by_cases hp : p.2 ∈ halfOpenBox p.1.1 p.1.2 <;> simp [hp]

private lemma integrable_mul_boxIndicator {d : ℕ} {g : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hg : Integrable g (simplexMeasure d)) (x : Fin d → ℝ) :
    Integrable (fun z ↦ g z * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x)
      (simplexMeasure d) := by
  refine hg.norm.mono'
    (hg.aestronglyMeasurable.mul (measurable_boxIndicator_left x).aestronglyMeasurable) ?_
  filter_upwards with z; rw [Real.norm_eq_abs, abs_mul]
  by_cases hmem : x ∈ halfOpenBox z.1 z.2 <;> simp [hmem]

/-- Integrability of $T_d c$ on $[0,1]^d$ for $c \in L_q(\mathbb{D}_d)$, $q \ge 1$. -/
theorem integrable_boxRepOperator {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hc : MemLp c q (volume.restrict (simplexDomain d))) :
    IntegrableOn (boxRepOperator d c) (QMC.unitCube d) volume :=
  (integrable_boxKernel_prod (hc.integrable hq)).integral_prod_right

/-- $T_d$ maps $L_q(\mathbb{D}_d)$ into $L_q([0,1]^d)$ for $q \in [1, \infty]$
(Remark 1, `tractvscurse_v7.tex`, Section 3). -/
theorem memLp_boxRepOperator {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hc : MemLp c q (volume.restrict (simplexDomain d))) :
    MemLp (boxRepOperator d c) q (volume.restrict (QMC.unitCube d)) := by
  let μD := simplexMeasure d
  have haes : AEStronglyMeasurable (boxRepOperator d c) (volume.restrict (QMC.unitCube d)) :=
    (integrable_boxRepOperator hq hc).aestronglyMeasurable
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · set M := (eLpNorm c ⊤ μD).toReal; have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    refine (memLp_top_of_ae_abs_le haes hM0 (.of_forall fun x ↦ ?_)).1; rw [boxRepOperator_def]
    calc |∫ z in simplexDomain d, c z * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x|
        ≤ ∫ z in simplexDomain d, |c z * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in simplexDomain d, M := by
          refine integral_mono_ae (integrable_mul_boxIndicator (hc.integrable le_top) x).norm
            (integrable_const M) ?_
          filter_upwards [ae_abs_le_eLpNorm_top_toReal hc] with z hz; rw [abs_mul]
          by_cases hx : x ∈ halfOpenBox z.1 z.2 <;> [simpa [hx] using hz; simpa [hx] using hM0]
      _ = M * μD.real univ := by simp [μD, Measure.real, mul_comm]
      _ ≤ M := (mul_le_mul_of_nonneg_left
          (volume_restrict_simplexDomain_univ_le_one d) hM0).trans_eq (mul_one M)
  · have hq_real : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq
    have hq_pos : 0 < q.toReal := by linarith
    have hvol_pos : 0 < μD univ := by
      rw [Measure.restrict_apply_univ]; exact volume_simplexDomain_pos d
    have hvol_top : μD univ ≠ ⊤ := measure_ne_top μD univ
    have hvol_rpos : 0 < μD.real univ := ENNReal.toReal_pos hvol_pos.ne' hvol_top
    have : IsProbabilityMeasure ((μD univ)⁻¹ • μD) :=
      ⟨by simp [ENNReal.inv_mul_cancel hvol_pos.ne' hvol_top]⟩
    have hc_rpow : Integrable (fun z ↦ |c z| ^ q.toReal) μD := by
      simpa [Real.norm_eq_abs] using hc.integrable_norm_rpow (zero_lt_one.trans_le hq).ne' hq_top
    refine memLp_of_integral_abs_rpow_le hq hq_top haes
      ((integrable_boxKernel_prod hc_rpow).integral_prod_right.mono'
        (haes.norm.aemeasurable.pow_const q.toReal).aestronglyMeasurable ?_)
    filter_upwards with x; rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    let g := fun z ↦ |c z| * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x
    have hg0 (z) : 0 ≤ g z := by dsimp [g]; by_cases hx : x ∈ halfOpenBox z.1 z.2 <;> simp [hx]
    have hgr (z) : (g z) ^ q.toReal =
        |c z| ^ q.toReal * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x := by
      dsimp [g]; by_cases hx : x ∈ halfOpenBox z.1 z.2 <;> simp [hx, Real.zero_rpow hq_pos.ne']
    have hjensen := (convexOn_rpow hq_real).map_integral_le
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq_pos.le) isClosed_Ici (.of_forall hg0)
      (((integrable_mul_boxIndicator (hc.integrable hq).norm x).congr
        (.of_forall fun z ↦ by simp [g])).smul_measure (ENNReal.inv_ne_top.2 hvol_pos.ne'))
      (((integrable_mul_boxIndicator hc_rpow x).congr
        (.of_forall fun z ↦ (hgr z).symm)).smul_measure (ENNReal.inv_ne_top.2 hvol_pos.ne'))
    simp only [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hjensen
    change ((μD.real univ)⁻¹ * ∫ z, g z ∂μD) ^ q.toReal ≤
      (μD.real univ)⁻¹ * ∫ z, (g z) ^ q.toReal ∂μD at hjensen
    rw [Real.mul_rpow (inv_nonneg.2 hvol_rpos.le) (integral_nonneg hg0),
      Real.inv_rpow hvol_rpos.le,
      ← mul_le_mul_iff_of_pos_left (Real.rpow_pos_of_pos hvol_rpos q.toReal), ← mul_assoc,
      ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hvol_rpos q.toReal).ne',
      one_mul] at hjensen
    have hpow_simp : (μD.real univ) ^ q.toReal * (μD.real univ)⁻¹ =
        (μD.real univ) ^ (q.toReal - 1) := by
      rw [Real.rpow_sub hvol_rpos, Real.rpow_one, div_eq_mul_inv]
    calc |boxRepOperator d c x| ^ q.toReal
        ≤ (∫ z, g z ∂μD) ^ q.toReal := Real.rpow_le_rpow (abs_nonneg _) (by
          rw [boxRepOperator_def]; exact abs_integral_le_integral_abs.trans_eq
            (setIntegral_congr_fun (measurableSet_simplexDomain d) fun z _ ↦ by
              dsimp [g]; rw [abs_mul]; by_cases hx : x ∈ halfOpenBox z.1 z.2 <;> simp [hx]))
          hq_pos.le
      _ ≤ (μD.real univ) ^ (q.toReal - 1) * ∫ z, (g z) ^ q.toReal ∂μD := by
          rwa [hpow_simp] at hjensen
      _ ≤ 1 * ∫ z, (g z) ^ q.toReal ∂μD := mul_le_mul_of_nonneg_right
          (Real.rpow_le_one hvol_rpos.le (volume_restrict_simplexDomain_univ_le_one d)
            (sub_nonneg.2 hq_real)) (integral_nonneg fun z ↦ Real.rpow_nonneg (hg0 z) _)
      _ = ∫ z in simplexDomain d,
            |c z| ^ q.toReal * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x := by
          dsimp [μD]; simp_rw [one_mul, hgr]

private lemma bddBelow_boxNorm_set (d : ℕ) (q : ℝ≥0∞) (f : (Fin d → ℝ) → ℝ) :
    BddBelow {r : ℝ | ∃ c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ, MemLp c q (simplexMeasure d) ∧
      EqOn f (boxRepOperator d c) (QMC.unitCube d) ∧ r = (eLpNorm c q (simplexMeasure d)).toReal} :=
  ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg⟩

private lemma nonempty_boxNorm_set {d : ℕ} {q : ℝ≥0∞} {f : (Fin d → ℝ) → ℝ}
    (hf : InBoxSpace d q f) :
    {r : ℝ | ∃ c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ, MemLp c q (simplexMeasure d) ∧
      EqOn f (boxRepOperator d c) (QMC.unitCube d) ∧
        r = (eLpNorm c q (simplexMeasure d)).toReal}.Nonempty := by
  obtain ⟨c, hc, heq⟩ := hf; exact ⟨_, c, hc, heq, rfl⟩

/-- Non-negativity of the box norm $\|f\|_{F_{d,q},\mathrm{box}} \ge 0$. -/
theorem boxNorm_nonneg {d : ℕ} {q : ℝ≥0∞} (f : (Fin d → ℝ) → ℝ) : 0 ≤ boxNorm d q f := by
  rw [boxNorm_def]; exact Real.sInf_nonneg fun r ⟨_, _, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg

/-- Bound $\|T_d c\|_{F_{d,q},\mathrm{box}} \le \|c\|_{L_q(\mathbb{D}_d)}$. -/
theorem boxNorm_boxRepOperator_le {d : ℕ} {q : ℝ≥0∞} {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hc : MemLp c q (volume.restrict (simplexDomain d))) : boxNorm d q (boxRepOperator d c) ≤
      (eLpNorm c q (volume.restrict (simplexDomain d))).toReal := by
  rw [boxNorm_def]; exact csInf_le (bddBelow_boxNorm_set d q _) ⟨c, hc, eqOn_refl _ _, rfl⟩

private lemma setIntegral_abs_le_eLpNorm_toReal {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hc : MemLp c q (simplexMeasure d)) :
    ∫ z in simplexDomain d, |c z| ≤ (eLpNorm c q (simplexMeasure d)).toReal := by
  rw [← eLpNorm_one_toReal_eq_integral_abs hc.aestronglyMeasurable]
  have hvol_le : (simplexMeasure d) univ ≤ 1 := by
    rw [Measure.restrict_apply_univ]; exact volume_simplexDomain_le_one d
  have hexp_nonneg : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal := by
    simp only [ENNReal.toReal_one, div_one, sub_nonneg]; rcases eq_or_ne q ⊤ with rfl | hq_top
    · simp
    · rw [div_le_one (ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top)]
      simpa using ENNReal.toReal_mono hq_top hq
  exact ENNReal.toReal_mono hc.eLpNorm_ne_top
    ((eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hc.aestronglyMeasurable).trans
      (mul_le_of_le_one_right bot_le (ENNReal.rpow_le_one hvol_le hexp_nonneg)))

/-- Definiteness of the box norm on $[0,1]^d$: $\|f\|_{F_{d,q},\mathrm{box}} = 0$ if and only
if $f = 0$ everywhere on $[0,1]^d$. -/
theorem boxNorm_eq_zero_iff {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : (Fin d → ℝ) → ℝ} (hf : InBoxSpace d q f) :
    boxNorm d q f = 0 ↔ EqOn f 0 (QMC.unitCube d) := by
  constructor
  · intro hzero x hx
    have hpt : |f x| ≤ boxNorm d q f := by
      rw [boxNorm_def]; refine le_csInf (nonempty_boxNorm_set hf) ?_
      rintro r ⟨c, hc, heq, rfl⟩; rw [heq hx, boxRepOperator_def]
      calc |∫ z in simplexDomain d, c z * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x|
          ≤ ∫ z in simplexDomain d, |c z * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z in simplexDomain d, |c z| := integral_mono_ae
            (integrable_mul_boxIndicator (hc.integrable hq) x).norm (hc.integrable hq).norm
            (.of_forall fun z ↦ by
              dsimp only; rw [abs_mul]; by_cases h : x ∈ halfOpenBox z.1 z.2 <;> simp [h])
        _ ≤ (eLpNorm c q (simplexMeasure d)).toReal := setIntegral_abs_le_eLpNorm_toReal hq hc
    rw [hzero] at hpt; exact abs_nonpos_iff.1 hpt
  · intro heq0; refine le_antisymm ?_ (boxNorm_nonneg f); rw [boxNorm_def]
    exact csInf_le (bddBelow_boxNorm_set d q f)
      ⟨0, MemLp.zero, fun x hx ↦ by rw [heq0 hx]; simp [boxRepOperator_def], by simp⟩

/-- Subadditivity (triangle inequality) of the box norm on $F_{d,q}$. -/
theorem boxNorm_add_le {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f g : (Fin d → ℝ) → ℝ} (hf : InBoxSpace d q f) (hg : InBoxSpace d q g) :
    boxNorm d q (f + g) ≤ boxNorm d q f + boxNorm d q g := by
  have h1 : boxNorm d q (f + g) - boxNorm d q g ≤ boxNorm d q f := by
    rw [boxNorm_def (f := f)]; refine le_csInf (nonempty_boxNorm_set hf) ?_
    rintro r₁ ⟨c₁, hc₁, heq₁, rfl⟩; rw [sub_le_comm, boxNorm_def (f := g)]
    refine le_csInf (nonempty_boxNorm_set hg) ?_
    rintro r₂ ⟨c₂, hc₂, heq₂, rfl⟩; rw [sub_le_iff_le_add', boxNorm_def]
    have heq_add : EqOn (f + g) (boxRepOperator d (c₁ + c₂)) (QMC.unitCube d) := fun x hx ↦ by
      simp only [Pi.add_apply, heq₁ hx, heq₂ hx, boxRepOperator_def, add_mul]
      exact (integral_add (integrable_mul_boxIndicator (hc₁.integrable hq) x)
        (integrable_mul_boxIndicator (hc₂.integrable hq) x)).symm
    refine (csInf_le (bddBelow_boxNorm_set d q (f + g))
      ⟨c₁ + c₂, hc₁.add hc₂, heq_add, rfl⟩).trans ?_
    rw [← ENNReal.toReal_add hc₁.eLpNorm_ne_top hc₂.eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hc₁.eLpNorm_ne_top, hc₂.eLpNorm_ne_top⟩)
      (eLpNorm_add_le hq)
  linarith

/-- Absolute homogeneity of the box norm on $F_{d,q}$:
$\|r f\|_{F_{d,q},\mathrm{box}} = |r| \|f\|_{F_{d,q},\mathrm{box}}$. -/
theorem boxNorm_smul {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (r : ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : InBoxSpace d q f) : boxNorm d q (r • f) = |r| * boxNorm d q f := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [zero_smul, abs_zero, zero_mul, (boxNorm_eq_zero_iff hq
      ⟨0, MemLp.zero, fun x _ ↦ by simp [boxRepOperator_def]⟩).2 fun _ _ ↦ rfl]
  · have hsmul_op : ∀ (a : ℝ) (c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ),
        boxRepOperator d (a • c) = a • boxRepOperator d c :=
      fun a c ↦ by ext x; simp [boxRepOperator_def, mul_assoc, integral_const_mul]
    have hbound : ∀ (a : ℝ) {g : (Fin d → ℝ) → ℝ}, a ≠ 0 → InBoxSpace d q g →
        boxNorm d q (a • g) ≤ |a| * boxNorm d q g := fun a g ha0 hg ↦ by
      rw [mul_comm, ← div_le_iff₀ (abs_pos.2 ha0), boxNorm_def]
      refine le_csInf (nonempty_boxNorm_set hg) ?_
      rintro s ⟨c, hc, heq, rfl⟩; rw [div_le_iff₀ (abs_pos.2 ha0)]
      change boxNorm d q (a • g) ≤ _; rw [boxNorm_def]
      refine (csInf_le (bddBelow_boxNorm_set d q (a • g))
        ⟨a • c, hc.const_smul a, fun x hx ↦ by simp [hsmul_op, heq hx], rfl⟩).trans_eq ?_
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
        ENNReal.toReal_ofReal (abs_nonneg a), mul_comm]
    obtain ⟨c, hc, heq⟩ := hf
    have hrf : InBoxSpace d q (r • f) :=
      ⟨r • c, hc.const_smul r, fun x hx ↦ by simp [hsmul_op, heq hx]⟩
    refine le_antisymm (hbound r hr0 ⟨c, hc, heq⟩) ?_
    have h1 := hbound r⁻¹ (inv_ne_zero hr0) hrf
    rw [show r⁻¹ • (r • f) = f by ext x; simp [hr0], abs_inv] at h1
    exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg r)).trans_eq (by field_simp [abs_ne_zero.2 hr0])

private noncomputable def equivUnitSimplex2D : ℝ × ℝ ≃ᵐ (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  ((MeasurableEquiv.funUnique (Fin 1) (ℝ × ℝ)).symm).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin 1))

private lemma measurePreserving_equivUnitSimplex2D :
    MeasurePreserving equivUnitSimplex2D ((volume : Measure (ℝ × ℝ)).restrict unitSimplex2D)
      (simplexMeasure 1) := by
  have hmp : MeasurePreserving equivUnitSimplex2D volume volume :=
    (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin 1)).comp
      (volume_preserving_funUnique (Fin 1) (ℝ × ℝ)).symm
  have hpre : equivUnitSimplex2D ⁻¹' (simplexDomain 1) = unitSimplex2D := by
    ext w; dsimp [equivUnitSimplex2D, MeasurableEquiv.arrowProdEquivProdArrow,
      Equiv.arrowProdEquivProdArrow]
    simp only [mem_preimage, mem_simplexDomain, QMC.unitCube_def, mem_pi, mem_univ,
      forall_true_left, mem_Icc, Fin.forall_fin_one, unitSimplex2D, mem_ofPred_eq]
    exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h2⟩, h12⟩ ↦ ⟨h1, h12, h2⟩,
      fun ⟨h1, h12, h2⟩ ↦ ⟨⟨h1, h12.trans h2⟩, ⟨h1.trans h12, h2⟩, h12⟩⟩
  have hres := hmp.restrict_preimage (measurableSet_simplexDomain 1); rwa [hpre] at hres

private lemma le_prod_sInf {d : ℕ} {B : ℝ} (S : Fin d → Set ℝ) (hS_ne : ∀ j, (S j).Nonempty)
    (hS_nonneg : ∀ j, ∀ r ∈ S j, 0 ≤ r)
    (hbound : ∀ rs : Fin d → ℝ, (∀ j, rs j ∈ S j) → B ≤ ∏ j, rs j) : B ≤ ∏ j, sInf (S j) := by
  have hind : ∀ (s : Finset (Fin d)) (rs : Fin d → ℝ), (∀ j ∉ s, rs j ∈ S j) →
      B ≤ (∏ j ∈ s, sInf (S j)) * (∏ j ∈ Finset.univ \ s, rs j) := by
    intro s; induction s using Finset.induction_on with
    | empty => intro rs hrs; simpa using hbound rs fun j ↦ hrs j (Finset.notMem_empty j)
    | insert i s hi ih =>
      intro rs hrs
      let C := (∏ j ∈ s, sInf (S j)) * (∏ j ∈ Finset.univ \ insert i s, rs j)
      have hC0 : 0 ≤ C := mul_nonneg (Finset.prod_nonneg fun j _ ↦ Real.sInf_nonneg (hS_nonneg j))
        (Finset.prod_nonneg fun j hj ↦ hS_nonneg j (rs j) (hrs j (Finset.mem_sdiff.1 hj).2))
      have hsplit : ∀ r : ℝ,
          (∏ j ∈ s, sInf (S j)) * (∏ j ∈ Finset.univ \ s, Function.update rs i r j) = C * r :=
        fun r ↦ by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩),
            Function.update_self, show (Finset.univ \ s).erase i = Finset.univ \ insert i s by
              ext j; simp, Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (fun h ↦
              (Finset.mem_sdiff.1 hj).2 (h ▸ Finset.mem_insert_self i s)) r rs]
          dsimp [C]; ring
      rw [Finset.prod_insert hi,
        show sInf (S i) * (∏ j ∈ s, sInf (S j)) * (∏ j ∈ Finset.univ \ insert i s, rs j) =
          C * sInf (S i) by dsimp [C]; ring]
      have hstep : ∀ r ∈ S i, B ≤ C * r := fun r hr ↦ by
        rw [← hsplit r]; refine ih (Function.update rs i r) fun j hj ↦ ?_
        by_cases hji : j = i
        · subst hji; simpa using hr
        · rw [Function.update_of_ne hji]
          exact hrs j fun h ↦ hj ((Finset.mem_insert.1 h).resolve_left hji)
      rcases eq_or_lt_of_le hC0 with hC | hC_pos
      · obtain ⟨r₀, hr₀⟩ := hS_ne i; simpa [← hC] using hstep r₀ hr₀
      · rw [← div_le_iff₀' hC_pos]; refine le_csInf (hS_ne i) fun r hr ↦ ?_
        rw [div_le_iff₀' hC_pos]; exact hstep r hr
  choose rs₀ hrs₀ using hS_ne
  simpa using hind Finset.univ rs₀ fun j hj ↦ absurd (Finset.mem_univ j) hj

/-- Submultiplicativity of the box norm on rank-one tensor products
$\|f_1 \otimes \cdots \otimes f_d\|_{F_{d,q},\mathrm{box}} \le
\prod_{j=1}^d \|f_j\|_{F_{1,q},\mathrm{box}}$
(Remark 2, `tractvscurse_v7.tex`, Section 3). -/
theorem boxNorm_tensorProd_le {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (fs : Fin d → ℝ → ℝ)
    (hfs : ∀ j, InBoxSpace 1 q (fun u : Fin 1 → ℝ ↦ fs j (u 0))) :
    boxNorm d q (fun x : Fin d → ℝ ↦ ∏ j, fs j (x j)) ≤
      ∏ j, boxNorm 1 q (fun u : Fin 1 → ℝ ↦ fs j (u 0)) := by
  let μD := simplexMeasure d; let μ₁ := simplexMeasure 1
  let μ2 := (volume : Measure (ℝ × ℝ)).restrict unitSimplex2D
  refine le_prod_sInf (fun j ↦ {r : ℝ | ∃ c₁ : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ, MemLp c₁ q μ₁ ∧
      EqOn (fun u ↦ fs j (u 0)) (boxRepOperator 1 c₁) (QMC.unitCube 1) ∧
        r = (eLpNorm c₁ q μ₁).toReal}) (fun j ↦ nonempty_boxNorm_set (hfs j))
    (fun _ _ ⟨_, _, _, hr⟩ ↦ hr ▸ ENNReal.toReal_nonneg) fun rs hrs ↦ ?_
  choose cs hcs heqs hreqs using hrs
  let c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ :=
    fun z ↦ ∏ j : Fin d, cs j (equivUnitSimplex2D (z.1 j, z.2 j))
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)
  have hmp_e : MeasurePreserving e (Measure.pi fun _ : Fin d ↦ μ2) μD := by
    have hres := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)).restrict_preimage
      (measurableSet_simplexDomain d)
    rwa [arrowProd_preimage_simplexDomain, MeasureTheory.volume_pi, Measure.restrict_pi_pi] at hres
  have hcs2_aes : ∀ j : Fin d, AEStronglyMeasurable (cs j ∘ equivUnitSimplex2D) μ2 := fun j ↦
    (hcs j).aestronglyMeasurable.comp_quasiMeasurePreserving
      measurePreserving_equivUnitSimplex2D.quasiMeasurePreserving
  have hc_aes : AEStronglyMeasurable c μD :=
    (Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ ↦
      (hcs2_aes j).comp_quasiMeasurePreserving
        ⟨(measurable_pi_apply j).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
          rw [Measure.map_apply (measurable_pi_apply j) hs]
          exact Measure.pi_eval_preimage_null (fun _ : Fin d ↦ μ2) h0⟩).comp_quasiMeasurePreserving
      hmp_e.symm.quasiMeasurePreserving
  have heq_box : EqOn (fun x ↦ ∏ j, fs j (x j)) (boxRepOperator d c) (QMC.unitCube d) := by
    intro x hx; rw [boxRepOperator_def]
    simp_rw [show ∀ z : (Fin d → ℝ) × (Fin d → ℝ),
        c z * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x =
          ∏ j : Fin d, (cs j (equivUnitSimplex2D (z.1 j, z.2 j)) *
            (Ico (z.1 j) (z.2 j)).indicator (fun _ ↦ (1 : ℝ)) (x j)) from
      fun z ↦ by rw [indicator_halfOpenBox_eq_prod, ← Finset.prod_mul_distrib]]
    rw [setIntegral_simplexDomain_prod (fun j (w : ℝ × ℝ) ↦ cs j (equivUnitSimplex2D w) *
        (Ico w.1 w.2).indicator (fun _ ↦ (1 : ℝ)) (x j))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_; have hj := heqs j (fun _ _ ↦ hx j trivial)
    dsimp only at hj; rw [hj, boxRepOperator_def, setIntegral_simplexDomain_one]
    simp only [indicator_halfOpenBox_eq_prod, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton]; rfl
  have hc_memLp_and_norm :
      MemLp c q μD ∧ (eLpNorm c q μD).toReal ≤ ∏ j, (eLpNorm (cs j) q μ₁).toReal := by
    rcases eq_or_ne q ⊤ with rfl | hq_top
    · have hcs2_norm : ∀ j, eLpNorm (cs j ∘ equivUnitSimplex2D) ⊤ μ2 = eLpNorm (cs j) ⊤ μ₁ :=
        fun j ↦ by
          dsimp only [μ₁]; have hmap := measurePreserving_equivUnitSimplex2D.map_eq
          rw [← hmap, eLpNorm_map_measure (hmap.symm ▸ (hcs j).aestronglyMeasurable)
            equivUnitSimplex2D.measurable.aemeasurable]
      refine memLp_top_of_ae_abs_le hc_aes (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) ?_
      have hall : ∀ᵐ w ∂Measure.pi (fun _ : Fin d ↦ μ2), ∀ j : Fin d,
          |(cs j ∘ equivUnitSimplex2D) (w j)| ≤ (eLpNorm (cs j) ⊤ μ₁).toReal :=
        ae_all_iff.2 fun j ↦ by
          rw [ae_iff]
          exact Measure.pi_eval_preimage_null (fun _ : Fin d ↦ μ2) (by
            have h2 : MemLp (cs j ∘ equivUnitSimplex2D) ⊤ μ2 := by
              rw [memLp_iff, hcs2_norm j]; exact (hcs j).eLpNorm_lt_top
            rw [← ae_iff]; simpa [hcs2_norm j] using ae_abs_le_eLpNorm_top_toReal h2)
      filter_upwards [hmp_e.symm.quasiMeasurePreserving.ae hall] with z hz
      change |∏ j : Fin d, (cs j ∘ equivUnitSimplex2D) ((e.symm z) j)| ≤ _; rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ hz j)
    · have hq_ne : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
      have hpow_eq : ∀ z, |c z| ^ q.toReal =
          ∏ j : Fin d, |cs j (equivUnitSimplex2D (z.1 j, z.2 j))| ^ q.toReal := fun z ↦ by
        dsimp [c]; rw [Finset.abs_prod, Real.finsetProd_rpow _ _ (fun _ _ ↦ abs_nonneg _)]
      have hint_c_rpow : Integrable (fun z ↦ |c z| ^ q.toReal) μD := by
        rw [← hmp_e.integrable_comp_emb e.measurableEmbedding]
        refine (Integrable.fintype_prod (f := fun j w ↦
            |(cs j ∘ equivUnitSimplex2D) w| ^ q.toReal) fun j ↦ ?_).congr
          (.of_forall fun w ↦ (hpow_eq (e w)).symm)
        change Integrable ((fun u ↦ |cs j u| ^ q.toReal) ∘ equivUnitSimplex2D)
          (volume.restrict unitSimplex2D)
        rw [measurePreserving_equivUnitSimplex2D.integrable_comp_emb
          equivUnitSimplex2D.measurableEmbedding]
        simpa [Real.norm_eq_abs] using (hcs j).integrable_norm_rpow hq_ne hq_top
      refine ⟨memLp_of_integral_abs_rpow_le hq hq_top hc_aes hint_c_rpow, le_of_eq ?_⟩
      rw [eLpNorm_toReal_eq_rpow hq hq_top hc_aes, show ∫ z in simplexDomain d, |c z| ^ q.toReal =
          ∏ j : Fin d, ∫ u in simplexDomain 1, |cs j u| ^ q.toReal by
        simp_rw [hpow_eq, setIntegral_simplexDomain_prod
          (fun j (w : ℝ × ℝ) ↦ |cs j (equivUnitSimplex2D w)| ^ q.toReal)]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [setIntegral_simplexDomain_one]; rfl,
        ← Real.finsetProd_rpow _ _ fun j _ ↦ setIntegral_nonneg (measurableSet_simplexDomain 1)
          fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
      exact Finset.prod_congr rfl fun j _ ↦
        (eLpNorm_toReal_eq_rpow hq hq_top (hcs j).aestronglyMeasurable).symm
  rw [boxNorm_def]
  exact (csInf_le (bddBelow_boxNorm_set d q _) ⟨c, hc_memLp_and_norm.1, heq_box, rfl⟩).trans
    (hc_memLp_and_norm.2.trans_eq (Finset.prod_congr rfl fun j _ ↦ (hreqs j).symm))

/-! ### Fubini error identity and Theorem 2 (`thm:main`) -/

private lemma unitCubeIntegral_boxRepOperator_eq {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hc : MemLp c q (simplexMeasure d)) :
    unitCubeIntegral d (boxRepOperator d c) =
      ∫ z in simplexDomain d, c z * ∏ j : Fin d, (z.2 j - z.1 j) := by
  rw [unitCubeIntegral_def, show (∫ x in QMC.unitCube d, boxRepOperator d c x) =
      ∫ y in QMC.unitCube d,
        ∫ x in simplexDomain d, c x * (halfOpenBox x.1 x.2).indicator (fun _ ↦ (1 : ℝ)) y from
      setIntegral_congr_fun (QMC.measurableSet_unitCube d) fun y _ ↦ boxRepOperator_def d c y,
    ← integral_integral_swap (f := fun z x ↦
      c z * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x)
      (integrable_boxKernel_prod (hc.integrable hq))]
  refine setIntegral_congr_fun (measurableSet_simplexDomain d) fun z hz ↦ ?_
  rw [integral_const_mul]; congr 1
  have hsub : halfOpenBox z.1 z.2 ⊆ QMC.unitCube d := fun x hx j _ ↦
    ⟨le_trans (hz.1 j (mem_univ j)).1 (hx j).1, le_trans (hx j).2.le (hz.2.1 j (mem_univ j)).2⟩
  rw [setIntegral_indicator (measurableSet_halfOpenBox z.1 z.2), inter_eq_right.2 hsub,
    setIntegral_const, Measure.real, smul_eq_mul, mul_one,
    show halfOpenBox z.1 z.2 = Set.pi Set.univ fun j ↦ Ico (z.1 j) (z.2 j) by
      ext x; simp [mem_halfOpenBox], volume_pi_pi]
  simp only [Real.volume_Ico, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦ ENNReal.toReal_ofReal (sub_nonneg.2 (hz.2.2 j))

private lemma integrationError_eq_of_eqOn {d N : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {pts : Fin N → Fin d → ℝ} (hpts : ∀ k, pts k ∈ halfOpenUnitCube d) (weights : Fin N → ℝ)
    {f : (Fin d → ℝ) → ℝ} {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hc : MemLp c q (simplexMeasure d)) (heq : EqOn f (boxRepOperator d c) (QMC.unitCube d)) :
    integrationError pts weights f =
      - ∫ z in simplexDomain d, c z * localDiscrepancy pts weights z.1 z.2 := by
  let μD := simplexMeasure d
  have herr_eq : integrationError pts weights f =
      integrationError pts weights (boxRepOperator d c) := by
    rw [integrationError_def, integrationError_def, unitCubeIntegral_def, unitCubeIntegral_def,
      quadratureRule_def, quadratureRule_def,
      setIntegral_congr_fun (QMC.measurableSet_unitCube d) heq,
      Finset.sum_congr rfl fun k _ ↦ by rw [heq (halfOpenUnitCube_subset_unitCube d (hpts k))]]
  rw [herr_eq, integrationError_def, unitCubeIntegral_boxRepOperator_eq hq hc, quadratureRule_def]
  have hterm_int : ∀ k : Fin N, Integrable (fun z ↦
      weights k * (c z * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) (pts k))) μD :=
    fun k ↦ (integrable_mul_boxIndicator (hc.integrable hq) (pts k)).const_mul _
  have hprod_int : Integrable (fun z ↦ c z * ∏ j : Fin d, (z.2 j - z.1 j)) μD := by
    refine (hc.integrable hq).norm.mono'
      (hc.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    filter_upwards [ae_restrict_mem (measurableSet_simplexDomain d)] with z hz
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ sub_nonneg.2 (hz.2.2 j))]
    exact mul_le_of_le_one_right (abs_nonneg _) (prod_sub_le_one_of_mem_simplexDomain hz)
  have hquad_int : (∑ k : Fin N, weights k * boxRepOperator d c (pts k)) =
      ∫ z in simplexDomain d, ∑ k : Fin N, weights k *
        (c z * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) (pts k)) := by
    rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [boxRepOperator_def, ← integral_const_mul]
  rw [hquad_int, ← integral_sub hprod_int (integrable_finsetSum Finset.univ fun k _ ↦ hterm_int k),
    ← integral_neg]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [localDiscrepancy_def, mul_sub, Finset.mul_sum, mul_left_comm]; exact (neg_sub _ _).symm

/-- Fubini representation of the integration error on $T_d c$
(proof of Theorem 2, `tractvscurse_v7.tex`, Section 3). -/
theorem integrationError_boxRepOperator_eq {d N : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {pts : Fin N → Fin d → ℝ} (hpts : ∀ k, pts k ∈ halfOpenUnitCube d)
    (weights : Fin N → ℝ) {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hc : MemLp c q (volume.restrict (simplexDomain d))) :
    integrationError pts weights (boxRepOperator d c) =
      - ∫ z in simplexDomain d, c z * localDiscrepancy pts weights z.1 z.2 :=
  integrationError_eq_of_eqOn hq hpts weights hc (eqOn_refl _ _)

private lemma abs_integral_mul_le_eLpNorm_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {f g : α → ℝ} (hf : MemLp f q μ) (hg : MemLp g p μ) :
    |∫ a, f a * g a ∂μ| ≤ (eLpNorm f q μ).toReal * (eLpNorm g p μ).toReal := by
  have := hpq.symm
  have hle : eLpNorm (fun a ↦ f a * g a) 1 μ ≤ eLpNorm f q μ * eLpNorm g p μ := by
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm (· * ·) (1 : NNReal) continuous_mul
      hf.aestronglyMeasurable hg.aestronglyMeasurable (.of_forall fun _ ↦ by simp)
  calc |∫ a, f a * g a ∂μ| ≤ ∫ a, |f a * g a| ∂μ := abs_integral_le_integral_abs
    _ = (eLpNorm (fun a ↦ f a * g a) 1 μ).toReal := (eLpNorm_one_toReal_eq_integral_abs
        (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)).symm
    _ ≤ (eLpNorm f q μ * eLpNorm g p μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hle
    _ = (eLpNorm f q μ).toReal * (eLpNorm g p μ).toReal := ENNReal.toReal_mul

private lemma bddAbove_worstCaseError_set (d : ℕ) (q : ℝ≥0∞) {N : ℕ}
    (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ) (B : ℝ)
    (hB : ∀ f, InBoxSpace d q f → boxNorm d q f ≤ 1 → |integrationError pts weights f| ≤ B) :
    BddAbove {r : ℝ | ∃ f : (Fin d → ℝ) → ℝ,
      InBoxSpace d q f ∧ boxNorm d q f ≤ 1 ∧ r = |integrationError pts weights f|} :=
  ⟨B, by rintro r ⟨f, hf, hnorm, rfl⟩; exact hB f hf hnorm⟩

private lemma nonempty_worstCaseError_set {d N : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ) : {r : ℝ | ∃ f : (Fin d → ℝ) → ℝ,
      InBoxSpace d q f ∧ boxNorm d q f ≤ 1 ∧ r = |integrationError pts weights f|}.Nonempty := by
  have h0_in : InBoxSpace d q 0 := ⟨0, MemLp.zero, fun _ _ ↦ by simp [boxRepOperator_def]⟩
  exact ⟨|integrationError pts weights 0|, 0, h0_in,
    by rw [(boxNorm_eq_zero_iff hq h0_in).2 fun _ _ ↦ rfl]; exact zero_le_one, rfl⟩

/-- Theorem 2 (`thm:main`, `tractvscurse_v7.tex`, Section 3): Discrepancy-integration
duality $e(Q_{\mathcal{P},\mathcal{A}}; F_{d,q}) = L_{p,N}^{\mathrm{ext}}(\mathcal{P}, \mathcal{A})$
for all Hölder conjugates $p, q \in [1, \infty]$, point sets in $[0,1)^d$, and real weights. -/
theorem discrepancy_integration_duality {d N : ℕ} {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    {pts : Fin N → Fin d → ℝ} (hpts : ∀ k, pts k ∈ halfOpenUnitCube d) (weights : Fin N → ℝ) :
    worstCaseError d q pts weights = extremeLpDiscrepancy p pts weights := by
  let μD := simplexMeasure d
  let Δ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun z ↦ localDiscrepancy pts weights z.1 z.2
  have hq1 : 1 ≤ q := hpq.symm.one_le
  have hΔ_meas : Measurable Δ := measurable_localDiscrepancy pts weights
  have hΔ_p : MemLp Δ p μD := memLp_localDiscrepancy pts weights p
  have hD_nonneg : 0 ≤ extremeLpDiscrepancy p pts weights := by
    rw [extremeLpDiscrepancy_def]; exact ENNReal.toReal_nonneg
  have hupper_f : ∀ f : (Fin d → ℝ) → ℝ, InBoxSpace d q f → boxNorm d q f ≤ 1 →
      |integrationError pts weights f| ≤ extremeLpDiscrepancy p pts weights := by
    intro f hf hnorm
    have hle_c : ∀ {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}, MemLp c q μD →
        EqOn f (boxRepOperator d c) (QMC.unitCube d) → |integrationError pts weights f| ≤
          (eLpNorm c q μD).toReal * extremeLpDiscrepancy p pts weights := fun hc heq ↦ by
      rw [integrationError_eq_of_eqOn hq1 hpts weights hc heq, abs_neg]
      exact abs_integral_mul_le_eLpNorm_mul hpq hc hΔ_p
    rcases eq_or_lt_of_le hD_nonneg with hD0 | hD_pos
    · obtain ⟨c, hc, heq⟩ := hf; have h1 := hle_c hc heq; rw [← hD0, mul_zero] at h1
      rw [← hD0]; exact le_of_eq (le_antisymm h1 (abs_nonneg _))
    · refine (div_le_one hD_pos).1 (le_trans ?_ hnorm)
      rw [boxNorm_def]; refine le_csInf (nonempty_boxNorm_set hf) ?_
      rintro r ⟨c, hc, heq, rfl⟩; rw [div_le_iff₀ hD_pos]; exact hle_c hc heq
  have hW_nonneg : 0 ≤ worstCaseError d q pts weights := by
    rw [worstCaseError_def]
    obtain ⟨r₀, f₀, hf₀, hn₀, hr₀⟩ := nonempty_worstCaseError_set hq1 pts weights
    exact (hr₀ ▸ abs_nonneg _).trans
      (le_csSup (bddAbove_worstCaseError_set d q pts weights _ hupper_f) ⟨f₀, hf₀, hn₀, hr₀⟩)
  refine le_antisymm ?_ ?_
  · rw [worstCaseError_def]; exact csSup_le (nonempty_worstCaseError_set hq1 pts weights)
      fun r ⟨f, hf, hnorm, hr⟩ ↦ hr ▸ hupper_f f hf hnorm
  rcases eq_or_lt_of_le hD_nonneg with hD0 | hD_pos
  · rwa [← hD0]
  · have hachieve : ∀ {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}, MemLp c q μD →
        (eLpNorm c q μD).toReal ≤ 1 →
        |integrationError pts weights (boxRepOperator d c)| ≤ worstCaseError d q pts weights :=
      fun {c} hc hcn ↦ by
        rw [worstCaseError_def]
        exact le_csSup (bddAbove_worstCaseError_set d q pts weights _ hupper_f)
          ⟨boxRepOperator d c, ⟨c, hc, fun _ _ ↦ rfl⟩,
            (boxNorm_boxRepOperator_le hc).trans hcn, rfl⟩
    let sgnΔ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun z ↦ if 0 ≤ Δ z then 1 else -1
    have hsgn_meas : Measurable sgnΔ :=
      Measurable.ite (measurableSet_le measurable_const hΔ_meas) measurable_const measurable_const
    have hsgn_abs : ∀ z, |sgnΔ z| = 1 := fun z ↦ by dsimp [sgnΔ]; split_ifs <;> norm_num
    have hsgn_mul : ∀ z, sgnΔ z * Δ z = |Δ z| := fun z ↦ by
      dsimp [sgnΔ]; split_ifs with h; · rw [one_mul, abs_of_nonneg h]
      · push Not at h; rw [neg_one_mul, abs_of_neg h]
    rcases eq_or_ne p 1 with rfl | hp1_ne
    · have hq_top : q = ⊤ := hpq.symm.eq_top_iff_eq_one.2 rfl; subst hq_top
      obtain ⟨hc_mem, hc_norm⟩ := memLp_top_of_ae_abs_le hsgn_meas.aestronglyMeasurable
        zero_le_one (.of_forall fun z ↦ (hsgn_abs z).le)
      refine le_trans (le_of_eq ?_) (hachieve hc_mem hc_norm)
      rw [integrationError_boxRepOperator_eq le_top hpts weights hc_mem, abs_neg,
        setIntegral_congr_fun (measurableSet_simplexDomain d) fun z _ ↦ hsgn_mul z,
        extremeLpDiscrepancy_def, eLpNorm_one_toReal_eq_integral_abs hΔ_meas.aestronglyMeasurable,
        abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    · rcases eq_or_ne p ⊤ with rfl | hp_top
      · have hq1_eq : q = 1 := hpq.eq_top_iff_eq_one.1 rfl; subst hq1_eq
        let M := extremeLpDiscrepancy ⊤ pts weights; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        by_cases hεM : ε < M
        · let E := simplexDomain d ∩ {z | M - ε ≤ |Δ z|}
          have hset_m : MeasurableSet {z | M - ε ≤ |Δ z|} :=
            measurableSet_le measurable_const hΔ_meas.norm
          have hE_m : MeasurableSet E := (measurableSet_simplexDomain d).inter hset_m
          have hE_top : volume E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
            ((measure_mono Set.inter_subset_left).trans (volume_simplexDomain_le_one d))
          have hE_pos : 0 < volume E := by
            by_contra! h0
            have hnull : μD {z | M - ε ≤ |Δ z|} = 0 := by
              rw [Measure.restrict_apply hset_m, inter_comm]; exact le_antisymm h0 bot_le
            have hess : eLpNormEssSup Δ μD ≤ ENNReal.ofReal (M - ε) :=
              eLpNormEssSup_le_of_ae_bound (((by rw [ae_iff]; simpa using hnull :
                ∀ᵐ z ∂μD, ¬ (M - ε ≤ |Δ z|)).mono fun _ h ↦ (not_le.1 h).le).mono
                fun _ h ↦ by simpa [Real.norm_eq_abs] using h)
            have hM : M = (eLpNormEssSup Δ μD).toReal := by
              rw [show M = extremeLpDiscrepancy ⊤ pts weights from rfl,
                extremeLpDiscrepancy_def, eLpNorm_exponent_top hΔ_meas.aestronglyMeasurable]
            linarith [(ENNReal.toReal_mono ENNReal.ofReal_ne_top hess).trans_eq
              (ENNReal.toReal_ofReal (by linarith))]
          have hvolE_pos : 0 < volume.real E := ENNReal.toReal_pos hE_pos.ne' hE_top
          let cε : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun z ↦ (volume.real E)⁻¹ * E.indicator sgnΔ z
          have hcε_abs : ∀ z, |cε z| = (volume.real E)⁻¹ * E.indicator (fun _ ↦ (1 : ℝ)) z :=
            fun z ↦ by
              dsimp [cε]
              by_cases hz : z ∈ E <;> simp [hz, hsgn_abs, abs_of_pos (inv_pos.2 hvolE_pos)]
          have hcε_int : Integrable cε μD :=
            (((integrableOn_const (C := (1 : ℝ)) hE_top).integrable_indicator
              hE_m).integrableOn.const_mul (volume.real E)⁻¹).mono'
              ((measurable_const.mul (hsgn_meas.indicator hE_m)).aestronglyMeasurable)
              (.of_forall fun z ↦ by rw [Real.norm_eq_abs, hcε_abs])
          have hcε_norm : (eLpNorm cε 1 μD).toReal ≤ 1 := by
            rw [eLpNorm_one_toReal_eq_integral_abs hcε_int.aestronglyMeasurable]
            simp_rw [hcε_abs]; rw [integral_const_mul, integral_indicator hE_m,
              setIntegral_const, smul_eq_mul, mul_one]
            change (volume.real E)⁻¹ * (volume.restrict (simplexDomain d)).real E ≤ 1
            rw [Measure.real, Measure.real, Measure.restrict_apply hE_m,
              inter_eq_left.2 (Set.inter_subset_left : E ⊆ simplexDomain d)]
            exact (inv_mul_cancel₀ hvolE_pos.ne').le
          have hsub_le : M - ε ≤ |integrationError pts weights (boxRepOperator d cε)| := by
            rw [integrationError_boxRepOperator_eq le_rfl hpts weights
              (memLp_one_iff_integrable.2 hcε_int), abs_neg,
              show (fun z ↦ cε z * Δ z) =
                  fun z ↦ (volume.real E)⁻¹ * E.indicator (fun w ↦ |Δ w|) z from funext fun z ↦ by
                dsimp [cε]; by_cases hz : z ∈ E <;> simp [hz, hsgn_mul, mul_assoc],
              integral_const_mul, integral_indicator hE_m, Measure.restrict_restrict hE_m,
              inter_eq_left.2 Set.inter_subset_left,
              abs_of_nonneg (mul_nonneg (inv_nonneg.2 hvolE_pos.le)
                (setIntegral_nonneg hE_m fun _ _ ↦ abs_nonneg _)),
              ← div_eq_inv_mul, le_div_iff₀ hvolE_pos]
            exact (show (M - ε) * volume.real E = ∫ _ in E, (M - ε) by
                simp [Measure.real, mul_comm]) ▸
              setIntegral_mono_on (integrableOn_const hE_top)
                (((memLp_localDiscrepancy pts weights ⊤).integrable le_top).norm.mono_measure
                  (Measure.restrict_mono Set.inter_subset_left le_rfl))
                hE_m fun _ hz ↦ hz.2
          linarith [hachieve (memLp_one_iff_integrable.2 hcε_int) hcε_norm]
        · push Not at hεM; linarith
      · have hp1_lt : 1 < p := lt_of_le_of_ne hpq.one_le (Ne.symm hp1_ne)
        have hq_top : q ≠ ⊤ := hpq.symm.eq_top_iff_eq_one.not.2 hp1_ne
        set p₀ := p.toReal; set q₀ := q.toReal; set D := extremeLpDiscrepancy p pts weights
        have hp₀_gt : 1 < p₀ := by simpa using ENNReal.toReal_strict_mono hp_top hp1_lt
        have hpq_conj : (p₀ - 1) * q₀ = p₀ :=
          (hpq.toReal_of_ne_top hp_top hq_top).sub_one_mul_conj
        have hD_pow : ∫ z in simplexDomain d, |Δ z| ^ p₀ = D ^ p₀ := by
          have h1 := eLpNorm_toReal_eq_rpow (μ := μD) hpq.one_le hp_top hΔ_meas.aestronglyMeasurable
          change D = (∫ z in simplexDomain d, |Δ z| ^ p₀) ^ (1 / p₀) at h1
          rw [h1, ← Real.rpow_mul (setIntegral_nonneg (measurableSet_simplexDomain d)
            fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
            one_div_mul_cancel (by linarith : p₀ ≠ 0), Real.rpow_one]
        let cstar : (Fin d → ℝ) × (Fin d → ℝ) → ℝ :=
          fun z ↦ D ^ (-(p₀ - 1)) * (|Δ z| ^ (p₀ - 1) * sgnΔ z)
        have hc_meas : Measurable cstar :=
          measurable_const.mul ((hΔ_meas.norm.pow_const _).mul hsgn_meas)
        have hc_rpow : ∀ z, |cstar z| ^ q₀ = D ^ (-p₀) * |Δ z| ^ p₀ := fun z ↦ by
          dsimp [cstar]; rw [abs_mul, abs_mul, hsgn_abs, mul_one,
            abs_of_nonneg (Real.rpow_nonneg hD_pos.le _),
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            Real.mul_rpow (Real.rpow_nonneg hD_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul hD_pos.le, ← Real.rpow_mul (abs_nonneg _), hpq_conj]
          congr 2; linarith
        have hc_mem : MemLp cstar q μD := memLp_of_integral_abs_rpow_le hq1 hq_top
          hc_meas.aestronglyMeasurable (by
            rw [funext hc_rpow]
            exact ((hΔ_p.integrable_norm_rpow (zero_lt_one.trans hp1_lt).ne' hp_top).congr
              (.of_forall fun _ ↦ by simp [Real.norm_eq_abs]; rfl)).const_mul _)
        have hc_norm : (eLpNorm cstar q μD).toReal ≤ 1 := by
          rw [eLpNorm_toReal_eq_rpow hq1 hq_top hc_meas.aestronglyMeasurable, funext hc_rpow,
            integral_const_mul, hD_pow, ← Real.rpow_add hD_pos, neg_add_cancel, Real.rpow_zero,
            Real.one_rpow]
        refine le_trans (le_of_eq ?_) (hachieve hc_mem hc_norm)
        have hmul_eq : ∀ z, cstar z * Δ z = D ^ (-(p₀ - 1)) * |Δ z| ^ p₀ := fun z ↦ by
          dsimp [cstar]; rw [mul_assoc, mul_assoc, hsgn_mul]; congr 1
          by_cases hz : Δ z = 0
          · simp [hz, Real.zero_rpow (by linarith : p₀ - 1 ≠ 0),
              Real.zero_rpow (by linarith : p₀ ≠ 0)]
          · rw [← Real.rpow_add_one (abs_pos.2 hz).ne', sub_add_cancel]
        rw [integrationError_boxRepOperator_eq hq1 hpts weights hc_mem, abs_neg, funext hmul_eq,
          integral_const_mul, hD_pow, ← Real.rpow_add hD_pos, show -(p₀ - 1) + p₀ = 1 by ring,
          Real.rpow_one, abs_of_pos hD_pos]

/-! ### Corollary 1 (`cor1`): Minimal worst-case error vs. minimal extreme discrepancy -/

/-- Corollary 1 (`cor1`, `tractvscurse_v7.tex`, Section 3), unrestricted weights:
$e_q(N, d) = \mathrm{disc}_p^{\mathrm{ext}}(N, d)$. -/
theorem minWorstCaseError_eq_minExtremeDiscrepancy {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (N d : ℕ) : minWorstCaseError q N d = minExtremeDiscrepancy p N d := by
  change sInf {r : ℝ | ∃ (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ),
      (∀ k, pts k ∈ halfOpenUnitCube d) ∧ r = worstCaseError d q pts weights} =
    sInf {r : ℝ | ∃ (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ),
      (∀ k, pts k ∈ halfOpenUnitCube d) ∧ r = extremeLpDiscrepancy p pts weights}
  congr 1; ext r; exact exists₂_congr fun pts w ↦ and_congr_right fun hpts ↦
    by rw [discrepancy_integration_duality hpq hpts w]

/-- Corollary 1 (`cor1`, `tractvscurse_v7.tex`, Section 3), non-negative weights:
$e_q^+(N, d) = \mathrm{disc}_p^{\mathrm{ext},+}(N, d)$. -/
theorem minWorstCaseErrorNonneg_eq_minExtremeDiscrepancyNonneg {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (N d : ℕ) :
    minWorstCaseErrorNonneg q N d = minExtremeDiscrepancyNonneg p N d := by
  change sInf {r : ℝ | ∃ (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ),
      (∀ k, pts k ∈ halfOpenUnitCube d) ∧ NonnegWeights weights ∧
        r = worstCaseError d q pts weights} =
    sInf {r : ℝ | ∃ (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ),
      (∀ k, pts k ∈ halfOpenUnitCube d) ∧ NonnegWeights weights ∧
        r = extremeLpDiscrepancy p pts weights}
  congr 1; ext r; exact exists₂_congr fun pts w ↦ and_congr_right fun hpts ↦
    and_congr_right fun _ ↦ by rw [discrepancy_integration_duality hpq hpts w]

/-- Corollary 1 (`cor1`, `tractvscurse_v7.tex`, Section 3), QMC rules:
$e_q^{\mathrm{QMC}}(N, d) = \mathrm{disc}_p^{\mathrm{ext},\mathrm{QMC}}(N, d)$. -/
theorem minWorstCaseErrorQMC_eq_minExtremeDiscrepancyQMC {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (N d : ℕ) : minWorstCaseErrorQMC q N d = minExtremeDiscrepancyQMC p N d := by
  change sInf {r : ℝ | ∃ pts : Fin N → Fin d → ℝ,
      (∀ k, pts k ∈ halfOpenUnitCube d) ∧ r = worstCaseError d q pts (qmcWeights N)} =
    sInf {r : ℝ | ∃ pts : Fin N → Fin d → ℝ,
      (∀ k, pts k ∈ halfOpenUnitCube d) ∧ r = classicalExtremeLpDiscrepancy p pts}
  congr 1; ext r; exact exists_congr fun pts ↦ and_congr_right fun hpts ↦
    by rw [classicalExtremeLpDiscrepancy_def, discrepancy_integration_duality hpq hpts]

/-! ### Proposition 3 (`pr:wc:fct`): Initial error and explicit worst-case function -/

/-- Explicit worst-case function $h_d$ for integration in $F_{d,q}$
(Proposition 3, `tractvscurse_v7.tex`, Section 3). -/
noncomputable def worstCaseFunction (p : ℝ) (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  (QMC.unitCube d).indicator (fun x ↦
    (((p + 2) / p) * ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p)) ^ d *
      ∏ j : Fin d, (1 - (x j) ^ (p + 1) - (1 - x j) ^ (p + 1))) x

/-- Unapplied definition lemma for `worstCaseFunction`. -/
lemma worstCaseFunction_def (p : ℝ) (d : ℕ) (x : Fin d → ℝ) :
    worstCaseFunction p d x = (QMC.unitCube d).indicator (fun x ↦
      (((p + 2) / p) * ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p)) ^ d *
        ∏ j : Fin d, (1 - (x j) ^ (p + 1) - (1 - x j) ^ (p + 1))) x := by
  unfold worstCaseFunction; rfl

private noncomputable def worstCaseRepresenter (p : ℝ) (d : ℕ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  ((p + 1) * (p + 2)) ^ ((d : ℝ) * (p - 1) / p) * ∏ j : Fin d, (z.2 j - z.1 j) ^ (p - 1)

private lemma setIntegral_unitSimplex2D_boxIndicator {p x : ℝ} (hp : 1 ≤ p)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ w in unitSimplex2D, (w.2 - w.1) ^ (p - 1) * (Ico w.1 w.2).indicator (fun _ ↦ (1 : ℝ)) x =
      (1 - x ^ (p + 1) - (1 - x) ^ (p + 1)) / (p * (p + 1)) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp only [Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero, Real.one_rpow,
      sub_self, zero_div]
    have hnull : (volume.restrict unitSimplex2D) {w : ℝ × ℝ | w.1 = 0} = 0 := by
      rw [Measure.restrict_apply (measurableSet_eq_fun measurable_fst measurable_const)]
      refine measure_mono_null Set.inter_subset_left ?_
      rw [show {w : ℝ × ℝ | w.1 = 0} = Prod.fst ⁻¹' {(0 : ℝ)} from rfl, Measure.volume_eq_prod,
        ← Measure.map_apply measurable_fst (measurableSet_singleton 0), Measure.map_fst_prod]; simp
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_unitSimplex2D,
      show ∀ᵐ w ∂volume.restrict unitSimplex2D, w.1 ≠ 0 by rw [ae_iff]; simpa using hnull]
      with w hw hw0
    simp [show (0 : ℝ) ∉ Ico w.1 w.2 from fun h ↦ hw0 (le_antisymm h.1 hw.1)]
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · simp only [Real.one_rpow, sub_self, Real.zero_rpow (by linarith : p + 1 ≠ 0), zero_div]
      exact setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ by
        simp [show (1 : ℝ) ∉ Ico w.1 w.2 from fun h ↦ not_lt_of_ge hw.2.2 h.2]
    · let Sx : Set (ℝ × ℝ) := Icc (0 : ℝ) x ×ˢ Ioc x 1
      have hSx_sub : Sx ⊆ unitSimplex2D := fun _ hw ↦ ⟨hw.1.1, hw.1.2.trans hw.2.1.le, hw.2.2⟩
      have hind_eq : EqOn
          (fun w ↦ (w.2 - w.1) ^ (p - 1) * (Ico w.1 w.2).indicator (fun _ ↦ (1 : ℝ)) x)
          (Sx.indicator fun w : ℝ × ℝ ↦ (w.2 - w.1) ^ (p - 1)) unitSimplex2D := fun w hw ↦ by
        by_cases hmem : x ∈ Ico w.1 w.2
        · simp [hmem, show w ∈ Sx from ⟨⟨hw.1, hmem.1⟩, ⟨hmem.2, hw.2.2⟩⟩]
        · simp [hmem, show w ∉ Sx from fun hs ↦ hmem ⟨hs.1.2, hs.2.1⟩]
      have hint_Sx : IntegrableOn (fun w ↦ (w.2 - w.1) ^ (p - 1)) Sx (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (((continuous_snd.sub continuous_fst).continuousOn.rpow_const
          fun _ _ ↦ Or.inr (sub_nonneg.2 hp)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono_right Ioc_subset_Icc_self)
      have hi (c : ℝ) : IntervalIntegrable (fun a : ℝ ↦ (c - a) ^ p) volume 0 x :=
        ((continuous_const.sub continuous_id).continuousOn.rpow_const
          fun _ _ ↦ Or.inr (by linarith)).intervalIntegrable
      rw [setIntegral_congr_fun measurableSet_unitSimplex2D hind_eq,
        setIntegral_indicator (measurableSet_Icc.prod measurableSet_Ioc),
        inter_eq_right.2 hSx_sub, Measure.volume_eq_prod, setIntegral_prod _ hint_Sx,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx0.le,
        intervalIntegral.integral_congr fun a _ ↦ by
          rw [← intervalIntegral.integral_of_le hx1.le,
            intervalIntegral_sub_rpow_right (sub_nonneg.2 hp), sub_add_cancel],
        intervalIntegral.integral_div, intervalIntegral.integral_sub (hi 1) (hi x),
        intervalIntegral_sub_rpow_left (by linarith), intervalIntegral_sub_rpow_left (by linarith)]
      simp only [sub_zero, sub_self, Real.zero_rpow (by linarith : p + 1 ≠ 0), Real.one_rpow]
      field_simp [(by linarith : p ≠ 0), (by linarith : p + 1 ≠ 0)]; ring

private lemma eqOn_worstCaseFunction_boxRepOperator {p : ℝ} (hp : 1 ≤ p) (d : ℕ) :
    EqOn (worstCaseFunction p d) (boxRepOperator d (worstCaseRepresenter p d))
      (QMC.unitCube d) := by
  intro x hx; rw [worstCaseFunction, indicator_of_mem hx, boxRepOperator_def]
  simp_rw [show ∀ z : (Fin d → ℝ) × (Fin d → ℝ),
      worstCaseRepresenter p d z * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x =
        ((p + 1) * (p + 2)) ^ ((d : ℝ) * (p - 1) / p) * ∏ j : Fin d, ((z.2 j - z.1 j) ^ (p - 1) *
          (Ico (z.1 j) (z.2 j)).indicator (fun _ ↦ (1 : ℝ)) (x j)) from fun z ↦ by
    dsimp [worstCaseRepresenter]; rw [mul_assoc, indicator_halfOpenBox_eq_prod,
      ← Finset.prod_mul_distrib]]
  rw [integral_const_mul, setIntegral_simplexDomain_prod
    (fun j (w : ℝ × ℝ) ↦ (w.2 - w.1) ^ (p - 1) * (Ico w.1 w.2).indicator (fun _ ↦ (1 : ℝ)) (x j))]
  simp_rw [fun j ↦ setIntegral_unitSimplex2D_boxIndicator hp (hx j (mem_univ j)),
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_div_assoc', mul_comm (((p + 1) * (p + 2)) ^ ((d : ℝ) * (p - 1) / p)), mul_div_assoc,
    mul_comm (∏ j : Fin d, (1 - x j ^ (p + 1) - (1 - x j) ^ (p + 1)))]
  refine congrArg (· * ∏ j : Fin d, (1 - x j ^ (p + 1) - (1 - x j) ^ (p + 1))) ?_
  have hp0 : p ≠ 0 := by linarith
  have hp12 : 0 < (p + 1) * (p + 2) := by positivity
  have hscalar : ((p + 1) * (p + 2)) ^ ((p - 1) / p) / (p * (p + 1)) =
      ((p + 2) / p) * ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p) := by
    rw [div_eq_iff (by positivity), show ((p + 2) / p) * ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p) *
        (p * (p + 1)) = ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p + 1) by
      rw [Real.rpow_add hp12, Real.rpow_one]; field_simp [hp0],
      show -(1 : ℝ) / p + 1 = (p - 1) / p by field_simp [hp0]; ring]
  have hd_pow := congrArg (· ^ d) hscalar
  rw [div_pow, ← Real.rpow_natCast (((p + 1) * (p + 2)) ^ _), ← Real.rpow_mul hp12.le,
    show (p - 1) / p * (d : ℝ) = (d : ℝ) * (p - 1) / p by ring] at hd_pow
  exact hd_pow.symm

/-- Initial error equality $e(0; F_{d,q}) = L_{p,0}^{\mathrm{ext}}$ for all Hölder conjugates
$p, q \in [1, \infty]$ (Proposition 3, `tractvscurse_v7.tex`, Section 3). -/
theorem initialError_eq_initialExtremeLpDiscrepancy {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (d : ℕ) : initialError d q = initialExtremeLpDiscrepancy p d := by
  rw [initialError_def, initialExtremeLpDiscrepancy_def]
  exact discrepancy_integration_duality hpq (fun k ↦ k.elim0) Fin.elim0

/-- Non-negativity $h_d(\boldsymbol{x}) \ge 0$ on $[0,1]^d$ (Proposition 3). -/
theorem worstCaseFunction_nonneg {p : ℝ} (hp : 1 ≤ p) (d : ℕ) {x : Fin d → ℝ}
    (hx : x ∈ QMC.unitCube d) : 0 ≤ worstCaseFunction p d x := by
  have hle : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → t ^ (p + 1) ≤ t := fun ht0 ht1 ↦ by
    rcases eq_or_lt_of_le ht0 with rfl | hpos
    · simp [Real.zero_rpow (by linarith : p + 1 ≠ 0)]
    · simpa using Real.rpow_le_rpow_of_exponent_ge hpos ht1 (by linarith : 1 ≤ p + 1)
  rw [worstCaseFunction, indicator_of_mem hx]
  refine mul_nonneg (pow_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith))
    (Real.rpow_nonneg (by positivity) _)) d) (Finset.prod_nonneg fun j _ ↦ ?_)
  have hcond := hx j (mem_univ j)
  linarith [hle hcond.1 hcond.2, hle (sub_nonneg.2 hcond.2) (sub_le_self 1 hcond.1)]

private lemma continuousOn_prod_sub_rpow {r : ℝ} (hr : 0 ≤ r) (d : ℕ) :
    ContinuousOn (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ ∏ j : Fin d, (z.2 j - z.1 j) ^ r)
      (simplexDomain d) :=
  continuousOn_finsetProd Finset.univ fun j _ ↦ (((continuous_apply j).comp continuous_snd).sub
    ((continuous_apply j).comp continuous_fst)).continuousOn.rpow_const fun _ _ ↦ Or.inr hr

private lemma memLp_and_norm_worstCaseRepresenter {p : ℝ} (hp : 1 ≤ p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) (d : ℕ) :
    MemLp (worstCaseRepresenter p d) q (simplexMeasure d) ∧
      (eLpNorm (worstCaseRepresenter p d) q (simplexMeasure d)).toReal ≤ 1 := by
  let μD := simplexMeasure d
  rcases eq_or_lt_of_le hp with rfl | hp1
  · have hq_top : q = ⊤ := hpq.symm.eq_top_iff_eq_one.2 (by simp); subst hq_top
    rw [show worstCaseRepresenter 1 d = fun _ ↦ (1 : ℝ) by ext z; simp [worstCaseRepresenter]]
    exact memLp_top_of_ae_abs_le aestronglyMeasurable_const zero_le_one
      (.of_forall fun _ ↦ by norm_num)
  · have hq_top : q ≠ ⊤ := hpq.symm.eq_top_iff_eq_one.not.2 fun h ↦ by
      have := congrArg ENNReal.toReal h
      simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] at this; linarith
    have hq1 : 1 ≤ q := hpq.symm.one_le; set q₀ := q.toReal
    have hpq_conj : (p - 1) * q₀ = p := by
      simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using
        (hpq.toReal_of_ne_top ENNReal.ofReal_ne_top hq_top).sub_one_mul_conj
    have haes : AEStronglyMeasurable (worstCaseRepresenter p d) μD :=
      (ContinuousOn.mul continuousOn_const
        (continuousOn_prod_sub_rpow (sub_nonneg.2 hp) d)).aestronglyMeasurable
        (measurableSet_simplexDomain d)
    have hrpow_eq : EqOn (fun z ↦ |worstCaseRepresenter p d z| ^ q₀)
        (fun z ↦ ((p + 1) * (p + 2)) ^ (d : ℝ) * ∏ j : Fin d, (z.2 j - z.1 j) ^ p)
        (simplexDomain d) := fun z hz ↦ by
      dsimp [worstCaseRepresenter]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
        abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (sub_nonneg.2 (hz.2.2 j)) _),
        Real.mul_rpow (Real.rpow_nonneg (by positivity) _)
          (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (sub_nonneg.2 (hz.2.2 j)) _),
        ← Real.rpow_mul (by positivity),
        ← Real.finsetProd_rpow _ _ (fun j _ ↦ Real.rpow_nonneg (sub_nonneg.2 (hz.2.2 j)) _)]
      refine congrArg₂ (· * ·) (congrArg _ ?_) (Finset.prod_congr rfl fun j _ ↦ by
        rw [← Real.rpow_mul (sub_nonneg.2 (hz.2.2 j)), hpq_conj])
      rw [mul_div_assoc, mul_assoc (d : ℝ), div_mul_eq_mul_div, hpq_conj,
        div_self (by linarith : p ≠ 0), mul_one]
    have hint_rhs : IntegrableOn (fun z ↦
          ((p + 1) * (p + 2)) ^ (d : ℝ) * ∏ j : Fin d, (z.2 j - z.1 j) ^ p)
        (simplexDomain d) volume :=
      (ContinuousOn.mul continuousOn_const
        (continuousOn_prod_sub_rpow (by linarith) d)).integrableOn_compact
        (isCompact_simplexDomain d)
    refine ⟨memLp_of_integral_abs_rpow_le hq1 hq_top haes
      (hint_rhs.congr_fun hrpow_eq.symm (measurableSet_simplexDomain d)), le_of_eq ?_⟩
    rw [eLpNorm_toReal_eq_rpow hq1 hq_top haes,
      setIntegral_congr_fun (measurableSet_simplexDomain d) hrpow_eq, integral_const_mul,
      setIntegral_simplexDomain_rpow_p (by linarith : 0 ≤ p) d, ← Real.rpow_add (by positivity),
      add_neg_cancel, Real.rpow_zero, Real.one_rpow]

/-- Membership $h_d \in F_{d,q}$ (Proposition 3). -/
theorem inBoxSpace_worstCaseFunction {p : ℝ} (hp : 1 ≤ p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) (d : ℕ) :
    InBoxSpace d q (worstCaseFunction p d) :=
  ⟨worstCaseRepresenter p d, (memLp_and_norm_worstCaseRepresenter hp hpq d).1,
    eqOn_worstCaseFunction_boxRepOperator hp d⟩

/-- Exact integral $I(h_d) = L_{p,0}^{\mathrm{ext}}$ (Proposition 3). -/
theorem unitCubeIntegral_worstCaseFunction {p : ℝ} (hp : 1 ≤ p) (d : ℕ) :
    unitCubeIntegral d (worstCaseFunction p d) =
      initialExtremeLpDiscrepancy (ENNReal.ofReal p) d := by
  have hc1 : MemLp (worstCaseRepresenter p d) 1 (volume.restrict (simplexDomain d)) :=
    memLp_one_iff_integrable.2 ((ContinuousOn.mul continuousOn_const
      (continuousOn_prod_sub_rpow (sub_nonneg.2 hp) d)).integrableOn_compact
      (isCompact_simplexDomain d))
  rw [unitCubeIntegral_def, setIntegral_congr_fun (QMC.measurableSet_unitCube d)
      (eqOn_worstCaseFunction_boxRepOperator hp d),
    ← unitCubeIntegral_def, unitCubeIntegral_boxRepOperator_eq le_rfl hc1]
  have hprod : ∀ z ∈ simplexDomain d,
      worstCaseRepresenter p d z * ∏ j : Fin d, (z.2 j - z.1 j) =
        ((p + 1) * (p + 2)) ^ ((d : ℝ) * (p - 1) / p) * ∏ j : Fin d, (z.2 j - z.1 j) ^ p :=
    fun z hz ↦ by
      dsimp [worstCaseRepresenter]; rw [mul_assoc, ← Finset.prod_mul_distrib]; congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_; by_cases h0 : z.2 j - z.1 j = 0
      · simp [h0, Real.zero_rpow (by linarith : p ≠ 0)]
      · rw [← Real.rpow_add_one
          (lt_of_le_of_ne (sub_nonneg.2 (hz.2.2 j)) (Ne.symm h0)).ne', sub_add_cancel]
  rw [setIntegral_congr_fun (measurableSet_simplexDomain d) hprod, integral_const_mul,
    setIntegral_simplexDomain_rpow_p (by linarith : 0 ≤ p) d, ← Real.rpow_add (by positivity),
    initialExtremeLpDiscrepancy_eq_rpow hp d, show (d : ℝ) * (p - 1) / p + -(d : ℝ) = -(d : ℝ) / p
      by field_simp [(by linarith : p ≠ 0)]; ring]

/-- Unit box norm $\|h_d\|_{F_{d,q},\mathrm{box}} = 1$ (Proposition 3). -/
theorem boxNorm_worstCaseFunction {p : ℝ} (hp : 1 ≤ p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) (d : ℕ) :
    boxNorm d q (worstCaseFunction p d) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [boxNorm_def]
    exact (csInf_le (bddBelow_boxNorm_set d q _) ⟨worstCaseRepresenter p d,
      (memLp_and_norm_worstCaseRepresenter hp hpq d).1,
      eqOn_worstCaseFunction_boxRepOperator hp d, rfl⟩).trans
      (memLp_and_norm_worstCaseRepresenter hp hpq d).2
  · rw [boxNorm_def]
    refine le_csInf (nonempty_boxNorm_set (inBoxSpace_worstCaseFunction hp hpq d)) ?_
    rintro r ⟨c, hc, heq, rfl⟩
    have hΔ₀_p := memLp_localDiscrepancy (d := d) Fin.elim0 Fin.elim0 (ENNReal.ofReal p)
    have hbound : initialExtremeLpDiscrepancy (ENNReal.ofReal p) d ≤
        (eLpNorm c q (simplexMeasure d)).toReal *
          initialExtremeLpDiscrepancy (ENNReal.ofReal p) d := by
      conv_lhs =>
        rw [← abs_of_nonneg (initialExtremeLpDiscrepancy_pos hpq.one_le d).le,
          ← unitCubeIntegral_worstCaseFunction hp d,
          show unitCubeIntegral d (worstCaseFunction p d) =
              integrationError (Fin.elim0 : Fin 0 → Fin d → ℝ) Fin.elim0
                (worstCaseFunction p d) by
            simp [integrationError_def, quadratureRule_def],
          integrationError_eq_of_eqOn hpq.symm.one_le (fun k ↦ k.elim0) Fin.elim0 hc heq, abs_neg]
      exact (abs_integral_mul_le_eLpNorm_mul hpq hc hΔ₀_p).trans_eq (by
        simp [initialExtremeLpDiscrepancy_def, extremeLpDiscrepancy_def])
    exact (le_mul_iff_one_le_left (initialExtremeLpDiscrepancy_pos hpq.one_le d)).1 hbound

/-! ### Corollary 2 (`cor2`): Inverse extreme discrepancy vs. information complexity -/

/-- Corollary 2 (`cor2`, `tractvscurse_v7.tex`, Section 3), unrestricted weights:
$N_p^{\mathrm{disc}}(\varepsilon, d) = N_q^{\mathrm{int}}(\varepsilon, d)$. -/
theorem inverseExtremeDiscrepancy_eq_infoComplexity {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (ε : ℝ) (d : ℕ) : inverseExtremeDiscrepancy p ε d = infoComplexity q ε d := by
  change (⨅ (N : ℕ) (_ : minExtremeDiscrepancy p N d ≤ ε * initialExtremeLpDiscrepancy p d),
      (N : ℕ∞)) = (⨅ (N : ℕ) (_ : minWorstCaseError q N d ≤ ε * initialError d q), (N : ℕ∞))
  simp_rw [minWorstCaseError_eq_minExtremeDiscrepancy hpq,
    initialError_eq_initialExtremeLpDiscrepancy hpq]

/-- Corollary 2 (`cor2`, `tractvscurse_v7.tex`, Section 3), non-negative weights:
$N_p^{\mathrm{disc},+}(\varepsilon, d) = N_q^{\mathrm{int},+}(\varepsilon, d)$. -/
theorem inverseExtremeDiscrepancyNonneg_eq_infoComplexityNonneg {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (ε : ℝ) (d : ℕ) :
    inverseExtremeDiscrepancyNonneg p ε d = infoComplexityNonneg q ε d := by
  change (⨅ (N : ℕ) (_ : minExtremeDiscrepancyNonneg p N d ≤ ε * initialExtremeLpDiscrepancy p d),
      (N : ℕ∞)) = (⨅ (N : ℕ) (_ : minWorstCaseErrorNonneg q N d ≤ ε * initialError d q), (N : ℕ∞))
  simp_rw [minWorstCaseErrorNonneg_eq_minExtremeDiscrepancyNonneg hpq,
    initialError_eq_initialExtremeLpDiscrepancy hpq]

/-- Corollary 2 (`cor2`, `tractvscurse_v7.tex`, Section 3), QMC rules:
$N_p^{\mathrm{disc},\mathrm{QMC}}(\varepsilon, d) =
  N_q^{\mathrm{int},\mathrm{QMC}}(\varepsilon, d)$. -/
theorem inverseExtremeDiscrepancyQMC_eq_infoComplexityQMC {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (ε : ℝ) (d : ℕ) :
    inverseExtremeDiscrepancyQMC p ε d = infoComplexityQMC q ε d := by
  change (⨅ (N : ℕ) (_ : minExtremeDiscrepancyQMC p N d ≤ ε * initialExtremeLpDiscrepancy p d),
      (N : ℕ∞)) = (⨅ (N : ℕ) (_ : minWorstCaseErrorQMC q N d ≤ ε * initialError d q), (N : ℕ∞))
  simp_rw [minWorstCaseErrorQMC_eq_minExtremeDiscrepancyQMC hpq,
    initialError_eq_initialExtremeLpDiscrepancy hpq]

end Papers.arxiv_2602_19760
