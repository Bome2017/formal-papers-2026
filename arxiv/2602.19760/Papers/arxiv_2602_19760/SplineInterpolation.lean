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

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Univariate Spline Interpolation and Representer Formulas

Defines the univariate worst-case function $h_1$, the simplex slice $E_y \subseteq \mathbb{D}_1$,
the representer kernel $c_y$, and the hat spline $s_y = T_1 c_y$, and proves Proposition 6
(`pr:s:form`) as well as the exact integral and unit box norm of $h_1$.

## Main declarations

- `Papers.arxiv_2602_19760.univariateWorstCase`: Univariate worst-case function $h_1$.
- `Papers.arxiv_2602_19760.univariateSlice`: Simplex slice $E_y \subseteq \mathbb{D}_1$.
- `Papers.arxiv_2602_19760.splineRepresenter`: Box-representer kernel $c_y$.
- `Papers.arxiv_2602_19760.splineHat`: Hat-spline function $s_y = T_1 c_y$.
- `Papers.arxiv_2602_19760.splineHat_nonneg`, `Papers.arxiv_2602_19760.splineHat_zero`,
  `Papers.arxiv_2602_19760.splineHat_one`, `Papers.arxiv_2602_19760.splineHat_self`,
  `Papers.arxiv_2602_19760.inBoxSpace_splineHat`, `Papers.arxiv_2602_19760.boxNorm_splineHat`,
  `Papers.arxiv_2602_19760.boxNorm_splineHat_zero`,
  `Papers.arxiv_2602_19760.boxNorm_splineHat_one`,
  `Papers.arxiv_2602_19760.boxNorm_splineHat_of_mem_Icc`,
  `Papers.arxiv_2602_19760.integral_splineHat`: Exact evaluation, box norm, and integral of $s_y$.
- `Papers.arxiv_2602_19760.integral_univariateWorstCase`,
  `Papers.arxiv_2602_19760.inBoxSpace_univariateWorstCase`,
  `Papers.arxiv_2602_19760.boxNorm_univariateWorstCase`: Integral and unit box norm of $h_1$.

## Source correspondence

- `tractvscurse_v7.tex` (`arXiv:2602.19760`), Section 5 (Proposition 6, `pr:s:form`).
-/

public section

namespace Papers.arxiv_2602_19760

open MeasureTheory Set
open scoped ENNReal

/-! ### Measure-preserving 1D coordinate equivalence and simplex helpers -/

private noncomputable def pairFin1MeasEquiv : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma pairFin1MeasEquiv_apply (z : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    pairFin1MeasEquiv z = (z.1 0, z.2 0) := rfl

private lemma volume_preserving_pairFin1MeasEquiv :
    MeasurePreserving pairFin1MeasEquiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).prod (volume_preserving_funUnique (Fin 1) ℝ)

private lemma mem_simplexDomain_one_iff {z : (Fin 1 → ℝ) × (Fin 1 → ℝ)} :
    z ∈ simplexDomain 1 ↔ 0 ≤ z.1 0 ∧ z.1 0 ≤ 1 ∧ 0 ≤ z.2 0 ∧ z.2 0 ≤ 1 ∧ z.1 0 ≤ z.2 0 := by
  simp only [mem_simplexDomain, QMC.unitCube_def, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_Icc, Fin.forall_fin_one]; tauto

private lemma ae_coord_zero_ne (fst : Bool) (x : ℝ) : ∀ᵐ z ∂((volume :
    Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ))).restrict (simplexDomain 1)),
    (if fst then z.1 0 else z.2 0) ≠ x := by
  rw [ae_iff, Measure.restrict_apply' (measurableSet_simplexDomain 1)]
  let S : Set (ℝ × ℝ) := if fst then {x} ×ˢ Set.univ else Set.univ ×ˢ {x}
  have hS : (volume : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ))) (pairFin1MeasEquiv ⁻¹' S) = 0 := by
    rw [volume_preserving_pairFin1MeasEquiv.measure_preimage
      (by cases fst <;> simp [S, MeasurableSet.prod] : MeasurableSet S).nullMeasurableSet]
    cases fst <;> simp [S, Measure.volume_eq_prod, Measure.prod_prod]
  exact measure_mono_null
    (fun z hz ↦ by cases fst <;> simpa [S, pairFin1MeasEquiv_apply] using hz.1) hS

private lemma holderConjugate_real_props {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) : q ≠ 0 ∧ q ≠ ⊤ ∧ 1 < q.toReal ∧
      p.HolderConjugate q.toReal ∧ (p - 1) * q.toReal = p ∧ 1 - 1 / q.toReal = 1 / p := by
  have hp_tr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (zero_lt_one.trans hp).le
  have h1 : p.HolderConjugate q.toReal := by simpa [hp_tr] using hpq.toReal (by rwa [hp_tr])
  have hqtop : q ≠ ⊤ := by
    rintro rfl
    have hpeq : p = 1 := by
      simpa [hp_tr] using congrArg ENNReal.toReal
        (@ENNReal.HolderConjugate.unique ⊤ _ hpq.symm 1 ENNReal.HolderConjugate.top_one)
    linarith
  exact ⟨hpq.symm.ne_zero, hqtop, h1.symm.lt, h1, h1.sub_one_mul_conj,
    by rw [one_div, one_div, h1.symm.one_sub_inv]⟩

private lemma abs_integral_mul_le_eLpNorm {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) {c g : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ}
    (hcq : MemLp c q (volume.restrict (simplexDomain 1)))
    (hgp : MemLp g (ENNReal.ofReal p) (volume.restrict (simplexDomain 1))) :
    |∫ z in simplexDomain 1, c z * g z| ≤
      (eLpNorm c q (volume.restrict (simplexDomain 1))).toReal *
        (eLpNorm g (ENNReal.ofReal p) (volume.restrict (simplexDomain 1))).toReal := by
  obtain ⟨hq0, hqtop, _, hconj, _, _⟩ := holderConjugate_real_props hp hpq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (simplexDomain 1)) hconj.symm
    hcq.aemeasurable.eNorm hgp.aemeasurable.eNorm
  rw [← eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hcq.aestronglyMeasurable,
    ← ENNReal.toReal_ofReal hp0.le, ← eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top hgp.aestronglyMeasurable] at h2
  simpa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hcq.eLpNorm_ne_top hgp.eLpNorm_ne_top)
      (((eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun _ ↦
        eNorm_mul _ _)).trans h2)

private lemma integral_Ioc_boxRepOperator {c : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ}
    (hc_int : Integrable c (volume.restrict (simplexDomain 1))) :
    ∫ x in Ioc (0 : ℝ) 1, boxRepOperator 1 c (fun _ ↦ x) =
      ∫ z in simplexDomain 1, c z * (z.2 0 - z.1 0) := by
  simp_rw [boxRepOperator_def]
  let g : ℝ → ((Fin 1 → ℝ) × (Fin 1 → ℝ)) → ℝ :=
    fun x z ↦ c z * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) (fun _ ↦ x)
  have hmset : MeasurableSet {p' : ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) |
      (fun _ : Fin 1 ↦ p'.1) ∈ halfOpenBox p'.2.1 p'.2.2} := by
    have hm0 : Measurable (fun f : Fin 1 → ℝ ↦ f 0) := measurable_pi_apply 0
    rw [show {p' : ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) | (fun _ : Fin 1 ↦ p'.1) ∈ halfOpenBox
        p'.2.1 p'.2.2} = {p' | p'.2.1 0 ≤ p'.1} ∩ {p' | p'.1 < p'.2.2 0} by
      ext p'; simp [mem_halfOpenBox, Fin.forall_fin_one]]
    exact (measurableSet_le (hm0.comp (measurable_fst.comp measurable_snd)) measurable_fst).inter
      (measurableSet_lt measurable_fst (hm0.comp (measurable_snd.comp measurable_snd)))
  have hg_int : Integrable (Function.uncurry g) (((volume : Measure ℝ).restrict (Ioc 0 1)).prod
      ((volume : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ))).restrict (simplexDomain 1))) := by
    refine (hc_int.norm.comp_snd (μ := (volume : Measure ℝ).restrict (Ioc 0 1))).mono'
      (hc_int.aestronglyMeasurable.comp_snd.mul
        (measurable_const.indicator hmset).aestronglyMeasurable) ?_
    filter_upwards with p'; dsimp only [Function.uncurry, g]; rw [norm_mul]
    by_cases hm : (fun _ : Fin 1 ↦ p'.1) ∈ halfOpenBox p'.2.1 p'.2.2 <;> simp [hm]
  change ∫ x in Ioc (0 : ℝ) 1, ∫ z in simplexDomain 1, g x z = _
  rw [MeasureTheory.integral_integral_swap hg_int]
  refine setIntegral_congr_fun (measurableSet_simplexDomain 1) fun z hsd ↦ ?_
  rw [mem_simplexDomain_one_iff] at hsd; dsimp only [g]
  rw [integral_const_mul, show (fun x : ℝ ↦ (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ))
      (fun _ ↦ x)) = (Ico (z.1 0) (z.2 0)).indicator (fun _ ↦ (1 : ℝ)) by
      ext x; simp only [mem_halfOpenBox, Fin.forall_fin_one, Set.mem_Ico, Set.indicator],
    integral_indicator measurableSet_Ico, Measure.restrict_congr_set Ico_ae_eq_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc hsd.1 hsd.2.2.2.1), integral_const,
    smul_eq_mul, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.2 hsd.2.2.2.2), mul_one]

/-! ### Univariate worst-case function $h_1$ -/

/-- The univariate worst-case function $h_1(x)$ on $[0, 1]$ (extended by $0$ outside $[0, 1]$). -/
noncomputable def univariateWorstCase (p x : ℝ) : ℝ :=
  if x ∈ Icc (0 : ℝ) 1 then
    ((p + 2) / p) * ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p) * (1 - x ^ (p + 1) - (1 - x) ^ (p + 1))
  else 0

/-- Unapplied definition lemma for `univariateWorstCase`. -/
lemma univariateWorstCase_def (p x : ℝ) :
    univariateWorstCase p x = if x ∈ Icc (0 : ℝ) 1 then ((p + 2) / p) *
      ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p) * (1 - x ^ (p + 1) - (1 - x) ^ (p + 1)) else 0 := by
  unfold univariateWorstCase; rfl

/-- Evaluation of `univariateWorstCase p x` on `[0, 1]`. -/
lemma univariateWorstCase_of_mem {p x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    univariateWorstCase p x = ((p + 2) / p) * ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p) *
      (1 - x ^ (p + 1) - (1 - x) ^ (p + 1)) := by
  rw [univariateWorstCase_def, ite_eq_left_iff.2 fun h ↦ absurd hx h]

/-- `univariateWorstCase p x` vanishes outside `[0, 1]`. -/
lemma univariateWorstCase_of_notMem {p x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    univariateWorstCase p x = 0 := by
  rw [univariateWorstCase_def, ite_eq_right_iff.2 fun h ↦ absurd h hx]

/-- `univariateWorstCase p 0 = 0` for `1 < p`. -/
lemma univariateWorstCase_zero {p : ℝ} (hp : 1 < p) : univariateWorstCase p 0 = 0 := by
  rw [univariateWorstCase_of_mem ⟨le_rfl, zero_le_one⟩]
  simp [Real.zero_rpow (by linarith : p + 1 ≠ 0)]

/-- `univariateWorstCase p 1 = 0` for `1 < p`. -/
lemma univariateWorstCase_one {p : ℝ} (hp : 1 < p) : univariateWorstCase p 1 = 0 := by
  rw [univariateWorstCase_of_mem ⟨zero_le_one, le_rfl⟩]
  simp [Real.zero_rpow (by linarith : p + 1 ≠ 0)]

/-- `univariateWorstCase p x` is non-negative everywhere for `1 < p`. -/
lemma univariateWorstCase_nonneg {p : ℝ} (hp : 1 < p) (x : ℝ) : 0 ≤ univariateWorstCase p x := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [univariateWorstCase_of_mem hx]
    have h1 : x ^ (p + 1) ≤ x :=
      Real.rpow_le_self_of_le_one hx.1 hx.2 (by linarith : 1 ≤ p + 1)
    have h2 : (1 - x) ^ (p + 1) ≤ 1 - x :=
      Real.rpow_le_self_of_le_one (sub_nonneg.2 hx.2) (sub_le_self 1 hx.1)
        (by linarith : 1 ≤ p + 1)
    exact mul_nonneg (by positivity) (by linarith)
  · rw [univariateWorstCase_of_notMem hx]

/-- `univariateWorstCase p x` is strictly positive on `(0, 1)` for `1 < p`. -/
lemma univariateWorstCase_pos {p : ℝ} (hp : 1 < p) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < univariateWorstCase p x := by
  rw [univariateWorstCase_of_mem (Ioo_subset_Icc_self hx)]; refine mul_pos (by positivity) ?_
  have h1 : x ^ (p + 1) < x :=
    Real.rpow_lt_self_of_lt_one hx.1 hx.2 (by linarith : 1 < p + 1)
  have h2 : (1 - x) ^ (p + 1) < 1 - x :=
    Real.rpow_lt_self_of_lt_one (sub_pos.2 hx.2) (sub_lt_self 1 hx.1) (by linarith : 1 < p + 1)
  linarith

/-- Symmetry `h_1(1 - x) = h_1(x)`. -/
lemma univariateWorstCase_symm (p x : ℝ) :
    univariateWorstCase p (1 - x) = univariateWorstCase p x := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [univariateWorstCase_of_mem ⟨sub_nonneg.2 hx.2, sub_le_self 1 hx.1⟩,
      univariateWorstCase_of_mem hx]; ring_nf
  · rw [univariateWorstCase_of_notMem fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩,
      univariateWorstCase_of_notMem hx]

/-! ### Slice $E_y$, representer $c_y$, and hat spline $s_y$ (Proposition 6) -/

/-- The slice $E_y = \{(a, b) \in \mathbb{D}_1 : a_0 \le y \le b_0\}$ of $\mathbb{D}_1$. -/
def univariateSlice (y : ℝ) : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
  {z ∈ simplexDomain 1 | z.1 0 ≤ y ∧ y ≤ z.2 0}

/-- Membership characterization for `univariateSlice`. -/
@[simp] lemma mem_univariateSlice {y : ℝ} {z : (Fin 1 → ℝ) × (Fin 1 → ℝ)} :
    z ∈ univariateSlice y ↔ z ∈ simplexDomain 1 ∧ z.1 0 ≤ y ∧ y ≤ z.2 0 := Iff.rfl

/-- `univariateSlice y` is measurable. -/
lemma measurableSet_univariateSlice (y : ℝ) : MeasurableSet (univariateSlice y) :=
  (measurableSet_simplexDomain 1).inter ((measurableSet_le ((measurable_pi_apply 0).comp
    measurable_fst) measurable_const).inter (measurableSet_le measurable_const
    ((measurable_pi_apply 0).comp measurable_snd)))

private lemma preimage_univariateSlice_eq {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    pairFin1MeasEquiv ⁻¹' (Icc (0 : ℝ) y ×ˢ Icc y 1) = univariateSlice y := by
  ext z; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, mem_univariateSlice,
    mem_simplexDomain_one_iff]
  exact ⟨fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ ⟨⟨a, b.trans hy.2, hy.1.trans c, d, b.trans c⟩, b, c⟩,
    fun ⟨⟨a, _, _, d, _⟩, b, c⟩ ↦ ⟨⟨a, b⟩, ⟨c, d⟩⟩⟩

private lemma volume_univariateSlice {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    (volume : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ))) (univariateSlice y) =
      ENNReal.ofReal (y * (1 - y)) := by
  rw [← preimage_univariateSlice_eq hy, volume_preserving_pairFin1MeasEquiv.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul hy.1]

/-- The box-representer kernel $c_y(a, b) = \frac{h_1(y)}{y(1 - y)} \mathbf{1}_{E_y}(a, b)$
for $y \in (0, 1)$, and $0$ for $y \notin (0, 1)$. -/
noncomputable def splineRepresenter (p y : ℝ) (z : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : ℝ := by
  classical exact if y ∈ Ioo (0 : ℝ) 1 ∧ z ∈ univariateSlice y then
    univariateWorstCase p y / (y * (1 - y))
  else 0

/-- Indicator characterization of `splineRepresenter`. -/
lemma splineRepresenter_eq_indicator (p y : ℝ) : splineRepresenter p y =
    (univariateSlice y).indicator
      (fun _ ↦ if y ∈ Ioo (0 : ℝ) 1 then univariateWorstCase p y / (y * (1 - y)) else 0) := by
  ext z; classical
  by_cases hy : y ∈ Ioo (0 : ℝ) 1 <;> by_cases hz : z ∈ univariateSlice y <;>
    simp [splineRepresenter, hy, hz]

/-- Indicator characterization of `splineRepresenter` on $(0, 1)$. -/
lemma splineRepresenter_eq_indicator_of_mem_Ioo {p y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    splineRepresenter p y =
      (univariateSlice y).indicator (fun _ ↦ univariateWorstCase p y / (y * (1 - y))) := by
  rw [splineRepresenter_eq_indicator, ite_eq_left_iff.2 fun h ↦ absurd hy h]

/-- Vanishing of `splineRepresenter` outside $(0, 1)$. -/
lemma splineRepresenter_eq_zero_of_notMem_Ioo {p y : ℝ} (hy : y ∉ Ioo (0 : ℝ) 1)
    (z : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : splineRepresenter p y z = 0 := by
  rw [splineRepresenter_eq_indicator, ite_eq_right_iff.2 fun h ↦ absurd h hy]
  by_cases hz : z ∈ univariateSlice y <;> simp [hz]

/-- Pointwise evaluation bound for `splineRepresenter`. -/
lemma abs_splineRepresenter_le (p y : ℝ) (z : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    |splineRepresenter p y z| ≤
      if y ∈ Ioo (0 : ℝ) 1 then |univariateWorstCase p y / (y * (1 - y))| else 0 := by
  by_cases hy : y ∈ Ioo (0 : ℝ) 1
  · rw [ite_eq_left_iff.2 fun h ↦ absurd hy h, splineRepresenter_eq_indicator_of_mem_Ioo hy]
    by_cases hz : z ∈ univariateSlice y <;> simp [hz]
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hy, splineRepresenter_eq_zero_of_notMem_Ioo hy z,
      abs_zero]

/-- The univariate hat-spline interpolation $s_y(x) = (T_1 c_y)(x)$ for $y \in [0, 1]$. -/
noncomputable def splineHat (p y x : ℝ) : ℝ :=
  boxRepOperator 1 (splineRepresenter p y) (fun _ ↦ x)

/-- Unapplied definition lemma for `splineHat`. -/
lemma splineHat_def (p y x : ℝ) :
    splineHat p y x = boxRepOperator 1 (splineRepresenter p y) (fun _ ↦ x) := by
  unfold splineHat; rfl

private lemma boxRepOperator_at_zero (c : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ) :
    boxRepOperator 1 c (fun _ ↦ 0) = 0 := by
  rw [boxRepOperator_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_coord_zero_ne true 0, ae_restrict_mem (measurableSet_simplexDomain 1)]
    with z hz hsd
  simp only [↓reduceIte] at hz; change _ * _ = 0; rw [mul_eq_zero]; right
  refine Set.indicator_of_notMem (fun h ↦ ?_) _
  rw [mem_halfOpenBox, Fin.forall_fin_one] at h
  exact hz (le_antisymm h.1 (mem_simplexDomain_one_iff.1 hsd).1)

private lemma boxRepOperator_at_one (c : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ) :
    boxRepOperator 1 c (fun _ ↦ 1) = 0 := by
  rw [boxRepOperator_def]; refine setIntegral_eq_zero_of_forall_eq_zero fun z hsd ↦ ?_
  rw [mul_eq_zero]; right; refine Set.indicator_of_notMem (fun h ↦ ?_) _
  rw [mem_halfOpenBox, Fin.forall_fin_one] at h
  linarith [(mem_simplexDomain_one_iff.1 hsd).2.2.2.1, h.2]

/-- Non-negativity $s_y(x) \ge 0$ for $p > 1$ and $y \in [0, 1]$. -/
theorem splineHat_nonneg {p : ℝ} (hp : 1 < p) {y x : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    0 ≤ splineHat p y x := by
  rw [splineHat_def, boxRepOperator_def, splineRepresenter_eq_indicator]
  refine setIntegral_nonneg (measurableSet_simplexDomain 1) fun z _ ↦ mul_nonneg ?_
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  refine Set.indicator_nonneg (fun _ _ ↦ ?_) z
  split_ifs
  · exact div_nonneg (univariateWorstCase_nonneg hp y) (mul_nonneg hy.1 (sub_nonneg.2 hy.2))
  · exact le_rfl

/-- Endpoint vanishing $s_y(0) = 0$. -/
theorem splineHat_zero {p : ℝ} (y : ℝ) : splineHat p y 0 = 0 := boxRepOperator_at_zero _

/-- Endpoint vanishing $s_y(1) = 0$. -/
theorem splineHat_one {p : ℝ} (y : ℝ) : splineHat p y 1 = 0 := boxRepOperator_at_one _

private lemma splineHat_zero_left (p x : ℝ) : splineHat p 0 x = 0 := by
  simp_rw [splineHat_def, boxRepOperator_def,
    splineRepresenter_eq_zero_of_notMem_Ioo (p := p) (y := 0) (fun h ↦ lt_irrefl 0 h.1),
    zero_mul, integral_zero]

private lemma splineHat_one_left (p x : ℝ) : splineHat p 1 x = 0 := by
  simp_rw [splineHat_def, boxRepOperator_def,
    splineRepresenter_eq_zero_of_notMem_Ioo (p := p) (y := 1) (fun h ↦ lt_irrefl 1 h.2),
    zero_mul, integral_zero]

private lemma ae_indicator_halfOpenBox_eq_univariateSlice (y : ℝ) :
    ∀ᵐ z ∂(volume.restrict (simplexDomain 1)),
      (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) (fun _ ↦ y) =
        (univariateSlice y).indicator (fun _ ↦ (1 : ℝ)) z := by
  rw [ae_restrict_iff' (measurableSet_simplexDomain 1)]
  filter_upwards [(ae_restrict_iff' (measurableSet_simplexDomain 1)).1
    (ae_coord_zero_ne false y)] with z hz hsd
  have hne : z.2 0 ≠ y := by simpa using hz hsd
  by_cases hmem : z ∈ univariateSlice y
  · have hm := mem_univariateSlice.1 hmem
    rw [Set.indicator_of_mem (mem_halfOpenBox.2 (Fin.forall_fin_one.2
      ⟨hm.2.1, lt_of_le_of_ne hm.2.2 hne.symm⟩)), Set.indicator_of_mem hmem]
  · rw [Set.indicator_of_notMem (fun h ↦ hmem ⟨hsd, (mem_halfOpenBox.1 h 0).1,
      (mem_halfOpenBox.1 h 0).2.le⟩), Set.indicator_of_notMem hmem]

/-- Diagonal interpolation property $s_y(y) = h_1(y)$ for $p > 1$ and $y \in [0, 1]$. -/
theorem splineHat_self {p : ℝ} (hp : 1 < p) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    splineHat p y y = univariateWorstCase p y := by
  rcases eq_or_lt_of_le hy.1 with rfl | hy0; · rw [splineHat_zero, univariateWorstCase_zero hp]
  rcases eq_or_lt_of_le hy.2 with rfl | hy1; · rw [splineHat_one, univariateWorstCase_one hp]
  have hm_pos : 0 < y * (1 - y) := mul_pos hy0 (sub_pos.2 hy1)
  rw [splineHat_def, boxRepOperator_def, integral_congr_ae (by
      filter_upwards [ae_indicator_halfOpenBox_eq_univariateSlice y] with z hz
      rw [hz, splineRepresenter_eq_indicator_of_mem_Ioo ⟨hy0, hy1⟩]
      by_cases h : z ∈ univariateSlice y <;> simp [h] :
      ∀ᵐ z ∂(volume.restrict (simplexDomain 1)), splineRepresenter p y z *
        (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) (fun _ ↦ y) =
        (univariateSlice y).indicator (fun _ ↦ univariateWorstCase p y / (y * (1 - y))) z),
    integral_indicator (measurableSet_univariateSlice y),
    Measure.restrict_restrict (measurableSet_univariateSlice y),
    Set.inter_eq_left.2 (fun _ hz ↦ (mem_univariateSlice.1 hz).1), integral_const, smul_eq_mul,
    Measure.real, Measure.restrict_apply_univ, volume_univariateSlice hy,
    ENNReal.toReal_ofReal hm_pos.le]; field_simp [hm_pos.ne']

/-- $L_q$-membership of the spline representer `splineRepresenter p y`. -/
lemma memLp_splineRepresenter (p y : ℝ) (q : ℝ≥0∞) :
    MemLp (splineRepresenter p y) q (volume.restrict (simplexDomain 1)) :=
  (splineRepresenter_eq_indicator p y).symm ▸ memLp_indicator_const q
    (measurableSet_univariateSlice y).nullMeasurableSet _ (Or.inr (measure_ne_top _ _))

private lemma eLpNorm_indicator_univariateSlice {y c r : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hc : 0 ≤ c) (hr : 0 < r) :
    (eLpNorm ((univariateSlice y).indicator (fun _ ↦ c))
      (ENNReal.ofReal r) (volume.restrict (simplexDomain 1))).toReal =
      c * (y * (1 - y)) ^ (1 / r) := by
  rw [eLpNorm_indicator_const (measurableSet_univariateSlice y).nullMeasurableSet
      (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top,
    Measure.restrict_apply (measurableSet_univariateSlice y),
    Set.inter_eq_left.2 (fun _ hz ↦ (mem_univariateSlice.1 hz).1), volume_univariateSlice hy,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc,
    ENNReal.toReal_ofReal hc, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hy.1 (sub_nonneg.2 hy.2))
      (by positivity), ENNReal.toReal_ofReal (Real.rpow_nonneg
      (mul_nonneg hy.1 (sub_nonneg.2 hy.2)) _)]

private lemma eLpNorm_splineRepresenter {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    (eLpNorm (splineRepresenter p y) q (volume.restrict (simplexDomain 1))).toReal =
      univariateWorstCase p y / (y * (1 - y)) ^ (1 / p) := by
  obtain ⟨_, hqtop, hq1, _, _, hsub⟩ := holderConjugate_real_props hp hpq
  have hM_pos : 0 < y * (1 - y) := mul_pos hy.1 (sub_pos.2 hy.2)
  rw [splineRepresenter_eq_indicator_of_mem_Ioo hy, ← ENNReal.ofReal_toReal hqtop,
    eLpNorm_indicator_univariateSlice (Ioo_subset_Icc_self hy)
      (div_nonneg (univariateWorstCase_nonneg hp y) hM_pos.le) (zero_lt_one.trans hq1),
    div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hM_pos,
    show (-1 : ℝ) + 1 / q.toReal = -(1 / p) by linarith, Real.rpow_neg hM_pos.le,
    ← div_eq_mul_inv, one_div]

/-- Membership $s_y \in F_{1, q}$ for $p > 1$ and $y \in [0, 1]$. -/
theorem inBoxSpace_splineHat {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    InBoxSpace 1 q (fun u : Fin 1 → ℝ ↦ splineHat p y (u 0)) := by
  rw [inBoxSpace_iff, ← ENNReal.ofReal_toReal (holderConjugate_real_props hp hpq).2.1]
  rcases eq_or_lt_of_le hy.1 with rfl | _
  · exact ⟨0, MemLp.zero, fun _ _ ↦ by simp [splineHat_zero_left, boxRepOperator_def]⟩
  rcases eq_or_lt_of_le hy.2 with rfl | _
  · exact ⟨0, MemLp.zero, fun _ _ ↦ by simp [splineHat_one_left, boxRepOperator_def]⟩
  exact ⟨splineRepresenter p y, memLp_splineRepresenter p y _, fun u _ ↦ by
    dsimp only; rw [splineHat_def]; congr 1; ext i; fin_cases i; rfl⟩

private lemma boxNorm_oneDim_eq {q : ℝ≥0∞} {f : (Fin 1 → ℝ) → ℝ} {r₀ : ℝ}
    (hmem : ∃ c, MemLp c q (volume.restrict (simplexDomain 1)) ∧ EqOn f (boxRepOperator 1 c)
      (QMC.unitCube 1) ∧ r₀ = (eLpNorm c q (volume.restrict (simplexDomain 1))).toReal)
    (hlb : ∀ c, MemLp c q (volume.restrict (simplexDomain 1)) → EqOn f (boxRepOperator 1 c)
      (QMC.unitCube 1) → r₀ ≤ (eLpNorm c q (volume.restrict (simplexDomain 1))).toReal) :
    boxNorm 1 q f = r₀ := boxNorm_def 1 q f ▸ le_antisymm
  (csInf_le ⟨0, by rintro r ⟨_, _, _, rfl⟩; exact ENNReal.toReal_nonneg⟩ hmem)
  (le_csInf ⟨r₀, hmem⟩ (by rintro r ⟨c, hcq, heq, rfl⟩; exact hlb c hcq heq))

private lemma boxNorm_zero_eq {q : ℝ≥0∞} {f : (Fin 1 → ℝ) → ℝ} (hf : ∀ u, f u = 0) :
    boxNorm 1 q f = 0 := boxNorm_oneDim_eq
  ⟨0, MemLp.zero, fun _ _ ↦ by simp [hf, boxRepOperator_def], by simp⟩
  fun _ _ _ ↦ ENNReal.toReal_nonneg

/-- Exact box norm $\|s_y\|_{F_{1,q},\mathrm{box}} = \frac{h_1(y)}{(y(1-y))^{1/p}}$
for $y \in (0, 1)$. -/
theorem boxNorm_splineHat {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    boxNorm 1 q (fun u : Fin 1 → ℝ ↦ splineHat p y (u 0)) =
      univariateWorstCase p y / (y * (1 - y)) ^ (1 / p) := by
  refine boxNorm_oneDim_eq ⟨splineRepresenter p y, memLp_splineRepresenter p y q,
    fun u _ ↦ by dsimp only; rw [splineHat_def]; congr 1; ext i; fin_cases i; rfl,
    (eLpNorm_splineRepresenter hp hpq hy).symm⟩ fun c hcq heq ↦ ?_
  have hM_pos : 0 < y * (1 - y) := mul_pos hy.1 (sub_pos.2 hy.2)
  have hholder := abs_integral_mul_le_eLpNorm hp hpq hcq (memLp_indicator_const _
    (measurableSet_univariateSlice y).nullMeasurableSet 1 (Or.inr (measure_ne_top _ _)))
  have heq_y : splineHat p y y = boxRepOperator 1 c (fun _ ↦ y) :=
    heq fun _ _ ↦ Ioo_subset_Icc_self hy
  have heval : univariateWorstCase p y =
      ∫ z in simplexDomain 1, c z * (univariateSlice y).indicator (fun _ ↦ (1 : ℝ)) z := by
    rw [← splineHat_self hp (Ioo_subset_Icc_self hy), heq_y, boxRepOperator_def]
    exact integral_congr_ae (by
      filter_upwards [ae_indicator_halfOpenBox_eq_univariateSlice y] with z hz; rw [hz])
  rw [← heval, abs_of_pos (univariateWorstCase_pos hp hy),
    eLpNorm_indicator_univariateSlice (Ioo_subset_Icc_self hy) zero_le_one
      (zero_lt_one.trans hp), one_mul] at hholder
  rwa [div_le_iff₀ (Real.rpow_pos_of_pos hM_pos _)]

/-- Endpoint box norm $\|s_0\|_{F_{1,q},\mathrm{box}} = 0$. -/
theorem boxNorm_splineHat_zero {p : ℝ} (q : ℝ≥0∞) :
    boxNorm 1 q (fun u : Fin 1 → ℝ ↦ splineHat p 0 (u 0)) = 0 :=
  boxNorm_zero_eq fun u ↦ splineHat_zero_left p (u 0)

/-- Endpoint box norm $\|s_1\|_{F_{1,q},\mathrm{box}} = 0$. -/
theorem boxNorm_splineHat_one {p : ℝ} (q : ℝ≥0∞) :
    boxNorm 1 q (fun u : Fin 1 → ℝ ↦ splineHat p 1 (u 0)) = 0 :=
  boxNorm_zero_eq fun u ↦ splineHat_one_left p (u 0)

/-- Exact box norm of $s_y$ on $[0, 1]$, guarded at the endpoints $y \in \{0, 1\}$. -/
theorem boxNorm_splineHat_of_mem_Icc {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    boxNorm 1 q (fun u : Fin 1 → ℝ ↦ splineHat p y (u 0)) =
      if y ∈ Ioo (0 : ℝ) 1 then univariateWorstCase p y / (y * (1 - y)) ^ (1 / p) else 0 := by
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h.1 (lt_irrefl 0), boxNorm_splineHat_zero]
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h.2 (lt_irrefl 1), boxNorm_splineHat_one]
  rw [ite_eq_left_iff.2 fun h ↦ absurd ⟨hy0, hy1⟩ h]
  exact boxNorm_splineHat hp hpq ⟨hy0, hy1⟩

private lemma integral_Icc_sub_rpow {a c d r : ℝ} (hr : 0 ≤ r) (hcd : c ≤ d) :
    ∫ b in Icc c d, (b - a) ^ r = ((d - a) ^ (r + 1) - (c - a) ^ (r + 1)) / (r + 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun b ↦ (b - a) ^ r) (fun b _ ↦
      (((Real.hasDerivAt_rpow_const (x := b - a) (p := r + 1) (Or.inr (by linarith))).comp b
        ((hasDerivAt_id' b).sub_const a)).div_const (r + 1)).congr_deriv (by
          simp only [show r + 1 - 1 = r by ring]; field_simp [(by linarith : r + 1 ≠ 0)]))
    (((continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr hr).intervalIntegrable c d)]
  simp only [Function.comp_def]; ring

private lemma integral_Icc_const_sub_rpow {u c d r : ℝ} (hr : 0 ≤ r) (hcd : c ≤ d) :
    ∫ a in Icc c d, (u - a) ^ r = ((u - c) ^ (r + 1) - (u - d) ^ (r + 1)) / (r + 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun a ↦ (u - a) ^ r) (fun a _ ↦
      ((((Real.hasDerivAt_rpow_const (x := u - a) (p := r + 1) (Or.inr (by linarith))).comp a
        ((hasDerivAt_id' a).const_sub u)).div_const (r + 1)).neg).congr_deriv (by
          simp only [show r + 1 - 1 = r by ring]; field_simp [(by linarith : r + 1 ≠ 0)]))
    (((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hr).intervalIntegrable c d)]
  simp only [Function.comp_def, Pi.neg_apply]; ring

private lemma integral_univariateSlice_diff_rpow {y r : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hr : 0 ≤ r) :
    ∫ z in univariateSlice y, (z.2 0 - z.1 0) ^ r =
      ((1 : ℝ) ^ (r + 2) - (1 - y) ^ (r + 2) - y ^ (r + 2)) / ((r + 1) * (r + 2)) := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have hr2 : r + 2 ≠ 0 := by linarith
  have hint : IntegrableOn (fun q : ℝ × ℝ ↦ (q.2 - q.1) ^ r) (Icc (0 : ℝ) y ×ˢ Icc y 1) :=
    ((continuous_snd.sub continuous_fst).rpow_const
      (fun _ ↦ Or.inr hr)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [← preimage_univariateSlice_eq (Ioo_subset_Icc_self hy), show ∫ z in pairFin1MeasEquiv ⁻¹'
      (Icc (0 : ℝ) y ×ˢ Icc y 1), (z.2 0 - z.1 0) ^ r = ∫ z in pairFin1MeasEquiv ⁻¹'
      (Icc (0 : ℝ) y ×ˢ Icc y 1), (fun q : ℝ × ℝ ↦ (q.2 - q.1) ^ r) (pairFin1MeasEquiv z) from rfl,
    volume_preserving_pairFin1MeasEquiv.setIntegral_preimage_emb
      pairFin1MeasEquiv.measurableEmbedding (fun q : ℝ × ℝ ↦ (q.2 - q.1) ^ r)
      (Icc (0 : ℝ) y ×ˢ Icc y 1), Measure.volume_eq_prod, setIntegral_prod _ hint,
    setIntegral_congr_fun measurableSet_Icc (fun _ _ ↦ integral_Icc_sub_rpow hr hy.2.le),
    integral_div, integral_sub (Continuous.integrableOn_Icc (by fun_prop))
      (Continuous.integrableOn_Icc (by fun_prop)),
    integral_Icc_const_sub_rpow (by linarith : 0 ≤ r + 1) hy.1.le,
    integral_Icc_const_sub_rpow (by linarith : 0 ≤ r + 1) hy.1.le]
  simp only [sub_zero, sub_self, Real.zero_rpow hr2, show r + 1 + 1 = r + 2 by ring]
  field_simp [hr1, hr2]

/-- Exact integral $\int_0^1 s_y(x) \, dx = \frac{h_1(y)}{2}$ for $p > 1$ and $y \in [0, 1]$. -/
theorem integral_splineHat {p : ℝ} (hp : 1 < p) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..1, splineHat p y x = univariateWorstCase p y / 2 := by
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp [splineHat_zero_left, univariateWorstCase_zero hp]
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · simp [splineHat_one_left, univariateWorstCase_one hp]
  have hM_pos : 0 < y * (1 - y) := mul_pos hy0 (sub_pos.2 hy1)
  rw [intervalIntegral.integral_of_le zero_le_one]
  change ∫ x in Ioc (0 : ℝ) 1, boxRepOperator 1 (splineRepresenter p y) (fun _ ↦ x) = _
  rw [integral_Ioc_boxRepOperator (splineRepresenter_eq_indicator_of_mem_Ioo ⟨hy0, hy1⟩ ▸
      (integrable_const _).indicator (measurableSet_univariateSlice y)),
    splineRepresenter_eq_indicator_of_mem_Ioo ⟨hy0, hy1⟩, show (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      (univariateSlice y).indicator (fun _ ↦ univariateWorstCase p y / (y * (1 - y))) z *
        (z.2 0 - z.1 0)) = (univariateSlice y).indicator (fun z ↦
      (univariateWorstCase p y / (y * (1 - y))) * (z.2 0 - z.1 0)) by
      ext z; by_cases hz : z ∈ univariateSlice y <;> simp [hz],
    integral_indicator (measurableSet_univariateSlice y),
    Measure.restrict_restrict (measurableSet_univariateSlice y),
    Set.inter_eq_left.2 (fun _ hz ↦ (mem_univariateSlice.1 hz).1), integral_const_mul,
    show ∫ z in univariateSlice y, (z.2 0 - z.1 0) = ((1 : ℝ) ^ ((1 : ℝ) + 2) -
      (1 - y) ^ ((1 : ℝ) + 2) - y ^ ((1 : ℝ) + 2)) / (((1 : ℝ) + 1) * ((1 : ℝ) + 2)) by
      simpa using integral_univariateSlice_diff_rpow ⟨hy0, hy1⟩ zero_le_one]
  norm_num; field_simp [hM_pos.ne']; ring

/-! ### Integral and box norm of the univariate worst-case function $h_1$ -/

/-- Exact integral $\int_0^1 h_1(x) \, dx = ((p + 1)(p + 2))^{-1/p}$ for $p > 1$. -/
theorem integral_univariateWorstCase {p : ℝ} (hp : 1 < p) :
    ∫ x in (0 : ℝ)..1, univariateWorstCase p x = ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p) := by
  have hp0 : p ≠ 0 := by linarith
  have hp2 : p + 2 ≠ 0 := by linarith
  set C := ((p + 2) / p) * ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p)
  rw [intervalIntegral.integral_congr fun x hx ↦
    univariateWorstCase_of_mem (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx)]
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ C * (t - t ^ (p + 2) / (p + 2) + (1 - t) ^ (p + 2) / (p + 2)))
        (C * (1 - x ^ (p + 1) - (1 - x) ^ (p + 1))) x := fun x _ ↦ by
    have hd1 := Real.hasDerivAt_rpow_const (x := x) (p := p + 2) (Or.inr (by linarith))
    have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (p + 2)) (-((p + 2) * (1 - x) ^ (p + 1))) x := by
      simpa [Function.comp_def, show p + 2 - 1 = p + 1 by ring] using (Real.hasDerivAt_rpow_const
        (x := 1 - x) (p := p + 2) (Or.inr (by linarith))).comp x ((hasDerivAt_id' x).const_sub 1)
    rw [show p + 2 - 1 = p + 1 by ring] at hd1
    convert (((hasDerivAt_id' x).fun_sub (hd1.div_const (p + 2))).fun_add
      (hd2.div_const (p + 2))).const_mul C using 1; field_simp [hp2]; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ C * (1 - x ^ (p + 1) - (1 - x) ^ (p + 1)))
      volume 0 1 := (continuous_const.mul ((continuous_const.sub (continuous_id.rpow_const fun _ ↦
    Or.inr (by linarith))).sub ((continuous_const.sub continuous_id).rpow_const fun _ ↦
      Or.inr (by linarith)))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp [Real.zero_rpow hp2]; dsimp only [C]; field_simp [hp0, hp2]; ring

private noncomputable def worstCaseRepresenter1 (p : ℝ) : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ :=
  (simplexDomain 1).indicator
    (fun z ↦ ((p + 1) * (p + 2)) ^ ((p - 1) / p) * (z.2 0 - z.1 0) ^ (p - 1))

private lemma integral_simplexDomain_diff_rpow {r : ℝ} (hr : 0 < r) :
    ∫ z in simplexDomain 1, (z.2 0 - z.1 0) ^ r = 1 / ((r + 1) * (r + 2)) := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have hr2 : r + 2 ≠ 0 := by linarith
  have hrew : ∫ z in simplexDomain 1, (z.2 0 - z.1 0) ^ r =
      ∫ z in pairFin1MeasEquiv ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
        (fun q : ℝ × ℝ ↦ (max (q.2 - q.1) 0) ^ r) (pairFin1MeasEquiv z) := by
    rw [← integral_indicator (measurableSet_simplexDomain 1), ← integral_indicator
      ((measurableSet_Icc.prod measurableSet_Icc).preimage pairFin1MeasEquiv.measurable)]
    congr 1; ext z; by_cases hz : z ∈ simplexDomain 1
    · have hm := mem_simplexDomain_one_iff.1 hz
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem (Set.mem_preimage.2 (show
          pairFin1MeasEquiv z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from
            ⟨⟨hm.1, hm.2.1⟩, hm.2.2.1, hm.2.2.2.1⟩)),
        pairFin1MeasEquiv_apply]
      dsimp only
      rw [max_eq_left (sub_nonneg.2 hm.2.2.2.2)]
    · rw [Set.indicator_of_notMem hz]
      by_cases hq : pairFin1MeasEquiv z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
      · have hlt : z.2 0 - z.1 0 ≤ 0 := by
          by_contra! hgt; exact hz (mem_simplexDomain_one_iff.2
            ⟨hq.1.1, hq.1.2, hq.2.1, hq.2.2, by linarith⟩)
        rw [Set.indicator_of_mem (Set.mem_preimage.2 hq), pairFin1MeasEquiv_apply]
        dsimp only
        rw [max_eq_right hlt, Real.zero_rpow hr.ne']
      · rw [Set.indicator_of_notMem (mt Set.mem_preimage.1 hq)]
  have hint : IntegrableOn (fun q : ℝ × ℝ ↦ (max (q.2 - q.1) 0) ^ r)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := (((continuous_snd.sub continuous_fst).max
    continuous_const).rpow_const (fun _ ↦ Or.inr hr.le)).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)
  have hinner : ∀ a ∈ Icc (0 : ℝ) 1,
      ∫ b in Icc (0 : ℝ) 1, (max (b - a) 0) ^ r = (1 - a) ^ (r + 1) / (r + 1) := fun a ha ↦ by
    have hind : (fun b : ℝ ↦ (max (b - a) 0) ^ r) = (Ici a).indicator (fun b ↦ (b - a) ^ r) := by
      ext b; by_cases h : a ≤ b
      · rw [Set.indicator_of_mem (mem_Ici.2 h), max_eq_left (sub_nonneg.2 h)]
      · rw [Set.indicator_of_notMem (mt mem_Ici.1 h), max_eq_right (by linarith),
          Real.zero_rpow hr.ne']
    rw [hind, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      show Ici a ∩ Icc (0 : ℝ) 1 = Icc a 1 by
        ext x; exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ha.1.trans h.1, h.2⟩⟩,
      integral_Icc_sub_rpow hr.le ha.2, sub_self, Real.zero_rpow hr1, sub_zero]
  rw [hrew, volume_preserving_pairFin1MeasEquiv.setIntegral_preimage_emb
      pairFin1MeasEquiv.measurableEmbedding (fun q : ℝ × ℝ ↦ (max (q.2 - q.1) 0) ^ r)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), Measure.volume_eq_prod, setIntegral_prod _ hint,
    setIntegral_congr_fun measurableSet_Icc hinner, integral_div, integral_Icc_const_sub_rpow
      (by linarith : 0 ≤ r + 1) zero_le_one, sub_zero, sub_self, show r + 1 + 1 = r + 2 by ring,
    Real.zero_rpow hr2, sub_zero, Real.one_rpow, div_div]
  ring

private lemma memLp_worstCaseRepresenter1 {p : ℝ} (hp : 1 < p) (q : ℝ≥0∞) :
    MemLp (worstCaseRepresenter1 p) q (volume.restrict (simplexDomain 1)) := by
  refine MemLp.of_bound ((continuous_const.mul (((continuous_apply (0 : Fin 1)).comp
    continuous_snd).sub ((continuous_apply (0 : Fin 1)).comp continuous_fst) |>.rpow_const
    fun _ ↦ Or.inr (by linarith : 0 ≤ p - 1))).aestronglyMeasurable.indicator
    (measurableSet_simplexDomain 1)) (((p + 1) * (p + 2)) ^ ((p - 1) / p)) ?_
  rw [ae_restrict_iff' (measurableSet_simplexDomain 1)]; filter_upwards with z hz
  simp only [worstCaseRepresenter1, Set.indicator_of_mem hz]; rw [mem_simplexDomain_one_iff] at hz
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (sub_nonneg.2 hz.2.2.2.2) _))]
  nlinarith [Real.rpow_le_one (sub_nonneg.2 hz.2.2.2.2) (by linarith [hz.1, hz.2.2.1])
    (by linarith : 0 ≤ p - 1),
    Real.rpow_nonneg (by positivity : 0 ≤ (p + 1) * (p + 2)) ((p - 1) / p)]

private lemma eLpNorm_toReal_eq_rpow_integral {f : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ} {r : ℝ}
    (hr : 0 < r) (hf : MemLp f (ENNReal.ofReal r) (volume.restrict (simplexDomain 1))) :
    (eLpNorm f (ENNReal.ofReal r) (volume.restrict (simplexDomain 1))).toReal =
      (∫ z in simplexDomain 1, ‖f z‖ ^ r) ^ (1 / r) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le, show (∫⁻ z in simplexDomain 1,
      ‖f z‖ₑ ^ r) = ∫⁻ z in simplexDomain 1, ‖‖f z‖ ^ r‖ₑ from lintegral_congr fun z ↦ by
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg
          (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le], ← ENNReal.toReal_rpow,
    ← integral_norm_eq_lintegral_eNorm
      (hf.aestronglyMeasurable.norm.aemeasurable.pow_const r).aestronglyMeasurable]
  congr 1; exact setIntegral_congr_fun (measurableSet_simplexDomain 1) fun _ _ ↦
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)

private lemma eLpNorm_worstCaseRepresenter1 {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) :
    (eLpNorm (worstCaseRepresenter1 p) q (volume.restrict (simplexDomain 1))).toReal = 1 := by
  obtain ⟨_, hqtop, hq1, _, hprod, _⟩ := holderConjugate_real_props hp hpq
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [← ENNReal.ofReal_toReal hqtop, eLpNorm_toReal_eq_rpow_integral (zero_lt_one.trans hq1)
      (by simpa [ENNReal.ofReal_toReal hqtop] using memLp_worstCaseRepresenter1 hp q),
    show ∫ z in simplexDomain 1, ‖worstCaseRepresenter1 p z‖ ^ q.toReal =
      ∫ z in simplexDomain 1, ((p + 1) * (p + 2)) * (z.2 0 - z.1 0) ^ p from
      setIntegral_congr_fun (measurableSet_simplexDomain 1) fun z hz ↦ by
        simp only [worstCaseRepresenter1, Set.indicator_of_mem hz]
        rw [mem_simplexDomain_one_iff] at hz
        have h1 : 0 ≤ ((p + 1) * (p + 2)) ^ ((p - 1) / p) := Real.rpow_nonneg (by positivity) _
        have h2 : 0 ≤ (z.2 0 - z.1 0) ^ (p - 1) := Real.rpow_nonneg (sub_nonneg.2 hz.2.2.2.2) _
        rw [Real.norm_of_nonneg (mul_nonneg h1 h2), Real.mul_rpow h1 h2,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (sub_nonneg.2 hz.2.2.2.2),
          show (p - 1) / p * q.toReal = 1 by rw [div_mul_eq_mul_div, hprod, div_self hp0.ne'],
          hprod, Real.rpow_one],
    integral_const_mul, integral_simplexDomain_diff_rpow hp0,
    mul_one_div_cancel (by positivity : (p + 1) * (p + 2) ≠ 0), Real.one_rpow]

private lemma boxRepOperator_worstCaseRepresenter1 {p : ℝ} (hp : 1 < p) {u : Fin 1 → ℝ}
    (hu : u ∈ QMC.unitCube 1) :
    boxRepOperator 1 (worstCaseRepresenter1 p) u = univariateWorstCase p (u 0) := by
  have hx : u 0 ∈ Icc (0 : ℝ) 1 := hu 0 (Set.mem_univ _)
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rw [show u = fun _ ↦ 0 by ext i; fin_cases i; exact hx0.symm, boxRepOperator_at_zero]
    exact (univariateWorstCase_zero hp).symm
  rcases eq_or_lt_of_le hx.2 with hx1 | hx1
  · rw [show u = fun _ ↦ 1 by ext i; fin_cases i; exact hx1, boxRepOperator_at_one]
    exact (univariateWorstCase_one hp).symm
  rw [boxRepOperator_def, univariateWorstCase_of_mem hx]
  have hae0 := ae_indicator_halfOpenBox_eq_univariateSlice (u 0)
  rw [show (fun _ : Fin 1 ↦ u 0) = u by ext i; fin_cases i; rfl] at hae0
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p + 1 ≠ 0 := by linarith
  rw [integral_congr_ae (by
      filter_upwards [hae0] with z hz; rw [hz]
      by_cases hmem : z ∈ univariateSlice (u 0)
      · simp [worstCaseRepresenter1, hmem, hmem.1]
      · simp [worstCaseRepresenter1, hmem] :
      ∀ᵐ z ∂(volume.restrict (simplexDomain 1)),
        worstCaseRepresenter1 p z * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) u =
          (univariateSlice (u 0)).indicator
            (fun z ↦ ((p + 1) * (p + 2)) ^ ((p - 1) / p) * (z.2 0 - z.1 0) ^ (p - 1)) z),
    integral_indicator (measurableSet_univariateSlice (u 0)),
    Measure.restrict_restrict (measurableSet_univariateSlice (u 0)),
    Set.inter_eq_left.2 (fun _ hz ↦ (mem_univariateSlice.1 hz).1), integral_const_mul,
    integral_univariateSlice_diff_rpow ⟨hx0, hx1⟩ (by linarith : 0 ≤ p - 1),
    show p - 1 + 1 = p by ring, show p - 1 + 2 = p + 1 by ring, Real.one_rpow,
    show (p - 1) / p = 1 + -(1 : ℝ) / p by field_simp [hp0]; ring,
    Real.rpow_add (by positivity), Real.rpow_one]
  field_simp [hp0, hp1]; ring

/-- Membership $h_1 \in F_{1, q}$ for $p > 1$. -/
theorem inBoxSpace_univariateWorstCase {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) :
    InBoxSpace 1 q (fun u : Fin 1 → ℝ ↦ univariateWorstCase p (u 0)) := by
  rw [inBoxSpace_iff, ← ENNReal.ofReal_toReal (holderConjugate_real_props hp hpq).2.1]
  exact ⟨worstCaseRepresenter1 p, memLp_worstCaseRepresenter1 hp _,
    fun _ hu ↦ (boxRepOperator_worstCaseRepresenter1 hp hu).symm⟩

/-- Unit box norm $\|h_1\|_{F_{1,q},\mathrm{box}} = 1$ for $p > 1$. -/
theorem boxNorm_univariateWorstCase {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) :
    boxNorm 1 q (fun u : Fin 1 → ℝ ↦ univariateWorstCase p (u 0)) = 1 := by
  obtain ⟨_, hqtop, hq1, _, _, _⟩ := holderConjugate_real_props hp hpq
  refine boxNorm_oneDim_eq ⟨worstCaseRepresenter1 p, memLp_worstCaseRepresenter1 hp q,
    fun _ hu ↦ (boxRepOperator_worstCaseRepresenter1 hp hu).symm,
    (eLpNorm_worstCaseRepresenter1 hp hpq).symm⟩ fun c hcq heq ↦ ?_
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hw_lp : MemLp (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2 0 - z.1 0) (ENNReal.ofReal p)
      (volume.restrict (simplexDomain 1)) := by
    refine MemLp.of_bound (((continuous_apply (0 : Fin 1)).comp continuous_snd).sub
      ((continuous_apply (0 : Fin 1)).comp continuous_fst)).aestronglyMeasurable 1 ?_
    rw [ae_restrict_iff' (measurableSet_simplexDomain 1)]; filter_upwards with z hsd
    rw [mem_simplexDomain_one_iff] at hsd
    rw [Real.norm_of_nonneg (sub_nonneg.2 hsd.2.2.2.2)]; linarith [hsd.1, hsd.2.2.1]
  have hholder := abs_integral_mul_le_eLpNorm hp hpq hcq hw_lp
  rw [← integral_Ioc_boxRepOperator (hcq.integrable
      (by simpa using (ENNReal.ofReal_le_iff_le_toReal hqtop).2 hq1.le)),
    ← show ∫ x in (0 : ℝ)..1, univariateWorstCase p x =
      ∫ x in Ioc (0 : ℝ) 1, boxRepOperator 1 c (fun _ ↦ x) by
        rw [intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_congr_fun measurableSet_Ioc
          fun _ hx ↦ heq fun _ _ ↦ Ioc_subset_Icc_self hx,
    integral_univariateWorstCase hp, eLpNorm_toReal_eq_rpow_integral hp0 hw_lp,
    show ∫ z in simplexDomain 1, ‖z.2 0 - z.1 0‖ ^ p = ∫ z in simplexDomain 1, (z.2 0 - z.1 0) ^ p
      from setIntegral_congr_fun (measurableSet_simplexDomain 1) fun z hsd ↦ by
        rw [mem_simplexDomain_one_iff] at hsd; rw [Real.norm_of_nonneg (sub_nonneg.2 hsd.2.2.2.2)],
    integral_simplexDomain_diff_rpow hp0, one_div, ← Real.rpow_neg_one, ← Real.rpow_mul
      (by positivity), show (-1 : ℝ) * (1 / p) = -(1 : ℝ) / p by ring,
    abs_of_pos (by positivity)] at hholder
  nlinarith [show 0 < ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p) by positivity]

end Papers.arxiv_2602_19760
