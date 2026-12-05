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

public import Papers.arxiv_2602_19760.MixedDeriv

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Equivalence of Box and Mixed Sobolev Norms on $F_{d,q}$

Formalizes Remark 3 and Appendix A of Novak and Pillichshammer (`arXiv:2602.19760`,
`tractvscurse_v7.tex`): the mixed Sobolev norm $\|f\|_{F_{d,q},\mathrm{mix}}$,
well-definedness independent of representer, canonical inverse representer $c_g$, the norm
equivalence $2^{-d} \|f\|_{F_{d,q},\mathrm{mix}} \le \|f\|_{F_{d,q},\mathrm{box}} \le 2^d
\|f\|_{F_{d,q},\mathrm{mix}}$, the RKHS kernel $K_d^{\mathrm{mix}}$, and equality for $q = 2$.

## Main declarations

- `Papers.arxiv_2602_19760.mixedSobolevNorm`: Mixed Sobolev norm
  $\|f\|_{F_{d,q},\mathrm{mix}}$.
- `Papers.arxiv_2602_19760.mixedSobolevNorm_eq_eLpNorm_mixedDerivFromRep`: Invariance of the
  mixed Sobolev norm under choice of $L_q(\mathbb{D}_d)$ representer for $1 \le q \le \infty$.
- `Papers.arxiv_2602_19760.mixedSobolevNorm_le_two_pow_mul_boxNorm`: Left inequality of
  Remark 3, $2^{-d} \|f\|_{F_{d,q},\mathrm{mix}} \le \|f\|_{F_{d,q},\mathrm{box}}$.
- `Papers.arxiv_2602_19760.canonicalRepresenter`: Canonical inverse representer $c_g$.
- `Papers.arxiv_2602_19760.eLpNorm_canonicalRepresenter_le`: Bound
  $\|c_g\|_{L_q(\mathbb{D}_d)} \le 2^d \|g\|_{L_q([0,1]^d)}$.
- `Papers.arxiv_2602_19760.boxRepOperator_canonicalRepresenter`: Reproduction identity
  $T_d(c_{Df}) = T_d c$ on $[0,1]^d$.
- `Papers.arxiv_2602_19760.boxNorm_le_two_pow_mul_mixedSobolevNorm`: Right inequality of
  Remark 3, $\|f\|_{F_{d,q},\mathrm{box}} \le 2^d \|f\|_{F_{d,q},\mathrm{mix}}$.
- `Papers.arxiv_2602_19760.rkhsMixKernel`,
  `Papers.arxiv_2602_19760.boxNorm_eq_mixedSobolevNorm_two`:
  Reproducing kernel $K_d^{\mathrm{mix}}$ and equality of norms for $q = 2$.

## Source correspondence

- `tractvscurse_v7.tex` (`arXiv:2602.19760`), Remark 3 and Appendix A.
-/

public section

namespace Papers.arxiv_2602_19760

open MeasureTheory Set
open scoped ENNReal

/-! ### Mixed Sobolev norm, well-definedness, and left norm-equivalence inequality -/

/-- The mixed Sobolev norm $\|f\|_{F_{d,q},\mathrm{mix}} = \|Df\|_{L_q([0,1]^d)}$ defined via
representers $c \in L_q(\mathbb{D}_d)$ with $f = T_d c$ on $[0,1]^d$. -/
noncomputable def mixedSobolevNorm (d : ℕ) (q : ℝ≥0∞) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ,
    MemLp c q (volume.restrict (simplexDomain d)) ∧
      EqOn f (boxRepOperator d c) (QMC.unitCube d) ∧
        r = (eLpNorm (mixedDerivFromRep d c) q (volume.restrict (QMC.unitCube d))).toReal}

/-- Unapplied definition lemma for `mixedSobolevNorm`. -/
lemma mixedSobolevNorm_def (d : ℕ) (q : ℝ≥0∞) (f : (Fin d → ℝ) → ℝ) :
    mixedSobolevNorm d q f =
      sInf {r : ℝ | ∃ c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ,
        MemLp c q (volume.restrict (simplexDomain d)) ∧
          EqOn f (boxRepOperator d c) (QMC.unitCube d) ∧
            r = (eLpNorm (mixedDerivFromRep d c) q (volume.restrict (QMC.unitCube d))).toReal} := by
  unfold mixedSobolevNorm; rfl

private lemma bddBelow_norm_set {d : ℕ} {q : ℝ≥0∞} (f : (Fin d → ℝ) → ℝ)
    (N : ((Fin d → ℝ) × (Fin d → ℝ) → ℝ) → ℝ≥0∞) :
    BddBelow {r : ℝ | ∃ c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ, MemLp c q
      (volume.restrict (simplexDomain d)) ∧ EqOn f (boxRepOperator d c) (QMC.unitCube d) ∧
      r = (N c).toReal} :=
  ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact ENNReal.toReal_nonneg⟩

/-- For any $q \in [1, \infty]$ and any representer $c \in L_q(\mathbb{D}_d)$ with
$f = T_d c$ on $[0,1]^d$, $\|f\|_{F_{d,q},\mathrm{mix}} = \|Df\|_{L_q([0,1]^d)}$. -/
theorem mixedSobolevNorm_eq_eLpNorm_mixedDerivFromRep {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : (Fin d → ℝ) → ℝ} {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ}
    (hc : MemLp c q (volume.restrict (simplexDomain d)))
    (heq : EqOn f (boxRepOperator d c) (QMC.unitCube d)) :
    mixedSobolevNorm d q f =
      (eLpNorm (mixedDerivFromRep d c) q (volume.restrict (QMC.unitCube d))).toReal := by
  rw [mixedSobolevNorm_def]
  refine le_antisymm (csInf_le (bddBelow_norm_set f _) ⟨c, hc, heq, rfl⟩)
    (le_csInf ⟨_, c, hc, heq, rfl⟩ ?_)
  rintro r ⟨c', hc', heq', rfl⟩
  have heq_op : EqOn (boxRepOperator d c) (boxRepOperator d c') (QMC.unitCube d) :=
    fun x hx ↦ (heq hx).symm.trans (heq' hx)
  exact le_of_eq (congrArg ENNReal.toReal
    (eLpNorm_congr_ae (mixedDerivFromRep_ae_eq_of_eqOn hq hc hc' heq_op)))

/-- Left norm-equivalence inequality
$2^{-d} \|f\|_{F_{d,q},\mathrm{mix}} \le \|f\|_{F_{d,q},\mathrm{box}}$ (Remark 3). -/
theorem mixedSobolevNorm_le_two_pow_mul_boxNorm {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : (Fin d → ℝ) → ℝ} (hf : InBoxSpace d q f) :
    mixedSobolevNorm d q f ≤ (2 : ℝ) ^ d * boxNorm d q f := by
  rw [mixedSobolevNorm_def, boxNorm_def]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [← div_le_iff₀' h2pos]
  refine le_csInf (let ⟨c, hc, heq⟩ := hf; ⟨_, c, hc, heq, rfl⟩) ?_
  rintro r ⟨c, hc, heq, rfl⟩; rw [div_le_iff₀' h2pos]
  exact (csInf_le (bddBelow_norm_set f _) ⟨c, hc, heq, rfl⟩).trans
    (eLpNorm_mixedDerivFromRep_le hq hc)

/-! ### Canonical inverse representer $c_g$ and right norm-equivalence inequality -/

/-- Canonical inverse representer
$c_g(\boldsymbol{a},\boldsymbol{b}) = \sum_{u \subseteq [d]} (-1)^{d - |u|}
g(\boldsymbol{a}_u, \boldsymbol{b}_{u^c})$ (Appendix A). -/
noncomputable def canonicalRepresenter (d : ℕ) (g : (Fin d → ℝ) → ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  ∑ u : Finset (Fin d), (-1 : ℝ) ^ (d - u.card) * g (spliceVec u z.1 z.2)

/-- Unapplied definition lemma for `canonicalRepresenter`. -/
lemma canonicalRepresenter_def (d : ℕ) (g : (Fin d → ℝ) → ℝ)
    (z : (Fin d → ℝ) × (Fin d → ℝ)) :
    canonicalRepresenter d g z =
      ∑ u : Finset (Fin d), (-1 : ℝ) ^ (d - u.card) * g (spliceVec u z.1 z.2) := by
  unfold canonicalRepresenter; rfl

private lemma eLpNorm_spliceVec_le {d : ℕ} {q : ℝ≥0∞} (u : Finset (Fin d))
    {g : (Fin d → ℝ) → ℝ} (hg : MemLp g q (volume.restrict (QMC.unitCube d))) :
    eLpNorm (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ g (spliceVec u z.1 z.2)) q
      (volume.restrict (simplexDomain d)) ≤ eLpNorm g q (volume.restrict (QMC.unitCube d)) := by
  have hmp := (measurePreserving_swapCoordPairs u).restrict_preimage_emb
    (swapCoordPairs u).measurableEmbedding (simplexDomain d)
  rw [preimage_swapCoordPairs_simplexDomain u] at hmp
  have hcomp : ((fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ g (spliceVec u z.1 z.2)) ∘
      swapCoordPairs u) = fun w : (Fin d → ℝ) × (Fin d → ℝ) ↦ g w.1 := funext fun w ↦ by
    dsimp only [Function.comp_apply, swapCoordPairs_apply]
    congr 1; ext j; by_cases hj : j ∈ u <;> simp [hj]
  have : IsProbabilityMeasure (volume.restrict (QMC.unitCube d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact QMC.volume_unitCube d⟩
  have hfst := measurePreserving_fst (μ := volume.restrict (QMC.unitCube d))
    (ν := volume.restrict (QMC.unitCube d))
  have hsub : volume.restrict (fiberRegion u) ≤
      (volume.restrict (QMC.unitCube d)).prod (volume.restrict (QMC.unitCube d)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact Measure.restrict_mono (fiberRegion_subset_prod u) le_rfl
  have ha : AEStronglyMeasurable ((fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ g (spliceVec u z.1 z.2)) ∘
      swapCoordPairs u) (volume.restrict (fiberRegion u)) := by
    rw [hcomp]
    exact (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      hfst.quasiMeasurePreserving).mono_measure hsub
  rw [← hmp.map_eq, eLpNorm_map_measure
    ((swapCoordPairs u).measurableEmbedding.aestronglyMeasurable_map_iff.2 ha)
    (swapCoordPairs u).measurable.aemeasurable, hcomp]
  exact (eLpNorm_mono_measure _ hsub).trans_eq
    (eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hfst)

private lemma memLp_spliceVec {d : ℕ} {q : ℝ≥0∞} (u : Finset (Fin d))
    {g : (Fin d → ℝ) → ℝ} (hg : MemLp g q (volume.restrict (QMC.unitCube d))) :
    MemLp (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ g (spliceVec u z.1 z.2)) q
      (volume.restrict (simplexDomain d)) :=
  memLp_iff.2 ((eLpNorm_spliceVec_le u hg).trans_lt hg.eLpNorm_lt_top)

private lemma memLp_canonicalRepresenter {d : ℕ} {q : ℝ≥0∞}
    {g : (Fin d → ℝ) → ℝ} (hg : MemLp g q (volume.restrict (QMC.unitCube d))) :
    MemLp (canonicalRepresenter d g) q (volume.restrict (simplexDomain d)) :=
  (show canonicalRepresenter d g = ∑ u : Finset (Fin d), ((-1 : ℝ) ^ (d - u.card)) •
      fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ g (spliceVec u z.1 z.2) from
    funext fun _ ↦ by simp [canonicalRepresenter_def, smul_eq_mul]) ▸
    memLp_signed_sum (fun u ↦ d - u.card) fun u ↦ memLp_spliceVec u hg

/-- $L_q$-norm bound $\|c_g\|_{L_q(\mathbb{D}_d)} \le 2^d \|g\|_{L_q([0,1]^d)}$
(Appendix A, line 616). -/
theorem eLpNorm_canonicalRepresenter_le {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {g : (Fin d → ℝ) → ℝ} (hg : MemLp g q (volume.restrict (QMC.unitCube d))) :
    (eLpNorm (canonicalRepresenter d g) q (volume.restrict (simplexDomain d))).toReal ≤
      (2 : ℝ) ^ d * (eLpNorm g q (volume.restrict (QMC.unitCube d))).toReal :=
  (show canonicalRepresenter d g = ∑ u : Finset (Fin d), ((-1 : ℝ) ^ (d - u.card)) •
      fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ g (spliceVec u z.1 z.2) from
    funext fun _ ↦ by simp [canonicalRepresenter_def, smul_eq_mul]) ▸
    eLpNorm_signed_sum_le hq (fun u ↦ d - u.card) (fun u ↦ memLp_spliceVec u hg)
      fun u ↦ ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (eLpNorm_spliceVec_le u hg)

private noncomputable def coordKernel {d : ℕ} (u : Finset (Fin d)) (x t : Fin d → ℝ)
    (j : Fin d) : ℝ :=
  if j ∈ u then (if t j ≤ x j then 1 - x j else 0) else (if x j < t j then x j else 0)

private lemma measurable_coordKernel {d : ℕ} (u : Finset (Fin d)) (x : Fin d → ℝ) :
    Measurable (fun t : Fin d → ℝ ↦ ∏ j : Fin d, coordKernel u x t j) := by
  refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
  by_cases hj : j ∈ u <;> simp only [coordKernel, hj, ↓reduceIte]
  · exact measurable_const.ite (measurableSet_le (measurable_pi_apply j) measurable_const)
      measurable_const
  · exact measurable_const.ite (measurableSet_lt measurable_const (measurable_pi_apply j))
      measurable_const

private lemma norm_prod_coordKernel_le_one {d : ℕ} (u : Finset (Fin d))
    {x : Fin d → ℝ} (hx : x ∈ QMC.unitCube d) (t : Fin d → ℝ) :
    ‖∏ j : Fin d, coordKernel u x t j‖ ≤ 1 := by
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
  have hxj := hx j (mem_univ j); simp only [mem_Icc] at hxj
  by_cases hj : j ∈ u <;> simp only [coordKernel, hj, ↓reduceIte] <;> split_ifs <;>
    rw [abs_of_nonneg (by linarith)] <;> linarith

private lemma integral_fiberRegion_halfOpenBox {d : ℕ} (u : Finset (Fin d))
    {g : (Fin d → ℝ) → ℝ} (hg : IntegrableOn g (QMC.unitCube d) volume)
    {x : Fin d → ℝ} (hx : x ∈ QMC.unitCube d) :
    (∫ z in simplexDomain d,
      g (spliceVec u z.1 z.2) * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x) =
      ∫ t in QMC.unitCube d, g t * ∏ j : Fin d, coordKernel u x t j := by
  have hemp := (measurePreserving_swapCoordPairs u).setIntegral_preimage_emb
    (swapCoordPairs u).measurableEmbedding (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      g (spliceVec u z.1 z.2) * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x)
    (simplexDomain d)
  rw [preimage_swapCoordPairs_simplexDomain u] at hemp
  rw [← hemp, ← integral_indicator (measurableSet_fiberRegion u), Measure.volume_eq_prod]
  let indS : Fin d → ℝ → ℝ := fun j r ↦
    (if j ∈ u then Ioc (x j) 1 else Icc 0 (x j)).indicator (fun _ ↦ (1 : ℝ)) r
  let indT : Fin d → ℝ → ℝ := fun j r ↦
    if j ∈ u then (if r ≤ x j then 1 else 0) else (if x j < r then 1 else 0)
  let f1d : Fin d → ℝ → ℝ → ℝ := fun j t_j s_j ↦ indS j s_j * indT j t_j
  let G : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun w ↦
    ((QMC.unitCube d).indicator g w.1) * ∏ j : Fin d, f1d j (w.1 j) (w.2 j)
  have hf1d_one : ∀ (j : Fin d) {t_j s_j : ℝ}, 0 ≤ t_j → t_j ≤ 1 → f1d j t_j s_j = 1 →
      s_j ∈ Icc 0 1 ∧ (if j ∈ u then t_j ∈ Icc 0 s_j else t_j ∈ Icc s_j 1) ∧
        (if j ∈ u then t_j ≤ x j ∧ x j < s_j else s_j ≤ x j ∧ x j < t_j) := by
    intro j t_j s_j ht0 ht1 h1; have hxj := hx j (mem_univ j); simp only [mem_Icc] at hxj
    by_cases hj : j ∈ u <;> simp only [f1d, indS, indT, hj, ↓reduceIte] at h1 ⊢
    · have hs : s_j ∈ Ioc (x j) 1 := by by_contra h; simp [h] at h1
      have ht : t_j ≤ x j := by by_contra h; simp [h] at h1
      exact ⟨⟨hxj.1.trans hs.1.le, hs.2⟩, ⟨ht0, ht.trans hs.1.le⟩, ⟨ht, hs.1⟩⟩
    · have hs : s_j ∈ Icc 0 (x j) := by by_contra h; simp [h] at h1
      have ht : x j < t_j := by by_contra h; simp [h] at h1
      exact ⟨⟨hs.1, hs.2.trans hxj.2⟩, ⟨hs.2.trans ht.le, ht1⟩, ⟨hs.2, ht⟩⟩
  have hG_eq : (fiberRegion u).indicator (fun w : (Fin d → ℝ) × (Fin d → ℝ) ↦
      g (spliceVec u (swapCoordPairs u w).1 (swapCoordPairs u w).2) *
        (halfOpenBox (swapCoordPairs u w).1 (swapCoordPairs u w).2).indicator
          (fun _ ↦ (1 : ℝ)) x) = G := by
    ext ⟨t, s⟩; dsimp only [G]
    have hsp1 : spliceVec u (swapCoordPairs u (t, s)).1 (swapCoordPairs u (t, s)).2 = t := by
      ext j; by_cases hj : j ∈ u <;> simp [hj]
    by_cases hts : (t, s) ∈ fiberRegion u ∧
        x ∈ halfOpenBox (swapCoordPairs u (t, s)).1 (swapCoordPairs u (t, s)).2
    · obtain ⟨hfr, hx_box⟩ := hts
      rw [mem_fiberRegion] at hfr
      obtain ⟨hs_cube, ht_fib⟩ := hfr
      rw [indicator_of_mem (mem_fiberRegion.2 ⟨hs_cube, ht_fib⟩ : (t, s) ∈ fiberRegion u), hsp1,
        indicator_of_mem hx_box, indicator_of_mem (fiberCube_subset_unitCube u hs_cube ht_fib),
        mul_one, Finset.prod_eq_one fun j _ ↦ ?_, mul_one]
      have hboxj := hx_box j
      by_cases hj : j ∈ u <;>
        simp only [f1d, indS, indT, hj, ↓reduceIte, swapCoordPairs_apply, spliceVec_apply]
          at hboxj ⊢
      · simp [show s j ∈ Ioc (x j) 1 from ⟨hboxj.2, (hs_cube j (mem_univ j)).2⟩, hboxj.1]
      · simp [show s j ∈ Icc 0 (x j) from ⟨(hs_cube j (mem_univ j)).1, hboxj.1⟩, hboxj.2]
    · refine Eq.trans (indicator_apply_eq_zero.2 fun h1 ↦
        mul_eq_zero_of_right _ (indicator_of_notMem (fun h2 ↦ hts ⟨h1, h2⟩) _)) ?_; symm
      by_cases ht_cube : t ∈ QMC.unitCube d
      · rw [indicator_of_mem ht_cube]
        by_cases hprod0 : (∏ j : Fin d, f1d j (t j) (s j)) = 0
        · rw [hprod0, mul_zero]
        · exfalso; rw [Finset.prod_eq_zero_iff] at hprod0; push Not at hprod0
          have hmem := fun j ↦ hf1d_one j (s_j := s j) (ht_cube j (mem_univ j)).1
            (ht_cube j (mem_univ j)).2 (by
              have hne := hprod0 j (Finset.mem_univ j)
              by_cases hj : j ∈ u <;> simp only [f1d, indS, indT, hj, ↓reduceIte,
                indicator_apply] at hne ⊢ <;> split_ifs at hne <;> simp_all)
          refine hts ⟨mem_fiberRegion.2 ⟨fun j _ ↦ (hmem j).1,
            mem_fiberCube.2 fun j ↦ (hmem j).2.1⟩, fun j ↦ ?_⟩
          have hm := (hmem j).2.2
          by_cases hj : j ∈ u <;> simp only [hj, ↓reduceIte, swapCoordPairs_apply,
            spliceVec_apply] at hm ⊢ <;> exact hm
      · simp [ht_cube]
  have hG_int : Integrable G (volume.prod volume) := by
    have h2 : Integrable (fun s : Fin d → ℝ ↦ ∏ j : Fin d, indS j (s j)) volume :=
      Integrable.fintype_prod fun j ↦ by
        by_cases hj : j ∈ u <;> simp only [indS, hj, ↓reduceIte] <;>
          exact (integrableOn_const (hs := by first | exact measure_Ioc_lt_top.ne |
            exact measure_Icc_lt_top.ne) (C := 1)).integrable_indicator
              (by first | exact measurableSet_Ioc | exact measurableSet_Icc)
    rw [show G = fun w : (Fin d → ℝ) × (Fin d → ℝ) ↦ (∏ j : Fin d, indT j (w.1 j)) *
        ((QMC.unitCube d).indicator g w.1 * ∏ j : Fin d, indS j (w.2 j)) from by
      ext ⟨t, s⟩; simp only [G, f1d, Finset.prod_mul_distrib]; ring]
    refine ((hg.integrable_indicator (QMC.measurableSet_unitCube d)).mul_prod h2).bdd_mul
      (Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ ↦ by
        by_cases hj : j ∈ u <;> simp only [indT, hj, ↓reduceIte]
        · exact (measurable_const.ite (measurableSet_le ((measurable_pi_apply j).comp
            measurable_fst) measurable_const) measurable_const).aestronglyMeasurable
        · exact (measurable_const.ite (measurableSet_lt measurable_const
            ((measurable_pi_apply j).comp measurable_fst)) measurable_const).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ⟨t, _⟩ ↦ by
        rw [Real.norm_eq_abs, Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
        by_cases hj : j ∈ u <;> simp only [indT, hj, ↓reduceIte] <;> split_ifs <;> simp) (c := 1)
  rw [hG_eq, integral_prod G hG_int, ← integral_indicator (QMC.measurableSet_unitCube d)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ QMC.unitCube d
  · simp only [indicator_of_mem ht, G, integral_const_mul]; congr 1
    rw [integral_fintype_prod_volume_eq_prod (f := fun j r ↦ f1d j (t j) r)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hxj := hx j (mem_univ j); simp only [mem_Icc] at hxj
    by_cases hj : j ∈ u <;>
      simp only [f1d, indS, indT, hj, ↓reduceIte, coordKernel, integral_mul_const]
    · rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hxj.2)]
      split_ifs <;> ring
    · rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hxj.1]; split_ifs <;> ring
  · simp [ht, G]

private lemma sum_coordKernel_eq_indicator {d : ℕ} {x a b : Fin d → ℝ}
    (hab : (a, b) ∈ simplexDomain d) :
    (∑ u : Finset (Fin d), ∑ v : Finset (Fin d), (-1 : ℝ) ^ (d - u.card) * (-1 : ℝ) ^ v.card *
        ∏ j : Fin d, coordKernel u x (spliceVec v b a) j) =
      (halfOpenBox a b).indicator (fun _ ↦ (1 : ℝ)) x := by
  let φ : Fin d → Bool → Bool → ℝ := fun j bu bv ↦ (if bu then (1 : ℝ) else -1) *
    (if bv then (-1 : ℝ) else 1) * (if bu then
      (if (if bv then b j else a j) ≤ x j then 1 - x j else 0)
      else (if x j < (if bv then b j else a j) then x j else 0))
  have hterm : ∀ u v : Finset (Fin d), (-1 : ℝ) ^ (d - u.card) * (-1 : ℝ) ^ v.card *
      ∏ j : Fin d, coordKernel u x (spliceVec v b a) j =
      ∏ j : Fin d, φ j (decide (j ∈ u)) (decide (j ∈ v)) := fun u v ↦ by
    have hu : (-1 : ℝ) ^ (d - u.card) = ∏ j : Fin d, if decide (j ∈ u) then (1 : ℝ) else -1 := by
      rw [show d - u.card = uᶜ.card by simp [Finset.card_compl, Fintype.card_fin],
        neg_one_pow_card_eq_prod]
      exact Finset.prod_congr rfl fun j _ ↦ by by_cases hj : j ∈ u <;> simp [hj]
    rw [hu, neg_one_pow_card_eq_prod v, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_; dsimp only [φ, coordKernel]
    by_cases hju : j ∈ u <;> by_cases hjv : j ∈ v <;> simp [hju, hjv]
  simp_rw [hterm, sum_finset_prod_eq_prod_sum (fun j bv ↦ _)]
  rw [show (∑ u : Finset (Fin d), ∏ j : Fin d, (φ j (decide (j ∈ u)) true +
        φ j (decide (j ∈ u)) false)) =
      ∏ j : Fin d, ((φ j true true + φ j true false) + (φ j false true + φ j false false)) from
      sum_finset_prod_eq_prod_sum (fun j bu ↦ φ j bu true + φ j bu false),
    indicator_halfOpenBox_eq_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; have habj := hab.2.2 j
  simp only [φ, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : a j ≤ x j <;> by_cases h2 : x j < b j
  · simp [show x j ∈ Ico (a j) (b j) from ⟨h1, h2⟩, h1, h2, not_le.2 h2, not_lt.2 h1]
  · simp [show x j ∉ Ico (a j) (b j) from fun h ↦ h2 h.2, h1, h2, not_lt.1 h2]
  · simp [show x j ∉ Ico (a j) (b j) from fun h ↦ h1 h.1, h1, h2,
      not_le.2 ((not_le.1 h1).trans_le habj), not_le.1 h1]
  · exfalso; linarith [not_lt.1 h2, not_le.1 h1]

/-- Reproducing representation identity $T_d(c_{Df}) = T_d c$ on $[0,1]^d$
(Appendix A). -/
theorem boxRepOperator_canonicalRepresenter {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hc : MemLp c q (volume.restrict (simplexDomain d))) :
    EqOn (boxRepOperator d (canonicalRepresenter d (mixedDerivFromRep d c)))
      (boxRepOperator d c) (QMC.unitCube d) := by
  intro x hx
  have : IsProbabilityMeasure (volume.restrict (QMC.unitCube d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact QMC.volume_unitCube d⟩
  have hc1 := memLp_one_iff_integrable.1 (hc.mono_exponent hq)
  have hg_lp := memLp_mixedDerivFromRep hq hc
  have hg1 := memLp_one_iff_integrable.1 (hg_lp.mono_exponent hq)
  let ck : Finset (Fin d) → (Fin d → ℝ) → ℝ := fun u t ↦ ∏ j : Fin d, coordKernel u x t j
  have hmeas_ck : ∀ u v : Finset (Fin d),
      Measurable (fun w : (Fin d → ℝ) × (Fin d → ℝ) ↦ ck u (spliceVec v w.2 w.1)) := fun u v ↦
    (measurable_coordKernel u x).comp ((continuous_spliceVec v).measurable.comp measurable_swap)
  have hbd_sgn : ∀ u v : Finset (Fin d), ∀ w : (Fin d → ℝ) × (Fin d → ℝ),
      ‖((-1 : ℝ) ^ (d - u.card) * (-1 : ℝ) ^ v.card) * ck u (spliceVec v w.2 w.1)‖ ≤ 1 :=
    fun u v w ↦ by
      simpa [norm_mul, ck] using norm_prod_coordKernel_le_one u hx (spliceVec v w.2 w.1)
  rw [boxRepOperator_def, boxRepOperator_def]; simp_rw [canonicalRepresenter_def, Finset.sum_mul]
  rw [setIntegral_finset_sum Finset.univ fun u _ ↦ integrableOn_halfOpenBox_mul
    ((memLp_one_iff_integrable.1 ((memLp_spliceVec u hg_lp).mono_exponent hq)).const_mul _) x]
  have hstep_u : ∀ u : Finset (Fin d),
      (∫ z in simplexDomain d, (-1 : ℝ) ^ (d - u.card) *
          mixedDerivFromRep d c (spliceVec u z.1 z.2) *
          (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x) =
      ∫ w in simplexDomain d, c w * ∑ v : Finset (Fin d),
        (-1 : ℝ) ^ (d - u.card) * (-1 : ℝ) ^ v.card * ck u (spliceVec v w.2 w.1) := by
    intro u; simp_rw [mul_assoc]; rw [integral_const_mul, integral_fiberRegion_halfOpenBox u hg1 hx]
    simp_rw [mixedDerivFromRep_def, Finset.sum_mul, ← integral_const_mul]
    rw [integral_const_mul, setIntegral_finset_sum Finset.univ fun v _ ↦ integrableOn_mul_bdd
      ((memLp_one_iff_integrable.1 ((memLp_fiberOperator hq v hc).mono_exponent hq)).const_mul _)
      (measurable_coordKernel u x).aestronglyMeasurable (norm_prod_coordKernel_le_one u hx),
      Finset.mul_sum]
    have hstep_v : ∀ v : Finset (Fin d), (-1 : ℝ) ^ (d - u.card) * (∫ t in QMC.unitCube d,
        ((-1 : ℝ) ^ v.card * fiberOperator v c t) * ck u t) = ∫ w in simplexDomain d, c w *
          ((-1 : ℝ) ^ (d - u.card) * (-1 : ℝ) ^ v.card * ck u (spliceVec v w.2 w.1)) := by
      intro v; simp_rw [mul_assoc ((_ : ℝ) ^ v.card), integral_const_mul, ← mul_assoc]
      rw [setIntegral_unitCube_fiberOperator_mul v hc1 (measurable_coordKernel u x)
        (norm_prod_coordKernel_le_one u hx), ← integral_const_mul]
      exact setIntegral_congr_fun (measurableSet_simplexDomain d) fun w _ ↦ by ring
    rw [Finset.sum_congr rfl fun v _ ↦ hstep_v v,
      ← setIntegral_finset_sum Finset.univ fun v _ ↦ integrableOn_mul_bdd hc1
        ((hmeas_ck u v).const_mul _).aestronglyMeasurable (hbd_sgn u v)]
    refine setIntegral_congr_fun (measurableSet_simplexDomain d) fun w _ ↦ ?_
    rw [← Finset.mul_sum]; simp_rw [mul_assoc]
  simp_rw [hstep_u]
  rw [← setIntegral_finset_sum (f := fun u w ↦ c w * ∑ v : Finset (Fin d),
      (-1 : ℝ) ^ (d - u.card) * (-1 : ℝ) ^ v.card * ck u (spliceVec v w.2 w.1))
    Finset.univ fun u _ ↦ integrableOn_mul_bdd hc1 (Finset.aestronglyMeasurable_fun_sum
      Finset.univ fun v _ ↦ ((hmeas_ck u v).const_mul _).aestronglyMeasurable)
      (C := (2 : ℝ) ^ d) fun w ↦ (norm_sum_le _ _).trans <|
        (Finset.sum_le_sum fun v _ ↦ hbd_sgn u v w).trans_eq (by simp [Finset.card_univ])]
  refine setIntegral_congr_fun (measurableSet_simplexDomain d) fun w hw ↦ ?_
  rw [← Finset.mul_sum, sum_coordKernel_eq_indicator hw]

/-- Right norm-equivalence inequality
$\|f\|_{F_{d,q},\mathrm{box}} \le 2^d \|f\|_{F_{d,q},\mathrm{mix}}$ (Remark 3). -/
theorem boxNorm_le_two_pow_mul_mixedSobolevNorm {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {f : (Fin d → ℝ) → ℝ} (hf : InBoxSpace d q f) :
    boxNorm d q f ≤ (2 : ℝ) ^ d * mixedSobolevNorm d q f := by
  rw [boxNorm_def, mixedSobolevNorm_def]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  rw [← div_le_iff₀' h2pos]
  refine le_csInf (let ⟨c, hc, heq⟩ := hf; ⟨_, c, hc, heq, rfl⟩) ?_
  rintro r ⟨c, hc, heq, rfl⟩; rw [div_le_iff₀' h2pos]
  exact (csInf_le (bddBelow_norm_set f _) ⟨canonicalRepresenter d (mixedDerivFromRep d c),
    memLp_canonicalRepresenter (memLp_mixedDerivFromRep hq hc),
    heq.trans (boxRepOperator_canonicalRepresenter hq hc).symm, rfl⟩).trans
    (eLpNorm_canonicalRepresenter_le hq (memLp_mixedDerivFromRep hq hc))

/-! ### Exact equality for $q = 2$ and RKHS kernel $K_d^{\mathrm{mix}}$ -/

/-- Reproducing kernel $K_d^{\mathrm{mix}}(\boldsymbol{x},\boldsymbol{y}) =
\prod_{k=1}^d (\min(x_k,y_k) - x_k y_k)$ of $F_{d,2}$ (Appendix A, line 628). -/
noncomputable def rkhsMixKernel (d : ℕ) (x y : Fin d → ℝ) : ℝ :=
  ∏ k : Fin d, (min (x k) (y k) - x k * y k)

/-- Unapplied definition lemma for `rkhsMixKernel`. -/
lemma rkhsMixKernel_def (d : ℕ) (x y : Fin d → ℝ) :
    rkhsMixKernel d x y = ∏ k : Fin d, (min (x k) (y k) - x k * y k) := by
  unfold rkhsMixKernel; rfl

/-- Box-indicator inner product on $\mathbb{D}_d$ equals $K_d^{\mathrm{mix}}(\boldsymbol{x},
\boldsymbol{y})$ on $[0,1]^d$ (Appendix A, lines 627–643). -/
theorem integral_simplexDomain_indicator_mul_eq_rkhsMixKernel {d : ℕ}
    {x y : Fin d → ℝ} (hx : x ∈ QMC.unitCube d) (hy : y ∈ QMC.unitCube d) :
    (∫ z in simplexDomain d, (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x *
        (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) y) = rkhsMixKernel d x y := by
  rw [← integral_indicator (measurableSet_simplexDomain d), Measure.volume_eq_prod]
  let fA : Fin d → ℝ → ℝ := fun k r ↦ (Icc 0 (min (x k) (y k))).indicator (fun _ ↦ (1 : ℝ)) r
  let fB : Fin d → ℝ → ℝ := fun k r ↦ (Ioc (max (x k) (y k)) 1).indicator (fun _ ↦ (1 : ℝ)) r
  let F : (Fin d → ℝ) × (Fin d → ℝ) → ℝ :=
    fun z ↦ (∏ k : Fin d, fA k (z.1 k)) * ∏ k : Fin d, fB k (z.2 k)
  have hiff : ∀ a b : Fin d → ℝ,
      ((a, b) ∈ simplexDomain d ∧ x ∈ halfOpenBox a b ∧ y ∈ halfOpenBox a b) ↔
        (∀ k, a k ∈ Icc 0 (min (x k) (y k))) ∧ (∀ k, b k ∈ Ioc (max (x k) (y k)) 1) := fun a b ↦
    ⟨fun ⟨hs, hxb, hyb⟩ ↦ ⟨fun k ↦ ⟨(hs.1 k (mem_univ k)).1, le_min (hxb k).1 (hyb k).1⟩,
        fun k ↦ ⟨max_lt (hxb k).2 (hyb k).2, (hs.2.1 k (mem_univ k)).2⟩⟩,
      fun ⟨ha, hb⟩ ↦ ⟨⟨fun k _ ↦ ⟨(ha k).1, (ha k).2.trans (min_le_of_left_le
          (hx k (mem_univ k)).2)⟩,
        fun k _ ↦ ⟨(le_max_of_le_left (hx k (mem_univ k)).1).trans (hb k).1.le, (hb k).2⟩,
        fun k ↦ (ha k).2.trans ((min_le_left _ _).trans ((le_max_left _ _).trans (hb k).1.le))⟩,
        fun k ↦ ⟨(ha k).2.trans (min_le_left _ _), (le_max_left _ _).trans_lt (hb k).1⟩,
        fun k ↦ ⟨(ha k).2.trans (min_le_right _ _), (le_max_right _ _).trans_lt (hb k).1⟩⟩⟩
  have hF_eq : (simplexDomain d).indicator (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x *
        (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) y) = F := by
    ext ⟨a, b⟩; dsimp only [F]
    by_cases hab : (∀ k, a k ∈ Icc 0 (min (x k) (y k))) ∧ (∀ k, b k ∈ Ioc (max (x k) (y k)) 1)
    · obtain ⟨hsub, hxb, hyb⟩ := (hiff a b).2 hab
      rw [indicator_of_mem hsub, indicator_of_mem hxb, indicator_of_mem hyb, mul_one,
        Finset.prod_eq_one fun k _ ↦ indicator_of_mem (hab.1 k) _,
        Finset.prod_eq_one fun k _ ↦ indicator_of_mem (hab.2 k) _, mul_one]
    · have hnot := mt (hiff a b).1 hab
      refine Eq.trans (indicator_apply_eq_zero.2 fun h1 ↦ ?_) ?_
      · by_cases h2 : x ∈ halfOpenBox a b
        · rw [indicator_of_mem h2, indicator_of_notMem fun h3 ↦ hnot ⟨h1, h2, h3⟩, mul_zero]
        · rw [indicator_of_notMem h2, zero_mul]
      symm
      by_cases ha : ∀ k, a k ∈ Icc 0 (min (x k) (y k))
      · obtain ⟨k, hk⟩ := not_forall.1 fun hb ↦ hab ⟨ha, hb⟩
        rw [mul_comm, Finset.prod_eq_zero (Finset.mem_univ k) (indicator_of_notMem hk _), zero_mul]
      · obtain ⟨k, hk⟩ := not_forall.1 ha
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (indicator_of_notMem hk _), zero_mul]
  have h1_int : Integrable (fun a : Fin d → ℝ ↦ ∏ k : Fin d, fA k (a k)) volume :=
    Integrable.fintype_prod fun _ ↦ (integrableOn_const (hs := measure_Icc_lt_top.ne)
      (C := 1)).integrable_indicator measurableSet_Icc
  have h2_int : Integrable (fun b : Fin d → ℝ ↦ ∏ k : Fin d, fB k (b k)) volume :=
    Integrable.fintype_prod fun _ ↦ (integrableOn_const (hs := measure_Ioc_lt_top.ne)
      (C := 1)).integrable_indicator measurableSet_Ioc
  rw [hF_eq, integral_prod F (h1_int.mul_prod h2_int)]; simp_rw [F, integral_const_mul]
  rw [integral_mul_const, integral_fintype_prod_volume_eq_prod,
    integral_fintype_prod_volume_eq_prod, rkhsMixKernel_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hxk := hx k (mem_univ k); have hyk := hy k (mem_univ k); dsimp only [fA, fB]
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (le_min hxk.1 hyk.1),
    integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 (max_le hxk.2 hyk.2))]
  rcases le_total (x k) (y k) with hle | hle <;> simp [hle] <;> ring

private lemma integrableOn_mul_of_memLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {f g : α → ℝ} (hf : MemLp f 2 (μ.restrict s)) (hg : MemLp g 2 (μ.restrict s)) :
    IntegrableOn (fun x ↦ f x * g x) s μ := by
  refine (hf.integrable_sq.add hg.integrable_sq).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul, ← sq_abs (f x), ← sq_abs (g x)]
  nlinarith [sq_nonneg (|f x| - |g x|)]

private lemma integral_simplexDomain_canonicalRepresenter_mul {d : ℕ}
    {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hc : MemLp c 2 (volume.restrict (simplexDomain d)))
    {g : (Fin d → ℝ) → ℝ} (hg : MemLp g 2 (volume.restrict (QMC.unitCube d))) :
    (∫ w in simplexDomain d, canonicalRepresenter d g w * c w) =
      ∫ x in QMC.unitCube d, g x * mixedDerivFromRep d c x := by
  have hint_u : ∀ u : Finset (Fin d), IntegrableOn (fun w : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ((-1 : ℝ) ^ (d - u.card) * g (spliceVec u w.1 w.2)) * c w) (simplexDomain d) volume :=
    fun u ↦ integrableOn_mul_of_memLp_two ((memLp_spliceVec u hg).const_mul _) hc
  simp_rw [canonicalRepresenter_def, Finset.sum_mul, mixedDerivFromRep_def, Finset.mul_sum]
  rw [setIntegral_finset_sum Finset.univ fun u _ ↦ hint_u u, setIntegral_finset_sum Finset.univ
    fun v _ ↦ integrableOn_mul_of_memLp_two hg ((memLp_fiberOperator one_le_two v hc).const_mul _)]
  refine (Equiv.sum_comp (⟨compl, compl, compl_compl, compl_compl⟩ :
    Finset (Fin d) ≃ Finset (Fin d)) _).symm.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
  dsimp only [Equiv.coe_fn_mk]; rw [← setIntegral_unitCube_fiberCube u (hint_u uᶜ)]
  have hcard : d - uᶜ.card = u.card := by
    have hle : u.card ≤ d := by simpa using u.card_le_univ
    simp only [Finset.card_compl, Fintype.card_fin]; omega
  refine setIntegral_congr_fun (QMC.measurableSet_unitCube d) fun x _ ↦ ?_
  have hsp : ∀ z : Fin d → ℝ, spliceVec uᶜ (spliceVec u z x) (spliceVec u x z) = x := fun z ↦ by
    ext j; by_cases hj : j ∈ u <;> simp [hj]
  simp_rw [hsp, mul_assoc, integral_const_mul, fiberOperator_def, hcard]; ring

private lemma eLpNorm_two_toReal_eq_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → ℝ} (hφ : MemLp φ 2 μ) :
    (eLpNorm φ 2 μ).toReal = Real.sqrt (∫ x, φ x ^ 2 ∂μ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hφ.aestronglyMeasurable,
    ENNReal.toReal_ofNat, one_div]
  have hlint : (∫⁻ x, ‖φ x‖ₑ ^ (2 : ℝ) ∂μ) = ENNReal.ofReal (∫ x, φ x ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hφ.integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
        Real.norm_eq_abs, sq_abs]
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
    Real.sqrt_eq_rpow, one_div]

/-- Exact equality of box and mixed Sobolev norms for $q = 2$:
$\|f\|_{F_{d,2},\mathrm{box}} = \|f\|_{F_{d,2},\mathrm{mix}}$
(Remark 3 and Appendix A). -/
theorem boxNorm_eq_mixedSobolevNorm_two {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : InBoxSpace d 2 f) : boxNorm d 2 f = mixedSobolevNorm d 2 f := by
  obtain ⟨c, hc, heq_c⟩ := hf
  have hc1 := memLp_one_iff_integrable.1 (hc.mono_exponent one_le_two)
  set g := mixedDerivFromRep d c; have hg_lp := memLp_mixedDerivFromRep one_le_two hc
  set cg := canonicalRepresenter d g; have hcg_lp := memLp_canonicalRepresenter hg_lp
  have hcg1 := memLp_one_iff_integrable.1 (hcg_lp.mono_exponent one_le_two)
  have heq_cg : EqOn f (boxRepOperator d cg) (QMC.unitCube d) :=
    heq_c.trans (boxRepOperator_canonicalRepresenter one_le_two hc).symm
  have huniq : ∀ {c' : (Fin d → ℝ) × (Fin d → ℝ) → ℝ},
      MemLp c' 2 (volume.restrict (simplexDomain d)) →
      EqOn f (boxRepOperator d c') (QMC.unitCube d) →
      mixedDerivFromRep d c' =ᵐ[volume.restrict (QMC.unitCube d)] g :=
    fun {c'} hc' heq' ↦ mixedDerivFromRep_ae_eq_of_eqOn one_le_two hc' hc
      (fun x hx ↦ (heq' hx).symm.trans (heq_c hx))
  have hDcg : mixedDerivFromRep d cg =ᵐ[volume.restrict (QMC.unitCube d)] g := huniq hcg_lp heq_cg
  have hnorm_cg : (eLpNorm cg 2 (volume.restrict (simplexDomain d))).toReal =
      (eLpNorm g 2 (volume.restrict (QMC.unitCube d))).toReal := by
    rw [eLpNorm_two_toReal_eq_sqrt hcg_lp, eLpNorm_two_toReal_eq_sqrt hg_lp]; congr 1
    have h2 : (∫ x in QMC.unitCube d, g x ^ 2) =
        ∫ x in QMC.unitCube d, g x * mixedDerivFromRep d cg x :=
      integral_congr_ae (hDcg.mono fun x hx ↦ by dsimp only; rw [hx, sq])
    rw [show (∫ w in simplexDomain d, cg w ^ 2) = ∫ w in simplexDomain d, cg w * cg w by
      simp_rw [sq], h2, integral_simplexDomain_canonicalRepresenter_mul hcg_lp hg_lp]
  refine le_antisymm ?_ ?_
  · rw [boxNorm_def]; refine le_csInf ⟨_, c, hc, heq_c, rfl⟩ ?_; rintro r ⟨c', hc', heq', rfl⟩
    rw [eLpNorm_congr_ae (huniq hc' heq'), ← hnorm_cg]
    exact csInf_le (bddBelow_norm_set f _) ⟨cg, hcg_lp, heq_cg, rfl⟩
  · rw [mixedSobolevNorm_eq_eLpNorm_mixedDerivFromRep one_le_two hc heq_c, ← hnorm_cg,
      boxNorm_def]
    refine le_csInf ⟨_, c, hc, heq_c, rfl⟩ ?_; rintro r ⟨c', hc', heq', rfl⟩
    rw [eLpNorm_two_toReal_eq_sqrt hcg_lp, eLpNorm_two_toReal_eq_sqrt hc']
    refine Real.sqrt_le_sqrt ?_; let c₀ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun w ↦ c' w - cg w
    have hc₀_lp : MemLp c₀ 2 (volume.restrict (simplexDomain d)) := hc'.sub hcg_lp
    have hc'1 := memLp_one_iff_integrable.1 (hc'.mono_exponent one_le_two)
    have horth : (∫ w in simplexDomain d, cg w * c₀ w) = 0 := by
      rw [integral_simplexDomain_canonicalRepresenter_mul hc₀_lp hg_lp]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [huniq hc' heq', hDcg, ae_mixedDerivFromRep_sub hc'1 hcg1] with x hx1 hx2 hsub
      change g x * mixedDerivFromRep d (fun w ↦ c' w - cg w) x = 0
      rw [hsub, hx1, hx2, sub_self, mul_zero]
    have hcross : Integrable (fun w ↦ 2 * (cg w * c₀ w)) (volume.restrict (simplexDomain d)) :=
      (integrableOn_mul_of_memLp_two hcg_lp hc₀_lp).const_mul 2
    have hsum : Integrable (fun w ↦ cg w ^ 2 + 2 * (cg w * c₀ w))
        (volume.restrict (simplexDomain d)) := hcg_lp.integrable_sq.add hcross
    have hpyth : (∫ w in simplexDomain d, c' w ^ 2) =
        (∫ w in simplexDomain d, cg w ^ 2) + (∫ w in simplexDomain d, c₀ w ^ 2) := by
      rw [setIntegral_congr_fun (measurableSet_simplexDomain d) (fun w _ ↦
          show c' w ^ 2 = (cg w ^ 2 + 2 * (cg w * c₀ w)) + c₀ w ^ 2 by dsimp only [c₀]; ring),
        integral_add hsum hc₀_lp.integrable_sq, integral_add hcg_lp.integrable_sq hcross,
        integral_const_mul, horth, mul_zero, add_zero]
    linarith [integral_nonneg (μ := volume.restrict (simplexDomain d)) (fun w ↦ sq_nonneg (c₀ w))]

end Papers.arxiv_2602_19760
