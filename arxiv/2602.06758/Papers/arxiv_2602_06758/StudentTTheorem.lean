module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong-Sheng Hu, Ze-Chun Hu, Zhen Huang,
   Mu-Xuan Li, "The infimum values of three probability functions for the Laplace distribution
   and the student's $t$ distribution", arXiv:2602.06758v1, https://arxiv.org/abs/2602.06758v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06758.Defs
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.Statistics.HypothesisTesting.StudentT
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2602_06758.StudentTKernel
import Papers.arxiv_2602_06758.StudentTLemmas
import Papers.arxiv_2602_06758.StudentTSqrtThree
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.StudentT.Cdf

/-!
# Theorem 1.3: Infimum Values of Three Probability Functions for Student's $t$ Distribution

Formalizes Theorem 1.3 (`\label{main-thm2}`, referred to as `Theorem 1.2` at
`Hu-Hu-Huang-Li-2026-2-6.tex:618`) of `arXiv:2602.06758v1` via step-2 parity descent on the degrees
of freedom `v ≥ 3`, evaluating `studentTC y`, `studentTT y`, and `studentTH y` across all four
regimes `y ∈ (0, 1]`, `y ∈ (1, √3)`, `y = √3`, and `y ∈ (√3, +∞)`.

## Main declarations

- `Papers.arxiv_2602_06758.studentTC_eq_half`: Theorem 1.3(i), `studentTC y = 1 / 2`.
- `Papers.arxiv_2602_06758.studentTT_of_Ioc`, `Papers.arxiv_2602_06758.studentTT_of_Ioo`,
  `Papers.arxiv_2602_06758.studentTT_sqrt_three`,
  `Papers.arxiv_2602_06758.studentTT_of_gt_sqrt_three`: all four branches of Theorem 1.3(ii).
- `Papers.arxiv_2602_06758.studentTH_of_Ioc`, `Papers.arxiv_2602_06758.studentTH_of_Ioo`,
  `Papers.arxiv_2602_06758.studentTH_sqrt_three`,
  `Papers.arxiv_2602_06758.studentTH_of_gt_sqrt_three`: all four branches of Theorem 1.3(iii).
- `Papers.arxiv_2602_06758.studentT_theorem_1_3`,
  `Papers.arxiv_2602_06758.studentT_theorem_1_3_of_hasLaw`: bundled statement of Theorem 1.3 and
  its random-variable (`HasLaw`) formulation.

## Source correspondence

- Theorem 1.3 (`Hu-Hu-Huang-Li-2026-2-6.tex:178-201`, `\label{main-thm2}`):
  - Part (i) (line 180, proof lines 354–358): `studentTC_eq_half`.
  - Part (ii) & (iii) for `0 < y ≤ 1` (lines 183, 193, proof lines 460–480):
    `studentTT_of_Ioc`, `studentTH_of_Ioc`.
  - Part (ii) & (iii) for `1 < y < √3` (lines 185, 195, proof lines 547–571):
    `studentTT_of_Ioo`, `studentTH_of_Ioo`.
  - Part (ii) & (iii) for `y = √3` (lines 187, 197, proof lines 618–636):
    `studentTT_sqrt_three`, `studentTH_sqrt_three`.
  - Part (ii) & (iii) for `y > √3` (lines 189, 199, proof lines 573–598):
    `studentTT_of_gt_sqrt_three`, `studentTH_of_gt_sqrt_three`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2602_06758

private lemma strictAnti_step_two_of_forall {g : ℕ → ℝ} {N : ℕ}
    (hstep : ∀ v : ℕ, N - 1 ≤ v → g (v + 2) < g v) {w : ℕ} (hw : N - 1 ≤ w) :
    StrictAnti (fun k : ℕ ↦ g (w + 2 * k)) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rw [show w + 2 * (k + 1) = (w + 2 * k) + 2 by ring]
  exact hstep (w + 2 * k) (by omega)

private lemma limit_lt_of_strictAnti {h : ℕ → ℝ} {L : ℝ} (hanti : StrictAnti h)
    (hlim : Tendsto h atTop (𝓝 L)) (k : ℕ) : L < h k := by
  have hk1 : h (k + 1) < h k := hanti (Nat.lt_succ_self k)
  have hev : ∀ᶠ m : ℕ in atTop, h m ≤ h (k + 1) :=
    eventually_atTop.mpr ⟨k + 1, fun m hm ↦ hanti.antitone hm⟩
  have hle : L ≤ h (k + 1) := le_of_tendsto hlim hev
  exact hle.trans_lt hk1

private lemma tendsto_step_two {g : ℕ → ℝ} {L : ℝ} (hlim : Tendsto g atTop (𝓝 L)) (w : ℕ) :
    Tendsto (fun k : ℕ ↦ g (w + 2 * k)) atTop (𝓝 L) :=
  hlim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)

private lemma inf_eq_min_limit_of_step_two_lt {g : ℕ → ℝ} {L : ℝ} {N : ℕ} (hN : 4 ≤ N)
    (hbdd : BddBelow (Set.range fun v : {v : ℕ // 3 ≤ v} ↦ g v.1))
    (hlim : Tendsto g atTop (𝓝 L)) (hstep : ∀ v : ℕ, N - 1 ≤ v → g (v + 2) < g v) :
    (⨅ v : {v : ℕ // 3 ≤ v}, g v.1) =
      min ((Finset.Icc 3 N).inf' (Finset.nonempty_Icc.mpr (by omega)) g) L := by
  have hne_fin : (Finset.Icc 3 N).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  have hle_fin : (⨅ v : {v : ℕ // 3 ≤ v}, g v.1) ≤ (Finset.Icc 3 N).inf' hne_fin g := by
    refine Finset.le_inf' hne_fin g fun w hw ↦ ?_
    exact ciInf_le hbdd ⟨w, (Finset.mem_Icc.mp hw).1⟩
  have hle_lim : (⨅ v : {v : ℕ // 3 ≤ v}, g v.1) ≤ L := by
    refine ge_of_tendsto hlim ?_
    refine eventually_atTop.mpr ⟨3, fun v hv ↦ ?_⟩
    exact ciInf_le hbdd ⟨v, hv⟩
  refine le_antisymm (le_min hle_fin hle_lim) (le_ciInf fun v ↦ ?_)
  by_cases hvN : v.1 ≤ N
  · exact (min_le_left _ _).trans
      (Finset.inf'_le g (Finset.mem_Icc.mpr ⟨v.prop, hvN⟩))
  · have hv_gt : N + 1 ≤ v.1 := by omega
    let w : ℕ := N - 1 + (v.1 - (N - 1)) % 2
    let k : ℕ := (v.1 - (N - 1)) / 2
    have hw_lo : N - 1 ≤ w := Nat.le_add_right _ _
    have hveq : v.1 = w + 2 * k := by dsimp only [w, k]; omega
    have hanti := strictAnti_step_two_of_forall hstep hw_lo
    have hsub_lim := tendsto_step_two hlim w
    have hL_lt : L < g v.1 := by
      rw [hveq]
      exact limit_lt_of_strictAnti hanti hsub_lim k
    exact (min_le_right _ _).trans hL_lt.le

private lemma inf_one_sub_eq_finset_inf_of_step_two_lt {g : ℕ → ℝ} {N : ℕ} (hN : 4 ≤ N)
    (hbdd : BddBelow (Set.range fun v : {v : ℕ // 3 ≤ v} ↦ 1 - g v.1))
    (hstep : ∀ v : ℕ, N - 1 ≤ v → g (v + 2) < g v) :
    (⨅ v : {v : ℕ // 3 ≤ v}, (1 - g v.1)) =
      (Finset.Icc 3 N).inf' (Finset.nonempty_Icc.mpr (by omega)) (fun v ↦ 1 - g v) := by
  have hne_fin : (Finset.Icc 3 N).Nonempty := Finset.nonempty_Icc.mpr (by omega)
  refine le_antisymm ?_ (le_ciInf fun v ↦ ?_)
  · refine Finset.le_inf' hne_fin (fun v ↦ 1 - g v) fun w hw ↦ ?_
    exact ciInf_le hbdd ⟨w, (Finset.mem_Icc.mp hw).1⟩
  · by_cases hvN : v.1 ≤ N
    · exact Finset.inf'_le (fun u ↦ 1 - g u) (Finset.mem_Icc.mpr ⟨v.prop, hvN⟩)
    · have hv_gt : N + 1 ≤ v.1 := by omega
      let w : ℕ := N - 1 + (v.1 - (N - 1)) % 2
      let k : ℕ := (v.1 - (N - 1)) / 2
      have hw_lo : N - 1 ≤ w := Nat.le_add_right _ _
      have hw_hi : w ≤ N := by dsimp only [w]; omega
      have hw3 : 3 ≤ w := by omega
      have hk1 : 1 ≤ k := by dsimp only [k]; omega
      have hveq : v.1 = w + 2 * k := by dsimp only [w, k]; omega
      have hanti := strictAnti_step_two_of_forall hstep hw_lo
      have hlt : g v.1 < g w := by
        rw [hveq]
        exact hanti hk1
      have hmem : w ∈ Finset.Icc 3 N := Finset.mem_Icc.mpr ⟨hw3, hw_hi⟩
      exact (Finset.inf'_le (fun u ↦ 1 - g u) hmem).trans (by linarith)

private lemma studentTMeasure_abs_le_ge_eq {v : ℕ} (hv : 3 ≤ v) {y : ℝ} (hy : 0 < y) :
    (studentTMeasure (v : ℝ)).real {x | y * √((v : ℝ) / ((v : ℝ) - 2)) ≤ |x|} =
      1 - studentTJ (v : ℝ) y := by
  have hv0 : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
  have hv2 : (2 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 2 < v)
  let _ := isProbabilityMeasure_studentTMeasure hv0
  let _ := nullSingletonClass_studentTMeasure (v : ℝ)
  let r : ℝ := y * √((v : ℝ) / ((v : ℝ) - 2))
  have hr : 0 ≤ r := by positivity
  have hsub : {x : ℝ | |x| = r} ⊆ ({-r} : Set ℝ) ∪ ({r} : Set ℝ) := by
    intro x hx
    rcases (abs_eq hr).mp hx with h | h
    · right; simp [h]
    · left; simp [h]
  have hnull0 : (studentTMeasure (v : ℝ)) {x : ℝ | |x| = r} = 0 :=
    measure_mono_null hsub (measure_union_null (measure_singleton (-r)) (measure_singleton r))
  have hnull : (studentTMeasure (v : ℝ)).real {x : ℝ | |x| = r} = 0 := by
    simp [Measure.real, hnull0]
  have hunion : {x : ℝ | r ≤ |x|} = ({x : ℝ | |x| ≤ r}ᶜ) ∪ {x : ℝ | |x| = r} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, not_le]
    rcases lt_trichotomy |x| r with h | h | h
    · simp [h.not_ge, h.le, h.ne]
    · simp [h]
    · simp [h.le, h]
  have hmeas : MeasurableSet {x : ℝ | |x| ≤ r} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have heq : (studentTMeasure (v : ℝ)).real {x : ℝ | r ≤ |x|} =
      (studentTMeasure (v : ℝ)).real ({x : ℝ | |x| ≤ r}ᶜ) := by
    rw [hunion]
    exact le_antisymm ((measureReal_union_le _ _).trans (by rw [hnull, add_zero]))
      (measureReal_mono subset_union_left)
  change (studentTMeasure (v : ℝ)).real {x : ℝ | r ≤ |x|} = 1 - studentTJ (v : ℝ) y
  rw [heq, probReal_compl_eq_one_sub hmeas, ← studentTJ_eq_measureReal_abs_le hv2 hy.le]

private lemma bddBelow_studentTJ (y : ℝ) :
    BddBelow (Set.range fun v : {v : ℕ // 3 ≤ v} ↦ studentTJ (v.1 : ℝ) y) := by
  refine ⟨-1, fun _ ⟨v, hv⟩ ↦ ?_⟩
  dsimp only at hv
  rw [← hv, studentTJ_def]
  have h0 : 0 ≤ cdf (studentTMeasure (v.1 : ℝ)) (y * √((v.1 : ℝ) / ((v.1 : ℝ) - 2))) :=
    cdf_nonneg _ _
  linarith

private lemma bddBelow_one_sub_studentTJ (y : ℝ) :
    BddBelow (Set.range fun v : {v : ℕ // 3 ≤ v} ↦ 1 - studentTJ (v.1 : ℝ) y) := by
  refine ⟨-1, fun _ ⟨v, hv⟩ ↦ ?_⟩
  dsimp only at hv
  rw [← hv, studentTJ_def]
  have h1 : cdf (studentTMeasure (v.1 : ℝ)) (y * √((v.1 : ℝ) / ((v.1 : ℝ) - 2))) ≤ 1 :=
    cdf_le_one _ _
  linarith

private lemma studentTT_eq_iInf_studentTJ {y : ℝ} (hy : 0 < y) :
    studentTT y = ⨅ v : {v : ℕ // 3 ≤ v}, studentTJ (v.1 : ℝ) y := by
  rw [studentTT_eq]
  congr 1 with v
  have hv2 : (2 : ℝ) < (v.1 : ℝ) := by exact_mod_cast (by have := v.prop; omega : 2 < v.1)
  exact (studentTJ_eq_measureReal_abs_le hv2 hy.le).symm

private lemma studentTH_eq_iInf_one_sub_studentTJ {y : ℝ} (hy : 0 < y) :
    studentTH y = ⨅ v : {v : ℕ // 3 ≤ v}, (1 - studentTJ (v.1 : ℝ) y) := by
  rw [studentTH_eq]
  congr 1 with v
  exact studentTMeasure_abs_le_ge_eq v.prop hy

private lemma one_sub_studentTJ_eq (v : ℕ) (y : ℝ) :
    1 - studentTJ (v : ℝ) y =
      2 - 2 * cdf (studentTMeasure (v : ℝ)) (y * √((v : ℝ) / ((v : ℝ) - 2))) := by
  rw [studentTJ_def]
  ring

private lemma vZero_ge_hundred (y : ℝ) : 100 ≤ vZero y := by
  have h1 : 100 ≤ vOne y := by rw [vOne_def]; exact le_max_left _ _
  have h2 : 100 ≤ vTwo y := h1.trans (by rw [vTwo_def]; exact le_max_left _ _)
  have h3 : 100 ≤ vThree y := h2.trans (by rw [vThree_def]; exact le_max_left _ _)
  exact h3.trans (by rw [vZero_def]; exact le_max_left _ _)

/-- **Theorem 1.3(i)** (`\label{main-thm2}`, `Hu-Hu-Huang-Li-2026-2-6.tex:180, 354-358`):
for all `y : ℝ` (in particular `y > 0`), `studentTC y = 1 / 2`. -/
theorem studentTC_eq_half (y : ℝ) : studentTC y = 1 / 2 := by
  rw [studentTC_eq]
  have hconst : ∀ v : {v : ℕ // 3 ≤ v}, (studentTMeasure (v.1 : ℝ)).real (Iic 0) = 1 / 2 := by
    intro v
    have hv0 : (0 : ℝ) < (v.1 : ℝ) := by exact_mod_cast (by have := v.prop; omega : 0 < v.1)
    let _ := isProbabilityMeasure_studentTMeasure hv0
    have hn := cdf_studentTMeasure_neg hv0 0
    rw [neg_zero] at hn
    rw [← cdf_eq_real]
    linarith
  simp_rw [hconst]
  exact ciInf_const

/-- **Theorem 1.3(ii)** for `0 < y ≤ 1` (`Hu-Hu-Huang-Li-2026-2-6.tex:183, 460-472`):
`studentTT y = 2 * Φ(y) - 1`. -/
theorem studentTT_of_Ioc {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    studentTT y = 2 * cdf (gaussianReal 0 1) y - 1 := by
  rw [studentTT_eq_iInf_studentTJ hy0]
  have hstep : ∀ v : ℕ, 4 - 1 ≤ v → studentTJ ((v + 2 : ℕ) : ℝ) y < studentTJ (v : ℝ) y := by
    intro v hv
    push_cast
    exact (studentTG_gt_one_of_mem_Ioc (by exact_mod_cast hv) hy0 hy1).2
  have heq := inf_eq_min_limit_of_step_two_lt (N := 4) le_rfl (bddBelow_studentTJ y)
    (tendsto_studentTJ_nat_atTop y) hstep
  have hlim := tendsto_studentTJ_nat_atTop y
  have h3_lt : 2 * cdf (gaussianReal 0 1) y - 1 < studentTJ (3 : ℕ) y := by
    simpa using limit_lt_of_strictAnti
      (strictAnti_step_two_of_forall (g := fun v : ℕ ↦ studentTJ (v : ℝ) y) hstep (by omega))
      (tendsto_step_two hlim 3) 0
  have h4_lt : 2 * cdf (gaussianReal 0 1) y - 1 < studentTJ (4 : ℕ) y := by
    simpa using limit_lt_of_strictAnti
      (strictAnti_step_two_of_forall (g := fun v : ℕ ↦ studentTJ (v : ℝ) y) hstep (by omega))
      (tendsto_step_two hlim 4) 0
  have hmin : 2 * cdf (gaussianReal 0 1) y - 1 ≤
      (Finset.Icc 3 4).inf' (Finset.nonempty_Icc.mpr (by omega))
        (fun v : ℕ ↦ studentTJ (v : ℝ) y) := by
    refine Finset.le_inf' _ _ fun w hw ↦ ?_
    rcases Finset.mem_Icc.mp hw with ⟨h1, h2⟩
    have hw_eq : w = 3 ∨ w = 4 := by omega
    rcases hw_eq with rfl | rfl <;> linarith
  rw [heq, min_eq_right hmin]

/-- **Theorem 1.3(iii)** for `0 < y ≤ 1` (`Hu-Hu-Huang-Li-2026-2-6.tex:193, 474-480`):
`studentTH y = min (2 - 2 * F_3(y * √(3 / 1))) (2 - 2 * F_4(y * √(4 / 2)))`. -/
theorem studentTH_of_Ioc {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    studentTH y =
      min (2 - 2 * cdf (studentTMeasure (3 : ℝ)) (y * √((3 : ℝ) / ((3 : ℝ) - 2))))
        (2 - 2 * cdf (studentTMeasure (4 : ℝ)) (y * √((4 : ℝ) / ((4 : ℝ) - 2)))) := by
  rw [studentTH_eq_iInf_one_sub_studentTJ hy0]
  have hstep : ∀ v : ℕ, 4 - 1 ≤ v → studentTJ ((v + 2 : ℕ) : ℝ) y < studentTJ (v : ℝ) y := by
    intro v hv
    push_cast
    exact (studentTG_gt_one_of_mem_Ioc (by exact_mod_cast hv) hy0 hy1).2
  have heq := inf_one_sub_eq_finset_inf_of_step_two_lt (g := fun v : ℕ ↦ studentTJ (v : ℝ) y)
    (N := 4) le_rfl (bddBelow_one_sub_studentTJ y) hstep
  have h3_eq : 2 - 2 * cdf (studentTMeasure (3 : ℝ)) (y * √((3 : ℝ) / ((3 : ℝ) - 2))) =
      1 - studentTJ ((3 : ℕ) : ℝ) y := by
    simpa only [Nat.cast_ofNat] using (one_sub_studentTJ_eq 3 y).symm
  have h4_eq : 2 - 2 * cdf (studentTMeasure (4 : ℝ)) (y * √((4 : ℝ) / ((4 : ℝ) - 2))) =
      1 - studentTJ ((4 : ℕ) : ℝ) y := by
    simpa only [Nat.cast_ofNat] using (one_sub_studentTJ_eq 4 y).symm
  rw [heq, h3_eq, h4_eq]
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · exact Finset.inf'_le (fun v : ℕ ↦ 1 - studentTJ (v : ℝ) y) (Finset.mem_Icc.mpr (by omega))
    · exact Finset.inf'_le (fun v : ℕ ↦ 1 - studentTJ (v : ℝ) y) (Finset.mem_Icc.mpr (by omega))
  · refine Finset.le_inf' _ _ fun w hw ↦ ?_
    have hw_eq : w = 3 ∨ w = 4 := by rcases Finset.mem_Icc.mp hw with ⟨h1, h2⟩; omega
    rcases hw_eq with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- **Theorem 1.3(ii)** for `1 < y < √3` (`Hu-Hu-Huang-Li-2026-2-6.tex:185, 547-563`). -/
theorem studentTT_of_Ioo {y : ℝ} (hy1 : 1 < y) (hy2 : y < √3) :
    studentTT y =
      min ((Finset.Icc 3 (Nat.floor (vZero y) + 3)).inf' (Finset.nonempty_Icc.mpr (by omega))
          (fun v : ℕ ↦ 2 * cdf (studentTMeasure (v : ℝ)) (y * √((v : ℝ) / ((v : ℝ) - 2))) - 1))
        (2 * cdf (gaussianReal 0 1) y - 1) := by
  have hy0 : 0 < y := by linarith
  have hv100 : 100 ≤ vZero y := vZero_ge_hundred y
  have hN : 4 ≤ Nat.floor (vZero y) + 3 := by
    have : 100 ≤ Nat.floor (vZero y) := Nat.le_floor (by norm_num; linarith)
    omega
  rw [studentTT_eq_iInf_studentTJ hy0]
  have hstep : ∀ v : ℕ, (Nat.floor (vZero y) + 3) - 1 ≤ v →
      studentTJ ((v + 2 : ℕ) : ℝ) y < studentTJ (v : ℝ) y := by
    intro v hv
    have hv_real : vZero y ≤ (v : ℝ) := by
      have h1 : (Nat.floor (vZero y) : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast (by omega)
      exact (Nat.lt_floor_add_one (vZero y)).le.trans h1
    push_cast
    exact (studentTG_gt_one_of_vZero_le hy1 hy2 hv_real).2
  have heq := inf_eq_min_limit_of_step_two_lt hN (bddBelow_studentTJ y)
    (tendsto_studentTJ_nat_atTop y) hstep
  simpa only [studentTJ_def] using heq

/-- **Theorem 1.3(iii)** for `1 < y < √3` (`Hu-Hu-Huang-Li-2026-2-6.tex:195, 565-571`). -/
theorem studentTH_of_Ioo {y : ℝ} (hy1 : 1 < y) (hy2 : y < √3) :
    studentTH y =
      (Finset.Icc 3 (Nat.floor (vZero y) + 3)).inf' (Finset.nonempty_Icc.mpr (by omega))
        (fun v : ℕ ↦ 2 - 2 * cdf (studentTMeasure (v : ℝ)) (y * √((v : ℝ) / ((v : ℝ) - 2)))) := by
  have hy0 : 0 < y := by linarith
  have hN : 4 ≤ Nat.floor (vZero y) + 3 := by
    have : 100 ≤ Nat.floor (vZero y) := Nat.le_floor (by norm_num; exact vZero_ge_hundred y)
    omega
  rw [studentTH_eq_iInf_one_sub_studentTJ hy0]
  have hstep : ∀ v : ℕ, (Nat.floor (vZero y) + 3) - 1 ≤ v →
      studentTJ ((v + 2 : ℕ) : ℝ) y < studentTJ (v : ℝ) y := by
    intro v hv
    have hv_real : vZero y ≤ (v : ℝ) := by
      have h1 : (Nat.floor (vZero y) : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast (by omega)
      exact (Nat.lt_floor_add_one (vZero y)).le.trans h1
    push_cast
    exact (studentTG_gt_one_of_vZero_le hy1 hy2 hv_real).2
  have heq := inf_one_sub_eq_finset_inf_of_step_two_lt (g := fun v : ℕ ↦ studentTJ (v : ℝ) y)
    hN (bddBelow_one_sub_studentTJ y) hstep
  simpa only [one_sub_studentTJ_eq] using heq

private lemma floor_vBarSqrtThree : Nat.floor vBarSqrtThree = 1318 := by
  rw [vBarSqrtThree_def]
  exact Nat.floor_eq_iff (by norm_num) |>.mpr (by norm_num)

/-- **Theorem 1.3(ii)** for `y = √3` (`Hu-Hu-Huang-Li-2026-2-6.tex:187, 618-627`). -/
theorem studentTT_sqrt_three :
    studentTT √3 =
      min ((Finset.Icc 3 (Nat.floor vBarSqrtThree + 3)).inf'
            (Finset.nonempty_Icc.mpr (by omega))
          (fun v : ℕ ↦ 2 * cdf (studentTMeasure (v : ℝ)) (√3 * √((v : ℝ) / ((v : ℝ) - 2))) - 1))
        (2 * cdf (gaussianReal 0 1) √3 - 1) := by
  have hy0 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hN : 4 ≤ Nat.floor vBarSqrtThree + 3 := by rw [floor_vBarSqrtThree]; norm_num
  rw [studentTT_eq_iInf_studentTJ hy0]
  have hstep : ∀ v : ℕ, (Nat.floor vBarSqrtThree + 3) - 1 ≤ v →
      studentTJ ((v + 2 : ℕ) : ℝ) √3 < studentTJ (v : ℝ) √3 := by
    intro v hv
    rw [floor_vBarSqrtThree] at hv
    have hv_real : vBarSqrtThree ≤ (v : ℝ) := by
      rw [vBarSqrtThree_def]
      have : (1320 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (by omega : 1320 ≤ v)
      linarith
    push_cast
    exact (lemma3_5 hv_real).2
  have heq := inf_eq_min_limit_of_step_two_lt hN (bddBelow_studentTJ √3)
    (tendsto_studentTJ_nat_atTop √3) hstep
  simpa only [studentTJ_def] using heq

/-- **Theorem 1.3(iii)** for `y = √3` (`Hu-Hu-Huang-Li-2026-2-6.tex:197, 629-636`). -/
theorem studentTH_sqrt_three :
    studentTH √3 =
      (Finset.Icc 3 (Nat.floor vBarSqrtThree + 3)).inf' (Finset.nonempty_Icc.mpr (by omega))
        (fun v : ℕ ↦ 2 - 2 * cdf (studentTMeasure (v : ℝ)) (√3 * √((v : ℝ) / ((v : ℝ) - 2)))) := by
  have hy0 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hN : 4 ≤ Nat.floor vBarSqrtThree + 3 := by rw [floor_vBarSqrtThree]; norm_num
  rw [studentTH_eq_iInf_one_sub_studentTJ hy0]
  have hstep : ∀ v : ℕ, (Nat.floor vBarSqrtThree + 3) - 1 ≤ v →
      studentTJ ((v + 2 : ℕ) : ℝ) √3 < studentTJ (v : ℝ) √3 := by
    intro v hv
    rw [floor_vBarSqrtThree] at hv
    have hv_real : vBarSqrtThree ≤ (v : ℝ) := by
      rw [vBarSqrtThree_def]
      have : (1320 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (by omega : 1320 ≤ v)
      linarith
    push_cast
    exact (lemma3_5 hv_real).2
  have heq := inf_one_sub_eq_finset_inf_of_step_two_lt (g := fun v : ℕ ↦ studentTJ (v : ℝ) √3)
    hN (bddBelow_one_sub_studentTJ √3) hstep
  simpa only [one_sub_studentTJ_eq] using heq

/-- **Theorem 1.3(ii)** for `√3 < y` (`Hu-Hu-Huang-Li-2026-2-6.tex:189, 573-588`). -/
theorem studentTT_of_gt_sqrt_three {y : ℝ} (hy : √3 < y) :
    studentTT y =
      (Finset.Icc 3 (Nat.floor (vZero y) + 3)).inf' (Finset.nonempty_Icc.mpr (by omega))
        (fun v : ℕ ↦ 2 * cdf (studentTMeasure (v : ℝ)) (y * √((v : ℝ) / ((v : ℝ) - 2))) - 1) := by
  have hy0 : 0 < y := by
    have hs : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hN : 4 ≤ Nat.floor (vZero y) + 3 := by
    have : 100 ≤ Nat.floor (vZero y) := Nat.le_floor (by norm_num; exact vZero_ge_hundred y)
    omega
  rw [studentTT_eq_iInf_studentTJ hy0]
  have hstep : ∀ v : ℕ, (Nat.floor (vZero y) + 3) - 1 ≤ v →
      (1 - studentTJ ((v + 2 : ℕ) : ℝ) y) < 1 - studentTJ (v : ℝ) y := by
    intro v hv
    have hv_real : vZero y ≤ (v : ℝ) := by
      have h1 : (Nat.floor (vZero y) : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast (by omega)
      exact (Nat.lt_floor_add_one (vZero y)).le.trans h1
    have hlt := (studentTG_lt_one_of_vZero_le hy hv_real).2
    push_cast
    linarith
  have hdual : (⨅ v : {v : ℕ // 3 ≤ v}, studentTJ (v.1 : ℝ) y) =
      ⨅ v : {v : ℕ // 3 ≤ v}, (1 - (1 - studentTJ (v.1 : ℝ) y)) := by
    congr 1 with v
    ring
  rw [hdual]
  have heq := inf_one_sub_eq_finset_inf_of_step_two_lt (g := fun v : ℕ ↦ 1 - studentTJ (v : ℝ) y)
    hN (by simpa only [sub_sub_cancel] using bddBelow_studentTJ y) hstep
  simpa only [sub_sub_cancel, studentTJ_def] using heq

/-- **Theorem 1.3(iii)** for `√3 < y` (`Hu-Hu-Huang-Li-2026-2-6.tex:199, 589-597`). -/
theorem studentTH_of_gt_sqrt_three {y : ℝ} (hy : √3 < y) :
    studentTH y =
      min ((Finset.Icc 3 (Nat.floor (vZero y) + 3)).inf' (Finset.nonempty_Icc.mpr (by omega))
          (fun v : ℕ ↦ 2 - 2 * cdf (studentTMeasure (v : ℝ)) (y * √((v : ℝ) / ((v : ℝ) - 2)))))
        (2 - 2 * cdf (gaussianReal 0 1) y) := by
  have hy0 : 0 < y := by
    have hs : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hN : 4 ≤ Nat.floor (vZero y) + 3 := by
    have : 100 ≤ Nat.floor (vZero y) := Nat.le_floor (by norm_num; exact vZero_ge_hundred y)
    omega
  rw [studentTH_eq_iInf_one_sub_studentTJ hy0]
  have hstep : ∀ v : ℕ, (Nat.floor (vZero y) + 3) - 1 ≤ v →
      (1 - studentTJ ((v + 2 : ℕ) : ℝ) y) < 1 - studentTJ (v : ℝ) y := by
    intro v hv
    have hv_real : vZero y ≤ (v : ℝ) := by
      have h1 : (Nat.floor (vZero y) : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast (by omega)
      exact (Nat.lt_floor_add_one (vZero y)).le.trans h1
    have hlt := (studentTG_lt_one_of_vZero_le hy hv_real).2
    push_cast
    linarith
  have hlim : Tendsto (fun v : ℕ ↦ 1 - studentTJ (v : ℝ) y) atTop
      (𝓝 (2 - 2 * cdf (gaussianReal 0 1) y)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_studentTJ_nat_atTop y)
    rwa [show (1 : ℝ) - (2 * cdf (gaussianReal 0 1) y - 1) =
      2 - 2 * cdf (gaussianReal 0 1) y by ring] at h
  have heq := inf_eq_min_limit_of_step_two_lt hN (bddBelow_one_sub_studentTJ y) hlim hstep
  simpa only [one_sub_studentTJ_eq] using heq

/-- **Theorem 1.3** (`\label{main-thm2}`, referred to as `Theorem 1.2` at line 618,
`Hu-Hu-Huang-Li-2026-2-6.tex:178-201`):
bundled evaluation of `studentTC`, `studentTT`, and `studentTH` across all parameter regimes. -/
theorem studentT_theorem_1_3 :
    (∀ {y : ℝ}, 0 < y → studentTC y = 1 / 2) ∧
      (∀ {y : ℝ}, 0 < y → y ≤ 1 → studentTT y = 2 * cdf (gaussianReal 0 1) y - 1) ∧
      (∀ {y : ℝ}, 1 < y → y < √3 →
        studentTT y =
          min ((Finset.Icc 3 (Nat.floor (vZero y) + 3)).inf'
                (Finset.nonempty_Icc.mpr (by omega))
              (fun v : ℕ ↦
                2 * cdf (studentTMeasure (v : ℝ)) (y * √((v : ℝ) / ((v : ℝ) - 2))) - 1))
            (2 * cdf (gaussianReal 0 1) y - 1)) ∧
      (studentTT √3 =
        min ((Finset.Icc 3 (Nat.floor vBarSqrtThree + 3)).inf'
              (Finset.nonempty_Icc.mpr (by omega))
            (fun v : ℕ ↦
              2 * cdf (studentTMeasure (v : ℝ)) (√3 * √((v : ℝ) / ((v : ℝ) - 2))) - 1))
          (2 * cdf (gaussianReal 0 1) √3 - 1)) ∧
      (∀ {y : ℝ}, √3 < y →
        studentTT y =
          (Finset.Icc 3 (Nat.floor (vZero y) + 3)).inf' (Finset.nonempty_Icc.mpr (by omega))
            (fun v : ℕ ↦
              2 * cdf (studentTMeasure (v : ℝ)) (y * √((v : ℝ) / ((v : ℝ) - 2))) - 1)) ∧
      (∀ {y : ℝ}, 0 < y → y ≤ 1 →
        studentTH y =
          min (2 - 2 * cdf (studentTMeasure (3 : ℝ)) (y * √((3 : ℝ) / ((3 : ℝ) - 2))))
            (2 - 2 * cdf (studentTMeasure (4 : ℝ)) (y * √((4 : ℝ) / ((4 : ℝ) - 2))))) ∧
      (∀ {y : ℝ}, 1 < y → y < √3 →
        studentTH y =
          (Finset.Icc 3 (Nat.floor (vZero y) + 3)).inf' (Finset.nonempty_Icc.mpr (by omega))
            (fun v : ℕ ↦
              2 - 2 * cdf (studentTMeasure (v : ℝ)) (y * √((v : ℝ) / ((v : ℝ) - 2))))) ∧
      (studentTH √3 =
        (Finset.Icc 3 (Nat.floor vBarSqrtThree + 3)).inf' (Finset.nonempty_Icc.mpr (by omega))
          (fun v : ℕ ↦
            2 - 2 * cdf (studentTMeasure (v : ℝ)) (√3 * √((v : ℝ) / ((v : ℝ) - 2))))) ∧
      (∀ {y : ℝ}, √3 < y →
        studentTH y =
          min ((Finset.Icc 3 (Nat.floor (vZero y) + 3)).inf'
                (Finset.nonempty_Icc.mpr (by omega))
              (fun v : ℕ ↦
                2 - 2 * cdf (studentTMeasure (v : ℝ)) (y * √((v : ℝ) / ((v : ℝ) - 2)))))
            (2 - 2 * cdf (gaussianReal 0 1) y)) :=
  ⟨fun _ ↦ studentTC_eq_half _,
   fun hy0 hy1 ↦ studentTT_of_Ioc hy0 hy1,
   fun hy1 hy2 ↦ studentTT_of_Ioo hy1 hy2,
   studentTT_sqrt_three,
   fun hy ↦ studentTT_of_gt_sqrt_three hy,
   fun hy0 hy1 ↦ studentTH_of_Ioc hy0 hy1,
   fun hy1 hy2 ↦ studentTH_of_Ioo hy1 hy2,
   studentTH_sqrt_three,
   fun hy ↦ studentTH_of_gt_sqrt_three hy⟩

section HasLawVariants

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : {v : ℕ // 3 ≤ v} → Ω → ℝ}

/-- Random-variable (`HasLaw`) formulation of Theorem 1.3(i)–(iii). -/
theorem studentT_theorem_1_3_of_hasLaw
    (hX : ∀ v : {v : ℕ // 3 ≤ v}, HasLaw (X v) (studentTMeasure (v.1 : ℝ)) P) :
    (∀ {y : ℝ}, 0 < y →
      (⨅ v : {v : ℕ // 3 ≤ v}, P.real {ω | X v ω ≤ y * ∫ ω', X v ω' ∂P}) = 1 / 2) ∧
      (∀ {y : ℝ}, 0 < y → y ≤ 1 →
        (⨅ v : {v : ℕ // 3 ≤ v},
          P.real {ω | |X v ω - ∫ ω', X v ω' ∂P| ≤ y * √(variance (X v) P)}) =
          2 * cdf (gaussianReal 0 1) y - 1) ∧
      (∀ {y : ℝ}, 1 < y → y < √3 →
        (⨅ v : {v : ℕ // 3 ≤ v},
          P.real {ω | |X v ω - ∫ ω', X v ω' ∂P| ≤ y * √(variance (X v) P)}) =
          min ((Finset.Icc 3 (Nat.floor (vZero y) + 3)).inf'
                (Finset.nonempty_Icc.mpr (by omega))
              (fun v : ℕ ↦
                2 * cdf (studentTMeasure (v : ℝ)) (y * √((v : ℝ) / ((v : ℝ) - 2))) - 1))
            (2 * cdf (gaussianReal 0 1) y - 1)) ∧
      ((⨅ v : {v : ℕ // 3 ≤ v},
          P.real {ω | |X v ω - ∫ ω', X v ω' ∂P| ≤ √3 * √(variance (X v) P)}) =
        min ((Finset.Icc 3 (Nat.floor vBarSqrtThree + 3)).inf'
              (Finset.nonempty_Icc.mpr (by omega))
            (fun v : ℕ ↦
              2 * cdf (studentTMeasure (v : ℝ)) (√3 * √((v : ℝ) / ((v : ℝ) - 2))) - 1))
          (2 * cdf (gaussianReal 0 1) √3 - 1)) ∧
      (∀ {y : ℝ}, √3 < y →
        (⨅ v : {v : ℕ // 3 ≤ v},
          P.real {ω | |X v ω - ∫ ω', X v ω' ∂P| ≤ y * √(variance (X v) P)}) =
          (Finset.Icc 3 (Nat.floor (vZero y) + 3)).inf' (Finset.nonempty_Icc.mpr (by omega))
            (fun v : ℕ ↦
              2 * cdf (studentTMeasure (v : ℝ)) (y * √((v : ℝ) / ((v : ℝ) - 2))) - 1)) ∧
      (∀ {y : ℝ}, 0 < y → y ≤ 1 →
        (⨅ v : {v : ℕ // 3 ≤ v},
          P.real {ω | y * √(variance (X v) P) ≤ |X v ω - ∫ ω', X v ω' ∂P|}) =
          min (2 - 2 * cdf (studentTMeasure (3 : ℝ)) (y * √((3 : ℝ) / ((3 : ℝ) - 2))))
            (2 - 2 * cdf (studentTMeasure (4 : ℝ)) (y * √((4 : ℝ) / ((4 : ℝ) - 2))))) ∧
      (∀ {y : ℝ}, 1 < y → y < √3 →
        (⨅ v : {v : ℕ // 3 ≤ v},
          P.real {ω | y * √(variance (X v) P) ≤ |X v ω - ∫ ω', X v ω' ∂P|}) =
          (Finset.Icc 3 (Nat.floor (vZero y) + 3)).inf' (Finset.nonempty_Icc.mpr (by omega))
            (fun v : ℕ ↦
              2 - 2 * cdf (studentTMeasure (v : ℝ)) (y * √((v : ℝ) / ((v : ℝ) - 2))))) ∧
      ((⨅ v : {v : ℕ // 3 ≤ v},
          P.real {ω | √3 * √(variance (X v) P) ≤ |X v ω - ∫ ω', X v ω' ∂P|}) =
        (Finset.Icc 3 (Nat.floor vBarSqrtThree + 3)).inf' (Finset.nonempty_Icc.mpr (by omega))
          (fun v : ℕ ↦
            2 - 2 * cdf (studentTMeasure (v : ℝ)) (√3 * √((v : ℝ) / ((v : ℝ) - 2))))) ∧
      (∀ {y : ℝ}, √3 < y →
        (⨅ v : {v : ℕ // 3 ≤ v},
          P.real {ω | y * √(variance (X v) P) ≤ |X v ω - ∫ ω', X v ω' ∂P|}) =
          min ((Finset.Icc 3 (Nat.floor (vZero y) + 3)).inf'
                (Finset.nonempty_Icc.mpr (by omega))
              (fun v : ℕ ↦
                2 - 2 * cdf (studentTMeasure (v : ℝ)) (y * √((v : ℝ) / ((v : ℝ) - 2)))))
            (2 - 2 * cdf (gaussianReal 0 1) y)) := by
  refine ⟨fun hy0 ↦ ?_, fun hy0 hy1 ↦ ?_, fun hy1 hy2 ↦ ?_, ?_, fun hy ↦ ?_,
    fun hy0 hy1 ↦ ?_, fun hy1 hy2 ↦ ?_, ?_, fun hy ↦ ?_⟩
  · rw [probC_eq_of_hasLaw hX, ← studentTC_def]
    exact studentTC_eq_half _
  · rw [probT_eq_of_hasLaw hX, ← studentTT_def]
    exact studentTT_of_Ioc hy0 hy1
  · rw [probT_eq_of_hasLaw hX, ← studentTT_def]
    exact studentTT_of_Ioo hy1 hy2
  · rw [probT_eq_of_hasLaw hX, ← studentTT_def]
    exact studentTT_sqrt_three
  · rw [probT_eq_of_hasLaw hX, ← studentTT_def]
    exact studentTT_of_gt_sqrt_three hy
  · rw [probH_eq_of_hasLaw hX, ← studentTH_def]
    exact studentTH_of_Ioc hy0 hy1
  · rw [probH_eq_of_hasLaw hX, ← studentTH_def]
    exact studentTH_of_Ioo hy1 hy2
  · rw [probH_eq_of_hasLaw hX, ← studentTH_def]
    exact studentTH_sqrt_three
  · rw [probH_eq_of_hasLaw hX, ← studentTH_def]
    exact studentTH_of_gt_sqrt_three hy

end HasLawVariants

/-- Non-vacuity witness for Section 3 cutoff hypotheses and the joint Student's $t$ / Laplace
random-variable families: `vBarSqrtThree ≤ 1320` yields `1 < studentTG 1320 √3`, and
`Measure.infinitePi` realizes both `(X_t v)_{v ≥ 3}` and `(X_lap μ b)_{μ, b > 0}` on a single
probability space `(Ω, P)` satisfying all `HasLaw` hypotheses jointly. -/
theorem section3_hypotheses_nonvacuous :
    (∃ v : ℝ, vBarSqrtThree ≤ v ∧ 1 < studentTG v √3) ∧
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (X_t : {v : ℕ // 3 ≤ v} → Ω → ℝ) (X_lap : ℝ × {b : ℝ // 0 < b} → Ω → ℝ),
        (∀ v : {v : ℕ // 3 ≤ v}, HasLaw (X_t v) (studentTMeasure (v.1 : ℝ)) P) ∧
          (∀ p : ℝ × {b : ℝ // 0 < b}, HasLaw (X_lap p) (laplaceMeasure p.1 p.2) P)) := by
  let law : {v : ℕ // 3 ≤ v} ⊕ (ℝ × {b : ℝ // 0 < b}) → Measure ℝ :=
    Sum.elim (fun v ↦ studentTMeasure (v.1 : ℝ)) (fun p ↦ laplaceMeasure p.1 p.2)
  let _ : ∀ i, IsProbabilityMeasure (law i) := by
    rintro (v | p)
    · exact isProbabilityMeasure_studentTMeasure
        (by exact_mod_cast (by have := v.prop; omega : 0 < v.1))
    · exact isProbabilityMeasure_laplaceMeasure p.2.prop p.1
  refine ⟨⟨1320, by rw [vBarSqrtThree_def]; norm_num, (lemma3_5 (by
    rw [vBarSqrtThree_def]; norm_num)).1⟩,
    {v : ℕ // 3 ≤ v} ⊕ (ℝ × {b : ℝ // 0 < b}) → ℝ, inferInstance,
    Measure.infinitePi law, inferInstance,
    fun v ω ↦ ω (Sum.inl v), fun p ω ↦ ω (Sum.inr p), ?_, ?_⟩
  · intro v
    exact (measurePreserving_eval_infinitePi law (Sum.inl v)).hasLaw
  · intro p
    exact (measurePreserving_eval_infinitePi law (Sum.inr p)).hasLaw

end Papers.arxiv_2602_06758
