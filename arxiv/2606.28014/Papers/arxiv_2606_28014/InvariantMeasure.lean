module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joe Fox, Thomas Garrity, "The Natural
   Extension for the Triangle Map (a Multi-dimensional Continued Fraction) with An Internal
   Symmetry from Young Conjugation", arXiv:2606.28014 (v2), https://arxiv.org/abs/2606.28014.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2606_28014.LebesgueNonInvariance

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Invariant Measures for the Triangle Map and Accelerated Gauss Map

Formalization of Subsections 12.1–12.2 of Joe Fox and Thomas Garrity, *The Natural Extension for
the Triangle Map (a Multi-dimensional Continued Fraction) with An Internal Symmetry from Young
Conjugation* (`arXiv:2606.28014v2`, `Garrity-Fox_Tree_Structure.tex`, lines 2211–2266), proved
under standard Lean axioms.

## Main declarations

- **Weighted simplex volumes and fiber integrals (Sections 12.1–12.2)**:
  `volume_stdOpenSimplex`, `volume_weightedSimplex`, `volume_weightedSimplex_closed`,
  `triFiber`, `triFiberClosed`, `fiberVolumeTri`, `fastFiber`, `fiberVolumeFast`,
  `volume_triFiber`, `volume_triFiberClosed`, `setIntegral_one_triFiber`,
  `setIntegral_one_triFiberClosed`, `setIntegral_one_triFiber_three`, `volume_fastFiber`,
  `setIntegral_one_fastFiber`, `setIntegral_one_fastFiber_three`.
- **Measure-preserving natural extensions and invariant measures (Sections 12.1–12.2)**:
  `measurable_affineTriMap`, `measurable_affineFastMap`, `isOpen_affineFastImg`,
  `measurePreserving_affineTriMap`, `measurePreserving_affineFastMap`, `triInvariantMeasure`,
  `fastInvariantMeasure`, `triStdInvariantMeasure`, `fastStdInvariantMeasure`,
  `measurePreserving_fst_affinePartSpace`, `measurePreserving_fst_affineNablaZero`,
  `measurePreserving_affineBaseTriMap`, `measurePreserving_affineBaseTriMap_std`,
  `measurePreserving_affineBaseFastMap`, `measurePreserving_affineBaseFastMap_std`.

## Source correspondence

Compiled `Garrity-Fox_Tree_Structure.tex` (`arXiv:2606.28014v2`, Section 12):
- Section 12.1 (lines 2211–2236): fiber volume $f(t) = 1 / (m! \prod_{i=1}^m t_i)$, explicit
  $m = 3, N = 1$ evaluation $1 / (3 \cdot 2 \cdot t_1 t_2 t_3)$, Lebesgue invariance of
  $\tilde{T}^A$, and pushforward invariance of $f(t)\,d\mu$ and $d\mu / \prod_i t_i$ under $T^A$.
- Section 12.2 (lines 2239–2266): fiber volume
  $g(t) = 1 / (m! (\prod_{i=1}^{m-1} t_i)(1 + t_m))$, explicit $m = 3, N = 1$ evaluation
  $1 / (3 \cdot 2 \cdot t_1 t_2 (1 + t_3))$, Lebesgue invariance of $\tilde{G}^A$, and
  pushforward invariance of $g(t)\,d\mu$ and $d\mu / (t_1 \cdots t_{m-1}(1 + t_m))$ under $G^A$.
-/

public section

namespace Papers.arxiv_2606_28014

open MeasureTheory
open scoped BigOperators ENNReal Pointwise Topology

/-! ## Weighted Simplex Volumes and Fiber Integrals (Sections 12.1–12.2) -/

section FiberVolumes

/-- The standard open $m$-simplex $\{v \in \mathbb{R}^m \mid v_i > 0,\; \sum_i v_i < 1\}$ has
Lebesgue measure $1 / m!$. -/
theorem volume_stdOpenSimplex (m : ℕ) :
    volume {v : Fin m → ℝ | (∀ i, 0 < v i) ∧ ∑ i, v i < 1} =
      ENNReal.ofReal (1 / (m.factorial : ℝ)) := by
  induction m with
  | zero =>
      have hset : {v : Fin 0 → ℝ | (∀ i, 0 < v i) ∧ ∑ i, v i < 1} =
          Set.univ.pi (fun _ : Fin 0 ↦ (Set.univ : Set ℝ)) := by
        ext v; simp
      rw [hset, volume_pi, Measure.pi_pi]
      simp
  | succ m ih =>
      let S : Set (Fin (m + 1) → ℝ) := {v | (∀ i, 0 < v i) ∧ ∑ i, v i < 1}
      let S' : Set (Fin m → ℝ) := {y | (∀ i, 0 < y i) ∧ ∑ i, y i < 1}
      let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      have hSm : MeasurableSet S := by
        have heq : S = (⋂ i : Fin (m + 1), {v | 0 < v i}) ∩ {v | ∑ i, v i < 1} := by
          ext v; simp [S]
        rw [heq]
        have hsum_cont : Continuous (fun v : Fin (m + 1) → ℝ ↦ ∑ i, v i) := by fun_prop
        exact (MeasurableSet.iInter fun i ↦
          (isOpen_lt continuous_const (continuous_apply i)).measurableSet).inter
            (isOpen_lt hsum_cont continuous_const).measurableSet
      have hvol : volume S = volume (e '' S) := by
        rw [← hmp.measure_preimage (e.measurableSet_image.mpr hSm).nullMeasurableSet,
          Set.preimage_image_eq _ e.injective]
      have himg : e '' S = {p : ℝ × (Fin m → ℝ) | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧
          (∀ i, 0 < p.2 i) ∧ ∑ i, p.2 i < 1 - p.1} := by
        ext ⟨x, y⟩
        have hmem : (x, y) ∈ e '' S ↔ e.symm (x, y) ∈ S :=
          ⟨by rintro ⟨v, hv, hve⟩; rwa [← hve, e.symm_apply_apply],
            fun h ↦ ⟨e.symm (x, y), h, e.apply_symm_apply _⟩⟩
        rw [hmem]
        have h0 : Fin.insertNthEquiv (fun _ ↦ ℝ) 0 (x, y) 0 = x := by
          simp [Fin.insertNthEquiv]
        have hs : ∀ i : Fin m, Fin.insertNthEquiv (fun _ ↦ ℝ) 0 (x, y) i.succ = y i := fun i ↦ by
          simp [Fin.insertNthEquiv]
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, S, Set.mem_ofPred_eq,
          Set.mem_Ioo, Fin.sum_univ_succ, h0, hs]
        refine ⟨fun ⟨hpos, hsum⟩ ↦ ?_, fun ⟨⟨hx0, _⟩, hypos, hsum⟩ ↦ ?_⟩
        · have hx0 : 0 < x := by simpa [h0] using hpos 0
          have hypos : ∀ i : Fin m, 0 < y i := fun i ↦ by simpa [hs] using hpos i.succ
          have hysum : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ ↦ (hypos i).le
          exact ⟨⟨hx0, by linarith⟩, hypos, by linarith⟩
        · exact ⟨fun i ↦ Fin.cases (by simpa [h0] using hx0)
            (fun j ↦ by simpa [hs] using hypos j) i, by linarith⟩
      rw [hvol, Measure.volume_eq_prod, Measure.prod_apply (e.measurableSet_image.mpr hSm), himg]
      have hfib : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × (Fin m → ℝ) | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧
          (∀ i, 0 < p.2 i) ∧ ∑ i, p.2 i < 1 - p.1}) =
          (Set.Ioo (0 : ℝ) 1).indicator
            (fun x ↦ ENNReal.ofReal ((1 - x) ^ m) * ENNReal.ofReal (1 / (m.factorial : ℝ))) x := by
        intro x
        by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
        · rw [Set.indicator_of_mem hx]
          have h1x : 0 < 1 - x := sub_pos.mpr hx.2
          have hsc : Prod.mk x ⁻¹' {p : ℝ × (Fin m → ℝ) | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧
              (∀ i, 0 < p.2 i) ∧ ∑ i, p.2 i < 1 - p.1} = (1 - x) • S' := by
            ext y
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, hx, true_and, Set.mem_smul_set, S']
            refine ⟨fun ⟨hy, hsum⟩ ↦
              ⟨(1 - x)⁻¹ • y, ⟨fun i ↦ mul_pos (inv_pos.mpr h1x) (hy i), ?_⟩,
                by simp [smul_smul, mul_inv_cancel₀ h1x.ne']⟩, ?_⟩
            · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
              rw [inv_mul_lt_iff₀ h1x]; linarith
            · rintro ⟨z, ⟨hz, hsum⟩, rfl⟩
              refine ⟨fun i ↦ mul_pos h1x (hz i), ?_⟩
              simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
              nlinarith
          rw [hsc, Measure.addHaar_smul, ih, Module.finrank_fin_fun, abs_of_pos (pow_pos h1x m)]
        · rw [Set.indicator_of_notMem hx]
          have hemp : Prod.mk x ⁻¹' {p : ℝ × (Fin m → ℝ) | p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧
              (∀ i, 0 < p.2 i) ∧ ∑ i, p.2 i < 1 - p.1} = ∅ := by
            ext y
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            exact fun h ↦ hx h.1
          rw [hemp, measure_empty]
      simp_rw [hfib]
      rw [lintegral_indicator measurableSet_Ioo,
        lintegral_mul_const _ (by fun_prop)]
      have hint : ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - x) ^ m) =
          ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal]
        · congr 1
          rw [← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ m) (1 : ℝ)
            (a := (0 : ℝ)) (b := 1)
          simp only [sub_zero, sub_self, integral_pow, zero_pow (Nat.succ_ne_zero m),
            sub_zero, one_pow] at hsub
          exact hsub
        · exact ((continuous_const.sub continuous_id).pow m).continuousOn.integrableOn_Icc.mono_set
            Set.Ioo_subset_Icc_self
        · exact (ae_restrict_iff' measurableSet_Ioo).mpr
            (Filter.Eventually.of_forall fun x hx ↦ pow_nonneg (sub_nonneg.mpr hx.2.le) m)
      rw [hint, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp

/-- The open weighted $m$-simplex $\{u \in \mathbb{R}^m \mid u_i > 0,\; \sum_i w_i u_i < N\}$
has Lebesgue measure $N^m / (m! \prod_i w_i)$ for positive weights $w_i > 0$ and $N > 0$. -/
theorem volume_weightedSimplex {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {N : ℝ} (hN : 0 < N) :
    volume {u : Fin m → ℝ | (∀ i, 0 < u i) ∧ ∑ i, w i * u i < N} =
      ENNReal.ofReal (N ^ m / ((m.factorial : ℝ) * ∏ i, w i)) := by
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun v i ↦ (N / w i) * v i
      map_add' := fun u v ↦ funext fun i ↦ by simp [mul_add]
      map_smul' := fun r v ↦ funext fun i ↦ by simp; ring }
  have himg : L '' {v : Fin m → ℝ | (∀ i, 0 < v i) ∧ ∑ i, v i < 1} =
      {u : Fin m → ℝ | (∀ i, 0 < u i) ∧ ∑ i, w i * u i < N} := by
    ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq, L, LinearMap.coe_mk, AddHom.coe_mk]
    refine ⟨?_, fun ⟨hu, hsum⟩ ↦ ⟨fun i ↦ (w i / N) * u i, ?_, ?_⟩⟩
    · rintro ⟨v, ⟨hv, hsum⟩, rfl⟩
      refine ⟨fun i ↦ mul_pos (div_pos hN (hw i)) (hv i), ?_⟩
      have hterm : ∑ i, w i * (N / w i * v i) = N * ∑ i, v i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by field_simp [(hw i).ne']
      rw [hterm]; nlinarith
    · refine ⟨fun i ↦ mul_pos (div_pos (hw i) hN) (hu i), ?_⟩
      have hterm : ∑ i, w i / N * u i = (∑ i, w i * u i) / N := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hterm, div_lt_one hN]; exact hsum
    · ext i; field_simp [(hw i).ne', hN.ne']
  have hdet : LinearMap.det L = ∏ i, (N / w i) := by
    rw [← LinearMap.det_toMatrix' L]
    have hM : LinearMap.toMatrix' L = Matrix.diagonal (fun i : Fin m ↦ N / w i) := by
      ext i j
      rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hM, Matrix.det_diagonal]
  rw [← himg, Measure.addHaar_image_linearMap, hdet, volume_stdOpenSimplex m]
  have hprod_pos : 0 < ∏ i : Fin m, (N / w i) := Finset.prod_pos fun i _ ↦ div_pos hN (hw i)
  rw [abs_of_pos hprod_pos, ← ENNReal.ofReal_mul hprod_pos.le]
  congr 1
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp

private lemma volume_sum_weighted_eq_zero {m : ℕ} {w : Fin m → ℝ}
    (hw : ∃ i, w i ≠ 0) (c : ℝ) :
    volume {u : Fin m → ℝ | ∑ i, w i * u i = c} = 0 := by
  let φ : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ∑ i, w i * u i
      map_add' := fun u v ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  obtain ⟨i, hi⟩ := hw
  have hφ : φ ≠ 0 := by
    intro h0
    have hval := LinearMap.congr_fun h0 (Pi.single i 1)
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at hval
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (by simp)] at hval
    simp only [Pi.single_eq_same, mul_one] at hval
    exact hi hval
  exact volume_linear_eq_zero φ hφ c

/-- The closed weighted $m$-simplex $\{u \in \mathbb{R}^m \mid u_i \ge 0,\; \sum_i w_i u_i \le N\}$
has the same Lebesgue measure $N^m / (m! \prod_i w_i)$ as the open weighted simplex. -/
theorem volume_weightedSimplex_closed {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {N : ℝ} (hN : 0 < N) :
    volume {u : Fin m → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, w i * u i ≤ N} =
      ENNReal.ofReal (N ^ m / ((m.factorial : ℝ) * ∏ i, w i)) := by
  let O : Set (Fin m → ℝ) := {u | (∀ i, 0 < u i) ∧ ∑ i, w i * u i < N}
  let C : Set (Fin m → ℝ) := {u | (∀ i, 0 ≤ u i) ∧ ∑ i, w i * u i ≤ N}
  have hOC : O ⊆ C := fun u ⟨hu, hsum⟩ ↦ ⟨fun i ↦ (hu i).le, hsum.le⟩
  have hdiff : volume (C \ O) = 0 := by
    cases m with
    | zero =>
        have hemp : C \ O = ∅ := by
          ext u; simp [C, O, hN]
        rw [hemp, measure_empty]
    | succ m =>
        have hsub : C \ O ⊆ (⋃ i : Fin (m + 1), {u : Fin (m + 1) → ℝ | u i = 0}) ∪
            {u : Fin (m + 1) → ℝ | ∑ i, w i * u i = N} := by
          intro u ⟨⟨hu, hsum⟩, hnot⟩
          by_cases heq : ∑ i, w i * u i = N
          · right; exact heq
          · left
            have hlt : ∑ i, w i * u i < N := lt_of_le_of_ne hsum heq
            have hnotall : ¬ ∀ i, 0 < u i := fun hall ↦ hnot ⟨hall, hlt⟩
            push Not at hnotall
            obtain ⟨i, hi⟩ := hnotall
            exact Set.mem_iUnion.mpr ⟨i, le_antisymm hi (hu i)⟩
        refine measure_mono_null hsub (measure_union_null (measure_iUnion_null fun i ↦ ?_) ?_)
        · have heq : {u : Fin (m + 1) → ℝ | u i = 0} =
              {u : Fin (m + 1) → ℝ | ∑ j, (if j = i then (1 : ℝ) else 0) * u j = 0} := by
            ext u; simp
          rw [heq]
          exact volume_sum_weighted_eq_zero ⟨i, by simp⟩ 0
        · exact volume_sum_weighted_eq_zero ⟨0, (hw 0).ne'⟩ N
  have heq_vol : volume C = volume O := by
    refine le_antisymm ?_ (measure_mono hOC)
    calc
      volume C ≤ volume (O ∪ (C \ O)) := measure_mono (fun u hu ↦ by
        by_cases h : u ∈ O
        · exact Or.inl h
        · exact Or.inr ⟨hu, h⟩)
      _ ≤ volume O + volume (C \ O) := measure_union_le _ _
      _ = volume O := by rw [hdiff, add_zero]
  rw [heq_vol]
  exact volume_weightedSimplex hw hN

/-- The open fiber of $\tilde{\triangle}_m^A(N)$ over $t \in \mathbb{R}^m$. -/
def triFiber (m : ℕ) (N : ℝ) (t : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {u | (∀ i, 0 < u i) ∧ ∑ i, t i * u i < N}
lemma triFiber_def (m : ℕ) (N : ℝ) (t : Fin m → ℝ) :
    triFiber m N t = {u | (∀ i, 0 < u i) ∧ ∑ i, t i * u i < N} := by rfl
@[simp, grind =] lemma mem_triFiber_iff {m : ℕ} {N : ℝ} {t u : Fin m → ℝ} :
    u ∈ triFiber m N t ↔ (∀ i, 0 < u i) ∧ ∑ i, t i * u i < N := by rfl

/-- The closed fiber $D(t) = \{u \in \mathbb{R}^m \mid u_i \ge 0,\; \sum_i t_i u_i \le N\}$
from Section 12.1. -/
def triFiberClosed (m : ℕ) (N : ℝ) (t : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∑ i, t i * u i ≤ N}
lemma triFiberClosed_def (m : ℕ) (N : ℝ) (t : Fin m → ℝ) :
    triFiberClosed m N t = {u | (∀ i, 0 ≤ u i) ∧ ∑ i, t i * u i ≤ N} := by rfl
@[simp, grind =] lemma mem_triFiberClosed_iff {m : ℕ} {N : ℝ} {t u : Fin m → ℝ} :
    u ∈ triFiberClosed m N t ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, t i * u i ≤ N := by rfl

/-- Fiber volume density $f(t) = N^m / (m! \prod_{i=1}^m t_i)$ for $T^A$. -/
noncomputable def fiberVolumeTri (m : ℕ) (N : ℝ) (t : Fin m → ℝ) : ℝ :=
  N ^ m / ((m.factorial : ℝ) * ∏ i, t i)
lemma fiberVolumeTri_def (m : ℕ) (N : ℝ) :
    fiberVolumeTri m N = fun t ↦ N ^ m / ((m.factorial : ℝ) * ∏ i, t i) := by rfl
@[simp, grind =] lemma fiberVolumeTri_apply (m : ℕ) (N : ℝ) (t : Fin m → ℝ) :
    fiberVolumeTri m N t = N ^ m / ((m.factorial : ℝ) * ∏ i, t i) := by rfl

/-- The fiber $D_G(t) = \{u \in \mathbb{R}^m \mid (t, u) \in \tilde{\nabla}_0^A(N)\}$ for
$G^A$ from Section 12.2. -/
def fastFiber (m : ℕ) [NeZero m] (N : ℝ) (t : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {u | (t, u) ∈ affineNablaZero m N}
lemma fastFiber_def (m : ℕ) [NeZero m] (N : ℝ) (t : Fin m → ℝ) :
    fastFiber m N t = {u | (t, u) ∈ affineNablaZero m N} := by rfl
@[simp, grind =] lemma mem_fastFiber_iff {m : ℕ} [NeZero m] {N : ℝ} {t u : Fin m → ℝ} :
    u ∈ fastFiber m N t ↔ (t, u) ∈ affineNablaZero m N := by rfl

/-- Fiber volume density $g(t) = N^m / (m! (\prod_{i < m} t_i)(1 + t_m))$ for $G^A$. -/
noncomputable def fiberVolumeFast (m : ℕ) [NeZero m] (N : ℝ) (t : Fin m → ℝ) : ℝ :=
  N ^ m / ((m.factorial : ℝ) * ∏ i, if i = affineIdxLast m then 1 + t i else t i)
lemma fiberVolumeFast_def (m : ℕ) [NeZero m] (N : ℝ) :
    fiberVolumeFast m N =
      fun t ↦ N ^ m / ((m.factorial : ℝ) * ∏ i, if i = affineIdxLast m then 1 + t i else t i) := by
  rfl
@[simp, grind =] lemma fiberVolumeFast_apply (m : ℕ) [NeZero m] (N : ℝ) (t : Fin m → ℝ) :
    fiberVolumeFast m N t =
      N ^ m / ((m.factorial : ℝ) * ∏ i, if i = affineIdxLast m then 1 + t i else t i) := by rfl

private lemma fastFiber_eq_weightedSimplex {m : ℕ} [NeZero m] {N : ℝ} {t : Fin m → ℝ}
    (ht : t ∈ affineSimplex m) :
    fastFiber m N t =
      {u : Fin m → ℝ | (∀ i, 0 < u i) ∧
        ∑ i, (if i = affineIdxLast m then 1 + t i else t i) * u i < N} := by
  ext u
  rw [mem_fastFiber_iff, mem_affineNablaZero_iff, mem_affinePartSpace_iff]
  have hsum : ∑ i, (if i = affineIdxLast m then 1 + t i else t i) * u i =
      u (affineIdxLast m) + ∑ i, t i * u i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (affineIdxLast m)),
      ← Finset.add_sum_erase _ (fun i ↦ t i * u i) (Finset.mem_univ (affineIdxLast m))]
    simp only [↓reduceIte]
    have hrest : ∑ i ∈ Finset.univ.erase (affineIdxLast m),
        (if i = affineIdxLast m then 1 + t i else t i) * u i =
        ∑ i ∈ Finset.univ.erase (affineIdxLast m), t i * u i :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_right_iff.mpr fun h ↦
        (Finset.ne_of_mem_erase hi h).elim]
    rw [hrest]; ring
  simp only [Set.mem_ofPred_eq, ht, true_and, hsum]
  refine ⟨fun ⟨⟨hu, _⟩, hlt⟩ ↦ ⟨hu, by linarith⟩, fun ⟨hu, hlt⟩ ↦ ?_⟩
  have hlast := hu (affineIdxLast m)
  exact ⟨⟨hu, by linarith⟩, by linarith⟩

/-- Section 12.1: volume of the open fiber `triFiber m N t` equals `fiberVolumeTri m N t`. -/
theorem volume_triFiber {m : ℕ} [NeZero m] {N : ℝ} (hN : 0 < N) {t : Fin m → ℝ}
    (ht : t ∈ affineSimplex m) :
    volume (triFiber m N t) = ENNReal.ofReal (fiberVolumeTri m N t) :=
  volume_weightedSimplex (affineSimplex_pos ht) hN

/-- Section 12.1: volume of the closed fiber `triFiberClosed m N t` equals
`fiberVolumeTri m N t`. -/
theorem volume_triFiberClosed {m : ℕ} [NeZero m] {N : ℝ} (hN : 0 < N) {t : Fin m → ℝ}
    (ht : t ∈ affineSimplex m) :
    volume (triFiberClosed m N t) = ENNReal.ofReal (fiberVolumeTri m N t) :=
  volume_weightedSimplex_closed (affineSimplex_pos ht) hN

/-- Section 12.1: fiber integral $\int_{D(t)} du_1 \cdots du_m = N^m / (m! \prod_i t_i)$ on the
open fiber. -/
theorem setIntegral_one_triFiber {m : ℕ} [NeZero m] {N : ℝ} (hN : 0 < N) {t : Fin m → ℝ}
    (ht : t ∈ affineSimplex m) :
    ∫ _ in triFiber m N t, (1 : ℝ) = fiberVolumeTri m N t := by
  have hnn : 0 ≤ fiberVolumeTri m N t := by
    rw [fiberVolumeTri_apply]
    exact div_nonneg (pow_nonneg hN.le m)
      (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ ↦ (affineSimplex_pos ht i).le))
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, volume_triFiber hN ht,
    ENNReal.toReal_ofReal hnn]

/-- Section 12.1: fiber integral $\int_{D(t)} du_1 \cdots du_m = N^m / (m! \prod_i t_i)$ on the
closed fiber $D(t)$. -/
theorem setIntegral_one_triFiberClosed {m : ℕ} [NeZero m] {N : ℝ} (hN : 0 < N) {t : Fin m → ℝ}
    (ht : t ∈ affineSimplex m) :
    ∫ _ in triFiberClosed m N t, (1 : ℝ) = fiberVolumeTri m N t := by
  have hnn : 0 ≤ fiberVolumeTri m N t := by
    rw [fiberVolumeTri_apply]
    exact div_nonneg (pow_nonneg hN.le m)
      (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ ↦ (affineSimplex_pos ht i).le))
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, volume_triFiberClosed hN ht,
    ENNReal.toReal_ofReal hnn]

/-- Section 12.1 explicit $m = 3, N = 1$ evaluation:
$\int_{D(t)} du_1\,du_2\,du_3 = 1 / (3 \cdot 2 \cdot t_1 t_2 t_3)$. -/
theorem setIntegral_one_triFiber_three {t : Fin 3 → ℝ} (ht : t ∈ affineSimplex 3) :
    ∫ _ in triFiberClosed 3 1 t, (1 : ℝ) = 1 / (3 * 2 * (t 0 * t 1 * t 2)) := by
  rw [setIntegral_one_triFiberClosed zero_lt_one ht, fiberVolumeTri_apply, Fin.prod_univ_three]
  norm_num [Nat.factorial]

/-- Section 12.2: volume of the fiber `fastFiber m N t` equals `fiberVolumeFast m N t`. -/
theorem volume_fastFiber {m : ℕ} [NeZero m] {N : ℝ} (hN : 0 < N) {t : Fin m → ℝ}
    (ht : t ∈ affineSimplex m) :
    volume (fastFiber m N t) = ENNReal.ofReal (fiberVolumeFast m N t) := by
  rw [fastFiber_eq_weightedSimplex ht]
  refine volume_weightedSimplex (fun i ↦ ?_) hN
  split_ifs
  · linarith [affineSimplex_pos ht i]
  · exact affineSimplex_pos ht i

/-- Section 12.2: fiber integral $\int_{D_G(t)} du_1 \cdots du_m = N^m / (m! (\prod_{i < m} t_i)
(1 + t_m))$. -/
theorem setIntegral_one_fastFiber {m : ℕ} [NeZero m] {N : ℝ} (hN : 0 < N) {t : Fin m → ℝ}
    (ht : t ∈ affineSimplex m) :
    ∫ _ in fastFiber m N t, (1 : ℝ) = fiberVolumeFast m N t := by
  have hnn : 0 ≤ fiberVolumeFast m N t := by
    rw [fiberVolumeFast_apply]
    refine div_nonneg (pow_nonneg hN.le m) (mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun i _ ↦ ?_))
    split_ifs
    · linarith [affineSimplex_pos ht i]
    · exact (affineSimplex_pos ht i).le
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, volume_fastFiber hN ht,
    ENNReal.toReal_ofReal hnn]

/-- Section 12.2 explicit $m = 3, N = 1$ evaluation:
$\int_{D_G(t)} du_1\,du_2\,du_3 = 1 / (3 \cdot 2 \cdot t_1 t_2 (1 + t_3))$. -/
theorem setIntegral_one_fastFiber_three {t : Fin 3 → ℝ} (ht : t ∈ affineSimplex 3) :
    ∫ _ in fastFiber 3 1 t, (1 : ℝ) = 1 / (3 * 2 * (t 0 * t 1 * (1 + t 2))) := by
  rw [setIntegral_one_fastFiber zero_lt_one ht, fiberVolumeFast_apply, Fin.prod_univ_three]
  have h0 : (0 : Fin 3) ≠ affineIdxLast 3 := by decide
  have h1 : (1 : Fin 3) ≠ affineIdxLast 3 := by decide
  have h2 : (2 : Fin 3) = affineIdxLast 3 := by decide
  simp only [h0, h1, h2, ↓reduceIte]
  norm_num [Nat.factorial]

end FiberVolumes

/-! ## Measure-Preserving Natural Extensions and Invariant Measures -/

section InvariantMeasures

private lemma measurable_affineBaseStepZero (m : ℕ) [NeZero m] :
    Measurable (affineBaseStepZero m) := by
  refine Measurable.of_eval fun i ↦ ?_
  have hfun : (fun t ↦ affineBaseStepZero m t i) =
      fun t ↦ if h : i.1 + 1 < m then t ⟨i.1 + 1, h⟩ / t 0 else (1 - t 0) / t 0 :=
    funext fun t ↦ affineBaseStepZero_apply t i
  rw [hfun]
  by_cases h : i.1 + 1 < m
  · simp only [h, ↓reduceDIte]
    exact (measurable_pi_apply _).div (measurable_pi_apply 0)
  · simp only [h, ↓reduceDIte]
    exact (measurable_const.sub (measurable_pi_apply 0)).div (measurable_pi_apply 0)

private lemma measurable_affineBaseStepOne (m : ℕ) [NeZero m] :
    Measurable (affineBaseStepOne m) := by
  refine Measurable.of_eval fun i ↦ ?_
  have hfun : (fun t ↦ affineBaseStepOne m t i) =
      fun t ↦ t i / (1 - t (affineIdxLast m)) :=
    funext fun t ↦ affineBaseStepOne_apply t i
  rw [hfun]
  exact (measurable_pi_apply i).div (measurable_const.sub (measurable_pi_apply (affineIdxLast m)))

private lemma measurable_affineBaseFastStep (m : ℕ) [NeZero m] (n : ℕ) :
    Measurable (affineBaseFastStep m n) := by
  refine Measurable.of_eval fun i ↦ ?_
  have hfun : (fun t ↦ affineBaseFastStep m n t i) = fun t ↦
      if h : i.1 + 1 < m then t ⟨i.1 + 1, h⟩ / t 0
      else (1 - t 0 - (n : ℝ) * t (affineIdxLast m)) / t 0 :=
    funext fun t ↦ affineBaseFastStep_apply m n t i
  rw [hfun]
  by_cases h : i.1 + 1 < m
  · simp only [h, ↓reduceDIte]
    exact (measurable_pi_apply _).div (measurable_pi_apply 0)
  · simp only [h, ↓reduceDIte]
    exact ((measurable_const.sub (measurable_pi_apply 0)).sub
      (measurable_const.mul (measurable_pi_apply (affineIdxLast m)))).div (measurable_pi_apply 0)

private lemma measurable_affineBaseFastIndex (m : ℕ) [NeZero m] :
    Measurable (affineBaseFastIndex m) := by
  have hfun : affineBaseFastIndex m =
      fun t ↦ ⌊(1 - t 0) / t (affineIdxLast m)⌋₊ :=
    funext fun t ↦ affineBaseFastIndex_def m t
  rw [hfun]
  exact Nat.floor_mono.measurable.comp
    ((measurable_const.sub (measurable_pi_apply 0)).div (measurable_pi_apply (affineIdxLast m)))

private lemma measurable_affineStepZero (m : ℕ) [NeZero m] (N : ℝ) :
    Measurable (affineStepZero m N) := by
  have h1 : Measurable (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ (affineStepZero m N q).1) := by
    have hfun : (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ (affineStepZero m N q).1) =
        fun q ↦ affineBaseStepZero m q.1 := funext fun q ↦ affineStepZero_fst N q
    rw [hfun]
    exact (measurable_affineBaseStepZero m).comp measurable_fst
  have h2 : Measurable (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ (affineStepZero m N q).2) := by
    refine Measurable.of_eval fun i ↦ ?_
    have hfun : (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ (affineStepZero m N q).2 i) =
        fun q ↦ if h : i.1 + 1 < m then q.1 0 * q.2 ⟨i.1 + 1, h⟩
          else q.1 0 * (N - ∑ j, q.1 j * q.2 j) :=
      funext fun q ↦ affineStepZero_snd_apply N q i
    rw [hfun]
    by_cases h : i.1 + 1 < m
    · simp only [h, ↓reduceDIte]
      exact ((measurable_pi_apply 0).comp measurable_fst).mul
        ((measurable_pi_apply _).comp measurable_snd)
    · simp only [h, ↓reduceDIte]
      exact ((measurable_pi_apply 0).comp measurable_fst).mul
        (measurable_const.sub (Finset.measurable_sum _ fun j _ ↦
          ((measurable_pi_apply j).comp measurable_fst).mul
            ((measurable_pi_apply j).comp measurable_snd)))
  exact h1.prodMk h2

private lemma measurable_affineStepOne (m : ℕ) [NeZero m] (N : ℝ) :
    Measurable (affineStepOne m N) := by
  have h1 : Measurable (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ (affineStepOne m N q).1) := by
    have hfun : (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ (affineStepOne m N q).1) =
        fun q ↦ affineBaseStepOne m q.1 := funext fun q ↦ affineStepOne_fst N q
    rw [hfun]
    exact (measurable_affineBaseStepOne m).comp measurable_fst
  have h2 : Measurable (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ (affineStepOne m N q).2) := by
    refine Measurable.of_eval fun i ↦ ?_
    have hfun : (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ (affineStepOne m N q).2 i) =
        fun q ↦ if i = affineIdxLast m then
          (1 - q.1 (affineIdxLast m)) * (N + q.2 (affineIdxLast m) - ∑ j, q.1 j * q.2 j)
        else (1 - q.1 (affineIdxLast m)) * q.2 i :=
      funext fun q ↦ affineStepOne_snd_apply N q i
    rw [hfun]
    have hfac : Measurable (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ 1 - q.1 (affineIdxLast m)) :=
      measurable_const.sub ((measurable_pi_apply (affineIdxLast m)).comp measurable_fst)
    by_cases h : i = affineIdxLast m
    · simp only [h, ↓reduceIte]
      exact hfac.mul ((measurable_const.add
        ((measurable_pi_apply (affineIdxLast m)).comp measurable_snd)).sub
        (Finset.measurable_sum _ fun j _ ↦
          ((measurable_pi_apply j).comp measurable_fst).mul
            ((measurable_pi_apply j).comp measurable_snd)))
    · simp only [h, ↓reduceIte]
      exact hfac.mul ((measurable_pi_apply i).comp measurable_snd)
  exact h1.prodMk h2

/-- The extended affine triangle map `affineTriMap m N` is measurable. -/
theorem measurable_affineTriMap (m : ℕ) [NeZero m] (N : ℝ) :
    Measurable (affineTriMap m N) := by
  have hopen : IsOpen {q : (Fin m → ℝ) × (Fin m → ℝ) | 1 < q.1 0 + q.1 (affineIdxLast m)} :=
    isOpen_lt continuous_const (((continuous_apply 0).comp continuous_fst).add
      ((continuous_apply (affineIdxLast m)).comp continuous_fst))
  rw [show affineTriMap m N = fun q ↦
      if 1 < q.1 0 + q.1 (affineIdxLast m) then affineStepZero m N q else affineStepOne m N q from
    funext (affineTriMap_def m N)]
  exact Measurable.ite hopen.measurableSet
    (measurable_affineStepZero m N) (measurable_affineStepOne m N)

private lemma measurable_affineFastStep (m : ℕ) [NeZero m] (N : ℝ) (n : ℕ) :
    Measurable (affineFastStep m N n) := by
  have h1 : Measurable (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ (affineFastStep m N n q).1) := by
    have heq : (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ (affineFastStep m N n q).1) =
        affineBaseFastStep m n ∘ Prod.fst := funext fun q ↦ affineFastStep_fst m N n q
    rw [heq]
    exact (measurable_affineBaseFastStep m n).comp measurable_fst
  have h2 : Measurable (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ (affineFastStep m N n q).2) := by
    refine Measurable.of_eval fun i ↦ ?_
    by_cases hlast : i = affineIdxLast m
    · subst hlast
      simp_rw [affineFastStep_snd_last]
      exact ((measurable_pi_apply 0).comp measurable_fst).mul
        (measurable_const.sub (Finset.measurable_sum _ fun j _ ↦
          ((measurable_pi_apply j).comp measurable_fst).mul
            ((measurable_pi_apply j).comp measurable_snd)))
    · by_cases hm : 2 ≤ m
      · by_cases hprev : i = ⟨m - 2, by omega⟩
        · subst hprev
          simp_rw [affineFastStep_snd_prev_of_two_le m N n _ hm]
          exact ((measurable_pi_apply 0).comp measurable_fst).mul
            ((measurable_const.mul (measurable_const.sub (Finset.measurable_sum _ fun j _ ↦
              ((measurable_pi_apply j).comp measurable_fst).mul
                ((measurable_pi_apply j).comp measurable_snd)))).add
              ((measurable_pi_apply (affineIdxLast m)).comp measurable_snd))
        · have hlt : i.1 + 2 < m := by
            have := i.isLt
            have h1 : i.1 ≠ m - 1 := fun h ↦ hlast (Fin.ext (by simp [h]))
            have h2 : i.1 ≠ m - 2 := fun h ↦ hprev (Fin.ext h)
            omega
          simp_rw [affineFastStep_snd_of_lt_sub_two m N n _ hlt]
          exact ((measurable_pi_apply 0).comp measurable_fst).mul
            ((measurable_pi_apply (⟨i.1 + 1, by omega⟩ : Fin m)).comp measurable_snd)
      · exfalso
        have hm1 : m = 1 := by have := NeZero.pos m; omega
        subst hm1; exact hlast (Subsingleton.elim i _)
  exact h1.prodMk h2

/-- The extended affine fast map `affineFastMap m N` is measurable. -/
theorem measurable_affineFastMap (m : ℕ) [NeZero m] (N : ℝ) :
    Measurable (affineFastMap m N) := by
  have hpair : Measurable (fun p : ℕ × ((Fin m → ℝ) × (Fin m → ℝ)) ↦
      affineFastStep m N p.1 p.2) :=
    measurable_from_prod_countable_right fun n ↦ measurable_affineFastStep m N n
  have heq : affineFastMap m N = (fun p : ℕ × ((Fin m → ℝ) × (Fin m → ℝ)) ↦
      affineFastStep m N p.1 p.2) ∘ fun q ↦ (affineBaseFastIndex m q.1, q) :=
    funext fun q ↦ by rw [Function.comp_apply, affineFastMap_def, affineFastIndex_def]
  rw [heq]
  exact hpair.comp (((measurable_affineBaseFastIndex m).comp measurable_fst).prodMk measurable_id)

private lemma measurePreserving_of_piecewise_unit_jacobian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {ι : Type*} [Countable ι]
    {f : E → E} {A : Set E} {D I : ι → Set E}
    (hf : Measurable f)
    (hDm : ∀ k, MeasurableSet (D k)) (hIm : ∀ k, MeasurableSet (I k))
    (hDsub : ∀ k, D k ⊆ A) (hIsub : ∀ k, I k ⊆ A)
    (hDdisj : Pairwise fun i j ↦ Disjoint (D i) (D j))
    (hIdisj : Pairwise fun i j ↦ Disjoint (I i) (I j))
    (hDnull : volume (A \ ⋃ k, D k) = 0) (hInull : volume (A \ ⋃ k, I k) = 0)
    (hbij : ∀ k, Set.BijOn f (D k) (I k))
    (hderiv : ∀ k, ∀ x ∈ D k, HasFDerivAt f (fderiv ℝ f x) x)
    (hjac : ∀ k, ∀ x ∈ D k, |(fderiv ℝ f x).det| = 1) :
    MeasurePreserving f (volume.restrict A) (volume.restrict A) := by
  refine ⟨hf, Measure.ext fun S hSm ↦ ?_⟩
  rw [Measure.map_apply hf hSm, Measure.restrict_apply (hSm.preimage hf),
    Measure.restrict_apply hSm]
  have hvol_eq_iUnion : ∀ {B : Set E} {P : ι → Set E}, MeasurableSet B →
      (∀ k, MeasurableSet (P k)) → (∀ k, P k ⊆ A) →
      (Pairwise fun i j ↦ Disjoint (P i) (P j)) →
      volume (A \ ⋃ k, P k) = 0 → volume (B ∩ A) = ∑' k, volume (B ∩ P k) := by
    intro B P hBm hPm hPsub hPdisj hPnull
    have hU : volume (B ∩ A) = volume (B ∩ ⋃ k, P k) := by
      refine le_antisymm ?_
        (measure_mono (Set.inter_subset_inter_right B (Set.iUnion_subset hPsub)))
      calc
        volume (B ∩ A) ≤ volume ((B ∩ ⋃ k, P k) ∪ (A \ ⋃ k, P k)) :=
          measure_mono fun x ⟨hB, hA⟩ ↦ by
            by_cases hx : x ∈ ⋃ k, P k
            · exact Or.inl ⟨hB, hx⟩
            · exact Or.inr ⟨hA, hx⟩
        _ ≤ volume (B ∩ ⋃ k, P k) + volume (A \ ⋃ k, P k) := measure_union_le _ _
        _ = volume (B ∩ ⋃ k, P k) := by rw [hPnull, add_zero]
    rw [hU, Set.inter_iUnion, measure_iUnion]
    · exact fun i j hij ↦ (hPdisj hij).mono Set.inter_subset_right Set.inter_subset_right
    · exact fun k ↦ hBm.inter (hPm k)
  rw [hvol_eq_iUnion (hSm.preimage hf) hDm hDsub hDdisj hDnull,
    hvol_eq_iUnion hSm hIm hIsub hIdisj hInull]
  congr 1; funext k
  have hImg_eq : f '' (f ⁻¹' S ∩ D k) = S ∩ I k := by
    ext y
    refine ⟨?_, fun ⟨hyS, hyI⟩ ↦ ?_⟩
    · rintro ⟨x, ⟨hxS, hxD⟩, rfl⟩
      exact ⟨hxS, (hbij k).mapsTo hxD⟩
    · obtain ⟨x, hxD, rfl⟩ := (hbij k).surjOn hyI
      exact ⟨x, ⟨hyS, hxD⟩, rfl⟩
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    ((hSm.preimage hf).inter (hDm k))
    (fun x hx ↦ (hderiv k x hx.2).hasFDerivWithinAt)
    ((hbij k).injOn.mono Set.inter_subset_right) (fun _ ↦ 1)
  rw [hImg_eq] at hcov
  have hcongr : ∫⁻ x in f ⁻¹' S ∩ D k, ENNReal.ofReal |(fderiv ℝ f x).det| * 1 =
      ∫⁻ _ in f ⁻¹' S ∩ D k, (1 : ℝ≥0∞) :=
    setLIntegral_congr_fun ((hSm.preimage hf).inter (hDm k)) fun x hx ↦ by
      rw [hjac k x hx.2, ENNReal.ofReal_one, one_mul]
  rw [hcongr] at hcov
  simpa using hcov.symm

/-- Section 12.1: the natural extension $\tilde{T}^A$ preserves Lebesgue measure on
$\tilde{\triangle}_m^A(N)$. -/
theorem measurePreserving_affineTriMap (m : ℕ) [NeZero m] (N : ℝ) :
    MeasurePreserving (affineTriMap m N)
      (volume.restrict (affinePartSpace m N)) (volume.restrict (affinePartSpace m N)) := by
  have : Measure.IsAddHaarMeasure (volume : Measure ((Fin m → ℝ) × (Fin m → ℝ))) := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure volume volume
  let D : Bool → Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
    fun b ↦ if b then affineTriZero m N else affineTriOne m N
  let I : Bool → Set ((Fin m → ℝ) × (Fin m → ℝ)) :=
    fun b ↦ if b then affineNablaZero m N else affineNablaOne m N
  have hDU : (⋃ b : Bool, D b) = affineTriZero m N ∪ affineTriOne m N := by
    ext q; simp [D, or_comm]
  have hIU : (⋃ b : Bool, I b) = affineNablaZero m N ∪ affineNablaOne m N := by
    ext q; simp [I, or_comm]
  refine measurePreserving_of_piecewise_unit_jacobian (D := D) (I := I)
    (measurable_affineTriMap m N)
    (fun b ↦ by cases b <;> [exact (isOpen_affineTriOne N).measurableSet;
      exact (isOpen_affineTriZero N).measurableSet])
    (fun b ↦ by cases b <;> [exact (isOpen_affineNablaOne N).measurableSet;
      exact (isOpen_affineNablaZero N).measurableSet])
    (fun b _ hq ↦ by cases b <;> exact hq.1)
    (fun b _ hq ↦ by cases b <;> exact hq.1)
    (fun a b hab ↦ by
      cases a <;> cases b
      · exact (hab rfl).elim
      · exact (affineTriZero_disjoint_affineTriOne N).symm
      · exact affineTriZero_disjoint_affineTriOne N
      · exact (hab rfl).elim)
    (fun a b hab ↦ by
      cases a <;> cases b
      · exact (hab rfl).elim
      · exact (affineNablaZero_disjoint_affineNablaOne N).symm
      · exact affineNablaZero_disjoint_affineNablaOne N
      · exact (hab rfl).elim)
    ?_ ?_
    (fun b ↦ by
      cases b
      · exact (bijOn_affineStepOne N).congr
          fun _ hq ↦ (affineTriMap_eq_affineStepOne_of_mem hq).symm
      · exact (bijOn_affineStepZero N).congr
          fun _ hq ↦ (affineTriMap_eq_affineStepZero_of_mem hq).symm)
    (fun b q hq ↦ by
      cases b
      · exact hasFDerivAt_affineTriMap_one hq
      · exact hasFDerivAt_affineTriMap_zero hq)
    (fun b q hq ↦ by
      cases b
      · exact abs_det_fderiv_affineTriMap_one hq
      · exact abs_det_fderiv_affineTriMap_zero hq)
  · rw [hDU]
    have hsub : affinePartSpace m N \ (affineTriZero m N ∪ affineTriOne m N) ⊆
        affineTriDiag m N := fun q ⟨hq, hnot⟩ ↦ by
      rw [← affineTriZero_union_affineTriOne_union_affineTriDiag (m := m) N] at hq
      rcases hq with h | hd
      · exact (hnot h).elim
      · exact hd
    exact measure_mono_null hsub (volume_affineTriDiag_eq_zero m N)
  · rw [hIU]
    have hsub : affinePartSpace m N \ (affineNablaZero m N ∪ affineNablaOne m N) ⊆
        affineNablaDiag m N := fun q ⟨hq, hnot⟩ ↦ by
      rw [← affineNablaZero_union_affineNablaOne_union_affineNablaDiag (m := m) N] at hq
      rcases hq with h | hd
      · exact (hnot h).elim
      · exact hd
    exact measure_mono_null hsub (volume_affineNablaDiag_eq_zero m N)

/-- Openness of the $n$-th accelerated affine image `affineFastImg m N n`. -/
theorem isOpen_affineFastImg (m : ℕ) [NeZero m] (N : ℝ) (n : ℕ) :
    IsOpen (affineFastImg m N n) := by
  rw [affineFastImg_def]
  split_ifs with hm
  · have h : {q ∈ affineNablaZero m N |
        0 < q.2 ⟨m - 2, by omega⟩ - (n : ℝ) * q.2 (affineIdxLast m) ∧
        q.2 ⟨m - 2, by omega⟩ - ((n : ℝ) + 1) * q.2 (affineIdxLast m) < 0} =
        affineNablaZero m N ∩
        {q | 0 < q.2 ⟨m - 2, by omega⟩ - (n : ℝ) * q.2 (affineIdxLast m)} ∩
        {q | q.2 ⟨m - 2, by omega⟩ - ((n : ℝ) + 1) * q.2 (affineIdxLast m) < 0} := by
      ext q; simp [and_assoc]
    rw [h]
    have hc : ∀ c : ℝ, Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
        q.2 ⟨m - 2, by omega⟩ - c * q.2 (affineIdxLast m)) := fun c ↦
      ((continuous_apply (⟨m - 2, by omega⟩ : Fin m)).comp continuous_snd).sub
        (continuous_const.mul ((continuous_apply (affineIdxLast m)).comp continuous_snd))
    exact ((isOpen_affineNablaZero N).inter (isOpen_lt continuous_const (hc n))).inter
      (isOpen_lt (hc ((n : ℝ) + 1)) continuous_const)
  · have h : {q ∈ affinePartSpace m N |
        0 < (N - ∑ i, q.1 i * q.2 i) - ((n : ℝ) + 1) * q.2 (affineIdxLast m) ∧
        (N - ∑ i, q.1 i * q.2 i) - ((n : ℝ) + 2) * q.2 (affineIdxLast m) < 0} =
        affinePartSpace m N ∩
        {q | 0 < (N - ∑ i, q.1 i * q.2 i) - ((n : ℝ) + 1) * q.2 (affineIdxLast m)} ∩
        {q | (N - ∑ i, q.1 i * q.2 i) - ((n : ℝ) + 2) * q.2 (affineIdxLast m) < 0} := by
      ext q; simp [and_assoc]
    rw [h]
    have hinner : Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦ N - ∑ i, q.1 i * q.2 i) := by
      fun_prop
    have hc : ∀ c : ℝ, Continuous (fun q : (Fin m → ℝ) × (Fin m → ℝ) ↦
        (N - ∑ i, q.1 i * q.2 i) - c * q.2 (affineIdxLast m)) := fun c ↦
      hinner.sub (continuous_const.mul ((continuous_apply (affineIdxLast m)).comp continuous_snd))
    exact ((isOpen_affinePartSpace N).inter (isOpen_lt continuous_const (hc ((n : ℝ) + 1)))).inter
      (isOpen_lt (hc ((n : ℝ) + 2)) continuous_const)

/-- Section 12.2: the natural extension $\tilde{G}^A$ preserves Lebesgue measure on
$\tilde{\nabla}_0^A(N)$. -/
theorem measurePreserving_affineFastMap (m : ℕ) [NeZero m] (N : ℝ) :
    MeasurePreserving (affineFastMap m N)
      (volume.restrict (affineNablaZero m N)) (volume.restrict (affineNablaZero m N)) := by
  have : Measure.IsAddHaarMeasure (volume : Measure ((Fin m → ℝ) × (Fin m → ℝ))) := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure volume volume
  exact measurePreserving_of_piecewise_unit_jacobian
    (D := affineFastDom m N) (I := affineFastImg m N)
    (measurable_affineFastMap m N)
    (fun n ↦ (isOpen_affineFastDom N n).measurableSet)
    (fun n ↦ (isOpen_affineFastImg m N n).measurableSet)
    (fun _ _ hq ↦ (mem_affineFastDom_iff.mp hq).1)
    (fun n ↦ affineFastImg_subset_affineNablaZero m N n)
    (pairwise_disjoint_affineFastDom m N) (pairwise_disjoint_affineFastImg m N)
    (volume_affineNablaZero_diff_iUnion_fastDom_eq_zero m N)
    (volume_affineNablaZero_diff_iUnion_fastImg_eq_zero m N)
    (fun n ↦ (bijOn_affineFastStep m N n).congr
      fun _ hq ↦ (affineFastMap_eq_step_of_mem hq).symm)
    (fun n _ hq ↦ hasFDerivAt_affineFastMap (Set.mem_iUnion.mpr ⟨n, hq⟩))
    (fun n _ hq ↦ abs_det_fderiv_affineFastMap (Set.mem_iUnion.mpr ⟨n, hq⟩))

/-- The invariant measure $f(t)\,d\mu$ on $\triangle_m^A$ obtained by pushing forward Lebesgue
measure on $\tilde{\triangle}_m^A(N)$. -/
noncomputable def triInvariantMeasure (m : ℕ) [NeZero m] (N : ℝ) : Measure (Fin m → ℝ) :=
  (volume.restrict (affineSimplex m)).withDensity (fun t ↦ ENNReal.ofReal (fiberVolumeTri m N t))
lemma triInvariantMeasure_def (m : ℕ) [NeZero m] (N : ℝ) :
    triInvariantMeasure m N =
      (volume.restrict (affineSimplex m)).withDensity
        (fun t ↦ ENNReal.ofReal (fiberVolumeTri m N t)) := by rfl

/-- The invariant measure $g(t)\,d\mu$ on $\triangle_m^A$ obtained by pushing forward Lebesgue
measure on $\tilde{\nabla}_0^A(N)$. -/
noncomputable def fastInvariantMeasure (m : ℕ) [NeZero m] (N : ℝ) : Measure (Fin m → ℝ) :=
  (volume.restrict (affineSimplex m)).withDensity (fun t ↦ ENNReal.ofReal (fiberVolumeFast m N t))
lemma fastInvariantMeasure_def (m : ℕ) [NeZero m] (N : ℝ) :
    fastInvariantMeasure m N =
      (volume.restrict (affineSimplex m)).withDensity
        (fun t ↦ ENNReal.ofReal (fiberVolumeFast m N t)) := by rfl

/-- The standard unnormalized Garrity–Lehmann invariant measure $d\mu / \prod_{i=1}^m t_i$ for
$T^A$ on $\triangle_m^A$. -/
noncomputable def triStdInvariantMeasure (m : ℕ) [NeZero m] : Measure (Fin m → ℝ) :=
  (volume.restrict (affineSimplex m)).withDensity (fun t ↦ ENNReal.ofReal (1 / ∏ i, t i))
lemma triStdInvariantMeasure_def (m : ℕ) [NeZero m] :
    triStdInvariantMeasure m =
      (volume.restrict (affineSimplex m)).withDensity
        (fun t ↦ ENNReal.ofReal (1 / ∏ i, t i)) := by rfl

/-- The standard unnormalized Garrity–Lehmann invariant measure
$d\mu / (t_1 \cdots t_{m-1}(1 + t_m))$ for $G^A$ on $\triangle_m^A$. -/
noncomputable def fastStdInvariantMeasure (m : ℕ) [NeZero m] : Measure (Fin m → ℝ) :=
  (volume.restrict (affineSimplex m)).withDensity
    (fun t ↦ ENNReal.ofReal (1 / ∏ i, if i = affineIdxLast m then 1 + t i else t i))
lemma fastStdInvariantMeasure_def (m : ℕ) [NeZero m] :
    fastStdInvariantMeasure m =
      (volume.restrict (affineSimplex m)).withDensity
        (fun t ↦ ENNReal.ofReal (1 / ∏ i, if i = affineIdxLast m then 1 + t i else t i)) := by
  rfl

/-- Section 12.1: the first-coordinate projection maps Lebesgue measure on
$\tilde{\triangle}_m^A(N)$ to `triInvariantMeasure m N`. -/
theorem measurePreserving_fst_affinePartSpace (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) :
    MeasurePreserving Prod.fst
      (volume.restrict (affinePartSpace m N)) (triInvariantMeasure m N) := by
  refine ⟨measurable_fst, Measure.ext fun S hSm ↦ ?_⟩
  rw [Measure.map_apply measurable_fst hSm,
    Measure.restrict_apply (hSm.preimage measurable_fst),
    triInvariantMeasure_def, withDensity_apply _ hSm,
    Measure.volume_eq_prod, Measure.prod_apply
      ((hSm.preimage measurable_fst).inter (isOpen_affinePartSpace N).measurableSet),
    Measure.restrict_restrict hSm]
  have hfun : ∀ t : Fin m → ℝ,
      volume (Prod.mk t ⁻¹' (Prod.fst ⁻¹' S ∩ affinePartSpace m N)) =
      (S ∩ affineSimplex m).indicator (fun t ↦ ENNReal.ofReal (fiberVolumeTri m N t)) t := by
    intro t
    by_cases ht : t ∈ S ∩ affineSimplex m
    · rw [Set.indicator_of_mem ht]
      have hfib : Prod.mk t ⁻¹' (Prod.fst ⁻¹' S ∩ affinePartSpace m N) = triFiber m N t := by
        ext u
        simp only [Set.mem_preimage, Set.mem_inter_iff, mem_affinePartSpace_iff, mem_triFiber_iff,
          ht.1, ht.2, true_and]
        exact and_congr_right fun _ ↦ sub_pos
      rw [hfib, volume_triFiber hN ht.2]
    · rw [Set.indicator_of_notMem ht]
      have hemp : Prod.mk t ⁻¹' (Prod.fst ⁻¹' S ∩ affinePartSpace m N) = ∅ := by
        ext u; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        intro ⟨hS, hP⟩; exact ht ⟨hS, hP.1⟩
      rw [hemp, measure_empty]
  simp_rw [hfun]
  rw [lintegral_indicator (hSm.inter isOpen_affineSimplex.measurableSet)]

/-- Section 12.2: the first-coordinate projection maps Lebesgue measure on
$\tilde{\nabla}_0^A(N)$ to `fastInvariantMeasure m N`. -/
theorem measurePreserving_fst_affineNablaZero (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) :
    MeasurePreserving Prod.fst
      (volume.restrict (affineNablaZero m N)) (fastInvariantMeasure m N) := by
  refine ⟨measurable_fst, Measure.ext fun S hSm ↦ ?_⟩
  rw [Measure.map_apply measurable_fst hSm,
    Measure.restrict_apply (hSm.preimage measurable_fst),
    fastInvariantMeasure_def, withDensity_apply _ hSm,
    Measure.volume_eq_prod, Measure.prod_apply
      ((hSm.preimage measurable_fst).inter (isOpen_affineNablaZero N).measurableSet),
    Measure.restrict_restrict hSm]
  have hfun : ∀ t : Fin m → ℝ,
      volume (Prod.mk t ⁻¹' (Prod.fst ⁻¹' S ∩ affineNablaZero m N)) =
      (S ∩ affineSimplex m).indicator (fun t ↦ ENNReal.ofReal (fiberVolumeFast m N t)) t := by
    intro t
    by_cases ht : t ∈ S ∩ affineSimplex m
    · rw [Set.indicator_of_mem ht]
      have hfib : Prod.mk t ⁻¹' (Prod.fst ⁻¹' S ∩ affineNablaZero m N) = fastFiber m N t := by
        ext u; simp [ht.1]
      rw [hfib, volume_fastFiber hN ht.2]
    · rw [Set.indicator_of_notMem ht]
      have hemp : Prod.mk t ⁻¹' (Prod.fst ⁻¹' S ∩ affineNablaZero m N) = ∅ := by
        ext u; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        intro ⟨hS, hN0⟩; exact ht ⟨hS, hN0.1.1⟩
      rw [hemp, measure_empty]
  simp_rw [hfun]
  rw [lintegral_indicator (hSm.inter isOpen_affineSimplex.measurableSet)]

private lemma measurePreserving_of_semiconj_pushforward
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → α} {g : β → β} {π : α → β}
    (hg : Measurable g) (hπ : MeasurePreserving π μ ν) (hf : MeasurePreserving f μ μ)
    (hcomm : ∀ x, π (f x) = g (π x)) :
    MeasurePreserving g ν ν := by
  refine ⟨hg, ?_⟩
  calc
    Measure.map g ν = Measure.map g (Measure.map π μ) := by rw [hπ.map_eq]
    _ = Measure.map (g ∘ π) μ := Measure.map_map hg hπ.measurable
    _ = Measure.map (π ∘ f) μ := by congr 1; exact funext fun x ↦ (hcomm x).symm
    _ = Measure.map π (Measure.map f μ) := (Measure.map_map hπ.measurable hf.measurable).symm
    _ = Measure.map π μ := by rw [hf.map_eq]
    _ = ν := hπ.map_eq

private lemma measurePreserving_of_smul {α : Type*} [MeasurableSpace α] {f : α → α}
    {μ : Measure α} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ⊤)
    (h : MeasurePreserving f (c • μ) (c • μ)) : MeasurePreserving f μ μ := by
  refine ⟨h.measurable, Measure.ext fun S hSm ↦ ?_⟩
  have hmap : Measure.map f (c • μ) S = (c • μ) S := congrArg (fun m ↦ m S) h.map_eq
  rw [Measure.map_smul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul] at hmap
  · exact (ENNReal.mul_right_inj hc0 hc_top).mp hmap
  · exact h.measurable.aemeasurable

/-- Section 12.1: `triInvariantMeasure m N` ($f(t)\,d\mu$) is invariant under the base triangle
map $T^A$. -/
theorem measurePreserving_affineBaseTriMap (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) :
    MeasurePreserving (affineBaseTriMap m) (triInvariantMeasure m N) (triInvariantMeasure m N) :=
  measurePreserving_of_semiconj_pushforward (measurable_affineBaseTriMap m)
    (measurePreserving_fst_affinePartSpace m hN) (measurePreserving_affineTriMap m N)
    (fst_affineTriMap m N)

/-- Section 12.1: the Garrity–Lehmann measure $d\mu / \prod_{i=1}^m t_i$ is invariant under
$T^A$. -/
theorem measurePreserving_affineBaseTriMap_std (m : ℕ) [NeZero m] :
    MeasurePreserving (affineBaseTriMap m)
      (triStdInvariantMeasure m) (triStdInvariantMeasure m) := by
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / (m.factorial : ℝ))
  have hcpos : (0 : ℝ) < 1 / (m.factorial : ℝ) := by positivity
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hcpos).ne'
  have hsmul : triInvariantMeasure m 1 = c • triStdInvariantMeasure m := by
    refine Measure.ext fun S hSm ↦ ?_
    rw [triInvariantMeasure_def, smul_apply, triStdInvariantMeasure_def,
      withDensity_apply _ hSm, withDensity_apply _ hSm, smul_eq_mul, ← lintegral_const_mul' c _
        ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hSm fun t _ ↦ ?_
    by_cases hprod : 0 ≤ ∏ i : Fin m, t i
    · rw [fiberVolumeTri_apply, one_pow, ← ENNReal.ofReal_mul hcpos.le]
      congr 1; ring
    · have hlt : ∏ i : Fin m, t i < 0 := lt_of_not_ge hprod
      have h1 : fiberVolumeTri m 1 t ≤ 0 := by
        rw [fiberVolumeTri_apply, one_pow]
        exact div_nonpos_of_nonneg_of_nonpos zero_le_one
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hlt.le)
      have h2 : 1 / ∏ i : Fin m, t i ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hlt.le
      rw [ENNReal.ofReal_of_nonpos h1, ENNReal.ofReal_of_nonpos h2, mul_zero]
  refine measurePreserving_of_smul hc0 ENNReal.ofReal_ne_top ?_
  rw [← hsmul]
  exact measurePreserving_affineBaseTriMap m zero_lt_one

/-- Section 12.2: `fastInvariantMeasure m N` ($g(t)\,d\mu$) is invariant under the accelerated
base Gauss map $G^A$. -/
theorem measurePreserving_affineBaseFastMap (m : ℕ) [NeZero m] {N : ℝ} (hN : 0 < N) :
    MeasurePreserving (affineBaseFastMap m)
      (fastInvariantMeasure m N) (fastInvariantMeasure m N) :=
  measurePreserving_of_semiconj_pushforward (measurable_affineBaseFastMap m)
    (measurePreserving_fst_affineNablaZero m hN) (measurePreserving_affineFastMap m N)
    (fst_affineFastMap m N)

/-- Section 12.2: the Garrity–Lehmann measure $d\mu / (t_1 \cdots t_{m-1}(1 + t_m))$ is
invariant under $G^A$. -/
theorem measurePreserving_affineBaseFastMap_std (m : ℕ) [NeZero m] :
    MeasurePreserving (affineBaseFastMap m)
      (fastStdInvariantMeasure m) (fastStdInvariantMeasure m) := by
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / (m.factorial : ℝ))
  have hcpos : (0 : ℝ) < 1 / (m.factorial : ℝ) := by positivity
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hcpos).ne'
  have hsmul : fastInvariantMeasure m 1 = c • fastStdInvariantMeasure m := by
    refine Measure.ext fun S hSm ↦ ?_
    rw [fastInvariantMeasure_def, smul_apply, fastStdInvariantMeasure_def,
      withDensity_apply _ hSm, withDensity_apply _ hSm, smul_eq_mul, ← lintegral_const_mul' c _
        ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hSm fun t _ ↦ ?_
    let p : ℝ := ∏ i : Fin m, if i = affineIdxLast m then 1 + t i else t i
    by_cases hp : 0 ≤ p
    · rw [fiberVolumeFast_apply, one_pow, ← ENNReal.ofReal_mul hcpos.le]
      congr 1; ring
    · have hlt : p < 0 := lt_of_not_ge hp
      have h1 : fiberVolumeFast m 1 t ≤ 0 := by
        rw [fiberVolumeFast_apply, one_pow]
        exact div_nonpos_of_nonneg_of_nonpos zero_le_one
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hlt.le)
      have h2 : 1 / p ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hlt.le
      rw [ENNReal.ofReal_of_nonpos h1, ENNReal.ofReal_of_nonpos h2, mul_zero]
  refine measurePreserving_of_smul hc0 ENNReal.ofReal_ne_top ?_
  rw [← hsmul]
  exact measurePreserving_affineBaseFastMap m zero_lt_one

end InvariantMeasures

attribute [nolint defsWithUnderscore]
  triFiber triFiberClosed fiberVolumeTri triInvariantMeasure triStdInvariantMeasure
  fastFiber fiberVolumeFast fastInvariantMeasure fastStdInvariantMeasure

end Papers.arxiv_2606_28014
