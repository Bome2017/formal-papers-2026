module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21122.ContinuumKernel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRight

/-!
# Pooled Grid Population Profile and Single-Kink Dominance for LABS-Grid

This module formalizes the rescaled $M$-point grid on $(\alpha, \beta)$, the pooled population
profile $\bar D^{(M)}_{\alpha\beta}$, its pooled amplitude $\Lambda_M(\alpha, \beta)$, its leftmost
maximizer $c_M(\alpha, \beta)$, the attaining pair set $\mathcal{P}^*(\alpha, \beta)$, and
single-kink exact recovery and strict full-window dominance via monotonicity of
$H(A, B) = A B / (A + B)$.

## Main declarations

- `rescaledGridPoint`, `gridIndexPairs`, `pooledProfile`, `activeGridPairs`, `pooledAmplitude`,
  `pooledArgmax`, `attainingGridPairs`: rescaled grid points $\gamma_i$, ordered pairs
  $(i, j)$, pooled profile $\bar D^{(M)}_{\alpha\beta}$, amplitude $\Lambda_M$, leftmost
  maximizer $c_M$, and attaining pairs $\mathcal{P}^*$.
- `pooledProfile_eq_max_active`, `continuous_pooledProfile`, `popAmplitude_le_pooledAmplitude`,
  `pooledAmplitude_pos_of_nonempty`, `pooledAmplitude_eq_zero_of_empty`, `pooledArgmax_mem`,
  `attainingGridPairs_nonempty`: continuity, endpoint vanishing, attainment, and positivity.
- `harmonicAmplitudeScale`, `harmonicAmplitudeScale_strict_mono`,
  `popAmplitude_singleton_strict_mono`, `pooledArgmax_singleton`: single-kink exact recovery,
  closed-form amplitude, and strict full-window dominance via $H(A, B) = AB / (A + B)$.

## Source correspondence

Formalizes Supplement Section S4.1 (`\ref{sup:gridpop}`, `\eqref{eq:pooled}`), Proposition S4.1
single-kink dominance (`\ref{prop:gpopexact}`), and single-kink sub-window monotonicity in Lemma
S4.3 (`\ref{lem:grt}`) of Piotr Fryzlewicz, *"LABS: Extending the scope of binary segmentation via
a look-ahead device"*, `arXiv:2608.21122v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_21122

open scoped Topology

section RescaledGrid

/-- The $i$-th rescaled grid coordinate $\gamma_i = \alpha + i (\beta - \alpha) / (M - 1)$
(0-indexed, $i \in \{0, \ldots, M - 1\}$) on $(\alpha, \beta)$. -/
def rescaledGridPoint (α β : ℝ) (M : ℕ) (i : Fin M) : ℝ :=
  α + (i.1 : ℝ) * (β - α) / ((M - 1 : ℕ) : ℝ)

/-- Definitional unfolding lemma for `rescaledGridPoint`. -/
theorem rescaledGridPoint_def (α β : ℝ) (M : ℕ) (i : Fin M) :
    rescaledGridPoint α β M i = α + (i.1 : ℝ) * (β - α) / ((M - 1 : ℕ) : ℝ) := by rfl

/-- The initial grid point ($i = 0$) equals $\alpha$. -/
theorem rescaledGridPoint_zero (α β : ℝ) {M : ℕ} (hM : 0 < M) :
    rescaledGridPoint α β M ⟨0, hM⟩ = α := by simp [rescaledGridPoint]

/-- The final grid point ($i = M - 1$) equals $\beta$ whenever $M \ge 2$. -/
theorem rescaledGridPoint_last (α β : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    rescaledGridPoint α β M ⟨M - 1, by omega⟩ = β := by
  rw [rescaledGridPoint_def]
  have hM1 : ((M - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : M - 1 ≠ 0)
  rw [mul_div_cancel_left₀ _ hM1, add_sub_cancel]

/-- Strict monotonicity of `rescaledGridPoint α β M` when $\alpha < \beta$ and $M \ge 2$. -/
theorem rescaledGridPoint_strictMono {α β : ℝ} (hαβ : α < β) {M : ℕ} (hM : 2 ≤ M) :
    StrictMono (rescaledGridPoint α β M) := by
  intro i j hij; rw [rescaledGridPoint_def, rescaledGridPoint_def]
  have hden : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
  have hij' : (i.1 : ℝ) < (j.1 : ℝ) := by exact_mod_cast hij
  linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hij' (sub_pos.mpr hαβ)) hden]

/-- Every rescaled grid point lies in $[\alpha, \beta]$ when $\alpha \le \beta$ and $M \ge 2$. -/
theorem rescaledGridPoint_mem_Icc {α β : ℝ} (hαβ : α ≤ β) {M : ℕ} (hM : 2 ≤ M) (i : Fin M) :
    rescaledGridPoint α β M i ∈ Set.Icc α β := by
  rw [rescaledGridPoint_def]
  have hden : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
  have hba : 0 ≤ β - α := sub_nonneg.mpr hαβ
  have hi1 : (i.1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i.1 ≤ M - 1)
  refine ⟨by linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg i.1) hba) hden.le], ?_⟩
  have hle := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi1 hba) hden.le
  rw [mul_div_cancel_left₀ _ hden.ne'] at hle; linarith

/-- All strictly ordered index pairs $(i, j)$ with $i < j$ on an $M$-point grid. -/
def gridIndexPairs (M : ℕ) : Finset (Fin M × Fin M) := Finset.univ.filter fun p ↦ p.1 < p.2

/-- Definitional unfolding lemma for `gridIndexPairs`. -/
theorem gridIndexPairs_def (M : ℕ) :
    gridIndexPairs M = Finset.univ.filter fun p ↦ p.1 < p.2 := by rfl

/-- Membership characterization for `gridIndexPairs`. -/
@[simp, grind =]
theorem mem_gridIndexPairs {M : ℕ} {p : Fin M × Fin M} :
    p ∈ gridIndexPairs M ↔ p.1 < p.2 := by simp [gridIndexPairs]

/-- The full-window pair `(0, M - 1)` belongs to `gridIndexPairs M` whenever $M \ge 2$. -/
theorem fullPair_mem_gridIndexPairs {M : ℕ} (hM : 2 ≤ M) :
    (⟨0, by omega⟩, ⟨M - 1, by omega⟩) ∈ gridIndexPairs M :=
  mem_gridIndexPairs.mpr (Fin.mk_lt_mk.mpr (by omega))

/-- `gridIndexPairs M` is nonempty if and only if $M \ge 2$. -/
theorem gridIndexPairs_nonempty_iff {M : ℕ} : (gridIndexPairs M).Nonempty ↔ 2 ≤ M := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun hM ↦ ⟨_, fullPair_mem_gridIndexPairs hM⟩⟩
  have h1 : p.1.1 < p.2.1 := mem_gridIndexPairs.mp hp; have h2 : p.2.1 < M := p.2.2; omega

/-- The pooled population profile
$\bar D^{(M)}_{\alpha\beta}(v) = \max_{i < j} |\bar D_{\gamma_i \gamma_j}(v)|$ on the $M$-point
rescaled grid of $(\alpha, \beta)$, equal to $0$ when $M < 2$. -/
def pooledProfile {N : ℕ} (q d : Fin N → ℝ) (M : ℕ) (α β v : ℝ) : ℝ :=
  if hP : (gridIndexPairs M).Nonempty then
    (gridIndexPairs M).sup' hP fun p ↦
      |popProfile q d (rescaledGridPoint α β M p.1) (rescaledGridPoint α β M p.2) v|
  else 0

/-- Definitional unfolding lemma for `pooledProfile`. -/
theorem pooledProfile_def {N : ℕ} (q d : Fin N → ℝ) (M : ℕ) (α β v : ℝ) :
    pooledProfile q d M α β v =
      if hP : (gridIndexPairs M).Nonempty then
        (gridIndexPairs M).sup' hP fun p ↦
          |popProfile q d (rescaledGridPoint α β M p.1) (rescaledGridPoint α β M p.2) v|
      else 0 := by rfl

/-- Non-negativity of `pooledProfile`. -/
theorem pooledProfile_nonneg {N : ℕ} (q d : Fin N → ℝ) (M : ℕ) (α β v : ℝ) :
    0 ≤ pooledProfile q d M α β v := by
  rw [pooledProfile_def]; split_ifs with hP
  · obtain ⟨p, hp⟩ := hP
    exact (abs_nonneg _).trans (Finset.le_sup' (f := fun r : Fin M × Fin M ↦
      |popProfile q d (rescaledGridPoint α β M r.1) (rescaledGridPoint α β M r.2) v|) hp)
  · exact le_rfl

/-- Each sub-window absolute profile bounds `pooledProfile` from below. -/
theorem abs_popProfile_le_pooledProfile {N : ℕ} (q d : Fin N → ℝ) {M : ℕ} {α β v : ℝ}
    {p : Fin M × Fin M} (hp : p ∈ gridIndexPairs M) :
    |popProfile q d (rescaledGridPoint α β M p.1) (rescaledGridPoint α β M p.2) v| ≤
      pooledProfile q d M α β v := by
  rw [pooledProfile_def, dite_eq_left ⟨p, hp⟩]
  exact Finset.le_sup' (f := fun r : Fin M × Fin M ↦
    |popProfile q d (rescaledGridPoint α β M r.1) (rescaledGridPoint α β M r.2) v|) hp

/-- The full-window absolute profile bounds `pooledProfile` from below whenever $M \ge 2$. -/
theorem abs_popProfile_full_le_pooledProfile {N : ℕ} (q d : Fin N → ℝ) {M : ℕ} (hM : 2 ≤ M)
    (α β v : ℝ) : |popProfile q d α β v| ≤ pooledProfile q d M α β v := by
  have h := abs_popProfile_le_pooledProfile q d (α := α) (β := β) (v := v)
    (fullPair_mem_gridIndexPairs hM)
  rwa [rescaledGridPoint_zero α β (by omega), rescaledGridPoint_last α β hM] at h

/-- Existence of an ordered grid pair attaining `pooledProfile q d M α β v` when $M \ge 2$. -/
theorem exists_pair_eq_pooledProfile {N : ℕ} (q d : Fin N → ℝ) {M : ℕ} (hM : 2 ≤ M)
    (α β v : ℝ) : ∃ p ∈ gridIndexPairs M, pooledProfile q d M α β v =
      |popProfile q d (rescaledGridPoint α β M p.1) (rescaledGridPoint α β M p.2) v| := by
  have hP := gridIndexPairs_nonempty_iff.mpr hM; rw [pooledProfile_def, dite_eq_left hP]
  exact Finset.exists_mem_eq_sup' hP fun r : Fin M × Fin M ↦
    |popProfile q d (rescaledGridPoint α β M r.1) (rescaledGridPoint α β M r.2) v|

/-- `popProfile` vanishes outside the open window $(\alpha, \beta)$. -/
theorem popProfile_eq_zero_of_notMem_Ioo {N : ℕ} (q d : Fin N → ℝ) {α β v : ℝ}
    (hv : v ∉ Set.Ioo α β) : popProfile q d α β v = 0 := by
  rw [popProfile_def, popProfileSubset_def]
  have hnorm : ∫ u in α..β, continuumProjHinge α β v u ^ 2 = 0 := by
    by_cases hαβ : α < β
    · have h0 : ∀ u ∈ Set.uIcc α β, continuumProjHinge α β v u = 0 := by
        intro u hu; rw [Set.uIcc_of_le hαβ.le] at hu
        rw [continuumProjHinge_def, ite_eq_left hαβ]; dsimp only
        have hden : 0 < β - α := sub_pos.mpr hαβ
        rcases le_or_gt v α with hva | hav
        · have hle := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hva) hden.le
          rw [min_eq_left (hle.trans zero_le_one), max_eq_left hle, sub_zero,
            max_eq_left (div_nonneg (sub_nonneg.mpr hu.1) hden.le)]; ring
        · have hbv : β ≤ v := not_lt.mp fun h ↦ hv ⟨hav, h⟩
          rw [min_eq_right ((one_le_div hden).mpr (sub_le_sub_right hbv α)),
            max_eq_right zero_le_one,
            max_eq_right (sub_nonpos.mpr ((div_le_one hden).mpr (sub_le_sub_right hu.2 α)))]; ring
      exact (intervalIntegral.integral_congr fun u hu ↦ by rw [h0 u hu]; ring).trans
        intervalIntegral.integral_zero
    · exact (intervalIntegral.integral_congr fun u _ ↦ by
        rw [continuumProjHinge_def, ite_eq_right hαβ]; ring).trans intervalIntegral.integral_zero
  rw [hnorm, Real.sqrt_zero, div_zero]

/-- Ordered grid pairs $(i, j)$ whose rescaled sub-window $(\gamma_i, \gamma_j)$ contains $v$. -/
def activeGridPairs (M : ℕ) (α β v : ℝ) : Finset (Fin M × Fin M) :=
  (gridIndexPairs M).filter fun p ↦
    rescaledGridPoint α β M p.1 < v ∧ v < rescaledGridPoint α β M p.2

/-- Definitional unfolding lemma for `activeGridPairs`. -/
theorem activeGridPairs_def (M : ℕ) (α β v : ℝ) :
    activeGridPairs M α β v =
      (gridIndexPairs M).filter fun p ↦
        rescaledGridPoint α β M p.1 < v ∧ v < rescaledGridPoint α β M p.2 := by rfl

/-- Membership characterization for `activeGridPairs`. -/
@[simp, grind =]
theorem mem_activeGridPairs {M : ℕ} {α β v : ℝ} {p : Fin M × Fin M} :
    p ∈ activeGridPairs M α β v ↔ p ∈ gridIndexPairs M ∧
      rescaledGridPoint α β M p.1 < v ∧ v < rescaledGridPoint α β M p.2 := by
  simp [activeGridPairs]

/-- Equivalence with the active-pair form of the pooled profile for $M \ge 2$ and
$v \in (\alpha, \beta)$. -/
theorem pooledProfile_eq_max_active {N : ℕ} (q d : Fin N → ℝ) {M : ℕ} (hM : 2 ≤ M)
    {α β v : ℝ} (hv : v ∈ Set.Ioo α β) :
    ∃ hA : (activeGridPairs M α β v).Nonempty,
      pooledProfile q d M α β v = (activeGridPairs M α β v).sup' hA fun p ↦
        |popProfile q d (rescaledGridPoint α β M p.1) (rescaledGridPoint α β M p.2) v| := by
  have hA : (activeGridPairs M α β v).Nonempty := ⟨(⟨0, by omega⟩, ⟨M - 1, by omega⟩),
    mem_activeGridPairs.mpr ⟨fullPair_mem_gridIndexPairs hM, by
      rwa [rescaledGridPoint_zero α β (by omega), rescaledGridPoint_last α β hM]⟩⟩
  refine ⟨hA, le_antisymm ?_ (Finset.sup'_le hA _ fun p hp ↦
    abs_popProfile_le_pooledProfile q d (mem_activeGridPairs.mp hp).1)⟩
  have hP := gridIndexPairs_nonempty_iff.mpr hM; rw [pooledProfile_def, dite_eq_left hP]
  refine Finset.sup'_le hP _ fun p hp ↦ ?_
  by_cases hact : rescaledGridPoint α β M p.1 < v ∧ v < rescaledGridPoint α β M p.2
  · exact Finset.le_sup' (f := fun r : Fin M × Fin M ↦
      |popProfile q d (rescaledGridPoint α β M r.1) (rescaledGridPoint α β M r.2) v|)
      (mem_activeGridPairs.mpr ⟨hp, hact⟩)
  · rw [popProfile_eq_zero_of_notMem_Ioo q d hact, abs_zero]; obtain ⟨r, hr⟩ := hA
    exact (abs_nonneg _).trans (Finset.le_sup' (f := fun r : Fin M × Fin M ↦
      |popProfile q d (rescaledGridPoint α β M r.1) (rescaledGridPoint α β M r.2) v|) hr)

private lemma continuousAt_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {v : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) v) : ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) v := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousAt_const]
  | insert i t hi ih =>
      rw [show (fun x ↦ ∑ j ∈ insert i t, f j x) = fun x ↦ f i x + ∑ j ∈ t, f j x from
        funext fun x ↦ Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `popProfile q d α β` when $\alpha < \beta$. -/
theorem continuous_popProfile {N : ℕ} (q d : Fin N → ℝ) {α β : ℝ} (hαβ : α < β) :
    Continuous (popProfile q d α β) := by
  rw [continuous_iff_continuousAt]; intro v
  rcases lt_trichotomy v α with hva | rfl | hav
  · exact continuousAt_const.congr (by
      filter_upwards [Iio_mem_nhds hva] with x hx
      exact (popProfile_eq_zero_of_notMem_Ioo q d fun h ↦ lt_asymm hx h.1).symm)
  · have h0 := popProfile_eq_zero_of_notMem_Ioo q d (α := v) (β := β) fun h ↦ lt_irrefl v h.1
    rw [continuousAt_iff_continuous_left_right]
    refine ⟨continuousWithinAt_const.congr_of_eventuallyEq (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact popProfile_eq_zero_of_notMem_Ioo q d fun h ↦ not_lt_of_ge hx h.1) h0, ?_⟩
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, h0]
    exact popProfileSubset_tendsto_zero_left q d (popLiveKinks q v β) hαβ
  · rcases lt_trichotomy v β with hvb | rfl | hbv
    · have hev : popProfile q d α β =ᶠ[𝓝 v] fun x ↦
          (β - α) ^ (3 / 2 : ℝ) * ∑ j ∈ popLiveKinks q α β, d j *
            (unitGram (max 0 (min ((q j - α) / (β - α)) 1)) ((x - α) / (β - α)) /
              Real.sqrt (((x - α) / (β - α)) ^ 3 * (1 - (x - α) / (β - α)) ^ 3 / 3)) := by
        filter_upwards [Ioo_mem_nhds hav hvb] with x hx
        rw [popProfile_def]; exact popProfileSubset_eq_sum_unit q d (popLiveKinks q α β) hαβ hx
      refine ((continuousAt_finset_sum' _ fun j _ ↦ ?_).const_mul _).congr hev.symm
      set p := max 0 (min ((q j - α) / (β - α)) 1)
      have hgram : ContinuousAt (fun x : ℝ ↦ unitGram p ((x - α) / (β - α))) v := by
        rw [show (fun x : ℝ ↦ unitGram p ((x - α) / (β - α))) = fun x : ℝ ↦
            -((x - α) / (β - α)) ^ 2 * (1 - p) ^ 2 *
              (2 * ((x - α) / (β - α)) * p + ((x - α) / (β - α)) - 3 * p) / 6 +
              max (((x - α) / (β - α)) - p) 0 ^ 3 / 6 from funext fun x ↦ unitGram_def _ _]
        fun_prop
      refine (hgram.div (Real.continuous_sqrt.continuousAt.comp (by fun_prop)) ?_).const_mul _
      have hden : 0 < β - α := sub_pos.mpr hαβ
      have hw0 : 0 < (v - α) / (β - α) := div_pos (sub_pos.mpr hav) hden
      have hw1 : 0 < 1 - (v - α) / (β - α) :=
        sub_pos.mpr ((div_lt_one hden).mpr (sub_lt_sub_right hvb α))
      rw [Function.comp_apply]; positivity
    · have h0 := popProfile_eq_zero_of_notMem_Ioo q d (α := α) (β := v) fun h ↦ lt_irrefl v h.2
      rw [continuousAt_iff_continuous_left_right]
      refine ⟨?_, continuousWithinAt_const.congr_of_eventuallyEq (by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact popProfile_eq_zero_of_notMem_Ioo q d fun h ↦ not_lt_of_ge hx h.2) h0⟩
      rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt, h0]
      exact popProfileSubset_tendsto_zero_right q d (popLiveKinks q α v) hαβ
    · exact continuousAt_const.congr (by
        filter_upwards [Ioi_mem_nhds hbv] with x hx
        exact (popProfile_eq_zero_of_notMem_Ioo q d fun h ↦ lt_asymm hx h.2).symm)

private lemma continuous_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
      by_cases ht : t.Nonempty
      · rw [show (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
            fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) from
            funext fun x ↦ Finset.sup'_insert ht _]
        exact (hf a (Finset.mem_insert_self a t)).max
          (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      · have hfun : (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) = f a := funext fun x ↦
          le_antisymm
            (Finset.sup'_le _ _ fun i hi ↦ by
              obtain rfl | hi' := Finset.mem_insert.mp hi
              · exact le_rfl
              · exact absurd ⟨i, hi'⟩ ht)
            (Finset.le_sup' (fun i ↦ f i x) (Finset.mem_insert_self a t))
        rw [hfun]; exact hf a (Finset.mem_insert_self a t)

/-- Continuity of `pooledProfile q d M α β` when $\alpha < \beta$. -/
theorem continuous_pooledProfile {N : ℕ} (q d : Fin N → ℝ) (M : ℕ) {α β : ℝ} (hαβ : α < β) :
    Continuous (pooledProfile q d M α β) := by
  by_cases hP : (gridIndexPairs M).Nonempty
  · have hM := gridIndexPairs_nonempty_iff.mp hP
    rw [show pooledProfile q d M α β = fun v ↦ (gridIndexPairs M).sup' hP fun p ↦
        |popProfile q d (rescaledGridPoint α β M p.1) (rescaledGridPoint α β M p.2) v| from
        funext fun v ↦ by rw [pooledProfile_def, dite_eq_left hP]]
    exact continuous_finset_sup' hP fun p hp ↦ (continuous_popProfile q d
      (rescaledGridPoint_strictMono hαβ hM (mem_gridIndexPairs.mp hp))).abs
  · rw [show pooledProfile q d M α β = fun _ ↦ 0 from
      funext fun v ↦ by rw [pooledProfile_def, dite_eq_right hP]]; exact continuous_const

/-- `pooledProfile q d M α β v` vanishes outside $(\alpha, \beta)$. -/
theorem pooledProfile_eq_zero_of_notMem_Ioo {N : ℕ} (q d : Fin N → ℝ) (M : ℕ) {α β v : ℝ}
    (hαβ : α ≤ β) (hv : v ∉ Set.Ioo α β) : pooledProfile q d M α β v = 0 := by
  rw [pooledProfile_def]; split_ifs with hP
  · have hM := gridIndexPairs_nonempty_iff.mp hP
    refine le_antisymm (Finset.sup'_le hP _ fun p _ ↦ ?_) ?_
    · rw [popProfile_eq_zero_of_notMem_Ioo q d (fun hm ↦ hv
        ⟨(rescaledGridPoint_mem_Icc hαβ hM p.1).1.trans_lt hm.1,
          hm.2.trans_le (rescaledGridPoint_mem_Icc hαβ hM p.2).2⟩), abs_zero]
    · obtain ⟨p, hp⟩ := hP
      exact (abs_nonneg _).trans (Finset.le_sup' (f := fun r : Fin M × Fin M ↦
        |popProfile q d (rescaledGridPoint α β M r.1) (rescaledGridPoint α β M r.2) v|) hp)
  · rfl

/-- The pooled population amplitude
$\Lambda_M(\alpha, \beta) = \sup_{v \in (\alpha, \beta)} \bar D^{(M)}_{\alpha\beta}(v)$. -/
def pooledAmplitude {N : ℕ} (q d : Fin N → ℝ) (M : ℕ) (α β : ℝ) : ℝ :=
  sSup (pooledProfile q d M α β '' Set.Ioo α β)

/-- Definitional unfolding lemma for `pooledAmplitude`. -/
theorem pooledAmplitude_def {N : ℕ} (q d : Fin N → ℝ) (M : ℕ) (α β : ℝ) :
    pooledAmplitude q d M α β = sSup (pooledProfile q d M α β '' Set.Ioo α β) := by rfl

/-- Boundedness above of `pooledProfile q d M α β '' Set.Ioo α β`. -/
theorem pooledProfile_bddAbove {N : ℕ} (q d : Fin N → ℝ) (M : ℕ) {α β : ℝ} (hαβ : α < β) :
    BddAbove (pooledProfile q d M α β '' Set.Ioo α β) :=
  (isCompact_Icc.bddAbove_image (continuous_pooledProfile q d M hαβ).continuousOn).mono
    (Set.image_mono Set.Ioo_subset_Icc_self)

/-- Boundedness above of `(fun v ↦ |popProfile q d α β v|) '' Set.Ioo α β`. -/
theorem popProfile_bddAbove {N : ℕ} (q d : Fin N → ℝ) {α β : ℝ} (hαβ : α < β) :
    BddAbove ((fun v ↦ |popProfile q d α β v|) '' Set.Ioo α β) :=
  (isCompact_Icc.bddAbove_image (continuous_popProfile q d hαβ).abs.continuousOn).mono
    (Set.image_mono Set.Ioo_subset_Icc_self)

/-- Every grid sub-window amplitude is bounded above by `pooledAmplitude q d M α β`. -/
theorem popAmplitude_subwindow_le_pooledAmplitude {N : ℕ} (q d : Fin N → ℝ) {M : ℕ} (hM : 2 ≤ M)
    {α β : ℝ} (hαβ : α < β) {p : Fin M × Fin M} (hp : p ∈ gridIndexPairs M) :
    popAmplitude q d (rescaledGridPoint α β M p.1) (rescaledGridPoint α β M p.2) ≤
      pooledAmplitude q d M α β := by
  have hlt := rescaledGridPoint_strictMono hαβ hM (mem_gridIndexPairs.mp hp)
  rw [popAmplitude_def, pooledAmplitude_def]
  refine csSup_le (Set.image_nonempty.mpr (Set.nonempty_Ioo.mpr hlt)) fun _ ⟨v, hv, hveq⟩ ↦ ?_
  rw [← hveq]; exact (abs_popProfile_le_pooledProfile q d hp).trans
    (le_csSup (pooledProfile_bddAbove q d M hαβ) (Set.mem_image_of_mem _
      ⟨(rescaledGridPoint_mem_Icc hαβ.le hM p.1).1.trans_lt hv.1,
        hv.2.trans_le (rescaledGridPoint_mem_Icc hαβ.le hM p.2).2⟩))

/-- $\Lambda(\alpha, \beta) \le \Lambda_M(\alpha, \beta)$ whenever $M \ge 2$ and
$\alpha < \beta$. -/
theorem popAmplitude_le_pooledAmplitude {N : ℕ} (q d : Fin N → ℝ) {M : ℕ} (hM : 2 ≤ M)
    {α β : ℝ} (hαβ : α < β) : popAmplitude q d α β ≤ pooledAmplitude q d M α β := by
  have h := popAmplitude_subwindow_le_pooledAmplitude q d hM hαβ (fullPair_mem_gridIndexPairs hM)
  rwa [rescaledGridPoint_zero α β (by omega), rescaledGridPoint_last α β hM] at h

/-- Strict positivity $\Lambda_M(\alpha, \beta) > 0$ when $M \ge 2$, $\alpha < \beta$, and
$V(\alpha, \beta)$ is nonempty. -/
theorem pooledAmplitude_pos_of_nonempty {N : ℕ} {q d : Fin N → ℝ} {M : ℕ} (hM : 2 ≤ M)
    {α β : ℝ} (hαβ : α < β) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0)
    (hV : (popLiveKinks q α β).Nonempty) : 0 < pooledAmplitude q d M α β :=
  (popAmplitude_pos_of_nonempty hαβ hq hd hV).trans_le (popAmplitude_le_pooledAmplitude q d hM hαβ)

/-- `popProfile` vanishes identically when $V(\alpha, \beta) = \emptyset$. -/
theorem popProfile_eq_zero_of_empty {N : ℕ} (q d : Fin N → ℝ) {α β : ℝ}
    (hV : popLiveKinks q α β = ∅) (v : ℝ) : popProfile q d α β v = 0 := by
  rw [popProfile_def, popProfileSubset_def, hV, Finset.sum_empty, zero_div]

/-- `popAmplitude` vanishes when $\alpha < \beta$ and $V(\alpha, \beta) = \emptyset$. -/
theorem popAmplitude_eq_zero_of_empty {N : ℕ} (q d : Fin N → ℝ) {α β : ℝ}
    (hαβ : α < β) (hV : popLiveKinks q α β = ∅) : popAmplitude q d α β = 0 := by
  rw [popAmplitude_def, show (fun v ↦ |popProfile q d α β v|) '' Set.Ioo α β = {0} from
    Set.ext fun y ↦ ⟨by rintro ⟨v, _, rfl⟩; simp [popProfile_eq_zero_of_empty q d hV],
      fun hy ↦ by
        obtain ⟨v, hv⟩ := Set.nonempty_Ioo.mpr hαβ
        exact ⟨v, hv, by simp [popProfile_eq_zero_of_empty q d hV, Set.mem_singleton_iff.mp hy]⟩⟩,
    csSup_singleton]

private lemma popLiveKinks_mono {N : ℕ} (q : Fin N → ℝ) {α₁ β₁ α₂ β₂ : ℝ}
    (hα : α₁ ≤ α₂) (hβ : β₂ ≤ β₁) : popLiveKinks q α₂ β₂ ⊆ popLiveKinks q α₁ β₁ := fun _ hj ↦
  mem_popLiveKinks.mpr ⟨hα.trans_lt (mem_popLiveKinks.mp hj).1,
    (mem_popLiveKinks.mp hj).2.trans_le hβ⟩

/-- Vanishing $\Lambda_M(\alpha, \beta) = 0$ when $\alpha < \beta$ and
$V(\alpha, \beta) = \emptyset$. -/
theorem pooledAmplitude_eq_zero_of_empty {N : ℕ} (q d : Fin N → ℝ) (M : ℕ) {α β : ℝ}
    (hαβ : α < β) (hV : popLiveKinks q α β = ∅) : pooledAmplitude q d M α β = 0 := by
  have hzero : ∀ v ∈ Set.Ioo α β, pooledProfile q d M α β v = 0 := by
    intro v _; rw [pooledProfile_def]; split_ifs with hP
    · have hM := gridIndexPairs_nonempty_iff.mp hP
      refine le_antisymm (Finset.sup'_le hP _ fun p _ ↦ ?_) ?_
      · rw [popProfile_eq_zero_of_empty q d (Finset.subset_empty.mp ((popLiveKinks_mono q
          (rescaledGridPoint_mem_Icc hαβ.le hM p.1).1
          (rescaledGridPoint_mem_Icc hαβ.le hM p.2).2).trans hV.subset)), abs_zero]
      · obtain ⟨p, hp⟩ := hP
        exact (abs_nonneg _).trans (Finset.le_sup' (f := fun r : Fin M × Fin M ↦
          |popProfile q d (rescaledGridPoint α β M r.1) (rescaledGridPoint α β M r.2) v|) hp)
    · rfl
  rw [pooledAmplitude_def, show pooledProfile q d M α β '' Set.Ioo α β = {0} from
    Set.ext fun y ↦ ⟨by rintro ⟨v, hv, rfl⟩; exact Set.mem_singleton_iff.mpr (hzero v hv),
      fun hy ↦ by obtain ⟨v, hv⟩ := Set.nonempty_Ioo.mpr hαβ
                  exact ⟨v, hv, (hzero v hv).trans (Set.mem_singleton_iff.mp hy).symm⟩⟩,
    csSup_singleton]

/-- The leftmost maximizer
$c_M(\alpha, \beta) = \min \arg\max_{v \in (\alpha, \beta)} \bar D^{(M)}_{\alpha\beta}(v)$. -/
def pooledArgmax {N : ℕ} (q d : Fin N → ℝ) (M : ℕ) (α β : ℝ) : ℝ :=
  sInf {v ∈ Set.Ioo α β | pooledProfile q d M α β v = pooledAmplitude q d M α β}

/-- Definitional unfolding lemma for `pooledArgmax`. -/
theorem pooledArgmax_def {N : ℕ} (q d : Fin N → ℝ) (M : ℕ) (α β : ℝ) :
    pooledArgmax q d M α β =
      sInf {v ∈ Set.Ioo α β | pooledProfile q d M α β v = pooledAmplitude q d M α β} := by rfl

/-- $c_M(\alpha, \beta)$ lies strictly inside $(\alpha, \beta)$ and attains
$\Lambda_M(\alpha, \beta)$. -/
theorem pooledArgmax_mem {N : ℕ} {q d : Fin N → ℝ} {M : ℕ} (hM : 2 ≤ M)
    {α β : ℝ} (hαβ : α < β) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0)
    (hV : (popLiveKinks q α β).Nonempty) :
    pooledArgmax q d M α β ∈ Set.Ioo α β ∧
      pooledProfile q d M α β (pooledArgmax q d M α β) = pooledAmplitude q d M α β := by
  have hamp_pos := pooledAmplitude_pos_of_nonempty hM hαβ hq hd hV
  have hcont := continuous_pooledProfile q d M hαβ
  obtain ⟨v₀, hv₀_Icc, hv₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨α, ⟨le_rfl, hαβ.le⟩⟩ hcont.continuousOn
  have h0_α := pooledProfile_eq_zero_of_notMem_Ioo q d M hαβ.le fun h ↦ lt_irrefl _ h.1
  have h0_β := pooledProfile_eq_zero_of_notMem_Ioo q d M hαβ.le fun h ↦ lt_irrefl _ h.2
  have hvc_mem := (popArgmax_mem hαβ hq hd hV).1
  have hvc_pos : 0 < pooledProfile q d M α β (popArgmax q d α β) := by
    have hpos := popAmplitude_pos_of_nonempty hαβ hq hd hV
    rw [← (popArgmax_mem hαβ hq hd hV).2] at hpos
    exact hpos.trans_le (abs_popProfile_full_le_pooledProfile q d hM α β _)
  have hv₀_Ioo : v₀ ∈ Set.Ioo α β :=
    ⟨lt_of_le_of_ne hv₀_Icc.1 fun h ↦ by
      have hle : pooledProfile q d M α β (popArgmax q d α β) ≤ pooledProfile q d M α β v₀ :=
        hv₀_max (Set.Ioo_subset_Icc_self hvc_mem)
      rw [← h, h0_α] at hle; linarith,
     lt_of_le_of_ne hv₀_Icc.2 fun h ↦ by
      have hle : pooledProfile q d M α β (popArgmax q d α β) ≤ pooledProfile q d M α β v₀ :=
        hv₀_max (Set.Ioo_subset_Icc_self hvc_mem)
      rw [h, h0_β] at hle; linarith⟩
  have hv₀_eq : pooledProfile q d M α β v₀ = pooledAmplitude q d M α β := le_antisymm
    (le_csSup (pooledProfile_bddAbove q d M hαβ) (Set.mem_image_of_mem _ hv₀_Ioo))
    (by rw [pooledAmplitude_def]; refine csSup_le (Set.image_nonempty.mpr ⟨v₀, hv₀_Ioo⟩) ?_
        rintro y ⟨v, hv, rfl⟩; exact hv₀_max (Set.Ioo_subset_Icc_self hv))
  let S : Set ℝ := {v ∈ Set.Ioo α β | pooledProfile q d M α β v = pooledAmplitude q d M α β}
  have hS_eq : S = Set.Icc α β ∩ pooledProfile q d M α β ⁻¹' {pooledAmplitude q d M α β} := by
    ext v; simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Icc,
      Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1.le, h2.le⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦
      ⟨⟨lt_of_le_of_ne h1 fun h ↦ by rw [← h, h0_α] at h3; linarith,
        lt_of_le_of_ne h2 fun h ↦ by rw [h, h0_β] at h3; linarith⟩, h3⟩⟩
  rw [pooledArgmax_def]
  have hS_closed : IsClosed S := hS_eq ▸ isClosed_Icc.inter (isClosed_singleton.preimage hcont)
  exact hS_closed.csInf_mem ⟨v₀, hv₀_Ioo, hv₀_eq⟩ ⟨α, fun _ hv ↦ hv.1.1.le⟩

/-- The set $\mathcal{P}^*(\alpha, \beta)$ of ordered grid pairs $(i, j)$ attaining
$\Lambda_M(\alpha, \beta)$. -/
def attainingGridPairs {N : ℕ} (q d : Fin N → ℝ) (M : ℕ) (α β : ℝ) : Finset (Fin M × Fin M) :=
  (gridIndexPairs M).filter fun p ↦
    popAmplitude q d (rescaledGridPoint α β M p.1) (rescaledGridPoint α β M p.2) =
      pooledAmplitude q d M α β

/-- Definitional unfolding lemma for `attainingGridPairs`. -/
theorem attainingGridPairs_def {N : ℕ} (q d : Fin N → ℝ) (M : ℕ) (α β : ℝ) :
    attainingGridPairs q d M α β =
      (gridIndexPairs M).filter fun p ↦
        popAmplitude q d (rescaledGridPoint α β M p.1) (rescaledGridPoint α β M p.2) =
          pooledAmplitude q d M α β := by rfl

/-- Membership characterization for `attainingGridPairs`. -/
@[simp, grind =]
theorem mem_attainingGridPairs {N : ℕ} {q d : Fin N → ℝ} {M : ℕ} {α β : ℝ}
    {p : Fin M × Fin M} :
    p ∈ attainingGridPairs q d M α β ↔ p ∈ gridIndexPairs M ∧
      popAmplitude q d (rescaledGridPoint α β M p.1) (rescaledGridPoint α β M p.2) =
        pooledAmplitude q d M α β := by simp [attainingGridPairs]

/-- `attainingGridPairs q d M α β` is nonempty when $M \ge 2$, $\alpha < \beta$, and
$V(\alpha, \beta)$ is nonempty. -/
theorem attainingGridPairs_nonempty {N : ℕ} {q d : Fin N → ℝ} {M : ℕ} (hM : 2 ≤ M)
    {α β : ℝ} (hαβ : α < β) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0)
    (hV : (popLiveKinks q α β).Nonempty) : (attainingGridPairs q d M α β).Nonempty := by
  have hamp_pos := pooledAmplitude_pos_of_nonempty hM hαβ hq hd hV
  obtain ⟨_, hc_eq⟩ := pooledArgmax_mem hM hαβ hq hd hV
  obtain ⟨p, hp, hpeq⟩ := exists_pair_eq_pooledProfile q d hM α β (pooledArgmax q d M α β)
  refine ⟨p, mem_attainingGridPairs.mpr ⟨hp, le_antisymm
    (popAmplitude_subwindow_le_pooledAmplitude q d hM hαβ hp) ?_⟩⟩
  have hlt := rescaledGridPoint_strictMono hαβ hM (mem_gridIndexPairs.mp hp)
  have hc_sub : pooledArgmax q d M α β ∈
      Set.Ioo (rescaledGridPoint α β M p.1) (rescaledGridPoint α β M p.2) := by
    by_contra hnot; rw [popProfile_eq_zero_of_notMem_Ioo q d hnot, abs_zero] at hpeq; linarith
  rw [← hc_eq, hpeq, popAmplitude_def]
  exact le_csSup (popProfile_bddAbove q d hlt) (Set.mem_image_of_mem _ hc_sub)

/-- Pooled amplitude equals the maximum of sub-window amplitudes over ordered grid pairs. -/
theorem pooledAmplitude_eq_sup'_popAmplitude {N : ℕ} {q d : Fin N → ℝ} {M : ℕ} (hM : 2 ≤ M)
    {α β : ℝ} (hαβ : α < β) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0)
    (hV : (popLiveKinks q α β).Nonempty) :
    pooledAmplitude q d M α β =
      (gridIndexPairs M).sup' (gridIndexPairs_nonempty_iff.mpr hM) fun p ↦
        popAmplitude q d (rescaledGridPoint α β M p.1) (rescaledGridPoint α β M p.2) := by
  obtain ⟨p, hp⟩ := attainingGridPairs_nonempty hM hαβ hq hd hV
  rw [mem_attainingGridPairs] at hp
  refine le_antisymm ?_ (Finset.sup'_le (gridIndexPairs_nonempty_iff.mpr hM) _ fun r hr ↦
    popAmplitude_subwindow_le_pooledAmplitude q d hM hαβ hr)
  rw [← hp.2]
  exact Finset.le_sup' (f := fun r : Fin M × Fin M ↦
    popAmplitude q d (rescaledGridPoint α β M r.1) (rescaledGridPoint α β M r.2)) hp.1

end RescaledGrid

section SingleKinkDominance

private lemma popAmplitude_singleton_eq {N : ℕ} {q d : Fin N → ℝ} {α β : ℝ}
    (hαβ : α < β) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) {j : Fin N}
    (hV : popLiveKinks q α β = {j}) : popAmplitude q d α β =
      |d j| * Real.sqrt ((q j - α) ^ 3 * (β - q j) ^ 3 / (3 * (β - α) ^ 3)) := by
  have hj_mem : j ∈ popLiveKinks q α β := hV ▸ Finset.mem_singleton_self j
  obtain ⟨haj, hjb⟩ := mem_popLiveKinks.mp hj_mem
  have hden : 0 < β - α := sub_pos.mpr hαβ
  rw [← (popArgmax_mem hαβ hq hd ⟨j, hj_mem⟩).2, (popArgmax_singleton hαβ hq hd hV).1,
    popProfile_def, popProfileSubset_eq_sum_unit q d _ hαβ ⟨haj, hjb⟩, hV, Finset.sum_singleton]
  set p := (q j - α) / (β - α)
  have hp0 : 0 < p := div_pos (sub_pos.mpr haj) hden
  have hp1 : p < 1 := (div_lt_one hden).mpr (sub_lt_sub_right hjb α)
  have h1p : 1 - p = (β - q j) / (β - α) := by dsimp [p]; field_simp; ring
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hgram : unitGram p p = p ^ 3 * (1 - p) ^ 3 / 3 := by
    rw [unitGram_def, sub_self, max_self]; ring
  rw [min_eq_left hp1.le, max_eq_right hp0.le, hgram, Real.div_sqrt, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hden _), abs_of_nonneg (Real.sqrt_nonneg _), mul_left_comm]
  congr 1
  have hpow : (β - α) ^ (3 / 2 : ℝ) = Real.sqrt ((β - α) ^ 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (β - α) 3, ← Real.rpow_mul hden.le]; norm_num
  rw [hpow, ← Real.sqrt_mul (by positivity)]; congr 1; rw [h1p]; dsimp [p]; field_simp

/-- Harmonic-like scaling factor $H(A, B) = A B / (A + B)$ governing the single-kink continuum
amplitude $\|\Psi^{\alpha\beta}_{q_j}\|^2 = \frac{1}{3} H(q_j - \alpha, \beta - q_j)^3$. -/
def harmonicAmplitudeScale (A B : ℝ) : ℝ := A * B / (A + B)

/-- Definitional unfolding lemma for `harmonicAmplitudeScale`. -/
theorem harmonicAmplitudeScale_def (A B : ℝ) : harmonicAmplitudeScale A B = A * B / (A + B) := by
  rfl

/-- Strict monotonicity of $H(A, B) = AB / (A + B)$ under enlargement of either side. -/
theorem harmonicAmplitudeScale_strict_mono {A₁ B₁ A₂ B₂ : ℝ} (hA₁ : 0 < A₁) (hB₁ : 0 < B₁)
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) (hne : A₁ < A₂ ∨ B₁ < B₂) :
    harmonicAmplitudeScale A₁ B₁ < harmonicAmplitudeScale A₂ B₂ := by
  unfold harmonicAmplitudeScale
  have hA₂ : 0 < A₂ := hA₁.trans_le hA; have hB₂ : 0 < B₂ := hB₁.trans_le hB
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hdiff : A₂ * B₂ * (A₁ + B₁) - A₁ * B₁ * (A₂ + B₂) =
      B₁ * B₂ * (A₂ - A₁) + A₁ * A₂ * (B₂ - B₁) := by ring
  rcases hne with hAlt | hBlt
  · linarith [mul_pos (mul_pos hB₁ hB₂) (sub_pos.mpr hAlt),
      mul_nonneg (mul_pos hA₁ hA₂).le (sub_nonneg.mpr hB)]
  · linarith [mul_nonneg (mul_pos hB₁ hB₂).le (sub_nonneg.mpr hA),
      mul_pos (mul_pos hA₁ hA₂) (sub_pos.mpr hBlt)]

/-- Strict monotonicity of the single-kink population amplitude under proper window inclusion. -/
theorem popAmplitude_singleton_strict_mono {N : ℕ} {q d : Fin N → ℝ}
    {α₁ β₁ α₂ β₂ : ℝ} (hαβ₁ : α₁ < β₁) (hαβ₂ : α₂ < β₂) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0)
    {j : Fin N} (hV₁ : popLiveKinks q α₁ β₁ = {j}) (hV₂ : popLiveKinks q α₂ β₂ = {j})
    (hα : α₂ ≤ α₁) (hβ : β₁ ≤ β₂) (hne : α₂ < α₁ ∨ β₁ < β₂) :
    popAmplitude q d α₁ β₁ < popAmplitude q d α₂ β₂ := by
  rw [popAmplitude_singleton_eq hαβ₁ hq hd hV₁, popAmplitude_singleton_eq hαβ₂ hq hd hV₂]
  have hj₁ := mem_popLiveKinks.mp (hV₁ ▸ Finset.mem_singleton_self j)
  have hA₁ : 0 < q j - α₁ := sub_pos.mpr hj₁.1; have hB₁ : 0 < β₁ - q j := sub_pos.mpr hj₁.2
  have hH_lt := harmonicAmplitudeScale_strict_mono (A₁ := q j - α₁) (B₁ := β₁ - q j)
    (A₂ := q j - α₂) (B₂ := β₂ - q j) hA₁ hB₁ (by linarith) (by linarith)
    (hne.imp (fun h ↦ by linarith) (fun h ↦ by linarith))
  have hH₁_nn : 0 ≤ harmonicAmplitudeScale (q j - α₁) (β₁ - q j) := by
    unfold harmonicAmplitudeScale; positivity
  have hcube := pow_lt_pow_left₀ hH_lt hH₁_nn (by norm_num : 3 ≠ 0)
  have hid (a b : ℝ) (hab : a < b) : (q j - a) ^ 3 * (b - q j) ^ 3 / (3 * (b - a) ^ 3) =
      harmonicAmplitudeScale (q j - a) (b - q j) ^ 3 / 3 := by
    unfold harmonicAmplitudeScale; rw [show (q j - a) + (b - q j) = b - a by ring]
    have hne' : b - a ≠ 0 := (sub_pos.mpr hab).ne'; field_simp
  rw [hid α₁ β₁ hαβ₁, hid α₂ β₂ hαβ₂]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) (by linarith))
    (abs_pos.mpr (hd j))

/-- Single-kink pooled maximization and strict full-window dominance: when
$V(\alpha, \beta) = \{j\}$ and $M \ge 2$, the pooled profile has unique maximizer $q_j$ on
$(\alpha, \beta)$, its amplitude equals the closed-form full-window single-kink amplitude, and
$(0, M - 1)$ is the unique attaining grid pair. -/
theorem pooledArgmax_singleton {N : ℕ} {q d : Fin N → ℝ} {M : ℕ} (hM : 2 ≤ M)
    {α β : ℝ} (hαβ : α < β) (hq : StrictMono q) (hd : ∀ j, d j ≠ 0) {j : Fin N}
    (hV : popLiveKinks q α β = {j}) :
    pooledArgmax q d M α β = q j ∧
      (∀ v ∈ Set.Ioo α β, pooledProfile q d M α β v = pooledAmplitude q d M α β → v = q j) ∧
      pooledAmplitude q d M α β = popAmplitude q d α β ∧
      popAmplitude q d α β =
        |d j| * Real.sqrt ((q j - α) ^ 3 * (β - q j) ^ 3 / (3 * (β - α) ^ 3)) ∧
      attainingGridPairs q d M α β = {(⟨0, by omega⟩, ⟨M - 1, by omega⟩)} := by
  have hj_mem : j ∈ popLiveKinks q α β := hV ▸ Finset.mem_singleton_self j
  have hfull_eq := popAmplitude_singleton_eq hαβ hq hd hV
  have hfull_pos := popAmplitude_pos_of_nonempty hαβ hq hd ⟨j, hj_mem⟩
  have hstrict_pair : ∀ p ∈ gridIndexPairs M, p ≠ (⟨0, by omega⟩, ⟨M - 1, by omega⟩) →
      popAmplitude q d (rescaledGridPoint α β M p.1) (rescaledGridPoint α β M p.2) <
        popAmplitude q d α β := by
    intro p hp hpne
    set γ₁ := rescaledGridPoint α β M p.1; set γ₂ := rescaledGridPoint α β M p.2
    have hlt := rescaledGridPoint_strictMono hαβ hM (mem_gridIndexPairs.mp hp)
    have h1 := rescaledGridPoint_mem_Icc hαβ.le hM p.1
    have h2 := rescaledGridPoint_mem_Icc hαβ.le hM p.2
    rcases Finset.subset_singleton_iff.mp ((popLiveKinks_mono q h1.1 h2.2).trans hV.subset) with
      hempty | hsing
    · linarith [popAmplitude_eq_zero_of_empty q d hlt hempty]
    · refine popAmplitude_singleton_strict_mono hlt hαβ hq hd hsing hV h1.1 h2.2 ?_
      by_contra hnot; push Not at hnot
      exact hpne (Prod.ext
        ((rescaledGridPoint_strictMono hαβ hM).injective
          ((le_antisymm hnot.1 h1.1).trans (rescaledGridPoint_zero α β (by omega)).symm))
        ((rescaledGridPoint_strictMono hαβ hM).injective
          ((le_antisymm h2.2 hnot.2).trans (rescaledGridPoint_last α β hM).symm)))
  have hamp_eq : pooledAmplitude q d M α β = popAmplitude q d α β := by
    refine le_antisymm ?_ (popAmplitude_le_pooledAmplitude q d hM hαβ)
    rw [pooledAmplitude_eq_sup'_popAmplitude hM hαβ hq hd ⟨j, hj_mem⟩]
    refine Finset.sup'_le (gridIndexPairs_nonempty_iff.mpr hM) _ fun p hp ↦ ?_
    by_cases hpeq : p = (⟨0, by omega⟩, ⟨M - 1, by omega⟩)
    · rw [hpeq, rescaledGridPoint_zero α β (by omega), rescaledGridPoint_last α β hM]
    · exact (hstrict_pair p hp hpeq).le
  have hatt : attainingGridPairs q d M α β = {(⟨0, by omega⟩, ⟨M - 1, by omega⟩)} := by
    ext p; rw [mem_attainingGridPairs, Finset.mem_singleton, hamp_eq]
    refine ⟨fun ⟨hp, _⟩ ↦ by by_contra hpne; linarith [hstrict_pair p hp hpne], ?_⟩
    rintro rfl; exact ⟨fullPair_mem_gridIndexPairs hM, by
      rw [rescaledGridPoint_zero α β (by omega), rescaledGridPoint_last α β hM]⟩
  have huniq : ∀ v ∈ Set.Ioo α β,
      pooledProfile q d M α β v = pooledAmplitude q d M α β → v = q j := by
    intro v hv hveq; obtain ⟨p, hp, hpeq⟩ := exists_pair_eq_pooledProfile q d hM α β v
    rw [hamp_eq] at hveq
    have hlt := rescaledGridPoint_strictMono hαβ hM (mem_gridIndexPairs.mp hp)
    have hv_sub : v ∈ Set.Ioo (rescaledGridPoint α β M p.1) (rescaledGridPoint α β M p.2) := by
      by_contra hnot; rw [popProfile_eq_zero_of_notMem_Ioo q d hnot, abs_zero] at hpeq; linarith
    have hp_att : popAmplitude q d (rescaledGridPoint α β M p.1) (rescaledGridPoint α β M p.2) =
        popAmplitude q d α β := le_antisymm
      (hamp_eq ▸ popAmplitude_subwindow_le_pooledAmplitude q d hM hαβ hp)
      (by rw [← hveq, hpeq, popAmplitude_def]
          exact le_csSup (popProfile_bddAbove q d hlt) (Set.mem_image_of_mem _ hv_sub))
    have hp_full : p = (⟨0, by omega⟩, ⟨M - 1, by omega⟩) :=
      Finset.mem_singleton.mp (hatt ▸ mem_attainingGridPairs.mpr ⟨hp, hamp_eq.symm ▸ hp_att⟩)
    rw [hp_full, rescaledGridPoint_zero α β (by omega), rescaledGridPoint_last α β hM] at hpeq
    exact (popArgmax_singleton hαβ hq hd hV).2 v hv (hpeq.symm.trans hveq)
  obtain ⟨hc_mem, hc_eq⟩ := pooledArgmax_mem hM hαβ hq hd ⟨j, hj_mem⟩
  exact ⟨huniq (pooledArgmax q d M α β) hc_mem hc_eq, huniq, hamp_eq, hfull_eq, hatt⟩

end SingleKinkDominance

end Papers.arxiv_2608_21122

end

end
