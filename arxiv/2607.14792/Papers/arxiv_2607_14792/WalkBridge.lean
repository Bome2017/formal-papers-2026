module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan, "On the degree distribution of
   large tentacular Bienaymé-Galton-Watson trees", arXiv:2607.14792,
   https://arxiv.org/abs/2607.14792v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.TiltedShiftLimit
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# Product-Walk Local Limit Bridges

Bridges finite-dimensional product random-walk probabilities `(Measure.pi fun _ : Fin m ↦ η).real`
arising from `ConditionedExpectations` to the infinite-sequence local limit and shifted-ratio
theorems in `PaperLib.Probability.RandomWalk.TiltedShiftLimit` for `arXiv:2607.14792v1`.

## Main declarations

- `Papers.arxiv_2607_14792.pi_real_sum_eq_zero_of_neg`: vanishing of nonnegative walk
  probabilities for strictly negative targets.
- `Papers.arxiv_2607_14792.pi_real_sum_eq_infinitePi`: exact identification of finite-product
  `Fin m → ℕ` walk probabilities with `Measure.infinitePi (fun _ : ℕ ↦ η)`.
- `Papers.arxiv_2607_14792.eventually_pi_prob_shift_le`,
  `Papers.arxiv_2607_14792.tendsto_pi_prob_shift_asymp`: Corollary 2.10 (`\label{corKM}` (ii),
  (iii)) stated directly for `(Measure.pi fun _ : Fin m ↦ η)`.

## Source correspondence

- `main.tex` (`arXiv:2607.14792v1`): Section 2.2
  (`\label{thKM}`, `\label{corKM}` (ii)–(iii)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_14792

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Finset

/-! ### 1. Finite-product walk local limit bridges -/

section ProductWalkBridge

/-- When $z < 0$, no tuple of natural numbers sums to $z$. -/
theorem pi_real_sum_eq_zero_of_neg (η : Measure ℕ) (m : ℕ) {z : ℤ} (hz : z < 0) :
    (Measure.pi fun _ : Fin m ↦ η).real {y : Fin m → ℕ | ∑ j : Fin m, (y j : ℤ) = z} = 0 := by
  have hemp : {y : Fin m → ℕ | ∑ j : Fin m, (y j : ℤ) = z} = ∅ := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have hnn : (0 : ℤ) ≤ ∑ j : Fin m, (y j : ℤ) :=
      Finset.sum_nonneg fun j _ ↦ Int.natCast_nonneg _
    omega
  rw [hemp, measureReal_empty]

/-- Identification of `(Measure.pi fun _ : Fin m ↦ η).real` walk probabilities with
`Measure.infinitePi (fun _ : ℕ ↦ η)`. -/
theorem pi_real_sum_eq_infinitePi (η : Measure ℕ) [IsProbabilityMeasure η] (m : ℕ)
    {z : ℤ} (hz : 0 ≤ z) :
    (Measure.pi fun _ : Fin m ↦ η).real {y : Fin m → ℕ | ∑ j : Fin m, (y j : ℤ) = z} =
      (Measure.infinitePi fun _ : ℕ ↦ η).real
        {ω : ℕ → ℕ | ∑ i ∈ Finset.range m, ω i = z.toNat} := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ η
  let X : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
  have hX_indep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ η) (X := fun _ ω ↦ ω) fun _ ↦ measurable_id
  let Y : Fin m → (ℕ → ℕ) → ℕ := fun j ω ↦ X j.1 ω
  have hY_indep : iIndepFun Y P := hX_indep.precomp Fin.val_injective
  have hmap : P.map (fun ω j ↦ Y j ω) = Measure.pi fun _ : Fin m ↦ η := by
    rw [hY_indep.map_fun_eq_pi_map fun j ↦ (measurable_pi_apply j.1).aemeasurable]
    congr 1; funext j; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ η) j.1
  have hsum_set : {y : Fin m → ℕ | ∑ j : Fin m, (y j : ℤ) = z} =
      {y : Fin m → ℕ | ∑ j : Fin m, y j = z.toNat} := by
    ext y; simp only [Set.mem_ofPred_eq]; constructor
    · intro h; rw [← Int.ofNat_inj, Int.ofNat_toNat, max_eq_left hz, Nat.cast_sum]; exact h
    · intro h; rw [← Nat.cast_sum, h, Int.ofNat_toNat, max_eq_left hz]
  have hpre : (fun ω j ↦ Y j ω) ⁻¹' {y : Fin m → ℕ | ∑ j : Fin m, y j = z.toNat} =
      {ω : ℕ → ℕ | ∑ i ∈ Finset.range m, ω i = z.toNat} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Y, X]
    rw [← Fin.sum_univ_eq_sum_range]
  have hmeas_set : MeasurableSet {y : Fin m → ℕ | ∑ j : Fin m, y j = z.toNat} :=
    measurableSet_eq_fun (Finset.univ.measurable_sum fun j _ ↦ measurable_pi_apply j)
      measurable_const
  rw [hsum_set, ← hmap, Measure.real_def, Measure.real_def,
    Measure.map_apply (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1) hmeas_set, hpre]

/-- **Corollary 2.10(ii)** stated for `Measure.pi`: uniform upper bound at
shifted step count $n - k_n - r$ across $-k_n \le z \le 0$. -/
theorem eventually_pi_prob_shift_le (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) (h1 : 0 < η.real {1})
    {k : ℕ → ℕ} (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) {b : ℕ → ℝ} (r : ℕ)
    (hb : ∀ᶠ n in atTop,
      0 < b n ∧ b n < 1 ∧ natTiltLogDeriv η (b n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ))) :
    ∃ C > 0, ∀ᶠ n in atTop, ∀ z : ℤ, -(k n : ℤ) ≤ z → z ≤ 0 →
      (Measure.pi fun _ : Fin (n - k n - r) ↦ η).real
          {y : Fin (n - k n - r) → ℕ | ∑ j : Fin (n - k n - r), (y j : ℤ) = (k n : ℤ) + z} ≤
        C * (1 / Real.sqrt (k n)) *
          (natGenFun η (b n) ^ (n - k n - r) / b n ^ (k n + z).toNat) := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ η
  let X : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
  have hX_indep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ η) (X := fun _ ω ↦ ω) fun _ ↦ measurable_id
  have hX_law : ∀ i, HasLaw (X i) η P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ η) i⟩
  obtain ⟨C, hC, hev⟩ :=
    eventually_iidWalk_prob_shift_le h0 h1 hX_indep hX_law hk_sub hk_top r hb
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with n hn z hz_lo hz_hi
  rw [pi_real_sum_eq_infinitePi η (n - k n - r) (by omega)]
  exact hn z hz_lo hz_hi

/-- **Corollary 2.10(iii)** stated for `Measure.pi`: exact local limit
asymptotics at shifted step count $n - k_n - r$ and fixed target offset $k_n - s$. -/
theorem tendsto_pi_prob_shift_asymp (η : Measure ℕ) [IsProbabilityMeasure η]
    (h0 : 0 < η.real {0}) (h1 : 0 < η.real {1})
    {k : ℕ → ℕ} (hk_sub : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hk_top : Tendsto k atTop atTop) {b : ℕ → ℝ} (r : ℕ) (s : ℤ)
    (hb : ∀ᶠ n in atTop,
      0 < b n ∧ b n < 1 ∧ natTiltLogDeriv η (b n) = (k n : ℝ) / ((n : ℝ) - (k n : ℝ))) :
    Tendsto (fun n ↦
      (Measure.pi fun _ : Fin (n - k n - r) ↦ η).real
          {y : Fin (n - k n - r) → ℕ | ∑ j : Fin (n - k n - r), (y j : ℤ) = (k n : ℤ) - s} /
        ((1 / Real.sqrt (2 * Real.pi * (k n : ℝ))) *
          (natGenFun η (b n) ^ (n - k n - r) / b n ^ ((k n : ℤ) - s).toNat)))
      atTop (𝓝 1) := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ η
  let X : ℕ → (ℕ → ℕ) → ℕ := fun i ω ↦ ω i
  have hX_indep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ η) (X := fun _ ω ↦ ω) fun _ ↦ measurable_id
  have hX_law : ∀ i, HasLaw (X i) η P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ η) i⟩
  refine (tendsto_iidWalk_prob_shift_asymp h0 h1 hX_indep hX_law hk_sub hk_top r s hb).congr' ?_
  filter_upwards [hk_top.eventually_ge_atTop s.natAbs] with n hk_ge
  dsimp only [X, P]
  rw [pi_real_sum_eq_infinitePi η (n - k n - r) (by omega)]

end ProductWalkBridge

end Papers.arxiv_2607_14792
