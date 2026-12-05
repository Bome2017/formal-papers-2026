module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Brantner, Tomasz Tyranowski,
   "Learning Deterministic and Stochastic Forced Hamiltonian Systems", arXiv:2608.19688 (v1),
   https://arxiv.org/abs/2608.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticCalculus.Stratonovich
public import Papers.arxiv_2608_19688.StochasticMidpoint

import TauCeti.Probability.Independence.Filtration

/-!
# Canonical Wiener Process on `[0, ∞)` and Multiple Stratonovich Integrals

Formalization of the `[0, ∞)` canonical `m`-dimensional standard Brownian motion and multiple
Stratonovich integral carriers in Section 5.2 of `arXiv:2608.19688v1` under standard Lean axioms:
1. `[0, ∞)` multi-dimensional glued Brownian motion (`canonicalWienerProcess`) built directly on
   `ProbabilityTheory.piGluedWienerProcess (Fin m)` and `ProbabilityTheory.piGluedWienerMeasure`,
   together with coordinate Brownianity (`isIndepBrownian_canonicalWienerProcess`), independent
   increments across all monotone times (`hasIndepIncrements_canonicalWienerProcess`), and
   coordinate-independent centered Gaussian increment laws for all `0 ≤ t₀ ≤ t₁`
   (`hasLaw_and_iIndepFun_wienerIncrement_canonicalWienerProcess`).
2. Time-augmented `(m + 1)`-dimensional path `timeWienerProcess` and recursive discrete midpoint
   Stratonovich iterated sums (`stratonovichIteratedPrefix`, `stratonovichIteratedSum`, Eq. 5.8)
   via `ProbabilityTheory.stratonovichSum`, proving exact algebraic formulas for `J_0`, `J_i`,
   `J_{0, 0}`, `J_{i, i}`, discrete integration by parts `J_{j₀, j₁} + J_{j₁, j₀}`, and
   in-probability convergence along vanishing-mesh partitions (`tendstoInMeasure_...`).

## Main declarations

- `canonicalWienerProcess`, `canonicalWienerProcess_zero`, `continuous_canonicalWienerProcess`,
  `measurable_canonicalWienerProcess_eval`, `isIndepBrownian_canonicalWienerProcess`,
  `hasIndepIncrements_canonicalWienerProcess`,
  `hasLaw_and_iIndepFun_wienerIncrement_canonicalWienerProcess`.
- `timeWienerProcess`, `stratonovichIteratedPrefix`, `stratonovichIteratedSum`,
  `stratonovichIteratedSum_one_eq_sub`, `stratonovichIteratedSum_timeWiener_one_zero`,
  `stratonovichIteratedSum_timeWiener_one_succ`, `stratonovichIteratedSum_two_diag`,
  `stratonovichIteratedSum_two_swap_add`, `stratonovichIteratedSum_timeWiener_two_zero_zero`,
  `stratonovichIteratedSum_timeWiener_two_succ_succ`,
  `tendstoInMeasure_stratonovichIteratedSum_two_succ_succ`,
  `tendstoInMeasure_stratonovichIteratedSum_zero_succ`,
  `tendstoInMeasure_stratonovichIteratedSum_succ_zero`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`, Section 5.2):
- Standard `m`-dimensional Wiener process `W(t) = (W^1(t), ..., W^m(t))` (`main.tex` lines
  1032–1085): `canonicalWienerProcess`, `isIndepBrownian_canonicalWienerProcess`,
  `hasIndepIncrements_canonicalWienerProcess`,
  `hasLaw_and_iIndepFun_wienerIncrement_canonicalWienerProcess`.
- `\label{eq: Multiple Stratonovich integrals}` (Eq. 5.8, `main.tex` lines 1088–1095):
  `timeWienerProcess`, `stratonovichIteratedPrefix`, `stratonovichIteratedSum`,
  `tendstoInMeasure_stratonovichIteratedSum_two_succ_succ`,
  `tendstoInMeasure_stratonovichIteratedSum_zero_succ`,
  `tendstoInMeasure_stratonovichIteratedSum_succ_zero`.

## Formalization Notes

None.
-/
public section
noncomputable section
open scoped MeasureTheory NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2608_19688

/-! ### 1. Canonical `[0, ∞)` `m`-Dimensional Glued Wiener Process -/

section CanonicalWiener

/-- Canonical `m`-dimensional standard Brownian motion on `[0, ∞)` realized on the product
Wiener space `Fin m → ℕ → C(unitInterval, ℝ)` equipped with `ProbabilityTheory.piGluedWienerMeasure`
via `ProbabilityTheory.piGluedWienerProcess` (extended continuously by `0` on `t ≤ 0`). -/
@[expose] noncomputable def canonicalWienerProcess (m : ℕ)
    (w : Fin m → ℕ → C(unitInterval, ℝ)) (t : ℝ) : ConfigSpace m :=
  WithLp.toLp 2 (fun i : Fin m ↦ ProbabilityTheory.piGluedWienerProcess (Fin m) i t.toNNReal w)

theorem canonicalWienerProcess_def (m : ℕ) (w : Fin m → ℕ → C(unitInterval, ℝ)) (t : ℝ) :
    canonicalWienerProcess m w t =
      WithLp.toLp 2
        (fun i : Fin m ↦ ProbabilityTheory.piGluedWienerProcess (Fin m) i t.toNNReal w) := rfl

@[simp, grind =] theorem canonicalWienerProcess_apply (m : ℕ)
    (w : Fin m → ℕ → C(unitInterval, ℝ)) (t : ℝ) (i : Fin m) :
    canonicalWienerProcess m w t i =
      ProbabilityTheory.piGluedWienerProcess (Fin m) i t.toNNReal w := rfl

theorem canonicalWienerProcess_coe (m : ℕ)
    (w : Fin m → ℕ → C(unitInterval, ℝ)) (t : ℝ≥0) (i : Fin m) :
    canonicalWienerProcess m w (t : ℝ) i =
      ProbabilityTheory.piGluedWienerProcess (Fin m) i t w := by
  simp [canonicalWienerProcess_apply]

/-- Every path `w` of `canonicalWienerProcess m` starts at `0` at time `t = 0`. -/
@[simp, grind =] theorem canonicalWienerProcess_zero (m : ℕ)
    (w : Fin m → ℕ → C(unitInterval, ℝ)) :
    canonicalWienerProcess m w 0 = 0 := by
  ext i
  simp [canonicalWienerProcess_apply, ProbabilityTheory.piGluedWienerProcess_apply,
    ProbabilityTheory.gluedWienerProcess_zero]

/-- Every path `w` of `canonicalWienerProcess m` is continuous in `t : ℝ`. -/
theorem continuous_canonicalWienerProcess (m : ℕ) (w : Fin m → ℕ → C(unitInterval, ℝ)) :
    Continuous (canonicalWienerProcess m w) := by
  refine (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp (continuous_pi fun i : Fin m ↦ ?_)
  exact (ProbabilityTheory.continuous_gluedWienerProcess (w i)).comp continuous_real_toNNReal

/-- At every fixed time `t : ℝ`, `w ↦ canonicalWienerProcess m w t` is measurable. -/
theorem measurable_canonicalWienerProcess_eval (m : ℕ) (t : ℝ) :
    Measurable (fun w : Fin m → ℕ → C(unitInterval, ℝ) ↦ canonicalWienerProcess m w t) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.measurable.comp
    (Measurable.of_eval fun i ↦
      (ProbabilityTheory.measurable_gluedWienerProcess t.toNNReal).comp (measurable_pi_apply i))

/-- Under `ProbabilityTheory.piGluedWienerMeasure (Fin m)`, the coordinate processes of
`canonicalWienerProcess m` on `ℝ≥0` form an `m`-dimensional independent standard Brownian motion. -/
theorem isIndepBrownian_canonicalWienerProcess (m : ℕ) :
    ProbabilityTheory.IsIndepBrownian
      (fun (i : Fin m) (t : ℝ≥0) (w : Fin m → ℕ → C(unitInterval, ℝ)) ↦
        canonicalWienerProcess m w (t : ℝ) i)
      (ProbabilityTheory.piGluedWienerMeasure (Fin m)) := by
  have heq : (fun (i : Fin m) (t : ℝ≥0) (w : Fin m → ℕ → C(unitInterval, ℝ)) ↦
      canonicalWienerProcess m w (t : ℝ) i) = ProbabilityTheory.piGluedWienerProcess (Fin m) := by
    funext i t w; simp
  rw [heq]
  exact ProbabilityTheory.isIndepBrownian_piGluedWienerProcess (Fin m)

/-- Under `ProbabilityTheory.piGluedWienerMeasure (Fin m)`, the `m`-dimensional process
`canonicalWienerProcess m` has independent increments across all monotone times in `[0, ∞)`. -/
theorem hasIndepIncrements_canonicalWienerProcess (m : ℕ) :
    ProbabilityTheory.HasIndepIncrements
      (fun (t : ℝ≥0) (w : Fin m → ℕ → C(unitInterval, ℝ)) ↦ canonicalWienerProcess m w (t : ℝ))
      (ProbabilityTheory.piGluedWienerMeasure (Fin m)) := by
  let hfilt := ProbabilityTheory.isFilteredIndepPreBrownian_piGluedWienerProcess (Fin m)
  let _ : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.piGluedWienerMeasure (Fin m)) :=
    hfilt.1
  let hmeas : ∀ u : ℝ≥0, MeasureTheory.StronglyMeasurable
      (fun (w : Fin m → ℕ → C(unitInterval, ℝ)) (i : Fin m) ↦
        ProbabilityTheory.piGluedWienerProcess (Fin m) i u w) :=
    fun u ↦ (Measurable.of_eval fun i ↦
      (ProbabilityTheory.measurable_gluedWienerProcess u).comp
        (measurable_pi_apply i)).stronglyMeasurable
  let ℱ := MeasureTheory.Filtration.natural
    (fun u w (i : Fin m) ↦ ProbabilityTheory.piGluedWienerProcess (Fin m) i u w) hmeas
  refine MeasureTheory.Adapted.hasIndepIncrements (ℱ := ℱ) (fun t ↦ ?_) fun s t hst ↦ ?_
  · have hEq : (fun w ↦ canonicalWienerProcess m w (t : ℝ)) =
        (EuclideanSpace.equiv (Fin m) ℝ).symm ∘
          (fun w i ↦ ProbabilityTheory.piGluedWienerProcess (Fin m) i t w) := by
      ext w i; simp
    rw [hEq]
    exact ((EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp_stronglyMeasurable
      (MeasureTheory.Filtration.stronglyAdapted_natural hmeas t)).measurable
  · refine ProbabilityTheory.indep_of_indep_of_le_left (hfilt.2.2.2 hst).2 ?_
    have hmap : ((fun w ↦ canonicalWienerProcess m w (t : ℝ)) -
          (fun w ↦ canonicalWienerProcess m w (s : ℝ))) =
        (EuclideanSpace.equiv (Fin m) ℝ).symm ∘
          (fun w i ↦ ProbabilityTheory.piGluedWienerProcess (Fin m) i t w -
            ProbabilityTheory.piGluedWienerProcess (Fin m) i s w) := by
      ext w i; simp
    rw [hmap, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.measurable.comap_le

/-- Under `ProbabilityTheory.piGluedWienerMeasure (Fin m)`, for all `0 ≤ t₀ ≤ t₁`, the coordinate
increments `wienerIncrement (canonicalWienerProcess m) t₀ t₁ w i` (`i : Fin m`) are mutually
independent and centered Gaussian with variance `t₁ - t₀`. -/
theorem hasLaw_and_iIndepFun_wienerIncrement_canonicalWienerProcess (m : ℕ)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) :
    ProbabilityTheory.iIndepFun
        (fun (i : Fin m) (w : Fin m → ℕ → C(unitInterval, ℝ)) ↦
          wienerIncrement (canonicalWienerProcess m) t₀ t₁ w i)
        (ProbabilityTheory.piGluedWienerMeasure (Fin m)) ∧
      ∀ i : Fin m, ProbabilityTheory.HasLaw
        (fun w : Fin m → ℕ → C(unitInterval, ℝ) ↦
          wienerIncrement (canonicalWienerProcess m) t₀ t₁ w i)
        (ProbabilityTheory.gaussianReal 0 ⟨t₁ - t₀, sub_nonneg.mpr ht₀₁⟩)
        (ProbabilityTheory.piGluedWienerMeasure (Fin m)) := by
  have hW := ProbabilityTheory.isIndepPreBrownian_piGluedWienerProcess (Fin m)
  have hs : t₀.toNNReal ≤ t₁.toNNReal := Real.toNNReal_le_toNNReal ht₀₁
  have hfun_eq : (fun (i : Fin m) (w : Fin m → ℕ → C(unitInterval, ℝ)) ↦
      wienerIncrement (canonicalWienerProcess m) t₀ t₁ w i) =
      fun i w ↦ ProbabilityTheory.piGluedWienerProcess (Fin m) i t₁.toNNReal w -
        ProbabilityTheory.piGluedWienerProcess (Fin m) i t₀.toNNReal w := rfl
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [hfun_eq]
    exact hW.iIndepFun_sub t₀.toNNReal t₁.toNNReal
  · have hvar : t₁.toNNReal - t₀.toNNReal = ⟨t₁ - t₀, sub_nonneg.mpr ht₀₁⟩ := by
      ext
      rw [NNReal.coe_sub hs, Real.coe_toNNReal _ (ht₀.trans ht₀₁), Real.coe_toNNReal _ ht₀]
      rfl
    rw [← hvar]
    exact (hW.coord i).hasLaw_sub_of_le hs

end CanonicalWiener

/-! ### 2. Multiple Stratonovich Integrals via Midpoint Sums (Eq. 5.8) -/

section StratonovichIterated

/-- Time-augmented `(m + 1)`-dimensional process `Z(t) = (t, W^1(t), ..., W^m(t))` on `ℝ≥0`
(Eq. 5.8). -/
@[expose] def timeWienerProcess {Ω : Type*} {m : ℕ} (W : Ω → ℝ → ConfigSpace m) (w : Ω)
    (t : ℝ≥0) : Fin (m + 1) → ℝ :=
  Fin.cases (t : ℝ) (fun i ↦ W w (t : ℝ) i)

theorem timeWienerProcess_def {Ω : Type*} {m : ℕ} (W : Ω → ℝ → ConfigSpace m) (w : Ω)
    (t : ℝ≥0) : timeWienerProcess W w t = Fin.cases (t : ℝ) (fun i ↦ W w (t : ℝ) i) := rfl

@[simp, grind =] theorem timeWienerProcess_zero {Ω : Type*} {m : ℕ}
    (W : Ω → ℝ → ConfigSpace m) (w : Ω) (t : ℝ≥0) :
    timeWienerProcess W w t 0 = (t : ℝ) := rfl

@[simp, grind =] theorem timeWienerProcess_succ {Ω : Type*} {m : ℕ}
    (W : Ω → ℝ → ConfigSpace m) (w : Ω) (t : ℝ≥0) (i : Fin m) :
    timeWienerProcess W w t i.succ = W w (t : ℝ) i := rfl

/-- Prefix discrete midpoint Stratonovich iterated integral on a grid `τ : Fin (N + 1) → ℝ≥0`,
defined recursively via `ProbabilityTheory.stratonovichSum` (Eq. 5.8). -/
@[expose] noncomputable def stratonovichIteratedPrefix {m N : ℕ}
    (Z : ℝ≥0 → Fin (m + 1) → ℝ) (τ : Fin (N + 1) → ℝ≥0) :
    ∀ {l : ℕ}, (Fin l → Fin (m + 1)) → Fin (N + 1) → ℝ
  | 0, _, _ => 1
  | l + 1, idx, k =>
    ProbabilityTheory.stratonovichSum
      (stratonovichIteratedPrefix Z τ (Fin.init idx))
      (fun p : Fin (N + 1) ↦ Z (τ p) (idx (Fin.last l)))
      (fun j : Fin (k.1 + 1) ↦ ⟨j.1, Nat.lt_of_lt_of_le j.isLt k.isLt⟩)

/-- Multiple discrete midpoint Stratonovich integral `J_{i_1, ..., i_l}` along a partition
`τ : Fin (N + 1) → ℝ≥0` via `ProbabilityTheory.stratonovichSum` (Eq. 5.8). -/
@[expose] noncomputable def stratonovichIteratedSum {m N : ℕ} (Z : ℝ≥0 → Fin (m + 1) → ℝ)
    (τ : Fin (N + 1) → ℝ≥0) {l : ℕ} (idx : Fin l → Fin (m + 1)) : ℝ :=
  stratonovichIteratedPrefix Z τ idx (Fin.last N)

@[simp, grind =] theorem stratonovichIteratedSum_zero {m N : ℕ} (Z : ℝ≥0 → Fin (m + 1) → ℝ)
    (τ : Fin (N + 1) → ℝ≥0) (idx : Fin 0 → Fin (m + 1)) :
    stratonovichIteratedSum Z τ idx = 1 := rfl

@[simp, grind =] theorem stratonovichIteratedSum_succ {m N l : ℕ} (Z : ℝ≥0 → Fin (m + 1) → ℝ)
    (τ : Fin (N + 1) → ℝ≥0) (idx : Fin (l + 1) → Fin (m + 1)) :
    stratonovichIteratedSum Z τ idx =
      ProbabilityTheory.stratonovichSum
        (stratonovichIteratedPrefix Z τ (Fin.init idx))
        (fun p : Fin (N + 1) ↦ Z (τ p) (idx (Fin.last l))) id := rfl

private lemma fin_sum_succ_sub_castSucc {n : ℕ} (h : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (h i.succ - h i.castSucc) = h (Fin.last n) - h 0 := by
  let f : ℕ → ℝ := fun k ↦ if hk : k < n + 1 then h ⟨k, hk⟩ else 0
  have heq : (∑ i : Fin n, (h i.succ - h i.castSucc)) =
      ∑ k ∈ Finset.range n, (f (k + 1) - f k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ f (k + 1) - f k) n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : i.1 < n + 1 := Nat.lt_succ_of_lt i.isLt
    have hi2 : i.1 + 1 < n + 1 := Nat.succ_lt_succ i.isLt
    dsimp only [f]
    split_ifs
    rfl
  rw [heq, Finset.sum_range_sub f n]
  have hn : n < n + 1 := Nat.lt_succ_self n
  have h0 : (0 : ℕ) < n + 1 := Nat.succ_pos n
  dsimp only [f]
  split_ifs
  rfl

private lemma stratonovichSum_sub_const_right {ι : Type*} {n : ℕ} (g X : ι → ℝ) (c : ℝ)
    (σ : Fin (n + 1) → ι) :
    ProbabilityTheory.stratonovichSum g (fun x ↦ X x - c) σ =
      ProbabilityTheory.stratonovichSum g X σ := by
  simp [ProbabilityTheory.stratonovichSum_eq_midpoint]

private lemma stratonovichSum_add_comm {ι : Type*} {n : ℕ} (f g : ι → ℝ) (σ : Fin (n + 1) → ι) :
    ProbabilityTheory.stratonovichSum f g σ + ProbabilityTheory.stratonovichSum g f σ =
      f (σ (Fin.last n)) * g (σ (Fin.last n)) - f (σ 0) * g (σ 0) := by
  rw [ProbabilityTheory.stratonovichSum_eq_midpoint, ProbabilityTheory.stratonovichSum_eq_midpoint,
    ← Finset.sum_add_distrib]
  have hterm (i : Fin n) :
      ((f (σ i.castSucc) + f (σ i.succ)) / 2) * (g (σ i.succ) - g (σ i.castSucc)) +
        ((g (σ i.castSucc) + g (σ i.succ)) / 2) * (f (σ i.succ) - f (σ i.castSucc)) =
      f (σ i.succ) * g (σ i.succ) - f (σ i.castSucc) * g (σ i.castSucc) := by ring
  simp_rw [hterm]
  exact fin_sum_succ_sub_castSucc (fun j ↦ f (σ j) * g (σ j))

theorem stratonovichIteratedPrefix_one {m N : ℕ} (Z : ℝ≥0 → Fin (m + 1) → ℝ)
    (τ : Fin (N + 1) → ℝ≥0) (idx : Fin 1 → Fin (m + 1)) (k : Fin (N + 1)) :
    stratonovichIteratedPrefix Z τ idx k = Z (τ k) (idx 0) - Z (τ 0) (idx 0) := by
  dsimp [stratonovichIteratedPrefix]
  rw [ProbabilityTheory.stratonovichSum_eq_midpoint]
  have hterm (i : Fin k.1) :
      ((1 + 1 : ℝ) / 2) *
        (Z (τ ⟨i.1 + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ i.isLt) k.isLt⟩) (idx 0) -
          Z (τ ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.isLt) k.isLt⟩) (idx 0)) =
      Z (τ ⟨i.1 + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ i.isLt) k.isLt⟩) (idx 0) -
        Z (τ ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.isLt) k.isLt⟩) (idx 0) := by
    norm_num
  have hsum := fin_sum_succ_sub_castSucc
    (fun j : Fin (k.1 + 1) ↦ Z (τ ⟨j.1, Nat.lt_of_lt_of_le j.isLt k.isLt⟩) (idx 0))
  simpa using hsum

/-- First-order Stratonovich sum `J_j(τ) = Z(τ_N)^j - Z(τ_0)^j` on every partition `τ`. -/
theorem stratonovichIteratedSum_one_eq_sub {m N : ℕ} (Z : ℝ≥0 → Fin (m + 1) → ℝ)
    (τ : Fin (N + 1) → ℝ≥0) (j : Fin (m + 1)) :
    stratonovichIteratedSum Z τ (fun _ : Fin 1 ↦ j) = Z (τ (Fin.last N)) j - Z (τ 0) j :=
  stratonovichIteratedPrefix_one Z τ (fun _ ↦ j) (Fin.last N)

/-- Exact first-order time integral `J_0(τ) = t₁ - t₀` on any partition `τ` from `t₀` to `t₁`. -/
theorem stratonovichIteratedSum_timeWiener_one_zero {Ω : Type*} {m N : ℕ}
    (W : Ω → ℝ → ConfigSpace m) (w : Ω) {τ : Fin (N + 1) → ℝ≥0} {t₀ t₁ : ℝ≥0}
    (hτ₀ : τ 0 = t₀) (hτ₁ : τ (Fin.last N) = t₁) :
    stratonovichIteratedSum (timeWienerProcess W w) τ (fun _ : Fin 1 ↦ (0 : Fin (m + 1))) =
      (t₁ : ℝ) - (t₀ : ℝ) := by
  rw [stratonovichIteratedSum_one_eq_sub, hτ₀, hτ₁]
  simp

/-- Exact first-order Wiener integral `J_i(τ) = ΔW^i` on any partition `τ` from `t₀` to `t₁`,
requiring no pathwise differentiability on `W`. -/
theorem stratonovichIteratedSum_timeWiener_one_succ {Ω : Type*} {m N : ℕ}
    (W : Ω → ℝ → ConfigSpace m) (w : Ω) {τ : Fin (N + 1) → ℝ≥0} {t₀ t₁ : ℝ≥0}
    (hτ₀ : τ 0 = t₀) (hτ₁ : τ (Fin.last N) = t₁) (i : Fin m) :
    stratonovichIteratedSum (timeWienerProcess W w) τ (fun _ : Fin 1 ↦ i.succ) =
      wienerIncrement W (t₀ : ℝ) (t₁ : ℝ) w i := by
  rw [stratonovichIteratedSum_one_eq_sub, hτ₀, hτ₁]
  simp [wienerIncrement_apply]

private lemma stratonovichIteratedSum_two_eq {m N : ℕ} (Z : ℝ≥0 → Fin (m + 1) → ℝ)
    (τ : Fin (N + 1) → ℝ≥0) (idx : Fin 2 → Fin (m + 1)) :
    stratonovichIteratedSum Z τ idx =
      ProbabilityTheory.stratonovichSum
        (fun p : Fin (N + 1) ↦ Z (τ p) (idx 0) - Z (τ 0) (idx 0))
        (fun p : Fin (N + 1) ↦ Z (τ p) (idx 1) - Z (τ 0) (idx 1)) id := by
  rw [stratonovichIteratedSum_succ, stratonovichSum_sub_const_right _ _ (Z (τ 0) (idx 1))]
  congr 1
  funext p
  exact stratonovichIteratedPrefix_one Z τ (Fin.init idx) p

/-- Second-order diagonal Stratonovich identity `J_{j, j}(τ) = (Z(τ_N)^j - Z(τ_0)^j)^2 / 2`
for every coordinate `j : Fin (m + 1)` on every partition `τ`. -/
theorem stratonovichIteratedSum_two_diag {m N : ℕ} (Z : ℝ≥0 → Fin (m + 1) → ℝ)
    (τ : Fin (N + 1) → ℝ≥0) (j : Fin (m + 1)) :
    stratonovichIteratedSum Z τ (fun _ : Fin 2 ↦ j) =
      (Z (τ (Fin.last N)) j - Z (τ 0) j) ^ 2 / 2 := by
  rw [stratonovichIteratedSum_two_eq, ProbabilityTheory.stratonovichSum_self]
  simp

/-- Discrete Stratonovich integration by parts:
`J_{j₀, j₁}(τ) + J_{j₁, j₀}(τ) = (ΔZ^{j₀}) * (ΔZ^{j₁})` on every partition `τ`. -/
theorem stratonovichIteratedSum_two_swap_add {m N : ℕ} (Z : ℝ≥0 → Fin (m + 1) → ℝ)
    (τ : Fin (N + 1) → ℝ≥0) (j₀ j₁ : Fin (m + 1)) :
    stratonovichIteratedSum Z τ ![j₀, j₁] + stratonovichIteratedSum Z τ ![j₁, j₀] =
      (Z (τ (Fin.last N)) j₀ - Z (τ 0) j₀) * (Z (τ (Fin.last N)) j₁ - Z (τ 0) j₁) := by
  rw [stratonovichIteratedSum_two_eq, stratonovichIteratedSum_two_eq]
  simpa using stratonovichSum_add_comm
    (fun p : Fin (N + 1) ↦ Z (τ p) j₀ - Z (τ 0) j₀)
    (fun p : Fin (N + 1) ↦ Z (τ p) j₁ - Z (τ 0) j₁) id

/-- Second-order pure time integral `J_{0, 0}(τ) = (t₁ - t₀)^2 / 2` on any partition `τ`. -/
theorem stratonovichIteratedSum_timeWiener_two_zero_zero {Ω : Type*} {m N : ℕ}
    (W : Ω → ℝ → ConfigSpace m) (w : Ω) {τ : Fin (N + 1) → ℝ≥0} {t₀ t₁ : ℝ≥0}
    (hτ₀ : τ 0 = t₀) (hτ₁ : τ (Fin.last N) = t₁) :
    stratonovichIteratedSum (timeWienerProcess W w) τ (fun _ : Fin 2 ↦ (0 : Fin (m + 1))) =
      ((t₁ : ℝ) - (t₀ : ℝ)) ^ 2 / 2 := by
  rw [stratonovichIteratedSum_two_diag, hτ₀, hτ₁]; simp

/-- Second-order Wiener diagonal Stratonovich identity `J_{i, i}(τ) = (ΔW^i)^2 / 2` (with zero
Itô correction) on any partition `τ`. -/
theorem stratonovichIteratedSum_timeWiener_two_succ_succ {Ω : Type*} {m N : ℕ}
    (W : Ω → ℝ → ConfigSpace m) (w : Ω) {τ : Fin (N + 1) → ℝ≥0} {t₀ t₁ : ℝ≥0}
    (hτ₀ : τ 0 = t₀) (hτ₁ : τ (Fin.last N) = t₁) (i : Fin m) :
    stratonovichIteratedSum (timeWienerProcess W w) τ (fun _ : Fin 2 ↦ i.succ) =
      (wienerIncrement W (t₀ : ℝ) (t₁ : ℝ) w i) ^ 2 / 2 := by
  rw [stratonovichIteratedSum_two_diag, hτ₀, hτ₁]; simp [wienerIncrement_apply]

/-- Along any vanishing-mesh monotone partition sequence `grid` of `[0, T]`, the diagonal
Wiener Stratonovich iterated sum `J_{i, i}` agrees with `ProbabilityTheory.stratonovichSum` and
converges in `piGluedWienerMeasure`-probability to `W^i(T)^2 / 2` (zero Itô correction). -/
theorem tendstoInMeasure_stratonovichIteratedSum_two_succ_succ (m : ℕ) (i : Fin m) {T : ℝ≥0}
    {N : ℕ → ℕ} {grid : ∀ k : ℕ, Fin (N k + 1) → ℝ≥0}
    (hgrid_mono : ∀ k, Monotone (grid k)) (hgrid_zero : ∀ k, grid k 0 = 0)
    (hgrid_last : ∀ k, grid k (Fin.last (N k)) = T) {δ : ℕ → ℝ}
    (hmesh : ∀ k (j : Fin (N k)), (grid k j.succ : ℝ) - grid k j.castSucc ≤ δ k)
    (hδ : Filter.Tendsto δ Filter.atTop (𝓝 0)) :
    MeasureTheory.TendstoInMeasure (ProbabilityTheory.piGluedWienerMeasure (Fin m))
      (fun k w ↦ stratonovichIteratedSum
        (timeWienerProcess (canonicalWienerProcess m) w) (grid k) ![i.succ, i.succ])
      Filter.atTop
      (fun w ↦ ProbabilityTheory.piGluedWienerProcess (Fin m) i T w ^ 2 / 2) := by
  have hB : ProbabilityTheory.IsPreBrownianReal
      (ProbabilityTheory.piGluedWienerProcess (Fin m) i)
      (ProbabilityTheory.piGluedWienerMeasure (Fin m)) :=
    (ProbabilityTheory.isIndepPreBrownian_piGluedWienerProcess (Fin m)).coord i
  have hlim := hB.tendstoInMeasure_stratonovichSum_self hgrid_mono hgrid_zero hgrid_last hmesh hδ
  refine hlim.congr_left fun k ↦ .of_forall fun w ↦ ?_
  dsimp only
  have hdiag : ![i.succ, i.succ] = fun _ : Fin 2 ↦ i.succ := by
    ext j; fin_cases j <;> rfl
  rw [hdiag, stratonovichIteratedSum_timeWiener_two_succ_succ _ _ (hgrid_zero k) (hgrid_last k),
    wienerIncrement_apply, PiLp.sub_apply, canonicalWienerProcess_coe, canonicalWienerProcess_coe,
    ProbabilityTheory.piGluedWienerProcess_apply, ProbabilityTheory.piGluedWienerProcess_apply,
    ProbabilityTheory.gluedWienerProcess_zero, sub_zero,
    ProbabilityTheory.stratonovichSum_self, hgrid_last k, hgrid_zero k,
    ProbabilityTheory.piGluedWienerProcess_apply, ProbabilityTheory.piGluedWienerProcess_apply,
    ProbabilityTheory.gluedWienerProcess_zero]
  ring

/-- Along any vanishing-mesh monotone partition sequence `grid` of `[0, T]`, the mixed
time-Wiener Stratonovich iterated sum `J_{0, i}` converges in `piGluedWienerMeasure`-probability
to `T * W^i(T) - ∫_0^T W^i(s) ds`. -/
theorem tendstoInMeasure_stratonovichIteratedSum_zero_succ (m : ℕ) (i : Fin m) {T : ℝ≥0}
    {N : ℕ → ℕ} {grid : ∀ k : ℕ, Fin (N k + 1) → ℝ≥0}
    (hgrid_mono : ∀ k, Monotone (grid k)) (hgrid_zero : ∀ k, grid k 0 = 0)
    (hgrid_last : ∀ k, grid k (Fin.last (N k)) = T) {δ : ℕ → ℝ}
    (hmesh : ∀ k (j : Fin (N k)), (grid k j.succ : ℝ) - grid k j.castSucc ≤ δ k)
    (hδ : Filter.Tendsto δ Filter.atTop (𝓝 0)) :
    MeasureTheory.TendstoInMeasure (ProbabilityTheory.piGluedWienerMeasure (Fin m))
      (fun k w ↦ stratonovichIteratedSum
        (timeWienerProcess (canonicalWienerProcess m) w) (grid k) ![0, i.succ])
      Filter.atTop
      (fun w ↦ (T : ℝ) * ProbabilityTheory.piGluedWienerProcess (Fin m) i T w -
        ProbabilityTheory.integratedBrownian
          (ProbabilityTheory.piGluedWienerProcess (Fin m) i) T w) := by
  have hB : ProbabilityTheory.IsBrownianReal
      (ProbabilityTheory.piGluedWienerProcess (Fin m) i)
      (ProbabilityTheory.piGluedWienerMeasure (Fin m)) :=
    (ProbabilityTheory.isIndepBrownian_piGluedWienerProcess (Fin m)).coord_isBrownianReal i
  have hlim := hB.tendstoInMeasure_thetaItoSum_id (1 / 2) hgrid_mono hgrid_zero hgrid_last hmesh hδ
  refine hlim.congr_left fun k ↦ .of_forall fun w ↦ ?_
  dsimp only
  rw [stratonovichIteratedSum_two_eq, stratonovichSum_sub_const_right]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 : timeWienerProcess (canonicalWienerProcess m) w (grid k 0) 0 = 0 := by
    simp [hgrid_zero k]
  simp_rw [h0, sub_zero]
  rw [← ProbabilityTheory.stratonovichSum_def, ProbabilityTheory.stratonovichSum_eq_midpoint,
    ProbabilityTheory.stratonovichSum_eq_midpoint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [timeWienerProcess, canonicalWienerProcess_apply]

/-- Along any vanishing-mesh monotone partition sequence `grid` of `[0, T]`, the mixed
Wiener-time Stratonovich iterated sum `J_{i, 0}` converges in `piGluedWienerMeasure`-probability
to `∫_0^T W^i(s) ds` (`ProbabilityTheory.integratedBrownian`). -/
theorem tendstoInMeasure_stratonovichIteratedSum_succ_zero (m : ℕ) (i : Fin m) {T : ℝ≥0}
    {N : ℕ → ℕ} {grid : ∀ k : ℕ, Fin (N k + 1) → ℝ≥0}
    (hgrid_mono : ∀ k, Monotone (grid k)) (hgrid_zero : ∀ k, grid k 0 = 0)
    (hgrid_last : ∀ k, grid k (Fin.last (N k)) = T) {δ : ℕ → ℝ}
    (hmesh : ∀ k (j : Fin (N k)), (grid k j.succ : ℝ) - grid k j.castSucc ≤ δ k)
    (hδ : Filter.Tendsto δ Filter.atTop (𝓝 0)) :
    MeasureTheory.TendstoInMeasure (ProbabilityTheory.piGluedWienerMeasure (Fin m))
      (fun k w ↦ stratonovichIteratedSum
        (timeWienerProcess (canonicalWienerProcess m) w) (grid k) ![i.succ, 0])
      Filter.atTop
      (fun w ↦ ProbabilityTheory.integratedBrownian
        (ProbabilityTheory.piGluedWienerProcess (Fin m) i) T w) := by
  have h0i := tendstoInMeasure_stratonovichIteratedSum_zero_succ m i
    hgrid_mono hgrid_zero hgrid_last hmesh hδ
  rw [MeasureTheory.tendstoInMeasure_iff_dist] at h0i ⊢
  intro ε hε
  refine (h0i ε hε).congr fun k ↦ ?_
  congr 2
  ext w
  have hswap := stratonovichIteratedSum_two_swap_add
    (timeWienerProcess (canonicalWienerProcess m) w) (grid k) 0 i.succ
  rw [hgrid_zero k, hgrid_last k] at hswap
  simp only [timeWienerProcess_zero, timeWienerProcess_succ, NNReal.coe_zero,
    canonicalWienerProcess_zero, PiLp.zero_apply, canonicalWienerProcess_coe, sub_zero] at hswap
  simp only [Real.dist_eq]
  have hdiff : stratonovichIteratedSum (timeWienerProcess (canonicalWienerProcess m) w)
      (grid k) ![0, i.succ] -
        ((T : ℝ) * ProbabilityTheory.piGluedWienerProcess (Fin m) i T w -
          ProbabilityTheory.integratedBrownian
            (ProbabilityTheory.piGluedWienerProcess (Fin m) i) T w) =
      -(stratonovichIteratedSum (timeWienerProcess (canonicalWienerProcess m) w)
        (grid k) ![i.succ, 0] -
          ProbabilityTheory.integratedBrownian
            (ProbabilityTheory.piGluedWienerProcess (Fin m) i) T w) := by
    linarith
  rw [hdiff, abs_neg]

end StratonovichIterated

end Papers.arxiv_2608_19688
end
