module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Park Junhu, Youngsoo Ha, Myungjoo Kang,
   "Drift-Free Conservative Dynamics from Quantized Interaction Rules", arXiv:2604.26383,
   https://arxiv.org/abs/2604.26383. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovGrid
public import PaperLib.Analysis.PDE.ScalarLaxOleinik.KruzkovBridge
public import Papers.arxiv_2604_26383.FixedMeshLimit

import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovCompactness
import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovExistence
import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovScheme
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Lax–Friedrichs 1D Flux-Splitting Bridge and Arbitrary-Mesh Kružkov Convergence

Formalizes the scalar 1D Lax–Friedrichs flux splitting (`lfSplitPlus`, `lfSplitMinus`), the
vector-valued embedding `flux1D`, the exact algebraic and space-time bridge from `unquantizedStep` /
`unquantizedCellApprox` to `MeasureTheory.lfStep` / `MeasureTheory.lfApprox`, and full
`L¹([0, T] × B̄(0, R))` convergence along arbitrary mesh refinement sequences `h_m → 0⁺` to the
unique 1D Kružkov entropy solution (Section II of Park, Ha, and Kang,
*Drift-Free Conservative Dynamics from Quantized Interaction Rules*, `arXiv:2604.26383`) under
standard Lean axioms.

## Main declarations

- Global Lax–Friedrichs splitting & 1D bridge: `lfSplitPlus`, `lfSplitMinus`, `lfSplitPlus_def`,
  `lfSplitMinus_def`, `lfSplitPlus_apply`, `lfSplitMinus_apply`, `lfSplitPlus_add_lfSplitMinus`,
  `flux1D`, `flux1D_def`, `flux1D_apply`, `flux1D_eq_euclid1Equiv`, `monotoneOn_lfSplitPlus`,
  `antitoneOn_lfSplitMinus`, `unquantizedStep_lfSplit_eq_lfStep`,
  `iterate_unquantizedStep_lfSplit_eq_lfIter`, `unquantizedCellApprox_lfSplit_eq_lfApprox`.
- Kružkov existence & arbitrary-sequence `L¹` convergence:
  `exists_kruzkovEntropySolution1D_of_lipschitz_compactSupport`, `tendsto_l1_lfApprox_kruzkov`.

## Source correspondence

- Section II (`\label{eq:split-transfer}`, lines 84–98): `lfSplitPlus`, `lfSplitMinus`,
  `lfSplitPlus_add_lfSplitMinus`, `monotoneOn_lfSplitPlus`, `antitoneOn_lfSplitMinus`,
  `unquantizedStep_lfSplit_eq_lfStep`, `unquantizedCellApprox_lfSplit_eq_lfApprox`.
- Section II (`\label{quantization_error}`, lines 107–115):
  `exists_kruzkovEntropySolution1D_of_lipschitz_compactSupport`, `tendsto_l1_lfApprox_kruzkov`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ContDiff ENNReal

namespace Papers.arxiv_2604_26383

open MeasureTheory NumericalAnalysis.FiniteVolume TauCeti.PDE

section LaxFriedrichsBridge

/-- Global Lax–Friedrichs positive split flux `f⁺(s) = f(s) / 2 + M * s`. -/
noncomputable def lfSplitPlus (f : ℝ → ℝ) (M s : ℝ) : ℝ :=
  f s / 2 + M * s

/-- Global Lax–Friedrichs negative split flux `f⁻(s) = f(s) / 2 - M * s`. -/
noncomputable def lfSplitMinus (f : ℝ → ℝ) (M s : ℝ) : ℝ :=
  f s / 2 - M * s

theorem lfSplitPlus_def (f : ℝ → ℝ) (M s : ℝ) : lfSplitPlus f M s = f s / 2 + M * s := rfl

theorem lfSplitMinus_def (f : ℝ → ℝ) (M s : ℝ) : lfSplitMinus f M s = f s / 2 - M * s := rfl

@[simp, grind =]
theorem lfSplitPlus_apply (f : ℝ → ℝ) (M s : ℝ) : lfSplitPlus f M s = f s / 2 + M * s := rfl

@[simp, grind =]
theorem lfSplitMinus_apply (f : ℝ → ℝ) (M s : ℝ) : lfSplitMinus f M s = f s / 2 - M * s := rfl

/-- Exact flux-splitting consistency: `lfSplitPlus f M s + lfSplitMinus f M s = f s`. -/
theorem lfSplitPlus_add_lfSplitMinus (f : ℝ → ℝ) (M s : ℝ) :
    lfSplitPlus f M s + lfSplitMinus f M s = f s := by
  rw [lfSplitPlus_apply, lfSplitMinus_apply]; ring

/-- Embedding of a scalar 1D flux `f : ℝ → ℝ` into `ℝ → EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def flux1D (f : ℝ → ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ f s

theorem flux1D_def (f : ℝ → ℝ) (s : ℝ) : flux1D f s = WithLp.toLp 2 fun _ ↦ f s := rfl

@[simp, grind =]
theorem flux1D_apply (f : ℝ → ℝ) (s : ℝ) (i : Fin 1) : flux1D f s i = f s := rfl

/-- `flux1D f` coincides pointwise with `euclid1Equiv ∘ f`. -/
@[simp, grind =]
theorem flux1D_eq_euclid1Equiv (f : ℝ → ℝ) : flux1D f = euclid1Equiv ∘ f := by
  ext s i; fin_cases i; simp

/-- Monotonicity of `lfSplitPlus f M` on `[-B', B']` at `M = lfMaxSpeed (flux1D f) B'`. -/
theorem monotoneOn_lfSplitPlus {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (B' : ℝ) :
    MonotoneOn (lfSplitPlus f (lfMaxSpeed (flux1D f) B')) (Set.Icc (-B') B') := by
  set M := lfMaxSpeed (flux1D f) B'
  have hM : 0 < M := lfMaxSpeed_pos (flux1D f) B'
  have hFlux : ContDiff ℝ 1 (flux1D f) := by
    rw [flux1D_eq_euclid1Equiv]; exact euclid1Equiv.contDiff.comp hf
  intro a ha b hb hab
  have hmono := lfMinus_mono hFlux ha hb hab 0
  have heq : ∀ s, lfSplitPlus f M s = M * lfMinus (flux1D f) M 0 s := fun s ↦ by
    change f s / 2 + M * s = M * (s + (WithLp.toLp 2 fun _ ↦ f s) 0 / (2 * M))
    dsimp only; field_simp [hM.ne']; ring
  rw [heq a, heq b]
  exact mul_le_mul_of_nonneg_left hmono hM.le

/-- Antitonicity of `lfSplitMinus f M` on `[-B', B']` at `M = lfMaxSpeed (flux1D f) B'`. -/
theorem antitoneOn_lfSplitMinus {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (B' : ℝ) :
    AntitoneOn (lfSplitMinus f (lfMaxSpeed (flux1D f) B')) (Set.Icc (-B') B') := by
  set M := lfMaxSpeed (flux1D f) B'
  have hM : 0 < M := lfMaxSpeed_pos (flux1D f) B'
  have hFlux : ContDiff ℝ 1 (flux1D f) := by
    rw [flux1D_eq_euclid1Equiv]; exact euclid1Equiv.contDiff.comp hf
  intro a ha b hb hab
  have hmono := lfPlus_mono hFlux ha hb hab 0
  have heq : ∀ s, lfSplitMinus f M s = -(M * lfPlus (flux1D f) M 0 s) := fun s ↦ by
    change f s / 2 - M * s = -(M * (s - (WithLp.toLp 2 fun _ ↦ f s) 0 / (2 * M)))
    dsimp only; field_simp [hM.ne']; ring
  rw [heq a, heq b]
  exact neg_le_neg (mul_le_mul_of_nonneg_left hmono hM.le)

/-- Exact single-step bridge between `unquantizedStep` with Lax–Friedrichs splitting and the
`1`-dimensional multidimensional scheme `MeasureTheory.lfStep (flux1D f) M`. -/
theorem unquantizedStep_lfSplit_eq_lfStep (f : ℝ → ℝ) {h M : ℝ} (hh : h ≠ 0) (hM : M ≠ 0)
    (U : ℤ → ℝ) (i : ℤ) :
    unquantizedStep (h / (2 * M)) h (lfSplitPlus f M) (lfSplitMinus f M) U i =
      lfStep (flux1D f) M (fun j : Fin 1 → ℤ ↦ U (j 0)) (fun _ ↦ i) := by
  have hdiv : (h / (2 * M)) / h = 1 / (2 * M) := by field_simp [hh, hM]
  have hadd : ((fun _ : Fin 1 ↦ i) + (Pi.single 0 1 : Fin 1 → ℤ)) 0 = i + 1 := by simp
  have hsub : ((fun _ : Fin 1 ↦ i) - (Pi.single 0 1 : Fin 1 → ℤ)) 0 = i - 1 := by simp
  rw [unquantizedStep_apply, unquantizedSplitTransfer_apply, unquantizedSplitTransfer_apply,
    sub_add_cancel, hdiv, lfSplitPlus_apply, lfSplitPlus_apply, lfSplitMinus_apply,
    lfSplitMinus_apply]
  change _ = (1 / (2 * ((1 : ℕ) : ℝ))) * ∑ k : Fin 1,
    ((U (((fun _ : Fin 1 ↦ i) + (Pi.single k 1 : Fin 1 → ℤ)) 0) -
        flux1D f (U (((fun _ : Fin 1 ↦ i) + (Pi.single k 1 : Fin 1 → ℤ)) 0)) k / (2 * M)) +
      (U (((fun _ : Fin 1 ↦ i) - (Pi.single k 1 : Fin 1 → ℤ)) 0) +
        flux1D f (U (((fun _ : Fin 1 ↦ i) - (Pi.single k 1 : Fin 1 → ℤ)) 0)) k / (2 * M)))
  rw [Fin.sum_univ_one, hadd, hsub, flux1D_apply, flux1D_apply]
  norm_num; field_simp [hM]; ring

/-- Exact `n`-step iterate bridge between `unquantizedStep` and
`MeasureTheory.lfStep (flux1D f) M`. -/
theorem iterate_unquantizedStep_lfSplit_eq_lfIter (f : ℝ → ℝ) {h M : ℝ} (hh : h ≠ 0) (hM : M ≠ 0)
    (n : ℕ) (U : ℤ → ℝ) (i : ℤ) :
    (unquantizedStep (h / (2 * M)) h (lfSplitPlus f M) (lfSplitMinus f M))^[n] U i =
      (lfStep (flux1D f) M)^[n] (fun j : Fin 1 → ℤ ↦ U (j 0)) (fun _ ↦ i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      unquantizedStep_lfSplit_eq_lfStep f hh hM]
    congr 1; ext j
    have hj : j = fun _ : Fin 1 ↦ j 0 := by ext k; fin_cases k; rfl
    rw [hj]; exact ih (j 0)

/-- Exact space-time bridge between `unquantizedCellApprox` and `MeasureTheory.lfApprox`. -/
theorem unquantizedCellApprox_lfSplit_eq_lfApprox (f u₀ : ℝ → ℝ) {h M : ℝ} (hh : h ≠ 0)
    (hM : 0 < M) (t r : ℝ) :
    unquantizedCellApprox (h / (2 * M)) h (lfSplitPlus f M) (lfSplitMinus f M) u₀ t r =
      lfApprox (flux1D f) M (u₀ ∘ euclid1Equiv.symm) h t (euclid1Equiv r) := by
  have hlam : lfLam 1 M * h = h / (2 * M) := by
    change (1 / (2 * ((1 : ℕ) : ℝ) * M)) * h = h / (2 * M); norm_num; ring
  have hgrid : ∀ j : Fin 1 → ℤ, u₀ (euclid1Equiv.symm (gridPt h j)) = u₀ ((j 0 : ℝ) * h) :=
    fun j ↦ by
      have hg : gridPt h j = euclid1Equiv ((j 0 : ℝ) * h) := by
        ext k; fin_cases k; simp [gridPt_apply]
      rw [hg, euclid1Equiv.symm_apply_apply]
  have hidx : gridIndex h (euclid1Equiv r) = fun _ : Fin 1 ↦ ⌊r / h⌋ := by
    ext k; fin_cases k; simp
  change _ = (lfStep (flux1D f) M)^[⌊t / (lfLam 1 M * h)⌋₊]
    (fun j ↦ (u₀ ∘ euclid1Equiv.symm) (gridPt h j)) (gridIndex h (euclid1Equiv r))
  rw [unquantizedCellApprox_apply, hlam, hidx,
    iterate_unquantizedStep_lfSplit_eq_lfIter f hh hM.ne']
  simp_rw [Function.comp_apply, hgrid]

/-- Existence of a global 1D Kružkov entropy solution for any `C¹` flux `f` and compactly
supported Lipschitz initial datum `u₀` bounded by `B`. -/
theorem exists_kruzkovEntropySolution1D_of_lipschitz_compactSupport {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) {B : ℝ} {u₀ : ℝ → ℝ} {L : NNReal}
    (hLip : LipschitzWith L u₀) (hcs : HasCompactSupport u₀) (hu₀_b : ∀ x, |u₀ x| ≤ B) :
    ∃ u : ℝ → ℝ → ℝ, IsKruzkovEntropySolution1D f u₀ u := by
  have hB : 0 ≤ B := (abs_nonneg (u₀ 0)).trans (hu₀_b 0)
  have hFlux : ContDiff ℝ 1 (euclid1Equiv ∘ f) := euclid1Equiv.contDiff.comp hf
  have hLip' : LipschitzWith L (u₀ ∘ euclid1Equiv.symm) :=
    (hLip.comp euclid1Equiv.symm.lipschitzWith).weaken (by simp)
  have hcs' : HasCompactSupport (u₀ ∘ euclid1Equiv.symm) :=
    hcs.comp_homeomorph euclid1Equiv.symm.toHomeomorph
  obtain ⟨w, hw, _⟩ := kruzkov_exists_of_lipschitz_compactSupport (d := 1) le_rfl hFlux hB
    hLip' hcs' (fun x ↦ hu₀_b (euclid1Equiv.symm x))
  refine ⟨fun t x ↦ w t (euclid1Equiv x), isKruzkovEntropySolution1D_iff_euclid1.mpr ?_⟩
  have hcomp : (fun t x ↦ w t (euclid1Equiv (euclid1Equiv.symm x))) = w := by
    ext t x; rw [euclid1Equiv.apply_symm_apply]
  simpa only [Function.comp_def, hcomp] using hw

private lemma integrableOn_abs_sub_bdd {B' : ℝ} {S : Set (EuclideanSpace ℝ (Fin 1))}
    (hS : volume S < (∞ : ℝ≥0∞)) {f₁ f₂ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (mf₁ : Measurable f₁) (mf₂ : Measurable f₂)
    (bf₁ : ∀ x, |f₁ x| ≤ B') (bf₂ : ∀ x, |f₂ x| ≤ B') :
    IntegrableOn (fun x ↦ |f₁ x - f₂ x|) S volume :=
  Integrable.mono' (integrableOn_const (C := 2 * B') hS.ne)
    (continuous_abs.measurable.comp (mf₁.sub mf₂)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (by linarith [bf₁ x, bf₂ x]))

private lemma tendsto_zpow_two_neg_zero :
    Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) Filter.atTop (nhds 0) := by
  have heq : (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) = fun m : ℕ ↦ ((1 : ℝ) / 2) ^ m :=
    funext fun m ↦ by simp [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [heq]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)

private lemma integrable_lfApprox_of_supp (F : ℝ → EuclideanSpace ℝ (Fin 1)) (M : ℝ)
    {u₀' : EuclideanSpace ℝ (Fin 1) → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hsupp' : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R, u₀' x = 0)
    {h : ℝ} (hh_pos : 0 < h) (t : ℝ) :
    Integrable (lfApprox F M u₀' h t) volume := by
  have hU₀_0 : ∀ k ∉ gridBox (⌈R / h⌉₊ + 1), u₀' (gridPt h k) = 0 := fun k hk ↦
    hsupp' _ (gridPt_notMem_closedBall hh_pos (by simpa [max_eq_left hR] using hk))
  exact (integral_comp_gridIndex hh_pos
    (lfIter_eq_zero_outside le_rfl F M hU₀_0 ⌊t / (lfLam 1 M * h)⌋₊)).1

private lemma exists_lfApprox_subseq_l1_limit {F : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hF : ContDiff ℝ 1 F) {B' : ℝ} (hB' : 0 ≤ B') {u₀' : EuclideanSpace ℝ (Fin 1) → ℝ}
    {L : NNReal} (hLip' : LipschitzWith L u₀') {R : ℝ} (hR : 0 ≤ R)
    (hsupp' : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R, u₀' x = 0)
    (hu₀'_b : ∀ x, |u₀' x| ≤ B') {hseq : ℕ → ℝ} (hh_pos : ∀ n, 0 < hseq n)
    (hh_le1 : ∀ n, hseq n ≤ 1) (hh_lim : Filter.Tendsto hseq Filter.atTop (nhds 0)) :
    let M := lfMaxSpeed F B'
    ∃ diag : ℕ → ℕ, StrictMono diag ∧
      ∃ u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ,
        Measurable (Function.uncurry u) ∧
          (∀ p : ℝ × EuclideanSpace ℝ (Fin 1), |u p.1 p.2| ≤ B') ∧
          (∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (m + 1 : ℝ),
            ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (m + 1 : ℝ),
              |lfApprox F M u₀' (hseq (diag m)) t x - u t x| ≤
                2 * 1 * (2 : ℝ) ^ (-(m : ℤ))) := by
  intro M
  have hM : 0 < M := lfMaxSpeed_pos F B'
  let useq : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun n ↦ lfApprox F M u₀' (hseq n)
  let C_t : ℝ := 3 * (1 : ℝ) * M * (2 * R + 8) ^ 1 * (L : ℝ)
  let C₂ : ℝ := C_t * max 1 (lfLam 1 M)
  have hu_time : ∀ n t s, 0 ≤ t → 0 ≤ s →
      ∫ x, |useq n t x - useq n s x| ≤ C₂ * (|t - s| + hseq n) := fun n t s ht hs ↦ by
    have h1 : ∫ x, |useq n t x - useq n s x| ≤ C_t * (|t - s| + lfLam 1 M * hseq n) := by
      simpa [C_t, useq] using lfApprox_time_diff_le le_rfl hF hB' hLip' hR hsupp' hu₀'_b
        (hh_pos n) (hh_le1 n) ht hs
    have h2 : |t - s| + lfLam 1 M * hseq n ≤ max 1 (lfLam 1 M) * (|t - s| + hseq n) := by
      have ha := le_mul_of_one_le_left (abs_nonneg (t - s)) (le_max_left 1 (lfLam 1 M))
      have hb := mul_le_mul_of_nonneg_right (le_max_right 1 (lfLam 1 M)) (hh_pos n).le
      linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq
      (by dsimp only [C₂]; ring))
  obtain ⟨diag, hdiag_mono, hdiag_cauchy⟩ := exists_diag_subseq_l1_cauchy (by positivity)
    (by positivity) hh_pos hh_lim (fun n t ↦ lfApprox_measurable_slice F M u₀' (hseq n) t)
    (fun n t x ↦ lfApprox_abs_le le_rfl hF hB' hu₀'_b (hseq n) t x)
    (fun n t ↦ integrable_lfApprox_of_supp F M hR hsupp' (hh_pos n) t)
    (fun n t y ↦ lfApprox_spatial_shift_le le_rfl hF hB' hLip' hR hsupp' hu₀'_b
      (hh_pos n) (hh_le1 n) t y)
    hu_time
  let w : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun m ↦ lfApprox F M u₀' (hseq (diag m))
  let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := seqLimsup B' w
  have hw_meas : ∀ m, Measurable (Function.uncurry (w m)) := fun m ↦
    lfApprox_measurable F M u₀' (hseq (diag m))
  have hw_bdd : ∀ m t x, 0 ≤ t → |w m t x| ≤ B' := fun m t x _ ↦
    lfApprox_abs_le le_rfl hF hB' hu₀'_b (hseq (diag m)) t x
  obtain ⟨hu_meas, hu_bdd, _, hl1⟩ :=
    seqLimsup_l1_limit hB' zero_le_one hw_meas hw_bdd (by simpa [w] using hdiag_cauchy)
  have hu_bdd_all : ∀ p : ℝ × EuclideanSpace ℝ (Fin 1), |u p.1 p.2| ≤ B' := fun p ↦ by
    by_cases hp : 0 ≤ p.1
    · exact hu_bdd p.1 hp p.2
    · dsimp only [u]; rw [seqLimsup_of_neg B' w (lt_of_not_ge hp) p.2, abs_zero]; exact hB'
  exact ⟨diag, hdiag_mono, u, hu_meas, hu_bdd_all, hl1⟩

private lemma lfApprox_limit_zero_ae {F : ℝ → EuclideanSpace ℝ (Fin 1)} (hF : ContDiff ℝ 1 F)
    {B' : ℝ} (hB' : 0 ≤ B') {u₀' : EuclideanSpace ℝ (Fin 1) → ℝ} {L : NNReal}
    (hLip' : LipschitzWith L u₀') {R : ℝ} (hR : 0 ≤ R)
    (hsupp' : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R, u₀' x = 0)
    (hu₀'_b : ∀ x, |u₀' x| ≤ B') {hsub : ℕ → ℝ} (hhsub_pos : ∀ m, 0 < hsub m)
    (hhsub_le1 : ∀ m, hsub m ≤ 1) (hhsub_lim : Filter.Tendsto hsub Filter.atTop (nhds 0))
    {u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∀ t ≥ 0, ∀ x, |u t x| ≤ B')
    (hl1 : ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (m + 1 : ℝ),
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (m + 1 : ℝ),
        |lfApprox F (lfMaxSpeed F B') u₀' (hsub m) t x - u t x| ≤
          2 * 1 * (2 : ℝ) ^ (-(m : ℤ))) :
    u 0 =ᵐ[volume] u₀' := by
  let M := lfMaxSpeed F B'
  let w : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun m ↦ lfApprox F M u₀' (hsub m)
  have hw_bdd0 : ∀ m x, |w m 0 x| ≤ B' := fun m x ↦
    lfApprox_abs_le le_rfl hF hB' hu₀'_b (hsub m) 0 x
  have hu_meas0 : Measurable (u 0) := hu_meas.comp (measurable_const.prodMk measurable_id)
  have hball : ∀ K : ℕ, ∀ᵐ x ∂volume,
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (K + 1 : ℝ) → u 0 x = u₀' x := by
    intro K
    let S : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (K + 1 : ℝ)
    have hS_lt : volume S < (∞ : ℝ≥0∞) :=
      (ProperSpace.isCompact_closedBall (0 : _) (K + 1 : ℝ)).measure_lt_top
    have hint_u := integrableOn_abs_sub_bdd hS_lt hu_meas0 hLip'.continuous.measurable
      (hu_bdd 0 le_rfl) hu₀'_b
    have hle : ∀ m ≥ K, ∫ x in S, |u 0 x - u₀' x| ≤
        2 * (2 : ℝ) ^ (-(m : ℤ)) + ((2 * R + 6) ^ 1 * (L : ℝ) * Real.sqrt 1) * hsub m :=
      fun m hm ↦ by
        have hm_cast : (K : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        have hsub_S : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (m + 1 : ℝ) :=
          Metric.closedBall_subset_closedBall (by linarith)
        have h1 : IntegrableOn (fun x ↦ |u 0 x - w m 0 x|) S volume :=
          integrableOn_abs_sub_bdd hS_lt hu_meas0
            (lfApprox_measurable_slice F M u₀' (hsub m) 0) (hu_bdd 0 le_rfl) (hw_bdd0 m)
        have h2 : IntegrableOn (fun x ↦ |w m 0 x - u₀' x|) S volume :=
          integrableOn_abs_sub_bdd hS_lt (lfApprox_measurable_slice F M u₀' (hsub m) 0)
            hLip'.continuous.measurable (hw_bdd0 m) hu₀'_b
        have htri : ∫ x in S, |u 0 x - u₀' x| ≤
            (∫ x in S, |u 0 x - w m 0 x|) + ∫ x in S, |w m 0 x - u₀' x| := by
          rw [← integral_add h1 h2]
          exact setIntegral_mono hint_u (h1.add h2) fun x ↦ abs_sub_le (u 0 x) (w m 0 x) (u₀' x)
        have hp1 : ∫ x in S, |u 0 x - w m 0 x| ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
          have hbig : IntegrableOn (fun x ↦ |w m 0 x - u 0 x|)
              (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (m + 1 : ℝ)) volume :=
            integrableOn_abs_sub_bdd
              (ProperSpace.isCompact_closedBall (0 : _) (m + 1 : ℝ)).measure_lt_top
              (lfApprox_measurable_slice F M u₀' (hsub m) 0) hu_meas0
              (hw_bdd0 m) (hu_bdd 0 le_rfl)
          simp_rw [abs_sub_comm (u 0 _)]
          simpa only [mul_one] using (setIntegral_mono_set hbig
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Filter.Eventually.of_forall hsub_S)).trans (hl1 m 0 ⟨le_rfl, by positivity⟩)
        have hp2 : ∫ x in S, |w m 0 x - u₀' x| ≤
            ((2 * R + 6) ^ 1 * (L : ℝ) * Real.sqrt 1) * hsub m := by
          have h0l1 : ∫ x, |w m 0 x - u₀' x| ≤
              ((2 * R + 6) ^ 1 * (L : ℝ) * Real.sqrt 1) * hsub m := by
            simpa [w] using lfApprox_zero_l1_le (F := F) M hLip' hR hsupp' (hhsub_pos m)
              (hhsub_le1 m)
          have hint_all : Integrable (fun x ↦ |w m 0 x - u₀' x|) volume :=
            ((integrable_lfApprox_of_supp F M hR hsupp' (hhsub_pos m) 0).sub
              (hLip'.continuous.integrable_of_hasCompactSupport
                (HasCompactSupport.of_support_subset_isCompact
                  (ProperSpace.isCompact_closedBall (0 : _) R) fun x hx ↦
                    Classical.byContradiction fun hn ↦ hx (hsupp' x hn)))).abs
          exact (setIntegral_le_integral hint_all
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)).trans h0l1
        linarith
    have hlim : Filter.Tendsto (fun m : ℕ ↦ 2 * (2 : ℝ) ^ (-(m : ℤ)) +
        ((2 * R + 6) ^ 1 * (L : ℝ) * Real.sqrt 1) * hsub m) Filter.atTop (nhds 0) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_zpow_two_neg_zero.const_mul 2).add (hhsub_lim.const_mul _)
    have h0 : ∫ x in S, |u 0 x - u₀' x| = 0 := le_antisymm
      (by have hge := ge_of_tendsto (hlim.sub tendsto_const_nhds)
            (Filter.eventually_atTop.mpr ⟨K, fun m hm ↦ sub_nonneg.mpr (hle m hm)⟩)
          linarith) (integral_nonneg fun _ ↦ abs_nonneg _)
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hint_u).mp h0
    filter_upwards [(ae_restrict_iff' measurableSet_closedBall).mp hae] with x hx hmem
    exact sub_eq_zero.mp (abs_eq_zero.mp (hx hmem))
  filter_upwards [ae_all_iff.mpr hball] with x hx
  refine hx ⌈‖x‖⌉₊ ?_
  rw [Metric.mem_closedBall, dist_zero_right]; linarith [Nat.le_ceil ‖x‖]

private lemma lfApprox_limit_time_tendsto {F : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hF : ContDiff ℝ 1 F) {B' : ℝ} (hB' : 0 ≤ B') {u₀' : EuclideanSpace ℝ (Fin 1) → ℝ}
    {L : NNReal} (hLip' : LipschitzWith L u₀') {R : ℝ} (hR : 0 ≤ R)
    (hsupp' : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R, u₀' x = 0)
    (hu₀'_b : ∀ x, |u₀' x| ≤ B') {hsub : ℕ → ℝ} (hhsub_pos : ∀ m, 0 < hsub m)
    (hhsub_le1 : ∀ m, hsub m ≤ 1) (hhsub_lim : Filter.Tendsto hsub Filter.atTop (nhds 0))
    {u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∀ t ≥ 0, ∀ x, |u t x| ≤ B')
    (hl1 : ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (m + 1 : ℝ),
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (m + 1 : ℝ),
        |lfApprox F (lfMaxSpeed F B') u₀' (hsub m) t x - u t x| ≤
          2 * 1 * (2 : ℝ) ^ (-(m : ℤ))) :
    ∀ K : Set (EuclideanSpace ℝ (Fin 1)), IsCompact K → ∀ t₀ ≥ 0,
      Filter.Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
        (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
  intro K hK t₀ ht₀
  let M := lfMaxSpeed F B'
  let w : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun m ↦ lfApprox F M u₀' (hsub m)
  let C_t : ℝ := 3 * (1 : ℝ) * M * (2 * R + 8) ^ 1 * (L : ℝ)
  have hu_slice_meas : ∀ t, Measurable (u t) := fun t ↦
    hu_meas.comp (measurable_const.prodMk measurable_id)
  have hw_bdd : ∀ m t x, 0 ≤ t → |w m t x| ≤ B' := fun m t x _ ↦
    lfApprox_abs_le le_rfl hF hB' hu₀'_b (hsub m) t x
  obtain ⟨R_K, hRK⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
  let K₀ : ℕ := ⌈max R_K 0⌉₊
  have hK_sub : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (K₀ + 1 : ℝ) :=
    hRK.trans (Metric.closedBall_subset_closedBall
      ((le_max_left R_K 0).trans ((Nat.le_ceil _).trans (by linarith))))
  have hlip_t : ∀ t ≥ 0, ∫ x in K, |u t x - u t₀ x| ≤ C_t * |t - t₀| := fun t ht ↦ by
    let N := max K₀ ⌈max t t₀⌉₊
    have hstep : ∀ m ≥ N, ∫ x in K, |u t x - u t₀ x| ≤
        4 * (2 : ℝ) ^ (-(m : ℤ)) + C_t * (|t - t₀| + lfLam 1 M * hsub m) := fun m hm ↦ by
      have hmK : (K₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans hm)
      have hmt : t ≤ (m + 1 : ℝ) := (le_max_left t t₀).trans ((Nat.le_ceil _).trans
        ((Nat.cast_le.mpr ((le_max_right _ _).trans hm)).trans (by linarith)))
      have hmt₀ : t₀ ≤ (m + 1 : ℝ) := (le_max_right t t₀).trans ((Nat.le_ceil _).trans
        ((Nat.cast_le.mpr ((le_max_right _ _).trans hm)).trans (by linarith)))
      have hKm : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (m + 1 : ℝ) :=
        hK_sub.trans (Metric.closedBall_subset_closedBall (by linarith))
      have hi1 : IntegrableOn (fun x ↦ |u t x - w m t x|) K volume :=
        integrableOn_abs_sub_bdd hK.measure_lt_top (hu_slice_meas t)
          (lfApprox_measurable_slice F M u₀' (hsub m) t) (hu_bdd t ht) (hw_bdd m t · ht)
      have hi2 : IntegrableOn (fun x ↦ |w m t x - w m t₀ x|) K volume :=
        integrableOn_abs_sub_bdd hK.measure_lt_top
          (lfApprox_measurable_slice F M u₀' (hsub m) t)
          (lfApprox_measurable_slice F M u₀' (hsub m) t₀) (hw_bdd m t · ht) (hw_bdd m t₀ · ht₀)
      have hi3 : IntegrableOn (fun x ↦ |w m t₀ x - u t₀ x|) K volume :=
        integrableOn_abs_sub_bdd hK.measure_lt_top
          (lfApprox_measurable_slice F M u₀' (hsub m) t₀) (hu_slice_meas t₀)
          (hw_bdd m t₀ · ht₀) (hu_bdd t₀ ht₀)
      have htri : ∫ x in K, |u t x - u t₀ x| ≤
          (∫ x in K, |u t x - w m t x|) + (∫ x in K, |w m t x - w m t₀ x|) +
            ∫ x in K, |w m t₀ x - u t₀ x| := by
        have hle_pt : ∫ x in K, |u t x - u t₀ x| ≤
            ∫ x in K, (((fun a ↦ |u t a - w m t a|) + (fun a ↦ |w m t a - w m t₀ a|)) +
              fun a ↦ |w m t₀ a - u t₀ a|) x :=
          setIntegral_mono (integrableOn_abs_sub_bdd hK.measure_lt_top
            (hu_slice_meas t) (hu_slice_meas t₀) (hu_bdd t ht) (hu_bdd t₀ ht₀))
            ((hi1.add hi2).add hi3) fun x ↦ by
              dsimp only [Pi.add_apply]
              linarith [abs_sub_le (u t x) (w m t x) (u t₀ x),
                abs_sub_le (w m t x) (w m t₀ x) (u t₀ x)]
        have h12 : ∫ x in K, ((fun a ↦ |u t a - w m t a|) +
              (fun a ↦ |w m t a - w m t₀ a|)) x =
            (∫ x in K, |u t x - w m t x|) + ∫ x in K, |w m t x - w m t₀ x| :=
          integral_add hi1 hi2
        have h123 : ∫ x in K, (((fun a ↦ |u t a - w m t a|) +
              (fun a ↦ |w m t a - w m t₀ a|)) + (fun a ↦ |w m t₀ a - u t₀ a|)) x =
            (∫ x in K, ((fun a ↦ |u t a - w m t a|) +
              (fun a ↦ |w m t a - w m t₀ a|)) x) + ∫ x in K, |w m t₀ x - u t₀ x| :=
          integral_add (hi1.add hi2) hi3
        linarith
      have hp1 : ∫ x in K, |u t x - w m t x| ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
        have hbig : IntegrableOn (fun x ↦ |w m t x - u t x|)
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (m + 1 : ℝ)) volume :=
          integrableOn_abs_sub_bdd
            (ProperSpace.isCompact_closedBall (0 : _) (m + 1 : ℝ)).measure_lt_top
            (lfApprox_measurable_slice F M u₀' (hsub m) t) (hu_slice_meas t)
            (hw_bdd m t · ht) (hu_bdd t ht)
        simp_rw [abs_sub_comm (u t _)]
        simpa only [mul_one] using (setIntegral_mono_set hbig
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Filter.Eventually.of_forall hKm)).trans (hl1 m t ⟨ht, hmt⟩)
      have hp3 : ∫ x in K, |w m t₀ x - u t₀ x| ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
        have hbig : IntegrableOn (fun x ↦ |w m t₀ x - u t₀ x|)
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (m + 1 : ℝ)) volume :=
          integrableOn_abs_sub_bdd
            (ProperSpace.isCompact_closedBall (0 : _) (m + 1 : ℝ)).measure_lt_top
            (lfApprox_measurable_slice F M u₀' (hsub m) t₀) (hu_slice_meas t₀)
            (hw_bdd m t₀ · ht₀) (hu_bdd t₀ ht₀)
        simpa only [mul_one] using (setIntegral_mono_set hbig
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Filter.Eventually.of_forall hKm)).trans (hl1 m t₀ ⟨ht₀, hmt₀⟩)
      have hp2 : ∫ x in K, |w m t x - w m t₀ x| ≤ C_t * (|t - t₀| + lfLam 1 M * hsub m) := by
        have htd : ∫ x, |w m t x - w m t₀ x| ≤ C_t * (|t - t₀| + lfLam 1 M * hsub m) := by
          simpa [C_t, w] using lfApprox_time_diff_le le_rfl hF hB' hLip' hR hsupp' hu₀'_b
            (hhsub_pos m) (hhsub_le1 m) ht ht₀
        exact (setIntegral_le_integral
          ((integrable_lfApprox_of_supp F M hR hsupp' (hhsub_pos m) t).sub
            (integrable_lfApprox_of_supp F M hR hsupp' (hhsub_pos m) t₀)).abs
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)).trans htd
      linarith
    have hlim : Filter.Tendsto (fun m : ℕ ↦ 4 * (2 : ℝ) ^ (-(m : ℤ)) +
        C_t * (|t - t₀| + lfLam 1 M * hsub m)) Filter.atTop (nhds (C_t * |t - t₀|)) := by
      simpa only [mul_zero, add_zero, zero_add] using (tendsto_zpow_two_neg_zero.const_mul 4).add
        (((tendsto_const_nhds (x := |t - t₀|)).add
          (hhsub_lim.const_mul (lfLam 1 M))).const_mul C_t)
    have hge := ge_of_tendsto (hlim.sub tendsto_const_nhds)
      (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ sub_nonneg.mpr (hstep m hm)⟩)
    linarith
  have htend0 : Filter.Tendsto (fun t ↦ ∫ x in K, |u t x - u t₀ x|)
      (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
        abs_nonneg _)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hlip_t t ht) ?_
    have hcont : Continuous (fun t : ℝ ↦ C_t * |t - t₀|) :=
      continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))
    simpa only [sub_self, abs_zero, mul_zero] using
      (hcont.continuousWithinAt (s := Set.Ici 0) (x := t₀)).tendsto
  have hof : Filter.Tendsto (fun t ↦ ENNReal.ofReal (∫ x in K, |u t x - u t₀ x|))
      (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp htend0
  refine hof.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
  have hint : IntegrableOn (fun x ↦ u t x - u t₀ x) K volume :=
    Integrable.mono' (integrableOn_const (C := 2 * B') hK.measure_lt_top.ne)
      ((hu_slice_meas t).sub (hu_slice_meas t₀)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith [hu_bdd t ht x, hu_bdd t₀ ht₀ x]))
  dsimp only
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint]
  simp only [Real.norm_eq_abs]

private lemma lfApprox_limit_cyl_tendsto {F : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hF : ContDiff ℝ 1 F) {B' : ℝ} (hB' : 0 ≤ B') {u₀' : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hu₀'_b : ∀ x, |u₀' x| ≤ B') {hsub : ℕ → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ} (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∀ t ≥ 0, ∀ x, |u t x| ≤ B')
    (hl1 : ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (m + 1 : ℝ),
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (m + 1 : ℝ),
        |lfApprox F (lfMaxSpeed F B') u₀' (hsub m) t x - u t x| ≤
          2 * 1 * (2 : ℝ) ^ (-(m : ℤ))) (K : ℕ) :
    Filter.Tendsto
      (fun m ↦ ∫ t in Set.Icc (0 : ℝ) (K + 1 : ℝ),
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (K + 1 : ℝ),
          |lfApprox F (lfMaxSpeed F B') u₀' (hsub m) t x - u t x|)
      Filter.atTop (nhds 0) := by
  let M := lfMaxSpeed F B'
  let w : ℕ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun m ↦ lfApprox F M u₀' (hsub m)
  have hu_slice_meas : ∀ t, Measurable (u t) := fun t ↦
    hu_meas.comp (measurable_const.prodMk measurable_id)
  have hw_bdd : ∀ m t x, 0 ≤ t → |w m t x| ≤ B' := fun m t x _ ↦
    lfApprox_abs_le le_rfl hF hB' hu₀'_b (hsub m) t x
  have hbound : ∀ᶠ m : ℕ in Filter.atTop,
      (∫ t in Set.Icc (0 : ℝ) (K + 1 : ℝ),
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (K + 1 : ℝ),
          |w m t x - u t x|) ≤ (K + 1 : ℝ) * (2 * 1 * (2 : ℝ) ^ (-(m : ℤ))) := by
    refine Filter.eventually_atTop.mpr ⟨K, fun m hm ↦ ?_⟩
    have hm_cast : (K : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hprod_int : Integrable (Function.uncurry fun t x ↦ |w m t x - u t x|)
        ((volume.restrict (Set.Icc (0 : ℝ) (K + 1 : ℝ))).prod
          (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (K + 1 : ℝ)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hcyl_lt : volume (Set.Icc (0 : ℝ) (K + 1 : ℝ) ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (K + 1 : ℝ)) < (∞ : ℝ≥0∞) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top (by simp)
          (ProperSpace.isCompact_closedBall (0 : _) _).measure_lt_top
      refine Integrable.mono' (integrableOn_const (C := 2 * B') hcyl_lt.ne)
        (continuous_abs.measurable.comp
          ((lfApprox_measurable F M u₀' (hsub m)).sub hu_meas)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_closedBall)] with p hp
      dsimp only [Function.uncurry]; rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (by linarith [hw_bdd m p.1 p.2 hp.1.1, hu_bdd p.1 hp.1.1 p.2])
    calc ∫ t in Set.Icc (0 : ℝ) (K + 1 : ℝ),
          ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (K + 1 : ℝ), |w m t x - u t x|
        ≤ ∫ _ in Set.Icc (0 : ℝ) (K + 1 : ℝ), 2 * 1 * (2 : ℝ) ^ (-(m : ℤ)) :=
          setIntegral_mono_on hprod_int.integral_prod_left (integrableOn_const (hs := by simp))
            measurableSet_Icc fun t ht ↦ by
              have hint_big : IntegrableOn (fun x ↦ |w m t x - u t x|)
                  (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (m + 1 : ℝ)) volume :=
                integrableOn_abs_sub_bdd
                  (ProperSpace.isCompact_closedBall (0 : _) (m + 1 : ℝ)).measure_lt_top
                  (lfApprox_measurable_slice F M u₀' (hsub m) t) (hu_slice_meas t)
                  (hw_bdd m t · ht.1) (hu_bdd t ht.1)
              exact (setIntegral_mono_set hint_big
                (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
                (Filter.Eventually.of_forall
                  (Metric.closedBall_subset_closedBall (by linarith)))).trans
                (hl1 m t ⟨ht.1, ht.2.trans (by linarith)⟩)
      _ = (K + 1 : ℝ) * (2 * 1 * (2 : ℝ) ^ (-(m : ℤ))) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (by positivity)]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hbound ?_
  simpa only [mul_zero] using (tendsto_zpow_two_neg_zero.const_mul (2 * 1)).const_mul (K + 1 : ℝ)

private lemma isKruzkovEntropySolution_of_arbitrary_step {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {B : ℝ} (hB : 0 ≤ B) {u₀ : ℝ → ℝ} {L : NNReal} (hLip : LipschitzWith L u₀)
    {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ x, R < |x| → u₀ x = 0) (hu₀_b : ∀ x, |u₀ x| ≤ B)
    {hseq : ℕ → ℝ} (hh_pos : ∀ m, 0 < hseq m) (hh_le1 : ∀ m, hseq m ≤ 1)
    (hh_lim : Filter.Tendsto hseq Filter.atTop (nhds 0)) :
    let F := flux1D f
    let u₀' := u₀ ∘ euclid1Equiv.symm
    let M := lfMaxSpeed F (B + 1)
    ∃ diag : ℕ → ℕ, StrictMono diag ∧
      ∃ u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ,
        IsKruzkovEntropySolution F u₀' u ∧
          (∀ t ≥ 0, ∀ x, |u t x| ≤ B + 1) ∧
          Measurable (Function.uncurry u) ∧
          (∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (m + 1 : ℝ),
            ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (m + 1 : ℝ),
              |lfApprox F M u₀' (hseq (diag m)) t x - u t x| ≤
                2 * 1 * (2 : ℝ) ^ (-(m : ℤ))) := by
  intro F u₀' M
  have hB1 : 0 ≤ B + 1 := by linarith
  have hF : ContDiff ℝ 1 F := by
    rw [show F = euclid1Equiv ∘ f from flux1D_eq_euclid1Equiv f]
    exact euclid1Equiv.contDiff.comp hf
  have hLip' : LipschitzWith L u₀' := (hLip.comp euclid1Equiv.symm.lipschitzWith).weaken (by simp)
  have hsupp' : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R, u₀' x = 0 := by
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hnorm : ‖x‖ = |euclid1Equiv.symm x| := by
      rw [← Real.norm_eq_abs, ← euclid1Equiv.norm_map, euclid1Equiv.apply_symm_apply]
    exact hsupp (euclid1Equiv.symm x) (hnorm ▸ hx)
  have hu₀'_b : ∀ x, |u₀' x| ≤ B + 1 := fun x ↦ (hu₀_b _).trans (by linarith)
  obtain ⟨diag, hdiag_mono, u, hu_meas, hu_bdd_all, hl1⟩ :=
    exists_lfApprox_subseq_l1_limit hF hB1 hLip' hR hsupp' hu₀'_b hh_pos hh_le1 hh_lim
  have hu_bdd : ∀ t ≥ 0, ∀ x, |u t x| ≤ B + 1 := fun t _ x ↦ hu_bdd_all (t, x)
  have hhsub_pos : ∀ m, 0 < hseq (diag m) := fun m ↦ hh_pos (diag m)
  have hhsub_le1 : ∀ m, hseq (diag m) ≤ 1 := fun m ↦ hh_le1 (diag m)
  have hhsub_lim : Filter.Tendsto (fun m ↦ hseq (diag m)) Filter.atTop (nhds 0) :=
    hh_lim.comp hdiag_mono.tendsto_atTop
  have hu_mem : MemLp (Function.uncurry u) ∞ volume :=
    memLp_top_of_bound hu_meas.aestronglyMeasurable (B + 1)
      (Filter.Eventually.of_forall fun p ↦ by
        simpa [Function.uncurry, Real.norm_eq_abs] using hu_bdd_all p)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -(B + 1)) (b := B + 1)).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  have hFu_mem : MemLp (F ∘ Function.uncurry u) ∞ volume :=
    memLp_top_of_bound (hF.continuous.measurable.comp hu_meas).aestronglyMeasurable (max M₀ 0)
      (Filter.Eventually.of_forall fun p ↦
        (hM₀ (u p.1 p.2) (abs_le.mp (hu_bdd_all p))).trans (le_max_left _ _))
  refine ⟨diag, hdiag_mono, u,
    ⟨hu_mem.mono_measure Measure.restrict_le_self,
     fun t ht ↦ (memLp_top_of_bound
       (hu_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (B + 1)
       (Filter.Eventually.of_forall fun x ↦ by
         simpa [Real.norm_eq_abs] using hu_bdd t ht x)).locallyIntegrable le_top,
     lfApprox_limit_zero_ae hF hB1 hLip' hR hsupp' hu₀'_b hhsub_pos hhsub_le1 hhsub_lim
       hu_meas hu_bdd hl1,
     lfApprox_limit_time_tendsto hF hB1 hLip' hR hsupp' hu₀'_b hhsub_pos hhsub_le1 hhsub_lim
       hu_meas hu_bdd hl1,
     (hu_mem.locallyIntegrable le_top).locallyIntegrableOn _,
     (hFu_mem.locallyIntegrable le_top).locallyIntegrableOn _, fun k φ hφ ↦
       lfApprox_limit_entropy_ineq le_rfl hF hB1 hLip' hR hsupp' hu₀'_b hhsub_pos hhsub_le1
         hhsub_lim hu_meas hu_bdd
         (lfApprox_limit_cyl_tendsto hF hB1 hu₀'_b hu_meas hu_bdd hl1) k hφ⟩,
    hu_bdd, hu_meas, hl1⟩

/-- Full `L¹([0, T] × B̄(0, R))` convergence of 1D Lax–Friedrichs approximations `lfApprox` along
any positive mesh refinement sequence `hSeq m → 0⁺` to any 1D Kružkov entropy solution `u` for a
`C¹` flux `f` and compactly supported Lipschitz initial datum `u₀` bounded by `B`, for any
`T ≥ 0` and radius `R : ℝ`. -/
theorem tendsto_l1_lfApprox_kruzkov {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {B : ℝ}
    {u₀ : ℝ → ℝ} {L : NNReal} (hLip : LipschitzWith L u₀) (hcs : HasCompactSupport u₀)
    (hu₀_b : ∀ x, |u₀ x| ≤ B) {u : ℝ → ℝ → ℝ}
    (hu : IsKruzkovEntropySolution1D f u₀ u) {hSeq : ℕ → ℝ} (hh_pos : ∀ m, 0 < hSeq m)
    (hh_lim : Filter.Tendsto hSeq Filter.atTop (nhds 0)) {T R : ℝ} (hT : 0 ≤ T) :
    let F := flux1D f
    let u₀' := u₀ ∘ euclid1Equiv.symm
    let M := lfMaxSpeed F (B + 1)
    Filter.Tendsto (fun m ↦ ∫ t in Set.Icc 0 T,
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
          |lfApprox F M u₀' (hSeq m) t x - u t (euclid1Equiv.symm x)|)
      Filter.atTop (nhds 0) := by
  intro F u₀' M
  have hB : 0 ≤ B := (abs_nonneg (u₀ 0)).trans (hu₀_b 0)
  have hF : ContDiff ℝ 1 F := by
    rw [show F = euclid1Equiv ∘ f from flux1D_eq_euclid1Equiv f]
    exact euclid1Equiv.contDiff.comp hf
  have hLip' : LipschitzWith L u₀' := (hLip.comp euclid1Equiv.symm.lipschitzWith).weaken (by simp)
  have hu' : IsKruzkovEntropySolution F u₀' (fun t x ↦ u t (euclid1Equiv.symm x)) := by
    have h1 := isKruzkovEntropySolution1D_iff_euclid1.mp hu
    rwa [show (euclid1Equiv ∘ f) = F from (flux1D_eq_euclid1Equiv f).symm] at h1
  have hu₀'_mem : MemLp u₀' ∞ volume :=
    memLp_top_of_bound hLip'.continuous.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hu₀_b (euclid1Equiv.symm x))
  obtain ⟨R₀, hR₀⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R_supp : ℝ := max R₀ 0
  have hsupp : ∀ x, R_supp < |x| → u₀ x = 0 := fun x hx ↦
    eq_zero_of_notMem_tsupport fun hm ↦ by
      have h1 := hR₀ hm; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      linarith [le_max_left R₀ 0]
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hsub_lim : Filter.Tendsto (fun k ↦ hSeq (ns k)) Filter.atTop (nhds 0) := hh_lim.comp hns
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hsub_lim.eventually (Iic_mem_nhds zero_lt_one))
  let hseq' : ℕ → ℝ := fun k ↦ hSeq (ns (k + K₀))
  have hh'_lim : Filter.Tendsto hseq' Filter.atTop (nhds 0) :=
    hsub_lim.comp (Filter.tendsto_atTop_atTop.2 fun b ↦
      ⟨b, fun k hk ↦ hk.trans (Nat.le_add_right k K₀)⟩)
  obtain ⟨diag, _, w_lim, hw_sol, hw_bdd, hw_meas, hl1⟩ :=
    isKruzkovEntropySolution_of_arbitrary_step hf hB hLip (le_max_right R₀ 0) hsupp hu₀_b
      (fun k ↦ hh_pos _) (fun k ↦ hK₀ _ (Nat.le_add_left K₀ k)) hh'_lim
  have huniq : ∀ t ≥ 0, (fun x ↦ u t (euclid1Equiv.symm x)) =ᵐ[volume] w_lim t := fun t ht ↦
    kruzkov_uniqueness_ae_proof hF hu₀'_mem hw_sol hu' ht
  refine ⟨fun k ↦ diag k + K₀, ?_⟩
  have hbound : ∀ᶠ k in Filter.atTop,
      ∫ t in Set.Icc 0 T, ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
        |lfApprox F M u₀' (hSeq (ns (diag k + K₀))) t x - u t (euclid1Equiv.symm x)| ≤
      T * (2 * (2 : ℝ) ^ (-(k : ℤ))) := by
    refine Filter.eventually_atTop.mpr ⟨max ⌈T⌉₊ ⌈R⌉₊, fun k hk ↦ ?_⟩
    have hT_le : T ≤ (k + 1 : ℝ) := by
      have := Nat.le_ceil T
      have : (⌈T⌉₊ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans hk)
      linarith
    have hR_le : R ≤ (k + 1 : ℝ) := by
      have := Nat.le_ceil R
      have : (⌈R⌉₊ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hk)
      linarith
    have hcongr_out : ∫ t in Set.Icc 0 T, ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
          |lfApprox F M u₀' (hSeq (ns (diag k + K₀))) t x - u t (euclid1Equiv.symm x)| =
        ∫ t in Set.Icc 0 T, ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
          |lfApprox F M u₀' (hseq' (diag k)) t x - w_lim t x| := by
      refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (huniq t ht.1)] with x hx; rw [hx]
    have hprod_int : Integrable (Function.uncurry fun t x ↦
          |lfApprox F M u₀' (hseq' (diag k)) t x - w_lim t x|)
        ((volume.restrict (Set.Icc 0 T)).prod
          (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hcyl_lt : volume (Set.Icc 0 T ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) < (∞ : ℝ≥0∞) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top (by simp)
          (ProperSpace.isCompact_closedBall (0 : _) R).measure_lt_top
      refine Integrable.mono' (integrableOn_const (C := 2 * (B + 1)) hcyl_lt.ne)
        (continuous_abs.measurable.comp
          ((lfApprox_measurable F M u₀' (hseq' (diag k))).sub hw_meas)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_closedBall)] with p hp
      dsimp only [Function.uncurry]; rw [Real.norm_of_nonneg (abs_nonneg _)]
      have h1 : |lfApprox F M u₀' (hseq' (diag k)) p.1 p.2| ≤ B + 1 :=
        lfApprox_abs_le le_rfl hF (by linarith : 0 ≤ B + 1)
          (fun z ↦ (hu₀_b (euclid1Equiv.symm z)).trans (by linarith)) (hseq' (diag k)) p.1 p.2
      exact (abs_sub _ _).trans (by linarith [hw_bdd p.1 hp.1.1 p.2])
    rw [hcongr_out]
    calc ∫ t in Set.Icc 0 T, ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
          |lfApprox F M u₀' (hseq' (diag k)) t x - w_lim t x|
        ≤ ∫ _ in Set.Icc 0 T, 2 * (2 : ℝ) ^ (-(k : ℤ)) :=
          setIntegral_mono_on hprod_int.integral_prod_left (integrableOn_const (hs := by simp))
            measurableSet_Icc fun t ht ↦ by
              have hbig : IntegrableOn
                  (fun x ↦ |lfApprox F M u₀' (hseq' (diag k)) t x - w_lim t x|)
                  (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (k + 1 : ℝ)) volume :=
                integrableOn_abs_sub_bdd
                  (ProperSpace.isCompact_closedBall (0 : _) (k + 1 : ℝ)).measure_lt_top
                  (lfApprox_measurable_slice F M u₀' (hseq' (diag k)) t)
                  (hw_meas.comp (measurable_const.prodMk measurable_id))
                  (fun z ↦ lfApprox_abs_le le_rfl hF (by linarith : 0 ≤ B + 1)
                    (fun y ↦ (hu₀_b (euclid1Equiv.symm y)).trans (by linarith))
                    (hseq' (diag k)) t z)
                  (hw_bdd t ht.1)
              simpa only [mul_one] using (setIntegral_mono_set hbig
                (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
                (Filter.Eventually.of_forall (Metric.closedBall_subset_closedBall hR_le))).trans
                (hl1 k t ⟨ht.1, ht.2.trans hT_le⟩)
      _ = T * (2 * (2 : ℝ) ^ (-(k : ℤ))) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal hT]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hbound ?_
  simpa only [mul_zero] using (tendsto_zpow_two_neg_zero.const_mul 2).const_mul T

end LaxFriedrichsBridge

end Papers.arxiv_2604_26383

end
