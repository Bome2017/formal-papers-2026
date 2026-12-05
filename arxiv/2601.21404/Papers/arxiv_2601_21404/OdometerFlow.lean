module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Podvigin, V. V. Ryzhikov, "The full
   diapason of convergence rates of Birkhoff averages for ergodic flows", arXiv:2601.21404,
   https://arxiv.org/abs/2601.21404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.Basic
public import PaperLib.Dynamics.Flow.SpecialSemiflow
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2601_21404.Odometer

import PaperLib.Dynamics.Flow.SuspensionMeasure.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2601_21404.MaximumRate

/-!
# Special Flow over the 2-Odometer and Maximum Convergence Rate

This module formalizes the suspension (special) flow `odometerSpecialFlow` over `dyadicOdometer`
with constant return function `1` on `M = [0, 1) × [0, 1)`, the level-`n` rectangle coordinates
`(x_n, y_n)` on `M_n = [0, 2^{-n}) × [0, 2^n)`, and **Theorem 2.1** of Podvigin
and Ryzhikov (`arXiv:2601.21404`), establishing integrability, zero spatial mean, and uniform
convergence of Birkhoff averages at the maximum rate `O(1 / t)` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_21404.odometerSpecialFlow`: suspension flow over `dyadicOdometer` with
  height `1`, measure-preserving on `([0, 1)^2, volume × volume)`.
- `Papers.arxiv_2601_21404.odometerSpecialFlow_birkhoffAverage_of_snd_le`: Section 2 maximum
  `O(1 / t)` convergence rate for zero-mean observables depending only on the vertical coordinate.
- `Papers.arxiv_2601_21404.levelRectCoord`, `Papers.arxiv_2601_21404.levelRectInv`:
  measure-preserving bijection between `M_n = [0, 2^{-n}) × [0, 2^n)` and `M = [0, 1) × [0, 1)`
  up to dyadic rationals.
- `Papers.arxiv_2601_21404.fiberL1SupNorm`,
  `Papers.arxiv_2601_21404.odometerFlow_uniform_maximum_rate`,
  `Papers.arxiv_2601_21404.odometerFlow_uniform_maximum_rate_of_eqOn`,
  `Papers.arxiv_2601_21404.odometerFlow_zeroMean_of_measurable`: **Theorem 2.1**
  and zero-mean integrability of the level series.
- `Papers.arxiv_2601_21404.odometerFlowWitness`,
  `Papers.arxiv_2601_21404.odometerFlowWitness_maximum_rate`,
  `Papers.arxiv_2601_21404.odometerFlowWitness_zeroMean`: nontrivial witness with positive
  total fiber norm and zero spatial mean.
-/

public section

namespace Papers.arxiv_2601_21404

open MeasureTheory Set
open scoped Interval

/-! ### Special Flow over the 2-Odometer on `M = [0, 1) × [0, 1)` -/

/-- The suspension (special) flow `T_t` over `dyadicOdometer` with constant return function `1` on
`M = [0, 1) × [0, 1)`. -/
@[expose] noncomputable def odometerSpecialFlow (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((dyadicOdometerPerm ^ ⌊p.2 + t⌋) p.1, Int.fract (p.2 + t))

theorem odometerSpecialFlow_def (t : ℝ) (p : ℝ × ℝ) :
    odometerSpecialFlow t p = ((dyadicOdometerPerm ^ ⌊p.2 + t⌋) p.1, Int.fract (p.2 + t)) := rfl

@[simp] theorem odometerSpecialFlow_apply (t x y : ℝ) :
    odometerSpecialFlow t (x, y) = ((dyadicOdometerPerm ^ ⌊y + t⌋) x, Int.fract (y + t)) := rfl

theorem odometerSpecialFlow_zero {p : ℝ × ℝ} (hp : p.2 ∈ Set.Ico 0 1) :
    odometerSpecialFlow 0 p = p := by
  simp only [odometerSpecialFlow, add_zero, Int.floor_eq_zero_iff.mpr hp, zpow_zero,
    Equiv.Perm.coe_one, id_eq, Int.fract_eq_self.mpr hp]

theorem odometerSpecialFlow_add (s t : ℝ) (p : ℝ × ℝ) :
    odometerSpecialFlow (s + t) p = odometerSpecialFlow t (odometerSpecialFlow s p) := by
  have hsum : Int.fract (p.2 + s) + t = (p.2 + (s + t)) - (⌊p.2 + s⌋ : ℝ) := by
    rw [Int.fract]; ring
  simp only [odometerSpecialFlow, hsum, Int.floor_sub_intCast, Int.fract_sub_intCast]
  congr 1; rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]

private lemma dyadicOdometerPerm_nat_zpow (j : ℕ) (x : ℝ) :
    (dyadicOdometerPerm ^ (j : ℤ)) x = (dyadicOdometer^[j]) x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [Nat.cast_succ, add_comm (j : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply,
      dyadicOdometerPerm_apply, ih, Function.iterate_succ']; rfl

theorem odometerSpecialFlow_eq_of_nonneg {t : ℝ} (ht : 0 ≤ t)
    {p : ℝ × ℝ} (hp : p.2 ∈ Set.Ico 0 1) :
    odometerSpecialFlow t p =
      ((dyadicOdometer^[⌊p.2 + t⌋₊]) p.1, p.2 + t - (⌊p.2 + t⌋₊ : ℝ)) := by
  have hfl : ⌊p.2 + t⌋ = (⌊p.2 + t⌋₊ : ℤ) :=
    (Int.natCast_floor_eq_floor (by linarith [hp.1])).symm
  rw [odometerSpecialFlow, hfl, dyadicOdometerPerm_nat_zpow]
  simp only [Int.fract, hfl, Int.cast_natCast]

theorem odometerSpecialFlow_eq_specialSemiflow {t : ℝ} (ht : 0 ≤ t) {p : ℝ × ℝ}
    (hp : p.2 ∈ Set.Ico 0 1) :
    odometerSpecialFlow t p =
      Dynamics.specialSemiflow dyadicOdometer (fun _ : ℝ ↦ (1 : ℝ)) t p := by
  rw [odometerSpecialFlow_eq_of_nonneg ht hp]
  have hbirk : ∀ m : ℕ, birkhoffSum dyadicOdometer (fun _ : ℝ ↦ (1 : ℝ)) m p.1 = (m : ℝ) :=
    fun m ↦ by induction m with | zero => simp | succ m ih => simp [birkhoffSum_succ]
  have hspec := Dynamics.specialSemiflow_eq_of_birkhoffSum_bounds dyadicOdometer
    (f := fun _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (x := p.1) (s := p.2) (t := t)
    (m := ⌊p.2 + t⌋₊) (by rw [hbirk]; exact Nat.floor_le (by linarith [hp.1]))
    (by rw [hbirk, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (p.2 + t))
  rw [hbirk] at hspec; exact hspec.symm

theorem odometerSpecialFlow_mapsTo (t : ℝ) :
    Set.MapsTo (odometerSpecialFlow t)
      (Set.Ico 0 1 ×ˢ Set.Ico 0 1) (Set.Ico 0 1 ×ˢ Set.Ico 0 1) := by
  rintro ⟨x, y⟩ ⟨hx, _⟩; refine ⟨?_, Int.fract_nonneg _, Int.fract_lt_one _⟩
  change (dyadicOdometerPerm ^ ⌊y + t⌋) x ∈ Set.Ico 0 1; generalize ⌊y + t⌋ = k
  induction k using Int.induction_on with
  | zero => simpa using hx
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, dyadicOdometerPerm_apply]
    exact dyadicOdometer_mapsTo ih
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, dyadicOdometerPerm_symm_apply]
    obtain ⟨z, _, hzeq⟩ := dyadicOdometer_bijective.surjOn ih
    have hz_inv : dyadicOdometerInv ((dyadicOdometerPerm ^ (-(n : ℤ))) x) = z := by
      rw [← hzeq, dyadicOdometerInv_dyadicOdometer]
    rwa [hz_inv]

/-- The full-measure invariant subset `odometerFullDomain ×ˢ [0, 1)` of `M = [0, 1) × [0, 1)`. -/
@[expose] noncomputable def odometerPhaseFullDomain : Set (ℝ × ℝ) :=
  odometerFullDomain ×ˢ Set.Ico 0 1

theorem odometerPhaseFullDomain_def :
    odometerPhaseFullDomain = odometerFullDomain ×ˢ Set.Ico 0 1 := rfl

theorem ae_mem_odometerPhaseFullDomain :
    ∀ᵐ p ∂((volume.restrict (Set.Ico 0 1)).prod (volume.restrict (Set.Ico 0 1))),
      p ∈ odometerPhaseFullDomain := by
  have h1 : ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), x ∈ odometerFullDomain := by
    rw [ae_restrict_iff' measurableSet_Ico]
    filter_upwards [compl_mem_ae_iff.mpr volume_Ico_diff_odometerFullDomain] with x hx hx_ico
    by_contra hnot; exact hx ⟨hx_ico, hnot⟩
  have h2 : ∀ᵐ y ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), y ∈ Set.Ico (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ico
  exact (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h2)

theorem odometerSpecialFlow_mem_phaseFullDomain_iff (t : ℝ) (p : ℝ × ℝ) :
    odometerSpecialFlow t p ∈ odometerPhaseFullDomain ↔ p.1 ∈ odometerFullDomain := by
  simp only [odometerPhaseFullDomain, odometerSpecialFlow, Set.mem_prod, Set.mem_Ico,
    Int.fract_nonneg, Int.fract_lt_one, and_true]; generalize ⌊p.2 + t⌋ = k
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, dyadicOdometerPerm_apply,
      dyadicOdometer_mem_odometerFullDomain_iff, ih]
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, dyadicOdometerPerm_symm_apply]
    have hiff := (dyadicOdometer_mem_odometerFullDomain_iff (x :=
      dyadicOdometerInv ((dyadicOdometerPerm ^ (-(n : ℤ))) p.1))).symm
    rw [dyadicOdometer_dyadicOdometerInv] at hiff; exact hiff.trans ih

private lemma dyadicOdometerPerm_zpow_measurable (k : ℤ) :
    Measurable (fun x : ℝ ↦ (dyadicOdometerPerm ^ k) x) := by
  induction k using Int.induction_on with
  | zero => exact measurable_id
  | succ n ih =>
    rw [show (fun x : ℝ ↦ (dyadicOdometerPerm ^ ((n : ℤ) + 1)) x) =
        (fun x : ℝ ↦ (dyadicOdometerPerm ^ (n : ℤ)) x) ∘ dyadicOdometer from funext fun x ↦ by
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, dyadicOdometerPerm_apply]; rfl]
    exact ih.comp dyadicOdometer_measurable
  | pred n ih =>
    rw [show (fun x : ℝ ↦ (dyadicOdometerPerm ^ (-(n : ℤ) - 1)) x) =
        (fun x : ℝ ↦ (dyadicOdometerPerm ^ (-(n : ℤ))) x) ∘ dyadicOdometerInv from
        funext fun x ↦ by
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        dyadicOdometerPerm_symm_apply]; rfl]
    exact ih.comp dyadicOdometerInv_measurable

theorem odometerSpecialFlow_measurable : Measurable (Function.uncurry odometerSpecialFlow) := by
  have h1 : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ q.2.2 + q.1) :=
    (measurable_snd.comp measurable_snd).add measurable_fst
  have hfloor : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ ⌊q.2.2 + q.1⌋) := h1.floor
  have hfst : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ (dyadicOdometerPerm ^ ⌊q.2.2 + q.1⌋) q.2.1) :=
    fun s hs ↦ by
      rw [show (fun q : ℝ × (ℝ × ℝ) ↦ (dyadicOdometerPerm ^ ⌊q.2.2 + q.1⌋) q.2.1) ⁻¹' s =
          ⋃ k : ℤ, ((fun q : ℝ × (ℝ × ℝ) ↦ ⌊q.2.2 + q.1⌋) ⁻¹' {k}) ∩
            ((fun q : ℝ × (ℝ × ℝ) ↦ q.2.1) ⁻¹'
              ((fun x : ℝ ↦ (dyadicOdometerPerm ^ k) x) ⁻¹' s)) from by ext q; simp]
      exact MeasurableSet.iUnion fun k ↦ (hfloor (measurableSet_singleton k)).inter
        ((measurable_fst.comp measurable_snd) (dyadicOdometerPerm_zpow_measurable k hs))
  exact hfst.prodMk (h1.sub ((measurable_of_countable Int.cast).comp hfloor))

theorem odometerSpecialFlow_measurePreserving {t : ℝ} (ht : 0 ≤ t) :
    MeasureTheory.MeasurePreserving (odometerSpecialFlow t)
      ((volume.restrict (Set.Ico 0 1)).prod (volume.restrict (Set.Ico 0 1)))
      ((volume.restrict (Set.Ico 0 1)).prod (volume.restrict (Set.Ico 0 1))) := by
  have hsp : Dynamics.specialPhaseSpace (fun _ : ℝ ↦ (1 : ℝ)) =
      (Set.univ : Set ℝ) ×ˢ Set.Ico 0 1 := by ext p; simp [Dynamics.specialPhaseSpace_def]
  have hprod : ((volume.restrict (Set.Ico 0 1)).prod (volume.restrict (Set.Ico 0 1))) =
      ((volume.restrict (Set.Ico 0 1)).prod volume).restrict
        (Dynamics.specialPhaseSpace (fun _ : ℝ ↦ (1 : ℝ))) := by
    rw [hsp, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod]
  have hmp := Dynamics.measurePreserving_specialSemiflow_restrict
    dyadicOdometer_measurePreserving (measurable_const : Measurable (fun _ : ℝ ↦ (1 : ℝ)))
    zero_lt_one (fun _ ↦ le_rfl) ht
  refine ⟨odometerSpecialFlow_measurable.comp (measurable_const.prodMk measurable_id), ?_⟩
  have hae : odometerSpecialFlow t =ᵐ[((volume.restrict (Set.Ico 0 1)).prod volume).restrict
      (Dynamics.specialPhaseSpace (fun _ : ℝ ↦ (1 : ℝ)))]
      Dynamics.specialSemiflow dyadicOdometer (fun _ : ℝ ↦ (1 : ℝ)) t := by
    rw [Filter.EventuallyEq, ae_restrict_iff' (hsp ▸ MeasurableSet.univ.prod measurableSet_Ico)]
    filter_upwards with p hp; rw [hsp] at hp; exact odometerSpecialFlow_eq_specialSemiflow ht hp.2
  rw [Measure.map_congr hae, hmp.map_eq]

/-! ### Level-`n` Rectangle Coordinates `(x_n, y_n)` on `M_n = [0, 2^{-n}) × [0, 2^n)` -/

/-- Level-`n` rectangle parametrization mapping `M_n = [0, 2^{-n}) × [0, 2^n)` to
`M = [0, 1) × [0, 1)` via `(x_n, y_n) ↦ T_{y_n}(x_n, 0)`. -/
@[expose] noncomputable def levelRectCoord (_n : ℕ) (q : ℝ × ℝ) : ℝ × ℝ :=
  odometerSpecialFlow q.2 (q.1, 0)

/-- Explicit inverse of `levelRectCoord n` on `M = [0, 1) × [0, 1)`. -/
@[expose] noncomputable def levelRectInv (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let j := bitRevNat n ⌊(2 : ℝ) ^ n * p.1⌋₊
  ((dyadicOdometerPerm ^ (-(j : ℤ))) p.1, (j : ℝ) + p.2)

/-- Full-measure subset `(odometerFullDomain ∩ [0, 2^{-n})) ×ˢ [0, 2^n)` of `M_n`. -/
@[expose] noncomputable def odometerRectFullDomain (n : ℕ) : Set (ℝ × ℝ) :=
  (odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ)))) ×ˢ Set.Ico 0 ((2 : ℝ) ^ n)

theorem levelRectCoord_def (n : ℕ) (q : ℝ × ℝ) :
    levelRectCoord n q = odometerSpecialFlow q.2 (q.1, 0) := rfl

theorem levelRectInv_def (n : ℕ) (p : ℝ × ℝ) :
    levelRectInv n p =
      let j := bitRevNat n ⌊(2 : ℝ) ^ n * p.1⌋₊
      ((dyadicOdometerPerm ^ (-(j : ℤ))) p.1, (j : ℝ) + p.2) := rfl

private lemma dyadicOdometerPerm_neg_nat_zpow_iterate (j : ℕ) (x : ℝ) :
    (dyadicOdometerPerm ^ (-(j : ℤ))) ((dyadicOdometer^[j]) x) = x := by
  rw [← dyadicOdometerPerm_nat_zpow, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel,
    zpow_zero]; rfl

theorem levelRectCoord_eq_of_mem {n : ℕ} {x_n y_n : ℝ} (hy : y_n ∈ Set.Ico 0 ((2 : ℝ) ^ n)) :
    levelRectCoord n (x_n, y_n) =
      ((dyadicOdometer^[⌊y_n⌋₊]) x_n, y_n - (⌊y_n⌋₊ : ℝ)) := by
  simpa [levelRectCoord] using odometerSpecialFlow_eq_of_nonneg hy.1 (p := (x_n, 0)) (by simp)

theorem levelRectInv_levelRectCoord {n : ℕ} {q : ℝ × ℝ} (hq : q ∈ odometerRectFullDomain n) :
    levelRectInv n (levelRectCoord n q) = q := by
  rcases q with ⟨x_n, y_n⟩; rcases hq with ⟨⟨hx_full, hx_ico⟩, hy_ico⟩
  rw [levelRectCoord_eq_of_mem hy_ico]
  have hj_lt : ⌊y_n⌋₊ < 2 ^ n := (Nat.floor_lt hy_ico.1).mpr (by exact_mod_cast hy_ico.2)
  have hmem_blk := (dyadicOdometer_iterate_dyadicInterval hj_lt).mapsTo ⟨hx_full, hx_ico⟩
  have hfl_x : ⌊(2 : ℝ) ^ n * (dyadicOdometer^[⌊y_n⌋₊]) x_n⌋₊ = bitRevNat n ⌊y_n⌋₊ :=
    (mem_dyadicBlock_iff_floor hmem_blk.1.1.1).mp hmem_blk.2
  simp only [levelRectInv, hfl_x, bitRevNat_involutive hj_lt]
  exact Prod.ext (dyadicOdometerPerm_neg_nat_zpow_iterate ⌊y_n⌋₊ x_n) (by ring)

private lemma levelRectInv_indices_lt {n : ℕ} {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    ⌊(2 : ℝ) ^ n * x⌋₊ < 2 ^ n ∧ bitRevNat n ⌊(2 : ℝ) ^ n * x⌋₊ < 2 ^ n ∧
      ((bitRevNat n ⌊(2 : ℝ) ^ n * x⌋₊ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hr : ⌊(2 : ℝ) ^ n * x⌋₊ < 2 ^ n := (Nat.floor_lt (mul_nonneg hpos.le hx.1)).mpr
    (by exact_mod_cast (by nlinarith [hx.2] : (2 : ℝ) ^ n * x < (2 : ℝ) ^ n))
  have hj := bitRevNat_lt hr; exact ⟨hr, hj, by exact_mod_cast hj⟩

theorem levelRectCoord_levelRectInv {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ odometerPhaseFullDomain) :
    levelRectCoord n (levelRectInv n p) = p := by
  rcases p with ⟨x, y⟩; rcases hp with ⟨hx_full, hy_ico⟩
  obtain ⟨_, _, hle⟩ := levelRectInv_indices_lt (n := n) hx_full.1
  push_cast at hle; set j := bitRevNat n ⌊(2 : ℝ) ^ n * x⌋₊
  have hy_mem : (j : ℝ) + y ∈ Set.Ico 0 ((2 : ℝ) ^ n) :=
    ⟨add_nonneg (Nat.cast_nonneg j) hy_ico.1, by linarith [hy_ico.2]⟩
  have hfl_y : ⌊(j : ℝ) + y⌋₊ = j :=
    (Nat.floor_eq_iff hy_mem.1).mpr ⟨by linarith [hy_ico.1], by linarith [hy_ico.2]⟩
  simp only [levelRectInv]; rw [levelRectCoord_eq_of_mem hy_mem, hfl_y]
  refine Prod.ext ?_ (by ring)
  rw [← dyadicOdometerPerm_nat_zpow, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel,
    zpow_zero]; rfl

private lemma levelRectInv_mapsTo {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ odometerPhaseFullDomain) :
    levelRectInv n p ∈ odometerRectFullDomain n := by
  rcases p with ⟨x, y⟩; rcases hp with ⟨hx_full, hy_ico⟩
  obtain ⟨hr_lt, hj_lt, hle⟩ := levelRectInv_indices_lt (n := n) hx_full.1
  push_cast at hle; set r := ⌊(2 : ℝ) ^ n * x⌋₊; set j := bitRevNat n r
  have hx_blk : x ∈ odometerFullDomain ∩ dyadicBlock n (bitRevNat n j) := by
    rw [bitRevNat_involutive hr_lt]
    exact ⟨hx_full, (mem_dyadicBlock_iff_floor hx_full.1.1).mpr rfl⟩
  obtain ⟨x_n, hx_n, hzeq⟩ := (dyadicOdometer_iterate_dyadicInterval hj_lt).surjOn hx_blk
  have hxn_eq : (dyadicOdometerPerm ^ (-(j : ℤ))) x = x_n := by
    rw [← hzeq]; exact dyadicOdometerPerm_neg_nat_zpow_iterate j x_n
  dsimp only [levelRectInv, odometerRectFullDomain]
  exact ⟨by rwa [hxn_eq], add_nonneg (Nat.cast_nonneg j) hy_ico.1, by linarith [hy_ico.2]⟩

theorem levelRectCoord_bijOn (n : ℕ) :
    Set.BijOn (levelRectCoord n) (odometerRectFullDomain n) odometerPhaseFullDomain := by
  refine ⟨?_, fun q₁ hq₁ q₂ hq₂ h ↦ ?_,
    fun p hp ↦ ⟨levelRectInv n p, levelRectInv_mapsTo hp, levelRectCoord_levelRectInv hp⟩⟩
  · rintro ⟨x_n, y_n⟩ ⟨⟨hx_full, hx_ico⟩, hy_ico⟩
    rw [levelRectCoord_eq_of_mem hy_ico]
    have hj_lt : ⌊y_n⌋₊ < 2 ^ n := (Nat.floor_lt hy_ico.1).mpr (by exact_mod_cast hy_ico.2)
    have hmem_blk := (dyadicOdometer_iterate_dyadicInterval hj_lt).mapsTo ⟨hx_full, hx_ico⟩
    exact ⟨hmem_blk.1, by linarith [Nat.floor_le hy_ico.1],
      by linarith [Nat.lt_floor_add_one y_n]⟩
  · have := congrArg (levelRectInv n) h
    rwa [levelRectInv_levelRectCoord hq₁, levelRectInv_levelRectCoord hq₂] at this

theorem odometerSpecialFlow_levelRectCoord (n : ℕ) {x_n y_n s : ℝ} :
    let q := ⌊(y_n + s) / (2 : ℝ) ^ n⌋₊
    odometerSpecialFlow s (levelRectCoord n (x_n, y_n)) =
      levelRectCoord n ((dyadicOdometer^[2 ^ n])^[q] x_n, y_n + s - (q : ℝ) * (2 : ℝ) ^ n) := by
  intro q
  have hsplit : y_n + s = ((q * 2 ^ n : ℕ) : ℝ) + (y_n + s - (q : ℝ) * (2 : ℝ) ^ n) := by
    push_cast; ring
  have hinner : odometerSpecialFlow ((q * 2 ^ n : ℕ) : ℝ) (x_n, 0) =
      ((dyadicOdometer^[2 ^ n])^[q] x_n, 0) := by
    rw [odometerSpecialFlow_eq_of_nonneg (Nat.cast_nonneg _) (by simp)]
    simp only [zero_add, Nat.floor_natCast, sub_self, mul_comm q (2 ^ n), Function.iterate_mul]
  calc odometerSpecialFlow s (levelRectCoord n (x_n, y_n))
      = odometerSpecialFlow (y_n + s) (x_n, 0) := by
        rw [levelRectCoord, ← odometerSpecialFlow_add]
    _ = odometerSpecialFlow (y_n + s - (q : ℝ) * (2 : ℝ) ^ n)
          (odometerSpecialFlow ((q * 2 ^ n : ℕ) : ℝ) (x_n, 0)) := by
        rw [← odometerSpecialFlow_add, ← hsplit]
    _ = levelRectCoord n ((dyadicOdometer^[2 ^ n])^[q] x_n, y_n + s - (q : ℝ) * (2 : ℝ) ^ n) := by
        rw [hinner]; rfl

theorem levelRectCoord_measurable (n : ℕ) : Measurable (levelRectCoord n) :=
  odometerSpecialFlow_measurable.comp
    (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))

theorem levelRectInv_measurable (n : ℕ) : Measurable (levelRectInv n) := by
  have hidx : Measurable (fun p : ℝ × ℝ ↦ bitRevNat n ⌊(2 : ℝ) ^ n * p.1⌋₊) :=
    (measurable_of_countable (bitRevNat n)).comp ((measurable_const.mul measurable_fst).nat_floor)
  have hfst : Measurable (fun p : ℝ × ℝ ↦
      (dyadicOdometerPerm ^ (-((bitRevNat n ⌊(2 : ℝ) ^ n * p.1⌋₊ : ℕ) : ℤ))) p.1) := by
    intro s hs
    rw [show (fun p : ℝ × ℝ ↦
          (dyadicOdometerPerm ^ (-((bitRevNat n ⌊(2 : ℝ) ^ n * p.1⌋₊ : ℕ) : ℤ))) p.1) ⁻¹' s =
        ⋃ j : ℕ, ((fun p : ℝ × ℝ ↦ bitRevNat n ⌊(2 : ℝ) ^ n * p.1⌋₊) ⁻¹' {j}) ∩
          (Prod.fst ⁻¹' ((fun x : ℝ ↦ (dyadicOdometerPerm ^ (-(j : ℤ))) x) ⁻¹' s)) from by
      ext p; simp]
    exact MeasurableSet.iUnion fun j ↦
      (hidx (measurableSet_singleton j)).inter
        (measurable_fst (dyadicOdometerPerm_zpow_measurable (-(j : ℤ)) hs))
  have hsnd : Measurable (fun p : ℝ × ℝ ↦ (bitRevNat n ⌊(2 : ℝ) ^ n * p.1⌋₊ : ℝ) + p.2) :=
    ((measurable_of_countable Nat.cast).comp hidx).add measurable_snd
  rw [show levelRectInv n = fun p : ℝ × ℝ ↦
      let j := bitRevNat n ⌊(2 : ℝ) ^ n * p.1⌋₊
      ((dyadicOdometerPerm ^ (-(j : ℤ))) p.1, (j : ℝ) + p.2) from funext (levelRectInv_def n)]
  exact hfst.prodMk hsnd

private lemma measure_inter_eq_of_sdiff_null {A B U : Set ℝ} (hsub : U ⊆ B)
    (hnull : volume (B \ U) = 0) : volume (A ∩ B) = volume (A ∩ U) := by
  classical
  refine measure_congr (Filter.eventuallyEqSet_iff.mpr (measure_mono_null (fun x hx ↦ ?_) hnull))
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_inter_iff] at hx
  by_cases hxB : x ∈ B
  · exact ⟨hxB, fun hU ↦ hx ⟨fun h ↦ ⟨h.1, hU⟩, fun h ↦ ⟨h.1, hxB⟩⟩⟩
  · exfalso; exact hx ⟨fun h ↦ absurd h.2 hxB, fun h ↦ absurd (hsub h.2) hxB⟩

private lemma measurePreserving_iterate_dyadicInterval {n j : ℕ} (hj : j < 2 ^ n) :
    MeasurePreserving (dyadicOdometer^[j])
      (volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ)))))
      (volume.restrict (dyadicBlock n (bitRevNat n j))) := by
  refine ⟨dyadicOdometer_measurable.iterate j, ?_⟩; ext A hA
  rw [Measure.map_apply (dyadicOdometer_measurable.iterate j) hA,
    Measure.restrict_apply ((dyadicOdometer_measurable.iterate j) hA), Measure.restrict_apply hA]
  let U₀ := odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ)))
  let Uⱼ := odometerFullDomain ∩ dyadicBlock n (bitRevNat n j)
  have hsub_ico : dyadicBlock n (bitRevNat n j) ⊆ Set.Ico 0 1 := by
    rw [← iUnion_dyadicBlock n]
    exact Set.subset_biUnion_of_mem (Finset.mem_range.mpr (bitRevNat_lt hj))
  have hz_le1 := zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(n : ℤ) ≤ 0)
  have hnull0 := volume_sdiff_inter_odometerFullDomain (S := Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))))
    (fun _ hx ↦ ⟨hx.1, lt_of_lt_of_le hx.2 hz_le1⟩)
  have hpre_U : (dyadicOdometer^[j]) ⁻¹' Uⱼ = U₀ := by
    ext x; exact ⟨fun hxU ↦ by
        obtain ⟨x₀, hx₀, heq⟩ := (dyadicOdometer_iterate_dyadicInterval hj).surjOn hxU
        rwa [(dyadicOdometerPerm.injective.iterate j) heq.symm],
      fun hx₀ ↦ (dyadicOdometer_iterate_dyadicInterval hj).mapsTo hx₀⟩
  rw [measure_inter_eq_of_sdiff_null Set.inter_subset_right hnull0,
    measure_inter_eq_of_sdiff_null Set.inter_subset_right
      (volume_sdiff_inter_odometerFullDomain hsub_ico)]
  change volume ((dyadicOdometer^[j]) ⁻¹' A ∩ U₀) = volume (A ∩ Uⱼ)
  rw [← hpre_U, ← Set.preimage_inter]
  have hUj_meas : MeasurableSet Uⱼ := measurableSet_odometerFullDomain.inter measurableSet_Ico
  have hmp_it := (dyadicOdometer_measurePreserving.iterate j).measure_preimage
    (hA.inter hUj_meas).nullMeasurableSet
  rw [Measure.restrict_apply ((dyadicOdometer_measurable.iterate j) (hA.inter hUj_meas)),
    Measure.restrict_apply (hA.inter hUj_meas),
    Set.inter_eq_left.mpr (fun x (hx : x ∈ A ∩ Uⱼ) ↦ hsub_ico hx.2.2),
    Set.inter_eq_left.mpr (fun x (hx : x ∈ (dyadicOdometer^[j]) ⁻¹' (A ∩ Uⱼ)) ↦ by
      have hx' : x ∈ (dyadicOdometer^[j]) ⁻¹' Uⱼ := hx.2; rw [hpre_U] at hx'; exact hx'.1.1)]
    at hmp_it
  exact hmp_it

private lemma measurePreserving_sub_nat_Ico (j : ℕ) :
    MeasurePreserving (fun y : ℝ ↦ y - (j : ℝ))
      (volume.restrict (Set.Ico (j : ℝ) ((j + 1 : ℕ) : ℝ)))
      (volume.restrict (Set.Ico 0 1)) := by
  refine ⟨measurable_sub_const _, ?_⟩; ext B hB
  have hpre : (fun y : ℝ ↦ y - (j : ℝ)) ⁻¹' B ∩ Set.Ico (j : ℝ) ((j + 1 : ℕ) : ℝ) =
      (fun y : ℝ ↦ y - (j : ℝ)) ⁻¹' (B ∩ Set.Ico 0 1) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, Nat.cast_add, Nat.cast_one]
    exact ⟨fun ⟨hB', h⟩ ↦ ⟨hB', by linarith, by linarith⟩,
      fun ⟨hB', h⟩ ↦ ⟨hB', by linarith, by linarith⟩⟩
  rw [Measure.map_apply (measurable_sub_const _) hB,
    Measure.restrict_apply ((measurable_sub_const _) hB), Measure.restrict_apply hB, hpre]
  exact (measurePreserving_sub_right volume (j : ℝ)).measure_preimage
    (hB.inter measurableSet_Ico).nullMeasurableSet

theorem levelRectCoord_measurePreserving (n : ℕ) :
    MeasureTheory.MeasurePreserving (levelRectCoord n)
      ((volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))))).prod
        (volume.restrict (Set.Ico 0 ((2 : ℝ) ^ n))))
      ((volume.restrict (Set.Ico 0 1)).prod (volume.restrict (Set.Ico 0 1))) := by
  classical
  refine ⟨levelRectCoord_measurable n, ?_⟩; ext E hE
  rw [Measure.map_apply (levelRectCoord_measurable n) hE]
  have hsplit_y : Set.Ico 0 ((2 : ℝ) ^ n) =
      ⋃ j ∈ Finset.range (2 ^ n), Set.Ico (j : ℝ) ((j + 1 : ℕ) : ℝ) := by
    ext y; simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_range, exists_prop]
    exact ⟨fun hy ↦ ⟨⌊y⌋₊, (Nat.floor_lt hy.1).mpr (by exact_mod_cast hy.2),
        Nat.floor_le hy.1, by push_cast; exact Nat.lt_floor_add_one y⟩,
      fun ⟨j, hj, hlo, hhi⟩ ↦ ⟨le_trans (Nat.cast_nonneg j) hlo,
        lt_of_lt_of_le hhi (by exact_mod_cast hj)⟩⟩
  have hdisj_y : (Finset.range (2 ^ n) : Set ℕ).PairwiseDisjoint
      (fun j : ℕ ↦ Set.Ico (j : ℝ) ((j + 1 : ℕ) : ℝ)) := fun a _ b _ hab ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro y hya hyb
    rcases Nat.lt_or_gt_of_ne hab with h | h <;>
      [have : ((a + 1 : ℕ) : ℝ) ≤ b := Nat.cast_le.mpr h;
       have : ((b + 1 : ℕ) : ℝ) ≤ a := Nat.cast_le.mpr h] <;>
      linarith [hya.1, hya.2, hyb.1, hyb.2]
  have hrestrict_y : volume.restrict (Set.Ico 0 ((2 : ℝ) ^ n)) =
      Measure.sum (fun j : Finset.range (2 ^ n) ↦
        volume.restrict (Set.Ico (j.1 : ℝ) ((j.1 + 1 : ℕ) : ℝ))) := by
    rw [hsplit_y, Measure.restrict_biUnion_finset hdisj_y (fun _ ↦ measurableSet_Ico),
      Measure.sum_fintype]
  have hstrip (j : ℕ) (hj : j < 2 ^ n) :
      ((volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))))).prod
        (volume.restrict (Set.Ico (j : ℝ) ((j + 1 : ℕ) : ℝ)))) (levelRectCoord n ⁻¹' E) =
        ((volume.restrict (dyadicBlock n (bitRevNat n j))).prod
          (volume.restrict (Set.Ico 0 1))) E := by
    have hmp :=
      (measurePreserving_iterate_dyadicInterval hj).prod (measurePreserving_sub_nat_Ico j)
    have hae : levelRectCoord n =ᵐ[(volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))))).prod
        (volume.restrict (Set.Ico (j : ℝ) ((j + 1 : ℕ) : ℝ)))]
        Prod.map (dyadicOdometer^[j]) (fun y : ℝ ↦ y - (j : ℝ)) := by
      rw [Measure.prod_restrict, Filter.EventuallyEq,
        ae_restrict_iff' (MeasurableSet.prod measurableSet_Ico measurableSet_Ico)]
      filter_upwards with q ⟨_, hy_n⟩
      have hy_n' : q.2 ∈ Set.Ico 0 ((2 : ℝ) ^ n) :=
        ⟨le_trans (Nat.cast_nonneg j) hy_n.1, lt_of_lt_of_le hy_n.2 (by exact_mod_cast hj)⟩
      rw [levelRectCoord_eq_of_mem hy_n',
        (Nat.floor_eq_iff hy_n'.1).mpr ⟨hy_n.1, by exact_mod_cast hy_n.2⟩]; rfl
    rw [← Measure.map_apply (levelRectCoord_measurable n) hE, Measure.map_congr hae,
      Measure.map_apply hmp.measurable hE, hmp.measure_preimage hE.nullMeasurableSet]
  rw [hrestrict_y, Measure.prod_sum_right, Measure.sum_apply _ ((levelRectCoord_measurable n) hE),
    tsum_fintype, Finset.sum_coe_sort (Finset.range (2 ^ n)) (fun j ↦
      ((volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))))).prod
        (volume.restrict (Set.Ico (j : ℝ) ((j + 1 : ℕ) : ℝ)))) (levelRectCoord n ⁻¹' E)),
    Finset.sum_congr rfl fun j hj ↦ hstrip j (Finset.mem_range.mp hj),
    Finset.sum_bij (s := Finset.range (2 ^ n)) (t := Finset.range (2 ^ n))
      (i := fun j _ ↦ bitRevNat n j)
      (g := fun r ↦ ((volume.restrict (dyadicBlock n r)).prod (volume.restrict (Set.Ico 0 1))) E)
      (fun j hj ↦ Finset.mem_range.mpr (bitRevNat_lt (Finset.mem_range.mp hj)))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := congrArg (bitRevNat n) h
        rwa [bitRevNat_involutive (Finset.mem_range.mp hj₁),
          bitRevNat_involutive (Finset.mem_range.mp hj₂)] at this)
      (fun r hr ↦ ⟨bitRevNat n r, Finset.mem_range.mpr (bitRevNat_lt (Finset.mem_range.mp hr)),
        bitRevNat_involutive (Finset.mem_range.mp hr)⟩) (fun _ _ ↦ rfl)]
  conv_rhs =>
    lhs; arg 1
    rw [← iUnion_dyadicBlock n, Measure.restrict_biUnion_finset (pairwiseDisjoint_dyadicBlock n)
      (fun _ ↦ measurableSet_Ico)]
  rw [Measure.prod_sum_left, Measure.sum_apply _ hE, tsum_fintype,
    Finset.sum_coe_sort (Finset.range (2 ^ n))
      (fun r ↦ ((volume.restrict (dyadicBlock n r)).prod (volume.restrict (Set.Ico 0 1))) E)]

/-! ### Theorem 2.1: Uniform Maximum Rate of Convergence -/

/-- Supremum of the fiber `L^1`-norms `sup_{x_n ∈ [0, 2^{-n})} ∫_0^{2^n} |g(x_n, y_n)| dy_n`
on the level-`n` rectangle `M_n = [0, 2^{-n}) × [0, 2^n)`. -/
@[expose] noncomputable def fiberL1SupNorm (n : ℕ) (g : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun x_n : ℝ ↦ ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ n), |g (x_n, y_n)|) ''
    Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))))

theorem fiberL1SupNorm_def (n : ℕ) (g : ℝ × ℝ → ℝ) :
    fiberL1SupNorm n g =
      sSup ((fun x_n : ℝ ↦ ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ n), |g (x_n, y_n)|) ''
        Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ)))) := rfl

theorem fiberL1SupNorm_nonneg (n : ℕ) (g : ℝ × ℝ → ℝ)
    (hbdd : BddAbove ((fun x_n : ℝ ↦ ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ n), |g (x_n, y_n)|) ''
      Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))))) : 0 ≤ fiberL1SupNorm n g :=
  le_trans (intervalIntegral.integral_nonneg (pow_pos (by norm_num) n).le fun _ _ ↦ abs_nonneg _)
    (le_csSup hbdd ⟨0, ⟨le_rfl, zpow_pos (by norm_num) _⟩, rfl⟩)

theorem fiber_abs_integral_le_fiberL1SupNorm (n : ℕ) (g : ℝ × ℝ → ℝ)
    (hbdd : BddAbove ((fun x_n : ℝ ↦ ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ n), |g (x_n, y_n)|) ''
      Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ)))))
    {x_n : ℝ} (hx : x_n ∈ Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ)))) :
    ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ n), |g (x_n, y_n)| ≤ fiberL1SupNorm n g :=
  le_csSup hbdd ⟨x_n, hx, rfl⟩

private lemma intervalIntegrable_subinterval {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : IntervalIntegrable f volume a b) (ha : a ≤ c) (hcd : c ≤ d) (hb : d ≤ b) :
    IntervalIntegrable f volume c d :=
  hf.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨ha, le_trans hcd hb⟩))
    (Set.mem_uIcc.mpr (Or.inl ⟨le_trans ha hcd, hb⟩)))

private lemma integral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f₁ f₂ : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo a b, f₁ x = f₂ x) : ∫ x in a..b, f₁ x = ∫ x in a..b, f₂ x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with x hxb hx_uIoc
  rw [Set.uIoc_of_le hab] at hx_uIoc; exact h x ⟨hx_uIoc.1, lt_of_le_of_ne hx_uIoc.2 hxb⟩

private lemma orbit_level_block_formula (n : ℕ) (g : ℝ × ℝ → ℝ)
    {x_n y_n : ℝ} (hx : x_n ∈ odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))))
    (m : ℕ) {s : ℝ}
    (hlo : (m : ℝ) * (2 : ℝ) ^ n ≤ y_n + s)
    (hhi : y_n + s < ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n) :
    g (levelRectInv n (odometerSpecialFlow s (levelRectCoord n (x_n, y_n)))) =
      g (((dyadicOdometer^[2 ^ n])^[m]) x_n, y_n + s - (m : ℝ) * (2 : ℝ) ^ n) := by
  have hL : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hfl : ⌊(y_n + s) / (2 : ℝ) ^ n⌋₊ = m :=
    (Nat.floor_eq_iff (div_nonneg (le_trans (mul_nonneg (Nat.cast_nonneg m) hL.le) hlo) hL.le)).mpr
      ⟨(le_div_iff₀ hL).mpr hlo,
        (div_lt_iff₀ hL).mpr (by simpa [Nat.cast_add, Nat.cast_one] using hhi)⟩
  have hxm := ((dyadicOdometer_iterate_two_pow_dyadicInterval n).iterate m).mapsTo hx
  have hup : ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n = (m : ℝ) * (2 : ℝ) ^ n + (2 : ℝ) ^ n := by
    push_cast; ring
  have hflow := odometerSpecialFlow_levelRectCoord n (x_n := x_n) (y_n := y_n) (s := s)
  dsimp only at hflow; rw [hfl] at hflow
  rw [hflow, levelRectInv_levelRectCoord ⟨hxm, ⟨by linarith, by linarith⟩⟩]

private lemma orbit_level_block_integral (n : ℕ) (g : ℝ × ℝ → ℝ)
    {x_n y_n : ℝ} (hx : x_n ∈ odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))))
    {m : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hlo : (m : ℝ) * (2 : ℝ) ^ n ≤ y_n + a) (hhi : y_n + b ≤ ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n) :
    ∫ s in a..b, g (levelRectInv n (odometerSpecialFlow s (levelRectCoord n (x_n, y_n)))) =
      ∫ u in (a + (y_n - (m : ℝ) * (2 : ℝ) ^ n))..(b + (y_n - (m : ℝ) * (2 : ℝ) ^ n)),
        g (((dyadicOdometer^[2 ^ n])^[m]) x_n, u) := by
  have hcongr : ∫ s in a..b,
      g (levelRectInv n (odometerSpecialFlow s (levelRectCoord n (x_n, y_n)))) =
      ∫ s in a..b, g (((dyadicOdometer^[2 ^ n])^[m]) x_n, s + (y_n - (m : ℝ) * (2 : ℝ) ^ n)) :=
    integral_congr_Ioo hab fun s hs ↦ by
      rw [orbit_level_block_formula n g hx m (by linarith [hs.1]) (by linarith [hs.2]),
        show y_n + s - (m : ℝ) * (2 : ℝ) ^ n = s + (y_n - (m : ℝ) * (2 : ℝ) ^ n) by ring]
  rw [hcongr, intervalIntegral.integral_comp_add_right
    (fun u ↦ g (((dyadicOdometer^[2 ^ n])^[m]) x_n, u)) (y_n - (m : ℝ) * (2 : ℝ) ^ n)]

private lemma orbit_level_block_abs_integral_le (n : ℕ) (g : ℝ × ℝ → ℝ)
    (hint : ∀ x_n ∈ Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))),
      IntervalIntegrable (fun y_n ↦ g (x_n, y_n)) volume 0 ((2 : ℝ) ^ n))
    (hbdd : BddAbove ((fun x_n : ℝ ↦ ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ n), |g (x_n, y_n)|) ''
      Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ)))))
    {x_n y_n : ℝ} (hx : x_n ∈ odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))))
    {m : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hlo : (m : ℝ) * (2 : ℝ) ^ n ≤ y_n + a) (hhi : y_n + b ≤ ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n) :
    ∫ s in a..b, |g (levelRectInv n (odometerSpecialFlow s (levelRectCoord n (x_n, y_n))))| ≤
      fiberL1SupNorm n g := by
  have hxm := ((dyadicOdometer_iterate_two_pow_dyadicInterval n).iterate m).mapsTo hx
  have hup : ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n = (m : ℝ) * (2 : ℝ) ^ n + (2 : ℝ) ^ n := by
    push_cast; ring
  rw [orbit_level_block_integral n (fun q ↦ |g q|) hx hab hlo hhi]
  exact le_trans (intervalIntegral.integral_mono_interval
    (a := a + (y_n - (m : ℝ) * (2 : ℝ) ^ n)) (b := b + (y_n - (m : ℝ) * (2 : ℝ) ^ n))
    (c := 0) (d := (2 : ℝ) ^ n) (by linarith) (by linarith) (by linarith)
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (hint _ hxm.2).abs)
    (fiber_abs_integral_le_fiberL1SupNorm n g hbdd hxm.2)

private lemma floor_div_two_pow_bounds (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (⌊u / (2 : ℝ) ^ n⌋₊ : ℝ) * (2 : ℝ) ^ n ≤ u ∧
      u < ((⌊u / (2 : ℝ) ^ n⌋₊ + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n := by
  have hL : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  exact ⟨(le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg hu hL.le)),
    by simpa [Nat.cast_add, Nat.cast_one] using (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one _)⟩

private lemma rect_step_time_ge {n : ℕ} {y_n : ℝ} (hy : y_n < (2 : ℝ) ^ n) (k : ℕ) :
    (2 : ℝ) ^ n - y_n ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n - y_n ∧
      0 ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n - y_n := by
  have hL : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma orbit_level_block_intervalIntegrable (n : ℕ) (g : ℝ × ℝ → ℝ)
    (hint : ∀ x_n ∈ Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))),
      IntervalIntegrable (fun y_n ↦ g (x_n, y_n)) volume 0 ((2 : ℝ) ^ n))
    {x_n y_n : ℝ} (hx : x_n ∈ odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))))
    (m : ℕ) {a b : ℝ} (hab : a ≤ b)
    (hlo : (m : ℝ) * (2 : ℝ) ^ n ≤ y_n + a) (hhi : y_n + b ≤ ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n) :
    IntervalIntegrable
      (fun s ↦ g (levelRectInv n (odometerSpecialFlow s (levelRectCoord n (x_n, y_n)))))
      volume a b := by
  have hxm := ((dyadicOdometer_iterate_two_pow_dyadicInterval n).iterate m).mapsTo hx
  have hup : ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n = (m : ℝ) * (2 : ℝ) ^ n + (2 : ℝ) ^ n := by
    push_cast; ring
  refine (intervalIntegrable_subinterval
    ((hint _ hxm.2).comp_add_right (y_n - (m : ℝ) * (2 : ℝ) ^ n))
    (by linarith) hab (by linarith)).congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with s hsb hs_uIoc
  rw [Set.uIoc_of_le hab] at hs_uIoc
  rw [orbit_level_block_formula n g hx m (by linarith [hs_uIoc.1])
    (by linarith [lt_of_le_of_ne hs_uIoc.2 hsb]),
    show y_n + s - (m : ℝ) * (2 : ℝ) ^ n = s + (y_n - (m : ℝ) * (2 : ℝ) ^ n) by ring]

private lemma orbit_level_block_step_aux (n : ℕ) {y_n : ℝ} (hy : y_n ∈ Set.Ico 0 ((2 : ℝ) ^ n))
    (P : ℝ → ℕ → Prop)
    (h0 : ∀ u, 0 ≤ u → u ≤ (2 : ℝ) ^ n - y_n → P u 0)
    (hstep : ∀ k u, ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n - y_n ≤ u →
      u ≤ ((k + 2 : ℕ) : ℝ) * (2 : ℝ) ^ n - y_n →
      P (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n - y_n) k → P u (k + 1))
    {t : ℝ} (ht : 0 ≤ t) : P t ⌊(y_n + t) / (2 : ℝ) ^ n⌋₊ := by
  have haux (K : ℕ) : ∀ u, 0 ≤ u → (K : ℝ) * (2 : ℝ) ^ n ≤ y_n + u →
      y_n + u ≤ ((K + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n → P u K := by
    induction K with
    | zero => exact fun u hu _ hhi ↦ h0 u hu (by simp at hhi; linarith)
    | succ k ih =>
      intro u _ _ hhi; let s_k : ℝ := ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n - y_n
      have hsk_nn : 0 ≤ s_k := (rect_step_time_ge hy.2 k).2
      have hysk : y_n + s_k = ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n := by dsimp [s_k]; ring
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
      exact hstep k u (by linarith)
        (by push_cast at hhi ⊢; linarith)
        (ih s_k hsk_nn (by rw [hysk]; push_cast; nlinarith) (by rw [hysk]))
  obtain ⟨hlo, hhi⟩ := floor_div_two_pow_bounds n (by linarith [hy.1] : 0 ≤ y_n + t)
  exact haux ⌊(y_n + t) / (2 : ℝ) ^ n⌋₊ t ht hlo hhi.le

private lemma orbit_level_intervalIntegrable (n : ℕ) (g : ℝ × ℝ → ℝ)
    (hint : ∀ x_n ∈ Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))),
      IntervalIntegrable (fun y_n ↦ g (x_n, y_n)) volume 0 ((2 : ℝ) ^ n))
    {x_n y_n : ℝ} (hx : x_n ∈ odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))))
    (hy : y_n ∈ Set.Ico 0 ((2 : ℝ) ^ n)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable
      (fun s ↦ g (levelRectInv n (odometerSpecialFlow s (levelRectCoord n (x_n, y_n)))))
      volume 0 t :=
  orbit_level_block_step_aux n hy
    (fun u _ ↦ IntervalIntegrable
      (fun s ↦ g (levelRectInv n (odometerSpecialFlow s (levelRectCoord n (x_n, y_n)))))
      volume 0 u)
    (fun u hu hhi ↦ orbit_level_block_intervalIntegrable n g hint hx 0 hu
      (by simpa using hy.1) (by push_cast; linarith))
    (fun k u hlo hhi ih ↦ ih.trans (orbit_level_block_intervalIntegrable n g hint hx (k + 1)
      (by linarith) (by linarith) (by push_cast at hhi ⊢; linarith))) ht

private lemma orbit_level_abs_integral_le (n : ℕ) (g : ℝ × ℝ → ℝ)
    (hint : ∀ x_n ∈ Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))),
      IntervalIntegrable (fun y_n ↦ g (x_n, y_n)) volume 0 ((2 : ℝ) ^ n))
    (hbdd : BddAbove ((fun x_n : ℝ ↦ ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ n), |g (x_n, y_n)|) ''
      Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ)))))
    {x_n y_n : ℝ} (hx : x_n ∈ odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))))
    (hy : y_n ∈ Set.Ico 0 ((2 : ℝ) ^ n)) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t,
      |g (levelRectInv n (odometerSpecialFlow s (levelRectCoord n (x_n, y_n))))| ≤
      (t + 2) * fiberL1SupNorm n g := by
  have hL : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hsum_le := orbit_level_block_step_aux n hy
    (fun u K ↦ ∫ s in (0 : ℝ)..u,
      |g (levelRectInv n (odometerSpecialFlow s (levelRectCoord n (x_n, y_n))))| ≤
      ((K + 1 : ℕ) : ℝ) * fiberL1SupNorm n g)
    (fun u hu hhi ↦ by
      simpa only [zero_add, Nat.cast_one, one_mul] using
        orbit_level_block_abs_integral_le n g hint hbdd hx (m := 0) hu
          (by simpa using hy.1) (by push_cast; linarith))
    (fun k u hlo hhi ih ↦ by
      let s_k : ℝ := ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n - y_n
      have hsk_nn : 0 ≤ s_k := (rect_step_time_ge hy.2 k).2
      have hint_all := (orbit_level_intervalIntegrable n g hint hx hy (le_trans hsk_nn hlo)).abs
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_subinterval hint_all le_rfl hsk_nn hlo)
        (intervalIntegrable_subinterval hint_all hsk_nn hlo le_rfl),
        show ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
      have h2 := orbit_level_block_abs_integral_le n g hint hbdd hx (y_n := y_n) (m := k + 1) hlo
        (by linarith) (by push_cast at hhi ⊢; linarith)
      linarith) ht
  have hK_le : ((⌊(y_n + t) / (2 : ℝ) ^ n⌋₊ + 1 : ℕ) : ℝ) ≤ t + 2 := by
    have h1 := Nat.floor_le (div_nonneg (by linarith [hy.1]) hL.le : 0 ≤ (y_n + t) / (2 : ℝ) ^ n)
    have := (div_lt_one hL).mpr hy.2
    have := div_le_self ht (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ) ^ n)
    rw [add_div] at h1 ⊢; push_cast; linarith
  exact le_trans hsum_le (mul_le_mul_of_nonneg_right hK_le (fiberL1SupNorm_nonneg n g hbdd))

/-- Single-level maximum rate bound: for any level-`n` function `g` on `M_n` with zero vertical
fiber integrals and bounded fiber `L^1`-norm, the Birkhoff averages of `f_n = g ∘ levelRectInv n`
along `odometerSpecialFlow` decay uniformly at rate `2 · fiberL1SupNorm n g / t`. -/
theorem odometerFlow_level_average_le (n : ℕ) (g : ℝ × ℝ → ℝ)
    (hint : ∀ x_n ∈ Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))),
      IntervalIntegrable (fun y_n ↦ g (x_n, y_n)) volume 0 ((2 : ℝ) ^ n))
    (hzero : ∀ x_n ∈ Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))),
      ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ n), g (x_n, y_n) = 0)
    (hbdd : BddAbove ((fun x_n : ℝ ↦ ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ n), |g (x_n, y_n)|) ''
      Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ)))))
    {t : ℝ} (ht : 0 < t) {p : ℝ × ℝ} (hp : p ∈ odometerPhaseFullDomain) :
    |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow (fun q ↦ g (levelRectInv n q)) t p| ≤
      2 * fiberL1SupNorm n g / t := by
  have hL : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  obtain ⟨⟨hx, hy⟩, hp_eq⟩ : levelRectInv n p ∈ odometerRectFullDomain n ∧
      levelRectCoord n (levelRectInv n p) = p :=
    ⟨levelRectInv_mapsTo hp, levelRectCoord_levelRectInv hp⟩
  set x_n := (levelRectInv n p).1; set y_n := (levelRectInv n p).2
  have hblock (m : ℕ) (a b : ℝ) (hab : a ≤ b) (hlo : (m : ℝ) * (2 : ℝ) ^ n ≤ y_n + a)
      (hhi : y_n + b ≤ ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n) :
      |∫ s in a..b, g (levelRectInv n (odometerSpecialFlow s (levelRectCoord n (x_n, y_n))))| ≤
        fiberL1SupNorm n g :=
    (intervalIntegral.abs_integral_le_integral_abs hab).trans
      (orbit_level_block_abs_integral_le n g hint hbdd hx hab hlo hhi)
  have hint_all := orbit_level_intervalIntegrable n g hint hx hy ht.le
  have horb_abs : |∫ s in (0 : ℝ)..t,
      g (levelRectInv n (odometerSpecialFlow s (levelRectCoord n (x_n, y_n))))| ≤
      2 * fiberL1SupNorm n g := by
    obtain ⟨hK_lo, hK_hi⟩ := floor_div_two_pow_bounds n (by linarith [hy.1] : 0 ≤ y_n + t)
    generalize hK_eq : ⌊(y_n + t) / (2 : ℝ) ^ n⌋₊ = K; rw [hK_eq] at hK_lo hK_hi
    rcases K with _ | k
    · linarith [hblock 0 0 t ht.le (by simpa using hy.1) hK_hi.le,
        fiberL1SupNorm_nonneg n g hbdd]
    · let s₁ : ℝ := (2 : ℝ) ^ n - y_n; let s_k : ℝ := ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n - y_n
      have hs₁_nn : 0 ≤ s₁ := by dsimp [s₁]; linarith [hy.2]
      have hs₁_le_sk : s₁ ≤ s_k := (rect_step_time_ge hy.2 k).1
      have hsk_le_t : s_k ≤ t := by dsimp [s_k]; linarith
      have hhead := hblock 0 0 s₁ hs₁_nn (by simpa using hy.1) (by dsimp [s₁]; simp)
      have hmid : ∫ s in s₁..s_k,
          g (levelRectInv n (odometerSpecialFlow s (levelRectCoord n (x_n, y_n)))) = 0 := by
        clear hhead hK_lo hK_hi hK_eq
        induction k with
        | zero => rw [show s₁ = s_k by dsimp [s₁, s_k]; simp, intervalIntegral.integral_same]
        | succ m ihm =>
          let s_m : ℝ := ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n - y_n
          have hsm_ge : s₁ ≤ s_m := (rect_step_time_ge hy.2 m).1
          have hup : ((m + 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n =
              ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n + (2 : ℝ) ^ n := by push_cast; ring
          have hxm :=
            ((dyadicOdometer_iterate_two_pow_dyadicInterval n).iterate (m + 1)).mapsTo hx
          rw [← intervalIntegral.integral_add_adjacent_intervals
              (intervalIntegrable_subinterval hint_all hs₁_nn hsm_ge (by dsimp [s_m]; linarith))
              (intervalIntegrable_subinterval hint_all (by dsimp [s_m]; linarith)
                (by dsimp [s_m]; linarith) (by linarith)),
            ihm hsm_ge (by linarith), zero_add,
            orbit_level_block_integral n g hx (m := m + 1)
              (by dsimp [s_m]; linarith) (by dsimp [s_m]; linarith) (by linarith),
            show s_m + (y_n - ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n) = 0 by dsimp [s_m]; ring,
            show ((m + 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n - y_n +
              (y_n - ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n) = (2 : ℝ) ^ n by linarith]
          exact hzero _ hxm.2
      have htail := hblock (k + 1) s_k t hsk_le_t
        (by dsimp [s_k]; linarith) hK_hi.le
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_subinterval hint_all le_rfl (le_trans hs₁_nn hs₁_le_sk) hsk_le_t)
          (intervalIntegrable_subinterval hint_all (le_trans hs₁_nn hs₁_le_sk) hsk_le_t le_rfl),
        ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_subinterval hint_all le_rfl hs₁_nn (le_trans hs₁_le_sk hsk_le_t))
          (intervalIntegrable_subinterval hint_all hs₁_nn hs₁_le_sk hsk_le_t), hmid, add_zero]
      exact le_trans (abs_add_le _ _) (by linarith)
  rw [MeasureTheory.flowBirkhoffAverage_def, MeasureTheory.flowOrbitalIntegral_def,
    smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht, inv_mul_eq_div]
  have hcongr : ∀ s : ℝ, g (levelRectInv n (odometerSpecialFlow s p)) =
      g (levelRectInv n (odometerSpecialFlow s (levelRectCoord n (x_n, y_n)))) :=
    fun s ↦ by rw [hp_eq]
  simp_rw [hcongr]
  exact div_le_div_of_nonneg_right horb_abs ht.le

/-- **Theorem 2.1** of Podvigin and Ryzhikov (`arXiv:2601.21404`):
If `f(p) = ∑' n : ℕ, g_n(levelRectInv (n + 1) p)` where each level-`(n + 1)` component `g_n`
on `M_{n+1} = [0, 2^{-(n+1)}) × [0, 2^{n+1})` has zero vertical fiber integrals and
`∑' n, fiberL1SupNorm (n + 1) (g n) < ∞`, then the Birkhoff averages `A(f, t, p)` along
`odometerSpecialFlow` converge uniformly to `0` at the maximum rate `O(1 / t)`:
`|A(f, t, p)| ≤ (2 * ∑' n, fiberL1SupNorm (n + 1) (g n)) / t` for all `t > 0` and all
`p ∈ odometerPhaseFullDomain`. -/
theorem odometerFlow_uniform_maximum_rate (g : ℕ → ℝ × ℝ → ℝ)
    (hint : ∀ (n : ℕ), ∀ x_n ∈ Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))),
      IntervalIntegrable (fun y_n ↦ g n (x_n, y_n)) volume 0 ((2 : ℝ) ^ (n + 1)))
    (hzero : ∀ (n : ℕ), ∀ x_n ∈ Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))),
      ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ (n + 1)), g n (x_n, y_n) = 0)
    (hbdd : ∀ (n : ℕ), BddAbove ((fun x_n : ℝ ↦
      ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ (n + 1)), |g n (x_n, y_n)|) ''
      Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))))
    (hsummable : Summable (fun n : ℕ ↦ fiberL1SupNorm (n + 1) (g n)))
    {t : ℝ} (ht : 0 < t) {p : ℝ × ℝ} (hp : p ∈ odometerPhaseFullDomain) :
    |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow
        (fun q ↦ ∑' n : ℕ, g n (levelRectInv (n + 1) q)) t p| ≤
      (2 * ∑' n : ℕ, fiberL1SupNorm (n + 1) (g n)) / t := by
  let u : ℕ → ℝ → ℝ := fun n s ↦ g n (levelRectInv (n + 1) (odometerSpecialFlow s p))
  have hu_int (n : ℕ) : IntervalIntegrable (u n) volume 0 t := by
    obtain ⟨hx, hy⟩ := levelRectInv_mapsTo (n := n + 1) hp
    simpa [u, levelRectCoord_levelRectInv (n := n + 1) hp] using
      orbit_level_intervalIntegrable (n + 1) (g n) (hint n) hx hy ht.le
  have hu_norm : Summable (fun n : ℕ ↦ ∫ s in (0 : ℝ)..t, ‖u n s‖) := Summable.of_nonneg_of_le
    (fun _ ↦ intervalIntegral.integral_nonneg ht.le fun _ _ ↦ norm_nonneg _) (fun n ↦ by
      obtain ⟨hx, hy⟩ := levelRectInv_mapsTo (n := n + 1) hp
      simpa [u, levelRectCoord_levelRectInv (n := n + 1) hp, Real.norm_eq_abs] using
        orbit_level_abs_integral_le (n + 1) (g n) (hint n) (hbdd n) hx hy ht.le)
    (hsummable.mul_left (t + 2))
  have htsum_int : ∫ s in (0 : ℝ)..t, ∑' n : ℕ, u n s = ∑' n : ℕ, ∫ s in (0 : ℝ)..t, u n s := by
    simp_rw [intervalIntegral.integral_of_le ht.le]
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm (fun n ↦ (hu_int n).1)
      (by simpa only [intervalIntegral.integral_of_le ht.le] using hu_norm)).symm
  have hterm (n : ℕ) : |t⁻¹ * ∫ s in (0 : ℝ)..t, u n s| ≤ 2 * fiberL1SupNorm (n + 1) (g n) / t := by
    simpa [u, MeasureTheory.flowBirkhoffAverage_def, MeasureTheory.flowOrbitalIntegral_def,
      smul_eq_mul] using odometerFlow_level_average_le (n + 1) (g n) (hint n) (hzero n) (hbdd n)
      ht hp
  have havg : Summable (fun n : ℕ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, u n s) :=
    Summable.of_norm_bounded ((hsummable.mul_left 2).div_const t)
      fun n ↦ by rw [Real.norm_eq_abs]; exact hterm n
  rw [MeasureTheory.flowBirkhoffAverage_def, MeasureTheory.flowOrbitalIntegral_def, smul_eq_mul]
  change |t⁻¹ * ∫ s in (0 : ℝ)..t, ∑' n : ℕ, u n s| ≤ _
  rw [htsum_int, ← tsum_mul_left]
  refine le_trans (by simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm havg.norm)
    ((Summable.tsum_le_tsum hterm havg.norm ((hsummable.mul_left 2).div_const t)).trans_eq ?_)
  simp_rw [div_eq_mul_inv]; rw [tsum_mul_right, tsum_mul_left]

/-- **Integrability and zero spatial mean in Theorem 2.1**: when each component `g n` is
measurable and integrable on `M_{n+1}` with zero vertical fiber integrals and
`∑' n, fiberL1SupNorm (n + 1) (g n) < ∞`, the series `f(q) = ∑' n, g n (levelRectInv (n + 1) q)`
is integrable on `M = [0, 1) × [0, 1)` with `∫ q, f q ∂μ_M = 0`. -/
theorem odometerFlow_zeroMean_of_measurable (g : ℕ → ℝ × ℝ → ℝ)
    (hmeas : ∀ n : ℕ, Measurable (g n))
    (hintM : ∀ n : ℕ, Integrable (g n)
      ((volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))))).prod
        (volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (n + 1))))))
    (hzero : ∀ n : ℕ, ∀ x_n ∈ Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))),
      ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ (n + 1)), g n (x_n, y_n) = 0)
    (hbdd : ∀ n : ℕ, BddAbove ((fun x_n : ℝ ↦
      ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ (n + 1)), |g n (x_n, y_n)|) ''
      Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))))
    (hsummable : Summable (fun n : ℕ ↦ fiberL1SupNorm (n + 1) (g n))) :
    let μ_M := (volume.restrict (Set.Ico 0 1)).prod (volume.restrict (Set.Ico 0 1))
    let f := fun q ↦ ∑' n : ℕ, g n (levelRectInv (n + 1) q)
    Integrable f μ_M ∧ ∫ q, f q ∂μ_M = 0 := by
  intro μ_M f
  let fn : ℕ → ℝ × ℝ → ℝ := fun n q ↦ g n (levelRectInv (n + 1) q)
  have hfn_meas : ∀ n : ℕ, Measurable (fn n) := fun n ↦
    (hmeas n).comp (levelRectInv_measurable (n + 1))
  have hae_rect : ∀ n : ℕ, ∀ᵐ z ∂
      ((volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))))).prod
        (volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (n + 1))))),
      z ∈ odometerRectFullDomain (n + 1) := fun n ↦ by
    have hx : ∀ᵐ x ∂(volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))))),
        x ∈ odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) := by
      rw [ae_restrict_iff' measurableSet_Ico]
      filter_upwards [compl_mem_ae_iff.mpr volume_Ico_diff_odometerFullDomain] with x hx hx_ico
      refine ⟨?_, hx_ico⟩; by_contra hnot
      exact hx ⟨⟨hx_ico.1, lt_of_lt_of_le hx_ico.2
        (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))⟩, hnot⟩
    exact (Measure.quasiMeasurePreserving_fst.ae hx).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ico))
  have hfn_int : ∀ n : ℕ, Integrable (fn n) μ_M := fun n ↦ by
    have hmp := levelRectCoord_measurePreserving (n + 1)
    dsimp only [μ_M]
    rw [← hmp.map_eq]
    have hpull_ae : (fun z : ℝ × ℝ ↦ fn n (levelRectCoord (n + 1) z)) =ᵐ[
        (volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))))).prod
          (volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (n + 1))))] g n := by
      filter_upwards [hae_rect n] with z hz
      dsimp only [fn]; rw [levelRectInv_levelRectCoord hz]
    exact (integrable_map_measure
      (hmp.map_eq.symm ▸ (hfn_meas n).aestronglyMeasurable)
      hmp.measurable.aemeasurable).mpr ((hintM n).congr hpull_ae.symm)
  have hfiber_int : ∀ (n : ℕ) {ψ : ℝ × ℝ → ℝ}, Measurable ψ →
      Integrable ψ ((volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))))).prod
        (volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (n + 1))))) →
      ∫ q, ψ (levelRectInv (n + 1) q) ∂μ_M =
        ∫ x, (∫ y in (0 : ℝ)..((2 : ℝ) ^ (n + 1)), ψ (x, y))
          ∂(volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))))) := fun n {ψ} hψ hintψ ↦ by
    have hmp := levelRectCoord_measurePreserving (n + 1)
    have hid : ∫ q, ψ (levelRectInv (n + 1) q) ∂μ_M =
        ∫ z, ψ (levelRectInv (n + 1) (levelRectCoord (n + 1) z)) ∂
          ((volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))))).prod
            (volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (n + 1))))) := by
      dsimp only [μ_M]
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ (hψ.comp (levelRectInv_measurable (n + 1))).aestronglyMeasurable)]
    rw [hid, integral_congr_ae ((hae_rect n).mono fun z hz ↦
      congrArg ψ (levelRectInv_levelRectCoord hz)), integral_prod _ hintψ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (pow_pos (by norm_num) (n + 1)).le]
  have hfn_norm_le : ∀ n : ℕ, ∫ q, ‖fn n q‖ ∂μ_M ≤ fiberL1SupNorm (n + 1) (g n) := fun n ↦ by
    let μ_x := volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))))
    rw [hfiber_int n (hmeas n).norm (hintM n).norm]
    have : IsFiniteMeasure μ_x := ⟨by
      dsimp [μ_x]; rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
    have hint_outer : Integrable (fun x ↦ ∫ y in (0 : ℝ)..((2 : ℝ) ^ (n +
      1)), ‖g n (x, y)‖) μ_x := by
      have ho := (hintM n).norm.integral_prod_left
      refine ho.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (pow_pos (by norm_num) (n + 1)).le]
    have hmono : ∫ x, (∫ y in (0 : ℝ)..((2 : ℝ) ^ (n + 1)), ‖g n (x, y)‖) ∂μ_x ≤
        ∫ _ : ℝ, fiberL1SupNorm (n + 1) (g n) ∂μ_x := by
      refine integral_mono_ae hint_outer (integrable_const _) ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ico]
      exact Filter.Eventually.of_forall fun x hx ↦ by
        simpa only [Real.norm_eq_abs] using
          fiber_abs_integral_le_fiberL1SupNorm (n + 1) (g n) (hbdd n) hx
    refine hmono.trans ?_
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal (zpow_nonneg (by norm_num) _), smul_eq_mul]
    have hz1 : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    nlinarith [fiberL1SupNorm_nonneg (n + 1) (g n) (hbdd n)]
  have hnorm_sum : Summable (fun n : ℕ ↦ ∫ q, ‖fn n q‖ ∂μ_M) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hfn_norm_le hsummable
  have hfn_mean : ∀ n : ℕ, ∫ q, fn n q ∂μ_M = 0 := fun n ↦ by
    rw [hfiber_int n (hmeas n) (hintM n)]
    refine integral_eq_zero_of_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ico]
    exact Filter.Eventually.of_forall fun x hx ↦ hzero n x hx
  have hf_int : Integrable f μ_M := by
    refine ⟨(Measurable.tsum hfn_meas).aestronglyMeasurable, ?_⟩
    have hsum_lt : ∑' n : ℕ, ∫⁻ q, ‖fn n q‖ₑ ∂μ_M < ⊤ := by
      simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hfn_int _)]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        hnorm_sum]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt ((lintegral_mono fun q ↦ eNorm_tsum_le_tsum_eNorm).trans_eq
      (lintegral_tsum fun n ↦ (hfn_meas n).eNorm.aemeasurable)) hsum_lt
  refine ⟨hf_int, ?_⟩
  dsimp only [f]
  rw [← integral_tsum_of_summable_integral_norm hfn_int hnorm_sum]
  simp [hfn_mean]

/-! ### Non-Trivial Witness for Theorem 2.1 -/

/-- A concrete level-decomposed function satisfying all hypotheses of Theorem 2.1 with
strictly positive total fiber norm `2`. -/
noncomputable def odometerFlowWitness : ℕ → ℝ × ℝ → ℝ
  | 0, q => by
      classical
      exact if q.1 ∈ Set.Ico (0 : ℝ) ((2 : ℝ) ^ (-(1 : ℤ))) then
        if q.2 ∈ Set.Ico (0 : ℝ) 1 then 1 else if q.2 ∈ Set.Ico (1 : ℝ) 2 then -1 else 0
      else 0
  | _ + 1, _ => 0

private noncomputable def twoStepFn (c₁ c₂ : ℝ) (y : ℝ) : ℝ := by
  classical
  exact if y ∈ Set.Ico (0 : ℝ) 1 then c₁ else if y ∈ Set.Ico (1 : ℝ) 2 then c₂ else 0

private lemma twoStepFn_intervalIntegrable (c₁ c₂ : ℝ) :
    IntervalIntegrable (twoStepFn c₁ c₂) volume 0 2 := by
  refine IntervalIntegrable.trans (b := (1 : ℝ)) ?_ ?_
  · refine (intervalIntegrable_const (c := c₁)).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with y hy1 hy
    rw [Set.uIoc_of_le zero_le_one] at hy
    simp [twoStepFn, Set.mem_Ico.mpr ⟨hy.1.le, lt_of_le_of_ne hy.2 hy1⟩]
  · refine (intervalIntegrable_const (c := c₂)).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (2 : ℝ))] with y hy2 hy
    rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hy
    have hn1 : y ∉ Set.Ico (0 : ℝ) 1 := fun h ↦ not_lt_of_ge hy.1.le h.2
    simp [twoStepFn, hn1, Set.mem_Ico.mpr ⟨hy.1.le, lt_of_le_of_ne hy.2 hy2⟩]

private lemma twoStepFn_integral (c₁ c₂ : ℝ) :
    ∫ y in (0 : ℝ)..2, twoStepFn c₁ c₂ y = c₁ + c₂ := by
  have hint := twoStepFn_intervalIntegrable c₁ c₂
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_subinterval hint le_rfl zero_le_one (by norm_num))
    (intervalIntegrable_subinterval hint zero_le_one (by norm_num) le_rfl),
    integral_congr_Ioo zero_le_one (f₂ := fun _ ↦ c₁)
      (fun y hy ↦ by simp [twoStepFn, Set.mem_Ico.mpr ⟨hy.1.le, hy.2⟩]),
    integral_congr_Ioo (by norm_num : (1 : ℝ) ≤ 2) (f₂ := fun _ ↦ c₂) (fun y hy ↦ by
      have hn1 : y ∉ Set.Ico (0 : ℝ) 1 := fun h ↦ not_lt_of_ge hy.1.le h.2
      simp [twoStepFn, hn1, Set.mem_Ico.mpr ⟨hy.1.le, hy.2⟩])]; simp; norm_num

private lemma odometerFlowWitness_zero_eq {x_n : ℝ}
    (hx : x_n ∈ Set.Ico 0 ((2 : ℝ) ^ (-((1 : ℕ) : ℤ)))) :
    (fun y_n ↦ odometerFlowWitness 0 (x_n, y_n)) = twoStepFn 1 (-1) := by
  have hx' : x_n ∈ Set.Ico (0 : ℝ) ((2 : ℝ) ^ (-(1 : ℤ))) := by simpa using hx
  ext y_n; simp only [odometerFlowWitness, twoStepFn, hx', ↓reduceIte]

theorem odometerFlowWitness_intervalIntegrable (n : ℕ)
    {x_n : ℝ} (hx : x_n ∈ Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))) :
    IntervalIntegrable (fun y_n ↦ odometerFlowWitness n (x_n, y_n))
      volume 0 ((2 : ℝ) ^ (n + 1)) := by
  rcases n with _ | n
  · simpa [odometerFlowWitness_zero_eq hx] using twoStepFn_intervalIntegrable 1 (-1)
  · simp [odometerFlowWitness]

theorem odometerFlowWitness_integral_zero (n : ℕ)
    {x_n : ℝ} (hx : x_n ∈ Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))) :
    ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ (n + 1)), odometerFlowWitness n (x_n, y_n) = 0 := by
  rcases n with _ | n
  · simp only [Nat.zero_add, pow_one, odometerFlowWitness_zero_eq hx, twoStepFn_integral]; ring
  · simp [odometerFlowWitness]

private lemma odometerFlowWitness_image (n : ℕ) :
    ((fun x_n : ℝ ↦ ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ (n + 1)),
      |odometerFlowWitness n (x_n, y_n)|) ''
      Set.Ico (0 : ℝ) ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))) = if n = 0 then {2} else {0} := by
  have h0_mem : (0 : ℝ) ∈ Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) :=
    ⟨le_rfl, zpow_pos (by norm_num) _⟩
  rcases n with _ | m
  · have hval (x_n : ℝ) (hx : x_n ∈ Set.Ico (0 : ℝ) ((2 : ℝ) ^ (-((1 : ℕ) : ℤ)))) :
        ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ (1 : ℕ)), |odometerFlowWitness 0 (x_n, y_n)| = 2 := by
      have hfun : (fun y_n ↦ |odometerFlowWitness 0 (x_n, y_n)|) = twoStepFn 1 1 := by
        ext y_n; simp only [congrFun (odometerFlowWitness_zero_eq hx) y_n, twoStepFn]
        split_ifs <;> norm_num
      simp only [pow_one, hfun, twoStepFn_integral]; norm_num
    ext r; simp only [↓reduceIte, Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨x_n, hx, h⟩ ↦ h ▸ hval x_n hx, fun h ↦ ⟨0, h0_mem, h ▸ hval 0 h0_mem⟩⟩
  · ext r; simp only [Nat.succ_ne_zero, ↓reduceIte, Set.mem_image, Set.mem_singleton_iff,
      odometerFlowWitness, abs_zero, intervalIntegral.integral_zero]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, h0_mem, h.symm⟩⟩

theorem odometerFlowWitness_fiberL1SupNorm_zero :
    fiberL1SupNorm 1 (odometerFlowWitness 0) = 2 := by
  rw [fiberL1SupNorm, show ((fun x_n : ℝ ↦ ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ (1 : ℕ)),
      |odometerFlowWitness 0 (x_n, y_n)|) ''
      Set.Ico (0 : ℝ) ((2 : ℝ) ^ (-((1 : ℕ) : ℤ)))) = {2} by
    simpa using odometerFlowWitness_image 0, csSup_singleton]

theorem odometerFlowWitness_fiberL1SupNorm_succ (n : ℕ) :
    fiberL1SupNorm (n + 2) (odometerFlowWitness (n + 1)) = 0 := by
  rw [fiberL1SupNorm, show ((fun x_n : ℝ ↦ ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ (n + 2)),
      |odometerFlowWitness (n + 1) (x_n, y_n)|) ''
      Set.Ico (0 : ℝ) ((2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)))) = {0} by
    simpa [Nat.add_assoc] using odometerFlowWitness_image (n + 1), csSup_singleton]

theorem odometerFlowWitness_tsum_eq_two :
    ∑' n : ℕ, fiberL1SupNorm (n + 1) (odometerFlowWitness n) = 2 := by
  rw [tsum_eq_single 0]
  · exact odometerFlowWitness_fiberL1SupNorm_zero
  · intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact odometerFlowWitness_fiberL1SupNorm_succ m

theorem odometerFlowWitness_tsum_pos :
    0 < ∑' n : ℕ, fiberL1SupNorm (n + 1) (odometerFlowWitness n) := by
  rw [odometerFlowWitness_tsum_eq_two]; norm_num

private lemma odometerFlowWitness_measurable (n : ℕ) :
    Measurable (odometerFlowWitness n) := by
  rcases n with _ | m
  · have heq : odometerFlowWitness 0 = fun q : ℝ × ℝ ↦
        if q.1 ∈ Set.Ico (0 : ℝ) ((2 : ℝ) ^ (-(1 : ℤ))) then
          if q.2 ∈ Set.Ico (0 : ℝ) 1 then (1 : ℝ)
          else if q.2 ∈ Set.Ico (1 : ℝ) 2 then (-1 : ℝ) else 0
        else 0 := by ext q; simp [odometerFlowWitness]
    rw [heq]
    exact Measurable.ite (measurable_fst measurableSet_Ico)
      (Measurable.ite (measurable_snd measurableSet_Ico) measurable_const
        (Measurable.ite (measurable_snd measurableSet_Ico) measurable_const measurable_const))
      measurable_const
  · have heq : odometerFlowWitness (m + 1) = fun _ : ℝ × ℝ ↦ (0 : ℝ) := by
      ext q; simp [odometerFlowWitness]
    rw [heq]; exact measurable_const

private lemma odometerFlowWitness_integrable (n : ℕ) :
    Integrable (odometerFlowWitness n)
      ((volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))))).prod
        (volume.restrict (Set.Ico 0 ((2 : ℝ) ^ (n + 1))))) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) ((2 : ℝ) ^ (n + 1)))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound (odometerFlowWitness_measurable n).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs]; rcases n with _ | m
  · simp only [odometerFlowWitness]; split_ifs <;> norm_num
  · simp [odometerFlowWitness]

private lemma odometerFlowWitness_bddAbove (n : ℕ) :
    BddAbove ((fun x_n : ℝ ↦
      ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ (n + 1)), |odometerFlowWitness n (x_n, y_n)|) ''
      Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))) := by
  rw [odometerFlowWitness_image n]; split_ifs <;> exact bddAbove_singleton

private lemma odometerFlowWitness_summable :
    Summable (fun n : ℕ ↦ fiberL1SupNorm (n + 1) (odometerFlowWitness n)) :=
  summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_singleton.not.mp hn)
    exact odometerFlowWitness_fiberL1SupNorm_succ m

theorem odometerFlowWitness_maximum_rate {t : ℝ} (ht : 0 < t)
    {p : ℝ × ℝ} (hp : p ∈ odometerPhaseFullDomain) :
    |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow
        (fun q ↦ ∑' n : ℕ, odometerFlowWitness n (levelRectInv (n + 1) q)) t p| ≤ 4 / t := by
  have hmain := odometerFlow_uniform_maximum_rate odometerFlowWitness
    odometerFlowWitness_intervalIntegrable odometerFlowWitness_integral_zero
    odometerFlowWitness_bddAbove odometerFlowWitness_summable ht hp
  rwa [odometerFlowWitness_tsum_eq_two, show 2 * (2 : ℝ) = 4 by norm_num] at hmain

/-- Joint verification that `odometerFlowWitness` satisfies all integrability, zero-fiber-mean,
boundedness, and summability hypotheses of `odometerFlow_zeroMean_of_measurable`, hence is
integrable on `M = [0, 1) × [0, 1)` with zero spatial integral. -/
theorem odometerFlowWitness_zeroMean :
    let μ_M := (volume.restrict (Set.Ico 0 1)).prod (volume.restrict (Set.Ico 0 1))
    let f := fun q ↦ ∑' n : ℕ, odometerFlowWitness n (levelRectInv (n + 1) q)
    Integrable f μ_M ∧ ∫ q, f q ∂μ_M = 0 :=
  odometerFlow_zeroMean_of_measurable odometerFlowWitness
    odometerFlowWitness_measurable odometerFlowWitness_integrable
    odometerFlowWitness_integral_zero odometerFlowWitness_bddAbove odometerFlowWitness_summable

/-- Section 2 (`arXiv:2601.21404`, L96): for a zero-mean integrable observable depending only on
the vertical coordinate `y ∈ UnitAddCircle`, the Birkhoff averages along `odometerSpecialFlow`
reduce to those of the unit-circle translation flow and decay at rate `O(1 / t)` everywhere on
`[0, 1) × [0, 1)`. -/
theorem odometerSpecialFlow_birkhoffAverage_of_snd_le {h : UnitAddCircle → ℝ}
    (hh : Integrable h volume) (hmean : ∫ y : UnitAddCircle, h y = 0)
    {t : ℝ} (ht : 0 < t) {p : ℝ × ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) :
    |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow
      (fun q ↦ h (q.2 : UnitAddCircle)) t p| ≤ (∫ y : UnitAddCircle, |h y|) / t := by
  have hcongr : MeasureTheory.flowBirkhoffAverage odometerSpecialFlow
      (fun q ↦ h (q.2 : UnitAddCircle)) t p =
      MeasureTheory.flowBirkhoffAverage MeasureTheory.circleTranslationFlow h t
        (p.2 : UnitAddCircle) := by
    rw [MeasureTheory.flowBirkhoffAverage_def, MeasureTheory.flowOrbitalIntegral_def,
      MeasureTheory.flowBirkhoffAverage_def, MeasureTheory.flowOrbitalIntegral_def]
    congr 1; refine integral_congr_Ioo ht.le fun s hs ↦ ?_
    rw [odometerSpecialFlow_eq_of_nonneg hs.1.le hp.2, MeasureTheory.circleTranslationFlow_apply,
      ← QuotientAddGroup.mk_add]
    exact congrArg h (QuotientAddGroup.eq_iff_sub_mem.mpr
      ⟨-(⌊p.2 + s⌋₊ : ℤ), by simp [zsmul_eq_mul]⟩)
  rw [hcongr]
  exact abs_circleTranslationFlow_birkhoffAverage_le hh hmean ht (p.2 : UnitAddCircle)

/-- **Theorem 2.1** for any observable `f : ℝ × ℝ → ℝ` agreeing with the level
series `∑' n, g n (levelRectInv (n + 1) q)` on the full-measure invariant domain
`odometerPhaseFullDomain`. -/
theorem odometerFlow_uniform_maximum_rate_of_eqOn (f : ℝ × ℝ → ℝ) (g : ℕ → ℝ × ℝ → ℝ)
    (heq : ∀ q ∈ odometerPhaseFullDomain, f q = ∑' n : ℕ, g n (levelRectInv (n + 1) q))
    (hint : ∀ (n : ℕ), ∀ x_n ∈ Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))),
      IntervalIntegrable (fun y_n ↦ g n (x_n, y_n)) volume 0 ((2 : ℝ) ^ (n + 1)))
    (hzero : ∀ (n : ℕ), ∀ x_n ∈ Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))),
      ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ (n + 1)), g n (x_n, y_n) = 0)
    (hbdd : ∀ (n : ℕ), BddAbove ((fun x_n : ℝ ↦
      ∫ y_n in (0 : ℝ)..((2 : ℝ) ^ (n + 1)), |g n (x_n, y_n)|) ''
      Set.Ico 0 ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)))))
    (hsummable : Summable (fun n : ℕ ↦ fiberL1SupNorm (n + 1) (g n)))
    {t : ℝ} (ht : 0 < t) {p : ℝ × ℝ} (hp : p ∈ odometerPhaseFullDomain) :
    |MeasureTheory.flowBirkhoffAverage odometerSpecialFlow f t p| ≤
      (2 * ∑' n : ℕ, fiberL1SupNorm (n + 1) (g n)) / t := by
  have hcongr : MeasureTheory.flowBirkhoffAverage odometerSpecialFlow f t p =
      MeasureTheory.flowBirkhoffAverage odometerSpecialFlow
        (fun q ↦ ∑' n : ℕ, g n (levelRectInv (n + 1) q)) t p := by
    rw [MeasureTheory.flowBirkhoffAverage_def, MeasureTheory.flowOrbitalIntegral_def,
      MeasureTheory.flowBirkhoffAverage_def, MeasureTheory.flowOrbitalIntegral_def]
    congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    exact heq _ ((odometerSpecialFlow_mem_phaseFullDomain_iff s p).mpr hp.1)
  rw [hcongr]
  exact odometerFlow_uniform_maximum_rate g hint hzero hbdd hsummable ht hp

end Papers.arxiv_2601_21404
