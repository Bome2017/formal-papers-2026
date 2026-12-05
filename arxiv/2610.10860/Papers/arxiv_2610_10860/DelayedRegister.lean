module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan A. Judd, Amedeo Roberto Esposito,
   "On the Impossibility of Estimating the Average Mixing Time", arXiv:2610.10860,
   https://arxiv.org/abs/2610.10860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SymmetricScaling
public import Papers.arxiv_2610_10860.BinomialInverse

import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Delayed-Register Chain Lower Bound

Formalization of the Delayed-Register Chain section of `arXiv:2610.10860` (`sec:dr-chain`,
`subsec:register-proof`, `lem:delayed-register-kernel`, `lem:dr-pre-flush-block-formulas`,
`lem:delayed-register-mixing-scales`, `eq:register-path-kl-bound`, `thm:register-lower`, and
`rem:confidence-log-refinement`), proved unconditionally under standard Lean axioms.
-/

public section

open scoped BigOperators Matrix
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_10860

/-! ### 1. State space, uniform law, and delayed-register kernel -/

section Definitions

/-- Delayed-register state space $\mathcal{X}_k = \{-1, +1\}^k$ (`true` = $+1$, `false` = $-1$).
-/
abbrev DelayedRegisterState (k : ℕ) : Type := Fin k → Bool

theorem card_delayedRegisterState (k : ℕ) :
    Fintype.card (DelayedRegisterState k) = 2 ^ k := by
  simp

/-- Uniform distribution $U_k(x) = 2^{-k}$ on `Fin k → Bool`. -/
noncomputable def uniformRegister (k : ℕ) : (Fin k → Bool) → ℝ :=
  fun _ ↦ (2 : ℝ) ^ (-(k : ℤ))

lemma uniformRegister_def (k : ℕ) :
    uniformRegister k = fun _ : Fin k → Bool ↦ (2 : ℝ) ^ (-(k : ℤ)) := by
  ext x
  rw [uniformRegister]

@[simp, grind =]
lemma uniformRegister_apply (k : ℕ) (x : Fin k → Bool) :
    uniformRegister k x = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [uniformRegister_def]

lemma uniformRegister_nonneg (k : ℕ) (x : Fin k → Bool) : 0 ≤ uniformRegister k x := by
  rw [uniformRegister_apply]; positivity

/-- `uniformRegister k` is a probability distribution on `Fin k → Bool`. -/
theorem isProbDist_uniformRegister (k : ℕ) : IsProbDist (uniformRegister k) := by
  refine ⟨uniformRegister_nonneg k, ?_⟩
  simp only [uniformRegister_apply, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast]
  have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

/-- Delayed-register transition matrix $P_{k,a}^{\mathrm{dr}}$ (`eq:register-kernel`). -/
noncomputable def delayedRegisterMatrix (k : ℕ) (a : ℝ) :
    Matrix (Fin k → Bool) (Fin k → Bool) ℝ :=
  if hk : 1 ≤ k then
    Matrix.of fun x y ↦
      if ∀ i : Fin (k - 1), y ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩ then
        if x ⟨0, hk⟩ = y ⟨k - 1, by omega⟩ then (1 + a) / 2 else (1 - a) / 2
      else 0
  else 1

lemma delayedRegisterMatrix_def (k : ℕ) (a : ℝ) :
    delayedRegisterMatrix k a =
      if hk : 1 ≤ k then
        Matrix.of fun x y ↦
          if ∀ i : Fin (k - 1), y ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩ then
            if x ⟨0, hk⟩ = y ⟨k - 1, by omega⟩ then (1 + a) / 2 else (1 - a) / 2
          else 0
      else 1 := by
  rw [delayedRegisterMatrix]

@[simp, grind =]
lemma delayedRegisterMatrix_apply {k : ℕ} (hk : 1 ≤ k) (a : ℝ) (x y : Fin k → Bool) :
    delayedRegisterMatrix k a x y =
      if ∀ i : Fin (k - 1), y ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩ then
        if x ⟨0, hk⟩ = y ⟨k - 1, by omega⟩ then (1 + a) / 2 else (1 - a) / 2
      else 0 := by
  simp [delayedRegisterMatrix_def, hk]

@[simp, grind =]
lemma delayedRegisterMatrix_zero_eq_one (a : ℝ) :
    delayedRegisterMatrix 0 a = 1 := by
  simp [delayedRegisterMatrix_def]

end Definitions

/-! ### 2. Shift-and-Hadamard symmetry and kernel properties (`lem:delayed-register-kernel`) -/

section KernelAndSymmetry

private def shiftAppend {k : ℕ} (_hk : 1 ≤ k) (x : Fin k → Bool) (z : Bool) : Fin k → Bool :=
  fun i ↦ if hi : i.1 + 1 < k then x ⟨i.1 + 1, hi⟩ else z

private lemma shiftAppend_prefix {k : ℕ} (hk : 1 ≤ k) (x : Fin k → Bool) (z : Bool)
    (i : Fin (k - 1)) :
    shiftAppend hk x z ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩ := by
  simp [shiftAppend, show i.1 + 1 < k by omega]

private lemma shiftAppend_last {k : ℕ} (hk : 1 ≤ k) (x : Fin k → Bool) (z : Bool) :
    shiftAppend hk x z ⟨k - 1, by omega⟩ = z := by
  simp [shiftAppend, show ¬ (k - 1 + 1 < k) by omega]

private lemma eq_shiftAppend_iff {k : ℕ} (hk : 1 ≤ k) (x y : Fin k → Bool) :
    (∀ i : Fin (k - 1), y ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩) ↔
      y = shiftAppend hk x (y ⟨k - 1, by omega⟩) := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun hy i ↦ by rw [hy, shiftAppend_prefix]⟩
  have hi_lt : i.1 < k := i.2
  by_cases hi : i.1 + 1 < k
  · simpa [shiftAppend, hi] using h ⟨i.1, by omega⟩
  · have hik : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hik, shiftAppend_last]

private def prependShift {k : ℕ} (_hk : 1 ≤ k) (σ : Bool) (y : Fin k → Bool) : Fin k → Bool :=
  fun i ↦ if hi : i.1 = 0 then σ else y ⟨i.1 - 1, by omega⟩

private lemma prependShift_zero {k : ℕ} (hk : 1 ≤ k) (σ : Bool) (y : Fin k → Bool) :
    prependShift hk σ y ⟨0, hk⟩ = σ := by
  simp [prependShift]

private lemma prependShift_succ {k : ℕ} (hk : 1 ≤ k) (σ : Bool) (y : Fin k → Bool)
    (i : Fin (k - 1)) :
    prependShift hk σ y ⟨i.1 + 1, by omega⟩ = y ⟨i.1, by omega⟩ := by
  simp [prependShift]

private lemma eq_prependShift_iff {k : ℕ} (hk : 1 ≤ k) (x y : Fin k → Bool) :
    (∀ i : Fin (k - 1), y ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩) ↔
      x = prependShift hk (x ⟨0, hk⟩) y := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun hx i ↦ by rw [hx, prependShift_succ]⟩
  have hi_lt : i.1 < k := i.2
  by_cases hi : i.1 = 0
  · have hi0 : i = ⟨0, hk⟩ := Fin.ext hi
    subst hi0
    simp [prependShift]
  · simp only [prependShift, hi, ↓reduceDIte]
    have hx := (h ⟨i.1 - 1, by omega⟩).symm
    have hmk : (⟨i.1 - 1 + 1, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
    rwa [hmk] at hx

private lemma sum_shiftAppend_mul {k : ℕ} (hk : 1 ≤ k) (a : ℝ) (x : Fin k → Bool)
    (g : (Fin k → Bool) → ℝ) :
    ∑ y : Fin k → Bool, delayedRegisterMatrix k a x y * g y =
      ((1 + a) / 2) * g (shiftAppend hk x (x ⟨0, hk⟩)) +
      ((1 - a) / 2) * g (shiftAppend hk x (!(x ⟨0, hk⟩))) := by
  set yT := shiftAppend hk x (x ⟨0, hk⟩)
  set yF := shiftAppend hk x (!(x ⟨0, hk⟩))
  have hne : yT ≠ yF := fun h ↦ by
    have h0 := congr_fun h ⟨k - 1, by omega⟩
    dsimp only [yT, yF] at h0
    rw [shiftAppend_last, shiftAppend_last] at h0
    cases hx : x ⟨0, hk⟩ <;> simp [hx] at h0
  have hsupp : ∀ y ∈ (Finset.univ : Finset (Fin k → Bool)),
      y ∉ ({yT, yF} : Finset (Fin k → Bool)) →
        delayedRegisterMatrix k a x y * g y = 0 := by
    intro y _ hy
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    have hno : ¬ ∀ i : Fin (k - 1), y ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩ := fun hshift ↦ by
      rw [eq_shiftAppend_iff hk x y] at hshift
      by_cases hyl : y ⟨k - 1, by omega⟩ = x ⟨0, hk⟩
      · exact hy.1 (hshift.trans (congr_arg (shiftAppend hk x) hyl))
      · have hnot : y ⟨k - 1, by omega⟩ = !(x ⟨0, hk⟩) := by
          cases hyk : y ⟨k - 1, by omega⟩ <;> cases hx0 : x ⟨0, hk⟩ <;> simp [hyk, hx0] at hyl ⊢
        exact hy.2 (hshift.trans (congr_arg (shiftAppend hk x) hnot))
    simp [delayedRegisterMatrix_apply hk, hno]
  rw [← Finset.sum_subset (Finset.subset_univ ({yT, yF} : Finset (Fin k → Bool))) hsupp,
    Finset.sum_pair hne]
  have hpT : delayedRegisterMatrix k a x yT = (1 + a) / 2 := by
    simp [delayedRegisterMatrix_apply hk, yT, shiftAppend_prefix, shiftAppend_last]
  have hpF : delayedRegisterMatrix k a x yF = (1 - a) / 2 := by
    have hne_last : x ⟨0, hk⟩ ≠ yF ⟨k - 1, by omega⟩ := by
      dsimp only [yF]; rw [shiftAppend_last]; cases x ⟨0, hk⟩ <;> decide
    simp [delayedRegisterMatrix_apply hk, yF, shiftAppend_prefix, hne_last]
  rw [hpT, hpF]

private lemma sum_mul_prependShift {k : ℕ} (hk : 1 ≤ k) (a : ℝ) (y : Fin k → Bool)
    (f : (Fin k → Bool) → ℝ) :
    ∑ x : Fin k → Bool, f x * delayedRegisterMatrix k a x y =
      ∑ σ : Bool, f (prependShift hk σ y) *
        (if σ = y ⟨k - 1, by omega⟩ then (1 + a) / 2 else (1 - a) / 2) := by
  set xT := prependShift hk true y
  set xF := prependShift hk false y
  have hne : xT ≠ xF := fun h ↦ by
    have h0 := congr_fun h ⟨0, hk⟩
    dsimp only [xT, xF] at h0
    rw [prependShift_zero, prependShift_zero] at h0
    simp at h0
  have hsupp : ∀ x ∈ (Finset.univ : Finset (Fin k → Bool)),
      x ∉ ({xT, xF} : Finset (Fin k → Bool)) →
        f x * delayedRegisterMatrix k a x y = 0 := by
    intro x _ hx
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hno : ¬ ∀ i : Fin (k - 1), y ⟨i.1, by omega⟩ = x ⟨i.1 + 1, by omega⟩ := fun hshift ↦ by
      rw [eq_prependShift_iff hk x y] at hshift
      cases hx0 : x ⟨0, hk⟩
      · exact hx.2 (hshift.trans (by simp [xF, hx0]))
      · exact hx.1 (hshift.trans (by simp [xT, hx0]))
    simp [delayedRegisterMatrix_apply hk, hno]
  rw [← Finset.sum_subset (Finset.subset_univ ({xT, xF} : Finset (Fin k → Bool))) hsupp,
    Finset.sum_pair hne, Fintype.sum_bool]
  have hp (σ : Bool) : delayedRegisterMatrix k a (prependShift hk σ y) y =
      if σ = y ⟨k - 1, by omega⟩ then (1 + a) / 2 else (1 - a) / 2 := by
    simp [delayedRegisterMatrix_apply hk, prependShift_succ, prependShift_zero]
  rw [hp true, hp false]

private def regMul {k : ℕ} (u w : Fin k → Bool) : Fin k → Bool :=
  fun i ↦ (u i == w i)

private lemma regMul_self_cancel {k : ℕ} (u w : Fin k → Bool) :
    regMul (regMul u w) w = u := by
  ext i; simp only [regMul]; cases u i <;> cases w i <;> rfl

private lemma regMul_allTrue {k : ℕ} (w : Fin k → Bool) :
    regMul (fun _ ↦ true) w = w := by
  ext i; simp only [regMul]; cases w i <;> rfl

private lemma regMul_eq_iff {k : ℕ} (u v w : Fin k → Bool) :
    regMul u w = regMul v w ↔ u = v :=
  ⟨fun h ↦ by simpa [regMul_self_cancel] using congr_arg (fun z ↦ regMul z w) h,
   fun h ↦ h ▸ rfl⟩

private def regRot {k : ℕ} (hk : 1 ≤ k) (w : Fin k → Bool) : Fin k → Bool :=
  fun i ↦ if hi : i.1 + 1 < k then w ⟨i.1 + 1, hi⟩ else w ⟨0, hk⟩

private lemma delayedRegisterMatrix_regMul_regRot {k : ℕ} (hk : 1 ≤ k) (a : ℝ)
    (u v w : Fin k → Bool) :
    delayedRegisterMatrix k a (regMul u w) (regMul v (regRot hk w)) =
      delayedRegisterMatrix k a u v := by
  rw [delayedRegisterMatrix_apply hk, delayedRegisterMatrix_apply hk]
  have hshift :
      (∀ i : Fin (k - 1),
        regMul v (regRot hk w) ⟨i.1, by omega⟩ = regMul u w ⟨i.1 + 1, by omega⟩) ↔
      (∀ i : Fin (k - 1), v ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩) := by
    refine forall_congr' fun i ↦ ?_
    simp only [regMul, regRot, show i.1 + 1 < k by omega, ↓reduceDIte]
    cases v ⟨i.1, by omega⟩ <;> cases u ⟨i.1 + 1, by omega⟩ <;>
      cases w ⟨i.1 + 1, by omega⟩ <;> decide
  have hlast :
      (regMul u w ⟨0, hk⟩ = regMul v (regRot hk w) ⟨k - 1, by omega⟩) ↔
      (u ⟨0, hk⟩ = v ⟨k - 1, by omega⟩) := by
    simp only [regMul, regRot, show ¬ (k - 1 + 1 < k) by omega, ↓reduceDIte]
    cases u ⟨0, hk⟩ <;> cases v ⟨k - 1, by omega⟩ <;> cases w ⟨0, hk⟩ <;> decide
  simp only [hshift, hlast]

private lemma delayedRegisterMatrix_pow_regMul_regRot {k : ℕ} (hk : 1 ≤ k) (a : ℝ) :
    ∀ (t : ℕ) (u v w : Fin k → Bool),
      ((delayedRegisterMatrix k a) ^ t) (regMul u w) (regMul v ((regRot hk)^[t] w)) =
        ((delayedRegisterMatrix k a) ^ t) u v
  | 0, u, v, w => by simp [pow_zero, Matrix.one_apply, regMul_eq_iff]
  | t + 1, u, v, w => by
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, Function.iterate_succ_apply']
    have hbij : Function.Bijective (fun z : Fin k → Bool ↦ regMul z ((regRot hk)^[t] w)) :=
      Function.Involutive.bijective fun z ↦ regMul_self_cancel z ((regRot hk)^[t] w)
    refine (Fintype.sum_bijective _ hbij _ _ fun z ↦ ?_).symm
    rw [delayedRegisterMatrix_pow_regMul_regRot hk a t u z w,
      delayedRegisterMatrix_regMul_regRot hk a z v ((regRot hk)^[t] w)]

private lemma tvDistVec_delayedRegisterMatrix_pow_eq_allTrue {k : ℕ} (hk : 1 ≤ k) (a : ℝ)
    (t : ℕ) (x : Fin k → Bool) :
    tvDistVec (((delayedRegisterMatrix k a) ^ t) x) (uniformRegister k) =
      tvDistVec (((delayedRegisterMatrix k a) ^ t) (fun _ ↦ true)) (uniformRegister k) := by
  rw [tvDistVec_apply, tvDistVec_apply]
  congr 1
  have hbij : Function.Bijective (fun v : Fin k → Bool ↦ regMul v ((regRot hk)^[t] x)) :=
    Function.Involutive.bijective fun v ↦ regMul_self_cancel v ((regRot hk)^[t] x)
  refine (Fintype.sum_bijective _ hbij _ _ fun v ↦ ?_).symm
  have hid : ((delayedRegisterMatrix k a) ^ t) x (regMul v ((regRot hk)^[t] x)) =
      ((delayedRegisterMatrix k a) ^ t) (fun _ ↦ true) v := by
    have hrot := delayedRegisterMatrix_pow_regMul_regRot hk a t (fun _ ↦ true) v x
    rwa [regMul_allTrue] at hrot
  rw [hid]
  simp [uniformRegister_apply]

/-- For every $k \ge 1$ and $t \in \mathbb{N}$, $\beta_a(t)$ equals the total variation distance
from the all-$+1$ initial state to $U_k$. -/
theorem betaMixingCoeff_delayedRegisterMatrix_eq_tvDistVec_allTrue {k : ℕ} (hk : 1 ≤ k)
    (a : ℝ) (t : ℕ) :
    betaMixingCoeff (delayedRegisterMatrix k a) (uniformRegister k) t =
      tvDistVec (((delayedRegisterMatrix k a) ^ t) (fun _ ↦ true)) (uniformRegister k) := by
  rw [betaMixingCoeff_def]
  simp_rw [tvDistVec_delayedRegisterMatrix_pow_eq_allTrue hk a t, ← sum_mul,
    (isProbDist_uniformRegister k).sum_eq_one, one_mul]

/-- Shift-and-Hadamard symmetry (`eq:register-worst-average-equality`):
$d_{\max}(t) = \beta_a(t)$ for all $t \in \mathbb{N}$. -/
theorem maxTvDist_delayedRegisterMatrix_eq_betaMixingCoeff {k : ℕ} (hk : 1 ≤ k)
    (a : ℝ) (t : ℕ) :
    (delayedRegisterMatrix k a).maxTvDist (uniformRegister k) t =
      betaMixingCoeff (delayedRegisterMatrix k a) (uniformRegister k) t := by
  rw [Matrix.maxTvDist_eq_sup', betaMixingCoeff_delayedRegisterMatrix_eq_tvDistVec_allTrue hk a t]
  simp_rw [tvDistVec_delayedRegisterMatrix_pow_eq_allTrue hk a t]
  exact Finset.sup'_const Finset.univ_nonempty _

private lemma delayedRegisterMatrix_pow_le {k : ℕ} (hk : 1 ≤ k) (a : ℝ) :
    ∀ {t : ℕ} (_ht : t ≤ k) (x y : Fin k → Bool),
      ((delayedRegisterMatrix k a) ^ t) x y =
        if ∀ i : Fin (k - t), y ⟨i.1, by omega⟩ = x ⟨i.1 + t, by omega⟩ then
          ∏ j : Fin t,
            if x ⟨j.1, by omega⟩ = y ⟨k - t + j.1, by omega⟩ then (1 + a) / 2 else (1 - a) / 2
        else 0
  | 0, _, x, y => by
    have hiff : (∀ i : Fin (k - 0), y ⟨i.1, by omega⟩ = x ⟨i.1 + 0, by omega⟩) ↔ x = y :=
      ⟨fun h ↦ funext fun i ↦ (h ⟨i.1, by omega⟩).symm, fun h i ↦ h ▸ rfl⟩
    rw [pow_zero, Matrix.one_apply, Fin.prod_univ_zero]
    split_ifs with h1 h2 h2 <;> simp_all
  | t + 1, ht1, x, y => by
    have ht : t ≤ k := by omega
    rw [pow_succ, Matrix.mul_apply, sum_mul_prependShift hk a y]
    simp_rw [delayedRegisterMatrix_pow_le hk a ht]
    have hsub (σ : Bool) :
        (∀ i : Fin (k - t),
          prependShift hk σ y ⟨i.1, by omega⟩ = x ⟨i.1 + t, by omega⟩) ↔
        (σ = x ⟨t, by omega⟩ ∧
          ∀ j : Fin (k - (t + 1)), y ⟨j.1, by omega⟩ = x ⟨j.1 + (t + 1), by omega⟩) := by
      constructor
      · intro h
        refine ⟨by simpa [prependShift] using h ⟨0, by omega⟩, fun j ↦ ?_⟩
        have hj := h ⟨j.1 + 1, by omega⟩
        simp only [prependShift, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel] at hj
        simpa [show j.1 + 1 + t = j.1 + (t + 1) by omega] using hj
      · rintro ⟨hσ, hrest⟩ i
        by_cases hi : i.1 = 0
        · simp [prependShift, hi, hσ]
        · simp only [prependShift, hi, ↓reduceDIte]
          have hj := hrest ⟨i.1 - 1, by omega⟩
          have h1 : (⟨i.1 - 1 + (t + 1), by omega⟩ : Fin k) = ⟨i.1 + t, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [h1] at hj
    by_cases hcond : ∀ j : Fin (k - (t + 1)), y ⟨j.1, by omega⟩ = x ⟨j.1 + (t + 1), by omega⟩
    · simp only [hcond]
      have hterm (σ : Bool) :
          (if ∀ i : Fin (k - t), prependShift hk σ y ⟨i.1, by omega⟩ = x ⟨i.1 + t, by omega⟩ then
            ∏ j : Fin t,
              if x ⟨j.1, by omega⟩ = prependShift hk σ y ⟨k - t + j.1, by omega⟩ then
                (1 + a) / 2
              else (1 - a) / 2
          else 0) * (if σ = y ⟨k - 1, by omega⟩ then (1 + a) / 2 else (1 - a) / 2) =
          if σ = x ⟨t, by omega⟩ then
            (∏ j : Fin t,
              if x ⟨j.1, by omega⟩ = y ⟨k - (t + 1) + j.1, by omega⟩ then
                (1 + a) / 2
              else (1 - a) / 2) *
            (if x ⟨t, by omega⟩ = y ⟨k - 1, by omega⟩ then (1 + a) / 2 else (1 - a) / 2)
          else 0 := by
        simp_rw [hsub, and_iff_left hcond]
        by_cases hσ : σ = x ⟨t, by omega⟩
        · subst hσ
          simp only [↓reduceIte]
          refine congrArg (· * _) (Finset.prod_congr rfl fun j _ ↦ ?_)
          have hkt : k - t ≠ 0 := by omega
          have hidx : (⟨k - t + j.1 - 1, by omega⟩ : Fin k) =
              ⟨k - (t + 1) + j.1, by omega⟩ := Fin.ext (by dsimp; omega)
          simp [prependShift, hkt, hidx]
        · simp [hσ]
      simp_rw [hterm, Fintype.sum_bool]
      have hlast : (⟨k - (t + 1) + t, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, hlast]
      cases x ⟨t, by omega⟩ <;> simp
    · simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hfalse : ¬ ∀ i : Fin (k - t),
          prependShift hk σ y ⟨i.1, by omega⟩ = x ⟨i.1 + t, by omega⟩ := by
        rw [hsub]; exact fun h ↦ hcond h.2
      simp [hfalse]

private lemma delayedRegisterMatrix_pow_k {k : ℕ} (hk : 1 ≤ k) (a : ℝ) (x y : Fin k → Bool) :
    ((delayedRegisterMatrix k a) ^ k) x y =
      ∏ j : Fin k, if x j = y j then (1 + a) / 2 else (1 - a) / 2 := by
  rw [delayedRegisterMatrix_pow_le hk a le_rfl x y]
  have htriv : ∀ i : Fin (k - k), y ⟨i.1, by omega⟩ = x ⟨i.1 + k, by omega⟩ :=
    fun i ↦ absurd i.2 (by omega)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd htriv h]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj2 : (⟨k - k + j.1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
  simp only [hj2]

/-- Entrywise lower bound on $(P_{k,a}^{\mathrm{dr}})^k$:
$(P_{k,a}^{\mathrm{dr}})^k(x, y) \ge ((1-a)/2)^k$ for all $x, y \in \mathcal{X}_k$. -/
theorem delayedRegisterMatrix_pow_k_ge {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha0 : 0 ≤ a) (_ha1 : a < 1) (x y : Fin k → Bool) :
    ((1 - a) / 2) ^ k ≤ ((delayedRegisterMatrix k a) ^ k) x y := by
  rw [delayedRegisterMatrix_pow_k hk a x y]
  calc ((1 - a) / 2) ^ k
      = ∏ _j : Fin k, ((1 - a) / 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ j : Fin k, if x j = y j then (1 + a) / 2 else (1 - a) / 2 := by
        gcongr with j
        split_ifs <;> linarith

/-- Entrywise strict positivity of $(P_{k,a}^{\mathrm{dr}})^k$ for $k \ge 1$ and $0 \le a < 1$. -/
theorem delayedRegisterMatrix_pow_k_pos {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (x y : Fin k → Bool) :
    0 < ((delayedRegisterMatrix k a) ^ k) x y :=
  lt_of_lt_of_le (pow_pos (by linarith) k) (delayedRegisterMatrix_pow_k_ge hk ha0 ha1 x y)

/-- Stochasticity of $P_{k,a}^{\mathrm{dr}}$ for $k \ge 1$ and $0 \le a < 1$. -/
theorem isStochasticMatrix_delayedRegisterMatrix {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) : IsStochasticMatrix (delayedRegisterMatrix k a) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [delayedRegisterMatrix_apply hk]; split_ifs <;> linarith
  · have hsum := sum_shiftAppend_mul hk a x (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at hsum; rw [hsum]; ring

/-- Stochasticity of $P_{k,a}^{\mathrm{dr}}$ for all $k \in \mathbb{N}$ and $0 \le a < 1$. -/
theorem isStochasticMatrix_delayedRegisterMatrix_all (k : ℕ) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) : IsStochasticMatrix (delayedRegisterMatrix k a) := by
  by_cases hk : 1 ≤ k
  · exact isStochasticMatrix_delayedRegisterMatrix hk ha0 ha1
  · have hk0 : k = 0 := by omega
    subst hk0; rw [delayedRegisterMatrix_zero_eq_one]
    exact ⟨fun i j ↦ by rw [Matrix.one_apply]; split_ifs <;> norm_num,
      fun i ↦ by simp [Matrix.one_apply, Subsingleton.elim _ i]⟩

/-- Column sums of $P_{k,a}^{\mathrm{dr}}$ equal $1$ for every $k \ge 1$ and $a \in \mathbb{R}$. -/
theorem col_sum_delayedRegisterMatrix {k : ℕ} (hk : 1 ≤ k) (a : ℝ) (y : Fin k → Bool) :
    ∑ x : Fin k → Bool, delayedRegisterMatrix k a x y = 1 := by
  have hsum := sum_mul_prependShift hk a y (fun _ ↦ (1 : ℝ))
  simp only [one_mul] at hsum
  rw [hsum, Fintype.sum_bool]
  cases y ⟨k - 1, by omega⟩ <;> simp <;> ring

/-- Double stochasticity of $P_{k,a}^{\mathrm{dr}}$ for $k \ge 1$ and $0 \le a < 1$. -/
theorem isDoublyStochastic_delayedRegisterMatrix {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) : (delayedRegisterMatrix k a).IsDoublyStochastic :=
  let hP := isStochasticMatrix_delayedRegisterMatrix hk ha0 ha1
  ⟨hP.nonneg, hP.row_sum, col_sum_delayedRegisterMatrix hk a⟩

/-- Stationarity of $U_k$ under $P_{k,a}^{\mathrm{dr}}$ for $k \ge 1$. -/
theorem isStationaryMeasure_delayedRegisterMatrix {k : ℕ} (hk : 1 ≤ k) (a : ℝ) :
    IsStationaryMeasure (delayedRegisterMatrix k a) (uniformRegister k) := by
  ext y
  simp only [Matrix.vecMul, dotProduct, uniformRegister_apply, ← mul_sum,
    col_sum_delayedRegisterMatrix hk a y, mul_one]

/-- Primitivity of $P_{k,a}^{\mathrm{dr}}$ for $k \ge 1$ and $0 \le a < 1$. -/
theorem isPrimitive_delayedRegisterMatrix {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) : (delayedRegisterMatrix k a).IsPrimitive :=
  ⟨(isStochasticMatrix_delayedRegisterMatrix hk ha0 ha1).nonneg, k, hk,
    delayedRegisterMatrix_pow_k_pos hk ha0 ha1⟩

/-- Uniform ergodicity of $P_{k,a}^{\mathrm{dr}}$ for $k \ge 1$ and $0 \le a < 1$. -/
theorem isUniformlyErgodicMatrix_delayedRegisterMatrix {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) : isUniformlyErgodicMatrix (delayedRegisterMatrix k a) :=
  isUniformlyErgodicMatrix_of_isPrimitive
    (isStochasticMatrix_delayedRegisterMatrix hk ha0 ha1)
    (isPrimitive_delayedRegisterMatrix hk ha0 ha1)

/-- Uniqueness of the uniform stationary distribution for $P_{k,a}^{\mathrm{dr}}$. -/
theorem eq_uniformRegister_of_isStationaryMeasure {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) {π' : (Fin k → Bool) → ℝ} (hπ'_prob : IsProbDist π')
    (hπ'_stat : IsStationaryMeasure (delayedRegisterMatrix k a) π') :
    π' = uniformRegister k := by
  set P := delayedRegisterMatrix k a
  set π := uniformRegister k
  have hP := isStochasticMatrix_delayedRegisterMatrix hk ha0 ha1
  have hPrim := isPrimitive_delayedRegisterMatrix hk ha0 ha1
  have htend := hPrim.tendsto_maxTvDist hP (isStationaryMeasure_delayedRegisterMatrix hk a)
    (isProbDist_uniformRegister k)
  have hle (t : ℕ) : tvDistVec π' π ≤ P.maxTvDist π t := by
    have hpow := hπ'_stat.pow t
    rw [isStationaryMeasure_iff] at hpow
    calc tvDistVec π' π = tvDistVec (π' ᵥ* P ^ t) π := by rw [hpow]
      _ ≤ P.maxTvDist π t := Matrix.tvDistVec_vecMul_pow_le_maxTvDist P π t hπ'_prob
  exact tvDistVec_eq_zero_iff.mp (le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hle))
    (tvDistVec_nonneg π' π))

/-- Lemma (`lem:delayed-register-kernel`): for $k \ge 1$ and $0 \le a < 1$,
$P_{k,a}^{\mathrm{dr}}$ is doubly stochastic, has $U_k$ as its unique stationary distribution,
is primitive ($k$-th power $\ge ((1-a)/2)^k > 0$), and is uniformly ergodic. -/
theorem lem_delayed_register_kernel {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) :
    IsStochasticMatrix (delayedRegisterMatrix k a) ∧
    (delayedRegisterMatrix k a).IsDoublyStochastic ∧
    IsStationaryMeasure (delayedRegisterMatrix k a) (uniformRegister k) ∧
    (∀ π' : (Fin k → Bool) → ℝ, IsProbDist π' →
      IsStationaryMeasure (delayedRegisterMatrix k a) π' → π' = uniformRegister k) ∧
    (delayedRegisterMatrix k a).IsPrimitive ∧
    isUniformlyErgodicMatrix (delayedRegisterMatrix k a) :=
  ⟨isStochasticMatrix_delayedRegisterMatrix hk ha0 ha1,
   isDoublyStochastic_delayedRegisterMatrix hk ha0 ha1,
   isStationaryMeasure_delayedRegisterMatrix hk a,
   fun _ hprob hstat ↦ eq_uniformRegister_of_isStationaryMeasure hk ha0 ha1 hprob hstat,
   isPrimitive_delayedRegisterMatrix hk ha0 ha1,
   isUniformlyErgodicMatrix_delayedRegisterMatrix hk ha0 ha1⟩

end KernelAndSymmetry

/-! ### 3. Pre-flush lower bound and block identity (`lem:dr-pre-flush-block-formulas`) -/

section PreFlushAndBlock

private noncomputable def flipBlockMatrix (k : ℕ) (c : ℝ) :
    Matrix (Fin k → Bool) (Fin k → Bool) ℝ :=
  Matrix.of fun x y ↦ ∏ j : Fin k, if x j = y j then (1 + c) / 2 else (1 - c) / 2

private lemma flipBlockMatrix_mul (k : ℕ) (c₁ c₂ : ℝ) :
    flipBlockMatrix k c₁ * flipBlockMatrix k c₂ = flipBlockMatrix k (c₁ * c₂) := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [flipBlockMatrix, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (b : Bool) ↦
    (if x j = b then (1 + c₁) / 2 else (1 - c₁) / 2) *
      (if b = y j then (1 + c₂) / 2 else (1 - c₂) / 2))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_bool]
  cases x j <;> cases y j <;> simp <;> ring

private lemma flipBlockMatrix_pow (k : ℕ) (a : ℝ) :
    ∀ B : ℕ, (flipBlockMatrix k a) ^ B = flipBlockMatrix k (a ^ B)
  | 0 => by
    ext x y
    simp only [pow_zero, Matrix.one_apply, flipBlockMatrix, Matrix.of_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
      simp only [hxy, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j)
        (by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]; norm_num)
  | B + 1 => by rw [pow_succ, flipBlockMatrix_pow k a B, flipBlockMatrix_mul, ← pow_succ]

private lemma delayedRegisterMatrix_pow_mul_k {k : ℕ} (hk : 1 ≤ k) (a : ℝ) (B : ℕ) :
    (delayedRegisterMatrix k a) ^ (B * k) = flipBlockMatrix k (a ^ B) := by
  have h1 : (delayedRegisterMatrix k a) ^ k = flipBlockMatrix k a := by
    ext x y; exact delayedRegisterMatrix_pow_k hk a x y
  rw [mul_comm B k, pow_mul, h1, flipBlockMatrix_pow]

/-- Pre-flush lower bound (`eq:register-preflush`): for $k \ge 1$, $0 \le a < 1$, and $t < k$,
$1 - 2^{-(k-t)} \le \beta_a(t)$ and $1/2 \le 1 - 2^{-(k-t)}$. -/
theorem betaMixingCoeff_delayedRegisterMatrix_pre_flush {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) {t : ℕ} (ht : t < k) :
    1 - (2 : ℝ) ^ (-((k - t : ℕ) : ℤ)) ≤
      betaMixingCoeff (delayedRegisterMatrix k a) (uniformRegister k) t ∧
    (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) ^ (-((k - t : ℕ) : ℤ)) := by
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) ^ (-((k - t : ℕ) : ℤ)) := by
    have hle : (2 : ℝ) ^ (-((k - t : ℕ) : ℤ)) ≤ 1 / 2 := by
      rw [zpow_neg, zpow_natCast, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ 1 ≤ 2 ^ (k - t))
    linarith
  refine ⟨?_, hhalf⟩
  rw [betaMixingCoeff_delayedRegisterMatrix_eq_tvDistVec_allTrue hk a t]
  let x₀ : Fin k → Bool := fun _ ↦ true
  let S : Finset (Fin k → Bool) :=
    Finset.univ.filter (fun y : Fin k → Bool ↦ ∀ i : Fin (k - t), y ⟨i.1, by omega⟩ = true)
  have hP := (isStochasticMatrix_delayedRegisterMatrix hk ha0 ha1).pow t
  have hsum_eq : ∑ y : Fin k → Bool, ((delayedRegisterMatrix k a) ^ t) x₀ y =
      ∑ y : Fin k → Bool, uniformRegister k y := by
    rw [hP.row_sum x₀, (isProbDist_uniformRegister k).sum_eq_one]
  have htv := abs_sum_sub_le_tvDistVec hsum_eq S
  have hPS : ∑ y ∈ S, ((delayedRegisterMatrix k a) ^ t) x₀ y = 1 := by
    rw [← hP.row_sum x₀]
    refine Finset.sum_subset (Finset.subset_univ S) fun y _ hyS ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hyS
    rw [delayedRegisterMatrix_pow_le hk a ht.le x₀ y]
    dsimp only [x₀]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hyS
  have hcardS : S.card = 2 ^ t := by
    let e : (Fin t → Bool) ≃ S :=
      { toFun := fun g ↦
          ⟨fun i ↦ if hi : i.1 < k - t then true else g ⟨i.1 - (k - t), by omega⟩, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact fun i ↦ by simp [i.2]⟩
        invFun := fun y j ↦ y.1 ⟨(k - t) + j.1, by omega⟩
        left_inv := fun g ↦ funext fun j ↦ by simp [show ¬ ((k - t) + j.1 < k - t) by omega]
        right_inv := fun y ↦ Subtype.ext <| funext fun i ↦ by
          have hy := (Finset.mem_filter.mp y.2).2
          by_cases hi : i.1 < k - t
          · simpa [hi] using (hy ⟨i.1, hi⟩).symm
          · simp [hi, show (⟨(k - t) + (i.1 - (k - t)), by omega⟩ : Fin k) = i from
              Fin.ext (by dsimp; omega)] }
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using (Fintype.card_congr e).symm
  have hUS : ∑ y ∈ S, uniformRegister k y = (2 : ℝ) ^ (-((k - t : ℕ) : ℤ)) := by
    simp only [uniformRegister_apply, Finset.sum_const, hcardS, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [← zpow_natCast (2 : ℝ) t, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  rw [Finset.sum_sub_distrib, hPS, hUS] at htv
  exact (le_abs_self _).trans htv

/-- Block identity (`eq:register-block-identity`): for $k \ge 1$, $0 \le a < 1$, and $B \ge 1$,
$\beta_a(B k) = B_k(a^B)$. -/
theorem betaMixingCoeff_delayedRegisterMatrix_block {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) {B : ℕ} (hB : 1 ≤ B) :
    betaMixingCoeff (delayedRegisterMatrix k a) (uniformRegister k) (B * k) =
      rademacherBlockTV k (a ^ B) := by
  have haB0 : 0 ≤ a ^ B := pow_nonneg ha0 B
  have haB1 : a ^ B < 1 := pow_lt_one₀ ha0 ha1 (by omega)
  rw [betaMixingCoeff_delayedRegisterMatrix_eq_tvDistVec_allTrue hk a (B * k),
    delayedRegisterMatrix_pow_mul_k hk a B, rademacherBlockTV_eq_half_tvDist k (a ^ B) haB0 haB1,
    MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype, tvDistVec_apply]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hreal_a : (rademacherSignMeasure k (a ^ B) haB0 haB1).real {y} =
      flipBlockMatrix k (a ^ B) (fun _ ↦ true) y := by
    rw [rademacherSignMeasure_def, Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
    simp only [flipBlockMatrix, Matrix.of_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Measure.real_def, bernoulliMeasure_true_false_singleton]
    cases y j <;> simp; ring
  have hreal_0 : (rademacherSignMeasure k 0 (le_refl 0) (by norm_num)).real {y} =
      uniformRegister k y := by
    rw [rademacherSignMeasure_zero_real_singleton, uniformRegister_apply]
  rw [hreal_a, hreal_0, abs_sub_comm]

/-- Combined pre-flush lower bound and block identity (`lem:dr-pre-flush-block-formulas`). -/
theorem lem_dr_pre_flush_block_formulas {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (∀ {t : ℕ}, t < k →
      1 - (2 : ℝ) ^ (-((k - t : ℕ) : ℤ)) ≤
        betaMixingCoeff (delayedRegisterMatrix k a) (uniformRegister k) t ∧
      (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) ^ (-((k - t : ℕ) : ℤ))) ∧
    (∀ {B : ℕ}, 1 ≤ B →
      betaMixingCoeff (delayedRegisterMatrix k a) (uniformRegister k) (B * k) =
        rademacherBlockTV k (a ^ B)) :=
  ⟨fun ht ↦ betaMixingCoeff_delayedRegisterMatrix_pre_flush hk ha0 ha1 ht,
   fun hB ↦ betaMixingCoeff_delayedRegisterMatrix_block hk ha0 ha1 hB⟩

end PreFlushAndBlock

/-! ### 4. Calibration parameters, $K_0$, and mixing-scale comparison -/

section CalibrationAndScales

/-- Lower delayed-register parameter $a_0 := B_k^{-1}(\xi(1 - \varepsilon))$ (`eq:register-pair`).
-/
noncomputable def delayedRegisterA0 (k : ℕ) (ξ ε : ℝ) : ℝ :=
  rademacherBlockTVInv k (ξ * (1 - ε))

lemma delayedRegisterA0_def (k : ℕ) (ξ ε : ℝ) :
    delayedRegisterA0 k ξ ε = rademacherBlockTVInv k (ξ * (1 - ε)) := by
  rw [delayedRegisterA0]

/-- Upper delayed-register parameter $a_1 := B_k^{-1}(\xi(1 + 2\varepsilon))$
(`eq:register-pair`). -/
noncomputable def delayedRegisterA1 (k : ℕ) (ξ ε : ℝ) : ℝ :=
  rademacherBlockTVInv k (ξ * (1 + 2 * ε))

lemma delayedRegisterA1_def (k : ℕ) (ξ ε : ℝ) :
    delayedRegisterA1 k ξ ε = rademacherBlockTVInv k (ξ * (1 + 2 * ε)) := by
  rw [delayedRegisterA1]

/-- Explicit threshold $K_0 \ge 883$ ensuring the finite binomial inverse modulus applies and
$B_k(a_1^2) \le \xi(1 - \varepsilon)$. -/
noncomputable def delayedRegisterK0 : ℕ :=
  max 883 (max prop_finite_binomial_inverse.choose
    ⌈((3 / 4 : ℝ) * rademacherLipConst ^ 2) ^ 2⌉₊)

lemma delayedRegisterK0_def :
    delayedRegisterK0 = max 883 (max prop_finite_binomial_inverse.choose
      ⌈((3 / 4 : ℝ) * rademacherLipConst ^ 2) ^ 2⌉₊) := by
  rw [delayedRegisterK0]

lemma eightEightThree_le_delayedRegisterK0 : 883 ≤ delayedRegisterK0 :=
  le_max_left _ _

lemma one_le_delayedRegisterK0 : 1 ≤ delayedRegisterK0 :=
  le_trans (by decide : 1 ≤ 883) eightEightThree_le_delayedRegisterK0

lemma rademacherBlockTVInv_mem_Ico (k : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 3 / 8) :
    0 ≤ rademacherBlockTVInv k b ∧ rademacherBlockTVInv k b < 1 := by
  by_cases hk : k = 0
  · subst hk
    rw [rademacherBlockTVInv_def]
    have hset : {a : ℝ | 0 ≤ a ∧ a < 1 ∧ b ≤ rademacherBlockTV 0 a} =
        if b = 0 then Set.Ico 0 1 else ∅ := by
      ext a
      have hB0 : rademacherBlockTV 0 a = 0 := by simp [rademacherBlockTV_def]
      split_ifs with hb
      · subst hb
        simp only [Set.mem_ofPred_eq, Set.mem_Ico]
        rw [hB0]
        simp
      · simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
        rw [hB0]
        intro _ _; exact lt_of_le_of_ne hb0 (Ne.symm hb)
    rw [hset]
    split_ifs with hb
    · rw [csInf_Ico (by norm_num : (0 : ℝ) < 1)]; norm_num
    · rw [Real.sInf_empty]; norm_num
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hB1 : (1 / 2 : ℝ) ≤ rademacherBlockTV k 1 := by
      rw [rademacherBlockTV_def]
      have hterm (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
          (k.choose j : ℝ) * |(1 + (1 : ℝ)) ^ j * (1 - (1 : ℝ)) ^ (k - j) - 1| =
            if j = k then (2 : ℝ) ^ k - 1 else (k.choose j : ℝ) := by
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
            one_mul, show (1 + 1 : ℝ) = 2 by norm_num]
          rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))]
        · have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hkj : 0 < k - j := by omega
          simp [hjk, zero_pow hkj.ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ]
      simp only [↓reduceIte]
      have hlt : ∑ j ∈ Finset.range k,
          (if j = k then (2 : ℝ) ^ k - 1 else (k.choose j : ℝ)) =
          ∑ j ∈ Finset.range k, (k.choose j : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_range.mp hj).ne]
      have hsum_bin : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) = (2 : ℝ) ^ k := by
        exact_mod_cast Nat.sum_range_choose k
      have hsum_lt : ∑ j ∈ Finset.range k, (k.choose j : ℝ) = (2 : ℝ) ^ k - 1 := by
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one] at hsum_bin; linarith
      rw [hlt, hsum_lt]
      have hpow_eq : (2 : ℝ) ^ (-(k : ℤ) - 1) * ((2 : ℝ) ^ k - 1 + ((2 : ℝ) ^ k - 1)) =
          1 - (2 : ℝ) ^ (-(k : ℤ)) := by
        rw [show (-(k : ℤ) - 1 : ℤ) = -1 + -(k : ℤ) by ring,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, zpow_neg, zpow_natCast]
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp; ring
      have h2k_le : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 / 2 := by
        rw [zpow_neg, zpow_natCast, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hk1 : 2 ^ 1 ≤ 2 ^ k)
      rw [hpow_eq]; linarith
    have hb_lt_B1 : b < rademacherBlockTV k 1 := (lt_of_le_of_lt hb1 (by norm_num)).trans_le hB1
    obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
      (rademacherBlockTV_continuous k).continuousOn
      ⟨by rw [rademacherBlockTV_zero]; exact hb0, hb_lt_B1.le⟩
    have ha_lt_one : a < 1 := lt_of_le_of_ne ha_mem.2 fun h1 ↦ by rw [h1] at ha_eq; linarith
    set S : Set ℝ := {x : ℝ | 0 ≤ x ∧ x < 1 ∧ b ≤ rademacherBlockTV k x}
    have ha_mem_S : a ∈ S := ⟨ha_mem.1, ha_lt_one, ha_eq.ge⟩
    rw [rademacherBlockTVInv_def]
    exact ⟨le_csInf ⟨a, ha_mem_S⟩ fun _ (hx : _ ∈ S) ↦ hx.1,
      (csInf_le ⟨0, fun _ (hx : _ ∈ S) ↦ hx.1⟩ ha_mem_S).trans_lt ha_lt_one⟩

lemma delayedRegisterA0_mem_Ico (k : ℕ) {ξ ε : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1 / 4)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    0 ≤ delayedRegisterA0 k ξ ε ∧ delayedRegisterA0 k ξ ε < 1 :=
  rademacherBlockTVInv_mem_Ico k (by nlinarith) (by nlinarith)

lemma delayedRegisterA1_mem_Ico (k : ℕ) {ξ ε : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1 / 4)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    0 ≤ delayedRegisterA1 k ξ ε ∧ delayedRegisterA1 k ξ ε < 1 :=
  rademacherBlockTVInv_mem_Ico k (by nlinarith) (by nlinarith)

/-- Stochasticity of $P_0^{\mathrm{dr}} := P_{k, a_0}^{\mathrm{dr}}$ for all $k \in \mathbb{N}$. -/
theorem isStochasticMatrix_delayedRegisterA0 (k : ℕ) {ξ ε : ℝ} (hξ0 : 0 < ξ)
    (hξ1 : ξ ≤ 1 / 4) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    IsStochasticMatrix (delayedRegisterMatrix k (delayedRegisterA0 k ξ ε)) :=
  let h := delayedRegisterA0_mem_Ico k hξ0 hξ1 hε0 hε1
  isStochasticMatrix_delayedRegisterMatrix_all k h.1 h.2

/-- Stochasticity of $P_1^{\mathrm{dr}} := P_{k, a_1}^{\mathrm{dr}}$ for all $k \in \mathbb{N}$. -/
theorem isStochasticMatrix_delayedRegisterA1 (k : ℕ) {ξ ε : ℝ} (hξ0 : 0 < ξ)
    (hξ1 : ξ ≤ 1 / 4) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    IsStochasticMatrix (delayedRegisterMatrix k (delayedRegisterA1 k ξ ε)) :=
  let h := delayedRegisterA1_mem_Ico k hξ0 hξ1 hε0 hε1
  isStochasticMatrix_delayedRegisterMatrix_all k h.1 h.2

private lemma delayedRegister_calibration {ξ ε : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1 / 4)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) {k : ℕ} (hk : delayedRegisterK0 ≤ k) :
    rademacherBlockTV k (delayedRegisterA0 k ξ ε) = ξ * (1 - ε) ∧
    rademacherBlockTV k (delayedRegisterA1 k ξ ε) = ξ * (1 + 2 * ε) ∧
    0 < delayedRegisterA0 k ξ ε ∧
    delayedRegisterA0 k ξ ε < delayedRegisterA1 k ξ ε ∧
    delayedRegisterA1 k ξ ε ≤ 3 / Real.sqrt k ∧
    delayedRegisterA1 k ξ ε - delayedRegisterA0 k ξ ε ≤
      rademacherLipConst * (3 * ξ * ε) / Real.sqrt k ∧
    rademacherBlockTV k ((delayedRegisterA1 k ξ ε) ^ 2) ≤ ξ * (1 - ε) := by
  have hk883 : 883 ≤ k := eightEightThree_le_delayedRegisterK0.trans hk
  have hprop := prop_finite_binomial_inverse.choose_spec.2 k
    ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hk)
  set b₀ : ℝ := ξ * (1 - ε)
  set b₁ : ℝ := ξ * (1 + 2 * ε)
  have hb₀_pos : 0 < b₀ := by dsimp [b₀]; nlinarith
  have hb₀_lt_b₁ : b₀ < b₁ := by dsimp [b₀, b₁]; nlinarith
  have hb₁_pos : 0 < b₁ := hb₀_pos.trans hb₀_lt_b₁
  have hb₁_le : b₁ ≤ 3 / 8 := by dsimp [b₁]; nlinarith
  have hB0 : rademacherBlockTV k (delayedRegisterA0 k ξ ε) = b₀ :=
    hprop.1 b₀ ⟨hb₀_pos.le, hb₀_lt_b₁.le.trans hb₁_le⟩
  have hB1 : rademacherBlockTV k (delayedRegisterA1 k ξ ε) = b₁ :=
    hprop.1 b₁ ⟨hb₁_pos.le, hb₁_le⟩
  have ha0_mem := delayedRegisterA0_mem_Ico k hξ0 hξ1 hε0 hε1
  have ha1_mem := delayedRegisterA1_mem_Ico k hξ0 hξ1 hε0 hε1
  have ha0_pos : 0 < delayedRegisterA0 k ξ ε := lt_of_le_of_ne ha0_mem.1 fun h0 ↦ by
    rw [← h0, rademacherBlockTV_zero] at hB0; linarith
  have ha0_le_a1 : delayedRegisterA0 k ξ ε ≤ delayedRegisterA1 k ξ ε := by
    rw [delayedRegisterA0_def, rademacherBlockTVInv_def]
    refine csInf_le ⟨0, fun x (hx : 0 ≤ x ∧ x < 1 ∧ b₀ ≤ rademacherBlockTV k x) ↦ hx.1⟩
      ⟨ha1_mem.1, ha1_mem.2, ?_⟩
    rw [hB1]; exact hb₀_lt_b₁.le
  have ha0_lt_a1 : delayedRegisterA0 k ξ ε < delayedRegisterA1 k ξ ε :=
    lt_of_le_of_ne ha0_le_a1 fun heq ↦ by rw [heq, hB1] at hB0; linarith
  have ha1_le_3 : delayedRegisterA1 k ξ ε ≤ 3 / Real.sqrt k :=
    (hprop.2.1 b₁ ⟨hb₁_pos.le, hb₁_le⟩).2
  have hdiff_le : delayedRegisterA1 k ξ ε - delayedRegisterA0 k ξ ε ≤
      rademacherLipConst * (3 * ξ * ε) / Real.sqrt k := by
    have h := hprop.2.2.1 b₀ b₁ hb₀_pos.le hb₀_lt_b₁ hb₁_le
    rwa [show b₁ - b₀ = 3 * ξ * ε by dsimp [b₀, b₁]; ring] at h
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have ha1_sq_le_half : (delayedRegisterA1 k ξ ε) ^ 2 ≤ 1 / 2 := by
    have h1 : (delayedRegisterA1 k ξ ε) ^ 2 ≤ (3 / Real.sqrt k) ^ 2 :=
      pow_le_pow_left₀ ha1_mem.1 ha1_le_3 2
    rw [div_pow, Real.sq_sqrt hk_pos.le] at h1
    have h2 : (3 : ℝ) ^ 2 / (k : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hk_pos (by norm_num)]
      have hk18 : (18 : ℝ) ≤ k := by exact_mod_cast (by omega : 18 ≤ k)
      linarith
    exact h1.trans h2
  have ha1_sq_tv : rademacherBlockTV k ((delayedRegisterA1 k ξ ε) ^ 2) ≤ b₀ := by
    have hpinsk := rademacherBlockTV_le_mul_sqrt (by omega : 1 ≤ k) (sq_nonneg _) ha1_sq_le_half
    have hsize := hprop.2.2.2 b₁ hb₁_pos.le hb₁_le
    rw [← delayedRegisterA1_def] at hsize
    have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
    have hsq_bound : (delayedRegisterA1 k ξ ε) ^ 2 * Real.sqrt k ≤
        rademacherLipConst ^ 2 * b₁ ^ 2 / Real.sqrt k := by
      calc (delayedRegisterA1 k ξ ε) ^ 2 * Real.sqrt k
          ≤ (rademacherLipConst * b₁ / Real.sqrt k) ^ 2 * Real.sqrt k := by
            gcongr; exact ha1_mem.1
        _ = rademacherLipConst ^ 2 * b₁ ^ 2 / Real.sqrt k := by field_simp [hsqrt_pos.ne']
    have hb1_sq_le : b₁ ^ 2 ≤ (3 / 4 : ℝ) * b₀ := by
      have h1 : ξ * (1 + 2 * ε) ^ 2 ≤ 9 / 16 := by nlinarith
      have h2 : (9 / 16 : ℝ) ≤ (3 / 4 : ℝ) * (1 - ε) := by nlinarith
      calc b₁ ^ 2 = ξ * (ξ * (1 + 2 * ε) ^ 2) := by dsimp [b₁]; ring
        _ ≤ ξ * (9 / 16) := by gcongr
        _ ≤ ξ * ((3 / 4 : ℝ) * (1 - ε)) := by gcongr
        _ = (3 / 4 : ℝ) * b₀ := by dsimp [b₀]; ring
    have hceil_le : (((3 / 4 : ℝ) * rademacherLipConst ^ 2) ^ 2 : ℝ) ≤ k :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _)).trans hk)
    have hsqrt_ge : (3 / 4 : ℝ) * rademacherLipConst ^ 2 ≤ Real.sqrt k := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) * rademacherLipConst ^ 2)]
      exact Real.sqrt_le_sqrt hceil_le
    have hfrac_le : (3 / 4 : ℝ) * rademacherLipConst ^ 2 / Real.sqrt k ≤ 1 :=
      (div_le_one hsqrt_pos).mpr hsqrt_ge
    calc rademacherBlockTV k ((delayedRegisterA1 k ξ ε) ^ 2)
        ≤ (delayedRegisterA1 k ξ ε) ^ 2 * Real.sqrt k := hpinsk
      _ ≤ rademacherLipConst ^ 2 * b₁ ^ 2 / Real.sqrt k := hsq_bound
      _ ≤ rademacherLipConst ^ 2 * ((3 / 4 : ℝ) * b₀) / Real.sqrt k := by gcongr
      _ = ((3 / 4 : ℝ) * rademacherLipConst ^ 2 / Real.sqrt k) * b₀ := by ring
      _ ≤ 1 * b₀ := mul_le_mul_of_nonneg_right hfrac_le hb₀_pos.le
      _ = b₀ := one_mul b₀
  exact ⟨hB0, hB1, ha0_pos, ha0_lt_a1, ha1_le_3, hdiff_le, ha1_sq_tv⟩

private lemma k_le_averageMixingTime_delayedRegister {k : ℕ} (hk : 1 ≤ k) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) :
    k ≤ averageMixingTime (delayedRegisterMatrix k a) (uniformRegister k) θ := by
  have hreach := betaMixingCoeff_averageMixingTime_le
    ((isUniformlyErgodicMatrix_delayedRegisterMatrix hk ha0 ha1).exists_betaMixingCoeff_le
      (isStationaryMeasure_delayedRegisterMatrix hk a) (isProbDist_uniformRegister k) hθ0)
  by_contra! hlt
  linarith [betaMixingCoeff_delayedRegisterMatrix_pre_flush hk ha0 ha1 hlt]

private lemma mixingTime_eq_averageMixingTime_delayedRegister {k : ℕ} (hk : 1 ≤ k)
    (a θ : ℝ) :
    (delayedRegisterMatrix k a).mixingTime (uniformRegister k) θ =
      averageMixingTime (delayedRegisterMatrix k a) (uniformRegister k) θ := by
  rw [Matrix.mixingTime_def, averageMixingTime_def]
  simp_rw [maxTvDist_delayedRegisterMatrix_eq_betaMixingCoeff hk a]

/-- Mixing-scale comparison and disjoint tolerance bands (`lem:delayed-register-mixing-scales`).
-/
theorem lem_delayed_register_mixing_scales {ξ ε : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1 / 4)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) {k : ℕ} (hk : delayedRegisterK0 ≤ k) :
    ((delayedRegisterMatrix k (delayedRegisterA0 k ξ ε)).mixingTime (uniformRegister k) (1 / 4) ≤
        averageMixingTime (delayedRegisterMatrix k (delayedRegisterA0 k ξ ε))
          (uniformRegister k) ξ ∧
      averageMixingTime (delayedRegisterMatrix k (delayedRegisterA0 k ξ ε))
        (uniformRegister k) ξ ≤ 2 * k ∧
      2 * k ≤ 2 * (delayedRegisterMatrix k (delayedRegisterA0 k ξ ε)).mixingTime
        (uniformRegister k) (1 / 4)) ∧
    ((delayedRegisterMatrix k (delayedRegisterA1 k ξ ε)).mixingTime (uniformRegister k) (1 / 4) ≤
        averageMixingTime (delayedRegisterMatrix k (delayedRegisterA1 k ξ ε))
          (uniformRegister k) ξ ∧
      averageMixingTime (delayedRegisterMatrix k (delayedRegisterA1 k ξ ε))
        (uniformRegister k) ξ ≤ 2 * k ∧
      2 * k ≤ 2 * (delayedRegisterMatrix k (delayedRegisterA1 k ξ ε)).mixingTime
        (uniformRegister k) (1 / 4)) ∧
    ((delayedRegisterMatrix k (delayedRegisterA0 k ξ ε)).mixingTime (uniformRegister k) (1 / 4) =
        k ∧
      averageMixingTime (delayedRegisterMatrix k (delayedRegisterA0 k ξ ε))
        (uniformRegister k) ξ = k) ∧
    Disjoint
      (toleranceBand (delayedRegisterMatrix k (delayedRegisterA0 k ξ ε))
        (uniformRegister k) ξ ε)
      (toleranceBand (delayedRegisterMatrix k (delayedRegisterA1 k ξ ε))
        (uniformRegister k) ξ ε) := by
  have hk1 : 1 ≤ k := one_le_delayedRegisterK0.trans hk
  obtain ⟨hB0, hB1, _, _, _, _, hB1_sq⟩ := delayedRegister_calibration hξ0 hξ1 hε0 hε1 hk
  have ha0_mem := delayedRegisterA0_mem_Ico k hξ0 hξ1 hε0 hε1
  have ha1_mem := delayedRegisterA1_mem_Ico k hξ0 hξ1 hε0 hε1
  set P₀ := delayedRegisterMatrix k (delayedRegisterA0 k ξ ε)
  set P₁ := delayedRegisterMatrix k (delayedRegisterA1 k ξ ε)
  set U := uniformRegister k
  have hP₁ := isStochasticMatrix_delayedRegisterA1 k hξ0 hξ1 hε0 hε1
  have hUE₁ := isUniformlyErgodicMatrix_delayedRegisterMatrix hk1 ha1_mem.1 ha1_mem.2
  have hπ₁ := isStationaryMeasure_delayedRegisterMatrix hk1 (delayedRegisterA1 k ξ ε)
  have hπ_prob := isProbDist_uniformRegister k
  have hbeta0_k : betaMixingCoeff P₀ U k = ξ * (1 - ε) := by
    have hb := betaMixingCoeff_delayedRegisterMatrix_block hk1 ha0_mem.1 ha0_mem.2
      (B := 1) le_rfl
    simpa [one_mul, pow_one, hB0] using hb
  have hbeta1_k : betaMixingCoeff P₁ U k = ξ * (1 + 2 * ε) := by
    have hb := betaMixingCoeff_delayedRegisterMatrix_block hk1 ha1_mem.1 ha1_mem.2
      (B := 1) le_rfl
    simpa [one_mul, pow_one, hB1] using hb
  have hbeta1_2k : betaMixingCoeff P₁ U (2 * k) ≤ ξ * (1 - ε) := by
    rw [betaMixingCoeff_delayedRegisterMatrix_block hk1 ha1_mem.1 ha1_mem.2 (B := 2) (by norm_num)]
    exact hB1_sq
  have hk_le_mix0 : k ≤ P₀.mixingTime U (1 / 4) := by
    rw [mixingTime_eq_averageMixingTime_delayedRegister hk1]
    exact k_le_averageMixingTime_delayedRegister hk1 ha0_mem.1 ha0_mem.2 (by norm_num)
      (by norm_num)
  have hk_le_mix1 : k ≤ P₁.mixingTime U (1 / 4) := by
    rw [mixingTime_eq_averageMixingTime_delayedRegister hk1]
    exact k_le_averageMixingTime_delayedRegister hk1 ha1_mem.1 ha1_mem.2 (by norm_num)
      (by norm_num)
  have hmix0_le : P₀.mixingTime U (1 / 4) ≤ k := by
    rw [mixingTime_eq_averageMixingTime_delayedRegister hk1]
    exact averageMixingTime_le_of_le (hbeta0_k.le.trans (by nlinarith))
  have hmix0_eq : P₀.mixingTime U (1 / 4) = k :=
    le_antisymm hmix0_le hk_le_mix0
  have havg0_eq : averageMixingTime P₀ U ξ = k :=
    le_antisymm (averageMixingTime_le_of_le (hbeta0_k.le.trans (by nlinarith)))
      (k_le_averageMixingTime_delayedRegister hk1 ha0_mem.1 ha0_mem.2 hξ0 (by linarith))
  have havg0_le_k : averageMixingTime P₀ U (ξ * (1 - ε)) ≤ k :=
    averageMixingTime_le_of_le hbeta0_k.le
  have havg1_le_2k : averageMixingTime P₁ U ξ ≤ 2 * k :=
    averageMixingTime_le_of_le (hbeta1_2k.trans (by nlinarith))
  have hmix1_le_avg1 : P₁.mixingTime U (1 / 4) ≤ averageMixingTime P₁ U ξ := by
    rw [mixingTime_eq_averageMixingTime_delayedRegister hk1]
    exact averageMixingTime_antitone_eps hξ1 (hUE₁.exists_betaMixingCoeff_le hπ₁ hπ_prob hξ0)
  have hk_lt_avg1 : k < averageMixingTime P₁ U (ξ * (1 + ε)) := by
    have hreach : betaMixingCoeff P₁ U (averageMixingTime P₁ U (ξ * (1 + ε))) ≤ ξ * (1 + ε) :=
      betaMixingCoeff_averageMixingTime_le
        (hUE₁.exists_betaMixingCoeff_le hπ₁ hπ_prob (by nlinarith : 0 < ξ * (1 + ε)))
    by_contra! hle
    have hant : betaMixingCoeff P₁ U k ≤
        betaMixingCoeff P₁ U (averageMixingTime P₁ U (ξ * (1 + ε))) :=
      betaMixingCoeff_antitone hP₁ hπ_prob.nonneg hπ₁ hle
    nlinarith [mul_pos hξ0 hε0]
  have hdisj : Disjoint (toleranceBand P₀ U ξ ε) (toleranceBand P₁ U ξ ε) := by
    rw [Set.disjoint_left]; intro t ht0 ht1; rw [mem_toleranceBand_iff] at ht0 ht1; omega
  exact ⟨⟨by rw [hmix0_eq, havg0_eq], by omega, by omega⟩,
    ⟨hmix1_le_avg1, havg1_le_2k, by omega⟩, ⟨hmix0_eq, havg0_eq⟩, hdisj⟩

end CalibrationAndScales

/-! ### 5. Trajectory KL bound, main lower bound, and confidence log refinement -/

section MainTheorem

private lemma delayedRegisterMatrix_zero_imp_zero {k : ℕ} (hk : 1 ≤ k) {a₀ a₁ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁1 : a₁ < 1) (x y : Fin k → Bool)
    (h0 : delayedRegisterMatrix k a₁ x y = 0) :
    delayedRegisterMatrix k a₀ x y = 0 := by
  rw [delayedRegisterMatrix_apply hk] at h0 ⊢
  split_ifs at h0 ⊢ <;> linarith

private lemma oneStepKL_delayedRegisterMatrix {k : ℕ} (hk : 1 ≤ k) (a₀ a₁ : ℝ) :
    ∑ x : Fin k → Bool, uniformRegister k x *
        ∑ y : Fin k → Bool,
          delayedRegisterMatrix k a₀ x y *
            Real.log (delayedRegisterMatrix k a₀ x y / delayedRegisterMatrix k a₁ x y) =
      bernoulliKL ((1 + a₀) / 2) ((1 + a₁) / 2) := by
  have hrow (x : Fin k → Bool) :
      ∑ y : Fin k → Bool,
        delayedRegisterMatrix k a₀ x y *
          Real.log (delayedRegisterMatrix k a₀ x y / delayedRegisterMatrix k a₁ x y) =
        bernoulliKL ((1 + a₀) / 2) ((1 + a₁) / 2) := by
    rw [sum_shiftAppend_mul hk a₀ x
      (fun y ↦ Real.log (delayedRegisterMatrix k a₀ x y / delayedRegisterMatrix k a₁ x y))]
    have hpT (c : ℝ) :
        delayedRegisterMatrix k c x (shiftAppend hk x (x ⟨0, hk⟩)) = (1 + c) / 2 := by
      simp [delayedRegisterMatrix_apply hk, shiftAppend_prefix, shiftAppend_last]
    have hpF (c : ℝ) :
        delayedRegisterMatrix k c x (shiftAppend hk x (!(x ⟨0, hk⟩))) = (1 - c) / 2 := by
      have hne : x ⟨0, hk⟩ ≠ (shiftAppend hk x (!(x ⟨0, hk⟩))) ⟨k - 1, by omega⟩ := by
        rw [shiftAppend_last]; cases x ⟨0, hk⟩ <;> decide
      simp [delayedRegisterMatrix_apply hk, shiftAppend_prefix, hne]
    rw [hpT a₀, hpT a₁, hpF a₀, hpF a₁, bernoulliKL_apply,
      show 1 - (1 + a₀) / 2 = (1 - a₀) / 2 by ring,
      show 1 - (1 + a₁) / 2 = (1 - a₁) / 2 by ring]
  simp_rw [hrow, ← sum_mul, (isProbDist_uniformRegister k).sum_eq_one, one_mul]

/-- Trajectory KL divergence bound (`eq:register-path-kl-bound`):
$D_{\mathrm{KL}}(\mathbb{P}_{P_0^{\mathrm{dr}}}^{(m)} \| \mathbb{P}_{P_1^{\mathrm{dr}}}^{(m)}) \le
12 L^2 (m - 1) \frac{\xi^2 \varepsilon^2}{k}$. -/
theorem toReal_klDiv_trajectoryLaw_delayedRegister_le
    {ξ ε : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1 / 4) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    {k m : ℕ} (hk : delayedRegisterK0 ≤ k) (hm : 1 ≤ m) :
    (InformationTheory.klDiv
      (trajectoryLaw (delayedRegisterMatrix k (delayedRegisterA0 k ξ ε))
        (isStochasticMatrix_delayedRegisterA0 k hξ0 hξ1 hε0 hε1)
        (uniformRegister k) (isProbDist_uniformRegister k) m)
      (trajectoryLaw (delayedRegisterMatrix k (delayedRegisterA1 k ξ ε))
        (isStochasticMatrix_delayedRegisterA1 k hξ0 hξ1 hε0 hε1)
        (uniformRegister k) (isProbDist_uniformRegister k) m)).toReal ≤
      12 * rademacherLipConst ^ 2 * ((m - 1 : ℕ) : ℝ) * (ξ ^ 2 * ε ^ 2) / (k : ℝ) := by
  have hk1 : 1 ≤ k := one_le_delayedRegisterK0.trans hk
  have hk883 : 883 ≤ k := eightEightThree_le_delayedRegisterK0.trans hk
  obtain ⟨_, _, _, ha0_lt_a1, ha1_le3, hdiff_le, _⟩ :=
    delayedRegister_calibration hξ0 hξ1 hε0 hε1 hk
  have ha0_mem := delayedRegisterA0_mem_Ico k hξ0 hξ1 hε0 hε1
  have ha1_mem := delayedRegisterA1_mem_Ico k hξ0 hξ1 hε0 hε1
  have hP₀ := isStochasticMatrix_delayedRegisterA0 k hξ0 hξ1 hε0 hε1
  have hP₁ := isStochasticMatrix_delayedRegisterA1 k hξ0 hξ1 hε0 hε1
  have hπ := isProbDist_uniformRegister k
  have hπ₀ := isStationaryMeasure_delayedRegisterMatrix hk1 (delayedRegisterA0 k ξ ε)
  have hPQ := delayedRegisterMatrix_zero_imp_zero hk1 (a₀ := delayedRegisterA0 k ξ ε)
    ha1_mem.1 ha1_mem.2
  have hkl_le := toReal_klDiv_trajectoryLaw_le hP₀ hP₁ hπ hπ₀ hPQ hm
  rw [oneStepKL_delayedRegisterMatrix hk1] at hkl_le
  have hrade := bernoulliKL_rademacher_le
    (u := delayedRegisterA0 k ξ ε) (v := delayedRegisterA1 k ξ ε)
    (by linarith [ha0_mem.1]) (by linarith [ha0_mem.2])
    (by linarith [ha1_mem.1]) ha1_mem.2
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hsq_num : (delayedRegisterA0 k ξ ε - delayedRegisterA1 k ξ ε) ^ 2 ≤
      9 * rademacherLipConst ^ 2 * (ξ ^ 2 * ε ^ 2) / (k : ℝ) := by
    rw [show (delayedRegisterA0 k ξ ε - delayedRegisterA1 k ξ ε) ^ 2 =
        (delayedRegisterA1 k ξ ε - delayedRegisterA0 k ξ ε) ^ 2 by ring]
    calc (delayedRegisterA1 k ξ ε - delayedRegisterA0 k ξ ε) ^ 2
        ≤ (rademacherLipConst * (3 * ξ * ε) / Real.sqrt k) ^ 2 :=
          pow_le_pow_left₀ (by linarith) hdiff_le 2
      _ = 9 * rademacherLipConst ^ 2 * (ξ ^ 2 * ε ^ 2) / (k : ℝ) := by
          rw [div_pow, Real.sq_sqrt hk_pos.le]; ring
  have hden_ge : (3 / 4 : ℝ) ≤ 1 - (delayedRegisterA1 k ξ ε) ^ 2 := by
    have h1 : (delayedRegisterA1 k ξ ε) ^ 2 ≤ (3 / Real.sqrt k) ^ 2 :=
      pow_le_pow_left₀ ha1_mem.1 ha1_le3 2
    rw [div_pow, Real.sq_sqrt hk_pos.le] at h1
    have h9k : (3 : ℝ) ^ 2 / (k : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hk_pos (by norm_num)]
      have hk36 : (36 : ℝ) ≤ k := by exact_mod_cast (by omega : 36 ≤ k)
      linarith
    linarith
  have hkl_step : bernoulliKL ((1 + delayedRegisterA0 k ξ ε) / 2)
      ((1 + delayedRegisterA1 k ξ ε) / 2) ≤
      12 * rademacherLipConst ^ 2 * (ξ ^ 2 * ε ^ 2) / (k : ℝ) := by
    calc bernoulliKL ((1 + delayedRegisterA0 k ξ ε) / 2) ((1 + delayedRegisterA1 k ξ ε) / 2)
        ≤ (delayedRegisterA0 k ξ ε - delayedRegisterA1 k ξ ε) ^ 2 /
            (1 - (delayedRegisterA1 k ξ ε) ^ 2) := hrade
      _ ≤ (9 * rademacherLipConst ^ 2 * (ξ ^ 2 * ε ^ 2) / (k : ℝ)) / (3 / 4 : ℝ) :=
          div_le_div₀ (by positivity) hsq_num (by norm_num) hden_ge
      _ = 12 * rademacherLipConst ^ 2 * (ξ ^ 2 * ε ^ 2) / (k : ℝ) := by ring
  calc (InformationTheory.klDiv (trajectoryLaw _ hP₀ (uniformRegister k) hπ m)
          (trajectoryLaw _ hP₁ (uniformRegister k) hπ m)).toReal
      ≤ ((m - 1 : ℕ) : ℝ) * bernoulliKL ((1 + delayedRegisterA0 k ξ ε) / 2)
          ((1 + delayedRegisterA1 k ξ ε) / 2) := hkl_le
    _ ≤ ((m - 1 : ℕ) : ℝ) * (12 * rademacherLipConst ^ 2 * (ξ ^ 2 * ε ^ 2) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hkl_step (Nat.cast_nonneg _)
    _ = 12 * rademacherLipConst ^ 2 * ((m - 1 : ℕ) : ℝ) * (ξ ^ 2 * ε ^ 2) / (k : ℝ) := by ring

/-- Delayed-register lower bound instantiated at the explicit threshold `delayedRegisterK0`. -/
theorem thm_register_lower_at_K0
    {ξ ε : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1 / 4) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    {k m : ℕ} (hk : delayedRegisterK0 ≤ k) (hm : 1 ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (est : Kernel (Fin m → (Fin k → Bool)) ℕ) [IsMarkovKernel est]
    (herr₀ : estimatorFailureProb (delayedRegisterMatrix k (delayedRegisterA0 k ξ ε))
      (isStochasticMatrix_delayedRegisterA0 k hξ0 hξ1 hε0 hε1)
      (uniformRegister k) (isProbDist_uniformRegister k) m ξ ε est ≤ δ)
    (herr₁ : estimatorFailureProb (delayedRegisterMatrix k (delayedRegisterA1 k ξ ε))
      (isStochasticMatrix_delayedRegisterA1 k hξ0 hξ1 hε0 hε1)
      (uniformRegister k) (isProbDist_uniformRegister k) m ξ ε est ≤ δ) :
    (((delayedRegisterMatrix k (delayedRegisterA0 k ξ ε)).mixingTime
        (uniformRegister k) (1 / 4) : ℝ) /
        (48 * Real.pi * Real.exp 34 * ξ ^ 2 * ε ^ 2) *
        Real.log (1 / (4 * δ)) ≤ ((m - 1 : ℕ) : ℝ)) ∧
    (((delayedRegisterMatrix k (delayedRegisterA1 k ξ ε)).mixingTime
        (uniformRegister k) (1 / 4) : ℝ) /
        (48 * Real.pi * Real.exp 34 * ξ ^ 2 * ε ^ 2) *
        Real.log (1 / (4 * δ)) ≤ ((m - 1 : ℕ) : ℝ)) := by
  have hk1 : 1 ≤ k := one_le_delayedRegisterK0.trans hk
  have ha1_mem := delayedRegisterA1_mem_Ico k hξ0 hξ1 hε0 hε1
  have hP₀ := isStochasticMatrix_delayedRegisterA0 k hξ0 hξ1 hε0 hε1
  have hP₁ := isStochasticMatrix_delayedRegisterA1 k hξ0 hξ1 hε0 hε1
  have hπ := isProbDist_uniformRegister k
  have hPQ := delayedRegisterMatrix_zero_imp_zero hk1 (a₀ := delayedRegisterA0 k ξ ε)
    ha1_mem.1 ha1_mem.2
  have hfin := klDiv_trajectoryLaw_ne_top hP₀ hP₁ hπ hPQ hm
  obtain ⟨h0_scales, h1_scales, _, hdisj⟩ :=
    lem_delayed_register_mixing_scales hξ0 hξ1 hε0 hε1 hk
  have hbh := twoPoint_bretagnolleHuber_estimator_bound hP₀ hP₁ hπ hπ hfin hdisj est herr₀ herr₁
  have hkl := toReal_klDiv_trajectoryLaw_delayedRegister_le hξ0 hξ1 hε0 hε1 hk hm
  have hLipSq : rademacherLipConst ^ 2 = 2 * Real.pi * Real.exp 34 := by
    rw [rademacherLipConst_def, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    norm_num
  have hL_pos : 0 < rademacherLipConst := rademacherLipConst_pos
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hden_pos : 0 < 12 * rademacherLipConst ^ 2 * (ξ ^ 2 * ε ^ 2) := by positivity
  have hmul := mul_le_mul_of_nonneg_left (hbh.trans hkl) (div_nonneg hk_pos.le hden_pos.le)
  have hcancel : (k : ℝ) / (12 * rademacherLipConst ^ 2 * (ξ ^ 2 * ε ^ 2)) *
      (12 * rademacherLipConst ^ 2 * ((m - 1 : ℕ) : ℝ) * (ξ ^ 2 * ε ^ 2) / (k : ℝ)) =
      ((m - 1 : ℕ) : ℝ) := by
    have hξne : ξ ≠ 0 := hξ0.ne'
    have hεne : ε ≠ 0 := hε0.ne'
    have hLne : rademacherLipConst ≠ 0 := hL_pos.ne'
    have hkne : (k : ℝ) ≠ 0 := hk_pos.ne'
    field_simp
  rw [hcancel] at hmul
  have hlog_nn : 0 ≤ Real.log (1 / (4 * δ)) := by
    apply Real.log_nonneg; rw [one_le_div (by positivity)]; linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hstep (tmix : ℕ) (htmix : tmix ≤ 2 * k) :
      (tmix : ℝ) / (48 * Real.pi * Real.exp 34 * ξ ^ 2 * ε ^ 2) *
          Real.log (1 / (4 * δ)) ≤ ((m - 1 : ℕ) : ℝ) := by
    have htmix_r : (tmix : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast htmix
    have hdiv_le : (tmix : ℝ) / (48 * Real.pi * Real.exp 34 * ξ ^ 2 * ε ^ 2) ≤
        (k : ℝ) / (12 * rademacherLipConst ^ 2 * (ξ ^ 2 * ε ^ 2)) := by
      rw [hLipSq]
      calc (tmix : ℝ) / (48 * Real.pi * Real.exp 34 * ξ ^ 2 * ε ^ 2)
          ≤ (2 * (k : ℝ)) / (48 * Real.pi * Real.exp 34 * ξ ^ 2 * ε ^ 2) := by gcongr
        _ = (k : ℝ) / (12 * (2 * Real.pi * Real.exp 34) * (ξ ^ 2 * ε ^ 2)) := by ring
    exact (mul_le_mul_of_nonneg_right hdiv_le hlog_nn).trans hmul
  exact ⟨hstep _ (h0_scales.2.1.trans' h0_scales.1),
    hstep _ (h1_scales.2.1.trans' h1_scales.1)⟩

/-- Main Delayed-Register Theorem (`thm:register-lower`, `eq:register-rate`): there exists
$K_0 \ge 1$ such that for all $0 < \xi, \varepsilon \le 1/4$, $k \ge K_0$, $m \ge 1$,
$0 < \delta < 1/4$, and every randomized estimator `est`, uniform risk at most $\delta$ on both
$P_0^{\mathrm{dr}}$ and $P_1^{\mathrm{dr}}$ implies
$m - 1 \ge \frac{t_{\mathrm{mix}, P_i^{\mathrm{dr}}}}{48 \pi e^{34} \xi^2 \varepsilon^2}
\log\frac{1}{4\delta}$ for both $i \in \{0, 1\}$. -/
theorem thm_register_lower :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧
      ∀ {ξ ε : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1 / 4) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
        {k m : ℕ}, K₀ ≤ k → 1 ≤ m →
          ∀ {δ : ℝ}, 0 < δ → δ < 1 / 4 →
            ∀ (est : Kernel (Fin m → (Fin k → Bool)) ℕ) [IsMarkovKernel est],
              estimatorFailureProb (delayedRegisterMatrix k (delayedRegisterA0 k ξ ε))
                (isStochasticMatrix_delayedRegisterA0 k hξ0 hξ1 hε0 hε1)
                (uniformRegister k) (isProbDist_uniformRegister k) m ξ ε est ≤ δ →
              estimatorFailureProb (delayedRegisterMatrix k (delayedRegisterA1 k ξ ε))
                (isStochasticMatrix_delayedRegisterA1 k hξ0 hξ1 hε0 hε1)
                (uniformRegister k) (isProbDist_uniformRegister k) m ξ ε est ≤ δ →
              (((delayedRegisterMatrix k (delayedRegisterA0 k ξ ε)).mixingTime
                  (uniformRegister k) (1 / 4) : ℝ) /
                  (48 * Real.pi * Real.exp 34 * ξ ^ 2 * ε ^ 2) *
                  Real.log (1 / (4 * δ)) ≤ ((m - 1 : ℕ) : ℝ)) ∧
              (((delayedRegisterMatrix k (delayedRegisterA1 k ξ ε)).mixingTime
                  (uniformRegister k) (1 / 4) : ℝ) /
                  (48 * Real.pi * Real.exp 34 * ξ ^ 2 * ε ^ 2) *
                  Real.log (1 / (4 * δ)) ≤ ((m - 1 : ℕ) : ℝ)) :=
  by
    refine ⟨delayedRegisterK0, one_le_delayedRegisterK0, ?_⟩
    intro ξ ε hξ0 hξ1 hε0 hε1 k m hk hm δ hδ0 hδ1 est _ herr₀ herr₁
    exact thm_register_lower_at_K0 hξ0 hξ1 hε0 hε1 hk hm hδ0 hδ1 est herr₀ herr₁

/-- Remark (`rem:confidence-log-refinement`) for the delayed-register chain: for
$0 < \delta \le 1/16$, $\log(1/(4\delta))$ can be replaced by $\frac{1}{3}\log(4/\delta)$. -/
theorem rem_dr_confidence_log_refinement
    {ξ ε : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1 / 4) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    {k m : ℕ} (hk : delayedRegisterK0 ≤ k) (hm : 1 ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (est : Kernel (Fin m → (Fin k → Bool)) ℕ) [IsMarkovKernel est]
    (herr₀ : estimatorFailureProb (delayedRegisterMatrix k (delayedRegisterA0 k ξ ε))
      (isStochasticMatrix_delayedRegisterA0 k hξ0 hξ1 hε0 hε1)
      (uniformRegister k) (isProbDist_uniformRegister k) m ξ ε est ≤ δ)
    (herr₁ : estimatorFailureProb (delayedRegisterMatrix k (delayedRegisterA1 k ξ ε))
      (isStochasticMatrix_delayedRegisterA1 k hξ0 hξ1 hε0 hε1)
      (uniformRegister k) (isProbDist_uniformRegister k) m ξ ε est ≤ δ) :
    (((delayedRegisterMatrix k (delayedRegisterA0 k ξ ε)).mixingTime
        (uniformRegister k) (1 / 4) : ℝ) /
        (48 * Real.pi * Real.exp 34 * ξ ^ 2 * ε ^ 2) *
        ((1 / 3 : ℝ) * Real.log (4 / δ)) ≤ ((m - 1 : ℕ) : ℝ)) ∧
    (((delayedRegisterMatrix k (delayedRegisterA1 k ξ ε)).mixingTime
        (uniformRegister k) (1 / 4) : ℝ) /
        (48 * Real.pi * Real.exp 34 * ξ ^ 2 * ε ^ 2) *
        ((1 / 3 : ℝ) * Real.log (4 / δ)) ≤ ((m - 1 : ℕ) : ℝ)) := by
  obtain ⟨h0, h1⟩ :=
    thm_register_lower_at_K0 hξ0 hξ1 hε0 hε1 hk hm hδ0 (by linarith) est herr₀ herr₁
  have hlog := lem_confidence_log_refinement hδ0 hδ1
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcoef_nn (a : ℝ) :
      0 ≤ ((delayedRegisterMatrix k a).mixingTime (uniformRegister k) (1 / 4) : ℝ) /
        (48 * Real.pi * Real.exp 34 * ξ ^ 2 * ε ^ 2) := by positivity
  exact ⟨(mul_le_mul_of_nonneg_left hlog (hcoef_nn _)).trans h0,
    (mul_le_mul_of_nonneg_left hlog (hcoef_nn _)).trans h1⟩

/-- Non-vacuity witness for the delayed-register construction: at $\xi = 1/4$, $\varepsilon = 1/4$,
$k = K_0 \ge 883$, and $\delta = 1/16$, the parameters satisfy $0 < a_0 < a_1 < 1$,
$P_0^{\mathrm{dr}} \ne P_1^{\mathrm{dr}}$ have disjoint tolerance bands, and the sample-complexity
lower bound is strictly positive. -/
theorem delayedRegister_nonvacuous :
    883 ≤ delayedRegisterK0 ∧
    0 < delayedRegisterA0 delayedRegisterK0 (1 / 4) (1 / 4) ∧
    delayedRegisterA0 delayedRegisterK0 (1 / 4) (1 / 4) <
      delayedRegisterA1 delayedRegisterK0 (1 / 4) (1 / 4) ∧
    delayedRegisterA1 delayedRegisterK0 (1 / 4) (1 / 4) < 1 ∧
    delayedRegisterMatrix delayedRegisterK0 (delayedRegisterA0 delayedRegisterK0 (1 / 4) (1 / 4)) ≠
      delayedRegisterMatrix delayedRegisterK0
        (delayedRegisterA1 delayedRegisterK0 (1 / 4) (1 / 4)) ∧
    Disjoint
      (toleranceBand (delayedRegisterMatrix delayedRegisterK0
          (delayedRegisterA0 delayedRegisterK0 (1 / 4) (1 / 4)))
        (uniformRegister delayedRegisterK0) (1 / 4) (1 / 4))
      (toleranceBand (delayedRegisterMatrix delayedRegisterK0
          (delayedRegisterA1 delayedRegisterK0 (1 / 4) (1 / 4)))
        (uniformRegister delayedRegisterK0) (1 / 4) (1 / 4)) ∧
    0 < ((delayedRegisterMatrix delayedRegisterK0
          (delayedRegisterA0 delayedRegisterK0 (1 / 4) (1 / 4))).mixingTime
        (uniformRegister delayedRegisterK0) (1 / 4) : ℝ) /
        (48 * Real.pi * Real.exp 34 * (1 / 4 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) *
        Real.log (1 / (4 * (1 / 16 : ℝ))) := by
  have hξ0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hε0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hk1 : 1 ≤ delayedRegisterK0 := one_le_delayedRegisterK0
  obtain ⟨_, _, ha0_pos, ha01, _, _, _⟩ :=
    delayedRegister_calibration hξ0 le_rfl hε0 le_rfl le_rfl
  have ha1_lt := (delayedRegisterA1_mem_Ico delayedRegisterK0 hξ0 le_rfl hε0 le_rfl).2
  obtain ⟨_, _, h0_eq, hdisj⟩ :=
    lem_delayed_register_mixing_scales hξ0 le_rfl hε0 le_rfl le_rfl
  have hP_ne : delayedRegisterMatrix delayedRegisterK0
      (delayedRegisterA0 delayedRegisterK0 (1 / 4) (1 / 4)) ≠
      delayedRegisterMatrix delayedRegisterK0
        (delayedRegisterA1 delayedRegisterK0 (1 / 4) (1 / 4)) := by
    intro h
    let x₀ : Fin delayedRegisterK0 → Bool := fun _ ↦ true
    let y₀ := shiftAppend hk1 x₀ true
    have heq := congr_fun (congr_fun h x₀) y₀
    have hlast : x₀ ⟨0, hk1⟩ = y₀ ⟨delayedRegisterK0 - 1, by omega⟩ := by
      dsimp only [y₀]; rw [shiftAppend_last]
    simp [delayedRegisterMatrix_apply hk1, y₀, shiftAppend_prefix, hlast] at heq
    linarith
  have htmix_pos : (0 : ℝ) < ((delayedRegisterMatrix delayedRegisterK0
      (delayedRegisterA0 delayedRegisterK0 (1 / 4) (1 / 4))).mixingTime
      (uniformRegister delayedRegisterK0) (1 / 4) : ℝ) := by
    rw [h0_eq.1]; exact_mod_cast hk1
  have hlog_pos : 0 < Real.log (1 / (4 * (1 / 16 : ℝ))) := by
    rw [show (1 : ℝ) / (4 * (1 / 16 : ℝ)) = 4 by norm_num]; exact Real.log_pos (by norm_num)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  exact ⟨eightEightThree_le_delayedRegisterK0, ha0_pos, ha01, ha1_lt, hP_ne, hdisj, by positivity⟩

end MainTheorem

end Papers.arxiv_2610_10860
