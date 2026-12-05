module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Bun, Mandar Juvekar, Samuel King, "QMA
   Lower Bounds for Batch Verification via Approximate Degree", arXiv:2607.08888,
   https://arxiv.org/abs/2607.08888, DOI: https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.69.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08888.SBQPCorollaries

import CslibFrontier.Computability.QueryComplexity.Quantum.Composition
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Section 4.1: QMA Query Complexity Lower Bounds for Batch Verification

This module formalizes Section 4.1 of `arXiv:2607.08888`:

1. `qma_to_sbqp` (`l:qma-to-sbqp`, `qma-dt-batch-ver.tex:4-22`): every `w`-witness, `q`-query
   QMA protocol for `f` yields a `(2^{w+2}, ε)`-SBQP approximation of degree
   `O(q * max(w, log₂(1/ε)))`.
2. `qma_dt_tradeoffs_c_big` (`t:qma-dt-tradeoffs-c-big`, `qma-dt-batch-ver.tex:28-46`):
   smooth witness–query tradeoff `q = Ω(d √(m / w))` when `adeg_{1 - 1/m}(f) > d`.
3. `dnf_batch_verification` (unlabeled DNF Corollary, `qma-dt-batch-ver.tex:51-86`, and
   `thm:informal-dnf`): matching upper and lower bounds for batch verifying DNFs.
4. `qma_dt_lb_small_error` (`t:qma-dt-lb-small-error`, `qma-dt-batch-ver.tex:90-109`, and
   `thm:informal-generic`): batch-verification lower bounds from `adeg_{1 - m^{-c}}(f)` and
   `adeg_{1/3}(f)`.
-/

public section

open scoped BigOperators
open Finset Cslib Cslib.BitString Cslib.Quantum Cslib.Logic.PL PaperLib.QueryComplexity

namespace Papers.arxiv_2607_08888

/-! ### Helper: Exact Classical QMA Query Protocol and `qmaQueryComplexity` Lower-Bound Wrapper -/

/-- Every Boolean function `f : BitString N → Bool` on `N ≥ 1` inputs is computed exactly (error
`0`) by a witness-free (`w = 0`) `N`-query `QMAQueryProtocol`. -/
lemma exists_qmaQueryProtocol_exact {N : ℕ} (hN : 1 ≤ N) (f : BooleanFunction N) :
    ∃ P : QMAQueryProtocol N 0, P.Computes f 0 0 ∧ P.queries = N := by
  classical
  let swapBit (i : Fin N) : Equiv.Perm (Fin N × Bool × (BitString 0 × BitString N)) :=
    { toFun := fun p => (p.1, p.2.2.2 i, (p.2.2.1, Function.update p.2.2.2 i p.2.1))
      invFun := fun p => (p.1, p.2.2.2 i, (p.2.2.1, Function.update p.2.2.2 i p.2.1))
      left_inv := fun ⟨q, b, u, mem⟩ => by
        simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
      right_inv := fun ⟨q, b, u, mem⟩ => by
        simp only [Function.update_self, Function.update_idem, Function.update_eq_self] }
  let shiftQ (i j : Fin N) : Equiv.Perm (Fin N × Bool × (BitString 0 × BitString N)) :=
    { toFun := fun p => (Equiv.swap i j p.1, p.2)
      invFun := fun p => (Equiv.swap i j p.1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let hadCtrlE : State N (BitString 0 × BitString N) ≃ₗᵢ[ℂ]
      State N (BitString 0 × BitString N) :=
    LinearIsometryEquiv.ofSurjective hadCtrl
      (LinearMap.injective_iff_surjective.mp
        (show Function.Injective (hadCtrl (N := N) (W := BitString 0 × BitString N)).toLinearMap
          from (hadCtrl (N := N) (W := BitString 0 × BitString N)).injective))
  have hhadE : ∀ ξ, hadCtrlE ξ = hadCtrl ξ := fun _ => rfl
  let stepU (t : ℕ) : State N (BitString 0 × BitString N) ≃ₗᵢ[ℂ]
      State N (BitString 0 × BitString N) :=
    if h0 : t = 0 then hadCtrlE
    else if ht : t < N then
      ((hadCtrlE.trans (permute (swapBit ⟨t - 1, by omega⟩))).trans
        (permute (shiftQ ⟨t - 1, by omega⟩ ⟨t, ht⟩))).trans hadCtrlE
    else if hlast : t = N then
      hadCtrlE.trans (permute (swapBit ⟨N - 1, by omega⟩))
    else LinearIsometryEquiv.refl ℂ _
  let P : QMAQueryProtocol N 0 :=
    { Work := BitString N
      queries := N
      unitary := stepU
      initWork := (⟨0, hN⟩, false, fun _ => false)
      accept := Finset.univ.filter fun p => f p.2.2.2 = true }
  have hrun_inv : ∀ (x : BitString N) (ψ : EuclideanSpace ℂ (BitString 0)) (t : ℕ) (ht : t < N),
      Cslib.Quantum.run (fun s => (P.unitary s).toLinearIsometry) (P.embedWitness ψ) x t =
        hadCtrl (WithLp.toLp 2 fun p : Fin N × Bool × (BitString 0 × BitString N) =>
          if p.1 = ⟨t, ht⟩ ∧ p.2.1 = false ∧
              p.2.2.2 = (fun j : Fin N => if j.1 < t then x j else false) then
            ψ.ofLp p.2.2.1
          else 0) := by
    intro x ψ t
    induction t with
    | zero =>
      intro ht
      simp only [Cslib.Quantum.run, P, stepU, ↓reduceDIte, LinearIsometryEquiv.coe_toLinearIsometry,
        hhadE]
      congr 1; ext p
      simp only [QMAQueryProtocol.embedWitness_apply, not_lt_zero, ↓reduceIte]
      by_cases hp : p.1 = ⟨0, hN⟩ ∧ p.2.1 = false ∧ p.2.2.2 = fun _ => false
      · rcases hp with ⟨h1, h2, h3⟩
        simp [h1, h2, h3]
      · have hNe : (p.1, p.2.1, p.2.2.2) ≠ (⟨0, hN⟩, false, fun _ => false) := by
          intro heq; apply hp
          exact ⟨congrArg Prod.fst heq, congrArg (fun q => q.2.1) heq,
            congrArg (fun q => q.2.2) heq⟩
        simp [hp, hNe]
    | succ t ih =>
      intro ht
      have ht' : t < N := by omega
      simp only [Cslib.Quantum.run, P, stepU, show t + 1 ≠ 0 by omega, ↓reduceDIte, ht,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.trans_apply, hhadE]
      rw [ih ht']
      congr 1
      have hhad :
          hadCtrl (phaseOracle x (hadCtrl
            (WithLp.toLp 2 fun p : Fin N × Bool × (BitString 0 × BitString N) =>
            if p.1 = ⟨t, ht'⟩ ∧ p.2.1 = false ∧
                p.2.2.2 = (fun j : Fin N => if j.1 < t then x j else false) then
              ψ.ofLp p.2.2.1
            else 0))) =
          WithLp.toLp 2 fun p : Fin N × Bool × (BitString 0 × BitString N) =>
            if p.1 = ⟨t, ht'⟩ ∧ p.2.1 = x ⟨t, ht'⟩ ∧
                p.2.2.2 = (fun j : Fin N => if j.1 < t then x j else false) then
              ψ.ofLp p.2.2.1
            else 0 := by
        rw [hadCtrl_phaseOracle_hadCtrl_eq_permute]
        ext p; simp only [permute_apply, bitFlip, Equiv.coe_fn_symm_mk]
        by_cases h1 : p.1 = ⟨t, ht'⟩
        · by_cases h2 : p.2.2.2 = fun j : Fin N => if j.1 < t then x j else false
          · by_cases hb : p.2.1 = x ⟨t, ht'⟩
            · simp only [h1, h2, hb, Bool.xor_self, and_self, ↓reduceIte]
            · have hxor : (p.2.1 ^^ x ⟨t, ht'⟩) ≠ false := by
                cases hp2 : p.2.1 <;> cases hx : x ⟨t, ht'⟩ <;> simp_all
              simp only [h1, h2, hb, hxor, Bool.true_eq_false, and_false, false_and, ↓reduceIte]
          · simp only [h1, h2, and_false, ↓reduceIte]
        · simp only [h1, false_and, ↓reduceIte]
      rw [hhad]
      ext p
      simp only [permute_apply, swapBit, shiftQ, Equiv.coe_fn_symm_mk,
        show t + 1 - 1 = t by omega]
      by_cases hp1 : p.1 = ⟨t + 1, ht⟩
      · simp only [hp1, Equiv.swap_apply_right, true_and]
        have hmem_iff : (Function.update p.2.2.2 ⟨t, ht'⟩ p.2.1 =
              fun j : Fin N => if j.1 < t then x j else false) ∧
            p.2.2.2 ⟨t, ht'⟩ = x ⟨t, ht'⟩ ↔
            p.2.1 = false ∧ p.2.2.2 = (fun j : Fin N => if j.1 < t + 1 then x j else false) := by
          constructor
          · rintro ⟨hupd, hxt⟩
            have h0 := congr_fun hupd ⟨t, ht'⟩
            simp only [Function.update_self, lt_self_iff_false, ↓reduceIte] at h0
            refine ⟨h0, funext fun j => ?_⟩
            by_cases hjt : j = ⟨t, ht'⟩
            · subst hjt; simp [hxt]
            · have hj := congr_fun hupd j
              simp only [Function.update_of_ne hjt] at hj
              rw [hj]
              have hne_val : j.1 ≠ t := fun hv => hjt (Fin.ext hv)
              by_cases hlt : j.1 < t
              · simp [hlt, show j.1 < t + 1 by omega]
              · simp [hlt, show ¬ (j.1 < t + 1) by omega]
          · rintro ⟨hp2, hmem⟩
            refine ⟨funext fun j => ?_, by rw [hmem]; simp⟩
            by_cases hjt : j = ⟨t, ht'⟩
            · subst hjt; simp [hp2]
            · rw [Function.update_of_ne hjt, hmem]
              have hne_val : j.1 ≠ t := fun hv => hjt (Fin.ext hv)
              by_cases hlt : j.1 < t
              · simp [hlt, show j.1 < t + 1 by omega]
              · simp [hlt, show ¬ (j.1 < t + 1) by omega]
        by_cases hrhs : p.2.1 = false ∧
          p.2.2.2 = fun j : Fin N => if j.1 < t + 1 then x j else false
        · have hlhs := hmem_iff.mpr hrhs
          rw [hlhs.1, hlhs.2, hrhs.1, hrhs.2]
          simp only [and_self, ↓reduceIte]
        · have hnlhs : ¬ ((Function.update p.2.2.2 ⟨t, ht'⟩ p.2.1 =
              fun j : Fin N => if j.1 < t then x j else false) ∧
            p.2.2.2 ⟨t, ht'⟩ = x ⟨t, ht'⟩) := fun h => hrhs (hmem_iff.mp h)
          simp only [hrhs, ↓reduceIte]
          by_cases h2 : p.2.2.2 ⟨t, ht'⟩ = x ⟨t, ht'⟩
          · have h3 : Function.update p.2.2.2 ⟨t, ht'⟩ p.2.1 ≠
                fun j : Fin N => if j.1 < t then x j else false := fun h => hnlhs ⟨h, h2⟩
            simp only [h2, h3, and_false, ↓reduceIte]
          · simp only [h2, false_and, ↓reduceIte]
      · have hsw : Equiv.swap (⟨t, ht'⟩ : Fin N) ⟨t + 1, ht⟩ p.1 ≠ ⟨t, ht'⟩ := by
          intro h
          apply hp1
          have := congrArg (Equiv.swap (⟨t, ht'⟩ : Fin N) ⟨t + 1, ht⟩) h
          simpa using this
        simp [hp1, hsw]
  have hrun_final : ∀ (x : BitString N) (ψ : EuclideanSpace ℂ (BitString 0)),
      P.runState x ψ =
        WithLp.toLp 2 fun p : Fin N × Bool × (BitString 0 × BitString N) =>
          if p.1 = ⟨N - 1, by omega⟩ ∧ p.2.1 = false ∧ p.2.2.2 = x then ψ.ofLp p.2.2.1 else 0 := by
    intro x ψ
    rw [QMAQueryProtocol.runState_eq_run]
    have hN_eq : P.queries = (N - 1) + 1 := by simp [P]; omega
    conv_lhs => rw [hN_eq]
    simp only [Cslib.Quantum.run, P, stepU, show (N - 1) + 1 = N by omega,
      show N ≠ 0 by omega, lt_irrefl N, ↓reduceDIte,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.trans_apply, hhadE]
    rw [hrun_inv x ψ (N - 1) (by omega)]
    rw [hadCtrl_phaseOracle_hadCtrl_eq_permute]
    ext p
    simp only [permute_apply, swapBit, bitFlip, Equiv.coe_fn_symm_mk]
    by_cases hp1 : p.1 = ⟨N - 1, by omega⟩
    · simp only [hp1, true_and]
      have hmem_iff : ((p.2.2.2 ⟨N - 1, by omega⟩ ^^ x ⟨N - 1, by omega⟩) = false ∧
            Function.update p.2.2.2 ⟨N - 1, by omega⟩ p.2.1 =
              fun j : Fin N => if j.1 < N - 1 then x j else false) ↔
          p.2.1 = false ∧ p.2.2.2 = x := by
        constructor
        · rintro ⟨hxor, hupd⟩
          have h0 := congr_fun hupd ⟨N - 1, by omega⟩
          simp only [Function.update_self, lt_self_iff_false, ↓reduceIte] at h0
          have hlast : p.2.2.2 ⟨N - 1, by omega⟩ = x ⟨N - 1, by omega⟩ := by
            cases hp2 : p.2.2.2 ⟨N - 1, by omega⟩ <;> cases hx : x ⟨N - 1, by omega⟩ <;> simp_all
          refine ⟨h0, funext fun j => ?_⟩
          by_cases hj : j = ⟨N - 1, by omega⟩
          · subst hj; exact hlast
          · have h1 := congr_fun hupd j
            rw [Function.update_of_ne hj] at h1
            rw [h1]
            have hlt : j.1 < N - 1 := by
              have := j.2; have : j.1 ≠ N - 1 := fun hv => hj (Fin.ext hv); omega
            simp [hlt]
        · rintro ⟨hp2, rfl⟩
          refine ⟨by simp, funext fun j => ?_⟩
          by_cases hj : j = ⟨N - 1, by omega⟩
          · subst hj; simp [hp2]
          · rw [Function.update_of_ne hj]
            have hlt : j.1 < N - 1 := by
              have := j.2; have : j.1 ≠ N - 1 := fun hv => hj (Fin.ext hv); omega
            simp [hlt]
      by_cases hrhs : p.2.1 = false ∧ p.2.2.2 = x
      · have hlhs := hmem_iff.mpr hrhs
        rw [hlhs.1, hlhs.2, hrhs.1, hrhs.2]
        simp only [and_self, ↓reduceIte]
      · simp only [hrhs, ↓reduceIte]
        by_cases h1 : (p.2.2.2 ⟨N - 1, by omega⟩ ^^ x ⟨N - 1, by omega⟩) = false
        · have h2 : Function.update p.2.2.2 ⟨N - 1, by omega⟩ p.2.1 ≠
              fun j : Fin N => if j.1 < N - 1 then x j else false :=
                fun h => hrhs (hmem_iff.mp ⟨h1, h⟩)
          simp only [h1, h2, and_false, ↓reduceIte]
        · simp only [h1, Bool.true_eq_false, false_and, ↓reduceIte]
    · simp only [hp1, false_and, ↓reduceIte]
  refine ⟨P, ⟨?_, ?_⟩, rfl⟩
  · intro x hfx
    let u0 : BitString 0 := fun i => Fin.elim0 i
    refine ⟨ket u0, norm_ket u0, ?_⟩
    rw [QMAQueryProtocol.acceptProb_eq_measureProb, hrun_final, measureProb]
    have hsum : ∑ p ∈ P.accept,
        ‖(WithLp.toLp 2 fun p : Fin N × Bool × (BitString 0 × BitString N) =>
          if p.1 = ⟨N - 1, by omega⟩ ∧ p.2.1 = false ∧ p.2.2.2 = x then
            (ket u0).ofLp p.2.2.1 else 0).ofLp p‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single (⟨N - 1, by omega⟩, false, (u0, x))]
      · simp [ket]
      · intro p _ hp
        by_cases hc : p.1 = ⟨N - 1, by omega⟩ ∧ p.2.1 = false ∧ p.2.2.2 = x
        · exfalso; apply hp; rcases p with ⟨q, b, u, mem⟩
          exact Prod.ext hc.1 (Prod.ext hc.2.1 (Prod.ext (Subsingleton.elim u u0) hc.2.2))
        · simp [hc]
      · intro hnot; exfalso; apply hnot
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
    rw [hsum]; norm_num
  · intro x hfx ψ _
    rw [QMAQueryProtocol.acceptProb_eq_measureProb, hrun_final, measureProb]
    have h0 : ∑ p ∈ P.accept,
        ‖(WithLp.toLp 2 fun p : Fin N × Bool × (BitString 0 × BitString N) =>
          if p.1 = ⟨N - 1, by omega⟩ ∧ p.2.1 = false ∧ p.2.2.2 = x then
            ψ.ofLp p.2.2.1 else 0).ofLp p‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hfp : f p.2.2.2 = true := (Finset.mem_filter.mp hp).2
      have hne : p.2.2.2 ≠ x := fun heq => by rw [heq, hfx] at hfp; exact Bool.false_ne_true hfp
      simp [hne]
    rw [h0]

/-- Lower bound helper for `qmaQueryComplexity`: if `N ≥ 1` and every `QMAQueryProtocol N w`
computing `f` with error `1/3` satisfies `B ≤ w + P.queries`, then `B ≤ qmaQueryComplexity f`. -/
lemma le_qmaQueryComplexity {N : ℕ} (hN : 1 ≤ N) {f : BooleanFunction N} {B : ℝ}
    (hB : ∀ {w : ℕ} (P : QMAQueryProtocol N w), P.Computes f (1 / 3) (1 / 3) →
      B ≤ (w + P.queries : ℝ)) :
    B ≤ (qmaQueryComplexity f : ℝ) := by
  obtain ⟨P₀, hP₀, _⟩ := exists_qmaQueryProtocol_exact hN f
  have hP₀' : P₀.Computes f (1 / 3) (1 / 3) :=
    ⟨fun x hx => let ⟨ψ, h1, h2⟩ := hP₀.1 x hx; ⟨ψ, h1, by linarith⟩,
     fun x hx ψ hψ => (hP₀.2 x hx ψ hψ).trans (by norm_num)⟩
  obtain ⟨w, P, hP, hEq⟩ := exists_protocol_eq_qmaQueryComplexity ⟨0, P₀, hP₀'⟩
  have hle := hB P hP
  rw [← hEq]
  simpa [Nat.cast_add] using hle

/-! ### Section 4.1: Lemma `l:qma-to-sbqp` -/

/-- **Lemma 4.1** (`l:qma-to-sbqp`, `qma-dt-batch-ver.tex:4-22`):
if `f : BitString n → Bool` has a `QMAQueryProtocol n w` with query complexity `q` and error `1/3`,
then for every `ε > 0` there is a `(2^{w+2}, ε)`-SBQP approximation to `f` of degree at most
`1160 * q * (w + ⌈log₂(1/ε)⌉₊ + 2)`. -/
theorem qma_to_sbqp {n w : ℕ} (P : QMAQueryProtocol n w) {f : BooleanFunction n}
    (hP : P.Computes f (1 / 3) (1 / 3)) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, d ≤ 1160 * P.queries * (w + ⌈Real.logb 2 (1 / ε)⌉₊ + 2) ∧
      HasSBQPApproxDeg d ((2 : ℝ) ^ (w + 2)) ε f := by
  let r : ℕ := w + 2 + ⌈Real.logb 2 (1 / ε)⌉₊
  obtain ⟨P', hP', hq'⟩ := marriott_watrous_query_amplification P
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 2 / 3)
    (by norm_num : (2 / 3 : ℝ) ≤ 1)
    (fun x hx => let ⟨ψ, h1, h2⟩ := hP.1 x hx; ⟨ψ, h1, by linarith⟩)
    hP.2 r
  let p : BitString n → ℝ := fun x => 1 - (2 : ℝ) ^ (w + 2) * P'.mixedAcceptProb x
  have hp_deg : p ∈ lowDegree ℝ (Fin n) (2 * P'.queries) := by
    have h1 : (fun _ : BitString n => (1 : ℝ)) ∈ lowDegree ℝ (Fin n) (2 * P'.queries) :=
      const_mem_lowDegree (2 * P'.queries) 1
    have h2 : (fun x : BitString n => (2 : ℝ) ^ (w + 2) * P'.mixedAcceptProb x) ∈
        lowDegree ℝ (Fin n) (2 * P'.queries) :=
      Submodule.smul_mem _ ((2 : ℝ) ^ (w + 2)) (mixedAcceptProb_mem_lowDegree P')
    exact Submodule.sub_mem _ h1 h2
  have h2r_half : (2 : ℝ) ^ (-(r : ℤ)) ≤ 1 / 2 := by
    have hr1 : (-(r : ℤ)) ≤ -1 := by omega
    calc (2 : ℝ) ^ (-(r : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hr1
      _ = 1 / 2 := by norm_num
  have h2r_eps : (2 : ℝ) ^ (w + 2) * (2 : ℝ) ^ (-(r : ℤ)) ≤ ε := by
    have hceil : Real.logb 2 (1 / ε) ≤ (⌈Real.logb 2 (1 / ε)⌉₊ : ℝ) := Nat.le_ceil _
    have hpow : 1 / ε ≤ (2 : ℝ) ^ (⌈Real.logb 2 (1 / ε)⌉₊ : ℕ) := by
      have h1 : (2 : ℝ) ^ (Real.logb 2 (1 / ε)) ≤ (2 : ℝ) ^ (⌈Real.logb 2 (1 / ε)⌉₊ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
      rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h1
      exact h1
    have hrew : (2 : ℝ) ^ (w + 2) * (2 : ℝ) ^ (-(r : ℤ)) =
        ((2 : ℝ) ^ (⌈Real.logb 2 (1 / ε)⌉₊ : ℕ))⁻¹ := by
      simp only [r, zpow_neg, zpow_natCast, pow_add]
      field_simp
    rw [hrew, inv_le_iff_one_le_mul₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hpow hε.le
    rw [div_mul_cancel₀ 1 hε.ne'] at hmul
    rwa [mul_comm]
  have hp_approx : IsSBQPApprox ((2 : ℝ) ^ (w + 2)) ε f p := by
    intro x
    have hmb := mixedAcceptProb_bounds_of_computes hP' x
    constructor
    · intro hfx
      obtain ⟨hlo, hhi⟩ := hmb.1 hfx
      have hhalf : (2 : ℝ) ^ (-(w : ℤ)) / 2 ≤ P'.mixedAcceptProb x := by
        have : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(w : ℤ)) ≤
          (1 - (2 : ℝ) ^ (-(r : ℤ))) * (2 : ℝ) ^ (-(w : ℤ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (w + 2) * P'.mixedAcceptProb x := by
        have hmul := mul_le_mul_of_nonneg_left hhalf (show (0 : ℝ) ≤
          (2 : ℝ) ^ (w + 2) by positivity)
        have hcalc : (2 : ℝ) ^ (w + 2) * ((2 : ℝ) ^ (-(w : ℤ)) / 2) = 2 := by
          rw [zpow_neg, zpow_natCast, pow_add]; field_simp
        linarith
      have h2le : (2 : ℝ) ^ (w + 2) * P'.mixedAcceptProb x ≤ (2 : ℝ) ^ (w + 2) := by
        have := mul_le_mul_of_nonneg_left hhi (show (0 : ℝ) ≤ (2 : ℝ) ^ (w + 2) by positivity)
        linarith
      simp only [p]; exact ⟨by linarith, by linarith⟩
    · intro hfx
      obtain ⟨hlo, hhi⟩ := hmb.2 hfx
      have h0 : 0 ≤ (2 : ℝ) ^ (w + 2) * P'.mixedAcceptProb x := mul_nonneg (by positivity) hlo
      have h1 : (2 : ℝ) ^ (w + 2) * P'.mixedAcceptProb x ≤ ε :=
        (mul_le_mul_of_nonneg_left hhi (by positivity)).trans h2r_eps
      simp only [p]; exact ⟨by linarith, by linarith⟩
  refine ⟨2 * P'.queries, ?_, p, hp_deg, hp_approx⟩
  have hceil_le : ⌈32 * (r : ℝ) / ((2 / 3 : ℝ) - 1 / 3) ^ 2⌉₊ ≤ 288 * r := by
    rw [show 32 * (r : ℝ) / ((2 / 3 : ℝ) - 1 / 3) ^ 2 = ((288 * r : ℕ) : ℝ) by push_cast; ring]
    exact Nat.ceil_natCast (288 * r) |>.le
  calc 2 * P'.queries
      ≤ 2 * (2 * P.queries * (⌈32 * (r : ℝ) / ((2 / 3 : ℝ) - 1 / 3) ^ 2⌉₊ + 1)) :=
        Nat.mul_le_mul_left 2 hq'
    _ ≤ 2 * (2 * P.queries * (288 * r + 1)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.add_le_add_right hceil_le 1))
    _ = 4 * P.queries * (288 * r + 1) := by ring
    _ ≤ 1160 * P.queries * r := by
        have : 4 * (288 * r + 1) ≤ 1160 * r := by omega
        calc 4 * P.queries * (288 * r + 1) = P.queries * (4 * (288 * r + 1)) := by ring
          _ ≤ P.queries * (1160 * r) := Nat.mul_le_mul_left _ this
          _ = 1160 * P.queries * r := by ring
    _ = 1160 * P.queries * (w + ⌈Real.logb 2 (1 / ε)⌉₊ + 2) := by
        simp only [r]; ring

/-- Asymptotic `O(q * max(w, log₂(1/ε)))` form of `qma_to_sbqp` for `0 < ε ≤ 1/2`. -/
lemma qma_to_sbqp_le_half {n w : ℕ} (P : QMAQueryProtocol n w) {f : BooleanFunction n}
    (hP : P.Computes f (1 / 3) (1 / 3)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ d : ℕ, (d : ℝ) ≤ 6000 * (P.queries : ℝ) * max (w : ℝ) (Real.logb 2 (1 / ε)) ∧
      HasSBQPApproxDeg d ((2 : ℝ) ^ (w + 2)) ε f := by
  obtain ⟨d, hd, happrox⟩ := qma_to_sbqp P hP hε
  refine ⟨d, ?_, happrox⟩
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (1 / ε) := by
    have h2 : (2 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h2
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  have hceil : (⌈Real.logb 2 (1 / ε)⌉₊ : ℝ) ≤ Real.logb 2 (1 / ε) + 1 :=
    (Nat.ceil_lt_add_one (by linarith)).le
  have hmax : (w : ℝ) + (⌈Real.logb 2 (1 / ε)⌉₊ : ℝ) + 2 ≤
      5 * max (w : ℝ) (Real.logb 2 (1 / ε)) := by
    have hw : (w : ℝ) ≤ max (w : ℝ) (Real.logb 2 (1 / ε)) := le_max_left _ _
    have hl : Real.logb 2 (1 / ε) ≤ max (w : ℝ) (Real.logb 2 (1 / ε)) := le_max_right _ _
    have h1 : (1 : ℝ) ≤ max (w : ℝ) (Real.logb 2 (1 / ε)) := hlog1.trans hl
    linarith
  have hd_r : (d : ℝ) ≤ 1160 * (P.queries : ℝ) * ((w : ℝ) + (⌈Real.logb 2 (1 / ε)⌉₊ : ℝ) + 2) := by
    exact_mod_cast hd
  have hmul : 1160 * (P.queries : ℝ) * ((w : ℝ) + (⌈Real.logb 2 (1 / ε)⌉₊ : ℝ) + 2) ≤
      1160 * (P.queries : ℝ) * (5 * max (w : ℝ) (Real.logb 2 (1 / ε))) :=
    mul_le_mul_of_nonneg_left hmax (by positivity)
  linarith

/-! ### Section 4.1: Theorem `t:qma-dt-tradeoffs-c-big` -/

private lemma logb_ge_of_ceil_pow_le {c : ℝ} {m : ℕ}
    (h : ⌈(2 : ℝ) ^ c⌉₊ + 1 ≤ m) : c ≤ Real.logb 2 (m : ℝ) := by
  have h1 : (2 : ℝ) ^ c ≤ (m : ℝ) := by
    have hceil := Nat.le_ceil ((2 : ℝ) ^ c)
    have h2 : (⌈(2 : ℝ) ^ c⌉₊ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
    linarith
  have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2

private lemma pow_two_add_two_le_mul_rpow {w : ℕ} {ε B : ℝ} (hε : 0 < ε)
    (hexp : (w : ℝ) + 2 + Real.logb 2 (1 / ε) ≤ B) :
    (2 : ℝ) ^ (w + 2) ≤ ε * (2 : ℝ) ^ B := by
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
    show (2 : ℝ) ^ ((w : ℝ) + 2) = (2 : ℝ) ^ (w + 2) by
      rw [← Real.rpow_natCast]; push_cast; rfl] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow hε.le
  rw [one_div, mul_left_comm, mul_inv_cancel₀ hε.ne', mul_one] at hmul
  exact hmul

/-- **Theorem 4.2** (`t:qma-dt-tradeoffs-c-big`, `qma-dt-batch-ver.tex:28-46`):
for every witness-bound constant `C_w > 0`, there exist `c_q > 0` and `m₀ : ℕ` such that for all
`m ≥ m₀`, `n`, `d ≥ 1`, and `f : BitString n → Bool`, if `signApproxDegree (1 - 1/m) f > d`, then
every `QMAQueryProtocol (m * n) w` for `AND_m ∘ f^m` with `w ≤ C_w * m` requires at least
`c_q * d * √(m / max(w, 1))` queries. -/
theorem qma_dt_tradeoffs_c_big {C_w : ℝ} (hCw : 0 < C_w) :
    ∃ (c_q : ℝ) (m₀ : ℕ), 0 < c_q ∧
      ∀ {m n d w : ℕ}, m₀ ≤ m → 1 ≤ d → (w : ℝ) ≤ C_w * (m : ℝ) →
        ∀ {f : BooleanFunction n},
          d < signApproxDegree (1 - 1 / (m : ℝ)) f →
          ∀ P : QMAQueryProtocol (m * n) w,
            P.Computes (blockComp (andFun m) f) (1 / 3) (1 / 3) →
            c_q * (d : ℝ) * Real.sqrt ((m : ℝ) / max (w : ℝ) 1) ≤ (P.queries : ℝ) := by
  obtain ⟨τ, c_deg, m₁, hτ, hc_deg, hsbqp⟩ := large_error_to_sbqp (c := 1) (C₁ := 1) one_pos one_pos
  let Mlog : ℕ := ⌈(2 : ℝ) ^ (3 * (C_w + 4) / τ)⌉₊ + 1
  refine ⟨c_deg / (12000 * Real.sqrt (C_w + 4)), max m₁ (max Mlog 16), by positivity, ?_⟩
  intro m n d w hm hd hw f hf P hP
  have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hmM : Mlog ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
  have hm16 : 16 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let w_eff : ℕ := max w 4
  let ε : ℝ := max ((2 : ℝ) ^ (-(w_eff : ℤ))) ((2 : ℝ) ^ (-((m : ℤ) + 2)))
  have hε_lo : (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ ε := le_max_right _ _
  have hε_hi : ε ≤ 1 / 12 := by
    refine max_le ?_ ?_
    · calc (2 : ℝ) ^ (-(w_eff : ℤ)) ≤ (2 : ℝ) ^ (-4 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ ≤ 1 / 12 := by norm_num
    · calc (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ (2 : ℝ) ^ (-4 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ ≤ 1 / 12 := by norm_num
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_lo
  have hlog_ε : Real.logb 2 (1 / ε) = min (w_eff : ℝ) ((m : ℝ) + 2) := by
    simp only [ε]
    by_cases hwm : w_eff ≤ m + 2
    · have hge : (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ (2 : ℝ) ^ (-(w_eff : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [max_eq_left hge, min_eq_left (by exact_mod_cast hwm : (w_eff : ℝ) ≤ (m : ℝ) + 2),
        one_div, zpow_neg, inv_inv, ← Real.rpow_intCast,
        Real.logb_rpow (by norm_num) (by norm_num), Int.cast_natCast]
    · have hge : (2 : ℝ) ^ (-(w_eff : ℤ)) ≤ (2 : ℝ) ^ (-((m : ℤ) + 2)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [max_eq_right hge, min_eq_right (by exact_mod_cast (by omega : m + 2 ≤ w_eff) :
        (m : ℝ) + 2 ≤ (w_eff : ℝ)), one_div, zpow_neg, inv_inv, ← Real.rpow_intCast,
        Real.logb_rpow (by norm_num) (by norm_num), Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
  have hweff_le : (w_eff : ℝ) ≤ (C_w + 4) * (m : ℝ) := by
    have hm1_r : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have : (4 : ℝ) ≤ 4 * (m : ℝ) := by linarith
    have hmax : max (w : ℝ) 4 ≤ (C_w + 4) * (m : ℝ) := max_le (by nlinarith) (by nlinarith)
    simpa [w_eff, Nat.cast_max] using hmax
  have hlog_ge : (w_eff : ℝ) / (C_w + 4) ≤ Real.logb 2 (1 / ε) := by
    rw [hlog_ε]
    refine le_min ?_ ?_
    · rw [div_le_iff₀ (by positivity)]
      have h1 : (1 : ℝ) ≤ C_w + 4 := by linarith
      nlinarith [show (0 : ℝ) ≤ w_eff by positivity]
    · rw [div_le_iff₀ (by positivity)]; linarith
  have hlog_le : Real.logb 2 (1 / ε) ≤ (w_eff : ℝ) := by rw [hlog_ε]; exact min_le_left _ _
  have hlogm : 3 * (C_w + 4) / τ ≤ Real.logb 2 (m : ℝ) :=
    logb_ge_of_ceil_pow_le hmM
  have hM_le : (2 : ℝ) ^ (w + 2) ≤
      ε * (2 : ℝ) ^ (τ * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) * Real.logb 2 (m : ℝ)) := by
    have hexp_le : (w : ℝ) + 2 + Real.logb 2 (1 / ε) ≤
        τ * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) * Real.logb 2 (m : ℝ) := by
      have hsqrt_ge : (w_eff : ℝ) / (C_w + 4) ≤ Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) := by
        have hsq : ((w_eff : ℝ) / (C_w + 4)) ^ 2 ≤ (m : ℝ) * Real.logb 2 (1 / ε) := by
          have h1 : (w_eff : ℝ) / (C_w + 4) ≤ (m : ℝ) :=
            (div_le_iff₀ (by positivity)).mpr (by linarith)
          rw [sq]
          exact mul_le_mul h1 hlog_ge (by positivity) hm_pos.le
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (w_eff : ℝ) / (C_w + 4) by positivity)]
        exact Real.sqrt_le_sqrt hsq
      have h3 : (3 : ℝ) * (w_eff : ℝ) ≤ τ * ((w_eff : ℝ) / (C_w + 4)) * Real.logb 2 (m : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hlogm (show (0 : ℝ) ≤
          τ * ((w_eff : ℝ) / (C_w + 4)) by positivity)
        have hcancel : τ * ((w_eff : ℝ) / (C_w + 4)) * (3 * (C_w + 4) / τ) = 3 * (w_eff : ℝ) := by
          field_simp [hτ.ne', (show C_w + 4 ≠ 0 by linarith)]
        linarith
      have h4 : τ * ((w_eff : ℝ) / (C_w + 4)) * Real.logb 2 (m : ℝ) ≤
          τ * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) * Real.logb 2 (m : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt_ge hτ.le)
          (Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m)))
      have hw_le : (w : ℝ) ≤ (w_eff : ℝ) := by exact_mod_cast (le_max_left w 4)
      have h4_le : (4 : ℝ) ≤ (w_eff : ℝ) := by exact_mod_cast (le_max_right w 4)
      linarith
    exact pow_two_add_two_le_mul_rpow hε_pos hexp_le
  obtain ⟨dp, hdp_le, hdp_approx⟩ := qma_to_sbqp_le_half P hP hε_pos (by linarith)
  have hf' : d < signApproxDegree (1 - (m : ℝ) ^ (-1 : ℝ)) f := by
    rwa [Real.rpow_neg_one, ← one_div]
  have hdp_ge : c_deg * (d : ℝ) * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) ≤ (dp : ℝ) := by
    by_contra hlt; push Not at hlt
    exact hsbqp hm1 hd hε_lo hε_hi (fun h => absurd h (not_lt.mpr le_rfl))
      (by positivity) hM_le hf' hlt hdp_approx
  have hmax_le : max (w : ℝ) (Real.logb 2 (1 / ε)) ≤ (w_eff : ℝ) :=
    max_le (by exact_mod_cast (le_max_left w 4)) hlog_le
  have hdp_upper : (dp : ℝ) ≤ 6000 * (P.queries : ℝ) * (w_eff : ℝ) :=
    hdp_le.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity))
  have hsqrt_lo : Real.sqrt ((m : ℝ) * ((w_eff : ℝ) / (C_w + 4))) ≤
      Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_ge hm_pos.le)
  have hweff_pos : (0 : ℝ) < w_eff := by exact_mod_cast (show 0 < w_eff by omega)
  have hweff_4 : (w_eff : ℝ) ≤ 4 * max (w : ℝ) 1 := by
    have : max (w : ℝ) 4 ≤ 4 * max (w : ℝ) 1 :=
      max_le (by linarith [le_max_left (w : ℝ) 1, le_max_right (w : ℝ) 1])
        (by linarith [le_max_right (w : ℝ) 1])
    simpa [w_eff, Nat.cast_max] using this
  have hsqrt_div : Real.sqrt ((m : ℝ) / (w_eff : ℝ)) / Real.sqrt (C_w + 4) * (w_eff : ℝ) =
      Real.sqrt ((m : ℝ) * ((w_eff : ℝ) / (C_w + 4))) := by
    rw [Real.sqrt_div hm_pos.le, Real.sqrt_mul hm_pos.le, Real.sqrt_div hweff_pos.le]
    field_simp [(Real.sqrt_pos.mpr hweff_pos).ne', (Real.sqrt_pos.mpr (by positivity : 0 < C_w +
      4)).ne']
    exact (Real.sq_sqrt hweff_pos.le).symm
  have hsqrt_weff : (1 / 2 : ℝ) * Real.sqrt ((m : ℝ) / max (w : ℝ) 1) ≤
      Real.sqrt ((m : ℝ) / (w_eff : ℝ)) := by
    have h1 : (1 / 4 : ℝ) * ((m : ℝ) / max (w : ℝ) 1) ≤ (m : ℝ) / (w_eff : ℝ) := by
      have hdiv_eq : (1 / 4 : ℝ) * ((m : ℝ) / max (w : ℝ) 1) =
          (m : ℝ) / (4 * max (w : ℝ) 1) := by ring
      rw [hdiv_eq]
      exact div_le_div_of_nonneg_left hm_pos.le hweff_pos hweff_4
    calc (1 / 2 : ℝ) * Real.sqrt ((m : ℝ) / max (w : ℝ) 1)
        = Real.sqrt ((1 / 4 : ℝ) * ((m : ℝ) / max (w : ℝ) 1)) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
            rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ ≤ Real.sqrt ((m : ℝ) / (w_eff : ℝ)) := Real.sqrt_le_sqrt h1
  have hcomb : c_deg * (d : ℝ) * (Real.sqrt ((m : ℝ) / (w_eff : ℝ)) / Real.sqrt (C_w +
    4) * (w_eff : ℝ)) ≤
      6000 * (P.queries : ℝ) * (w_eff : ℝ) := by
    rw [hsqrt_div]
    exact (mul_le_mul_of_nonneg_left hsqrt_lo (by positivity)).trans (hdp_ge.trans hdp_upper)
  have hdiv_w := le_of_mul_le_mul_right
    (show c_deg * (d : ℝ) * (Real.sqrt ((m : ℝ) / (w_eff : ℝ)) / Real.sqrt (C_w +
      4)) * (w_eff : ℝ) ≤
        6000 * (P.queries : ℝ) * (w_eff : ℝ) by linarith) hweff_pos
  have hq_ge : c_deg / (6000 * Real.sqrt (C_w + 4)) * (d : ℝ) * Real.sqrt ((m : ℝ) / (w_eff : ℝ)) ≤
      (P.queries : ℝ) := by
    have h1 : c_deg * (d : ℝ) * (Real.sqrt ((m : ℝ) / (w_eff : ℝ)) / Real.sqrt (C_w + 4)) =
        6000 * (c_deg / (6000 * Real.sqrt (C_w +
          4)) * (d : ℝ) * Real.sqrt ((m : ℝ) / (w_eff : ℝ))) := by
      field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < C_w + 4)).ne']
    linarith
  have hfinal := mul_le_mul_of_nonneg_left hsqrt_weff
    (show 0 ≤ c_deg / (6000 * Real.sqrt (C_w + 4)) * (d : ℝ) by positivity)
  have hc_eq : c_deg / (12000 * Real.sqrt (C_w + 4)) * (d : ℝ) *
      Real.sqrt ((m : ℝ) / max (w : ℝ) 1) =
      c_deg / (6000 * Real.sqrt (C_w + 4)) * (d : ℝ) *
        ((1 / 2 : ℝ) * Real.sqrt ((m : ℝ) / max (w : ℝ) 1)) := by ring
  rw [hc_eq]
  exact hfinal.trans hq_ge

/-! ### Section 4.1: Unlabeled DNF Batch Verification Corollary (`qma-dt-batch-ver.tex:51-86`) -/

/-- **Corollary (DNF Batch Verification)** (`qma-dt-batch-ver.tex:51-86`, `thm:informal-dnf`):
for every `δ > 0` and `a > 0` (covering `a ∈ (0, 1]`), there exist `k : ℕ`, `τ' > 0`, `c_q > 0`, and
`n₀ : ℕ` such that for all `n ≥ n₀` there is an explicitly bounded width-`k`, size-`≤ n^k` DNF
formula `φ` on `Fin n` such that for all `m` with `n^a ≤ m ≤ n`:
1. **(Upper bound)** `AND_m ∘ φ^m` has a QMA query protocol with witness length
   `m * ⌈log₂(n^k)⌉ ≤ k * m * ⌈log₂ n⌉`, query complexity `≤ 16 * k * (√m + 1)`, completeness
   error `0`, and soundness error `1 / 3`.
2. **(Lower bound)** Every QMA query protocol for `AND_m ∘ φ^m` with witness length
   `w ≤ τ' * m * log₂ n` requires at least
   `c_q * min(n^{1-δ} √(m / max(w, 1)), n^{1-δ} m / max(w, 1))` queries.

Proved unconditionally under standard Lean axioms using `sherstov_dnf_high_large_error_apdeg`
(Sherstov, *SIAM J. Comput.* 2025). -/
theorem dnf_batch_verification {δ a : ℝ} (hδ : 0 < δ) (ha0 : 0 < a) :
    ∃ (k : ℕ) (τ' c_q : ℝ) (n₀ : ℕ), 0 < τ' ∧ 0 < c_q ∧
      ∀ {n : ℕ}, n₀ ≤ n →
        ∃ φ : DNF (Fin n),
          φ.length ≤ n ^ k ∧ (∀ t ∈ φ, t.length ≤ k) ∧
          ∀ {m : ℕ}, (n : ℝ) ^ a ≤ (m : ℝ) → m ≤ n →
            (∃ P : QMAQueryProtocol (m * n) (m * Nat.clog 2 (n ^ k)),
              m * Nat.clog 2 (n ^ k) ≤ k * m * Nat.clog 2 n ∧
              P.Computes (blockComp (andFun m) (fun x => φ.eval x)) 0 (1 / 3) ∧
              P.queries ≤ 16 * k * (Nat.sqrt m + 1)) ∧
            (∀ {w : ℕ} (P : QMAQueryProtocol (m * n) w),
              P.Computes (blockComp (andFun m) (fun x => φ.eval x)) (1 / 3) (1 / 3) →
              (w : ℝ) ≤ τ' * (m : ℝ) * Real.logb 2 (n : ℝ) →
              c_q * min ((n : ℝ) ^ (1 - δ) * Real.sqrt ((m : ℝ) / max (w : ℝ) 1))
                ((n : ℝ) ^ (1 - δ) * (m : ℝ) / max (w : ℝ) 1) ≤ (P.queries : ℝ)) := by
  -- Replace `δ` internally by `δ' := min δ (1 / 2)` so `n^(1 - δ') → ∞` while `n^(1 - δ) ≤ n^(1 -
  -- δ')`.
  obtain ⟨τ, c_deg, m₁, hτ, hc_deg, hsbqp⟩ := large_error_to_sbqp (c := 1) (C₁ := 1) one_pos one_pos
  let τ' : ℝ := min (τ * a / 4) (1 / 4)
  have hτ'_pos : 0 < τ' := lt_min (by positivity) (by norm_num)
  let δ' : ℝ := min δ (1 / 2)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have h1mδ' : 1 / 2 ≤ 1 - δ' := by have : δ' ≤ 1 / 2 := min_le_right _ _; linarith
  obtain ⟨k, C, n₁, hC, hn₁, hsherstov⟩ := sherstov_dnf_high_large_error_apdeg δ' hδ' 1 le_rfl
  let N_m' : ℕ := max m₁ (max 16 (⌈(2 : ℝ) ^ (6 / τ)⌉₊ + 1))
  let N_n' : ℕ := max n₁ (max (⌈(N_m' : ℝ) ^ (1 / a)⌉₊ + 1)
    (max (⌈(2 : ℝ) ^ (16 / (τ * a))⌉₊ + 1) (⌈(4 / C) ^ 2⌉₊ + 4)))
  refine ⟨k, τ', c_deg * C / 48000, N_n', hτ'_pos, by positivity, ?_⟩
  intro n hn
  have hn_n1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_Nm : ⌈(N_m' : ℝ) ^ (1 / a)⌉₊ + 1 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_log : ⌈(2 : ℝ) ^ (16 / (τ * a))⌉₊ + 1 ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn_C : ⌈(4 / C) ^ 2⌉₊ + 4 ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : 2 ≤ n := by omega
  obtain ⟨φ, hφ_len, hφ_w, hφ_deg⟩ := hsherstov n hn_n1
  refine ⟨φ, hφ_len, hφ_w, ?_⟩
  intro m hma hmn
  have hm_ge_Nm : N_m' ≤ m := by
    have h1 : (N_m' : ℝ) ^ (1 / a) ≤ (n : ℝ) := by
      have hc := Nat.le_ceil ((N_m' : ℝ) ^ (1 / a))
      have h2 : (⌈(N_m' : ℝ) ^ (1 / a)⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have h2 : ((N_m' : ℝ) ^ (1 / a)) ^ a ≤ (n : ℝ) ^ a :=
      Real.rpow_le_rpow (by positivity) h1 ha0.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ha0.ne', Real.rpow_one] at h2
    exact_mod_cast (h2.trans hma)
  have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm_ge_Nm
  have hm16 : 16 ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm_ge_Nm)
  have hm_log : ⌈(2 : ℝ) ^ (6 / τ)⌉₊ + 1 ≤ m :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm_ge_Nm)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  constructor
  · -- Part 1: Upper bound via `dnf_batch_qmaQueryProtocol`!
    obtain ⟨P, hP_comp, hP_q⟩ := dnf_batch_qmaQueryProtocol (show 1 ≤ m by omega)
      (show 1 ≤ n by omega) φ hφ_len hφ_w
    refine ⟨P, ?_, hP_comp, hP_q⟩
    have hclog : Nat.clog 2 (n ^ k) ≤ k * Nat.clog 2 n := by
      rw [Nat.clog_le_iff_le_pow (by norm_num), mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num : 1 < 2) n) k
    calc m * Nat.clog 2 (n ^ k) ≤ m * (k * Nat.clog 2 n) := Nat.mul_le_mul_left m hclog
      _ = k * m * Nat.clog 2 n := by ring
  · -- Part 2: Lower bound via `large_error_to_sbqp` + `qma_to_sbqp_le_half`!
    intro w P hP hw
    -- `d := ⌊C * n^{1 - δ'}⌋₊` satisfies `1 ≤ d` and `d < signApproxDegree (1 - 1/m) φ.eval`!
    have hCn_ge4 : (4 : ℝ) ≤ C * (n : ℝ) ^ (1 - δ') := by
      have h1 : (4 / C) ^ 2 ≤ (n : ℝ) := by
        have hc := Nat.le_ceil ((4 / C) ^ 2)
        have h2 : (⌈(4 / C) ^ 2⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
        linarith
      have h2 : 4 / C ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 4 / C by positivity)]
        exact Real.sqrt_le_sqrt h1
      have h3 : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (1 - δ') := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) h1mδ'
      have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) hC.le
      rwa [mul_div_cancel₀ _ hC.ne'] at h4
    let d : ℕ := ⌊C * (n : ℝ) ^ (1 - δ')⌋₊
    have hd1 : 1 ≤ d := by
      have h1 : ((1 : ℕ) : ℝ) ≤ C * (n : ℝ) ^ (1 - δ') := by push_cast; linarith
      exact Nat.le_floor h1
    have hd_ge_half : (C / 2) * (n : ℝ) ^ (1 - δ') ≤ (d : ℝ) := by
      have hlt := Nat.lt_floor_add_one (C * (n : ℝ) ^ (1 - δ'))
      linarith
    have hd_lt_deg : d < signApproxDegree (1 - (m : ℝ) ^ (-1 : ℝ)) (fun x => φ.eval x) := by
      have hanti : signApproxDegree (1 - (n : ℝ) ^ (-1 : ℝ)) (fun x => φ.eval x) ≤
          signApproxDegree (1 - (m : ℝ) ^ (-1 : ℝ)) (fun x => φ.eval x) := by
        refine signApproxDegree_antitone ?_ ?_ _
        · rw [Real.rpow_neg_one, sub_nonneg, inv_le_one₀ hm_pos]; exact_mod_cast (by omega : 1 ≤ m)
        · have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
          have hinv : (n : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ := inv_anti₀ hm_pos hmn_r
          rw [Real.rpow_neg_one, Real.rpow_neg_one]; linarith
      have hlt_r : (d : ℝ) < (signApproxDegree (1 - (n : ℝ) ^ (-1 : ℝ)) (fun x => φ.eval x) : ℝ) :=
        lt_of_le_of_lt (Nat.floor_le (by positivity)) hφ_deg
      have hlt_n : d < signApproxDegree (1 - (n : ℝ) ^ (-1 : ℝ)) (fun x => φ.eval x) := by
        exact_mod_cast hlt_r
      exact lt_of_lt_of_le hlt_n hanti
    let w_eff : ℕ := max w 4
    let ε : ℝ := max ((2 : ℝ) ^ (-(w_eff : ℤ))) ((2 : ℝ) ^ (-((m : ℤ) + 2)))
    have hε_lo : (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ ε := le_max_right _ _
    have hε_hi : ε ≤ 1 / 12 := by
      refine max_le ?_ ?_
      · calc (2 : ℝ) ^ (-(w_eff : ℤ)) ≤ (2 : ℝ) ^ (-4 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ ≤ 1 / 12 := by norm_num
      · calc (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ (2 : ℝ) ^ (-4 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ ≤ 1 / 12 := by norm_num
    have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_lo
    have hlog_ε : Real.logb 2 (1 / ε) = min (w_eff : ℝ) ((m : ℝ) + 2) := by
      simp only [ε]
      by_cases hwm : w_eff ≤ m + 2
      · have hge : (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ (2 : ℝ) ^ (-(w_eff : ℤ)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        rw [max_eq_left hge, min_eq_left (by exact_mod_cast hwm : (w_eff : ℝ) ≤ (m : ℝ) + 2),
          one_div, zpow_neg, inv_inv, ← Real.rpow_intCast,
          Real.logb_rpow (by norm_num) (by norm_num), Int.cast_natCast]
      · have hge : (2 : ℝ) ^ (-(w_eff : ℤ)) ≤ (2 : ℝ) ^ (-((m : ℤ) + 2)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        rw [max_eq_right hge, min_eq_right (by exact_mod_cast (by omega : m + 2 ≤ w_eff) :
          (m : ℝ) + 2 ≤ (w_eff : ℝ)), one_div, zpow_neg, inv_inv, ← Real.rpow_intCast,
          Real.logb_rpow (by norm_num) (by norm_num), Int.cast_add, Int.cast_natCast,
            Int.cast_ofNat]
    have hlogm_ge_a : a * Real.logb 2 (n : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hma
      rwa [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at h
    have hlogm_6 : 6 / τ ≤ Real.logb 2 (m : ℝ) :=
      logb_ge_of_ceil_pow_le hm_log
    have hlogn_16 : 16 / (τ * a) ≤ Real.logb 2 (n : ℝ) :=
      logb_ge_of_ceil_pow_le hn_log
    have hM_le : (2 : ℝ) ^ (w + 2) ≤
        ε * (2 : ℝ) ^ (τ * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) * Real.logb 2 (m : ℝ)) := by
      have hexp_le : (w : ℝ) + 2 + Real.logb 2 (1 / ε) ≤
          τ * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) * Real.logb 2 (m : ℝ) := by
        by_cases hwm : w_eff ≤ m + 2
        · have hlog_eq : Real.logb 2 (1 / ε) = (w_eff : ℝ) := by
            rw [hlog_ε, min_eq_left (by exact_mod_cast hwm)]
          rw [hlog_eq]
          have hsqrt_ge : (w_eff : ℝ) / 2 ≤ Real.sqrt ((m : ℝ) * (w_eff : ℝ)) := by
            have h1 : (w_eff : ℝ) ≤ 4 * (m : ℝ) := by
              have hwm_r : (w_eff : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast hwm
              have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
              linarith
            have hsq : ((w_eff : ℝ) / 2) ^ 2 ≤ (m : ℝ) * (w_eff : ℝ) := by
              nlinarith only [h1, show (0 : ℝ) ≤ w_eff by positivity]
            rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (w_eff : ℝ) / 2 by positivity)]
            exact Real.sqrt_le_sqrt hsq
          have h1 : (3 : ℝ) * (w_eff : ℝ) ≤ τ * ((w_eff : ℝ) / 2) * Real.logb 2 (m : ℝ) := by
            have h := mul_le_mul_of_nonneg_left hlogm_6 (show (0 : ℝ) ≤
              τ * ((w_eff : ℝ) / 2) by positivity)
            have hc : τ * ((w_eff : ℝ) / 2) * (6 / τ) = 3 * (w_eff : ℝ) := by
              field_simp [hτ.ne']; ring
            linarith
          have h2 : τ * ((w_eff : ℝ) / 2) * Real.logb 2 (m : ℝ) ≤
              τ * Real.sqrt ((m : ℝ) * (w_eff : ℝ)) * Real.logb 2 (m : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_ge hτ.le)
              (Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m)))
          have hw_le : (w : ℝ) ≤ (w_eff : ℝ) := by exact_mod_cast (le_max_left w 4)
          have h4_le : (4 : ℝ) ≤ (w_eff : ℝ) := by exact_mod_cast (le_max_right w 4)
          linarith
        · have hlog_eq : Real.logb 2 (1 / ε) = (m : ℝ) + 2 := by
            rw [hlog_ε, min_eq_right (by exact_mod_cast (by omega : m + 2 ≤ w_eff))]
          rw [hlog_eq]
          have hsqrt_ge : (m : ℝ) ≤ Real.sqrt ((m : ℝ) * ((m : ℝ) + 2)) := by
            calc (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq hm_pos.le).symm
              _ ≤ Real.sqrt ((m : ℝ) * ((m : ℝ) + 2)) :=
                Real.sqrt_le_sqrt
                  (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hm_pos.le)
          have h1 : (m : ℝ) + 2 ≤ (w_eff : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ w_eff)
          have h2 : (w_eff : ℝ) = (w : ℝ) := by
            have : 4 ≤ w := by omega
            simp [w_eff, Nat.max_eq_left this]
          have hτa : τ' ≤ τ * a / 4 := min_le_left _ _
          have hlogn_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
            Real.logb_nonneg (by norm_num)
              (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n))
          have h3 : (w : ℝ) ≤ (τ * a / 4) * (m : ℝ) * Real.logb 2 (n : ℝ) := by
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hτa hm_pos.le) hlogn_nn
            linarith
          have h4 : (4 : ℝ) ≤ (τ * a / 4) * (m : ℝ) * Real.logb 2 (n : ℝ) := by
            have h16 := mul_le_mul_of_nonneg_left hlogn_16 (show 0 ≤ τ * a / 4 by positivity)
            have hc : τ * a / 4 * (16 / (τ * a)) = 4 := by field_simp [hτ.ne', ha0.ne']; ring
            have h4a : (4 : ℝ) ≤ (τ * a / 4) * Real.logb 2 (n : ℝ) := by linarith
            have hm1_r : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
            calc (4 : ℝ) = 4 * 1 := by ring
              _ ≤ ((τ * a / 4) * Real.logb 2 (n : ℝ)) * (m : ℝ) :=
                mul_le_mul h4a hm1_r (by norm_num) (by linarith)
              _ = (τ * a / 4) * (m : ℝ) * Real.logb 2 (n : ℝ) := by ring
          have h5 : (τ * a) * (m : ℝ) * Real.logb 2 (n : ℝ) ≤
              τ * Real.sqrt ((m : ℝ) * ((m : ℝ) + 2)) * Real.logb 2 (m : ℝ) := by
            have h6 : τ * (m : ℝ) * (a * Real.logb 2 (n : ℝ)) ≤
                τ * Real.sqrt ((m : ℝ) * ((m : ℝ) + 2)) * Real.logb 2 (m : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_ge hτ.le) hlogm_ge_a
                (mul_nonneg ha0.le hlogn_nn) (by positivity)
            rw [show (τ * a) * (m : ℝ) * Real.logb 2 (n : ℝ) =
              τ * (m : ℝ) * (a * Real.logb 2 (n : ℝ)) by ring]
            exact h6
          linarith
      exact pow_two_add_two_le_mul_rpow hε_pos hexp_le
    obtain ⟨dp, hdp_le, hdp_approx⟩ := qma_to_sbqp_le_half P hP hε_pos (by linarith)
    have hdp_ge : c_deg * (d : ℝ) * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) ≤ (dp : ℝ) := by
      by_contra hlt; push Not at hlt
      exact hsbqp hm1 hd1 hε_lo hε_hi (fun h => absurd h (not_lt.mpr le_rfl))
        (by positivity) hM_le hd_lt_deg hlt hdp_approx
    have hweff_pos : (0 : ℝ) < w_eff := by exact_mod_cast (show 0 < w_eff by omega)
    have hweff_4 : (w_eff : ℝ) ≤ 4 * max (w : ℝ) 1 := by
      have : max (w : ℝ) 4 ≤ 4 * max (w : ℝ) 1 :=
        max_le (by linarith [le_max_left (w : ℝ) 1, le_max_right (w : ℝ) 1])
          (by linarith [le_max_right (w : ℝ) 1])
      simpa [w_eff, Nat.cast_max] using this
    have hmax_le : max (w : ℝ) (Real.logb 2 (1 / ε)) ≤ (w_eff : ℝ) := by
      refine max_le (by exact_mod_cast (le_max_left w 4)) ?_
      rw [hlog_ε]; exact min_le_left _ _
    have hdp_upper : (dp : ℝ) ≤ 6000 * (P.queries : ℝ) * (w_eff : ℝ) :=
      hdp_le.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity))
    have hmin_le_sqrt : min (Real.sqrt ((m : ℝ) / (w_eff : ℝ)))
      ((m : ℝ) / (w_eff : ℝ)) * (w_eff : ℝ) ≤
        Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) := by
      rw [hlog_ε]
      by_cases hwm : (w_eff : ℝ) ≤ (m : ℝ) + 2
      · rw [min_eq_left hwm]
        have h1 : Real.sqrt ((m : ℝ) / (w_eff : ℝ)) * (w_eff : ℝ) =
          Real.sqrt ((m : ℝ) * (w_eff : ℝ)) := by
          rw [Real.sqrt_div hm_pos.le, Real.sqrt_mul hm_pos.le]
          field_simp [(Real.sqrt_pos.mpr hweff_pos).ne']
          exact (Real.sq_sqrt hweff_pos.le).symm
        rw [← h1]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) hweff_pos.le
      · push Not at hwm
        rw [min_eq_right hwm.le]
        have h1 : ((m : ℝ) / (w_eff : ℝ)) * (w_eff : ℝ) = (m : ℝ) := div_mul_cancel₀ _ hweff_pos.ne'
        have h2 : (m : ℝ) ≤ Real.sqrt ((m : ℝ) * ((m : ℝ) + 2)) := by
          calc (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq hm_pos.le).symm
            _ ≤ Real.sqrt ((m : ℝ) * ((m : ℝ) + 2)) :=
              Real.sqrt_le_sqrt
                (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hm_pos.le)
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hweff_pos.le).trans
          (by rw [h1]; exact h2)
    have hcomb : c_deg * (d : ℝ) *
          (min (Real.sqrt ((m : ℝ) / (w_eff : ℝ))) ((m : ℝ) / (w_eff : ℝ)) * (w_eff : ℝ)) ≤
        6000 * (P.queries : ℝ) * (w_eff : ℝ) :=
      (mul_le_mul_of_nonneg_left hmin_le_sqrt (by positivity)).trans (hdp_ge.trans hdp_upper)
    have hdiv_w := le_of_mul_le_mul_right
      (show c_deg * (d : ℝ) * min (Real.sqrt ((m : ℝ) / (w_eff : ℝ)))
        ((m : ℝ) / (w_eff : ℝ)) * (w_eff : ℝ) ≤
          6000 * (P.queries : ℝ) * (w_eff : ℝ) by linarith) hweff_pos
    have hpow_mono : (n : ℝ) ^ (1 - δ) ≤ (n : ℝ) ^ (1 - δ') :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    have hmin_cmp : (1 / 4 : ℝ) * min (Real.sqrt ((m : ℝ) / max (w : ℝ) 1))
          ((m : ℝ) / max (w : ℝ) 1) ≤
        min (Real.sqrt ((m : ℝ) / (w_eff : ℝ))) ((m : ℝ) / (w_eff : ℝ)) := by
      have hdiv : (1 / 4 : ℝ) * ((m : ℝ) / max (w : ℝ) 1) ≤ (m : ℝ) / (w_eff : ℝ) := by
        have hdiv_eq : (1 / 4 : ℝ) * ((m : ℝ) / max (w : ℝ) 1) =
            (m : ℝ) / (4 * max (w : ℝ) 1) := by ring
        rw [hdiv_eq]
        exact div_le_div_of_nonneg_left hm_pos.le hweff_pos hweff_4
      have hsqrt_weff : (1 / 2 : ℝ) * Real.sqrt ((m : ℝ) / max (w : ℝ) 1) ≤
          Real.sqrt ((m : ℝ) / (w_eff : ℝ)) := by
        calc (1 / 2 : ℝ) * Real.sqrt ((m : ℝ) / max (w : ℝ) 1)
            = Real.sqrt ((1 / 4 : ℝ) * ((m : ℝ) / max (w : ℝ) 1)) := by
              rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
                rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          _ ≤ Real.sqrt ((m : ℝ) / (w_eff : ℝ)) := Real.sqrt_le_sqrt hdiv
      have h1 : (1 / 4 : ℝ) * Real.sqrt ((m : ℝ) / max (w : ℝ) 1) ≤
          Real.sqrt ((m : ℝ) / (w_eff : ℝ)) := by
        have := Real.sqrt_nonneg ((m : ℝ) / max (w : ℝ) 1); linarith
      rw [mul_min_of_nonneg _ _ (by norm_num)]
      exact min_le_min h1 hdiv
    have hpull : min ((n : ℝ) ^ (1 - δ) * Real.sqrt ((m : ℝ) / max (w : ℝ) 1))
          ((n : ℝ) ^ (1 - δ) * (m : ℝ) / max (w : ℝ) 1) =
        (n : ℝ) ^ (1 -
          δ) * min (Real.sqrt ((m : ℝ) / max (w : ℝ) 1)) ((m : ℝ) / max (w : ℝ) 1) := by
      rw [mul_min_of_nonneg _ _ (by positivity), mul_div_assoc]
    rw [hpull]
    have hd_lo : (C / 2) * (n : ℝ) ^ (1 - δ) ≤ (d : ℝ) :=
      (mul_le_mul_of_nonneg_left hpow_mono (by positivity)).trans hd_ge_half
    have hstep1 : c_deg * ((C / 2) * (n : ℝ) ^ (1 - δ)) *
          ((1 / 4 : ℝ) * min (Real.sqrt ((m : ℝ) / max (w : ℝ) 1)) ((m : ℝ) / max (w : ℝ) 1)) ≤
        c_deg * (d : ℝ) * min (Real.sqrt ((m : ℝ) / (w_eff : ℝ))) ((m : ℝ) / (w_eff : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd_lo hc_deg.le) hmin_cmp
        (by positivity) (by positivity)
    have hle := hstep1.trans hdiv_w
    have hrew : c_deg * ((C / 2) * (n : ℝ) ^ (1 - δ)) *
          ((1 / 4 : ℝ) * min (Real.sqrt ((m : ℝ) / max (w : ℝ) 1)) ((m : ℝ) / max (w : ℝ) 1)) =
        6000 * (c_deg * C / 48000 * ((n : ℝ) ^ (1 - δ) *
          min (Real.sqrt ((m : ℝ) / max (w : ℝ) 1)) ((m : ℝ) / max (w : ℝ) 1))) := by ring
    rw [hrew] at hle
    linarith

/-! ### Section 4.1: Theorem `t:qma-dt-lb-small-error` -/

/-- **Theorem 4.3** (`t:qma-dt-lb-small-error`, `qma-dt-batch-ver.tex:90-109`, covering
`thm:informal-generic`):
1. For every `c > 0` and `C_w > 0`, there exist `c_q > 0` and `m₀ : ℕ` such that for all `m ≥ m₀`,
   `d ≥ 1`, if `signApproxDegree (1 - m^{-c}) f > d`, then every QMA query protocol for
   `AND_m ∘ f^m` with `w ≤ C_w * m` requires at least `c_q * d` queries.
2. There exist universal constants `c_q > 0` and `m₀ : ℕ` such that for all `m ≥ m₀`, `d ≥ 1`,
   if `signApproxDegree (1 / 3) f > d`, then every QMA query protocol for `AND_m ∘ f^m` with
   `w ≤ m - 3` requires at least `c_q * d` queries. -/
theorem qma_dt_lb_small_error :
    (∀ {c C_w : ℝ}, 0 < c → 0 < C_w →
      ∃ (c_q : ℝ) (m₀ : ℕ), 0 < c_q ∧
        ∀ {m n d w : ℕ}, m₀ ≤ m → 1 ≤ d → (w : ℝ) ≤ C_w * (m : ℝ) →
          ∀ {f : BooleanFunction n},
            d < signApproxDegree (1 - (m : ℝ) ^ (-c)) f →
            ∀ P : QMAQueryProtocol (m * n) w,
              P.Computes (blockComp (andFun m) f) (1 / 3) (1 / 3) →
              c_q * (d : ℝ) ≤ (P.queries : ℝ)) ∧
    (∃ (c_q : ℝ) (m₀ : ℕ), 0 < c_q ∧
      ∀ {m n d w : ℕ}, m₀ ≤ m → 1 ≤ d → w ≤ m - 3 →
        ∀ {f : BooleanFunction n},
          d < signApproxDegree (1 / 3) f →
          ∀ P : QMAQueryProtocol (m * n) w,
            P.Computes (blockComp (andFun m) f) (1 / 3) (1 / 3) →
            c_q * (d : ℝ) ≤ (P.queries : ℝ)) := by
  constructor
  · -- Part 1
    intro c C_w hc hCw
    obtain ⟨τ, c_deg, m₁, hτ, hc_deg, hsbqp⟩ := large_error_to_sbqp (c := c) (C₁ := 1) hc one_pos
    let Mlog : ℕ := ⌈(2 : ℝ) ^ ((C_w + 4) / τ)⌉₊ + 1
    refine ⟨c_deg / (6000 * (C_w + 2)), max m₁ (max Mlog 16), by positivity, ?_⟩
    intro m n d w hm hd hw f hf P hP
    have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
    have hmM : Mlog ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
    have hm16 : 16 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    let ε : ℝ := (2 : ℝ) ^ (-((m : ℤ) + 2))
    have hε_pos : 0 < ε := by positivity
    have hε_hi : ε ≤ 1 / 12 := by
      calc (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ (2 : ℝ) ^ (-4 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ ≤ 1 / 12 := by norm_num
    have hε_c1 : ε ≤ (2 : ℝ) ^ (-(1 : ℝ) * (m : ℝ)) := by
      simp only [ε, neg_one_mul]
      rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hlog_ε : Real.logb 2 (1 / ε) = (m : ℝ) + 2 := by
      simp only [ε, one_div, zpow_neg, inv_inv]
      rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num), Int.cast_add,
        Int.cast_natCast, Int.cast_ofNat]
    have hlogm : (C_w + 4) / τ ≤ Real.logb 2 (m : ℝ) :=
      logb_ge_of_ceil_pow_le hmM
    have hM_le : (2 : ℝ) ^ (w + 2) ≤
        ε * (2 : ℝ) ^ (τ * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) * Real.logb 2 (m : ℝ)) := by
      have hexp_le : (w : ℝ) + 2 + Real.logb 2 (1 / ε) ≤
          τ * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) * Real.logb 2 (m : ℝ) := by
        rw [hlog_ε]
        have hsqrt_ge : (m : ℝ) ≤ Real.sqrt ((m : ℝ) * ((m : ℝ) + 2)) := by
          calc (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq hm_pos.le).symm
            _ ≤ Real.sqrt ((m : ℝ) * ((m : ℝ) + 2)) :=
              Real.sqrt_le_sqrt
                (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hm_pos.le)
        have h1 : (C_w + 4) * (m : ℝ) ≤ τ * (m : ℝ) * Real.logb 2 (m : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlogm (show 0 ≤ τ * (m : ℝ) by positivity)
          have hc : τ * (m : ℝ) * ((C_w + 4) / τ) = (C_w + 4) * (m : ℝ) := by field_simp [hτ.ne']
          linarith
        have h2 : τ * (m : ℝ) * Real.logb 2 (m : ℝ) ≤
            τ * Real.sqrt ((m : ℝ) * ((m : ℝ) + 2)) * Real.logb 2 (m : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_ge hτ.le)
            (Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ m)))
        have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
        linarith
      exact pow_two_add_two_le_mul_rpow hε_pos hexp_le
    obtain ⟨dp, hdp_le, hdp_approx⟩ := qma_to_sbqp_le_half P hP hε_pos (by linarith)
    have hdp_ge : c_deg * (d : ℝ) * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) ≤ (dp : ℝ) := by
      by_contra hlt; push Not at hlt
      exact hsbqp hm1 hd le_rfl hε_hi (fun _ => hε_c1) (by positivity) hM_le hf hlt hdp_approx
    have hsqrt_ge : (m : ℝ) ≤ Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) := by
      rw [hlog_ε]
      calc (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq hm_pos.le).symm
        _ ≤ Real.sqrt ((m : ℝ) * ((m : ℝ) + 2)) :=
          Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hm_pos.le)
    have hmax_le : max (w : ℝ) (Real.logb 2 (1 / ε)) ≤ (C_w + 2) * (m : ℝ) := by
      rw [hlog_ε]
      have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
      exact max_le (by nlinarith only [hw, hm_pos]) (by nlinarith only [hm2_r, hCw, hm_pos])
    have hdp_upper : (dp : ℝ) ≤ 6000 * (P.queries : ℝ) * ((C_w + 2) * (m : ℝ)) :=
      hdp_le.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity))
    have h1 : c_deg * (d : ℝ) * (m : ℝ) ≤ 6000 * (C_w + 2) * (P.queries : ℝ) * (m : ℝ) := by
      have h := (mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)).trans (hdp_ge.trans hdp_upper)
      rw [show 6000 * (P.queries : ℝ) * ((C_w + 2) * (m : ℝ)) =
        6000 * (C_w + 2) * (P.queries : ℝ) * (m : ℝ) by ring] at h
      exact h
    have h2 := le_of_mul_le_mul_right h1 hm_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact h2.trans_eq (by ring)
  · -- Part 2
    obtain ⟨c_deg, m₁, hc_deg, hsbqp⟩ := const_error_to_sbqp
    refine ⟨c_deg / 12000, max m₁ 16, by positivity, ?_⟩
    intro m n d w hm hd hw f hf P hP
    have hm1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
    have hm16 : 16 ≤ m := le_trans (le_max_right _ _) hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    let ε : ℝ := (2 : ℝ) ^ (-((m : ℤ) + 2))
    have hε_pos : 0 < ε := by positivity
    have hε_half : ε ≤ 1 / 2 := by
      calc (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 2 := by norm_num
    obtain ⟨dp, hdp_le, hdp_approx⟩ := qma_to_sbqp_le_half P hP hε_pos hε_half
    have hM_le : (2 : ℝ) ^ (w + 2) ≤ (2 : ℝ) ^ (m - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hdp_ge : c_deg * (d : ℝ) * (m : ℝ) ≤ (dp : ℝ) := by
      by_contra hlt; push Not at hlt
      exact hsbqp hm1 hd hf hlt (hdp_approx.mono_M hM_le)
    have hlog_ε : Real.logb 2 (1 / ε) = (m : ℝ) + 2 := by
      simp only [ε, one_div, zpow_neg, inv_inv]
      rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num), Int.cast_add,
        Int.cast_natCast, Int.cast_ofNat]
    have hmax_le : max (w : ℝ) (Real.logb 2 (1 / ε)) ≤ 2 * (m : ℝ) := by
      rw [hlog_ε]
      have hw_r : (w : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : w ≤ m)
      have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
      exact max_le (by linarith) (by linarith)
    have h1 : c_deg * (d : ℝ) * (m : ℝ) ≤ 12000 * (P.queries : ℝ) * (m : ℝ) := by
      have h2 := hdp_le.trans (mul_le_mul_of_nonneg_left hmax_le (by positivity))
      rw [show 6000 * (P.queries : ℝ) * (2 * (m : ℝ)) = 12000 * (P.queries : ℝ) * (m : ℝ) by ring]
        at h2
      exact hdp_ge.trans h2
    have h2 := le_of_mul_le_mul_right h1 hm_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    exact h2.trans_eq (by ring)


end Papers.arxiv_2607_08888
