module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouzhen Gu, Lily Wang, Aleksander Kubica,
   "A polynomial-time approximation scheme for minimum-weight decoding of topological codes",
   arXiv:2606.18145, https://arxiv.org/abs/2606.18145. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18145.ShiftMove
public import Papers.arxiv_2606_18145.StructureTheorem
public import Papers.arxiv_2606_18145.DPComplexity
public import Papers.arxiv_2606_18145.ToricRerouting

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main PTAS for Minimum-Weight Decoding of 2D TTI Codes (`thm:PTAS2DTTI`)

This file proves Theorem `thm:PTAS2DTTI` (`main.tex:158-161`, Section 5, `main.tex:558-564`),
combining syndrome shifting (`ShiftMove.lean`), the 2D TTI Patching and Rerouting Properties
(`PatchingRerouting.lean`), the Structure Theorem (`StructureTheorem.lean`), and the Dynamic
Program (`DynamicProgram.lean`, `DPComplexity.lean`). It also proves the Discussion corollary on
correcting errors of weight below `(1 - δ) d / 2` (`main.tex:680`) and a concrete joint
non-vacuity witness on `toricCode2DTTI`.

## Main definitions

* `exactMinWeightDecode`: exact exhaustive minimum-weight decoder used for constant-size lattices
  `L ≤ s₀`.
* `ptasPortalSpec`: explicit parameter selection `(s₀, i₀, portalExp, r)` depending only on
  `(q, w, ε)` and `L = 2^k` with `r = O(1/ε)` and `m = O((log L)/ε)`.
* `ptasDecodeAtShift`, `randomizedPTAS`, `derandomizedPTAS`: the randomized (`PMF`) and
  derandomized PTAS decoders.
* `ptasRandTime`, `ptasRandSpace`, `ptasDetTime`, `ptasDetSpace`: operational time and space
  counts matching Algorithm 1 plus syndrome-shifting and shift enumeration.

## Main results

* `ptasDecodeAtShift_good_prob`: combined `s₀`-cancellation proof over all `L²` shifts showing
  probability `≥ 1/4` of `(1 + ε)`-approximation.
* `ptas_2d_tti_randomized`, `ptas_2d_tti_derandomized`, `ptas_2d_tti_main`: Theorem
  `thm:PTAS2DTTI` (`main.tex:158-161`).
* `approx_decoder_corrects_below_half_distance`,
  `approx_decoder_corrects_up_to_one_minus_eps_half_dist`: Discussion corollary (`main.tex:680`).
* `toricCode_ptas_nonvacuous`: concrete joint non-vacuity witness on `toricCode2DTTI 16`.
-/

public section

namespace Papers.arxiv_2606_18145

open Cslib.Probability.PMF
open InformationTheory.Coding

/-! ### 1. Exact Exhaustive Decoder (for `L ≤ s₀`) and Lattice-Size Transport -/

/-- Exact exhaustive minimum-weight decoder over `PauliError L q`, used when `L ≤ s₀` (constant
lattice size depending only on `(q, w, ε)`). -/
noncomputable def exactMinWeightDecode {L q p₀ : ℕ} [NeZero L]
    (C : Code2DTTI L q p₀) (σ : Syndrome L p₀) : PauliError L q :=
  let S : Finset (PauliError L q) := Finset.univ.filter fun e ↦ C.syndrome e = σ
  if hS : S.Nonempty then (S.exists_min_image errorWeight hS).choose else 0

/-- For every valid syndrome `σ`, `exactMinWeightDecode C σ` is an exact minimum-weight error. -/
theorem exactMinWeightDecode_spec {L q p₀ : ℕ} [NeZero L]
    (C : Code2DTTI L q p₀) {σ : Syndrome L p₀} (hσ : C.IsValidSyndrome σ) :
    C.IsMinWeight σ (exactMinWeightDecode C σ) := by
  let S : Finset (PauliError L q) := Finset.univ.filter fun e ↦ C.syndrome e = σ
  have hS : S.Nonempty := by
    obtain ⟨e, he⟩ := hσ
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
  have hdef : exactMinWeightDecode C σ = (S.exists_min_image errorWeight hS).choose := by
    unfold exactMinWeightDecode
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hS)]
  rw [hdef]
  have hsp := (S.exists_min_image errorWeight hS).choose_spec
  refine ⟨(Finset.mem_filter.mp hsp.1).2, fun e he ↦ ?_⟩
  exact hsp.2 e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)

/-- Every exact minimum-weight error is a `(1 + ε)`-approximate solution for any `ε ≥ 0`. -/
theorem isApproxSolution_of_isMinWeight {L q p₀ : ℕ} [NeZero L]
    (C : Code2DTTI L q p₀) {ε : ℝ} (hε : 0 ≤ ε) {σ : Syndrome L p₀} {e₀ : PauliError L q}
    (hmin : C.IsMinWeight σ e₀) : C.IsApproxSolution ε σ e₀ := by
  refine ⟨hmin.1, fun e he ↦ ?_⟩
  have hle : (errorWeight e₀ : ℝ) ≤ (errorWeight e : ℝ) := by exact_mod_cast hmin.2 e he
  have hnn : (0 : ℝ) ≤ (errorWeight e : ℝ) := Nat.cast_nonneg _
  nlinarith

private def castPauliError {L₁ L₂ q₁ q₂ : ℕ} (hL : L₁ = L₂) (hq : q₁ = q₂) :
    PauliError L₁ q₁ ≃ PauliError L₂ q₂ := by
  subst hL; subst hq; exact Equiv.refl _

private def castSyndrome {L₁ L₂ p₀ : ℕ} (h : L₁ = L₂) : Syndrome L₁ p₀ ≃ Syndrome L₂ p₀ := by
  subst h; exact Equiv.refl _

private def castCode2DTTI {L₁ L₂ q₁ q₂ p₀ : ℕ} [NeZero L₁] [NeZero L₂]
    (hL : L₁ = L₂) (hq : q₁ = q₂) (C : Code2DTTI L₁ q₁ p₀) : Code2DTTI L₂ q₂ p₀ := by
  subst hL; subst hq; convert C

private theorem castCode2DTTI_maxStabDeg {L₁ L₂ q₁ q₂ p₀ : ℕ} [NeZero L₁] [NeZero L₂]
    (hL : L₁ = L₂) (hq : q₁ = q₂) (C : Code2DTTI L₁ q₁ p₀) :
    (castCode2DTTI hL hq C).maxStabDeg = C.maxStabDeg := by
  subst hL; subst hq
  have : (inferInstance : NeZero L₁) = ‹NeZero L₁› := Subsingleton.elim _ _
  cases this; rfl

private theorem castCode2DTTI_syndrome {L₁ L₂ q₁ q₂ p₀ : ℕ} [NeZero L₁] [NeZero L₂]
    (hL : L₁ = L₂) (hq : q₁ = q₂) (C : Code2DTTI L₁ q₁ p₀) (e : PauliError L₁ q₁) :
    (castCode2DTTI hL hq C).syndrome (castPauliError hL hq e) = castSyndrome hL (C.syndrome e) := by
  subst hL; subst hq
  have : (inferInstance : NeZero L₁) = ‹NeZero L₁› := Subsingleton.elim _ _
  cases this; rfl

private theorem errorWeight_castPauliError {L₁ L₂ q₁ q₂ : ℕ} [NeZero L₁] [NeZero L₂]
    (hL : L₁ = L₂) (hq : q₁ = q₂) (e : PauliError L₁ q₁) :
    errorWeight (castPauliError hL hq e) = errorWeight e := by
  subst hL; subst hq
  have : (inferInstance : NeZero L₁) = ‹NeZero L₁› := Subsingleton.elim _ _
  cases this; rfl

private theorem castCode2DTTI_isValidSyndrome {L₁ L₂ q₁ q₂ p₀ : ℕ} [NeZero L₁] [NeZero L₂]
    (hL : L₁ = L₂) (hq : q₁ = q₂) (C : Code2DTTI L₁ q₁ p₀) (σ : Syndrome L₁ p₀) :
    (castCode2DTTI hL hq C).IsValidSyndrome (castSyndrome hL σ) ↔ C.IsValidSyndrome σ := by
  subst hL; subst hq
  have : (inferInstance : NeZero L₁) = ‹NeZero L₁› := Subsingleton.elim _ _
  cases this; rfl

private theorem castPauliError_symm_self {L₁ L₂ q₁ q₂ : ℕ} (hL : L₁ = L₂) (hq : q₁ = q₂)
    (e : PauliError L₁ q₁) :
    castPauliError hL.symm hq.symm (castPauliError hL hq e) = e := by
  subst hL; subst hq; rfl

private theorem castCode2DTTI_isApproxSolution {L₁ L₂ q₁ q₂ p₀ : ℕ} [NeZero L₁] [NeZero L₂]
    (hL : L₁ = L₂) (hq : q₁ = q₂) (C : Code2DTTI L₁ q₁ p₀) (ε : ℝ) (σ : Syndrome L₁ p₀)
    (e : PauliError L₁ q₁) :
    (castCode2DTTI hL hq C).IsApproxSolution ε (castSyndrome hL σ) (castPauliError hL hq e) ↔
      C.IsApproxSolution ε σ e := by
  subst hL; subst hq
  have : (inferInstance : NeZero L₁) = ‹NeZero L₁› := Subsingleton.elim _ _
  cases this; rfl

/-! ### 2. Single-Shift PTAS Decoder and Combined `s₀`-Cancellation Analysis -/

/-- Equivalence between `Shift G` and `(Fin (2^i₀) × Fin (2^i₀)) × (Fin s₀ × Fin s₀)`. -/
private def shiftEquiv (G : GridSpec) :
    Shift G ≃ (Fin (2 ^ G.i₀) × Fin (2 ^ G.i₀)) × (Fin G.s₀ × Fin G.s₀) where
  toFun sh := ((sh.a, sh.b), (sh.c, sh.d))
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Single-shift PTAS decoding procedure (`main.tex:559`): move boundary-adjacent excitations off
the `(c, d)` grid lines via `shiftMoveOp`, run Algorithm 1 (`dpSolve`) on the shifted syndrome `σ̃`,
and add `e'` back. -/
noncomputable def ptasDecodeAtShift (P : PortalSpec) {p₀ : ℕ} (C : Code2DTTI P.L P.q p₀)
    (sh : Shift P.toGridSpec) (σ : Syndrome P.L p₀) : Option (PauliError P.L P.q) :=
  let e' := shiftMoveOp C sh.c sh.d σ
  let σTilde := σ + C.syndrome e'
  (dpSolve P C sh σTilde).map (· + e')

/-- Whenever `ptasDecodeAtShift` returns `some e`, `e` has exact syndrome `σ`. -/
theorem ptasDecodeAtShift_syndrome (P : PortalSpec) {p₀ : ℕ} (C : Code2DTTI P.L P.q p₀)
    (sh : Shift P.toGridSpec) (σ : Syndrome P.L p₀) {e : PauliError P.L P.q}
    (he : ptasDecodeAtShift P C sh σ = some e) : C.syndrome e = σ := by
  unfold ptasDecodeAtShift at he
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨e_dp, hdp, rfl⟩ := he
  have hsyn_dp := ((dpSolve_correct P C sh _).1 e_dp hdp).2.1
  rw [C.syndrome_add, hsyn_dp, add_assoc, syndrome_add_self, add_zero]

/-- Core `s₀`-cancellation theorem over all `L²` shifts `(a, b, c, d)`:
combining `shiftMoveOp`, `tti_patching_property`, `tti_rerouting_property`,
`structure_patching_step`, `structure_rerouting_step`, `dpSolve_correct`,
`sum_totalPatchCost_le_crossings`, `sum_totalRerouteCost_le_crossings`, and
`sum_cd_lineCrossings_eq`, the expected excess weight over uniform `sh : Shift P.toGridSpec` is at
most `(3 / 4) * ε' * |e₀|`, so Markov's inequality gives success probability at least `1/4` with
`τ, r, m` completely independent of `s₀`. -/
theorem ptasDecodeAtShift_good_prob (P : PortalSpec) {p₀ : ℕ} (C : Code2DTTI P.L P.q p₀)
    {ε' : ℝ} (hε' : 0 < ε') {σ : Syndrome P.L p₀} (hσ : C.IsValidSyndrome σ)
    {w τ : ℕ} (hw : C.maxStabDeg ≤ w)
    (hs₀ : ((192 * P.q * w : ℕ) : ℝ) / ε' ≤ (P.s₀ : ℝ))
    (hτ_gt : 4 * P.q < τ)
    (hr : 4 * P.q * (τ + 4 * P.q) + 4 * P.q ≤ P.r)
    (hpatch_eps : (((2 + 48 * P.q * w) * (4 * P.q) : ℕ) : ℝ) /
      ((τ - 4 * P.q : ℕ) : ℝ) ≤ ε' / 4)
    (hreroute_eps : (((2 + 48 * P.q * w) * (24 * P.q ^ 2) * P.i₀ : ℕ) : ℝ) /
      (P.portalBound : ℝ) ≤ ε' / 4) :
    let good : Set (Shift P.toGridSpec) :=
      {sh | ∃ e : PauliError P.L P.q,
        ptasDecodeAtShift P C sh σ = some e ∧ C.IsApproxSolution ε' σ e}
    (1 / 4 : ℝ) ≤
      ((uniformOfFintype (Shift P.toGridSpec)).toOuterMeasure good).toReal := by
  classical
  intro good
  have : Nonempty (Shift P.toGridSpec) :=
    ⟨⟨⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩, ⟨0, P.s₀_pos⟩, ⟨0, P.s₀_pos⟩⟩⟩
  rw [toOuterMeasure_uniformOfFintype_toReal]
  have hcardS : (Fintype.card (Shift P.toGridSpec) : ℝ) = (P.L : ℝ) ^ 2 := by
    exact_mod_cast Shift.card_shift P.toGridSpec
  rw [hcardS]
  have hL_pos : (0 : ℝ) < (P.L : ℝ) := by exact_mod_cast P.L_pos
  have hL2_pos : (0 : ℝ) < (P.L : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hL2_pos]
  obtain ⟨e₀, hsyn₀, hmin₀⟩ := C.exists_minWeight hσ
  have hq1 : 1 ≤ P.q := P.hq
  have hβ' : 1 ≤ 4 * P.q := by omega
  let eMv : Fin P.s₀ → Fin P.s₀ → PauliError P.L P.q := fun c d ↦ shiftMoveOp C c d σ
  let eTilde : Fin P.s₀ → Fin P.s₀ → PauliError P.L P.q := fun c d ↦ e₀ + eMv c d
  let excess : Shift P.toGridSpec → ℝ := fun sh ↦
    2 * (errorWeight (eMv sh.c sh.d) : ℝ) +
    (totalPatchCost P sh.c sh.d (eTilde sh.c sh.d) (4 * P.q) (4 * P.q) τ sh.a sh.b : ℝ) +
    totalRerouteCost P sh.c sh.d (eTilde sh.c sh.d) (24 * P.q ^ 2) sh.a sh.b
  have hexcess_nn : ∀ sh, 0 ≤ excess sh := fun sh ↦
    add_nonneg (add_nonneg (by positivity) (Nat.cast_nonneg _))
      (totalRerouteCost_nonneg P sh.c sh.d (eTilde sh.c sh.d) (24 * P.q ^ 2) sh.a sh.b)
  -- Every shift produces `some e` with `|e| ≤ |e₀| + excess sh`!
  have hper_shift : ∀ sh : Shift P.toGridSpec,
      ∃ e : PauliError P.L P.q,
        ptasDecodeAtShift P C sh σ = some e ∧
        C.syndrome e = σ ∧
        (errorWeight e : ℝ) ≤ (errorWeight e₀ : ℝ) + excess sh := by
    intro sh
    let e' := eMv sh.c sh.d
    let σTilde := σ + C.syndrome e'
    have hsynTilde : C.syndrome (eTilde sh.c sh.d) = σTilde := by
      simp only [eTilde, e', σTilde, C.syndrome_add, hsyn₀]
    have hnobd : NoBoundaryExcitations sh.c sh.d σTilde :=
      shiftMoveOp_noBoundaryExcitations C sh.c sh.d σ
    have hpatch :
        HasPatchingProperty P C sh (C.syndrome (eTilde sh.c sh.d)) (4 * P.q) (4 * P.q) := by
      rw [hsynTilde]; exact tti_patching_property P C sh hnobd
    have hreroute :
        HasReroutingProperty P C sh (C.syndrome (eTilde sh.c sh.d)) (24 * P.q ^ 2) (4 * P.q) := by
      rw [hsynTilde]; exact tti_rerouting_property P C sh hnobd
    obtain ⟨e₁, hsyn1, hwt1, hstep1_int, hstep1_line⟩ :=
      structure_patching_step P C sh (le_of_lt hτ_gt) hpatch
    obtain ⟨e₂, hsyn2, hlight2, hwt2⟩ :=
      structure_rerouting_step P C sh hβ' hr hsyn1 hstep1_int hstep1_line hreroute
    have hdp_spec := dpSolve_correct P C sh σTilde
    cases hdp : dpSolve P C sh σTilde with
    | none =>
      exfalso
      exact hdp_spec.2 hdp e₂ hlight2 (hsyn2.trans hsynTilde)
    | some e_dp =>
      obtain ⟨_, hsyn_dp, hmin_dp⟩ := hdp_spec.1 e_dp hdp
      have hle_dp : errorWeight e_dp ≤ errorWeight e₂ :=
        hmin_dp e₂ hlight2 (hsyn2.trans hsynTilde)
      refine ⟨e_dp + e', ?_, ?_, ?_⟩
      · unfold ptasDecodeAtShift
        change (dpSolve P C sh σTilde).map (· + e') = some (e_dp + e')
        rw [hdp]; rfl
      · rw [C.syndrome_add, hsyn_dp, add_assoc, syndrome_add_self, add_zero]
      · have htri_out : (errorWeight (e_dp + e') : ℝ) ≤
            (errorWeight e_dp : ℝ) + (errorWeight e' : ℝ) := by
          exact_mod_cast errorWeight_add_le e_dp e'
        have htri_tilde : (errorWeight (eTilde sh.c sh.d) : ℝ) ≤
            (errorWeight e₀ : ℝ) + (errorWeight e' : ℝ) := by
          exact_mod_cast errorWeight_add_le e₀ e'
        have hdp_le2 : (errorWeight e_dp : ℝ) ≤ (errorWeight e₂ : ℝ) := by exact_mod_cast hle_dp
        have hwt1R : (errorWeight e₁ : ℝ) ≤ (errorWeight (eTilde sh.c sh.d) : ℝ) +
            (totalPatchCost P sh.c sh.d (eTilde sh.c sh.d) (4 * P.q) (4 * P.q) τ sh.a sh.b :
              ℝ) := by
          exact_mod_cast hwt1
        dsimp only [excess, e']
        linarith
  have hgood_of_excess : ∀ sh : Shift P.toGridSpec,
      excess sh ≤ ε' * (errorWeight e₀ : ℝ) → sh ∈ good := by
    intro sh hle
    obtain ⟨e, hdec, hsyn, hwt⟩ := hper_shift sh
    refine ⟨e, hdec, hsyn, fun e' he' ↦ ?_⟩
    have hmin_e' : (errorWeight e₀ : ℝ) ≤ (errorWeight e' : ℝ) := by exact_mod_cast hmin₀ e' he'
    have hnn : (0 : ℝ) ≤ 1 + ε' := by linarith
    calc (errorWeight e : ℝ) ≤ (errorWeight e₀ : ℝ) + excess sh := hwt
      _ ≤ (errorWeight e₀ : ℝ) + ε' * (errorWeight e₀ : ℝ) := by linarith
      _ = (1 + ε') * (errorWeight e₀ : ℝ) := by ring
      _ ≤ (1 + ε') * (errorWeight e' : ℝ) := mul_le_mul_of_nonneg_left hmin_e' hnn
  by_cases he0 : errorWeight e₀ = 0
  · have hzero : e₀ = 0 := by
      funext q
      by_contra hq
      have hpos : 0 < (errorSupport e₀).card := Finset.card_pos.mpr ⟨q, (mem_errorSupport).mpr hq⟩
      rw [card_errorSupport] at hpos; omega
    have hσ0 : σ = 0 := by rw [← hsyn₀, hzero, C.syndrome_zero]
    have hall : (Finset.univ.filter (· ∈ good)) = Finset.univ := by
      ext sh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨e, hdec, hsyn, _⟩ := hper_shift sh
      have heMv0 : eMv sh.c sh.d = 0 := by
        have hsum0 := sum_cd_shiftMoveOp_weight_le C
          (e₀ := (0 : PauliError P.L P.q)) C.syndrome_zero
        simp only [errorWeight_zero, mul_zero, Nat.le_zero] at hsum0
        have hwt0 : errorWeight (shiftMoveOp C sh.c sh.d 0) = 0 := by
          have hmem : (sh.c, sh.d) ∈ (Finset.univ : Finset (Fin P.s₀ × Fin P.s₀)) :=
            Finset.mem_univ _
          exact (Finset.sum_eq_zero_iff.mp hsum0) (sh.c, sh.d) hmem
        funext q
        by_contra hq
        have hpos : 0 < (errorSupport (shiftMoveOp C sh.c sh.d 0)).card :=
          Finset.card_pos.mpr ⟨q, mem_errorSupport.mpr (by simpa [eMv, hσ0] using hq)⟩
        rw [card_errorSupport] at hpos
        omega
      have hσT0 : σ + C.syndrome (eMv sh.c sh.d) = 0 := by simp [hσ0, heMv0]
      have hdp0 : dpSolve P C sh 0 = some 0 ∨
          ∃ e_dp, dpSolve P C sh 0 = some e_dp ∧ errorWeight e_dp = 0 := by
        have hspec := dpSolve_correct P C sh 0
        cases hdp : dpSolve P C sh 0 with
        | none =>
          exfalso; exact hspec.2 hdp 0 (P.isRLight_zero sh) C.syndrome_zero
        | some e_dp =>
          right
          refine ⟨e_dp, rfl, ?_⟩
          have hle := (hspec.1 e_dp hdp).2.2 0 (P.isRLight_zero sh) C.syndrome_zero
          rw [errorWeight_zero, Nat.le_zero] at hle; exact hle
      have he_wt0 : errorWeight e = 0 := by
        unfold ptasDecodeAtShift at hdec
        change (dpSolve P C sh (σ + C.syndrome (eMv sh.c sh.d))).map (· + eMv sh.c sh.d) = some e
          at hdec
        rw [hσT0, heMv0] at hdec
        rcases hdp0 with h0 | ⟨e_dp, hdp, hwt0⟩
        · rw [h0] at hdec; simp only [Option.map_some, add_zero, Option.some.injEq] at hdec
          rw [← hdec]; simp
        · rw [hdp] at hdec; simp only [Option.map_some, add_zero, Option.some.injEq] at hdec
          rw [← hdec]; exact hwt0
      refine ⟨e, hdec, hsyn, fun e' _ ↦ ?_⟩
      rw [he_wt0, Nat.cast_zero]; positivity
    rw [hall, Finset.card_univ, hcardS]
    linarith
  · have he0_pos : (0 : ℝ) < (errorWeight e₀ : ℝ) := by
      have : 0 < errorWeight e₀ := Nat.pos_of_ne_zero he0
      exact_mod_cast this
    have hs₀_pos : (0 : ℝ) < (P.s₀ : ℝ) := by exact_mod_cast P.s₀_pos
    have h2i_pos : (0 : ℝ) < (2 ^ P.i₀ : ℝ) ^ 2 := by positivity
    have hL2_eq : ((2 ^ P.i₀ : ℝ) ^ 2) * (P.s₀ : ℝ) ^ 2 = (P.L : ℝ) ^ 2 := by
      have hL : (P.L : ℝ) = (P.s₀ : ℝ) * (2 ^ P.i₀ : ℝ) := by exact_mod_cast P.toGridSpec.L_eq
      rw [hL]; ring
    -- Bound `∑_{c, d} |e'(c, d)| ≤ 24 * q * s₀ * w * |e₀|`.
    have hmv_sum_nat : (∑ cd : Fin P.s₀ × Fin P.s₀, errorWeight (eMv cd.1 cd.2)) ≤
        24 * P.q * P.s₀ * w * errorWeight e₀ :=
      (sum_cd_shiftMoveOp_weight_le C hsyn₀).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw))
    -- Bound `∑_{c, d} ∑_ℓ lineCrossings c d ℓ (e₀ + e'(c, d)) ≤ (2 + 48 * q * w) * s₀ * |e₀|`.
    have hcross_sum_nat :
        (∑ cd : Fin P.s₀ × Fin P.s₀, ∑ ℓ : GridLine P.toGridSpec,
          lineCrossings cd.1 cd.2 ℓ (eTilde cd.1 cd.2)) ≤
        (2 + 48 * P.q * w) * P.s₀ * errorWeight e₀ := by
      calc (∑ cd : Fin P.s₀ × Fin P.s₀, ∑ ℓ : GridLine P.toGridSpec,
              lineCrossings cd.1 cd.2 ℓ (eTilde cd.1 cd.2))
          ≤ ∑ cd : Fin P.s₀ × Fin P.s₀, ∑ ℓ : GridLine P.toGridSpec,
              (lineCrossings cd.1 cd.2 ℓ e₀ + lineCrossings cd.1 cd.2 ℓ (eMv cd.1 cd.2)) :=
            Finset.sum_le_sum fun cd _ ↦ Finset.sum_le_sum fun ℓ _ ↦
              lineCrossings_add_le cd.1 cd.2 ℓ e₀ (eMv cd.1 cd.2)
        _ = (∑ cd : Fin P.s₀ × Fin P.s₀, ∑ ℓ : GridLine P.toGridSpec,
              lineCrossings cd.1 cd.2 ℓ e₀) +
            (∑ cd : Fin P.s₀ × Fin P.s₀, ∑ ℓ : GridLine P.toGridSpec,
              lineCrossings cd.1 cd.2 ℓ (eMv cd.1 cd.2)) := by
            simp_rw [Finset.sum_add_distrib]
        _ ≤ 2 * P.s₀ * errorWeight e₀ +
            ∑ cd : Fin P.s₀ × Fin P.s₀, 2 * errorWeight (eMv cd.1 cd.2) := by
            rw [sum_cd_lineCrossings_eq e₀]
            exact Nat.add_le_add_left (Finset.sum_le_sum fun cd _ ↦
              sum_lineCrossings_le_two_mul_weight cd.1 cd.2 (eMv cd.1 cd.2)) _
        _ = 2 * P.s₀ * errorWeight e₀ +
            2 * (∑ cd : Fin P.s₀ × Fin P.s₀, errorWeight (eMv cd.1 cd.2)) := by
            rw [Finset.mul_sum]
        _ ≤ 2 * P.s₀ * errorWeight e₀ + 2 * (24 * P.q * P.s₀ * w * errorWeight e₀) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left 2 hmv_sum_nat) _
        _ = (2 + 48 * P.q * w) * P.s₀ * errorWeight e₀ := by ring
    -- Sum `excess sh` over `Shift P.toGridSpec` by reindexing to `(ab, cd)`.
    have hsum1 :
        (∑ cd : Fin P.s₀ × Fin P.s₀, ∑ _ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
          2 * (errorWeight (eMv cd.1 cd.2) : ℝ)) ≤
        (P.L : ℝ) ^ 2 * (ε' / 4) * (errorWeight e₀ : ℝ) := by
      have hmvR : (∑ cd : Fin P.s₀ × Fin P.s₀, (errorWeight (eMv cd.1 cd.2) : ℝ)) ≤
          ((24 * P.q * w : ℕ) : ℝ) * (P.s₀ : ℝ) * (errorWeight e₀ : ℝ) := by
        have h : ((∑ cd : Fin P.s₀ × Fin P.s₀, errorWeight (eMv cd.1 cd.2) : ℕ) : ℝ) ≤
            ((24 * P.q * P.s₀ * w * errorWeight e₀ : ℕ) : ℝ) := by exact_mod_cast hmv_sum_nat
        rw [Nat.cast_sum] at h
        convert h using 1; push_cast; ring
      have h48 : 2 * ((24 * P.q * w : ℕ) : ℝ) ≤ (P.s₀ : ℝ) * (ε' / 4) := by
        have h1 : ((192 * P.q * w : ℕ) : ℝ) ≤ (P.s₀ : ℝ) * ε' := (div_le_iff₀ hε').mp hs₀
        have h192 : ((192 * P.q * w : ℕ) : ℝ) = 8 * ((24 * P.q * w : ℕ) : ℝ) := by
          push_cast; ring
        linarith
      calc (∑ cd : Fin P.s₀ × Fin P.s₀, ∑ _ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
              2 * (errorWeight (eMv cd.1 cd.2) : ℝ))
          = ((2 ^ P.i₀ : ℝ) ^ 2) * (2 * ∑ cd : Fin P.s₀ × Fin P.s₀,
              (errorWeight (eMv cd.1 cd.2) : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, ← Finset.mul_sum]
            rw [← sq]; ring
        _ ≤ ((2 ^ P.i₀ : ℝ) ^ 2) * (2 * (((24 * P.q * w : ℕ) : ℝ) * (P.s₀ : ℝ) *
              (errorWeight e₀ : ℝ))) := by gcongr
        _ = ((2 ^ P.i₀ : ℝ) ^ 2) * (2 * ((24 * P.q * w : ℕ) : ℝ)) * (P.s₀ : ℝ) *
              (errorWeight e₀ : ℝ) := by ring
        _ ≤ ((2 ^ P.i₀ : ℝ) ^ 2) * ((P.s₀ : ℝ) * (ε' / 4)) * (P.s₀ : ℝ) *
              (errorWeight e₀ : ℝ) := by gcongr
        _ = (((2 ^ P.i₀ : ℝ) ^ 2) * (P.s₀ : ℝ) ^ 2) * (ε' / 4) * (errorWeight e₀ : ℝ) := by ring
        _ = (P.L : ℝ) ^ 2 * (ε' / 4) * (errorWeight e₀ : ℝ) := by rw [hL2_eq]
    have hsum2 :
        (∑ cd : Fin P.s₀ × Fin P.s₀, ∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
          (totalPatchCost P cd.1 cd.2 (eTilde cd.1 cd.2) (4 * P.q) (4 * P.q) τ ab.1 ab.2 : ℝ)) ≤
        (P.L : ℝ) ^ 2 * (ε' / 4) * (errorWeight e₀ : ℝ) := by
      have hcrossR : (∑ cd : Fin P.s₀ × Fin P.s₀,
          ((∑ ℓ : GridLine P.toGridSpec, lineCrossings cd.1 cd.2 ℓ (eTilde cd.1 cd.2) : ℕ) : ℝ)) ≤
          (((2 + 48 * P.q * w) * P.s₀ * errorWeight e₀ : ℕ) : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hcross_sum_nat
      have hfactor_nn : (0 : ℝ) ≤
          ((2 ^ P.i₀ : ℝ) ^ 2) * (((P.s₀ * (4 * P.q) : ℕ) : ℝ) / ((τ - 4 * P.q : ℕ) : ℝ)) := by
        positivity
      calc (∑ cd : Fin P.s₀ × Fin P.s₀, ∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
              (totalPatchCost P cd.1 cd.2 (eTilde cd.1 cd.2) (4 * P.q) (4 * P.q) τ ab.1 ab.2 : ℝ))
          ≤ ∑ cd : Fin P.s₀ × Fin P.s₀,
              ((2 ^ P.i₀ : ℝ) ^ 2) * (((P.s₀ * (4 * P.q) : ℕ) : ℝ) / ((τ - 4 * P.q : ℕ) : ℝ)) *
                ((∑ ℓ : GridLine P.toGridSpec,
                  lineCrossings cd.1 cd.2 ℓ (eTilde cd.1 cd.2) : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun cd _ ↦ ?_
            rw [← Nat.cast_sum]
            have hτ_pos : (0 : ℝ) < ((τ - 4 * P.q : ℕ) : ℝ) := by
              have : 0 < τ - 4 * P.q := by omega
              exact_mod_cast this
            have hnat :=
              sum_totalPatchCost_le_crossings P cd.1 cd.2 (eTilde cd.1 cd.2) (4 * P.q) hτ_gt
            have hR : ((τ - 4 * P.q : ℕ) : ℝ) *
                ((∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
                  totalPatchCost P cd.1 cd.2 (eTilde cd.1 cd.2) (4 * P.q) (4 * P.q) τ
                    ab.1 ab.2 : ℕ) : ℝ) ≤
                ((2 ^ P.i₀ : ℝ) ^ 2) * ((P.s₀ * (4 * P.q) : ℕ) : ℝ) *
                  ((∑ ℓ : GridLine P.toGridSpec,
                    lineCrossings cd.1 cd.2 ℓ (eTilde cd.1 cd.2) : ℕ) : ℝ) := by
              exact_mod_cast hnat
            have hrhs : ((2 ^ P.i₀ : ℝ) ^ 2) *
                (((P.s₀ * (4 * P.q) : ℕ) : ℝ) / ((τ - 4 * P.q : ℕ) : ℝ)) *
                ((∑ ℓ : GridLine P.toGridSpec,
                  lineCrossings cd.1 cd.2 ℓ (eTilde cd.1 cd.2) : ℕ) : ℝ) =
                (((2 ^ P.i₀ : ℝ) ^ 2) * ((P.s₀ * (4 * P.q) : ℕ) : ℝ) *
                  ((∑ ℓ : GridLine P.toGridSpec,
                    lineCrossings cd.1 cd.2 ℓ (eTilde cd.1 cd.2) : ℕ) : ℝ)) /
                  ((τ - 4 * P.q : ℕ) : ℝ) := by ring
            rw [hrhs, le_div_iff₀ hτ_pos]
            linarith
        _ = ((2 ^ P.i₀ : ℝ) ^ 2) * (((P.s₀ * (4 * P.q) : ℕ) : ℝ) / ((τ - 4 * P.q : ℕ) : ℝ)) *
              (∑ cd : Fin P.s₀ × Fin P.s₀,
                ((∑ ℓ : GridLine P.toGridSpec,
                  lineCrossings cd.1 cd.2 ℓ (eTilde cd.1 cd.2) : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ ((2 ^ P.i₀ : ℝ) ^ 2) * (((P.s₀ * (4 * P.q) : ℕ) : ℝ) / ((τ - 4 * P.q : ℕ) : ℝ)) *
              (((2 + 48 * P.q * w) * P.s₀ * errorWeight e₀ : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hcrossR hfactor_nn
        _ = (((2 ^ P.i₀ : ℝ) ^ 2) * (P.s₀ : ℝ) ^ 2) *
              ((((2 + 48 * P.q * w) * (4 * P.q) : ℕ) : ℝ) / ((τ - 4 * P.q : ℕ) : ℝ)) *
              (errorWeight e₀ : ℝ) := by push_cast; ring
        _ = (P.L : ℝ) ^ 2 *
              ((((2 + 48 * P.q * w) * (4 * P.q) : ℕ) : ℝ) / ((τ - 4 * P.q : ℕ) : ℝ)) *
              (errorWeight e₀ : ℝ) := by rw [hL2_eq]
        _ ≤ (P.L : ℝ) ^ 2 * (ε' / 4) * (errorWeight e₀ : ℝ) := by gcongr
    have hsum3 :
        (∑ cd : Fin P.s₀ × Fin P.s₀, ∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
          totalRerouteCost P cd.1 cd.2 (eTilde cd.1 cd.2) (24 * P.q ^ 2) ab.1 ab.2) ≤
        (P.L : ℝ) ^ 2 * (ε' / 4) * (errorWeight e₀ : ℝ) := by
      have hcrossR : (∑ cd : Fin P.s₀ × Fin P.s₀,
          ((∑ ℓ : GridLine P.toGridSpec, lineCrossings cd.1 cd.2 ℓ (eTilde cd.1 cd.2) : ℕ) : ℝ)) ≤
          (((2 + 48 * P.q * w) * P.s₀ * errorWeight e₀ : ℕ) : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hcross_sum_nat
      have hfactor_nn : (0 : ℝ) ≤
          ((2 ^ P.i₀ : ℝ) ^ 2) * (((P.s₀ * (24 * P.q ^ 2) * P.i₀ : ℕ) : ℝ) /
            (P.portalBound : ℝ)) := by positivity
      calc (∑ cd : Fin P.s₀ × Fin P.s₀, ∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
              totalRerouteCost P cd.1 cd.2 (eTilde cd.1 cd.2) (24 * P.q ^ 2) ab.1 ab.2)
          ≤ ∑ cd : Fin P.s₀ × Fin P.s₀,
              ((2 ^ P.i₀ : ℝ) ^ 2) * (((P.s₀ * (24 * P.q ^ 2) * P.i₀ : ℕ) : ℝ) /
                (P.portalBound : ℝ)) *
                ((∑ ℓ : GridLine P.toGridSpec,
                  lineCrossings cd.1 cd.2 ℓ (eTilde cd.1 cd.2) : ℕ) : ℝ) :=
            Finset.sum_le_sum fun cd _ ↦
              sum_totalRerouteCost_le_crossings P cd.1 cd.2 (eTilde cd.1 cd.2) (24 * P.q ^ 2)
        _ = ((2 ^ P.i₀ : ℝ) ^ 2) * (((P.s₀ * (24 * P.q ^ 2) * P.i₀ : ℕ) : ℝ) /
              (P.portalBound : ℝ)) *
              (∑ cd : Fin P.s₀ × Fin P.s₀,
                ((∑ ℓ : GridLine P.toGridSpec,
                  lineCrossings cd.1 cd.2 ℓ (eTilde cd.1 cd.2) : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ ((2 ^ P.i₀ : ℝ) ^ 2) * (((P.s₀ * (24 * P.q ^ 2) * P.i₀ : ℕ) : ℝ) /
              (P.portalBound : ℝ)) *
              (((2 + 48 * P.q * w) * P.s₀ * errorWeight e₀ : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hcrossR hfactor_nn
        _ = (((2 ^ P.i₀ : ℝ) ^ 2) * (P.s₀ : ℝ) ^ 2) *
              ((((2 + 48 * P.q * w) * (24 * P.q ^ 2) * P.i₀ : ℕ) : ℝ) / (P.portalBound : ℝ)) *
              (errorWeight e₀ : ℝ) := by push_cast; ring
        _ = (P.L : ℝ) ^ 2 *
              ((((2 + 48 * P.q * w) * (24 * P.q ^ 2) * P.i₀ : ℕ) : ℝ) / (P.portalBound : ℝ)) *
              (errorWeight e₀ : ℝ) := by rw [hL2_eq]
        _ ≤ (P.L : ℝ) ^ 2 * (ε' / 4) * (errorWeight e₀ : ℝ) := by gcongr
    have hsum_excess : (∑ sh : Shift P.toGridSpec, excess sh) ≤
        (P.L : ℝ) ^ 2 * (3 * ε' / 4) * (errorWeight e₀ : ℝ) := by
      have hreidx : (∑ sh : Shift P.toGridSpec, excess sh) =
          ∑ cd : Fin P.s₀ × Fin P.s₀, ∑ ab : Fin (2 ^ P.i₀) × Fin (2 ^ P.i₀),
            excess ⟨ab.1, ab.2, cd.1, cd.2⟩ := by
        rw [Fintype.sum_equiv (shiftEquiv P.toGridSpec) excess
          (fun p ↦ excess ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩) (fun _ ↦ rfl)]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [hreidx]
      simp only [excess, Finset.sum_add_distrib]
      linarith
    -- Markov's inequality over `Shift P.toGridSpec`!
    let badFin := Finset.univ.filter fun sh : Shift P.toGridSpec ↦
      ε' * (errorWeight e₀ : ℝ) < excess sh
    have hbad_le : (badFin.card : ℝ) * (ε' * (errorWeight e₀ : ℝ)) ≤
        (P.L : ℝ) ^ 2 * (3 * ε' / 4) * (errorWeight e₀ : ℝ) := by
      calc (badFin.card : ℝ) * (ε' * (errorWeight e₀ : ℝ))
          = ∑ _sh ∈ badFin, (ε' * (errorWeight e₀ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ sh ∈ badFin, excess sh :=
            Finset.sum_le_sum fun sh hsh ↦ le_of_lt (Finset.mem_filter.mp hsh).2
        _ ≤ ∑ sh : Shift P.toGridSpec, excess sh :=
            Finset.sum_le_univ_sum_of_nonneg hexcess_nn
        _ ≤ (P.L : ℝ) ^ 2 * (3 * ε' / 4) * (errorWeight e₀ : ℝ) := hsum_excess
    have hbad_le34 : (badFin.card : ℝ) ≤ (3 / 4 : ℝ) * (P.L : ℝ) ^ 2 := by
      have hpos : 0 < ε' * (errorWeight e₀ : ℝ) := mul_pos hε' he0_pos
      nlinarith
    have hgood_sub : badFinᶜ ⊆ Finset.univ.filter (· ∈ good) := by
      intro sh hsh
      simp only [Finset.mem_compl, badFin, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt] at hsh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood_of_excess sh hsh⟩
    have hcompl_card : (badFinᶜ.card : ℝ) + (badFin.card : ℝ) = (P.L : ℝ) ^ 2 := by
      have hnat : badFinᶜ.card + badFin.card = Fintype.card (Shift P.toGridSpec) := by
        rw [add_comm]; exact Finset.card_add_card_compl badFin
      have hR : (badFinᶜ.card : ℝ) + (badFin.card : ℝ) =
          (Fintype.card (Shift P.toGridSpec) : ℝ) := by exact_mod_cast hnat
      rwa [hcardS] at hR
    have hcard_le : (badFinᶜ.card : ℝ) ≤ ((Finset.univ.filter (· ∈ good)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hgood_sub
    linarith

/-! ### 3. Explicit PTAS Parameter Choice, Randomized & Derandomized Decoders -/

private theorem two_pow_clog_le_two_mul {n : ℕ} (hn : 1 ≤ n) :
    2 ^ Nat.clog 2 n ≤ 2 * n := by
  cases h : Nat.clog 2 n with
  | zero => simp; omega
  | succ d =>
    have hpow : 2 ^ d < n := by
      by_contra hge
      push Not at hge
      have hle : Nat.clog 2 n ≤ d := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
      omega
    rw [pow_succ]; omega

/-- Effective accuracy parameter `ε' = min ε (1 / 2)`, ensuring `0 < ε' ≤ 1/2` and `ε' ≤ ε`. -/
@[expose] noncomputable def ptasEffEps (ε : ℝ) : ℝ := min ε (1 / 2)

/-- Base exponent `k₀` for `s₀ = 2^{k₀}`: depends only on `(q, w, ε)` (independent of `L`). -/
noncomputable def ptasK0 (q w : ℕ) (ε : ℝ) : ℕ :=
  max 2 (Nat.clog 2 (Nat.ceil (192 * (q : ℝ) * (w : ℝ) / ptasEffEps ε) + 4))

/-- Patching threshold `τ = 4q + ⌈4 (2 + 48qw)(4q) / ε'⌉ + 1 = O_{q,w}(1 / ε')`. -/
noncomputable def ptasTau (q w : ℕ) (ε : ℝ) : ℕ :=
  4 * q + Nat.ceil (4 * (((2 + 48 * q * w) * (4 * q) : ℕ) : ℝ) / ptasEffEps ε) + 1

/-- Lightness parameter `r = 4q(τ + 4q) + 4q = O_{q,w}(1 / ε')`, independent of `L`. -/
noncomputable def ptasLightness (q w : ℕ) (ε : ℝ) : ℕ :=
  4 * q * (ptasTau q w ε + 4 * q) + 4 * q

/-- Portal exponent `portalExp` so that `m = (3 · 2^{portalExp} + 1) q = Θ_{q,w}((log L) / ε')`. -/
noncomputable def ptasPortalExp (q w i₀ : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.clog 2
    (Nat.ceil (4 * (((2 + 48 * q * w) * (24 * q ^ 2) * i₀ : ℕ) : ℝ) /
      ((q : ℝ) * ptasEffEps ε)) + 1))

/-- Explicit `PortalSpec` for lattice size `L = 2^k` when `ptasK0 q w ε < k`. -/
noncomputable def ptasPortalSpec (q w k : ℕ) (hq : 1 ≤ q) (ε : ℝ)
    (hk : ptasK0 q w ε < k) : PortalSpec where
  s₀ := 2 ^ ptasK0 q w ε
  i₀ := k - ptasK0 q w ε
  q := q
  hs₀ := by
    have hk2 : 2 ≤ ptasK0 q w ε := le_max_left _ _
    have h4 : 2 ^ 2 ≤ 2 ^ ptasK0 q w ε := Nat.pow_le_pow_right (by decide) hk2
    omega
  hi₀ := by omega
  hq := hq
  k₀ := ptasK0 q w ε
  hk₀ := le_max_left _ _
  hs₀_pow := rfl
  portalExp := ptasPortalExp q w (k - ptasK0 q w ε) ε
  r := ptasLightness q w ε

/-- The lattice size of `ptasPortalSpec q w k hq ε hk` is exactly `2 ^ k`. -/
theorem ptasPortalSpec_L_eq (q w k : ℕ) (hq : 1 ≤ q) (ε : ℝ) (hk : ptasK0 q w ε < k) :
    (ptasPortalSpec q w k hq ε hk).L = 2 ^ k := by
  change 2 ^ ptasK0 q w ε * 2 ^ (k - ptasK0 q w ε) = 2 ^ k
  rw [← pow_add, Nat.add_sub_of_le (le_of_lt hk)]

/-- The qubit multiplicity of `ptasPortalSpec q w k hq ε hk` is `q`. -/
theorem ptasPortalSpec_q_eq (q w k : ℕ) (hq : 1 ≤ q) (ε : ℝ) (hk : ptasK0 q w ε < k) :
    (ptasPortalSpec q w k hq ε hk).q = q := by rfl

/-- **Randomized PTAS Decoder (`thm:PTAS2DTTI`, `main.tex:158-161, 559`)**:
for any 2D TTI code on an `L × L` lattice (`L = 2^k`) with `q ≥ 1`, `C.maxStabDeg ≤ w`, and
`ε > 0`, returns a genuine probability distribution `PMF (PauliError (2^k) q)` by sampling a
uniform shift `(a, b, c, d)` and running `ptasDecodeAtShift` (falling back to exact exhaustive
search when `L ≤ s₀`). -/
noncomputable def randomizedPTAS (q w k : ℕ) (hq : 1 ≤ q) (ε : ℝ) {p₀ : ℕ}
    (C : Code2DTTI (2 ^ k) q p₀) (σ : Syndrome (2 ^ k) p₀) : PMF (PauliError (2 ^ k) q) :=
  if hk : ptasK0 q w ε < k then
    let P := ptasPortalSpec q w k hq ε hk
    let hL : P.L = 2 ^ k := ptasPortalSpec_L_eq q w k hq ε hk
    let hqP : P.q = q := ptasPortalSpec_q_eq q w k hq ε hk
    let CP : Code2DTTI P.L P.q p₀ := castCode2DTTI hL.symm hqP.symm C
    let σP : Syndrome P.L p₀ := castSyndrome hL.symm σ
    have : Nonempty (Shift P.toGridSpec) :=
      ⟨⟨⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩, ⟨0, P.s₀_pos⟩, ⟨0, P.s₀_pos⟩⟩⟩
    (uniformOfFintype (Shift P.toGridSpec)).map fun sh ↦
      castPauliError hL hqP ((ptasDecodeAtShift P CP sh σP).getD 0)
  else
    PMF.pure (exactMinWeightDecode C σ)

/-- **Derandomized PTAS Decoder (`thm:PTAS2DTTI`, `main.tex:160, 563`)**:
iterates over all `L²` shifts `(a, b, c, d)` and returns the minimum-weight valid output of
`ptasDecodeAtShift` (falling back to exact exhaustive search when `L ≤ s₀`). -/
noncomputable def derandomizedPTAS (q w k : ℕ) (hq : 1 ≤ q) (ε : ℝ) {p₀ : ℕ}
    (C : Code2DTTI (2 ^ k) q p₀) (σ : Syndrome (2 ^ k) p₀) : PauliError (2 ^ k) q :=
  if hk : ptasK0 q w ε < k then
    let P := ptasPortalSpec q w k hq ε hk
    let hL : P.L = 2 ^ k := ptasPortalSpec_L_eq q w k hq ε hk
    let hqP : P.q = q := ptasPortalSpec_q_eq q w k hq ε hk
    let CP : Code2DTTI P.L P.q p₀ := castCode2DTTI hL.symm hqP.symm C
    let σP : Syndrome P.L p₀ := castSyndrome hL.symm σ
    let cands : Finset (PauliError (2 ^ k) q) :=
      (Finset.univ.image fun sh : Shift P.toGridSpec ↦
        castPauliError hL hqP ((ptasDecodeAtShift P CP sh σP).getD 0)).filter
        fun e ↦ C.syndrome e = σ
    if hne : cands.Nonempty then (cands.exists_min_image errorWeight hne).choose else 0
  else
    exactMinWeightDecode C σ

/-- Operational worst-case step count of `randomizedPTAS` (`O(L²)` shift-move + Algorithm 1 DP
steps, or exhaustive search on `L ≤ s₀`). -/
noncomputable def ptasRandTime (q w k : ℕ) (hq : 1 ≤ q) (ε : ℝ) : ℕ :=
  if hk : ptasK0 q w ε < k then
    let P := ptasPortalSpec q w k hq ε hk
    (2 ^ k) ^ 2 + Finset.univ.sup fun sh : Shift P.toGridSpec ↦ dpTimeSteps P sh
  else
    4 ^ (q * (2 ^ k) ^ 2) * ((2 ^ k) ^ 2 + 1)

/-- Operational space usage of `randomizedPTAS` (`O(L²)` shift-move + Algorithm 1 DP table cells,
or exhaustive search on `L ≤ s₀`). -/
noncomputable def ptasRandSpace (q w k : ℕ) (hq : 1 ≤ q) (ε : ℝ) : ℕ :=
  if hk : ptasK0 q w ε < k then
    let P := ptasPortalSpec q w k hq ε hk
    (2 ^ k) ^ 2 + Finset.univ.sup fun sh : Shift P.toGridSpec ↦ dpSpaceCells P sh
  else
    4 ^ (q * (2 ^ k) ^ 2) + (2 ^ k) ^ 2

/-- Operational step count of `derandomizedPTAS`: summing over all `L²` shifts `(a, b, c, d)`
(`main.tex:563`). -/
noncomputable def ptasDetTime (q w k : ℕ) (hq : 1 ≤ q) (ε : ℝ) : ℕ :=
  if hk : ptasK0 q w ε < k then
    let P := ptasPortalSpec q w k hq ε hk
    ∑ sh : Shift P.toGridSpec, ((2 ^ k) ^ 2 + dpTimeSteps P sh)
  else
    4 ^ (q * (2 ^ k) ^ 2) * ((2 ^ k) ^ 2 + 1)

/-- Operational space usage of `derandomizedPTAS`: Algorithm 1 table space reused across shifts plus
`O(L²)` to store the best recovery so far (`main.tex:563`). -/
noncomputable def ptasDetSpace (q w k : ℕ) (hq : 1 ≤ q) (ε : ℝ) : ℕ :=
  if hk : ptasK0 q w ε < k then
    let P := ptasPortalSpec q w k hq ε hk
    2 * (2 ^ k) ^ 2 + Finset.univ.sup fun sh : Shift P.toGridSpec ↦ dpSpaceCells P sh
  else
    4 ^ (q * (2 ^ k) ^ 2) + 2 * (2 ^ k) ^ 2

/-! ### 4. Parameter Verification Lemmas and Theorem `thm:PTAS2DTTI` -/

private theorem ptasPortalSpec_params_ok (q w k : ℕ) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε)
    (hk : ptasK0 q w ε < k) :
    let P := ptasPortalSpec q w k hq ε hk
    let ε' := ptasEffEps ε
    let τ := ptasTau q w ε
    0 < ε' ∧ ε' ≤ ε ∧ ε' ≤ 1 / 2 ∧
    ((192 * P.q * w : ℕ) : ℝ) / ε' ≤ (P.s₀ : ℝ) ∧
    4 * P.q < τ ∧
    4 * P.q * (τ + 4 * P.q) + 4 * P.q ≤ P.r ∧
    (((2 + 48 * P.q * w) * (4 * P.q) : ℕ) : ℝ) / ((τ - 4 * P.q : ℕ) : ℝ) ≤ ε' / 4 ∧
    (((2 + 48 * P.q * w) * (24 * P.q ^ 2) * P.i₀ : ℕ) : ℝ) / (P.portalBound : ℝ) ≤ ε' / 4 := by
  intro P ε' τ
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  refine ⟨hε'_pos, hε'_le, hε'_half, ?_, ?_, ?_, ?_, ?_⟩
  · -- `192 * q * w / ε' ≤ s₀ = 2 ^ k₀`.
    let n0 := Nat.ceil (192 * (q : ℝ) * (w : ℝ) / ε') + 4
    have hle1 : 192 * (q : ℝ) * (w : ℝ) / ε' ≤ (n0 : ℝ) := by
      have hceil : 192 * (q : ℝ) * (w : ℝ) / ε' ≤
          (Nat.ceil (192 * (q : ℝ) * (w : ℝ) / ε') : ℝ) := Nat.le_ceil _
      push_cast [n0]; linarith
    have hle2 : n0 ≤ 2 ^ ptasK0 q w ε :=
      (Nat.le_pow_clog (by decide : 1 < 2) n0).trans
        (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hle2R : (n0 : ℝ) ≤ (P.s₀ : ℝ) := by exact_mod_cast hle2
    calc ((192 * P.q * w : ℕ) : ℝ) / ε' = 192 * (q : ℝ) * (w : ℝ) / ε' := by
          change ((192 * q * w : ℕ) : ℝ) / ε' = _; push_cast; ring
      _ ≤ (n0 : ℝ) := hle1
      _ ≤ (P.s₀ : ℝ) := hle2R
  · change 4 * q < 4 * q + _ + 1; omega
  · exact le_rfl
  · -- Patching threshold `τ`: `(2 + 48qw)(4q) / (τ - 4q) ≤ ε' / 4`.
    let num : ℝ := (((2 + 48 * q * w) * (4 * q) : ℕ) : ℝ)
    have hsub : τ - 4 * P.q = Nat.ceil (4 * num / ε') + 1 := by
      change 4 * q + Nat.ceil (4 * num / ε') + 1 - 4 * q = _; omega
    have hden_pos : (0 : ℝ) < ((τ - 4 * P.q : ℕ) : ℝ) := by rw [hsub]; positivity
    rw [div_le_iff₀ hden_pos]
    have hceil : 4 * num / ε' ≤ ((τ - 4 * P.q : ℕ) : ℝ) := by
      rw [hsub]
      have hc : 4 * num / ε' ≤ (Nat.ceil (4 * num / ε') : ℝ) := Nat.le_ceil _
      push_cast; linarith
    have hmul := (div_le_iff₀ hε'_pos).mp hceil
    change num ≤ ε' / 4 * ((τ - 4 * P.q : ℕ) : ℝ)
    linarith
  · -- Portal bound `m = P.portalBound ≥ q * 2 ^ portalExp`:
    let num : ℝ := (((2 + 48 * q * w) * (24 * q ^ 2) * P.i₀ : ℕ) : ℝ)
    have hm_pos : (0 : ℝ) < (P.portalBound : ℝ) := by
      have := P.four_le_portalBound; exact_mod_cast (by omega : 0 < P.portalBound)
    rw [div_le_iff₀ hm_pos]
    let n1 := Nat.ceil (4 * num / ((q : ℝ) * ε')) + 1
    have hpow_ge : n1 ≤ 2 ^ P.portalExp :=
      (Nat.le_pow_clog (by decide : 1 < 2) n1).trans
        (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hm_ge : q * 2 ^ P.portalExp ≤ P.portalBound := by
      change q * 2 ^ P.portalExp ≤ (3 * (2 ^ P.portalExp + 1) - 2) * q
      rw [Nat.mul_comm q]
      exact Nat.mul_le_mul_right q (by omega)
    have hm_geR : (q : ℝ) * (n1 : ℝ) ≤ (P.portalBound : ℝ) := by
      have h1 : q * n1 ≤ P.portalBound := (Nat.mul_le_mul_left q hpow_ge).trans hm_ge
      exact_mod_cast h1
    have hceil : 4 * num / ((q : ℝ) * ε') ≤ (n1 : ℝ) := by
      have hc : 4 * num / ((q : ℝ) * ε') ≤ (Nat.ceil (4 * num / ((q : ℝ) * ε')) : ℝ) :=
        Nat.le_ceil _
      push_cast [n1]; linarith
    have hqε_pos : 0 < (q : ℝ) * ε' := mul_pos hq_pos hε'_pos
    have hmul := (div_le_iff₀ hqε_pos).mp hceil
    have hmul2 : (n1 : ℝ) * ((q : ℝ) * ε') ≤ (P.portalBound : ℝ) * ε' := by
      have : (n1 : ℝ) * ((q : ℝ) * ε') = ((q : ℝ) * (n1 : ℝ)) * ε' := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hm_geR (le_of_lt hε'_pos)
    change num ≤ ε' / 4 * (P.portalBound : ℝ)
    linarith [show ε' / 4 * (P.portalBound : ℝ) = (P.portalBound : ℝ) * ε' / 4 by ring]

private theorem ptasPortalSpec_complexity_bounds (q w : ℕ) (hq : 1 ≤ q) :
    let c_m : ℝ := 4 * (q : ℝ) * (8 * (((2 + 48 * q * w) * (24 * q) : ℕ) : ℝ) + 4) + 1
    let c_r : ℝ := 4 * (q : ℝ) * (4 * (((2 + 48 * q * w) * (4 * q) : ℕ) : ℝ) + 8 * (q : ℝ) + 4)
    1 ≤ c_m ∧ 0 ≤ c_r ∧
    ∀ {k : ℕ} {ε : ℝ}, 0 < ε → ∀ (hk : ptasK0 q w ε < k),
      let P := ptasPortalSpec q w k hq ε hk
      (P.portalBound : ℝ) ≤ c_m * Real.logb 2 (P.L : ℝ) / ptasEffEps ε ∧
      (P.r : ℝ) ≤ c_r / ptasEffEps ε := by
  intro c_m c_r
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hc_m_ge1 : 1 ≤ c_m := by
    have hnn : (0 : ℝ) ≤ 4 * (q : ℝ) * (8 * (((2 + 48 * q * w) * (24 * q) : ℕ) : ℝ) + 4) := by
      positivity
    dsimp only [c_m]; linarith
  refine ⟨hc_m_ge1, by positivity, ?_⟩
  intro k ε hε hk P
  let ε' := ptasEffEps ε
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  have h1_le_inv : (2 : ℝ) ≤ 1 / ε' := by
    rw [le_div_iff₀ hε'_pos]; linarith
  have hi0_le_log : (P.i₀ : ℝ) ≤ Real.logb 2 (P.L : ℝ) := by
    have hpow_le : (2 ^ P.i₀ : ℝ) ≤ (P.L : ℝ) := by
      have hL : P.L = P.s₀ * 2 ^ P.i₀ := P.toGridSpec.L_eq
      have hs1 : 1 ≤ P.s₀ := P.s₀_pos
      exact_mod_cast (by nlinarith : 2 ^ P.i₀ ≤ P.L)
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow_le
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  have h1_le_log : (1 : ℝ) ≤ Real.logb 2 (P.L : ℝ) := by
    have hi1 : (1 : ℝ) ≤ (P.i₀ : ℝ) := by exact_mod_cast P.hi₀
    linarith
  constructor
  · -- Upper bound on `P.portalBound = (3 * 2 ^ portalExp + 1) * q`.
    let X : ℝ := 4 * (((2 + 48 * q * w) * (24 * q ^ 2) * P.i₀ : ℕ) : ℝ) / ((q : ℝ) * ε')
    let n1 : ℕ := Nat.ceil X + 1
    have hX_nn : 0 ≤ X := by positivity
    have hpow_le : 2 ^ P.portalExp ≤ 2 * n1 := by
      change 2 ^ max 1 (Nat.clog 2 n1) ≤ 2 * n1
      by_cases hmax : 1 ≤ Nat.clog 2 n1
      · rw [max_eq_right hmax]
        exact two_pow_clog_le_two_mul (Nat.succ_pos _)
      · rw [max_eq_left (by omega)]
        have : 1 ≤ n1 := Nat.succ_pos _
        omega
    have hm_le_4q : P.portalBound ≤ 4 * q * (2 * n1) := by
      have h1 : 1 ≤ 2 ^ P.portalExp := Nat.one_le_two_pow
      have h2 : P.portalBound ≤ 4 * q * 2 ^ P.portalExp := by
        have h3 : 3 * (2 ^ P.portalExp + 1) - 2 ≤ 4 * 2 ^ P.portalExp := by omega
        calc P.portalBound = (3 * (2 ^ P.portalExp + 1) - 2) * q := rfl
          _ ≤ (4 * 2 ^ P.portalExp) * q := Nat.mul_le_mul_right q h3
          _ = 4 * q * 2 ^ P.portalExp := by ring
      exact h2.trans (Nat.mul_le_mul_left _ hpow_le)
    have hn1_le : (n1 : ℝ) ≤ X + 2 := by
      have hlt : (Nat.ceil X : ℝ) < X + 1 := Nat.ceil_lt_add_one hX_nn
      push_cast [n1]; linarith
    have hX_eq : X = 4 * (((2 + 48 * q * w) * (24 * q) : ℕ) : ℝ) * (P.i₀ : ℝ) / ε' := by
      dsimp only [X]
      have hqne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
      push_cast; field_simp
    have hX_le : X ≤ 4 * (((2 + 48 * q * w) * (24 * q) : ℕ) : ℝ) * Real.logb 2 (P.L : ℝ) / ε' := by
      rw [hX_eq]
      have hcoeff_nn : (0 : ℝ) ≤ 4 * (((2 + 48 * q * w) * (24 * q) : ℕ) : ℝ) := by positivity
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi0_le_log hcoeff_nn)
        (le_of_lt hε'_pos)
    have h2_le : (2 : ℝ) ≤ 2 * Real.logb 2 (P.L : ℝ) / ε' := by
      have h2 : (1 / ε') ≤ Real.logb 2 (P.L : ℝ) / ε' :=
        div_le_div_of_nonneg_right h1_le_log (le_of_lt hε'_pos)
      have hnn : 0 ≤ Real.logb 2 (P.L : ℝ) / ε' := by
        have : 0 ≤ Real.logb 2 (P.L : ℝ) := by linarith
        positivity
      linarith [show 2 * Real.logb 2 (P.L : ℝ) / ε' = 2 * (Real.logb 2 (P.L : ℝ) / ε') by ring]
    have hm_R : (P.portalBound : ℝ) ≤ 4 * (q : ℝ) * (2 * (n1 : ℝ)) := by exact_mod_cast hm_le_4q
    calc (P.portalBound : ℝ)
        ≤ 4 * (q : ℝ) * (2 * (n1 : ℝ)) := hm_R
      _ ≤ 4 * (q : ℝ) * (2 * (X + 2)) := by gcongr
      _ ≤ 4 * (q : ℝ) * (2 * (4 * (((2 + 48 * q * w) * (24 * q) : ℕ) : ℝ) *
            Real.logb 2 (P.L : ℝ) / ε' + 2 * Real.logb 2 (P.L : ℝ) / ε')) := by gcongr
      _ = 4 * (q : ℝ) * (8 * (((2 + 48 * q * w) * (24 * q) : ℕ) : ℝ) + 4) *
            Real.logb 2 (P.L : ℝ) / ε' := by ring
      _ ≤ c_m * Real.logb 2 (P.L : ℝ) / ε' := by
          have hlog_nn : 0 ≤ Real.logb 2 (P.L : ℝ) := by linarith
          have hcm_ge : 4 * (q : ℝ) * (8 * (((2 + 48 * q * w) * (24 * q) : ℕ) : ℝ) + 4) ≤ c_m := by
            dsimp only [c_m]; linarith
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcm_ge hlog_nn)
            (le_of_lt hε'_pos)
  · -- Upper bound on `P.r = 4 * q * (τ + 4 * q) + 4 * q`.
    let Y : ℝ := 4 * (((2 + 48 * q * w) * (4 * q) : ℕ) : ℝ) / ε'
    have hY_nn : 0 ≤ Y := by positivity
    have hceil_lt : (Nat.ceil Y : ℝ) < Y + 1 := Nat.ceil_lt_add_one hY_nn
    have hτ_le : (ptasTau q w ε : ℝ) ≤ 4 * (q : ℝ) + Y + 2 := by
      have : (ptasTau q w ε : ℝ) = 4 * (q : ℝ) + (Nat.ceil Y : ℝ) + 1 := by
        unfold ptasTau
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith
    have hr_eq : (P.r : ℝ) = 4 * (q : ℝ) * ((ptasTau q w ε : ℝ) + 4 * (q : ℝ)) + 4 * (q : ℝ) := by
      change ((4 * q * (ptasTau q w ε + 4 * q) + 4 * q : ℕ) : ℝ) = _
      push_cast; ring
    have hinv_ge1 : (1 : ℝ) ≤ 1 / ε' := by linarith
    have hq_inv : (8 * (q : ℝ) + 3) ≤ (8 * (q : ℝ) + 4) / ε' := by
      have hnn : (0 : ℝ) ≤ 8 * (q : ℝ) + 3 := by positivity
      calc 8 * (q : ℝ) + 3 = (8 * (q : ℝ) + 3) * 1 := (mul_one _).symm
        _ ≤ (8 * (q : ℝ) + 3) * (1 / ε') := mul_le_mul_of_nonneg_left hinv_ge1 hnn
        _ = (8 * (q : ℝ) + 3) / ε' := by ring
        _ ≤ (8 * (q : ℝ) + 4) / ε' :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hε'_pos)
    calc (P.r : ℝ)
        = 4 * (q : ℝ) * ((ptasTau q w ε : ℝ) + 4 * (q : ℝ) + 1) := by rw [hr_eq]; ring
      _ ≤ 4 * (q : ℝ) * ((4 * (q : ℝ) + Y + 2) + 4 * (q : ℝ) + 1) := by gcongr
      _ = 4 * (q : ℝ) * (Y + (8 * (q : ℝ) + 3)) := by ring
      _ ≤ 4 * (q : ℝ) * (Y + (8 * (q : ℝ) + 4) / ε') := by gcongr
      _ = c_r / ε' := by dsimp only [c_r, Y]; ring

private theorem one_le_logb_two_pow {k : ℕ} (hk1 : 1 ≤ k) :
    (1 : ℝ) ≤ Real.logb 2 ((2 ^ k : ℕ) : ℝ) := by
  have h2k : (2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
    exact_mod_cast this
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h2k
  simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h

/-- **Theorem `thm:PTAS2DTTI` — Randomized PTAS (`main.tex:158-161`)**:
for fixed `q ≥ 1`, `w`, and `ε > 0`, there exist constants `C > 0` and `D = O_{q,w}(1 + 1/ε)`
independent of `L` such that for every power-of-two lattice size `L = 2^k` (`k ≥ 1`), every 2D TTI
code `Ccode : Code2DTTI (2^k) q p₀` with `Ccode.maxStabDeg ≤ w`, and every valid syndrome `σ`:
1. `randomizedPTAS` outputs a `(1 + ε)`-approximate minimum-weight recovery with probability at
   least `1/4`,
2. both its operational time `ptasRandTime` and space `ptasRandSpace` are at most
   `C * L^2 * (Real.logb 2 L) ^ D`. -/
theorem ptas_2d_tti_randomized (q w : ℕ) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧
      (D : ℝ) ≤ (32 * (q : ℝ) * (4 * (((2 + 48 * q * w) * (4 * q) : ℕ) : ℝ) + 8 * (q : ℝ) + 4)) /
        ptasEffEps ε + 2 ∧
      ∀ (k : ℕ) (_hk1 : 1 ≤ k) {p₀ : ℕ} (Ccode : Code2DTTI (2 ^ k) q p₀)
        (σ : Syndrome (2 ^ k) p₀),
        Ccode.maxStabDeg ≤ w → Ccode.IsValidSyndrome σ →
        (1 / 4 : ℝ) ≤
          ((randomizedPTAS q w k hq ε Ccode σ).toOuterMeasure
            {e | Ccode.IsApproxSolution ε σ e}).toReal ∧
        (ptasRandTime q w k hq ε : ℝ) ≤
          C * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D ∧
        (ptasRandSpace q w k hq ε : ℝ) ≤
          C * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D := by
  let ε' := ptasEffEps ε
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let s₀ := 2 ^ ptasK0 q w ε
  let c_m : ℝ := 4 * (q : ℝ) * (8 * (((2 + 48 * q * w) * (24 * q) : ℕ) : ℝ) + 4) + 1
  let c_r : ℝ := 4 * (q : ℝ) * (4 * (((2 + 48 * q * w) * (4 * q) : ℕ) : ℝ) + 8 * (q : ℝ) + 4)
  have hcb := ptasPortalSpec_complexity_bounds q w hq
  obtain ⟨C_dp, D, hC_dp_pos, hD_le, hdp_all⟩ := dp_theorem q s₀ c_m c_r ε' hcb.1 hcb.2.1 hε'_pos
  let C_small : ℝ := ((4 ^ (q * s₀ ^ 2) : ℕ) : ℝ) * 2
  let C : ℝ := max (C_dp + 2) (C_small + 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C, D, hC_pos, ?_, ?_⟩
  · have h8 : 8 * (c_r / ε') + 2 =
        (32 * (q : ℝ) * (4 * (((2 + 48 * q * w) * (4 * q) : ℕ) : ℝ) + 8 * (q : ℝ) + 4)) /
          ε' + 2 := by dsimp only [c_r]; ring
    linarith
  · intro k hk1 p₀ Ccode σ hw hσ
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 ((2 ^ k : ℕ) : ℝ) := one_le_logb_two_pow hk1
    have hlogD_ge1 : (1 : ℝ) ≤ (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D :=
      one_le_pow₀ hlog_ge1
    by_cases hk : ptasK0 q w ε < k
    · let P := ptasPortalSpec q w k hq ε hk
      let hL : P.L = 2 ^ k := ptasPortalSpec_L_eq q w k hq ε hk
      let hqP : P.q = q := ptasPortalSpec_q_eq q w k hq ε hk
      let CP : Code2DTTI P.L P.q p₀ := castCode2DTTI hL.symm hqP.symm Ccode
      let σP : Syndrome P.L p₀ := castSyndrome hL.symm σ
      have hparams := ptasPortalSpec_params_ok q w k hq hε hk
      have hcbk := hcb.2.2 hε hk
      have hC_ge : C_dp + 1 ≤ C := by
        have := le_max_left (C_dp + 2) (C_small + 2); linarith
      refine ⟨?_, ?_, ?_⟩
      · -- Success probability `≥ 1/4`.
        classical
        unfold randomizedPTAS
        simp only [hk, ↓reduceDIte]
        rw [PMF.toOuterMeasure_map_apply]
        have hprobP := ptasDecodeAtShift_good_prob P CP hε'_pos
          ((castCode2DTTI_isValidSyndrome hL.symm hqP.symm Ccode σ).mpr hσ)
          (by dsimp only [CP]; rw [castCode2DTTI_maxStabDeg]; exact hw)
          hparams.2.2.2.1 hparams.2.2.2.2.1 hparams.2.2.2.2.2.1
          hparams.2.2.2.2.2.2.1 hparams.2.2.2.2.2.2.2
        dsimp only at hprobP
        refine hprobP.trans ?_
        have hsub :
            ∀ sh : Shift P.toGridSpec,
              (∃ e : PauliError P.L P.q,
                ptasDecodeAtShift P CP sh σP = some e ∧ CP.IsApproxSolution ε' σP e) →
              Ccode.IsApproxSolution ε σ
                (castPauliError hL hqP ((ptasDecodeAtShift P CP sh σP).getD 0)) := by
          rintro sh ⟨e, hdec, happrox⟩
          simp only [hdec, Option.getD_some]
          have happrox' : Ccode.IsApproxSolution ε' σ (castPauliError hL hqP e) := by
            have h1 := (castCode2DTTI_isApproxSolution hL.symm hqP.symm Ccode ε' σ
              (castPauliError hL hqP e)).mp
            rw [castPauliError_symm_self] at h1
            exact h1 happrox
          refine ⟨happrox'.1, fun e₀ he₀ ↦ ?_⟩
          have hle := happrox'.2 e₀ he₀
          have hnn : (0 : ℝ) ≤ (errorWeight e₀ : ℝ) := Nat.cast_nonneg _
          exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) hnn)
        have : Nonempty (Shift P.toGridSpec) :=
          ⟨⟨⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩, ⟨0, P.s₀_pos⟩, ⟨0, P.s₀_pos⟩⟩⟩
        rw [toOuterMeasure_uniformOfFintype_toReal, toOuterMeasure_uniformOfFintype_toReal]
        refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun sh hsh ↦ ?_))
          (Nat.cast_nonneg _)
        rw [Finset.mem_filter] at hsh ⊢
        exact ⟨Finset.mem_univ sh, hsub sh hsh.2⟩
      · -- Time bound: `(2^k)^2 + sup dpTimeSteps P sh ≤ C * (2^k)^2 * (log₂ (2^k))^D`.
        unfold ptasRandTime
        simp only [hk, ↓reduceDIte]
        have hsup : ((Finset.univ.sup fun sh : Shift P.toGridSpec ↦ dpTimeSteps P sh : ℕ) : ℝ) ≤
            C_dp * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D := by
          have : Nonempty (Shift P.toGridSpec) :=
            ⟨⟨⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩, ⟨0, P.s₀_pos⟩, ⟨0, P.s₀_pos⟩⟩⟩
          obtain ⟨sh₀, _, hsh₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
            (fun sh : Shift P.toGridSpec ↦ dpTimeSteps P sh)
          rw [hsh₀]
          have hdp := (hdp_all P CP sh₀ σP rfl rfl hcbk.1 hcbk.2).2.1
          rwa [hL] at hdp
        have hL2_le : (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
            ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D := by
          have hnn : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 := by positivity
          simpa using mul_le_mul_of_nonneg_left hlogD_ge1 hnn
        have hcast : (((2 ^ k) ^ 2 +
            Finset.univ.sup fun sh : Shift P.toGridSpec ↦ dpTimeSteps P sh : ℕ) : ℝ) =
            ((2 ^ k : ℕ) : ℝ) ^ 2 +
              ((Finset.univ.sup fun sh : Shift P.toGridSpec ↦ dpTimeSteps P sh : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_pow]
        rw [hcast]
        have hfac_nn : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D := by
          positivity
        calc ((2 ^ k : ℕ) : ℝ) ^ 2 +
              ((Finset.univ.sup fun sh : Shift P.toGridSpec ↦ dpTimeSteps P sh : ℕ) : ℝ)
            ≤ (C_dp + 1) * (((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D) := by
              linarith
          _ ≤ C * (((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D) :=
              mul_le_mul_of_nonneg_right hC_ge hfac_nn
          _ = C * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D := by ring
      · -- Space bound: `(2^k)^2 + sup dpSpaceCells P sh ≤ C * (2^k)^2 * (log₂ (2^k))^D`.
        unfold ptasRandSpace
        simp only [hk, ↓reduceDIte]
        have hsup : ((Finset.univ.sup fun sh : Shift P.toGridSpec ↦ dpSpaceCells P sh : ℕ) : ℝ) ≤
            C_dp * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D := by
          have : Nonempty (Shift P.toGridSpec) :=
            ⟨⟨⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩, ⟨0, P.s₀_pos⟩, ⟨0, P.s₀_pos⟩⟩⟩
          obtain ⟨sh₀, _, hsh₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
            (fun sh : Shift P.toGridSpec ↦ dpSpaceCells P sh)
          rw [hsh₀]
          have hdp := (hdp_all P CP sh₀ σP rfl rfl hcbk.1 hcbk.2).2.2
          rwa [hL] at hdp
        have hL2_le : (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
            ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D := by
          have hnn : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 := by positivity
          simpa using mul_le_mul_of_nonneg_left hlogD_ge1 hnn
        have hcast : (((2 ^ k) ^ 2 +
            Finset.univ.sup fun sh : Shift P.toGridSpec ↦ dpSpaceCells P sh : ℕ) : ℝ) =
            ((2 ^ k : ℕ) : ℝ) ^ 2 +
              ((Finset.univ.sup fun sh : Shift P.toGridSpec ↦ dpSpaceCells P sh : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_pow]
        rw [hcast]
        have hfac_nn : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D := by
          positivity
        calc ((2 ^ k : ℕ) : ℝ) ^ 2 +
              ((Finset.univ.sup fun sh : Shift P.toGridSpec ↦ dpSpaceCells P sh : ℕ) : ℝ)
            ≤ (C_dp + 1) * (((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D) := by
              linarith
          _ ≤ C * (((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D) :=
              mul_le_mul_of_nonneg_right hC_ge hfac_nn
          _ = C * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D := by ring
    · -- Small lattice `k ≤ ptasK0 q w ε`: exact exhaustive search (`2^k ≤ s₀`)!
      have hk_le : 2 ^ k ≤ s₀ := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)
      have h4_le : 4 ^ (q * (2 ^ k) ^ 2) ≤ 4 ^ (q * s₀ ^ 2) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left q (Nat.pow_le_pow_left hk_le 2))
      have h2k_pos : 1 ≤ (2 ^ k) ^ 2 := Nat.one_le_pow 2 _ (Nat.two_pow_pos k)
      have hC_ge : C_small + 1 ≤ C := by
        have := le_max_right (C_dp + 2) (C_small + 2); linarith
      refine ⟨?_, ?_, ?_⟩
      · unfold randomizedPTAS
        simp only [hk, ↓reduceDIte]
        rw [PMF.toOuterMeasure_pure_apply]
        have hmem : exactMinWeightDecode Ccode σ ∈ {e | Ccode.IsApproxSolution ε σ e} :=
          isApproxSolution_of_isMinWeight Ccode (le_of_lt hε) (exactMinWeightDecode_spec Ccode hσ)
        simp only [hmem, ↓reduceIte, ENNReal.toReal_one]
        norm_num
      · unfold ptasRandTime
        simp only [hk, ↓reduceDIte]
        have hnat : 4 ^ (q * (2 ^ k) ^ 2) * ((2 ^ k) ^ 2 + 1) ≤
            (4 ^ (q * s₀ ^ 2) * 2) * (2 ^ k) ^ 2 := by
          have h1 : (2 ^ k) ^ 2 + 1 ≤ 2 * (2 ^ k) ^ 2 := by omega
          calc 4 ^ (q * (2 ^ k) ^ 2) * ((2 ^ k) ^ 2 + 1)
              ≤ 4 ^ (q * s₀ ^ 2) * (2 * (2 ^ k) ^ 2) := Nat.mul_le_mul h4_le h1
            _ = (4 ^ (q * s₀ ^ 2) * 2) * (2 ^ k) ^ 2 := by ring
        have hR : ((4 ^ (q * (2 ^ k) ^ 2) * ((2 ^ k) ^ 2 + 1) : ℕ) : ℝ) ≤
            C_small * ((2 ^ k : ℕ) : ℝ) ^ 2 := by
          have h : ((4 ^ (q * (2 ^ k) ^ 2) * ((2 ^ k) ^ 2 + 1) : ℕ) : ℝ) ≤
              (((4 ^ (q * s₀ ^ 2) * 2) * (2 ^ k) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
          convert h using 1; dsimp only [C_small]; push_cast; ring
        have hC_small_le : C_small ≤ C := by linarith
        calc ((4 ^ (q * (2 ^ k) ^ 2) * ((2 ^ k) ^ 2 + 1) : ℕ) : ℝ)
            ≤ C_small * ((2 ^ k : ℕ) : ℝ) ^ 2 := hR
          _ ≤ C * ((2 ^ k : ℕ) : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hC_small_le (by positivity)
          _ ≤ C * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D :=
              le_mul_of_one_le_right (by positivity) hlogD_ge1
      · unfold ptasRandSpace
        simp only [hk, ↓reduceDIte]
        have hnat : 4 ^ (q * (2 ^ k) ^ 2) + (2 ^ k) ^ 2 ≤
            (4 ^ (q * s₀ ^ 2) * 2 + 1) * (2 ^ k) ^ 2 := by
          have h1 : 4 ^ (q * (2 ^ k) ^ 2) ≤ 4 ^ (q * s₀ ^ 2) * (2 ^ k) ^ 2 :=
            h4_le.trans (Nat.le_mul_of_pos_right _ (by omega))
          have h2 : 4 ^ (q * s₀ ^ 2) * (2 ^ k) ^ 2 ≤ (4 ^ (q * s₀ ^ 2) * 2) * (2 ^ k) ^ 2 := by
            have : 4 ^ (q * s₀ ^ 2) ≤ 4 ^ (q * s₀ ^ 2) * 2 := Nat.le_mul_of_pos_right _ (by decide)
            exact Nat.mul_le_mul_right _ this
          calc 4 ^ (q * (2 ^ k) ^ 2) + (2 ^ k) ^ 2
              ≤ (4 ^ (q * s₀ ^ 2) * 2) * (2 ^ k) ^ 2 + (2 ^ k) ^ 2 :=
                Nat.add_le_add_right (h1.trans h2) _
            _ = (4 ^ (q * s₀ ^ 2) * 2 + 1) * (2 ^ k) ^ 2 := by ring
        have hR : ((4 ^ (q * (2 ^ k) ^ 2) + (2 ^ k) ^ 2 : ℕ) : ℝ) ≤
            (C_small + 1) * ((2 ^ k : ℕ) : ℝ) ^ 2 := by
          have h : ((4 ^ (q * (2 ^ k) ^ 2) + (2 ^ k) ^ 2 : ℕ) : ℝ) ≤
              (((4 ^ (q * s₀ ^ 2) * 2 + 1) * (2 ^ k) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
          convert h using 1; dsimp only [C_small]; push_cast; ring
        calc ((4 ^ (q * (2 ^ k) ^ 2) + (2 ^ k) ^ 2 : ℕ) : ℝ)
            ≤ (C_small + 1) * ((2 ^ k : ℕ) : ℝ) ^ 2 := hR
          _ ≤ C * ((2 ^ k : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hC_ge (by positivity)
          _ ≤ C * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D :=
              le_mul_of_one_le_right (by positivity) hlogD_ge1

/-- **Theorem `thm:PTAS2DTTI` — Derandomized PTAS (`main.tex:160, 563`)**:
iterating over all `L²` shifts `(a, b, c, d)` and keeping the minimum-weight valid solution always
achieves `(1 + ε)`-approximation, with space `≤ C * L² * (log₂ L)^D` and time
`≤ C * L⁴ * (log₂ L)^D` (`D = O_{q,w}(1 + 1/ε)`). -/
theorem ptas_2d_tti_derandomized (q w : ℕ) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧
      (D : ℝ) ≤ (32 * (q : ℝ) * (4 * (((2 + 48 * q * w) * (4 * q) : ℕ) : ℝ) + 8 * (q : ℝ) + 4)) /
        ptasEffEps ε + 2 ∧
      ∀ (k : ℕ) (_hk1 : 1 ≤ k) {p₀ : ℕ} (Ccode : Code2DTTI (2 ^ k) q p₀)
        (σ : Syndrome (2 ^ k) p₀),
        Ccode.maxStabDeg ≤ w → Ccode.IsValidSyndrome σ →
        Ccode.IsApproxSolution ε σ (derandomizedPTAS q w k hq ε Ccode σ) ∧
        (ptasDetTime q w k hq ε : ℝ) ≤
          C * ((2 ^ k : ℕ) : ℝ) ^ 4 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D ∧
        (ptasDetSpace q w k hq ε : ℝ) ≤
          C * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D := by
  classical
  let ε' := ptasEffEps ε
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let s₀ := 2 ^ ptasK0 q w ε
  let c_m : ℝ := 4 * (q : ℝ) * (8 * (((2 + 48 * q * w) * (24 * q) : ℕ) : ℝ) + 4) + 1
  let c_r : ℝ := 4 * (q : ℝ) * (4 * (((2 + 48 * q * w) * (4 * q) : ℕ) : ℝ) + 8 * (q : ℝ) + 4)
  have hcb := ptasPortalSpec_complexity_bounds q w hq
  obtain ⟨C_dp, D, hC_dp_pos, hD_le, hdp_all⟩ := dp_theorem q s₀ c_m c_r ε' hcb.1 hcb.2.1 hε'_pos
  let C_small : ℝ := ((4 ^ (q * s₀ ^ 2) : ℕ) : ℝ) * 2
  let C : ℝ := max (C_dp + 3) (C_small + 3)
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C, D, hC_pos, ?_, ?_⟩
  · have h8 : 8 * (c_r / ε') + 2 =
        (32 * (q : ℝ) * (4 * (((2 + 48 * q * w) * (4 * q) : ℕ) : ℝ) + 8 * (q : ℝ) + 4)) /
          ε' + 2 := by dsimp only [c_r]; ring
    linarith
  · intro k hk1 p₀ Ccode σ hw hσ
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 ((2 ^ k : ℕ) : ℝ) := one_le_logb_two_pow hk1
    have hlogD_ge1 : (1 : ℝ) ≤ (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D := one_le_pow₀ hlog_ge1
    by_cases hk : ptasK0 q w ε < k
    · let P := ptasPortalSpec q w k hq ε hk
      let hL : P.L = 2 ^ k := ptasPortalSpec_L_eq q w k hq ε hk
      let hqP : P.q = q := ptasPortalSpec_q_eq q w k hq ε hk
      let CP : Code2DTTI P.L P.q p₀ := castCode2DTTI hL.symm hqP.symm Ccode
      let σP : Syndrome P.L p₀ := castSyndrome hL.symm σ
      have hparams := ptasPortalSpec_params_ok q w k hq hε hk
      have hcbk := hcb.2.2 hε hk
      have hC_ge : C_dp + 2 ≤ C := by
        have := le_max_left (C_dp + 3) (C_small + 3); linarith
      refine ⟨?_, ?_, ?_⟩
      · -- Deterministic correctness: since probability `≥ 1/4 > 0`, a good shift exists!
        have hprobP := ptasDecodeAtShift_good_prob P CP hε'_pos
          ((castCode2DTTI_isValidSyndrome hL.symm hqP.symm Ccode σ).mpr hσ)
          (by dsimp only [CP]; rw [castCode2DTTI_maxStabDeg]; exact hw)
          hparams.2.2.2.1 hparams.2.2.2.2.1 hparams.2.2.2.2.2.1
          hparams.2.2.2.2.2.2.1 hparams.2.2.2.2.2.2.2
        dsimp only at hprobP
        have : Nonempty (Shift P.toGridSpec) :=
          ⟨⟨⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩, ⟨0, P.s₀_pos⟩, ⟨0, P.s₀_pos⟩⟩⟩
        rw [toOuterMeasure_uniformOfFintype_toReal] at hprobP
        let good : Set (Shift P.toGridSpec) :=
          {sh | ∃ e : PauliError P.L P.q,
            ptasDecodeAtShift P CP sh σP = some e ∧ CP.IsApproxSolution ε' σP e}
        have hpos_card : 0 < (Finset.univ.filter (· ∈ good)).card := by
          by_contra h0
          simp only [not_lt, Nat.le_zero] at h0
          change (1 / 4 : ℝ) ≤ ((Finset.univ.filter (· ∈ good)).card : ℝ) / _ at hprobP
          rw [h0, Nat.cast_zero, zero_div] at hprobP
          linarith
        obtain ⟨shStar, hshStar⟩ := Finset.card_pos.mp hpos_card
        obtain ⟨eStar, hdecStar, happroxStar⟩ := (Finset.mem_filter.mp hshStar).2
        let eStarK : PauliError (2 ^ k) q := castPauliError hL hqP eStar
        have happroxStarK : Ccode.IsApproxSolution ε' σ eStarK := by
          have h1 := (castCode2DTTI_isApproxSolution hL.symm hqP.symm Ccode ε' σ eStarK).mp
          rw [castPauliError_symm_self] at h1
          exact h1 happroxStar
        let cands : Finset (PauliError (2 ^ k) q) :=
          (Finset.univ.image fun sh : Shift P.toGridSpec ↦
            castPauliError hL hqP ((ptasDecodeAtShift P CP sh σP).getD 0)).filter
            fun e ↦ Ccode.syndrome e = σ
        have heStar_mem : eStarK ∈ cands := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨shStar, Finset.mem_univ _, ?_⟩,
            happroxStarK.1⟩
          rw [hdecStar]; rfl
        have hne : cands.Nonempty := ⟨eStarK, heStar_mem⟩
        have hdef : derandomizedPTAS q w k hq ε Ccode σ =
            (cands.exists_min_image errorWeight hne).choose := by
          unfold derandomizedPTAS
          simp only [hk, ↓reduceDIte]
          change (if hne' : cands.Nonempty then (cands.exists_min_image errorWeight hne').choose
            else 0) = _
          rw [dite_eq_left_of_eq_true (eq_true hne)]
        rw [hdef]
        have hsp := (cands.exists_min_image errorWeight hne).choose_spec
        refine ⟨(Finset.mem_filter.mp hsp.1).2, fun e₀ he₀ ↦ ?_⟩
        have hle_star : (errorWeight (cands.exists_min_image errorWeight hne).choose : ℝ) ≤
            (errorWeight eStarK : ℝ) := by exact_mod_cast hsp.2 eStarK heStar_mem
        have hle_eps' := happroxStarK.2 e₀ he₀
        have hnn : (0 : ℝ) ≤ (errorWeight e₀ : ℝ) := Nat.cast_nonneg _
        exact hle_star.trans (hle_eps'.trans (mul_le_mul_of_nonneg_right (by linarith) hnn))
      · -- Derandomized time: `∑_{sh} ((2^k)^2 + dpTimeSteps P sh) ≤ C * L^4 * (log L)^D`.
        unfold ptasDetTime
        simp only [hk, ↓reduceDIte]
        have hper : ∀ sh : Shift P.toGridSpec,
            (((2 ^ k) ^ 2 + dpTimeSteps P sh : ℕ) : ℝ) ≤
              (C_dp + 1) * (((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D) := by
          intro sh
          have hdp := (hdp_all P CP sh σP rfl rfl hcbk.1 hcbk.2).2.1
          rw [hL] at hdp
          have hL2_le : (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
              ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D :=
            le_mul_of_one_le_right (by positivity) hlogD_ge1
          rw [Nat.cast_add, Nat.cast_pow]; linarith
        have hcardS : (Fintype.card (Shift P.toGridSpec) : ℝ) = ((2 ^ k : ℕ) : ℝ) ^ 2 := by
          have h := Shift.card_shift P.toGridSpec
          rw [hL] at h
          exact_mod_cast h
        rw [Nat.cast_sum]
        calc (∑ sh : Shift P.toGridSpec, (((2 ^ k) ^ 2 + dpTimeSteps P sh : ℕ) : ℝ))
            ≤ ∑ _sh : Shift P.toGridSpec,
                (C_dp + 1) * (((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D) :=
              Finset.sum_le_sum fun sh _ ↦ hper sh
          _ = (Fintype.card (Shift P.toGridSpec) : ℝ) *
                ((C_dp + 1) * (((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = (C_dp + 1) * (((2 ^ k : ℕ) : ℝ) ^ 4 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D) := by
              rw [hcardS]; ring
          _ ≤ C * (((2 ^ k : ℕ) : ℝ) ^ 4 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = C * ((2 ^ k : ℕ) : ℝ) ^ 4 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D := by ring
      · -- Derandomized space: `2 * (2^k)^2 + sup dpSpaceCells P sh ≤ C * L^2 * (log L)^D`.
        unfold ptasDetSpace
        simp only [hk, ↓reduceDIte]
        have hsup : ((Finset.univ.sup fun sh : Shift P.toGridSpec ↦ dpSpaceCells P sh : ℕ) : ℝ) ≤
            C_dp * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D := by
          have : Nonempty (Shift P.toGridSpec) :=
            ⟨⟨⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩, ⟨0, P.s₀_pos⟩, ⟨0, P.s₀_pos⟩⟩⟩
          obtain ⟨sh₀, _, hsh₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
            (fun sh : Shift P.toGridSpec ↦ dpSpaceCells P sh)
          rw [hsh₀]
          have hdp := (hdp_all P CP sh₀ σP rfl rfl hcbk.1 hcbk.2).2.2
          rwa [hL] at hdp
        have hL2_le : (((2 ^ k : ℕ) : ℝ) ^ 2) ≤
            ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D :=
          le_mul_of_one_le_right (by positivity) hlogD_ge1
        have hcast : ((2 * (2 ^ k) ^ 2 +
            Finset.univ.sup fun sh : Shift P.toGridSpec ↦ dpSpaceCells P sh : ℕ) : ℝ) =
            2 * ((2 ^ k : ℕ) : ℝ) ^ 2 +
              ((Finset.univ.sup fun sh : Shift P.toGridSpec ↦ dpSpaceCells P sh : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
        rw [hcast]
        calc 2 * ((2 ^ k : ℕ) : ℝ) ^ 2 +
              ((Finset.univ.sup fun sh : Shift P.toGridSpec ↦ dpSpaceCells P sh : ℕ) : ℝ)
            ≤ (C_dp + 2) * (((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D) := by
              linarith
          _ ≤ C * (((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D) :=
              mul_le_mul_of_nonneg_right hC_ge (by positivity)
          _ = C * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D := by ring
    · -- Small lattice `k ≤ ptasK0 q w ε`: exact exhaustive search!
      have hk_le : 2 ^ k ≤ s₀ := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)
      have h4_le : 4 ^ (q * (2 ^ k) ^ 2) ≤ 4 ^ (q * s₀ ^ 2) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left q (Nat.pow_le_pow_left hk_le 2))
      have h2k_pos : 1 ≤ (2 ^ k) ^ 2 := Nat.one_le_pow 2 _ (Nat.two_pow_pos k)
      have hC_ge : C_small + 2 ≤ C := by
        have := le_max_right (C_dp + 3) (C_small + 3); linarith
      refine ⟨?_, ?_, ?_⟩
      · unfold derandomizedPTAS
        simp only [hk, ↓reduceDIte]
        exact isApproxSolution_of_isMinWeight Ccode (le_of_lt hε)
          (exactMinWeightDecode_spec Ccode hσ)
      · unfold ptasDetTime
        simp only [hk, ↓reduceDIte]
        have hnat : 4 ^ (q * (2 ^ k) ^ 2) * ((2 ^ k) ^ 2 + 1) ≤
            (4 ^ (q * s₀ ^ 2) * 2) * (2 ^ k) ^ 4 := by
          have h1 : (2 ^ k) ^ 2 + 1 ≤ 2 * (2 ^ k) ^ 2 := by omega
          have h2 : (2 ^ k) ^ 2 ≤ (2 ^ k) ^ 4 := by
            have : (2 ^ k) ^ 4 = (2 ^ k) ^ 2 * (2 ^ k) ^ 2 := by ring
            rw [this]; exact Nat.le_mul_of_pos_right _ (by omega)
          calc 4 ^ (q * (2 ^ k) ^ 2) * ((2 ^ k) ^ 2 + 1)
              ≤ 4 ^ (q * s₀ ^ 2) * (2 * (2 ^ k) ^ 2) := Nat.mul_le_mul h4_le h1
            _ ≤ 4 ^ (q * s₀ ^ 2) * (2 * (2 ^ k) ^ 4) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 h2)
            _ = (4 ^ (q * s₀ ^ 2) * 2) * (2 ^ k) ^ 4 := by ring
        have hR : ((4 ^ (q * (2 ^ k) ^ 2) * ((2 ^ k) ^ 2 + 1) : ℕ) : ℝ) ≤
            C_small * ((2 ^ k : ℕ) : ℝ) ^ 4 := by
          have h : ((4 ^ (q * (2 ^ k) ^ 2) * ((2 ^ k) ^ 2 + 1) : ℕ) : ℝ) ≤
              (((4 ^ (q * s₀ ^ 2) * 2) * (2 ^ k) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hnat
          convert h using 1; dsimp only [C_small]; push_cast; ring
        calc ((4 ^ (q * (2 ^ k) ^ 2) * ((2 ^ k) ^ 2 + 1) : ℕ) : ℝ)
            ≤ C_small * ((2 ^ k : ℕ) : ℝ) ^ 4 := hR
          _ ≤ C * ((2 ^ k : ℕ) : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ C * ((2 ^ k : ℕ) : ℝ) ^ 4 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D :=
              le_mul_of_one_le_right (by positivity) hlogD_ge1
      · unfold ptasDetSpace
        simp only [hk, ↓reduceDIte]
        have hnat : 4 ^ (q * (2 ^ k) ^ 2) + 2 * (2 ^ k) ^ 2 ≤
            (4 ^ (q * s₀ ^ 2) * 2 + 2) * (2 ^ k) ^ 2 := by
          have h1 : 4 ^ (q * (2 ^ k) ^ 2) ≤ 4 ^ (q * s₀ ^ 2) * (2 ^ k) ^ 2 :=
            h4_le.trans (Nat.le_mul_of_pos_right _ (by omega))
          have h2 : 4 ^ (q * s₀ ^ 2) * (2 ^ k) ^ 2 ≤ (4 ^ (q * s₀ ^ 2) * 2) * (2 ^ k) ^ 2 := by
            have : 4 ^ (q * s₀ ^ 2) ≤ 4 ^ (q * s₀ ^ 2) * 2 := Nat.le_mul_of_pos_right _ (by decide)
            exact Nat.mul_le_mul_right _ this
          calc 4 ^ (q * (2 ^ k) ^ 2) + 2 * (2 ^ k) ^ 2
              ≤ (4 ^ (q * s₀ ^ 2) * 2) * (2 ^ k) ^ 2 + 2 * (2 ^ k) ^ 2 :=
                Nat.add_le_add_right (h1.trans h2) _
            _ = (4 ^ (q * s₀ ^ 2) * 2 + 2) * (2 ^ k) ^ 2 := by ring
        have hR : ((4 ^ (q * (2 ^ k) ^ 2) + 2 * (2 ^ k) ^ 2 : ℕ) : ℝ) ≤
            (C_small + 2) * ((2 ^ k : ℕ) : ℝ) ^ 2 := by
          have h : ((4 ^ (q * (2 ^ k) ^ 2) + 2 * (2 ^ k) ^ 2 : ℕ) : ℝ) ≤
              (((4 ^ (q * s₀ ^ 2) * 2 + 2) * (2 ^ k) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
          convert h using 1; dsimp only [C_small]; push_cast; ring
        calc ((4 ^ (q * (2 ^ k) ^ 2) + 2 * (2 ^ k) ^ 2 : ℕ) : ℝ)
            ≤ (C_small + 2) * ((2 ^ k : ℕ) : ℝ) ^ 2 := hR
          _ ≤ C * ((2 ^ k : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hC_ge (by positivity)
          _ ≤ C * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D :=
              le_mul_of_one_le_right (by positivity) hlogD_ge1

/-- **Theorem `thm:PTAS2DTTI` (`main.tex:158-161`)**:
unified statement of both the randomized (`L² (log L)^{O(1/ε)}` time and space, success probability
`≥ 1/4`) and derandomized (`L² (log L)^{O(1/ε)}` space, `L⁴ (log L)^{O(1/ε)}` time, always
succeeding) PTAS for minimum-weight decoding of arbitrary 2D TTI codes. -/
theorem ptas_2d_tti_main (q w : ℕ) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧
      (D : ℝ) ≤ (32 * (q : ℝ) * (4 * (((2 + 48 * q * w) * (4 * q) : ℕ) : ℝ) + 8 * (q : ℝ) + 4)) /
        ptasEffEps ε + 2 ∧
      ∀ (k : ℕ) (_hk1 : 1 ≤ k) {p₀ : ℕ} (Ccode : Code2DTTI (2 ^ k) q p₀)
        (σ : Syndrome (2 ^ k) p₀),
        Ccode.maxStabDeg ≤ w → Ccode.IsValidSyndrome σ →
        ((1 / 4 : ℝ) ≤
          ((randomizedPTAS q w k hq ε Ccode σ).toOuterMeasure
            {e | Ccode.IsApproxSolution ε σ e}).toReal ∧
         (ptasRandTime q w k hq ε : ℝ) ≤
           C * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D ∧
         (ptasRandSpace q w k hq ε : ℝ) ≤
           C * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D) ∧
        (Ccode.IsApproxSolution ε σ (derandomizedPTAS q w k hq ε Ccode σ) ∧
         (ptasDetTime q w k hq ε : ℝ) ≤
           C * ((2 ^ k : ℕ) : ℝ) ^ 4 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D ∧
         (ptasDetSpace q w k hq ε : ℝ) ≤
           C * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D) := by
  obtain ⟨C₁, D₁, hC₁, hD₁, hrand⟩ := ptas_2d_tti_randomized q w hq hε
  obtain ⟨C₂, D₂, hC₂, hD₂, hdet⟩ := ptas_2d_tti_derandomized q w hq hε
  let C : ℝ := max C₁ C₂
  let D : ℕ := max D₁ D₂
  refine ⟨C, D, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_, ?_⟩
  · have hD : (D : ℝ) = max (D₁ : ℝ) (D₂ : ℝ) := by exact_mod_cast rfl
    rw [hD]; exact max_le hD₁ hD₂
  · intro k hk1 p₀ Ccode σ hw hσ
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 ((2 ^ k : ℕ) : ℝ) := one_le_logb_two_pow hk1
    obtain ⟨hpr, hrt, hrs⟩ := hrand k hk1 Ccode σ hw hσ
    obtain ⟨hdt_ok, hdt, hds⟩ := hdet k hk1 Ccode σ hw hσ
    have h1 : C₁ ≤ C := le_max_left _ _
    have h2 : C₂ ≤ C := le_max_right _ _
    have hp1 : (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D₁ ≤ (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D :=
      pow_le_pow_right₀ hlog_ge1 (le_max_left _ _)
    have hp2 : (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D₂ ≤ (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D :=
      pow_le_pow_right₀ hlog_ge1 (le_max_right _ _)
    refine ⟨⟨hpr, ?_, ?_⟩, ⟨hdt_ok, ?_, ?_⟩⟩
    · calc (ptasRandTime q w k hq ε : ℝ)
          ≤ C₁ * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D₁ := hrt
        _ ≤ C * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D := by gcongr
    · calc (ptasRandSpace q w k hq ε : ℝ)
          ≤ C₁ * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D₁ := hrs
        _ ≤ C * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D := by gcongr
    · calc (ptasDetTime q w k hq ε : ℝ)
          ≤ C₂ * ((2 ^ k : ℕ) : ℝ) ^ 4 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D₂ := hdt
        _ ≤ C * ((2 ^ k : ℕ) : ℝ) ^ 4 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D := by gcongr
    · calc (ptasDetSpace q w k hq ε : ℝ)
          ≤ C₂ * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D₂ := hds
        _ ≤ C * ((2 ^ k : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ k : ℕ) : ℝ)) ^ D := by gcongr

/-! ### 5. Discussion Corollary: Approaching the Optimal Half-Distance Bound (`main.tex:680`) -/

/-- **Half-distance error correction via approximate minimum-weight decoding (`main.tex:680`)**:
if `e` has weight `(2 + ε) * |e| < d` (where `d = C.stabCode.minDist`) and `eRec` is any
`(1 + ε)`-approximate minimum-weight recovery for `C.syndrome e`, then `e + eRec` is a stabilizer
element up to phase (lies in `C.stabCode.centralizer` and is not a nontrivial logical operator,
i.e. `(e + eRec) ∈ C.stabCode.symplecticSubspace`). -/
theorem approx_decoder_corrects_below_half_distance {L q p₀ : ℕ} [NeZero L]
    (C : Code2DTTI L q p₀) {ε : ℝ} {e eRec : PauliError L q}
    (hwt : (2 + ε) * (errorWeight e : ℝ) < (C.stabCode.minDist : ℝ))
    (happrox : C.IsApproxSolution ε (C.syndrome e) eRec) :
    PauliOp.ofLocalFactors 0 (e + eRec) ∈ C.stabCode.centralizer ∧
    ¬ C.stabCode.IsNontrivialLogical (PauliOp.ofLocalFactors 0 (e + eRec)) ∧
    e + eRec ∈ C.stabCode.symplecticSubspace := by
  have hsyn0 : C.syndrome (e + eRec) = 0 := by
    rw [C.syndrome_add, happrox.1, syndrome_add_self]
  have hcent : PauliOp.ofLocalFactors 0 (e + eRec) ∈ C.stabCode.centralizer :=
    (C.syndrome_eq_zero_iff_mem_centralizer (e + eRec)).mp hsyn0
  have hwt_sum : (errorWeight (e + eRec) : ℝ) < (C.stabCode.minDist : ℝ) := by
    have htri : (errorWeight (e + eRec) : ℝ) ≤ (errorWeight e : ℝ) + (errorWeight eRec : ℝ) := by
      exact_mod_cast errorWeight_add_le e eRec
    have hrec : (errorWeight eRec : ℝ) ≤ (1 + ε) * (errorWeight e : ℝ) := happrox.2 e rfl
    linarith
  have hwt_lt : (PauliOp.ofLocalFactors 0 (e + eRec)).weight < C.stabCode.minDist := by
    rw [← (errorWeight_eq_pauliOp_weight (e + eRec)).1]
    exact_mod_cast hwt_sum
  have hnot_log : ¬ C.stabCode.IsNontrivialLogical (PauliOp.ofLocalFactors 0 (e + eRec)) := by
    intro hlog
    have hge := C.stabCode.minDist_le_weight hlog
    omega
  have hmem_symp : e + eRec ∈ C.stabCode.symplecticSubspace := by
    by_contra hnot
    apply hnot_log
    rw [C.stabCode.isNontrivialLogical_def, PauliOp.symplecticVec_ofLocalFactors]
    exact ⟨hcent, hnot⟩
  exact ⟨hcent, hnot_log, hmem_symp⟩

/-- **Discussion Corollary (`main.tex:680`) in `(1 - δ) d / 2` form**:
for any `0 < δ < 1`, setting `ε := 2 * δ / (1 - δ) > 0`, the derandomized PTAS corrects every
error `e` of weight `< (1 - δ) * d / 2` up to a stabilizer element, running in polynomial time
`L⁴ (log L)^{O(1/δ)}`. -/
theorem approx_decoder_corrects_up_to_one_minus_eps_half_dist
    (q w : ℕ) (hq : 1 ≤ q) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let ε : ℝ := 2 * δ / (1 - δ)
    0 < ε ∧
    ∀ (k : ℕ) (_hk1 : 1 ≤ k) {p₀ : ℕ} (Ccode : Code2DTTI (2 ^ k) q p₀)
      (e : PauliError (2 ^ k) q),
      Ccode.maxStabDeg ≤ w →
      (errorWeight e : ℝ) < (1 - δ) * (Ccode.stabCode.minDist : ℝ) / 2 →
      e + derandomizedPTAS q w k hq ε Ccode (Ccode.syndrome e) ∈
        Ccode.stabCode.symplecticSubspace := by
  intro ε
  have h1m : 0 < 1 - δ := by linarith
  have hε : 0 < ε := by positivity
  refine ⟨hε, fun k hk1 p₀ Ccode e hw hwt ↦ ?_⟩
  obtain ⟨_, _, _, _, hdet⟩ := ptas_2d_tti_derandomized q w hq hε
  have happrox := (hdet k hk1 Ccode (Ccode.syndrome e) hw ⟨e, rfl⟩).1
  have h2pe : (2 + ε) * (errorWeight e : ℝ) < (Ccode.stabCode.minDist : ℝ) := by
    have hcoeff : 2 + ε = 2 / (1 - δ) := by dsimp only [ε]; field_simp; ring
    rw [hcoeff]
    have hmul := mul_lt_mul_of_pos_left hwt (show (0 : ℝ) < 2 / (1 - δ) by positivity)
    have hrhs : (2 / (1 - δ)) * ((1 - δ) * (Ccode.stabCode.minDist : ℝ) / 2) =
        (Ccode.stabCode.minDist : ℝ) := by field_simp
    rwa [hrhs] at hmul
  exact (approx_decoder_corrects_below_half_distance Ccode h2pe happrox).2.2

/-! ### 6. Joint Non-Vacuity Witness on the Concrete 2D Toric Code (`L = 16`) -/

/-- **Joint Non-Vacuity Witness**: instantiates `ptas_2d_tti_main` on the concrete 2D toric code
`toricCode2DTTI 16` (`k = 4`, `q = 2`, `p₀ = 2`, `w = 4`, `ε = 1/2`) with the nontrivial weight-1
error `singleXError (0, 0) 0` whose syndrome `σ` is nonzero, confirming that the derandomized
recovery is nonzero and `(1 + 1/2)`-approximate, and that the randomized PTAS succeeds with
probability `≥ 1/4` within the stated `L² (log L)^D` / `L⁴ (log L)^D` complexity bounds. -/
theorem toricCode_ptas_nonvacuous :
    let hL : 2 ≤ 2 ^ 4 := by decide
    let Ccode := toricCode2DTTI (2 ^ 4) hL
    let e₀ : PauliError (2 ^ 4) 2 := singleXError (0, 0) 0
    let σ := Ccode.syndrome e₀
    σ ≠ 0 ∧
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧
      (1 / 4 : ℝ) ≤
        ((randomizedPTAS 2 4 4 (by decide) (1 / 2) Ccode σ).toOuterMeasure
          {e | Ccode.IsApproxSolution (1 / 2) σ e}).toReal ∧
      derandomizedPTAS 2 4 4 (by decide) (1 / 2) Ccode σ ≠ 0 ∧
      Ccode.IsApproxSolution (1 / 2) σ (derandomizedPTAS 2 4 4 (by decide) (1 / 2) Ccode σ) ∧
      (ptasRandTime 2 4 4 (by decide) (1 / 2) : ℝ) ≤
        C * ((2 ^ 4 : ℕ) : ℝ) ^ 2 * (Real.logb 2 ((2 ^ 4 : ℕ) : ℝ)) ^ D ∧
      (ptasDetTime 2 4 4 (by decide) (1 / 2) : ℝ) ≤
        C * ((2 ^ 4 : ℕ) : ℝ) ^ 4 * (Real.logb 2 ((2 ^ 4 : ℕ) : ℝ)) ^ D := by
  intro hL Ccode e₀ σ
  have hσ_nz : σ ≠ 0 := by
    intro h0
    have hval : Ccode.syndrome e₀ ((0, 0), 0) = 0 := congrFun h0 ((0, 0), 0)
    have hcalc : Ccode.syndrome e₀ ((0, 0), 0) = 1 := by
      change (toricCode2DTTI (2 ^ 4) hL).syndrome (singleXError (0, 0) 0) ((0, 0), 0) = 1
      rw [toricCode2DTTI_syndrome_zero]
      have h1 : (((0, 1), (0 : Fin 2)) : Qubit (2 ^ 4) 2) ≠ ((0, 0), 0) := by decide
      simp [h1]
    rw [hcalc] at hval
    exact one_ne_zero hval
  obtain ⟨C, D, hCpos, _, hall⟩ :=
    ptas_2d_tti_main 2 4 (by decide) (show (0 : ℝ) < 1 / 2 by norm_num)
  have hw4 : Ccode.maxStabDeg ≤ 4 := le_of_eq (toricCode2DTTI_maxStabDeg hL)
  obtain ⟨⟨hpr, hrt, _⟩, ⟨hdet_ok, hdt, _⟩⟩ := hall 4 (by decide) Ccode σ hw4 ⟨e₀, rfl⟩
  have hdet_nz : derandomizedPTAS 2 4 4 (by decide) (1 / 2) Ccode σ ≠ 0 := by
    intro h0
    have hsyn := hdet_ok.1
    rw [h0, Ccode.syndrome_zero] at hsyn
    exact hσ_nz hsyn.symm
  exact ⟨hσ_nz, C, D, hCpos, hpr, hdet_nz, hdet_ok, hrt, hdt⟩

end Papers.arxiv_2606_18145
