module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffroy Couteau, Nikolas Melissaris,
   Tamara Paris, "Interactive Proofs of Proximity for Model Evaluation", arXiv:2609.32007,
   https://arxiv.org/abs/2609.32007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32007.MismatchLowerBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disagreement-Sensitivity Query Lower Bound & Tight Landscape (`arXiv:2609.32007`, Appendix B.3)

This module completes Appendix B.3 (`optimality_disagreement.tex:211-360`) under standard Lean
axioms, proving Theorem B.5 and Corollary B.6.

## Main results

* `mismatch_disagreement_query_lb`: Theorem B.5 (`Ω(ρ / η_0²)` verifier query lower bound even
  against unbounded samples, communication, rounds, and prover power).
* `mismatch_query_landscape`: Corollary B.6 (complete tight verifier query-complexity landscape
  `Θ(1 / g + ρ / η_0²)` across all pure-corruption regimes, pairing upper and lower bounds).
-/

public section

namespace Papers.arxiv_2609_32007

open Finset PaperLib PaperLib.Probability
open scoped ENNReal

private lemma disagreement_pullback_query_lb {n K kτ rY d qV : ℕ} {ρ γ σ ε_c ε_f η0 : ℝ}
    (hρ0 : 0 < ρ) (hρ_hi : ρ < 1 / 32) (hη0_pos : 0 < η0)
    (hn_r : (0 : ℝ) < (n : ℝ)) (hkτ_lo : (3 / 8 : ℝ) * (n : ℝ) ≤ (kτ : ℝ)) (hkτ_le : kτ ≤ n)
    (hrY_lb : (7 / 8 : ℝ) * ρ * (n : ℝ) ≤ (rY : ℝ))
    (hrY_ub : (rY : ℝ) ≤ ρ * (n : ℝ))
    (hd_pos : 0 < d) (hd_ub : (d : ℝ) ≤ (9 / 4 : ℝ) * η0 * (n : ℝ))
    (hrN_ub : ((rY + d : ℕ) : ℝ) ≤ (11 / 64 : ℝ) * (n : ℝ))
    (hrY_le : rY ≤ kτ) (hrN_le : rY + d ≤ kτ) (hqbig : (qV : ℝ) < (rY : ℝ) / 2)
    (s0 sK : ScoreGrid K) (D : PMF (Fin n)) (w : Fin n → ScoreGrid K)
    (P : OracleProtocol (Fin n) (ScoreGrid K) (Fin n) (ScoreGrid K) (Fin n))
    (hipp : IsMismatchBBIPP (Fin n) K ρ γ σ ε_c ε_f P)
    (hV : ∀ fV : Fin n → ScoreGrid K, P.VerifierQueriesAtMost fV qV)
    (hw_yes : |scoreMean D w - σ| ≤ ε_c)
    (hyes_mis : ∀ z ∈ sliceFinset kτ rY, HasBoundedMismatch D w
      (fun i : Fin n ↦ if h : i.1 < kτ then (if z ⟨i.1, h⟩ then s0 else sK)
        else if i.1 = n - 2 then sK else s0) ρ γ)
    (hno_inst : ∀ z ∈ sliceFinset kτ (rY + d), ∃ fPN : Fin n → ScoreGrid K,
      HasBoundedMismatch D fPN
        (fun i : Fin n ↦ if h : i.1 < kτ then (if z ⟨i.1, h⟩ then s0 else sK)
          else if i.1 = n - 2 then sK else s0) ρ γ ∧
        ε_f < |scoreMean D fPN - σ|) :
    ρ / (1008 * η0 ^ 2) ≤ (qV : ℝ) := by
  let rN : ℕ := rY + d
  let mkFV (z : Fin kτ → Bool) : Fin n → ScoreGrid K := fun i ↦
    if h : i.1 < kτ then (if z ⟨i.1, h⟩ then s0 else sK)
    else if i.1 = n - 2 then sK else s0
  have hkl_step : ∀ t s : ℕ, t < qV → s ≤ t →
      0 < rY - s ∧ rY - s < kτ - t ∧ 0 < rN - s ∧ rN - s < kτ - t ∧
        binaryKL (((rY - s : ℕ) : ℝ) / ((kτ - t : ℕ) : ℝ))
          (((rN - s : ℕ) : ℝ) / ((kτ - t : ℕ) : ℝ)) ≤ 224 * η0 ^ 2 / ρ := by
    intro t s htq hst
    have ht_lt : (t : ℝ) < (rY : ℝ) / 2 := lt_of_lt_of_le (Nat.cast_lt.mpr htq) hqbig.le
    have hs_le : (s : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hst
    have hρn_lt : ρ * (n : ℝ) < (1 / 32 : ℝ) * (n : ℝ) :=
      mul_lt_mul_of_pos_right hρ_hi hn_r
    have ht_hi : (t : ℝ) < (1 / 64 : ℝ) * (n : ℝ) := by linarith
    have hs_lt_rY : s < rY := by exact_mod_cast (show (s : ℝ) < (rY : ℝ) by linarith)
    have ht_le_kτ : t ≤ kτ := by exact_mod_cast (show (t : ℝ) ≤ (kτ : ℝ) by linarith)
    have hrN_sub_lt : rN - s < kτ - t := by
      have : (rN : ℝ) + (t : ℝ) < (kτ : ℝ) + (s : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) s]
      have hnat : rN + t < kτ + s := by exact_mod_cast this
      omega
    refine ⟨by omega, by omega, by omega, hrN_sub_lt, ?_⟩
    set m' : ℝ := ((kτ - t : ℕ) : ℝ)
    have hm'_eq : m' = (kτ : ℝ) - (t : ℝ) := Nat.cast_sub ht_le_kτ
    have hm'_lb : (11 / 32 : ℝ) * (n : ℝ) ≤ m' := by linarith
    have hm'_ub : m' ≤ (n : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) t, (Nat.cast_le.mpr hkτ_le : (kτ : ℝ) ≤ (n : ℝ))]
    have hm'_pos : 0 < m' := by linarith
    set u : ℝ := ((rY - s : ℕ) : ℝ) / m'
    set v : ℝ := ((rN - s : ℕ) : ℝ) / m'
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 := (div_le_one hm'_pos).mpr (Nat.cast_le.mpr (by omega))
    have hv_lb : (7 / 16 : ℝ) * ρ ≤ v := by
      rw [le_div_iff₀ hm'_pos]
      have : ((rN - s : ℕ) : ℝ) = (rN : ℝ) - (s : ℝ) := Nat.cast_sub (by omega)
      have : (rY : ℝ) ≤ (rN : ℝ) := Nat.cast_le.mpr (Nat.le_add_right _ _)
      have hm1 := mul_le_mul_of_nonneg_left hm'_ub (show 0 ≤ (7 / 16 : ℝ) * ρ by positivity)
      linarith
    have hv_ub : v ≤ 1 / 2 := by
      rw [div_le_iff₀ hm'_pos]
      have : ((rN - s : ℕ) : ℝ) = (rN : ℝ) - (s : ℝ) := Nat.cast_sub (by omega)
      linarith [Nat.cast_nonneg (α := ℝ) s]
    have hv_prod : (7 / 32 : ℝ) * ρ ≤ v * (1 - v) := by
      have hm2 := mul_le_mul hv_lb (show (1 / 2 : ℝ) ≤ 1 - v by linarith)
        (by norm_num) (by linarith)
      linarith
    have hvu : |u - v| ≤ 7 * η0 := by
      have : u - v = -((d : ℝ) / m') := by
        dsimp only [u, v]
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ← sub_div]
        dsimp only [rN]; push_cast; ring
      rw [this, abs_neg, abs_of_pos (by positivity), div_le_iff₀ hm'_pos]
      have hm3 := mul_le_mul_of_nonneg_left hm'_lb (show 0 ≤ 7 * η0 by positivity)
      linarith
    calc binaryKL u v ≤ (u - v) ^ 2 / (v * (1 - v)) :=
          binaryKL_le_sq_div hu0 hu1 (by linarith) (by linarith)
      _ ≤ (7 * η0) ^ 2 / ((7 / 32 : ℝ) * ρ) := by
          rw [← sq_abs]
          exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hvu 2)
            (by positivity) hv_prod
      _ = 224 * η0 ^ 2 / ρ :=
          (div_eq_div_iff (by positivity) hρ0.ne').mpr (by ring)
  let Cw := P.honestStrategy w D
  obtain ⟨ν, hdepth, hsim⟩ := P.exists_verifier_queryTree (fun _ ↦ true) (fun _ ↦ s0)
    D Cw qV (fun fV _ ↦ hV fV)
  let locate : Fin n → Option (Fin kτ) := fun i ↦ if h : i.1 < kτ then some ⟨i.1, h⟩ else none
  let decode : Fin n → Bool → ScoreGrid K := fun _ b ↦ if b then s0 else sK
  let fixed : Fin n → ScoreGrid K := fun i ↦ if i.1 = n - 2 then sK else s0
  let pullT := queryTree_pullback (γ := Bool) locate decode fixed
  have hpull_ev : ∀ T z, (pullT T).eval z = T.eval (mkFV z) := fun T z ↦
    queryTree_pullback_eval locate decode fixed mkFV
      (fun _ i h ↦ by
        have hnl : ¬(i.1 < kτ) := fun hl ↦ by simp [locate, hl] at h
        simp [mkFV, fixed, hnl])
      (fun _ i j h ↦ by
        have hl : i.1 < kτ := by by_contra hnl; simp [locate, hnl] at h
        simp only [locate, hl, ↓reduceDIte, Option.some.injEq] at h
        subst h; simp [mkFV, decode, hl]) T z
  let μY := uniformSlicePMF kτ rY hrY_le
  let μN := uniformSlicePMF kτ rN hrN_le
  have hsimZ : ∀ z : Fin kτ → Bool,
      P.runAgainst (mkFV z) D Cw = (ν.map pullT).map (fun T ↦ T.eval z) := fun z ↦ by
    rw [hsim (mkFV z) (fun _ h ↦ by cases h), PMF.map_comp]
    congr 1; funext T; exact (hpull_ev T z).symm
  have haccY : 2 / 3 ≤
      (((ν.map pullT).bind fun T ↦ μY.map T.eval).toOuterMeasure {true}).toReal := by
    rw [← mix_acceptProb_eq_queryTree μY (ν.map pullT) _ hsimZ]
    calc (2 / 3 : ℝ) = ∑ z, (μY z).toReal * (2 / 3) := by
          rw [← sum_mul, pmf_sum_toReal, one_mul]
      _ ≤ _ := sum_le_sum fun z _ ↦ by
          by_cases hz : z ∈ μY.support
          · change z ∈ (Cslib.Probability.PMF.uniformOfFinset (sliceFinset kτ rY) _).support at hz
            rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hz
            have hy := hipp.2.2.2.1 ⟨D, w, mkFV z, hyes_mis z hz⟩
              (by dsimp only; rwa [mismatchDist_mk])
            rw [P.honestAcceptProb_eq_true_toReal] at hy
            exact mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
          · rw [PMF.mem_support_iff, not_not] at hz; simp [hz]
  have haccN : (((ν.map pullT).bind fun T ↦ μN.map T.eval).toOuterMeasure {true}).toReal ≤
      1 / 3 := by
    rw [← mix_acceptProb_eq_queryTree μN (ν.map pullT) _ hsimZ]
    calc _ ≤ ∑ z, (μN z).toReal * (1 / 3) := sum_le_sum fun z _ ↦ by
          by_cases hz : z ∈ μN.support
          · change z ∈ (Cslib.Probability.PMF.uniformOfFinset (sliceFinset kτ rN) _).support at hz
            rw [Cslib.Probability.PMF.mem_support_uniformOfFinset_iff] at hz
            obtain ⟨fPN, hmis, hfar⟩ := hno_inst z hz
            have hno := hipp.2.2.2.2 ⟨D, fPN, mkFV z, hmis⟩
              (by dsimp only; rwa [mismatchDist_mk]) Cw
            rw [P.acceptProbAgainst_eq_true_toReal] at hno
            exact mul_le_mul_of_nonneg_left hno ENNReal.toReal_nonneg
          · rw [PMF.mem_support_iff, not_not] at hz; simp [hz]
      _ = 1 / 3 := by rw [← sum_mul, pmf_sum_toReal, one_mul]
  have hpull_d : ∀ T' ∈ (ν.map pullT).support, T'.HasDepthAtMost qV := by
    intro T' hT'; obtain ⟨T, hT, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hT'
    exact queryTree_pullback_depth locate decode fixed T (hdepth T hT)
  have hpin := queryTree_uniformSlice_pinsker (τ := QueryTree (Fin kτ) Bool Bool)
    (γ := Bool) hrY_le hrN_le (B := 224 * η0 ^ 2 / ρ)
    (div_pos (mul_pos (by norm_num) (sq_pos_of_pos hη0_pos)) hρ0).le
    (ν.map pullT) (fun T ↦ T) hpull_d ({true} : Set Bool) hkl_step
  have hfin_alg : ∀ (pY pN : ℝ), 2 / 3 ≤ pY → pN ≤ 1 / 3 →
      2 * (pY - pN) ^ 2 ≤ (qV : ℝ) * (224 * η0 ^ 2 / ρ) →
      ρ / (1008 * η0 ^ 2) ≤ (qV : ℝ) := fun pY pN hy hn0 hp ↦ by
    have hsq : (1 / 3 : ℝ) ^ 2 ≤ (pY - pN) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h29 : (2 / 9 : ℝ) ≤ (qV : ℝ) * (224 * η0 ^ 2 / ρ) := by linarith
    rw [mul_div_assoc', le_div_iff₀ hρ0] at h29
    rw [div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hη0_pos))]; linarith
  exact hfin_alg _ _ haccY haccN hpin

/-- **Theorem B.5 (Disagreement-Sensitivity Query Lower Bound `Ω(ρ / η_0²)`)**
(`\label{thm:mismatch-disagreement-lb}`, `optimality_disagreement.tex:211-313`): for all `K ≥ 1`,
`γ ∈ [0, 1]`, `0 ≤ ε_c < ε_f ≤ 1 / 16` (`g = ε_f - ε_c`), `0 < ρ < g / 2` (`η_0 = g - 2 ρ`),
`σ ∈ [1 / 2, 3 / 4]`, and `n ≥ 1 / η_0²`, every black-box `(ε_c, ε_f)`-IPP `P` on `Fin n` with
verifier query bound `q_V` satisfies `q_V ≥ ρ / (1008 η_0²) = Ω(ρ / η_0²)` — even against
computationally unbounded provers and unbounded sample complexity, communication, and rounds. -/
theorem mismatch_disagreement_query_lb {n K : ℕ} (hK : 0 < K)
    {σ ε_c ε_f ρ γ : ℝ} (hρ0 : 0 < ρ) (hρg : ρ < toleranceGap ε_c ε_f / 2)
    (hγ0 : 0 ≤ γ) (_hγ1 : γ ≤ 1)
    (hσ_lo : 1 / 2 ≤ σ) (hσ_hi : σ ≤ 3 / 4)
    (hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (hεf : ε_f ≤ 1 / 16)
    (hn_ge : 1 / (etaZero ε_c ε_f ρ) ^ 2 ≤ (n : ℝ))
    (P : OracleProtocol (Fin n) (ScoreGrid K) (Fin n) (ScoreGrid K) (Fin n)) {qV : ℕ}
    (hipp : IsMismatchBBIPP (Fin n) K ρ γ σ ε_c ε_f P)
    (hV : ∀ fV : Fin n → ScoreGrid K, P.VerifierQueriesAtMost fV qV) :
    ρ / (1008 * (etaZero ε_c ε_f ρ) ^ 2) ≤ (qV : ℝ) := by
  set g := toleranceGap ε_c ε_f
  set η0 := etaZero ε_c ε_f ρ
  have hg_pos : 0 < g := toleranceGap_pos hε
  have hg_hi : g ≤ 1 / 16 := toleranceGap_le_of_le hεc hεf
  have hη0_pos : 0 < η0 := etaZero_pos hρg
  have hη0_lt : η0 < g := etaZero_lt_toleranceGap hρ0
  have hη0_hi : η0 < 1 / 16 := by linarith
  have hρ_hi : ρ < 1 / 32 := by linarith
  have hη0n_ge : 16 < η0 * (n : ℝ) := by
    have := (div_le_iff₀ (sq_pos_of_pos hη0_pos)).mp hn_ge
    nlinarith
  have hn_256 : (256 : ℝ) ≤ (n : ℝ) := le_trans (by
    rw [le_div_iff₀ (sq_pos_of_pos hη0_pos)]; nlinarith) hn_ge
  have hn_nat : 256 ≤ n := by exact_mod_cast hn_256
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  -- Build a fixed distribution `D` on `Fin n` with exact mass `1 / n` on each of `0 .. n - 3`,
  -- mass `α₁ = (σ - ε_c) - k_τ / n ∈ [0, 1 / n)` on `n - 2` (always scored `1`), and remaining
  -- mass `2 / n - α₁ > 0` on `n - 1` (always scored `0`), where `k_τ = ⌊(σ - ε_c) n⌋₊`!
  set τ : ℝ := σ - ε_c
  have hτ_lo : 7 / 16 ≤ τ := by dsimp [τ]; linarith
  have hτ_hi : τ ≤ 3 / 4 := by dsimp [τ]; linarith
  let kτ : ℕ := ⌊τ * (n : ℝ)⌋₊
  have hkτ_le_r : (kτ : ℝ) ≤ τ * (n : ℝ) := Nat.floor_le (by positivity)
  have hkτ_gt_r : τ * (n : ℝ) - 1 < (kτ : ℝ) := by linarith [Nat.lt_floor_add_one (τ * (n : ℝ))]
  have hkτ_lo : (3 / 8 : ℝ) * (n : ℝ) ≤ (kτ : ℝ) := by nlinarith
  have hkτ_hi : (kτ : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) := by nlinarith
  have hkτ_bound : kτ ≤ n - 2 := by
    have : (kτ : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]; linarith
    exact_mod_cast this
  set α₁ : ℝ := τ - (kτ : ℝ) / (n : ℝ)
  have hα₁_0 : 0 ≤ α₁ := by dsimp [α₁]; rw [sub_nonneg, div_le_iff₀ hn_r]; exact hkτ_le_r
  have hα₁_lt : α₁ < 1 / (n : ℝ) := by
    dsimp [α₁]; rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn_r]; linarith
  let wD : Fin n → ℝ := fun i ↦
    if i.1 < n - 2 then 1 / (n : ℝ)
    else if i.1 = n - 2 then α₁
    else 2 / (n : ℝ) - α₁
  have hwD_nn : ∀ i, 0 ≤ wD i := fun i ↦ by
    dsimp [wD]; split_ifs
    · positivity
    · exact hα₁_0
    · linarith [show 1 / (n : ℝ) ≤ 2 / (n : ℝ) by rw [div_le_div_iff_of_pos_right hn_r]; norm_num]
  have hwD_sum : ∑ i : Fin n, wD i = 1 := by
    let iA : Fin n := ⟨n - 2, by omega⟩
    let iB : Fin n := ⟨n - 1, by omega⟩
    have hpart : (univ : Finset (Fin n)) =
        insert iA (insert iB (univ.filter fun i : Fin n ↦ i.1 < n - 2)) := by
      ext i; simp only [mem_univ, mem_insert, mem_filter, true_and, true_iff, iA, iB, Fin.ext_iff]
      omega
    have hcard_reg : #(univ.filter fun i : Fin n ↦ i.1 < n - 2) = n - 2 := by
      calc #(univ.filter fun i : Fin n ↦ i.1 < n - 2) = #(Finset.range (n - 2)) :=
          card_bij (fun i _ ↦ i.1) (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun j hj ↦ ⟨⟨j, by have := mem_range.mp hj; omega⟩,
              mem_filter.mpr ⟨mem_univ _, mem_range.mp hj⟩, rfl⟩)
        _ = n - 2 := card_range _
    rw [hpart, sum_insert (by simp [iA, iB, Fin.ext_iff]; omega),
      sum_insert (by simp [iB]; omega)]
    have hreg : ∑ i ∈ univ.filter (fun i : Fin n ↦ i.1 < n - 2), wD i =
        ((n - 2 : ℕ) : ℝ) / (n : ℝ) := by
      calc _ = ∑ _i ∈ univ.filter (fun i : Fin n ↦ i.1 < n - 2), (1 / (n : ℝ)) :=
            sum_congr rfl fun i hi ↦ by dsimp [wD]; simp [(mem_filter.mp hi).2]
        _ = _ := by rw [sum_const, hcard_reg, nsmul_eq_mul, mul_one_div]
    have hA : wD iA = α₁ := by dsimp [wD, iA]; simp
    have hB : wD iB = 2 / (n : ℝ) - α₁ := by
      dsimp [wD, iB]; split_ifs <;> [omega; omega; rfl]
    rw [hA, hB, hreg, Nat.cast_sub (by omega : 2 ≤ n)]; field_simp; ring
  let D : PMF (Fin n) := ⟨fun i ↦ ENNReal.ofReal (wD i), by
    have : ∑ i : Fin n, ENNReal.ofReal (wD i) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hwD_nn i, hwD_sum, ENNReal.ofReal_one]
    rw [← this]; exact hasSum_fintype _⟩
  have hD_tr : ∀ i : Fin n, (D i).toReal = wD i := fun i ↦ ENNReal.toReal_ofReal (hwD_nn i)
  let s0 : ScoreGrid K := ⟨0, Nat.succ_pos K⟩
  let sK : ScoreGrid K := ⟨K, Nat.lt_succ_self K⟩
  have hs0 : scoreVal s0 = 0 := by dsimp only [s0]; rw [scoreVal_mk]; simp
  have hsK : scoreVal sK = 1 := by simp [sK, hK_r.ne']
  -- Fixed honest-claim template `w` supported on `{0, ..., kτ - 1} ∪ {n - 2}`: exact mean `τ`!
  let w : Fin n → ScoreGrid K := fun i ↦ if i.1 < kτ ∨ i.1 = n - 2 then sK else s0
  have hD_reg_card : ∀ S : Finset (Fin n), (∀ i ∈ S, i.1 < n - 2) →
      (D.toOuterMeasure (S : Set (Fin n))).toReal = (#S : ℝ) / (n : ℝ) := fun S hS ↦ by
    rw [pmf_prob_eq_sum]
    refine (sum_congr rfl (g :=
      fun i : Fin n ↦ if i ∈ S then 1 / (n : ℝ) else 0) fun i _ ↦ ?_).trans
      ?_
    · by_cases hi : i ∈ S
      · simp [hi, hD_tr i, wD, hS i hi]
      · simp [hi]
    · rw [← sum_filter, show (univ.filter fun i : Fin n ↦ i ∈ S) = S by ext i; simp,
        sum_const, nsmul_eq_mul, mul_one_div]
  have hmean_w : scoreMean D w = τ := by
    rw [scoreMean_eq_sum]
    let iA : Fin n := ⟨n - 2, by omega⟩
    let Sτ : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.1 < kτ
    have hSτ : #Sτ = kτ := by
      calc #Sτ = #(Finset.range kτ) :=
          card_bij (fun i _ ↦ i.1) (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun j hj ↦ ⟨⟨j, by have := mem_range.mp hj; omega⟩,
              mem_filter.mpr ⟨mem_univ _, mem_range.mp hj⟩, rfl⟩)
        _ = kτ := card_range kτ
    rw [← sum_subset (subset_univ (insert iA Sτ)) (fun i _ hi ↦ by
        simp only [mem_insert, Sτ, mem_filter, mem_univ, true_and, not_or, Fin.ext_iff, iA] at hi
        simp [w, hi.1, hi.2, hs0]),
      sum_insert (by simp [Sτ, iA]; omega)]
    have hsum_S : ∑ i ∈ Sτ, (D i).toReal * scoreVal (w i) = (kτ : ℝ) / (n : ℝ) := by
      calc _ = ∑ _i ∈ Sτ, (1 / (n : ℝ)) := sum_congr rfl fun i hi ↦ by
            have hlt : i.1 < kτ := (mem_filter.mp hi).2
            have hreg : i.1 < n - 2 := by omega
            simp [hD_tr i, wD, hreg, w, hlt, hsK]
        _ = _ := by rw [sum_const, hSτ, nsmul_eq_mul, mul_one_div]
    have hiA : (D iA).toReal * scoreVal (w iA) = α₁ := by
      simp [hD_tr iA, wD, iA, w, hsK]
    rw [hiA, hsum_S]; dsimp [α₁]; ring
  have hw_yes : |scoreMean D w - σ| ≤ ε_c := by
    rw [hmean_w]; dsimp [τ]; simp [abs_of_nonneg hεc]
  -- Step 1: Rule out `qV = 0` unconditionally (`qV ≥ 1` always!).
  have hqV_pos : 0 < qV := by
    by_contra h0
    have hq0 : qV = 0 := by omega
    let Cw := P.honestStrategy w D
    obtain ⟨ν, hdepth, hsim⟩ := P.exists_verifier_queryTree (fun _ ↦ true) (fun _ ↦ s0)
      D Cw 0 (fun fV _ ↦ hq0 ▸ hV fV)
    have hleaf : ∀ T ∈ ν.support, ∀ f₁ f₂ : Fin n → ScoreGrid K, T.eval f₁ = T.eval f₂ := by
      intro T hT f₁ f₂; have hd0 := hdepth T hT
      cases T with | leaf _ => simp | query _ _ => exact False.elim hd0
    -- `w` (mean `τ = σ - ε_c`, YES) vs `f0 ≡ 0` (mean `0 < σ - ε_f`, NO), both with `f_P = f_V`!
    let f0 : Fin n → ScoreGrid K := fun _ ↦ s0
    have hsame : P.runAgainst f0 D Cw = P.runAgainst w D Cw := by
      rw [hsim f0 (fun _ h ↦ by cases h), hsim w (fun _ h ↦ by cases h),
        show ν.map (fun T ↦ T.eval f0) = ν.bind (fun T ↦ PMF.pure (T.eval f0)) from rfl,
        show ν.map (fun T ↦ T.eval w) = ν.bind (fun T ↦ PMF.pure (T.eval w)) from rfl]
      exact pmf_bind_congr _ fun T hT ↦ by rw [hleaf T hT f0 w]
    have hmw : HasBoundedMismatch D w w ρ γ := ⟨∅, by simp [hρ0.le], fun _ _ ↦ by simp [hγ0]⟩
    have hmf0 : HasBoundedMismatch D f0 f0 ρ γ := ⟨∅, by simp [hρ0.le], fun _ _ ↦ by simp [hγ0]⟩
    have hyes := hipp.2.2.2.1 ⟨D, w, w, hmw⟩ (by dsimp only; rwa [mismatchDist_mk])
    have hno := hipp.2.2.2.2 ⟨D, f0, f0, hmf0⟩
      (by dsimp only; rw [mismatchDist_mk, scoreMean_const, hs0, zero_sub, abs_neg,
            abs_of_pos (show 0 < σ by linarith)]; linarith) Cw
    rw [P.honestAcceptProb_eq_true_toReal] at hyes
    rw [P.acceptProbAgainst_eq_true_toReal] at hno
    rw [hsame] at hno; linarith
  -- Step 2: Case split on `ρ * n ≤ 8` vs `8 < ρ * n`!
  by_cases hsmall : ρ * (n : ℝ) ≤ 8
  · have h1 : ρ / η0 ^ 2 ≤ ρ * (n : ℝ) := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hn_ge hρ0.le
    have hq1 : (1 : ℝ) ≤ (qV : ℝ) := by exact_mod_cast hqV_pos
    rw [div_le_iff₀ (by positivity)]
    have hle8 := (div_le_iff₀ (sq_pos_of_pos hη0_pos)).mp (h1.trans hsmall)
    have hmul := le_mul_of_one_le_left (show 0 ≤ 1008 * η0 ^ 2 by positivity) hq1
    linarith
  · push Not at hsmall
    -- Main regime `ρ n > 8`: randomized hypergeometric flip subset `R ⊆ T = Fin kτ`!
    let rY : ℕ := ⌊ρ * (n : ℝ)⌋₊
    let d : ℕ := ⌊2 * η0 * (n : ℝ)⌋₊ + 3
    let rN : ℕ := rY + d
    have hrY_ub : (rY : ℝ) ≤ ρ * (n : ℝ) := Nat.floor_le (by positivity)
    have hrY_gt : ρ * (n : ℝ) - 1 < (rY : ℝ) := by linarith [Nat.lt_floor_add_one (ρ * (n : ℝ))]
    have hrY_lb : (7 / 8 : ℝ) * ρ * (n : ℝ) ≤ (rY : ℝ) := by linarith
    have hd_gt : 2 * η0 * (n : ℝ) + 2 < (d : ℝ) := by
      dsimp [d]; rw [Nat.cast_add, Nat.cast_ofNat]
      linarith [Nat.lt_floor_add_one (2 * η0 * (n : ℝ))]
    have hd_ub : (d : ℝ) ≤ (9 / 4 : ℝ) * η0 * (n : ℝ) := by
      dsimp [d]; rw [Nat.cast_add, Nat.cast_ofNat]
      linarith [Nat.floor_le (show 0 ≤ 2 * η0 * (n : ℝ) by positivity)]
    have hrN_ub : (rN : ℝ) ≤ (11 / 64 : ℝ) * (n : ℝ) := by
      dsimp [rN]; rw [Nat.cast_add]
      linarith [mul_le_mul_of_nonneg_right hρ_hi.le hn_r.le,
        mul_le_mul_of_nonneg_right hη0_hi.le hn_r.le]
    have hrN_le : rN ≤ kτ := by exact_mod_cast (show (rN : ℝ) ≤ (kτ : ℝ) by linarith)
    have hrY_le : rY ≤ kτ := le_trans (Nat.le_add_right _ _) hrN_le
    -- Early exit if `qV ≥ rY / 2` (`≥ (7 / 16) ρ n ≥ (7 / 16) ρ / η_0² > ρ / (1008 η_0²)`).
    by_cases hqbig : (rY : ℝ) / 2 ≤ (qV : ℝ)
    · have h1 : ρ / η0 ^ 2 ≤ ρ * (n : ℝ) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hn_ge hρ0.le
      have h2 := (div_le_iff₀ (sq_pos_of_pos hη0_pos)).mp h1
      have h3 := mul_le_mul_of_nonneg_right
        (show (7 / 16 : ℝ) * (ρ * (n : ℝ)) ≤ (qV : ℝ) by linarith) (sq_nonneg η0)
      rw [div_le_iff₀ (by positivity)]; linarith
    · push Not at hqbig
      -- Map `z : Fin kτ → Bool` to `mkFV z` flipping `{j < kτ : z j = true}` to `0`.
      let embK : Fin kτ ↪ Fin n := Fin.castLEEmb (hkτ_bound.trans (Nat.sub_le n 2))
      have hemb_val : ∀ j : Fin kτ, (embK j).1 = j.1 := fun _ ↦ rfl
      let mkFV (z : Fin kτ → Bool) : Fin n → ScoreGrid K := fun i ↦
        if h : i.1 < kτ then (if z ⟨i.1, h⟩ then s0 else sK)
        else if i.1 = n - 2 then sK else s0
      -- YES (`z ∈ sliceFinset kτ rY`): `(w, mkFV z)` differs on `rY` indices of mass `1 / n`.
      have hyes_mis : ∀ z ∈ sliceFinset kτ rY, HasBoundedMismatch D w (mkFV z) ρ γ := fun z hz ↦ by
        let B : Finset (Fin n) := (univ.filter fun j : Fin kτ ↦ z j = true).map embK
        have hBc : #B = rY := by rw [card_map]; exact (mem_filter.mp hz).2
        refine ⟨(B : Set (Fin n)), ?_, fun i hi ↦ ?_⟩
        · rw [hD_reg_card B (fun i hi ↦ by
            obtain ⟨j, _, rfl⟩ := mem_map.mp hi; rw [hemb_val]; omega), hBc, div_le_iff₀ hn_r]
          exact hrY_ub
        · by_cases hlt : i.1 < kτ
          · have hzf : z ⟨i.1, hlt⟩ = false := by
              cases hzb : z ⟨i.1, hlt⟩
              · rfl
              · exfalso; apply hi; change i ∈ B; rw [mem_map]
                exact ⟨⟨i.1, hlt⟩, mem_filter.mpr ⟨mem_univ _, hzb⟩, Fin.ext rfl⟩
            simp [w, mkFV, hlt, hzf, hγ0]
          · simp only [w, mkFV, hlt, ↓reduceDIte, false_or]
            by_cases heq : i.1 = n - 2 <;> simp [heq, hγ0]
      -- NO validity (`z ∈ sliceFinset kτ rN`): flip `rY` additional unflipped indices of `Fin kτ`
      -- to build `fP_N` within `(ρ, γ)`-mismatch of `mkFV z` and with `scoreMean D fP_N < σ - ε_f`!
      have hno_inst : ∀ z ∈ sliceFinset kτ rN, ∃ fPN : Fin n → ScoreGrid K,
          HasBoundedMismatch D fPN (mkFV z) ρ γ ∧ ε_f < |scoreMean D fPN - σ| := fun z hz ↦ by
        let rem : Finset (Fin kτ) := univ.filter fun j : Fin kτ ↦ z j = false
        have hrem_c : #rem = kτ - rN := by
          have hp := (univ : Finset (Fin kτ)).card_filter_add_card_filter_not
            (fun j ↦ z j = true)
          have h1 : #(univ.filter fun j : Fin kτ ↦ z j = true) = rN := (mem_filter.mp hz).2
          have h2 : (univ.filter fun j : Fin kτ ↦ ¬(z j = true)) = rem := by ext j; simp [rem]
          rw [card_univ, Fintype.card_fin, h1, h2] at hp; omega
        have hrY_rem : rY ≤ #rem := by
          rw [hrem_c]
          have hsum_r : ((rY + rN : ℕ) : ℝ) ≤ (kτ : ℝ) := by
            rw [Nat.cast_add]
            linarith [mul_le_mul_of_nonneg_right hρ_hi.le hn_r.le]
          have hsum_nat : rY + rN ≤ kτ := by exact_mod_cast hsum_r
          omega
        obtain ⟨S, hSrem, hSc⟩ := exists_subset_card_eq hrY_rem
        let fPN : Fin n → ScoreGrid K := fun i ↦
          if h : i.1 < kτ then (if z ⟨i.1, h⟩ ∨ ⟨i.1, h⟩ ∈ S then s0 else sK)
          else if i.1 = n - 2 then sK else s0
        have hmis : HasBoundedMismatch D fPN (mkFV z) ρ γ := by
          let B : Finset (Fin n) := S.map embK
          refine ⟨(B : Set (Fin n)), ?_, fun i hi ↦ ?_⟩
          · rw [hD_reg_card B (fun i hi ↦ by
              obtain ⟨j, _, rfl⟩ := mem_map.mp hi; rw [hemb_val]; omega),
              card_map, hSc, div_le_iff₀ hn_r]; exact hrY_ub
          · by_cases hlt : i.1 < kτ
            · have hnS : (⟨i.1, hlt⟩ : Fin kτ) ∉ S := fun hm ↦
                hi (mem_map.mpr ⟨⟨i.1, hlt⟩, hm, Fin.ext rfl⟩)
              simp [fPN, mkFV, hlt, hnS, hγ0]
            · simp only [fPN, mkFV, hlt, ↓reduceDIte]
              by_cases heq : i.1 = n - 2 <;> simp [heq, hγ0]
        -- Exact mean drop: `scoreMean D w - scoreMean D fPN = (rN + rY) / n > g`!
        have hdrop : scoreMean D w - scoreMean D fPN = ((rN + rY : ℕ) : ℝ) / (n : ℝ) := by
          rw [scoreMean_eq_sum, scoreMean_eq_sum, ← sum_sub_distrib]
          let dropped : Finset (Fin kτ) := (univ.filter fun j ↦ z j = true) ∪ S
          have hdisj : Disjoint (univ.filter fun j : Fin kτ ↦ z j = true) S :=
            disjoint_left.mpr fun j hj1 hj2 ↦ by
              have h1 := (mem_filter.mp hj1).2
              have h2 := (mem_filter.mp (hSrem hj2)).2
              rw [h1] at h2; cases h2
          have hdc : #dropped = rN + rY := by
            rw [card_union_of_disjoint hdisj, (mem_filter.mp hz).2, hSc]
          let dropN : Finset (Fin n) := dropped.map embK
          rw [← sum_subset (subset_univ dropN) fun i _ hi ↦ by
            by_cases hlt : i.1 < kτ
            · have hnd : (⟨i.1, hlt⟩ : Fin kτ) ∉ dropped := fun hm ↦
                hi (mem_map.mpr ⟨⟨i.1, hlt⟩, hm, Fin.ext rfl⟩)
              simp only [dropped, mem_union, mem_filter, mem_univ, true_and, not_or,
                Bool.not_eq_true] at hnd
              simp [w, fPN, hlt, hnd.1, hnd.2]
            · simp only [w, fPN, hlt, ↓reduceDIte, false_or]
              by_cases heq : i.1 = n - 2 <;> simp [heq]]
          calc ∑ i ∈ dropN, ((D i).toReal * scoreVal (w i) - (D i).toReal * scoreVal (fPN i))
              = ∑ _i ∈ dropN, (1 / (n : ℝ)) := sum_congr rfl fun i hi ↦ by
                  obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
                  have hlt : (embK j).1 < kτ := by rw [hemb_val]; exact j.2
                  have hreg : (embK j).1 < n - 2 := by rw [hemb_val]; omega
                  have hj_eq : (⟨(embK j).1, hlt⟩ : Fin kτ) = j := Fin.ext rfl
                  have hor : z j = true ∨ j ∈ S := by simpa [dropped] using hj
                  simp only [hD_tr, wD, hreg, ↓reduceIte, w, fPN, hlt, ↓reduceDIte, true_or,
                    hj_eq, hor, hsK, hs0, mul_one, mul_zero, sub_zero]
            _ = ((rN + rY : ℕ) : ℝ) / (n : ℝ) := by
                  rw [sum_const, card_map, hdc, nsmul_eq_mul, mul_one_div]
        have hgt_g : g < ((rN + rY : ℕ) : ℝ) / (n : ℝ) := by
          rw [lt_div_iff₀ hn_r, Nat.cast_add]; dsimp [rN]; rw [Nat.cast_add]
          have hgn : g * (n : ℝ) = 2 * (ρ * (n : ℝ)) + η0 * (n : ℝ) := by
            calc g * (n : ℝ) = (2 * ρ + η0) * (n : ℝ) := by rw [two_mul_add_etaZero]
              _ = 2 * (ρ * (n : ℝ)) + η0 * (n : ℝ) := by ring
          linarith
        refine ⟨fPN, hmis, ?_⟩
        have hμ_lt : scoreMean D fPN < σ - ε_f := by
          have : g = ε_f - ε_c := rfl
          linarith [hmean_w, hdrop, hgt_g]
        rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      exact disagreement_pullback_query_lb hρ0 hρ_hi hη0_pos hn_r hkτ_lo
        (hkτ_bound.trans (Nat.sub_le n 2)) hrY_lb hrY_ub (by dsimp [d]; omega) hd_ub hrN_ub
        hrY_le hrN_le hqbig s0 sK D w P hipp hV hw_yes hyes_mis hno_inst

/-- **Corollary B.6 (Tight Verifier Query Complexity Landscape under Pure Corruption `γ = 0`)**
(`\label{cor:query-landscape}`, `optimality_disagreement.tex:318-360`): when `γ = 0`,
`0 ≤ ε_c < ε_f ≤ 1 / 16` (`g = ε_f - ε_c`), and `0 < ρ < g / 2` (`η = η* = η_0 = g - 2 ρ > 0`):
1. **Exact asymptotic equivalence of the query functional**:
   `max(1 / g, ρ / η²) ≤ (ρ + η) / η² ≤ g / η² ≤ 4 · max(1 / g, ρ / η²)`, and specifically
   - for `ρ ≤ c · g` (`c ∈ [0, 1 / 2)`): `1 / g ≤ (ρ + η) / η² ≤ g / η² ≤ (1 / g) / (1 - 2 c)²`;
   - for `ρ ≥ g / 4` (including the near-threshold regime `ρ = g / 2 - η / 2` with `η ≪ g`):
     `ρ / η² ≤ (ρ + η) / η² ≤ g / η² ≤ 4 · (ρ / η²)`;
2. **Matching upper bound (Theorem 4.15 `Π_mis^BB` & Theorem A.2 `Π_band^BB`)**: for `δ = 1 / 4`,
   `Π_band^BB` achieves `(q_b : ℝ) ≤ 64 ln 48 · ((ρ + η) / η²) + 1` and `Π_mis^BB` achieves
   `(q : ℝ) ≤ 24 ln 48 · (g / η²) + 1 ≤ 96 ln 48 · max(1 / g, ρ / η²) + 1`;
3. **Matching universal lower bound (Proposition B.4 + Theorem B.5)**: for every `n ≥ 1 / η²`,
   there exist `σ₁ ∈ [0, 1]` and every `σ₂ ∈ [1 / 2, 3 / 4]` such that any protocol working across
   claimed means must make `q_V ≥ (1 / 1008) · max(1 / g, ρ / η²) ≥ (1 / 4032) · (g / η²)` verifier
   queries (and in particular, in the boundary regime `ρ ≥ g / 4`, every single `σ ∈ [1/2, 3/4]`
   already forces `q_V ≥ (1 / 4032) · (g / η²)`, matching `Π_mis^BB` and `Π_band^BB` up to a
   universal constant factor!). -/
theorem mismatch_query_landscape {K : ℕ} (hK : 0 < K)
    {ε_c ε_f ρ : ℝ} (hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (hεf : ε_f ≤ 1 / 16)
    (hρ0 : 0 < ρ) (hρg : ρ < toleranceGap ε_c ε_f / 2) :
    let g := toleranceGap ε_c ε_f
    let η := etaZero ε_c ε_f ρ
    -- (1) Exact functional equivalence across all sub-regimes of `ρ ∈ (0, g / 2)`:
    (mismatchEta ε_c ε_f ρ 0 = η ∧ etaStar ε_c ε_f ρ 0 = η) ∧
      max (1 / g) (ρ / η ^ 2) ≤ (ρ + η) / η ^ 2 ∧
      (ρ + η) / η ^ 2 ≤ g / η ^ 2 ∧
      g / η ^ 2 ≤ 4 * max (1 / g) (ρ / η ^ 2) ∧
      (∀ c : ℝ, 0 ≤ c → c < 1 / 2 → ρ ≤ c * g →
        g / η ^ 2 ≤ (1 / (1 - 2 * c) ^ 2) * (1 / g)) ∧
      (g / 4 ≤ ρ → g / η ^ 2 ≤ 4 * (ρ / η ^ 2)) ∧
      -- (2) Matching universal lower bound combining Proposition B.4 and Theorem B.5:
      (∀ n : ℕ, 1 / η ^ 2 ≤ (n : ℝ) →
        ∀ (Q : ℝ → OracleProtocol (Fin n) (ScoreGrid K) (Fin n) (ScoreGrid K) (Fin n)) (qV : ℕ),
          (∀ σ ∈ Set.Icc (0 : ℝ) 1, IsMismatchBBIPP (Fin n) K ρ 0 σ ε_c ε_f (Q σ) ∧
            ∀ fV, (Q σ).VerifierQueriesAtMost fV qV) →
          (1 / 1008 : ℝ) * max (1 / g) (ρ / η ^ 2) ≤ (qV : ℝ) ∧
            (1 / 4032 : ℝ) * (g / η ^ 2) ≤ (qV : ℝ)) ∧
      -- (3) Matching upper bound from both `Π_band^BB` (Theorem A.2) and `Π_mis^BB` (Theorem 4.15):
      (∀ (X : Type) [Fintype X] [DecidableEq X] {ℓ : ℕ} (enc : X → List Bool)
          (dec : List Bool → Option X),
        (∀ x, (enc x).length = ℓ) → (∀ x, dec (enc x) = some x) →
        ∀ σ ∈ Set.Icc (0 : ℝ) 1,
          ∃ (Pmis Pband : OracleProtocol X (ScoreGrid K) X (ScoreGrid K) X) (qmis qband : ℕ),
            IsMismatchBBIPP X K ρ 0 σ ε_c ε_f Pmis ∧
            IsMismatchBBIPP X K ρ 0 σ ε_c ε_f Pband ∧
            (∀ fV, Pmis.VerifierQueriesAtMost fV qmis) ∧
            (∀ fV, Pband.VerifierQueriesAtMost fV qband) ∧
            (qband : ℝ) ≤ 64 * Real.log 48 * ((ρ + η) / η ^ 2) + 1 ∧
            (qmis : ℝ) ≤ 24 * Real.log 48 * (g / η ^ 2) + 1) := by
  intro g η
  have hg : 0 < g := toleranceGap_pos hε
  have hg_hi : g ≤ 1 / 16 := toleranceGap_le_of_le hεc hεf
  have hρ1 : ρ ≤ 1 := by change ρ < g / 2 at hρg; linarith
  have hη : 0 < η := etaZero_pos hρg
  have hη_eq : g = 2 * ρ + η := (two_mul_add_etaZero ε_c ε_f ρ).symm
  have hη_lt_g : η < g := by linarith
  have hrel := kappaStar_etaStar_relations ε_c ε_f ρ 0
  have hmax_le : max (1 / g) (ρ / η ^ 2) ≤ (ρ + η) / η ^ 2 := by
    refine max_le ?_ (div_le_div_of_nonneg_right (by linarith) (sq_pos_of_pos hη).le)
    rw [div_le_div_iff₀ hg (sq_pos_of_pos hη), one_mul]
    nlinarith [mul_pos hρ0 hη]
  have hband_le_mis : (ρ + η) / η ^ 2 ≤ g / η ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_pos_of_pos hη).le
  have hmis_le_max : g / η ^ 2 ≤ 4 * max (1 / g) (ρ / η ^ 2) := by
    by_cases h4 : ρ < g / 4
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      have hη_half : g / 2 < η := by linarith
      rw [mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hη) hg]
      nlinarith [sq_nonneg (η - g / 2)]
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (sq_pos_of_pos hη).le
  refine ⟨⟨hrel.2.2.2.2, hrel.2.2.2.1⟩, hmax_le, hband_le_mis, hmis_le_max, ?_, ?_, ?_, ?_⟩
  · intro c _ hc hρc
    have h12c : 0 < 1 - 2 * c := by linarith
    have hη_lb : (1 - 2 * c) * g ≤ η := by linarith
    have hsq : (1 - 2 * c) ^ 2 * g ^ 2 ≤ η ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hη_lb 2
    calc g / η ^ 2 ≤ g / ((1 - 2 * c) ^ 2 * g ^ 2) :=
          div_le_div_of_nonneg_left hg.le (by positivity) hsq
      _ = (1 / (1 - 2 * c) ^ 2) * (1 / g) := by
          have : g ≠ 0 := hg.ne'; have : 1 - 2 * c ≠ 0 := h12c.ne'; field_simp
  · intro h4
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) (sq_pos_of_pos hη).le
  · intro n hn Q qV hQ
    have hn_g : 1 / g ^ 2 ≤ (n : ℝ) :=
      (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hη)
        (pow_le_pow_left₀ hη.le hη_lt_g.le 2)).trans hn
    obtain ⟨σ₁, hσ₁, hred⟩ := mismatch_query_reduction (n := n) hK hρ0.le (by linarith)
      le_rfl zero_le_one hεc hε (by linarith) hn_g
    -- Every protocol on `Fin n` trivially makes at most `n` distinct honest-prover queries!
    have hp_triv : ∀ (R : OracleProtocol (Fin n) (ScoreGrid K) (Fin n) (ScoreGrid K) (Fin n))
        fV fP, R.ProverDistinctQueriesAtMost fV fP n := by
      intro R fV fP sv _ sp _
      have hdq : ∀ {α : Type} (p : OracleProg (Fin n) (ScoreGrid K) (Fin n) α) seen
          (post : α → Finset (Fin n) → Prop),
          (∀ v s', post v s') → p.DistinctQueryPost fP seen post := by
        intro α p; induction p with
        | ret v => intro s _ h; exact h v s
        | query j next ih => intro s post h; exact ih (fP j) (insert j s) post h
        | sample next ih => intro s post h u; exact ih u s post h
      have haux : ∀ idx sv' sp' seen, R.pDistinctFrom fV fP n idx sv' sp' seen := by
        intro idx
        induction hri : R.rounds - idx using Nat.strong_induction_on generalizing idx with
        | _ _ ih =>
          intro sv' sp' seen; refine (R.pDistinctFrom_iff fV fP n idx sv' sp' seen).mpr ?_
          by_cases hlt : idx < R.rounds
          · simp only [hlt, ↓reduceDIte]
            exact OracleProg.forallOutcomes_true _ _ fun _ ↦
              hdq _ seen _ fun _ s' ↦ ih _ (by omega) (idx + 1) rfl _ _ s'
          · simp only [hlt, ↓reduceDIte]
            exact (card_le_card (subset_univ seen)).trans (by simp)
      exact haux 0 sv sp ∅
    have hlb1 : 1 / (18 * g) ≤ (qV : ℝ) :=
      (hred (Q σ₁) (hQ σ₁ hσ₁).1 (hQ σ₁ hσ₁).2 (hp_triv (Q σ₁))).1
    have hlb2 : ρ / (1008 * η ^ 2) ≤ (qV : ℝ) :=
      mismatch_disagreement_query_lb hK hρ0 hρg le_rfl zero_le_one
        (σ := 1 / 2) le_rfl (by norm_num) hεc hε hεf hn (Q (1 / 2))
        (hQ (1 / 2) ⟨by norm_num, by norm_num⟩).1 (hQ (1 / 2) ⟨by norm_num, by norm_num⟩).2
    have hcomb : (1 / 1008 : ℝ) * max (1 / g) (ρ / η ^ 2) ≤ (qV : ℝ) := by
      rw [mul_max_of_nonneg _ _ (by norm_num)]
      refine max_le ?_ (by linarith [show (1 / 1008 : ℝ) * (ρ / η ^ 2) =
        ρ / (1008 * η ^ 2) by ring])
      have : (1 / 1008 : ℝ) * (1 / g) ≤ 1 / (18 * g) := by
        have : 0 < 1 / g := by positivity
        linarith [show 1 / (18 * g) = (1 / 18) * (1 / g) by ring]
      linarith
    exact ⟨hcomb, by linarith⟩
  · intro X _ _ ℓ enc dec hlen hdec σ _
    have hηm : 0 < mismatchEta ε_c ε_f ρ 0 := by rwa [hrel.2.2.2.2]
    have hmis := piMisBB_spec hlen hdec hK hρ0.le (by linarith) le_rfl zero_le_one σ
      hεc hε (by linarith) hηm (δ := 1 / 4) (by norm_num) (by norm_num)
    have hband := piBandBB_spec hlen hdec hK hρ0.le (by linarith) le_rfl zero_le_one σ
      hεc hε (by linarith) hηm (δ := 1 / 4) (by norm_num) (by norm_num)
    have h48 : (12 : ℝ) / (1 / 4) = 48 := by norm_num
    have hlog48 : 0 < Real.log 48 := Real.log_pos (by norm_num)
    refine ⟨_, _, _, _, hmis.2.1, hband.2.1, hmis.2.2.2.2.1, hband.2.2.2.2.1, ?_, ?_⟩
    · have hc := (Nat.ceil_lt_add_one (a := 64 * (ρ + mismatchEta ε_c ε_f ρ 0) *
        Real.log (12 / (1 / 4)) / (mismatchEta ε_c ε_f ρ 0) ^ 2) (by positivity)).le
      refine hc.trans_eq ?_; rw [hrel.2.2.2.2, h48]; dsimp only [η]; ring
    · have hc := (Nat.ceil_lt_add_one (a := 24 * g * Real.log (12 / (1 / 4)) /
        (mismatchEta ε_c ε_f ρ 0) ^ 2) (by positivity)).le
      refine hc.trans_eq ?_; rw [hrel.2.2.2.2, h48]; dsimp only [η]; ring

end Papers.arxiv_2609_32007
