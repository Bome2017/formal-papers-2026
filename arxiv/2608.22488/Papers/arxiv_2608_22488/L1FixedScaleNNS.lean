module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Asaf Petruschka, Nir
   Petruschka, "Fast Metric Decompositions in High Dimension", arXiv:2608.22488,
   https://arxiv.org/abs/2608.22488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_22488.L1GridUnary

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_22488.HammingDimRed
import Papers.arxiv_2608_22488.HammingNNS

/-!
# Fixed-Scale Deterministic ANN in $\ell_1^m$ (Supporting Theorem 3.2)

Assembles the deterministic fixed-scale $(2 K, R)$-ANN in $\ell_1^m$ (`l1FixedScaleANN`) from
Chan shifted grids (`L1GridUnary`), cell-local unary embeddings, deterministic Hamming dimension
reduction (`HammingDimRed`), and the $O(\epsilon^{-2}\log\log n)$-ANN for $O(\log n)$-dimensional
Hamming space (`HammingNNS`).

## Main definitions

- `l1FixedScaleANN`: explicit fixed-scale data structure on any nonempty `S : Finset (L1 m)` with
  `|S| ≤ n`.

## Main results

- `l1FixedScaleANN_spec`: fixed-scale approximation $2 K R$, space linear in
  $\epsilon^{-1} |S| n^\epsilon \log n \cdot \mathrm{poly}(m)$, query time
  $O(m^7 (\log m + 1) \log n)$, and preprocessing time $\mathrm{poly}(n m)$.
-/

public section

namespace Papers.arxiv_2608_22488

open scoped BigOperators

/-- Per-cell fixed-scale query structure on the nonempty subset `S_cell ⊆ S` falling into cell
`key` of shift `j`. -/
private noncomputable def cellFixedScaleANN {m : ℕ} (n : ℕ) (S_cell : Finset (L1 m))
    (hSc_ne : S_cell.Nonempty) {R : ℝ} (j : Fin (m + 1)) (key : Fin m → ℤ)
    {ε : ℝ} (hε0 : 0 < ε) : L1FixedScaleANN S_cell :=
  let D := cellUnaryDim m
  let r := 5 * m
  let K := detNNSFactor n ε
  let uMap : L1 m → HammingCube D := cellUnary m R j key
  let U : Finset (HammingCube D) := S_cell.image uMap
  have hU_ne : U.Nonempty := hSc_ne.image uMap
  let rep : HammingCube D → L1 m := fun w =>
    if hw : w ∈ U then (Finset.mem_image.1 hw).choose else hSc_ne.choose
  have hrep_mem : ∀ w, rep w ∈ S_cell := fun w => by
    dsimp only [rep]
    split_ifs with hw
    · exact (Finset.mem_image.1 hw).choose_spec.1
    · exact hSc_ne.choose_spec
  if hU16 : 16 ≤ U.card then
    if hKrD : K * r < D then
      -- Case 3: deterministic Hamming dimension reduction + `hammingDetANNOfLe`
      let k := dimRedTargetDim U.card
      let M := dimRedNumMats D U.card r K
      have hM_pos : 0 < M := dimRedNumMats_pos D U.card r K
      let A := hammingDimRedFamily U r K
      let subDS : Fin M → L1FixedScaleANN S_cell := fun t =>
        let Q : Finset (HammingCube k) := U.image (applyGF2Mat (A t))
        have hQ_ne : Q.Nonempty := hU_ne.image _
        have hQ_le : Q.card ≤ U.card := Finset.card_image_le
        let pre : HammingCube k → HammingCube D := fun z =>
          if hz : z ∈ Q then (Finset.mem_image.1 hz).choose else hU_ne.choose
        let ds := hammingDetANNOfLe U.card hU16 Q hQ_ne hQ_le hε0
        { space := ds.space + k * D + Q.card * m
          prepSteps := ds.prepSteps + U.card ^ 2 * k * D + 1
          query := fun q =>
            let uq := uMap q
            let zq := applyGF2Mat (A t) uq
            Timed.bind (Timed.tick (k * D + D) zq) (fun z =>
              Timed.bind (ds.query z) (fun ans =>
                Timed.tick (m + 1) (rep (pre ans))))
          query_mem := fun q => by
            simp only [Timed.bind_val, Timed.tick_val]
            exact hrep_mem _ }
      { space := ∑ t : Fin M, (subDS t).space
        prepSteps := (∑ t : Fin M, (subDS t).prepSteps) + M * k * D * U.card ^ 2
        query := fun q =>
          let cands : List (Timed (L1 m)) := (List.finRange M).map (fun t => (subDS t).query q)
          have hc_ne : cands ≠ [] :=
            List.length_pos_iff_ne_nil.1 (by simp [cands, hM_pos])
          argminTimedL1 q cands hc_ne
        query_mem := fun q => by
          apply argminTimedL1_mem
          intro x hx
          obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
          exact (subDS t).query_mem q }
    else
      -- Case 2: `D ≤ K * r`, any point in the cell already satisfies the distance bound
      { space := m + 1
        prepSteps := m + 1
        query := fun _ => Timed.tick 1 hSc_ne.choose
        query_mem := fun _ => hSc_ne.choose_spec }
  else
    -- Case 1: `|U| < 16`, exact brute-force scan over `U`'s representatives
    let reps : List (L1 m) := U.toList.map rep
    have hreps_ne : reps ≠ [] := by
      simp only [reps, ne_eq, List.map_eq_nil_iff, Finset.toList_eq_nil]
      exact hU_ne.ne_empty
    { space := U.card * m + 1
      prepSteps := U.card * m + 1
      query := fun q =>
        let cands : List (Timed (L1 m)) := reps.map (fun p => Timed.tick (m + 1) p)
        have hc_ne : cands ≠ [] := by simp [cands, hreps_ne]
        argminTimedL1 q cands hc_ne
      query_mem := fun q => by
        apply argminTimedL1_mem
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        obtain ⟨w, _, rfl⟩ := List.mem_map.1 hp
        exact hrep_mem w }

/-- Common parameter monotonicity bounds shared by `cellFixedScaleANN_case3_space_prep`,
`cellFixedScaleANN_spec`, and `l1FixedScaleANN_spec`. -/
private theorem l1_ann_param_bounds {m n : ℕ} (hm : 1 ≤ m) (hn : 16 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 : ℝ) ≤ (m : ℝ) ∧ 0 ≤ Real.logb 2 (m : ℝ) ∧ (16 : ℝ) ≤ (n : ℝ) ∧ (0 : ℝ) < (n : ℝ) ∧
    (4 : ℝ) ≤ Real.logb 2 (n : ℝ) ∧ 1 < ε⁻¹ ∧ (1 : ℝ) ≤ (n : ℝ) ^ ε := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn16]
  have hlogN_ge4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hn_pos]
    norm_num; exact hn
  exact ⟨hm1, Real.logb_nonneg (by norm_num) hm1, hn16, hn_pos, hlogN_ge4,
    one_lt_inv_iff₀.2 ⟨hε0, hε1⟩, Real.one_le_rpow (by linarith only [hn16]) hε0.le⟩

/-- Space and preprocessing bounds for Case 3 of `cellFixedScaleANN_spec`, abstracted over opaque
per-matrix counts so elaboration stays well within heartbeat limits. -/
private theorem cellFixedScaleANN_case3_space_prep {m n D k M uCard scCard : ℕ}
    (hm : 1 ≤ m) (hn : 16 ≤ n) (huPos : 1 ≤ uCard) (huSc : uCard ≤ scCard) (hscN : scCard ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hD_le : (D : ℝ) ≤ 16 * (m : ℝ) ^ 3)
    (hk_leN : (k : ℝ) ≤ 48 * Real.logb 2 (n : ℝ))
    (hM_le : (M : ℝ) ≤ 130 * (m : ℝ) ^ 3 * (Real.logb 2 (m : ℝ) + 1))
    (spFn qCardFn prFn : Fin M → ℕ)
    (hqCard : ∀ t : Fin M, qCardFn t ≤ scCard)
    (hsp : ∀ t : Fin M, (spFn t : ℝ) ≤
      40000 * ε⁻¹ * (scCard : ℝ) * (n : ℝ) ^ ε * Real.logb 2 (n : ℝ))
    (hpr : ∀ t : Fin M, (prFn t : ℝ) ≤ 8 * 10 ^ 6 * (n : ℝ) ^ 8) :
    let logN := Real.logb 2 (n : ℝ)
    ((∑ t : Fin M, (spFn t + k * D + qCardFn t * m) : ℕ) : ℝ) ≤
      10 ^ 7 * (m : ℝ) ^ 6 * (Real.logb 2 (m : ℝ) + 1) * ε⁻¹ * (scCard : ℝ) * (n : ℝ) ^ ε * logN ∧
    (((∑ t : Fin M, (prFn t + uCard ^ 2 * k * D + 1)) + M * k * D * uCard ^ 2 : ℕ) : ℝ) ≤
      10 ^ 10 * (m : ℝ) ^ 7 * (n : ℝ) ^ 8 := by
  set logN : ℝ := Real.logb 2 (n : ℝ)
  set logM : ℝ := Real.logb 2 (m : ℝ)
  obtain ⟨hm1, hlogM_nn, hn16, hn_pos, hlogN_ge4, hεinv_gt1, hneps_ge1⟩ :=
    l1_ann_param_bounds hm hn hε0 hε1
  have hlogN_le_n : logN ≤ (n : ℝ) := logb_two_le_self hn_pos
  have hu_pos : (1 : ℝ) ≤ (uCard : ℝ) := by exact_mod_cast huPos
  have hSc_pos : (1 : ℝ) ≤ (scCard : ℝ) := by exact_mod_cast (huPos.trans huSc)
  have hu_le_n : (uCard : ℝ) ≤ (n : ℝ) := by exact_mod_cast (huSc.trans hscN)
  have hm3_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
  have hm_m3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
    calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (m : ℝ) ^ 3 := pow_le_pow_right₀ hm1 (by omega)
  refine ⟨?_, ?_⟩
  · rw [Nat.cast_sum]
    have hsp_each : ∀ t : Fin M, ((spFn t + k * D + qCardFn t * m : ℕ) : ℝ) ≤
        50000 * (m : ℝ) ^ 3 * ε⁻¹ * (scCard : ℝ) * (n : ℝ) ^ ε * logN := by
      intro t
      have hds := hsp t
      have hkD : (k : ℝ) * (D : ℝ) ≤ 768 * (m : ℝ) ^ 3 * logN := by
        have := mul_le_mul hk_leN hD_le (by positivity) (by positivity)
        linarith only [this]
      have hfac_ge1 : (1 : ℝ) ≤ ε⁻¹ * (scCard : ℝ) * (n : ℝ) ^ ε :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hεinv_gt1.le hSc_pos) hneps_ge1
      have hkD_full : (k : ℝ) * (D : ℝ) ≤
          768 * (m : ℝ) ^ 3 * ε⁻¹ * (scCard : ℝ) * (n : ℝ) ^ ε * logN := by
        have h1 := mul_le_mul_of_nonneg_left hfac_ge1 (by positivity : (0 : ℝ) ≤
          768 * (m : ℝ) ^ 3 * logN)
        linarith only [hkD, h1]
      have hQm : (qCardFn t : ℝ) * (m : ℝ) ≤
          (m : ℝ) ^ 3 * ε⁻¹ * (scCard : ℝ) * (n : ℝ) ^ ε * logN := by
        have hQ_le : (qCardFn t : ℝ) ≤ (scCard : ℝ) := by exact_mod_cast hqCard t
        have h1 : (qCardFn t : ℝ) * (m : ℝ) ≤ (scCard : ℝ) * (m : ℝ) ^ 3 :=
          mul_le_mul hQ_le hm_m3 (by positivity) (by positivity)
        have h2 : (1 : ℝ) ≤ ε⁻¹ * (n : ℝ) ^ ε * logN :=
          one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le hεinv_gt1.le hneps_ge1) (by linarith only [hlogN_ge4])
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤
          (scCard : ℝ) * (m : ℝ) ^ 3)
        linarith only [h1, h3]
      have hds_m3 : 40000 * ε⁻¹ * (scCard : ℝ) * (n : ℝ) ^ ε * logN ≤
          40000 * (m : ℝ) ^ 3 * ε⁻¹ * (scCard : ℝ) * (n : ℝ) ^ ε * logN := by
        have hpos : 0 ≤ 40000 * ε⁻¹ * (scCard : ℝ) * (n : ℝ) ^ ε * logN := by positivity
        have := mul_le_mul_of_nonneg_right hm3_ge1 hpos
        linarith only [this]
      push_cast
      have hpos : 0 ≤ (m : ℝ) ^ 3 * ε⁻¹ * (scCard : ℝ) * (n : ℝ) ^ ε * logN := by positivity
      linarith only [hds, hds_m3, hkD_full, hQm, hpos]
    calc ∑ t : Fin M, ((spFn t + k * D + qCardFn t * m : ℕ) : ℝ)
        ≤ ∑ _t : Fin M, (50000 * (m : ℝ) ^ 3 * ε⁻¹ * (scCard : ℝ) * (n : ℝ) ^ ε * logN) :=
          Finset.sum_le_sum (fun t _ => hsp_each t)
      _ = (M : ℝ) * (50000 * (m : ℝ) ^ 3 * ε⁻¹ * (scCard : ℝ) * (n : ℝ) ^ ε * logN) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (130 * (m : ℝ) ^ 3 * (logM + 1)) *
            (50000 * (m : ℝ) ^ 3 * ε⁻¹ * (scCard : ℝ) * (n : ℝ) ^ ε * logN) :=
          mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ ≤ 10 ^ 7 * (m : ℝ) ^ 6 * (logM + 1) * ε⁻¹ * (scCard : ℝ) * (n : ℝ) ^ ε * logN := by
          have hpos : 0 ≤ (m : ℝ) ^ 6 * (logM + 1) * ε⁻¹ * (scCard : ℝ) * (n : ℝ) ^ ε *
            logN := by positivity
          linarith only [hpos]
  · have hM_m4 : (M : ℝ) ≤ 260 * (m : ℝ) ^ 4 := by
      have hlogM_le_m : logM ≤ (m : ℝ) := logb_two_le_self (by linarith only [hm1])
      have h1 : logM + 1 ≤ 2 * (m : ℝ) := by linarith only [hlogM_le_m, hm1]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 130 * (m : ℝ) ^ 3)
      have h3 : 130 * (m : ℝ) ^ 3 * (2 * (m : ℝ)) = 260 * (m : ℝ) ^ 4 := by ring
      linarith only [hM_le, h2, h3]
    have hU2kD : (uCard : ℝ) ^ 2 * (k : ℝ) * (D : ℝ) ≤ 768 * (m : ℝ) ^ 3 * (n : ℝ) ^ 8 := by
      have hkD : (k : ℝ) * (D : ℝ) ≤ 768 * (m : ℝ) ^ 3 * (n : ℝ) := by
        have h1 := mul_le_mul hk_leN hD_le (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left hlogN_le_n
          (by positivity : (0 : ℝ) ≤ 768 * (m : ℝ) ^ 3)
        linarith only [h1, h2]
      have hU2_n2 : (uCard : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hu_le_n 2
      have hn3_n8 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 8 :=
        pow_le_pow_right₀ (by linarith only [hn16]) (by omega)
      calc (uCard : ℝ) ^ 2 * (k : ℝ) * (D : ℝ)
          = (uCard : ℝ) ^ 2 * ((k : ℝ) * (D : ℝ)) := by ring
        _ ≤ (n : ℝ) ^ 2 * (768 * (m : ℝ) ^ 3 * (n : ℝ)) :=
            mul_le_mul hU2_n2 hkD (by positivity) (by positivity)
        _ = 768 * (m : ℝ) ^ 3 * (n : ℝ) ^ 3 := by ring
        _ ≤ 768 * (m : ℝ) ^ 3 * (n : ℝ) ^ 8 :=
            mul_le_mul_of_nonneg_left hn3_n8 (by positivity)
    have hprep_each : ∀ t : Fin M, ((prFn t + uCard ^ 2 * k * D + 1 : ℕ) : ℝ) ≤
        10 ^ 7 * (m : ℝ) ^ 3 * (n : ℝ) ^ 8 := by
      intro t
      have hp := hpr t
      have hn8 : (1 : ℝ) ≤ (n : ℝ) ^ 8 := one_le_pow₀ (by linarith only [hn16])
      have hm3n8 : (1 : ℝ) ≤ (m : ℝ) ^ 3 * (n : ℝ) ^ 8 :=
        one_le_mul_of_one_le_of_one_le hm3_ge1 hn8
      have hp_m3 : 8 * 10 ^ 6 * (n : ℝ) ^ 8 ≤ 8 * 10 ^ 6 * (m : ℝ) ^ 3 * (n : ℝ) ^ 8 := by
        have := mul_le_mul_of_nonneg_right hm3_ge1 (by positivity : 0 ≤ 8 * 10 ^ 6 * (n : ℝ) ^ 8)
        linarith only [this]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
      linarith only [hp, hp_m3, hU2kD, hm3n8]
    have hsum_prep : ((∑ t : Fin M, (prFn t + uCard ^ 2 * k * D + 1) : ℕ) : ℝ) ≤
        260 * 10 ^ 7 * (m : ℝ) ^ 7 * (n : ℝ) ^ 8 := by
      rw [Nat.cast_sum]
      calc ∑ t : Fin M, ((prFn t + uCard ^ 2 * k * D + 1 : ℕ) : ℝ)
          ≤ ∑ _t : Fin M, (10 ^ 7 * (m : ℝ) ^ 3 * (n : ℝ) ^ 8) :=
            Finset.sum_le_sum (fun t _ => hprep_each t)
        _ = (M : ℝ) * (10 ^ 7 * (m : ℝ) ^ 3 * (n : ℝ) ^ 8) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (260 * (m : ℝ) ^ 4) * (10 ^ 7 * (m : ℝ) ^ 3 * (n : ℝ) ^ 8) :=
            mul_le_mul_of_nonneg_right hM_m4 (by positivity)
        _ = 260 * 10 ^ 7 * (m : ℝ) ^ 7 * (n : ℝ) ^ 8 := by ring
    have hextra : ((M * k * D * uCard ^ 2 : ℕ) : ℝ) ≤
        260 * 768 * (m : ℝ) ^ 7 * (n : ℝ) ^ 8 := by
      push_cast
      calc (M : ℝ) * (k : ℝ) * (D : ℝ) * (uCard : ℝ) ^ 2
          = (M : ℝ) * ((uCard : ℝ) ^ 2 * (k : ℝ) * (D : ℝ)) := by ring
        _ ≤ (260 * (m : ℝ) ^ 4) * (768 * (m : ℝ) ^ 3 * (n : ℝ) ^ 8) :=
            mul_le_mul hM_m4 hU2kD (by positivity) (by positivity)
        _ = 260 * 768 * (m : ℝ) ^ 7 * (n : ℝ) ^ 8 := by ring
    simp only [Nat.cast_add]
    have hpos : 0 ≤ (m : ℝ) ^ 7 * (n : ℝ) ^ 8 := by positivity
    linarith only [hsum_prep, hextra, hpos]

private theorem cellFixedScaleANN_spec {m n : ℕ} (hm : 1 ≤ m) (hn : 16 ≤ n)
    (S_cell : Finset (L1 m)) (hSc_ne : S_cell.Nonempty) (hSc_n : S_cell.card ≤ n)
    {R : ℝ} (hR : 0 < R) (j : Fin (m + 1)) (key : Fin m → ℤ)
    (hcell : ∀ x ∈ S_cell, l1GridCell m R j x = key)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ds := cellFixedScaleANN n S_cell hSc_ne (R := R) j key hε0
    let logN := Real.logb 2 (n : ℝ)
    (∀ q : L1 m, l1GridCell m R j q = key → ∀ x ∈ S_cell, dist q x ≤ R →
      dist q (ds.query q).val ≤ 2 * (detNNSFactor n ε : ℝ) * R) ∧
    (∀ q : L1 m, ((ds.query q).steps : ℝ) ≤
      10 ^ 7 * (m : ℝ) ^ 6 * (Real.logb 2 m + 1) * logN) ∧
    (ds.space : ℝ) ≤
      10 ^ 7 * (m : ℝ) ^ 6 * (Real.logb 2 m + 1) * ε⁻¹ * (S_cell.card : ℝ) * (n : ℝ) ^ ε * logN ∧
    (ds.prepSteps : ℝ) ≤
      10 ^ 10 * (m : ℝ) ^ 7 * (n : ℝ) ^ 8 := by
  classical
  set D := cellUnaryDim m
  set r := 5 * m
  set K := detNNSFactor n ε
  set logN : ℝ := Real.logb 2 (n : ℝ)
  set logM : ℝ := Real.logb 2 (m : ℝ)
  obtain ⟨hm1, hlogM_nn, hn16, hn_pos, hlogN_ge4, hεinv_gt1, hneps_ge1⟩ :=
    l1_ann_param_bounds hm hn hε0 hε1
  have hlogN_le_n : logN ≤ (n : ℝ) := logb_two_le_self hn_pos
  have hSc_pos : (1 : ℝ) ≤ (S_cell.card : ℝ) := by exact_mod_cast Finset.Nonempty.card_pos hSc_ne
  have hSc_le_n : (S_cell.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSc_n
  have hK32 : 32 ≤ K := detNNSFactor_ge_32 n ε
  have hD_le : (D : ℝ) ≤ 16 * (m : ℝ) ^ 3 := cellUnaryDim_le hm
  have hD_pos : 1 ≤ D := cellUnaryDim_pos hm
  have hlogD_le : (Nat.log 2 D : ℝ) + 4 ≤ 8 * (logM + 1) := by
    have h1 : (Nat.log 2 D : ℝ) ≤ Real.logb 2 D := nat_log_two_le_logb hD_pos
    have h2 : Real.logb 2 D ≤ Real.logb 2 (16 * (m : ℝ) ^ 3) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hD_le
    have h3 : Real.logb 2 (16 * (m : ℝ) ^ 3) = 4 + 3 * logM := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]
      have h16 : Real.logb 2 (16 : ℝ) = 4 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]; norm_num
      rw [h16]; ring
    linarith only [h1, h2, h3, hlogM_nn]
  -- Helper: Hamming distance `≤ (K + 1) * r` implies `L1` distance `≤ 2 * K * R`.
  have hdist_of_hamm : ∀ {q y : L1 m}, l1GridCell m R j q = key → l1GridCell m R j y = key →
      hammingDist (Hamming.ofHamming (cellUnary m R j key q))
        (Hamming.ofHamming (cellUnary m R j key y)) ≤ (K + 1) * r →
      dist q y ≤ 2 * (K : ℝ) * R := by
    intro q y hq hy hhd
    have h1 := dist_le_of_cellUnary_hammingDist hm hR j hq hy hhd
    have h2 : ((((K + 1) * r : ℕ) : ℝ) + (m : ℝ)) * (R / (4 * (m : ℝ))) =
        ((5 * (K : ℝ) + 6) / 4) * R := by
      unfold r; push_cast
      field_simp [(by positivity : (m : ℝ) ≠ 0)]
      ring
    rw [h2] at h1
    have hK32r : (32 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK32
    have h3 : (5 * (K : ℝ) + 6) / 4 ≤ 2 * (K : ℝ) := by linarith only [hK32r]
    exact h1.trans (mul_le_mul_of_nonneg_right h3 hR.le)
  unfold cellFixedScaleANN
  dsimp only
  set uMap : L1 m → HammingCube D := cellUnary m R j key
  set U : Finset (HammingCube D) := S_cell.image uMap
  have hU_ne : U.Nonempty := hSc_ne.image uMap
  have hU_le_Sc : U.card ≤ S_cell.card := Finset.card_image_le
  have hU_le_n : U.card ≤ n := hU_le_Sc.trans hSc_n
  set rep : HammingCube D → L1 m := fun w =>
    if hw : w ∈ U then (Finset.mem_image.1 hw).choose else hSc_ne.choose
  have hrep_mem : ∀ w, rep w ∈ S_cell := fun w => by
    dsimp only [rep]
    split_ifs with hw
    · exact (Finset.mem_image.1 hw).choose_spec.1
    · exact hSc_ne.choose_spec
  have hrep_map : ∀ w ∈ U, uMap (rep w) = w := fun w hw => by
    dsimp only [rep]
    rw [dite_eq_left_of_eq_true (eq_true hw)]
    exact (Finset.mem_image.1 hw).choose_spec.2
  split_ifs with hU16 hKrD
  · -- Case 3: `16 ≤ U.card` and `K * r < D`
    set k := dimRedTargetDim U.card
    set M := dimRedNumMats D U.card r K
    set A := hammingDimRedFamily U r K
    have hM_pos : 0 < M := dimRedNumMats_pos D U.card r K
    have hU_pos : (0 : ℝ) < (U.card : ℝ) := by positivity
    have hU_le_Sc_r : (U.card : ℝ) ≤ (S_cell.card : ℝ) := by exact_mod_cast hU_le_Sc
    have hU_le_n_r : (U.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hU_le_n
    have hlogU_le : Real.logb 2 U.card ≤ logN :=
      Real.logb_le_logb_of_le (by norm_num) hU_pos hU_le_n_r
    have hlogU_ge4 : (4 : ℝ) ≤ Real.logb 2 U.card := by
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hU_pos]
      norm_num; exact hU16
    have hlogLogU_le : Real.logb 2 (Real.logb 2 U.card) ≤ Real.logb 2 logN :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith only [hlogU_ge4]) hlogU_le
    have hk_leU : (k : ℝ) ≤ 48 * Real.logb 2 U.card := dimRedTargetDim_le hU16
    have hk_leN : (k : ℝ) ≤ 48 * logN := hk_leU.trans (by linarith only [hlogU_le])
    have hM_le : (M : ℝ) ≤ 130 * (m : ℝ) ^ 3 * (logM + 1) := by
      have h1 := dimRedNumMats_le (D := D) (n := U.card) (r := r) (K := K) hU16 (by omega) hK32 hKrD
      have hmul := mul_le_mul hD_le hlogD_le (by positivity) (by positivity)
      have h2 : (2 : ℝ) ≤ 2 * (m : ℝ) ^ 3 * (logM + 1) := by
        have hm3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
        nlinarith only [hm3, hlogM_nn]
      linarith only [h1, hmul, h2]
    have hsub_spec : ∀ t : Fin M,
        let Q : Finset (HammingCube k) := U.image (applyGF2Mat (A t))
        have hQ_ne : Q.Nonempty := hU_ne.image _
        have hQ_le : Q.card ≤ U.card := Finset.card_image_le
        let ds := hammingDetANNOfLe U.card hU16 Q hQ_ne hQ_le hε0
        let cU := min (1000 * (48 : ℝ) * ε⁻¹ ^ 2 * Real.logb 2 (Real.logb 2 U.card))
          (1000 * (48 : ℝ) * (Real.logb 2 U.card) ^ 2)
        ds.IsApprox cU ∧
        (∀ z : HammingCube k, ((ds.query z).steps : ℝ) ≤ 40000 * logN) ∧
        (ds.space : ℝ) ≤ 40000 * ε⁻¹ * (S_cell.card : ℝ) * (n : ℝ) ^ ε * logN ∧
        (ds.prepSteps : ℝ) ≤ 8 * 10 ^ 6 * (n : ℝ) ^ 8 := by
      intro t
      have hlog48 : Real.logb 2 (48 : ℝ) ≤ 6 := by
        have h1 : Real.logb 2 (48 : ℝ) ≤ Real.logb 2 (64 : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
        have h64 : Real.logb 2 (64 : ℝ) = 6 := by
          rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one (by norm_num)]; norm_num
        linarith only [h1, h64]
      obtain ⟨ha, hq, hs, hp⟩ := lem_det_NNS_of_le (C := 48) (by norm_num) hU16
        (U.image (applyGF2Mat (A t))) (hU_ne.image _) Finset.card_image_le hk_leU hε0 hε1
      refine ⟨ha, ?_, ?_, ?_⟩
      · intro z
        have h1 := hq z
        have h2 : 100 * (48 : ℝ) * (1 + Real.logb 2 48) * Real.logb 2 U.card ≤
            40000 * logN := by
          have ha1 : 100 * (48 : ℝ) * (1 + Real.logb 2 48) ≤ 40000 := by linarith only [hlog48]
          nlinarith only [ha1, hlogU_le, hlogU_ge4]
        exact h1.trans h2
      · have hQ_le_Sc : ((U.image (applyGF2Mat (A t))).card : ℝ) ≤ (S_cell.card : ℝ) := by
          exact_mod_cast (Finset.card_image_le.trans hU_le_Sc)
        have hUeps : (U.card : ℝ) ^ ε ≤ (n : ℝ) ^ ε :=
          Real.rpow_le_rpow hU_pos.le hU_le_n_r hε0.le
        have hprod : ((U.image (applyGF2Mat (A t))).card : ℝ) * (U.card : ℝ) ^ ε *
            Real.logb 2 U.card ≤ (S_cell.card : ℝ) * (n : ℝ) ^ ε * logN := by
          have h1 : ((U.image (applyGF2Mat (A t))).card : ℝ) * (U.card : ℝ) ^ ε ≤
              (S_cell.card : ℝ) * (n : ℝ) ^ ε :=
            mul_le_mul hQ_le_Sc hUeps (by positivity) (by positivity)
          exact mul_le_mul h1 hlogU_le (by positivity) (by positivity)
        have hc : 100 * (48 : ℝ) * (1 + Real.logb 2 48) ≤ 40000 := by linarith only [hlog48]
        have h2 : 100 * (48 : ℝ) * (1 + Real.logb 2 48) * ε⁻¹ *
            ((U.image (applyGF2Mat (A t))).card : ℝ) * (U.card : ℝ) ^ ε * Real.logb 2 U.card ≤
            40000 * ε⁻¹ * (S_cell.card : ℝ) * (n : ℝ) ^ ε * logN := by
          have h3 := mul_le_mul_of_nonneg_right hc (inv_nonneg.2 hε0.le)
          have h4 := mul_le_mul h3 hprod (by positivity) (by positivity)
          linarith only [h4]
        exact hs.trans h2
      · have hU8 : (U.card : ℝ) ^ 8 ≤ (n : ℝ) ^ 8 := pow_le_pow_left₀ hU_pos.le hU_le_n_r 8
        have hc : 400 * (48 : ℝ) ^ 2 * (1 + Real.logb 2 48) ≤ 8 * 10 ^ 6 := by
          linarith only [hlog48]
        exact hp.trans (mul_le_mul hc hU8 (by positivity) (by positivity))
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Soundness
      intro q hq x hx hqx
      set cU : ℝ := min (1000 * (48 : ℝ) * ε⁻¹ ^ 2 * Real.logb 2 (Real.logb 2 U.card))
        (1000 * (48 : ℝ) * (Real.logb 2 U.card) ^ 2)
      have hcU_ge1 : 1 ≤ cU := by
        refine le_min ?_ ?_
        · have hll : (2 : ℝ) ≤ Real.logb 2 (Real.logb 2 U.card) := by
            rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith only [hlogU_ge4])]
            norm_num; exact hlogU_ge4
          have hε2 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ hεinv_gt1.le
          have hmul : (1 : ℝ) ≤ ε⁻¹ ^ 2 * Real.logb 2 (Real.logb 2 U.card) :=
            one_le_mul_of_one_le_of_one_le hε2 (by linarith only [hll])
          linarith only [hmul]
        · have hsq : (1 : ℝ) ≤ (Real.logb 2 U.card) ^ 2 :=
            one_le_pow₀ (by linarith only [hlogU_ge4])
          linarith only [hsq]
      have hcU_le_base : cU ≤ detNNSApproxBase n ε := by
        refine le_detNNSApproxBase ?_ ?_
        · exact (min_le_left _ _).trans (by
            have h := mul_le_mul_of_nonneg_left hlogLogU_le (by positivity : (0 : ℝ) ≤
              48000 * ε⁻¹ ^ 2)
            linarith only [h])
        · exact (min_le_right _ _).trans (by
            have hsq : (Real.logb 2 U.card) ^ 2 ≤ logN ^ 2 :=
              pow_le_pow_left₀ (by linarith only [hlogU_ge4]) hlogU_le 2
            linarith only [hsq])
      have hKcU : 32 * cU ≤ (K : ℝ) :=
        (by linarith only [hcU_le_base] : 32 * cU ≤ 32 * detNNSApproxBase n ε).trans
          (le_detNNSFactor n ε)
      have hux_mem : uMap x ∈ U := Finset.mem_image.2 ⟨x, hx, rfl⟩
      have hux_dist : hammingDist (Hamming.ofHamming (uMap q)) (Hamming.ofHamming (uMap x)) ≤ r :=
        cellUnary_hammingDist_le hm hR j hq (hcell x hx) hqx
      obtain ⟨t, ht_hit⟩ := hammingDimRed_fixedScale_hit U hU16 (by omega) hcU_ge1 hK32 hKcU hKrD
        hux_mem hux_dist
      set Q : Finset (HammingCube k) := U.image (applyGF2Mat (A t))
      set ds := hammingDetANNOfLe U.card hU16 Q (hU_ne.image _) Finset.card_image_le hε0
      set zq : HammingCube k := applyGF2Mat (A t) (uMap q)
      set ans : HammingCube k := (ds.query zq).val
      have hans_mem : ans ∈ Q := ds.query_mem zq
      set w : HammingCube D := (Finset.mem_image.1 hans_mem).choose
      have hw_mem : w ∈ U := (Finset.mem_image.1 hans_mem).choose_spec.1
      have hw_eq : applyGF2Mat (A t) w = ans := (Finset.mem_image.1 hans_mem).choose_spec.2
      have happrox := (DetANN.isApprox_iff.1 (hsub_spec t).1) zq
        (applyGF2Mat (A t) (uMap x)) (Finset.mem_image.2 ⟨uMap x, hux_mem, rfl⟩)
      simp only [dist_hamming_eq] at happrox
      have hhd_w : hammingDist (Hamming.ofHamming (uMap q)) (Hamming.ofHamming w) ≤ (K + 1) * r :=
        ht_hit w hw_mem (by rwa [hw_eq])
      have hrep_dist : dist q (rep w) ≤ 2 * (K : ℝ) * R := by
        apply hdist_of_hamm hq (hcell (rep w) (hrep_mem w))
        rwa [hrep_map w hw_mem]
      -- The `argminTimedL1` over all `t : Fin M` achieves `≤ dist q (rep w)`.
      have hle_t := argminTimedL1_le q
        ((List.finRange M).map (fun s : Fin M =>
          Timed.bind (Timed.tick (k * D + D) (applyGF2Mat (A s) (uMap q))) (fun z =>
            Timed.bind ((hammingDetANNOfLe U.card hU16 (U.image (applyGF2Mat (A s)))
              (hU_ne.image _) Finset.card_image_le hε0).query z) (fun a =>
              Timed.tick (m + 1) (rep (if ha : a ∈ U.image (applyGF2Mat (A s)) then
                (Finset.mem_image.1 ha).choose else hU_ne.choose))))))
        (List.length_pos_iff_ne_nil.1 (by simp [hM_pos]))
        (Timed.bind (Timed.tick (k * D + D) (applyGF2Mat (A t) (uMap q))) (fun z =>
          Timed.bind ((hammingDetANNOfLe U.card hU16 (U.image (applyGF2Mat (A t)))
            (hU_ne.image _) Finset.card_image_le hε0).query z) (fun a =>
            Timed.tick (m + 1) (rep (if ha : a ∈ U.image (applyGF2Mat (A t)) then
              (Finset.mem_image.1 ha).choose else hU_ne.choose)))))
        (List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩)
      have hval_t : (Timed.bind (Timed.tick (k * D + D) (applyGF2Mat (A t) (uMap q))) (fun z =>
          Timed.bind ((hammingDetANNOfLe U.card hU16 (U.image (applyGF2Mat (A t)))
            (hU_ne.image _) Finset.card_image_le hε0).query z) (fun a =>
            Timed.tick (m + 1) (rep (if ha : a ∈ U.image (applyGF2Mat (A t)) then
              (Finset.mem_image.1 ha).choose else hU_ne.choose))))).val = rep w := by
        simp only [Timed.bind_val, Timed.tick_val]
        rw [dite_eq_left_of_eq_true (eq_true hans_mem)]
      rw [hval_t] at hle_t
      exact hle_t.trans hrep_dist
    · -- Query time bound
      intro q
      set B : ℕ := k * D + D + Nat.floor (40000 * logN) + 1 + m + 1
      have hsteps_each : ∀ t : Fin M,
          (Timed.bind (Timed.tick (k * D + D) (applyGF2Mat (A t) (uMap q))) (fun z =>
            Timed.bind ((hammingDetANNOfLe U.card hU16 (U.image (applyGF2Mat (A t)))
              (hU_ne.image _) Finset.card_image_le hε0).query z) (fun a =>
              Timed.tick (m + 1) (rep (if ha : a ∈ U.image (applyGF2Mat (A t)) then
                (Finset.mem_image.1 ha).choose else hU_ne.choose))))).steps ≤ B := by
        intro t
        simp only [Timed.bind_steps, Timed.tick_steps, Timed.tick_val]
        have hq_t := (hsub_spec t).2.1 (applyGF2Mat (A t) (uMap q))
        have hq_nat : ((hammingDetANNOfLe U.card hU16 (U.image (applyGF2Mat (A t)))
            (hU_ne.image _) Finset.card_image_le hε0).query
            (applyGF2Mat (A t) (uMap q))).steps ≤ Nat.floor (40000 * logN) :=
          Nat.le_floor hq_t
        omega
      have htot := (argminTimedL1_steps_le q B
        ((List.finRange M).map (fun s : Fin M =>
          Timed.bind (Timed.tick (k * D + D) (applyGF2Mat (A s) (uMap q))) (fun z =>
            Timed.bind ((hammingDetANNOfLe U.card hU16 (U.image (applyGF2Mat (A s)))
              (hU_ne.image _) Finset.card_image_le hε0).query z) (fun a =>
              Timed.tick (m + 1) (rep (if ha : a ∈ U.image (applyGF2Mat (A s)) then
                (Finset.mem_image.1 ha).choose else hU_ne.choose))))))
        (List.length_pos_iff_ne_nil.1 (by simp [hM_pos]))
        (fun x hx => by obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx; exact hsteps_each t)).trans_eq
        (by rw [List.length_map, List.length_finRange])
      have htot_r := (Nat.cast_le (α := ℝ)).2 htot
      push_cast at htot_r
      have hB_le : (B : ℝ) + 2 * (m : ℝ) + 1 ≤ 50000 * (m : ℝ) ^ 3 * logN := by
        have hfl : (Nat.floor (40000 * logN) : ℝ) ≤ 40000 * logN := Nat.floor_le (by positivity)
        have hkD : (k : ℝ) * (D : ℝ) ≤ 768 * (m : ℝ) ^ 3 * logN := by
          have := mul_le_mul hk_leN hD_le (by positivity) (by positivity)
          linarith only [this]
        have hm3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
        have hm_le_m3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
          calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (m : ℝ) ^ 3 := pow_le_pow_right₀ hm1 (by omega)
        have hm3_logN : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 * logN :=
          le_mul_of_one_le_right (by positivity) (by linarith only [hlogN_ge4])
        have hlogN_m3 : logN ≤ (m : ℝ) ^ 3 * logN :=
          le_mul_of_one_le_left (by linarith only [hlogN_ge4]) hm3
        have hBcast : (B : ℝ) = (k : ℝ) * (D : ℝ) + (D : ℝ) +
            (Nat.floor (40000 * logN) : ℝ) + 1 + (m : ℝ) + 1 := by
          unfold B; push_cast; ring
        rw [hBcast]
        linarith only [hkD, hD_le, hfl, hm3, hm_le_m3, hm3_logN, hlogN_m3]
      have hmul := mul_le_mul hM_le hB_le (by positivity) (by positivity)
      have hfinal : (130 * (m : ℝ) ^ 3 * (logM + 1)) * (50000 * (m : ℝ) ^ 3 * logN) ≤
          10 ^ 7 * (m : ℝ) ^ 6 * (logM + 1) * logN := by
        have hpos : 0 ≤ (m : ℝ) ^ 6 * (logM + 1) * logN := by positivity
        linarith only [hpos]
      exact htot_r.trans (hmul.trans hfinal)
    · -- Space bound
      exact (cellFixedScaleANN_case3_space_prep hm hn (Finset.card_pos.2 hU_ne) hU_le_Sc hSc_n
        hε0 hε1 hD_le hk_leN hM_le _ _ _
        (fun _ => Finset.card_image_le.trans hU_le_Sc)
        (fun t => (hsub_spec t).2.2.1) (fun t => (hsub_spec t).2.2.2)).1
    · -- Prep bound
      exact (cellFixedScaleANN_case3_space_prep hm hn (Finset.card_pos.2 hU_ne) hU_le_Sc hSc_n
        hε0 hε1 hD_le hk_leN hM_le _ (fun t => (U.image (applyGF2Mat (A t))).card) _
        (fun _ => Finset.card_image_le.trans hU_le_Sc)
        (fun t => (hsub_spec t).2.2.1) (fun t => (hsub_spec t).2.2.2)).2
  · -- Case 2: `16 ≤ U.card` and `D ≤ K * r`
    push Not at hKrD
    have hm6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ hm1
    have hm_m6 : (m : ℝ) ≤ (m : ℝ) ^ 6 := by
      calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (m : ℝ) ^ 6 := pow_le_pow_right₀ hm1 (by omega)
    have hm7 : (1 : ℝ) ≤ (m : ℝ) ^ 7 := one_le_pow₀ hm1
    have hm_m7 : (m : ℝ) ≤ (m : ℝ) ^ 7 := by
      calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (m : ℝ) ^ 7 := pow_le_pow_right₀ hm1 (by omega)
    have hn8 : (1 : ℝ) ≤ (n : ℝ) ^ 8 := one_le_pow₀ (by linarith only [hn16])
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq _ _ _
      simp only [Timed.tick_val]
      apply hdist_of_hamm hq (hcell hSc_ne.choose hSc_ne.choose_spec)
      have hleD : hammingDist (Hamming.ofHamming (uMap q))
          (Hamming.ofHamming (uMap hSc_ne.choose)) ≤ D := by
        simpa using hammingDist_le_card_fintype (x := Hamming.ofHamming (uMap q))
          (y := Hamming.ofHamming (uMap hSc_ne.choose))
      have hKr_le : K * r ≤ (K + 1) * r := Nat.mul_le_mul_right r (Nat.le_succ K)
      exact hleD.trans (hKrD.trans hKr_le)
    · intro q
      simp only [Timed.tick_steps, Nat.cast_one]
      have ha : (1 : ℝ) ≤ (m : ℝ) ^ 6 * (logM + 1) :=
        one_le_mul_of_one_le_of_one_le hm6 (by linarith only [hlogM_nn])
      have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 6 * (logM + 1) * logN :=
        one_le_mul_of_one_le_of_one_le ha (by linarith only [hlogN_ge4])
      linarith only [h1]
    · simp only [Nat.cast_add, Nat.cast_one]
      have h1a : (1 : ℝ) ≤ (logM + 1) * ε⁻¹ :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hlogM_nn]) (le_of_lt hεinv_gt1)
      have h2a : (1 : ℝ) ≤ (S_cell.card : ℝ) * (n : ℝ) ^ ε :=
        one_le_mul_of_one_le_of_one_le hSc_pos hneps_ge1
      have hfac : (1 : ℝ) ≤ (logM + 1) * ε⁻¹ * (S_cell.card : ℝ) * (n : ℝ) ^ ε * logN := by
        have h12 := one_le_mul_of_one_le_of_one_le h1a h2a
        have h123 := one_le_mul_of_one_le_of_one_le h12 (by linarith only [hlogN_ge4])
        linarith only [h123]
      have h1 : (m : ℝ) + 1 ≤ 2 * (m : ℝ) ^ 6 := by linarith only [hm6, hm_m6]
      have h2 := mul_le_mul h1 hfac (by positivity) (by positivity)
      have hpos : 0 ≤ (m : ℝ) ^ 6 * (logM + 1) * ε⁻¹ * (S_cell.card : ℝ) * (n : ℝ) ^ ε * logN := by
        positivity
      linarith only [h2, hpos]
    · simp only [Nat.cast_add, Nat.cast_one]
      have hm7n8 : (1 : ℝ) ≤ (m : ℝ) ^ 7 * (n : ℝ) ^ 8 := one_le_mul_of_one_le_of_one_le hm7 hn8
      have hmm7 : (m : ℝ) ≤ (m : ℝ) ^ 7 * (n : ℝ) ^ 8 :=
        hm_m7.trans (le_mul_of_one_le_right (by positivity) hn8)
      linarith only [hm7n8, hmm7]
  · -- Case 1: `U.card < 16`
    push Not at hU16
    have hU_le15 : U.card ≤ 15 := by change U.card < 16 at hU16; omega
    have hm6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ hm1
    have hm_m6 : (m : ℝ) ≤ (m : ℝ) ^ 6 := by
      calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (m : ℝ) ^ 6 := pow_le_pow_right₀ hm1 (by omega)
    have hm7 : (1 : ℝ) ≤ (m : ℝ) ^ 7 := one_le_pow₀ hm1
    have hm_m7 : (m : ℝ) ≤ (m : ℝ) ^ 7 := by
      calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (m : ℝ) ^ 7 := pow_le_pow_right₀ hm1 (by omega)
    have hn8 : (1 : ℝ) ≤ (n : ℝ) ^ 8 := one_le_pow₀ (by linarith only [hn16])
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq x hx hqx
      have hux_mem : uMap x ∈ U := Finset.mem_image.2 ⟨x, hx, rfl⟩
      have hux_hd : hammingDist (Hamming.ofHamming (uMap q)) (Hamming.ofHamming (uMap x)) ≤ r :=
        cellUnary_hammingDist_le hm hR j hq (hcell x hx) hqx
      have hrep_dist : dist q (rep (uMap x)) ≤ 2 * (K : ℝ) * R := by
        apply hdist_of_hamm hq (hcell (rep (uMap x)) (hrep_mem (uMap x)))
        rw [hrep_map (uMap x) hux_mem]
        exact hux_hd.trans (Nat.le_mul_of_pos_left r (by omega))
      have hmem_c : Timed.tick (m + 1) (rep (uMap x)) ∈
          (U.toList.map rep).map (fun p => Timed.tick (m + 1) p) :=
        List.mem_map.2 ⟨rep (uMap x), List.mem_map.2 ⟨uMap x, Finset.mem_toList.2 hux_mem, rfl⟩,
          rfl⟩
      have hle := argminTimedL1_le q _ (by simp [hU_ne.ne_empty]) _ hmem_c
      simp only [Timed.tick_val] at hle
      exact hle.trans hrep_dist
    · intro q
      have hst := (argminTimedL1_steps_le q (m + 1)
        ((U.toList.map rep).map (fun p => Timed.tick (m + 1) p))
        (by simp [hU_ne.ne_empty])
        (fun x hx => by obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx; simp)).trans_eq
        (by rw [List.length_map, List.length_map, Finset.length_toList])
      have hst_r := (Nat.cast_le (α := ℝ)).2 hst
      push_cast at hst_r
      have hU15r : (U.card : ℝ) ≤ 15 := by exact_mod_cast hU_le15
      have h1a : (U.card : ℝ) * (3 * (m : ℝ) + 2) ≤ 15 * (5 * (m : ℝ) ^ 6) :=
        mul_le_mul hU15r (by linarith only [hm6, hm_m6]) (by positivity) (by positivity)
      have h2 : (1 : ℝ) ≤ (logM + 1) * logN :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hlogM_nn]) (by linarith only [hlogN_ge4])
      have h3 := mul_le_mul (show (U.card : ℝ) * (3 * (m : ℝ) + 2) ≤ 75 * (m : ℝ) ^ 6 by
        linarith only [h1a]) h2 (by positivity) (by positivity)
      have hpos : 0 ≤ (m : ℝ) ^ 6 * (logM + 1) * logN := by positivity
      exact hst_r.trans (by linarith only [h3, hpos])
    · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      have hU15r : (U.card : ℝ) ≤ 15 := by exact_mod_cast hU_le15
      have hUm : (U.card : ℝ) * (m : ℝ) ≤ 15 * (m : ℝ) ^ 6 :=
        mul_le_mul hU15r hm_m6 (by positivity) (by positivity)
      have h1 : (U.card : ℝ) * (m : ℝ) + 1 ≤ 16 * (m : ℝ) ^ 6 := by linarith only [hUm, hm6]
      have h1a : (1 : ℝ) ≤ (logM + 1) * ε⁻¹ :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hlogM_nn]) (le_of_lt hεinv_gt1)
      have h2a : (1 : ℝ) ≤ (S_cell.card : ℝ) * (n : ℝ) ^ ε :=
        one_le_mul_of_one_le_of_one_le hSc_pos hneps_ge1
      have hfac : (1 : ℝ) ≤ (logM + 1) * ε⁻¹ * (S_cell.card : ℝ) * (n : ℝ) ^ ε * logN := by
        have h12 := one_le_mul_of_one_le_of_one_le h1a h2a
        have h123 := one_le_mul_of_one_le_of_one_le h12 (by linarith only [hlogN_ge4])
        linarith only [h123]
      have h2 := mul_le_mul h1 hfac (by positivity) (by positivity)
      have hpos : 0 ≤ (m : ℝ) ^ 6 * (logM + 1) * ε⁻¹ * (S_cell.card : ℝ) * (n : ℝ) ^ ε * logN := by
        positivity
      linarith only [h2, hpos]
    · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      have hU15r : (U.card : ℝ) ≤ 15 := by exact_mod_cast hU_le15
      have hUm : (U.card : ℝ) * (m : ℝ) ≤ 15 * (m : ℝ) ^ 7 :=
        mul_le_mul hU15r hm_m7 (by positivity) (by positivity)
      have h1 : (U.card : ℝ) * (m : ℝ) + 1 ≤ 16 * (m : ℝ) ^ 7 := by linarith only [hUm, hm7]
      have h2 : (m : ℝ) ^ 7 ≤ (m : ℝ) ^ 7 * (n : ℝ) ^ 8 :=
        le_mul_of_one_le_right (by positivity) hn8
      have hpos : 0 ≤ (m : ℝ) ^ 7 * (n : ℝ) ^ 8 := by positivity
      change (U.card : ℝ) * (m : ℝ) + 1 ≤ _
      linarith only [h1, h2, hpos]

/-! ### Complete fixed-scale `(2 K, R)`-ANN in $\ell_1^m$ -/

private local instance instIsTransKeyLexLE {m : ℕ} : IsTrans (Fin m → ℤ) keyLexLE :=
  ⟨fun _ _ _ => keyLexLE_trans⟩

private local instance instAntisymmKeyLexLE {m : ℕ} : Std.Antisymm (keyLexLE (m := m)) :=
  ⟨fun _ _ => keyLexLE_antisymm⟩

private local instance instTotalKeyLexLE {m : ℕ} : Std.Total (keyLexLE (m := m)) :=
  ⟨keyLexLE_total⟩

/-- Complete deterministic fixed-scale ANN on a nonempty subset `S ⊆ L1 m` (`|S| ≤ n`) at scale
`R > 0`, combining `m + 1` Chan shifted grids with sorted-array binary search and per-cell
unary + Hamming-dimension-reduced ANN structures. -/
noncomputable def l1FixedScaleANN {m : ℕ} (n : ℕ) (S : Finset (L1 m)) (hSne : S.Nonempty)
    {R : ℝ} {ε : ℝ} (hε0 : 0 < ε) : L1FixedScaleANN S := by
  classical
  let shiftDS : Fin (m + 1) → L1FixedScaleANN S := fun j =>
    let keySet : Finset (Fin m → ℤ) := S.image (l1GridCell m R j)
    let keys : List (Fin m → ℤ) := keySet.sort keyLexLE
    have hkeys_len : keys.length = keySet.card := Finset.length_sort keyLexLE
    have hkeys_pos : 0 < keys.length := by
      rw [hkeys_len]; exact Finset.card_pos.2 (hSne.image _)
    let cellSet : Fin keys.length → Finset (L1 m) := fun idx =>
      S.filter (fun x => l1GridCell m R j x = keys[idx])
    have hcell_ne : ∀ idx : Fin keys.length, (cellSet idx).Nonempty := fun idx => by
      have hmem : keys[idx] ∈ keySet := (Finset.mem_sort keyLexLE).1 (List.getElem_mem idx.isLt)
      obtain ⟨x, hxS, hxeq⟩ := Finset.mem_image.1 hmem
      exact ⟨x, Finset.mem_filter.2 ⟨hxS, hxeq⟩⟩
    let cellDS : ∀ idx : Fin keys.length, L1FixedScaleANN (cellSet idx) := fun idx =>
      cellFixedScaleANN n (cellSet idx) (hcell_ne idx) (R := R) j keys[idx] hε0
    { space := keys.length * m + ∑ idx : Fin keys.length, (cellDS idx).space
      prepSteps := S.card ^ 2 * m + ∑ idx : Fin keys.length, (cellDS idx).prepSteps
      query := fun q =>
        let qKey := l1GridCell m R j q
        Timed.bind (Timed.tick (m + 1) qKey) (fun kq =>
          Timed.bind (keyBinSearch keys kq 0 (keys.length - 1) (by omega)) (fun opt =>
            match opt with
            | some idx => (cellDS idx).query q
            | none => Timed.tick 1 hSne.choose))
      query_mem := fun q => by
        simp only [Timed.bind_val, Timed.tick_val]
        cases hopt : (keyBinSearch keys (l1GridCell m R j q) 0 (keys.length - 1) (by omega)).val
          with
        | none => exact hSne.choose_spec
        | some idx => exact (Finset.mem_filter.1 ((cellDS idx).query_mem q)).1 }
  exact
    { space := ∑ j : Fin (m + 1), (shiftDS j).space
      prepSteps := ∑ j : Fin (m + 1), (shiftDS j).prepSteps
      query := fun q =>
        let cands : List (Timed (L1 m)) :=
          (List.finRange (m + 1)).map (fun j => (shiftDS j).query q)
        have hc_ne : cands ≠ [] := List.length_pos_iff_ne_nil.1 (by simp [cands])
        argminTimedL1 q cands hc_ne
      query_mem := fun q => by
        apply argminTimedL1_mem
        intro x hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
        exact (shiftDS j).query_mem q }

/-- Main specification of `l1FixedScaleANN`: achieves fixed-scale `(2 K, R)`-soundness,
query time `≤ 3 * 10^7 * m^7 * (log_2 m + 1) * log_2 n` (independent of `ε`),
space linear in `S.card * n^ε`, and preprocessing time `≤ 4 * 10^10 * m^8 * n^9`. -/
theorem l1FixedScaleANN_spec {m n : ℕ} (hm : 1 ≤ m) (hn : 16 ≤ n)
    (S : Finset (L1 m)) (hSne : S.Nonempty) (hSn : S.card ≤ n)
    {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ds := l1FixedScaleANN n S hSne (R := R) hε0
    let logN := Real.logb 2 (n : ℝ)
    ds.IsSound (2 * (detNNSFactor n ε : ℝ)) R ∧
    (∀ q : L1 m, ((ds.query q).steps : ℝ) ≤
      3 * 10 ^ 7 * (m : ℝ) ^ 7 * (Real.logb 2 m + 1) * logN) ∧
    (ds.space : ℝ) ≤
      4 * 10 ^ 7 * (m : ℝ) ^ 7 * (Real.logb 2 m + 1) * ε⁻¹ * (S.card : ℝ) * (n : ℝ) ^ ε * logN ∧
    (ds.prepSteps : ℝ) ≤
      4 * 10 ^ 10 * (m : ℝ) ^ 8 * (n : ℝ) ^ 9 := by
  classical
  set logN : ℝ := Real.logb 2 (n : ℝ)
  set logM : ℝ := Real.logb 2 (m : ℝ)
  obtain ⟨hm1, hlogM_nn, hn16, hn_pos, hlogN_ge4, hεinv_gt1, hneps_ge1⟩ :=
    l1_ann_param_bounds hm hn hε0 hε1
  have hS_pos : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.Nonempty.card_pos hSne
  have hS_le_n : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
  unfold l1FixedScaleANN
  dsimp only
  -- Helper per-shift bounds.
  have hshift_bounds : ∀ j : Fin (m + 1),
      let keySet : Finset (Fin m → ℤ) := S.image (l1GridCell m R j)
      let keys : List (Fin m → ℤ) := keySet.sort keyLexLE
      have hkeys_len : keys.length = keySet.card := Finset.length_sort keyLexLE
      have hkeys_pos : 0 < keys.length := by rw [hkeys_len]; exact Finset.card_pos.2 (hSne.image _)
      let cellSet : Fin keys.length → Finset (L1 m) := fun idx =>
        S.filter (fun x => l1GridCell m R j x = keys[idx])
      have hcell_ne : ∀ idx : Fin keys.length, (cellSet idx).Nonempty := fun idx => by
        have hmem : keys[idx] ∈ keySet := (Finset.mem_sort keyLexLE).1 (List.getElem_mem idx.isLt)
        obtain ⟨x, hxS, hxeq⟩ := Finset.mem_image.1 hmem
        exact ⟨x, Finset.mem_filter.2 ⟨hxS, hxeq⟩⟩
      let cellDS : ∀ idx : Fin keys.length, L1FixedScaleANN (cellSet idx) := fun idx =>
        cellFixedScaleANN n (cellSet idx) (hcell_ne idx) (R := R) j keys[idx] hε0
      (∀ q : L1 m, ∀ x ∈ S, dist q x ≤ R → l1GridCell m R j q = l1GridCell m R j x →
        dist q (Timed.bind (Timed.tick (m + 1) (l1GridCell m R j q)) (fun kq =>
          Timed.bind (keyBinSearch keys kq 0 (keys.length - 1) (by omega)) (fun opt =>
            match opt with
            | some idx => (cellDS idx).query q
            | none => Timed.tick 1 hSne.choose))).val ≤ 2 * (detNNSFactor n ε : ℝ) * R) ∧
      (∀ q : L1 m, ((Timed.bind (Timed.tick (m + 1) (l1GridCell m R j q)) (fun kq =>
          Timed.bind (keyBinSearch keys kq 0 (keys.length - 1) (by omega)) (fun opt =>
            match opt with
            | some idx => (cellDS idx).query q
            | none => Timed.tick 1 hSne.choose))).steps : ℝ) ≤
        11 * 10 ^ 6 * (m : ℝ) ^ 6 * (logM + 1) * logN) ∧
      ((keys.length * m + ∑ idx : Fin keys.length, (cellDS idx).space : ℕ) : ℝ) ≤
        2 * 10 ^ 7 * (m : ℝ) ^ 6 * (logM + 1) * ε⁻¹ * (S.card : ℝ) * (n : ℝ) ^ ε * logN ∧
      ((S.card ^ 2 * m + ∑ idx : Fin keys.length, (cellDS idx).prepSteps : ℕ) : ℝ) ≤
        2 * 10 ^ 10 * (m : ℝ) ^ 7 * (n : ℝ) ^ 9 := by
    intro j
    set keySet : Finset (Fin m → ℤ) := S.image (l1GridCell m R j)
    set keys : List (Fin m → ℤ) := keySet.sort keyLexLE
    have hkeys_len : keys.length = keySet.card := Finset.length_sort keyLexLE
    have hkeys_pos : 0 < keys.length := by rw [hkeys_len]; exact Finset.card_pos.2 (hSne.image _)
    have hkeys_le_S : keys.length ≤ S.card := by
      rw [hkeys_len]; exact Finset.card_image_le
    have hkeys_le_n : keys.length ≤ n := hkeys_le_S.trans hSn
    have hsort : keys.Pairwise keyLexLE := Finset.pairwise_sort keySet keyLexLE
    have hnodup : keys.Nodup := Finset.sort_nodup keySet keyLexLE
    let cellSet : Fin keys.length → Finset (L1 m) := fun idx =>
      S.filter (fun x => l1GridCell m R j x = keys[idx])
    have hcell_ne : ∀ idx : Fin keys.length, (cellSet idx).Nonempty := fun idx => by
      have hmem : keys[idx] ∈ keySet := (Finset.mem_sort keyLexLE).1 (List.getElem_mem idx.isLt)
      obtain ⟨x, hxS, hxeq⟩ := Finset.mem_image.1 hmem
      exact ⟨x, Finset.mem_filter.2 ⟨hxS, hxeq⟩⟩
    have hcell_sub : ∀ idx : Fin keys.length, cellSet idx ⊆ S := fun _ => Finset.filter_subset _ _
    have hcell_prop : ∀ idx : Fin keys.length, ∀ x ∈ cellSet idx,
        l1GridCell m R j x = keys[idx] := fun _ _ hx => (Finset.mem_filter.1 hx).2
    let cellDS : ∀ idx : Fin keys.length, L1FixedScaleANN (cellSet idx) := fun idx =>
      cellFixedScaleANN n (cellSet idx) (hcell_ne idx) (R := R) j keys[idx] hε0
    have hcell_spec : ∀ idx : Fin keys.length,
        (∀ q : L1 m, l1GridCell m R j q = keys[idx] → ∀ x ∈ cellSet idx, dist q x ≤ R →
          dist q ((cellDS idx).query q).val ≤ 2 * (detNNSFactor n ε : ℝ) * R) ∧
        (∀ q : L1 m, (((cellDS idx).query q).steps : ℝ) ≤
          10 ^ 7 * (m : ℝ) ^ 6 * (logM + 1) * logN) ∧
        ((cellDS idx).space : ℝ) ≤
          10 ^ 7 * (m : ℝ) ^ 6 * (logM + 1) * ε⁻¹ * ((cellSet idx).card : ℝ) * (n : ℝ) ^ ε * logN ∧
        ((cellDS idx).prepSteps : ℝ) ≤ 10 ^ 10 * (m : ℝ) ^ 7 * (n : ℝ) ^ 8 := fun idx =>
      cellFixedScaleANN_spec hm hn (cellSet idx) (hcell_ne idx)
        ((Finset.card_le_card (hcell_sub idx)).trans hSn) hR j keys[idx] (hcell_prop idx) hε0 hε1
    -- Sum of cell cardinalities equals `S.card` because cells partition `S`.
    have hcard_sum : ∑ idx : Fin keys.length, (cellSet idx).card = S.card := by
      have hdisj : ∀ a ∈ (Finset.univ : Finset (Fin keys.length)),
          ∀ b ∈ (Finset.univ : Finset (Fin keys.length)), a ≠ b →
          Disjoint (cellSet a) (cellSet b) := by
        intro a _ b _ hab
        rw [Finset.disjoint_left]
        intro x hxa hxb
        have ha_eq := (Finset.mem_filter.1 hxa).2
        have hb_eq := (Finset.mem_filter.1 hxb).2
        have heq_k : keys[a] = keys[b] := ha_eq.symm.trans hb_eq
        exact hab (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).1 heq_k))
      have hunion : Finset.univ.biUnion cellSet = S := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cellSet, Finset.mem_filter]
        constructor
        · rintro ⟨_, hxS, _⟩; exact hxS
        · intro hxS
          have hmem : l1GridCell m R j x ∈ keys :=
            (Finset.mem_sort keyLexLE).2 (Finset.mem_image.2 ⟨x, hxS, rfl⟩)
          obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 hmem
          exact ⟨⟨i, hi⟩, hxS, heq.symm⟩
      rw [← hunion, Finset.card_biUnion hdisj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Shift soundness
      intro q x hx hqx hsame
      simp only [Timed.bind_val, Timed.tick_val]
      have hmem_k : l1GridCell m R j q ∈ keys := by
        rw [hsame]
        exact (Finset.mem_sort keyLexLE).2 (Finset.mem_image.2 ⟨x, hx, rfl⟩)
      obtain ⟨i, hi, hieq⟩ := List.mem_iff_getElem.1 hmem_k
      have hbs := keyBinSearch_spec keys hsort (l1GridCell m R j q) 0 (keys.length - 1) (by omega)
      obtain ⟨idx, hidx⟩ := hbs.2 ⟨i, hi⟩ (Nat.zero_le _) (by omega) hieq
      have hkey_eq : keys[idx] = l1GridCell m R j q := hbs.1 idx hidx
      rw [hidx]
      have hx_cell : x ∈ cellSet idx := Finset.mem_filter.2 ⟨hx, hsame.symm.trans hkey_eq.symm⟩
      exact (hcell_spec idx).1 q hkey_eq.symm x hx_cell hqx
    · -- Shift query steps
      intro q
      simp only [Timed.bind_steps, Timed.tick_steps]
      have hbs_st := keyBinSearch_steps_le keys (l1GridCell m R j q) 0 (keys.length - 1) (by omega)
      have hbs_n : (keyBinSearch keys (l1GridCell m R j q) 0 (keys.length - 1) (by omega)).steps ≤
          (Nat.log 2 n + 2) * (m + 1) := by
        have hlen_le : keys.length - 1 + 1 - 0 ≤ n := by omega
        exact hbs_st.trans (Nat.mul_le_mul_right (m + 1) (Nat.add_le_add_right
          (Nat.log_mono_right hlen_le) 2))
      have hlog_n : (Nat.log 2 n : ℝ) ≤ logN := nat_log_two_le_logb (by omega)
      have hbs_r : ((keyBinSearch keys (l1GridCell m R j q) 0 (keys.length -
        1) (by omega)).steps : ℝ) ≤
          (logN + 2) * ((m : ℝ) + 1) := by
        have h1 : ((keyBinSearch keys (l1GridCell m R j q) 0 (keys.length -
          1) (by omega)).steps : ℝ) ≤
            ((Nat.log 2 n : ℝ) + 2) * ((m : ℝ) + 1) := by exact_mod_cast hbs_n
        have h2 := mul_le_mul_of_nonneg_right (by linarith : (Nat.log 2 n : ℝ) + 2 ≤ logN + 2)
          (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
        exact h1.trans h2
      have hmatch_le : ((match (keyBinSearch keys (l1GridCell m R j q) 0 (keys.length - 1)
            (by omega)).val with
          | some idx => (cellDS idx).query q
          | none => Timed.tick 1 hSne.choose).steps : ℝ) ≤
          10 ^ 7 * (m : ℝ) ^ 6 * (logM + 1) * logN := by
        cases hopt : (keyBinSearch keys (l1GridCell m R j q) 0 (keys.length - 1) (by omega)).val
          with
        | some idx => exact (hcell_spec idx).2.1 q
        | none =>
          simp only [Timed.tick_steps, Nat.cast_one]
          have hm6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ hm1
          have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 6 * (logM + 1) * logN := by
            have ha : (1 : ℝ) ≤ (m : ℝ) ^ 6 * (logM + 1) := by nlinarith
            nlinarith
          linarith
      have hhead_le : ((m : ℝ) + 1) + (logN + 2) * ((m : ℝ) + 1) ≤
          10 ^ 6 * (m : ℝ) ^ 6 * (logM + 1) * logN := by
        have hm6 : (m : ℝ) ≤ (m : ℝ) ^ 6 := by
          calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (m : ℝ) ^ 6 := pow_le_pow_right₀ hm1 (by omega)
        have h1 : (m : ℝ) + 1 ≤ 2 * (m : ℝ) ^ 6 := by nlinarith
        have h2 : logN + 3 ≤ 2 * logN := by linarith
        have h3 : ((m : ℝ) + 1) + (logN + 2) * ((m : ℝ) + 1) = (logN + 3) * ((m : ℝ) + 1) := by ring
        rw [h3]
        have h4 := mul_le_mul h2 h1 (by positivity) (by positivity)
        have h5 : 2 * logN * (2 * (m : ℝ) ^ 6) ≤ 4 * (m : ℝ) ^ 6 * (logM + 1) * logN := by
          have hpos : 0 ≤ 4 * (m : ℝ) ^ 6 * logN := by positivity
          nlinarith
        have hpos : 0 ≤ (m : ℝ) ^ 6 * (logM + 1) * logN := by positivity
        linarith
      simp only [Timed.tick_val, Nat.cast_add, Nat.cast_one]
      change ((m : ℝ) + 1) +
        (((keyBinSearch keys (l1GridCell m R j q) 0 (keys.length - 1) (by omega)).steps : ℝ) +
          ((match (keyBinSearch keys (l1GridCell m R j q) 0 (keys.length - 1) (by omega)).val with
            | some idx => (cellDS idx).query q
            | none => Timed.tick 1 hSne.choose).steps : ℝ)) ≤ _
      linarith only [hbs_r, hmatch_le, hhead_le]
    · -- Shift space
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
      have hcells_sp : ∑ idx : Fin keys.length, ((cellDS idx).space : ℝ) ≤
          10 ^ 7 * (m : ℝ) ^ 6 * (logM + 1) * ε⁻¹ * (S.card : ℝ) * (n : ℝ) ^ ε * logN := by
        calc ∑ idx : Fin keys.length, ((cellDS idx).space : ℝ)
            ≤ ∑ idx : Fin keys.length, (10 ^ 7 * (m : ℝ) ^ 6 * (logM + 1) * ε⁻¹ *
                ((cellSet idx).card : ℝ) * (n : ℝ) ^ ε * logN) :=
              Finset.sum_le_sum (fun idx _ => (hcell_spec idx).2.2.1)
          _ = (10 ^ 7 * (m : ℝ) ^ 6 * (logM + 1) * ε⁻¹ * (n : ℝ) ^ ε * logN) *
                (∑ idx : Fin keys.length, ((cellSet idx).card : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun idx _ => by ring)
          _ = 10 ^ 7 * (m : ℝ) ^ 6 * (logM + 1) * ε⁻¹ * (S.card : ℝ) * (n : ℝ) ^ ε * logN := by
              rw [← Nat.cast_sum, hcard_sum]; ring
      have hkeys_sp : (keys.length : ℝ) * (m : ℝ) ≤
          10 ^ 7 * (m : ℝ) ^ 6 * (logM + 1) * ε⁻¹ * (S.card : ℝ) * (n : ℝ) ^ ε * logN := by
        have hkS : (keys.length : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hkeys_le_S
        have hm6 : (m : ℝ) ≤ (m : ℝ) ^ 6 := by
          calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (m : ℝ) ^ 6 := pow_le_pow_right₀ hm1 (by omega)
        have h1 : (keys.length : ℝ) * (m : ℝ) ≤ (S.card : ℝ) * (m : ℝ) ^ 6 :=
          mul_le_mul hkS hm6 (by positivity) (by positivity)
        have hfac : (1 : ℝ) ≤ (logM + 1) * ε⁻¹ * (n : ℝ) ^ ε * logN := by
          have ha : (1 : ℝ) ≤ (logM + 1) * ε⁻¹ := by nlinarith
          have hb : (1 : ℝ) ≤ (n : ℝ) ^ ε * logN := by nlinarith
          nlinarith
        have h2 := mul_le_mul_of_nonneg_left hfac (by positivity : (0 : ℝ) ≤
          (S.card : ℝ) * (m : ℝ) ^ 6)
        have hpos : 0 ≤ (m : ℝ) ^ 6 * (logM + 1) * ε⁻¹ * (S.card : ℝ) * (n : ℝ) ^ ε * logN := by
          positivity
        linarith
      linarith
    · -- Shift prep
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum]
      have hcells_p : ∑ idx : Fin keys.length, ((cellDS idx).prepSteps : ℝ) ≤
          10 ^ 10 * (m : ℝ) ^ 7 * (n : ℝ) ^ 9 := by
        calc ∑ idx : Fin keys.length, ((cellDS idx).prepSteps : ℝ)
            ≤ ∑ _idx : Fin keys.length, (10 ^ 10 * (m : ℝ) ^ 7 * (n : ℝ) ^ 8) :=
              Finset.sum_le_sum (fun idx _ => (hcell_spec idx).2.2.2)
          _ = (keys.length : ℝ) * (10 ^ 10 * (m : ℝ) ^ 7 * (n : ℝ) ^ 8) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (10 ^ 10 * (m : ℝ) ^ 7 * (n : ℝ) ^ 8) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hkeys_le_n) (by positivity)
          _ = 10 ^ 10 * (m : ℝ) ^ 7 * (n : ℝ) ^ 9 := by ring
      have hsort_p : (S.card : ℝ) ^ 2 * (m : ℝ) ≤ 10 ^ 10 * (m : ℝ) ^ 7 * (n : ℝ) ^ 9 := by
        have hS2 : (S.card : ℝ) ^ 2 ≤ (n : ℝ) ^ 9 :=
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hS_le_n 2).trans
            (pow_le_pow_right₀ (by linarith) (by omega))
        have hm7 : (m : ℝ) ≤ (m : ℝ) ^ 7 := by
          calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (m : ℝ) ^ 7 := pow_le_pow_right₀ hm1 (by omega)
        have h1 := mul_le_mul hS2 hm7 (by positivity) (by positivity)
        have hpos : 0 ≤ (m : ℝ) ^ 7 * (n : ℝ) ^ 9 := by positivity
        linarith
      linarith
  -- Combine across all `m + 1 ≤ 2 * m` shifts.
  have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by push_cast; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Soundness
    intro q x hx hqx
    obtain ⟨j, hj⟩ := exists_l1GridCell_eq_of_dist_le hR hqx
    have hj_dist := (hshift_bounds j).1 q x hx hqx hj
    refine (argminTimedL1_le q _ _ _ ?_).trans hj_dist
    exact List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩
  · -- Query time
    intro q
    set B : ℕ := Nat.floor (11 * 10 ^ 6 * (m : ℝ) ^ 6 * (logM + 1) * logN)
    have hB_le : (B : ℝ) ≤ 11 * 10 ^ 6 * (m : ℝ) ^ 6 * (logM + 1) * logN :=
      Nat.floor_le (by positivity)
    have h2m1 : 2 * (m : ℝ) + 1 ≤ 4 * 10 ^ 6 * (m : ℝ) ^ 6 * (logM + 1) * logN := by
      have hm6 : (m : ℝ) ≤ (m : ℝ) ^ 6 := by
        calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (m : ℝ) ^ 6 := pow_le_pow_right₀ hm1 (by omega)
      have hfac : (1 : ℝ) ≤ (logM + 1) * logN :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hlogM_nn]) (by linarith only [hlogN_ge4])
      have h1 : 2 * (m : ℝ) + 1 ≤ 3 * (m : ℝ) ^ 6 := by linarith only [hm1, hm6]
      have h2 := mul_le_mul h1 hfac (by positivity) (by positivity)
      have hpos : 0 ≤ (m : ℝ) ^ 6 * (logM + 1) * logN := by positivity
      linarith only [h2, hpos]
    have hinner : (B : ℝ) + 2 * (m : ℝ) + 1 ≤ 15 * 10 ^ 6 * (m : ℝ) ^ 6 * (logM + 1) * logN := by
      linarith only [hB_le, h2m1]
    have hmul := mul_le_mul hm1_le hinner (by positivity) (by positivity)
    have hfinal : (2 * (m : ℝ)) * (15 * 10 ^ 6 * (m : ℝ) ^ 6 * (logM + 1) * logN) =
        3 * 10 ^ 7 * (m : ℝ) ^ 7 * (logM + 1) * logN := by ring
    refine ((Nat.cast_le (α := ℝ)).2 ((argminTimedL1_steps_le q B _ _ ?_).trans_eq
      (by rw [List.length_map, List.length_finRange]))).trans ?_
    · intro t ht
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 ht
      exact Nat.le_floor ((hshift_bounds j).2.1 q)
    · push_cast
      push_cast at hmul
      exact hmul.trans hfinal.le
  · -- Space
    rw [Nat.cast_sum]
    calc ∑ j : Fin (m + 1), _
        ≤ ∑ _j : Fin (m + 1), (2 * 10 ^ 7 * (m : ℝ) ^ 6 * (logM + 1) * ε⁻¹ * (S.card : ℝ) *
            (n : ℝ) ^ ε * logN) :=
          Finset.sum_le_sum (fun j _ => (hshift_bounds j).2.2.1)
      _ = ((m + 1 : ℕ) : ℝ) * (2 * 10 ^ 7 * (m : ℝ) ^ 6 * (logM + 1) * ε⁻¹ * (S.card : ℝ) *
            (n : ℝ) ^ ε * logN) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (2 * (m : ℝ)) * (2 * 10 ^ 7 * (m : ℝ) ^ 6 * (logM + 1) * ε⁻¹ * (S.card : ℝ) *
            (n : ℝ) ^ ε * logN) :=
          mul_le_mul_of_nonneg_right hm1_le (by positivity)
      _ = 4 * 10 ^ 7 * (m : ℝ) ^ 7 * (logM + 1) * ε⁻¹ * (S.card : ℝ) * (n : ℝ) ^ ε * logN := by
          ring
  · -- Prep
    rw [Nat.cast_sum]
    calc ∑ j : Fin (m + 1), _
        ≤ ∑ _j : Fin (m + 1), (2 * 10 ^ 10 * (m : ℝ) ^ 7 * (n : ℝ) ^ 9) :=
          Finset.sum_le_sum (fun j _ => (hshift_bounds j).2.2.2)
      _ = ((m + 1 : ℕ) : ℝ) * (2 * 10 ^ 10 * (m : ℝ) ^ 7 * (n : ℝ) ^ 9) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (2 * (m : ℝ)) * (2 * 10 ^ 10 * (m : ℝ) ^ 7 * (n : ℝ) ^ 9) :=
          mul_le_mul_of_nonneg_right hm1_le (by positivity)
      _ = 4 * 10 ^ 10 * (m : ℝ) ^ 8 * (n : ℝ) ^ 9 := by ring

end Papers.arxiv_2608_22488
