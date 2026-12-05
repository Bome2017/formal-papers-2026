module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained.Randomized
public import Papers.arxiv_2607_27159.Stage3Eval

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage 3 Outer Verifier, Error Analysis, and Complexity (`alg:coloring`, `main.tex:409-529`)

This module assembles the outer seeded randomized verifier `stage3Verifier` from the building blocks
in `Stage3Eval.lean` and proves unconditional soundness, one-sided rejection error `≤ 3 / 4`, and
multi-tape TM complexity with parameter-independent coin-length exponent `d_w`.

## Main definitions

* `Papers.arxiv_2607_27159.stage3Verifier`: full Stage 3 seeded randomized verifier.

## Main results

* `Papers.arxiv_2607_27159.stage3Verifier_sound`: unconditional soundness.
* `Papers.arxiv_2607_27159.stage3Verifier_complete_prob`: one-sided error `≤ 3 / 4`.
* `Papers.arxiv_2607_27159.computableInO_stage3Verifier`: multi-tape TM complexity.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity

/-- Full Stage 3 seeded randomized verifier (`alg:coloring`, `main.tex:409-529`):
for `x.G.n < N_0`, solves deterministically via `queryForcingFromHits k ⟨x.G, x.p, ∅, ∅⟩ []`;
for `N_0 ≤ x.G.n`, computes `preprocessForcing` and `S` once and loops over all
`k ^ m_S * (2 ^ k * (k * k + k)) * t_reps` candidate tuples. -/
def stage3Verifier (k num den D_A T N_0 num_z den_z : ℕ) (p : ProfileInput k × List Bool) : Bool :=
  let x := p.1
  let w := p.2
  if x.G.n < N_0 then
    queryForcingFromHits k ⟨x.G, x.p, ∅, ∅⟩ []
  else
    let n := x.G.n
    let m_S := (2 * (k + 4) * n + T - 1) / T
    let a_fixed := n / D_A
    let e_reps := (num_z * a_fixed + den_z - 1) / den_z
    let t_reps := 2 ^ e_reps
    let total := k ^ m_S * (2 ^ k * (k * k + k)) * t_reps
    let H := preprocessForcing k num den x
    let S := stage3SampleS n m_S (w.take (m_S * (n + 10)))
    let w_A := w.drop (m_S * (n + 10))
    ((stage3VerifierStep k)^[total]
      (H, (((x, (S, w_A)), ((m_S, a_fixed), t_reps)), (0, false)))).2.2.2

/-- Exact acceptance characterization of `stage3Verifier` for `N_0 ≤ x.G.n`. -/
theorem stage3Verifier_eq_true_iff {k num den D_A T N_0 num_z den_z : ℕ}
    {x : ProfileInput k} (hn : N_0 ≤ x.G.n) (w : List Bool) :
    let n := x.G.n
    let m_S := (2 * (k + 4) * n + T - 1) / T
    let a_fixed := n / D_A
    let e_reps := (num_z * a_fixed + den_z - 1) / den_z
    let t_reps := 2 ^ e_reps
    let M_t := k * k + k
    let H := preprocessForcing k num den x
    let S := stage3SampleS n m_S (w.take (m_S * (n + 10)))
    let w_A := w.drop (m_S * (n + 10))
    stage3Verifier k num den D_A T N_0 num_z den_z (x, w) = true ↔
      ∃ c_idx < k ^ m_S, ∃ r_idx < 2 ^ k, ∃ tgt_idx < M_t, ∃ rep < t_reps,
        let col_S := decodeBaseK k m_S c_idx
        let R_bits := decodeBitsK k r_idx
        let V_R := stage3VertsForPalette k x.G S col_S R_bits
        let b_rep := a_fixed * (2 * n + 10)
        let off := min w_A.length (rep * b_rep)
        let u_rep := (w_A.drop off).take b_rep
        let A_mask := stage3SampleA n a_fixed V_R u_rep
        let T_bits := stage3TargetMask k R_bits tgt_idx
        stage3Eval k H x a_fixed A_mask T_bits = true := by
  intro n m_S a_fixed e_reps t_reps M_t H S w_A
  have hnot : ¬ (x.G.n < N_0) := by omega
  dsimp only [stage3Verifier]
  rw [ite_eq_right_iff.mpr fun h => absurd h hnot]
  rw [(stage3VerifierStep_iter_spec k H (((x, (S, w_A)), ((m_S, a_fixed), t_reps)))
    (k ^ m_S * (2 ^ k * M_t) * t_reps)).2.2.2]
  have ht_pos : 0 < t_reps := Nat.one_le_two_pow
  have h2k_pos : 0 < 2 ^ k := Nat.one_le_two_pow
  constructor
  · rintro ⟨idx, hidx, hhit⟩
    by_cases hMt : M_t = 0
    · exfalso; rw [hMt, mul_zero, mul_zero, zero_mul] at hidx; exact Nat.not_lt_zero _ hidx
    · have hMt_pos : 0 < M_t := Nat.pos_of_ne_zero hMt
      set rep := idx % t_reps
      set q1 := idx / t_reps
      set tgt_idx := q1 % M_t
      set q2 := q1 / M_t
      set r_idx := q2 % (2 ^ k)
      set c_idx := q2 / (2 ^ k)
      have hrep_lt : rep < t_reps := Nat.mod_lt _ ht_pos
      have htgt_lt : tgt_idx < M_t := Nat.mod_lt _ hMt_pos
      have hr_lt : r_idx < 2 ^ k := Nat.mod_lt _ h2k_pos
      have hq1_lt : q1 < k ^ m_S * (2 ^ k * M_t) := Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm t_reps]; exact hidx)
      have hq2_lt : q2 < k ^ m_S * 2 ^ k := Nat.div_lt_of_lt_mul (by
        have heq : M_t * (k ^ m_S * 2 ^ k) = k ^ m_S * (2 ^ k * M_t) := by ring
        rw [heq]; exact hq1_lt)
      have hc_lt : c_idx < k ^ m_S := Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm (2 ^ k)]; exact hq2_lt)
      refine ⟨c_idx, hc_lt, r_idx, hr_lt, tgt_idx, htgt_lt, rep, hrep_lt, ?_⟩
      have hmin1 : min (k * k + k) (q1 % (k * k + k)) = tgt_idx := Nat.min_eq_right htgt_lt.le
      have hmin2 : min (2 ^ k) (q2 % (2 ^ k)) = r_idx := Nat.min_eq_right hr_lt.le
      simpa only [M_t, rep, q1, tgt_idx, q2, r_idx, c_idx, hmin1, hmin2] using hhit
  · rintro ⟨c_idx, hc_lt, r_idx, hr_lt, tgt_idx, htgt_lt, rep, hrep_lt, hhit⟩
    have hMt_pos : 0 < M_t := by omega
    let q2 := c_idx * 2 ^ k + r_idx
    let q1 := q2 * M_t + tgt_idx
    let idx := q1 * t_reps + rep
    have hq2_lt : q2 < k ^ m_S * 2 ^ k := by
      calc q2 < c_idx * 2 ^ k + 2 ^ k := Nat.add_lt_add_left hr_lt _
        _ = (c_idx + 1) * 2 ^ k := by ring
        _ ≤ k ^ m_S * 2 ^ k := Nat.mul_le_mul_right _ hc_lt
    have hq1_lt : q1 < k ^ m_S * (2 ^ k * M_t) := by
      calc q1 < q2 * M_t + M_t := Nat.add_lt_add_left htgt_lt _
        _ = (q2 + 1) * M_t := by ring
        _ ≤ (k ^ m_S * 2 ^ k) * M_t := Nat.mul_le_mul_right _ hq2_lt
        _ = k ^ m_S * (2 ^ k * M_t) := by ring
    have hidx_lt : idx < k ^ m_S * (2 ^ k * M_t) * t_reps := by
      calc idx < q1 * t_reps + t_reps := Nat.add_lt_add_left hrep_lt _
        _ = (q1 + 1) * t_reps := by ring
        _ ≤ (k ^ m_S * (2 ^ k * M_t)) * t_reps := Nat.mul_le_mul_right _ hq1_lt
    have hrep_eq : idx % t_reps = rep := by
      dsimp only [idx]; rw [Nat.mul_comm q1, Nat.mul_add_mod, Nat.mod_eq_of_lt hrep_lt]
    have hq1_eq : idx / t_reps = q1 := by
      dsimp only [idx]
      rw [Nat.mul_comm q1, Nat.mul_add_div ht_pos, Nat.div_eq_of_lt hrep_lt, add_zero]
    have htgt_eq : q1 % (k * k + k) = tgt_idx := by
      dsimp only [q1, M_t]; rw [Nat.mul_comm q2, Nat.mul_add_mod, Nat.mod_eq_of_lt htgt_lt]
    have hq2_eq : q1 / (k * k + k) = q2 := by
      dsimp only [q1, M_t]
      rw [Nat.mul_comm q2, Nat.mul_add_div hMt_pos, Nat.div_eq_of_lt htgt_lt, add_zero]
    have hr_eq : q2 % (2 ^ k) = r_idx := by
      dsimp only [q2]; rw [Nat.mul_comm c_idx, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hc_eq : q2 / (2 ^ k) = c_idx := by
      dsimp only [q2]
      rw [Nat.mul_comm c_idx, Nat.mul_add_div h2k_pos, Nat.div_eq_of_lt hr_lt, add_zero]
    refine ⟨idx, hidx_lt, ?_⟩
    have hmin1 : min (k * k + k) tgt_idx = tgt_idx := Nat.min_eq_right htgt_lt.le
    have hmin2 : min (2 ^ k) r_idx = r_idx := Nat.min_eq_right hr_lt.le
    simpa only [M_t, hrep_eq, hq1_eq, htgt_eq, hq2_eq, hr_eq, hc_eq, hmin1, hmin2] using hhit

/-- Unconditional soundness of `stage3Verifier`: an accepting run ALWAYS certifies
`HasProfileColoring x.G.toSimpleGraph x.p`. -/
theorem stage3Verifier_sound {k num den D_A T N_0 num_z den_z : ℕ}
    {x : ProfileInput k} {w : List Bool}
    (hacc : stage3Verifier k num den D_A T N_0 num_z den_z (x, w) = true) :
    HasProfileColoring x.G.toSimpleGraph x.p := by
  by_cases hlt : x.G.n < N_0
  · dsimp only [stage3Verifier] at hacc
    rw [ite_eq_left_iff.mpr fun h => absurd hlt h] at hacc
    have hcon : HasConstrainedProfileColoring x.G.toSimpleGraph x.p ∅ ∅ :=
      queryForcingFromHits_sound (x := ⟨x.G, x.p, ∅, ∅⟩) []
        (fun _ h _ => absurd h List.not_mem_nil) hacc
    obtain ⟨col, hcol, _⟩ := hasConstrainedProfileColoring_iff.mp hcon
    exact hasProfileColoring_iff.mpr ⟨col, hcol⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hhit⟩ :=
      (stage3Verifier_eq_true_iff (by omega : N_0 ≤ x.G.n) w).mp hacc
    exact stage3Eval_sound hhit

/-! ### One-sided completeness probability (`error ≤ 3 / 4`) -/

/-- One-sided completeness probability of `stage3Verifier` (`main.tex:478-529`):
on every graph with a proper coloring of profile `x.p`, fewer than `n / 100` vertices of degree
`≤ d`, and fewer than `(15 / 16) * n` mostly-light vertices, at most `3 / 4` of all coin strings
of length `stage3CoinLen` reject. -/
theorem stage3Verifier_complete_prob {k d D_A T N_0 num_z den_z : ℕ} {η_q ζ_q : ℚ}
    (hk : 3 ≤ k) (hT : 1 ≤ T) (hη_lt : η_q < 1 / 2)
    (hη_le : (η_q : ℝ) ≤ 1 / (6 * ((k : ℝ) - 1)))
    (hD_ge : 2 ^ (2 * k + 7) * (6 * k) ≤ D_A) (hN0_D : D_A ≤ N_0)
    (hdenz : 0 < den_z) (hζ_eq : (ζ_q : ℝ) = (num_z : ℝ) / (den_z : ℝ))
    (hgap : ∀ n ≥ N_0,
      (n : ℝ) / (2 : ℝ) ^ (2 * n + 10) ≤ 1 / (2 - 1 / (3 * (k : ℝ))) - (2 : ℝ) ^ (-(ζ_q : ℝ)))
    {x : ProfileInput k}
    (hnot_low : ¬ IsAlphaDeltaBounded x.G.toSimpleGraph ((1 : ℝ) / 100) d)
    {col : x.G.toSimpleGraph.Coloring (Fin k)} (hcol_p : ColoringHasProfile col x.p)
    (hnot_ml : ¬ ((15 : ℝ) / 16 * (x.G.n : ℝ) ≤
      ((mostlyLightFinset x.G.toSimpleGraph
        (by simpa [Fintype.card_fin] using x.p) col d (k * T) (η_q : ℝ)).card : ℝ))) :
    let num := (1 / 2 - η_q).num.toNat
    let den := (1 / 2 - η_q).den
    (acceptCount (fun p => !stage3Verifier k num den D_A T N_0 num_z den_z p) x
      (stage3CoinLen k D_A T N_0 num_z den_z x) : ℝ) ≤
      (3 / 4 : ℝ) * (2 : ℝ) ^ (stage3CoinLen k D_A T N_0 num_z den_z x) := by
  intro num den
  classical
  by_cases hlt : x.G.n < N_0
  · rw [stage3CoinLen_of_lt hlt]
    have hacc0 : acceptCount (fun p => !stage3Verifier k num den D_A T N_0 num_z den_z p) x 0 =
        0 := by
      rw [acceptCount_eq_zero_iff]
      intro w
      dsimp only [stage3Verifier]
      rw [ite_eq_left_iff.mpr fun h => absurd hlt h]
      have hqf : queryForcingFromHits k ⟨x.G, x.p, ∅, ∅⟩ [] = true := by
        rw [queryForcingFromHits_correct (x := ⟨x.G, x.p, ∅, ∅⟩) [] (Or.inl (by simp))]
        exact hasConstrainedProfileColoring_iff.mpr ⟨col, hcol_p, fun _ h => absurd h
          (Finset.notMem_empty _)⟩
      rw [hqf]; rfl
    rw [hacc0]; norm_num
  · have hge : N_0 ≤ x.G.n := by omega
    have hD1 : 1 ≤ D_A := by
      have : 1 ≤ 2 ^ (2 * k + 7) * (6 * k) := Nat.mul_pos Nat.one_le_two_pow (by omega)
      omega
    have hn : 1 ≤ x.G.n := by omega
    set n := x.G.n
    set m_S := (2 * (k + 4) * n + T - 1) / T
    set a_fixed := n / D_A
    set e_reps := (num_z * a_fixed + den_z - 1) / den_z
    set t_reps := 2 ^ e_reps
    set ℓ_S := m_S * (n + 10)
    set b_rep := a_fixed * (2 * n + 10)
    set ℓ_A := t_reps * b_rep
    have ha1 : 1 ≤ a_fixed := Nat.div_pos (hN0_D.trans hge) hD1
    have hlen_eq : stage3CoinLen k D_A T N_0 num_z den_z x = ℓ_S + ℓ_A :=
      stage3CoinLen_of_ge hge
    rw [hlen_eq]
    -- Show at least `(1 / 4) * 2 ^ (ℓ_S + ℓ_A)` coin strings accept, then complement to `≤ 3 / 4`.
    obtain ⟨R₀, hR₀_bad, hUR₀⟩ := exists_heavy_heavyClass hn hnot_low hnot_ml
    have hgoodS := stage3_good_S_prob (by omega) hT hn hR₀_bad hUR₀
    set GoodS := @Finset.filter (Fin ℓ_S → Bool) (fun u =>
      let S := stage3SampleS n m_S (List.ofFn u)
      let col_S := S.map fun v => if h : v < n then (col ⟨v, h⟩).val else k
      ∃ R : Finset (Fin k), R₀ ⊆ R ∧ ¬ x.p.IsEtaGood (η_q : ℝ) R ∧
        n < 2 ^ (2 * k + 6) * (stage3VertsForPalette k x.G S col_S (paletteBits k R)).length)
      (Classical.decPred _) Finset.univ
    have hGoodS_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ ℓ_S ≤ (GoodS.card : ℝ) := hgoodS
    -- For every `u ∈ GoodS`, at least `(1 / 2) * 2 ^ ℓ_A` suffixes `v` lead to acceptance.
    have hstage2 : ∀ u ∈ GoodS,
        (1 / 2 : ℝ) * (2 : ℝ) ^ ℓ_A ≤
          (acceptCount (fun p => stage3Verifier k num den D_A T N_0 num_z den_z
            (p.1, List.ofFn u ++ p.2)) x ℓ_A : ℝ) := by
      intro u hu
      obtain ⟨R, _, hR_bad, hVR_big⟩ := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hu).2
      set S := stage3SampleS n m_S (List.ofFn u)
      set col_S := S.map fun v => if h : v < n then (col ⟨v, h⟩).val else k
      set V_R := stage3VertsForPalette k x.G S col_S (paletteBits k R)
      have hS_lt : ∀ v ∈ S, v < n := fun v hv => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
        have hjm : j < m_S := by rw [length_stage3SampleS] at hj; exact hj
        have hget : S[j] = S.getD j n := (List.getD_eq_getElem _ _ hj).symm
        rw [hget, getD_stage3SampleS hn _ hjm]; exact Nat.mod_lt _ hn
      have hVR_nd : V_R.Nodup := nodup_stage3VertsForPalette k x.G S col_S (paletteBits k R)
      have hVR_in : ∀ v ∈ V_R, ∃ h : v < n, col ⟨v, h⟩ ∈ Rᶜ := fun v hv =>
        stage3VertsForPalette_color_compl col hS_lt hv
      have hVR_lt : ∀ v ∈ V_R, v < n := fun v hv => (hVR_in v hv).1
      have hVR_pos : 0 < V_R.length := by
        by_contra h0; have hz : V_R.length = 0 := by omega
        rw [hz, mul_zero] at hVR_big; omega
      have ha_le_VR : 6 * k * a_fixed ≤ V_R.length := by
        have h1 : 2 ^ (2 * k + 6) * (6 * k * a_fixed) ≤ n := by
          have hDa : D_A * a_fixed ≤ n := Nat.mul_div_le n D_A
          have h2 : 2 ^ (2 * k + 6) * (6 * k) ≤ D_A := by
            have hpow : 2 ^ (2 * k + 6) ≤ 2 ^ (2 * k + 7) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            exact (Nat.mul_le_mul_right (6 * k) hpow).trans hD_ge
          calc 2 ^ (2 * k + 6) * (6 * k * a_fixed) = (2 ^ (2 * k + 6) * (6 * k)) * a_fixed := by
                ring
            _ ≤ D_A * a_fixed := Nat.mul_le_mul_right a_fixed h2
            _ ≤ n := hDa
        have hpos : 0 < 2 ^ (2 * k + 6) := Nat.one_le_two_pow
        have hlt2 : 2 ^ (2 * k + 6) * (6 * k * a_fixed) < 2 ^ (2 * k + 6) * V_R.length :=
          lt_of_le_of_lt h1 hVR_big
        exact (Nat.lt_of_mul_lt_mul_left hlt2).le
      -- Encode `col_S` into `c_idx < k ^ m_S` and `R` into `r_idx < 2 ^ k`.
      let f_col : ℕ → ℕ := fun j =>
        if h : S.getD j n < n then (col ⟨S.getD j n, h⟩).val else 0
      obtain ⟨c_idx, hc_lt, hc_eq⟩ := exists_decodeBaseK_eq (k := k) (by omega) m_S f_col fun j _ =>
        by
          dsimp only [f_col]
          split_ifs
          · exact (col _).isLt
          · omega
      have hcol_eq : decodeBaseK k m_S c_idx = col_S := by
        rw [hc_eq]
        apply List.ext_getElem (by simp [col_S, S, length_stage3SampleS])
        intro j hj _
        rw [List.length_map, List.length_range] at hj
        have hjS : j < S.length := by rw [length_stage3SampleS]; exact hj
        rw [List.getElem_map, List.getElem_range]
        dsimp only [col_S]
        rw [List.getElem_map]
        have hget : S[j]'hjS = S.getD j n := (List.getD_eq_getElem _ _ hjS).symm
        have hlt_j : S.getD j n < n := hget ▸ hS_lt _ (List.getElem_mem hjS)
        simp only [f_col, hget, hlt_j, ↓reduceDIte]
      obtain ⟨r_idx, hr_lt, hr_eq⟩ := exists_decodeBitsK_eq R
      -- Apply `stage3_averaging_target` to obtain a target palette `T_pal` + index `tgt_idx`.
      have htarget : ∃ (T_pal : Finset (Fin k)) (tgt_idx : ℕ),
          tgt_idx < k * k + k ∧
          stage3TargetMask k (paletteBits k R) tgt_idx = paletteBits k T_pal ∧
          (x.p.paletteCount T_pal ≤ (num * n) / den ∨ T_pal.card ≤ 2) ∧
          (1 / 2 + 1 / (6 * (k : ℝ))) * (V_R.length : ℝ) <
            ((V_R.filter fun v =>
              if h : v < n then decide (col ⟨v, h⟩ ∈ T_pal) else false).length : ℝ) := by
        rcases stage3_averaging_target hk hη_le hn hcol_p hR_bad hVR_pos hVR_in with
          ⟨i, j, hij⟩ | ⟨i, hgood_er, her⟩
        · refine ⟨{i, j}, i.val * k + j.val, ?_, stage3TargetMask_pair _ i j, Or.inr ?_, ?_⟩
          · have h1 : i.val + 1 ≤ k := i.isLt
            calc i.val * k + j.val < i.val * k + k := Nat.add_lt_add_left j.isLt _
              _ = (i.val + 1) * k := by ring
              _ ≤ k * k := Nat.mul_le_mul_right k h1
              _ < k * k + k := by omega
          · exact Finset.card_le_two
          · convert hij using 4; ext v; dsimp only [n]; split_ifs <;> simp
        · refine ⟨Rᶜ.erase i, k * k + i.val, by omega, stage3TargetMask_erase R i, Or.inl ?_, her⟩
          exact (isEtaGood_iff_paletteCount_le_rat x.p (Rᶜ.erase i) hη_lt).mp hgood_er
      obtain ⟨T_pal, tgt_idx, htgt_lt, htgt_eq, hdom_T, hQ_gt⟩ := htarget
      let inQ : ℕ → Bool := fun v => if h : v < n then decide (col ⟨v, h⟩ ∈ T_pal) else false
      have hgoodA := stage3_good_A_prob (k := k) (n := n) (a_fixed := a_fixed) (by omega) ha1
        hVR_nd hVR_lt ha_le_VR inQ hQ_gt (hgap n hge)
      -- Define single-block success predicate `P_blk` and apply block-repetition bound.
      let P_blk : List Bool → Bool := fun blk =>
        decide (let A_mask := stage3SampleA n a_fixed V_R blk
          bitWeight A_mask = a_fixed ∧
          ∀ v : Fin n, v ∈ setOfBits n A_mask → inQ v.val = true)
      let V_u : ProfileInput k × List Bool → Bool := fun q =>
        stage3Verifier k num den D_A T N_0 num_z den_z (q.1, List.ofFn u ++ q.2)
      have hfail := acceptCount_repeat_blocks_fail_le P_blk x b_rep t_reps V_u
        (fun w_A hw_A hf rep hrep => by
          by_contra hne
          have ht : P_blk ((w_A.drop (rep * b_rep)).take b_rep) = true :=
            Bool.eq_true_of_not_eq_false hne
          simp only [P_blk, decide_eq_true_eq] at ht
          obtain ⟨hbw, hmemQ⟩ := ht
          have hV_true : V_u (x, w_A) = true := by
            dsimp only [V_u]
            refine (stage3Verifier_eq_true_iff hge (List.ofFn u ++ w_A)).mpr ?_
            have htake : (List.ofFn u ++ w_A).take ℓ_S = List.ofFn u := by
              rw [List.take_left' (by simp [ℓ_S])]
            have hdrop : (List.ofFn u ++ w_A).drop ℓ_S = w_A := by
              rw [List.drop_left' (by simp [ℓ_S])]
            have hoff : min w_A.length (rep * b_rep) = rep * b_rep := by
              have hle : rep * b_rep ≤ t_reps * b_rep := Nat.mul_le_mul_right b_rep hrep.le
              exact Nat.min_eq_right (hw_A ▸ hle)
            refine ⟨c_idx, hc_lt, r_idx, hr_lt, tgt_idx, htgt_lt, rep, hrep, ?_⟩
            dsimp only [ℓ_S, b_rep, m_S, a_fixed, n] at htake hdrop hoff hcol_eq
            simp only [htake, hdrop, hoff, hcol_eq, hr_eq, htgt_eq]
            change stage3Eval k (preprocessForcing k num den x) x a_fixed
              (stage3SampleA n a_fixed V_R ((w_A.drop (rep * b_rep)).take b_rep))
              (paletteBits k T_pal) = true
            rw [stage3Eval_eq]
            set A_mask := stage3SampleA n a_fixed V_R ((w_A.drop (rep * b_rep)).take b_rep)
            have hcardA : ((List.range n).filter fun v => A_mask.getD v false).length = a_fixed :=
              by rw [length_filter_getD_eq_card_setOfBits,
                ← bitWeight_eq_card_setOfBits (length_stage3SampleA _ _ _ _)]; exact hbw
            rw [ite_eq_left_iff.mpr fun h => absurd hcardA.ge h]
            have hfin_T : setOfBits k (paletteBits k T_pal) = T_pal :=
              setOfBits_paletteBits T_pal
            rw [hfin_T]
            rw [queryForcing_correct (x := ⟨x.G, x.p, setOfBits n A_mask, T_pal⟩) hdom_T]
            refine hasConstrainedProfileColoring_iff.mpr ⟨col, hcol_p, fun v hv => ?_⟩
            have hq := hmemQ v hv
            have hvn : v.val < n := v.isLt
            simp only [inQ, hvn, ↓reduceDIte, decide_eq_true_eq] at hq
            exact hq
          rw [hf] at hV_true; exact Bool.false_ne_true hV_true)
      -- Single-block failure count `≤ (1 - 2 ^ (-ζ_q * a_fixed)) * 2 ^ b_rep`.
      set p_blk : ℝ := (2 : ℝ) ^ (-(ζ_q : ℝ) * (a_fixed : ℝ))
      set Bad1 := Finset.univ.filter fun blk : Fin b_rep → Bool => P_blk (List.ofFn blk) = false
      set Good1 := Finset.univ.filter fun blk : Fin b_rep → Bool => P_blk (List.ofFn blk) = true
      have hGood1_ge : p_blk * (2 : ℝ) ^ b_rep ≤ (Good1.card : ℝ) := by
        simpa only [Good1, P_blk, decide_eq_true_eq, p_blk, b_rep] using hgoodA
      have hBad1_le : (Bad1.card : ℝ) ≤ (1 - p_blk) * (2 : ℝ) ^ b_rep := by
        have hsum : (Good1.card : ℝ) + (Bad1.card : ℝ) = (2 : ℝ) ^ b_rep := by
          have h := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin b_rep → Bool)))
            (p := fun blk => P_blk (List.ofFn blk) = true)
          have hnot_eq : (Finset.univ.filter fun blk : Fin b_rep → Bool =>
              ¬ P_blk (List.ofFn blk) = true) = Bad1 := by
            ext blk; simp [Bad1]
          rw [hnot_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool] at h
          exact_mod_cast h
        linarith
      have hp1 : p_blk ≤ 1 := by
        have h1 : (2 : ℝ) ^ (-(ζ_q : ℝ)) ≤ 1 := by
          have hnn : 0 ≤ (n : ℝ) / (2 : ℝ) ^ (2 * n + 10) := by positivity
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          have hden1 : (1 : ℝ) ≤ 2 - 1 / (3 * (k : ℝ)) := by
            have : 1 / (3 * (k : ℝ)) ≤ 1 / 3 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
          have hdiv1 : 1 / (2 - 1 / (3 * (k : ℝ))) ≤ 1 := (div_le_one (by linarith)).mpr hden1
          linarith [hgap n hge]
        have heq : p_blk = ((2 : ℝ) ^ (-(ζ_q : ℝ))) ^ a_fixed := by
          dsimp only [p_blk]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        rw [heq]; exact pow_le_one₀ (by positivity) h1
      have hm_ge1 : (1 : ℝ) ≤ (t_reps : ℝ) * p_blk := by
        have hζ_le_e : (ζ_q : ℝ) * (a_fixed : ℝ) ≤ (e_reps : ℝ) := by
          rw [hζ_eq, div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hdenz)]
          have hnat : num_z * a_fixed ≤ e_reps * den_z := by
            have h1 : num_z * a_fixed ≤ num_z * a_fixed + den_z - 1 := by omega
            have h2 := Nat.div_add_mod (num_z * a_fixed + den_z - 1) den_z
            have h3 := Nat.mod_lt (num_z * a_fixed + den_z - 1) hdenz
            have hcomm : den_z * ((num_z * a_fixed + den_z - 1) / den_z) =
                ((num_z * a_fixed + den_z - 1) / den_z) * den_z := Nat.mul_comm _ _
            dsimp only [e_reps]; omega
          exact_mod_cast hnat
        have hpow_ge : (2 : ℝ) ^ ((ζ_q : ℝ) * (a_fixed : ℝ)) ≤ (t_reps : ℝ) := by
          have h1 : (t_reps : ℝ) = (2 : ℝ) ^ (e_reps : ℝ) := by
            dsimp only [t_reps]; rw [Real.rpow_natCast]; push_cast; rfl
          rw [h1]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hζ_le_e
        calc (1 : ℝ) = (2 : ℝ) ^ ((ζ_q : ℝ) * (a_fixed : ℝ)) * p_blk := by
              dsimp only [p_blk]
              rw [← Real.rpow_add (by norm_num),
                show (ζ_q : ℝ) * (a_fixed : ℝ) + -(ζ_q : ℝ) * (a_fixed : ℝ) = 0 by ring,
                Real.rpow_zero]
          _ ≤ (t_reps : ℝ) * p_blk := mul_le_mul_of_nonneg_right hpow_ge (by positivity)
      have hfail_r : (acceptCount (fun q => !V_u q) x ℓ_A : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ ℓ_A := by
        have h1 : (acceptCount (fun q => !V_u q) x ℓ_A : ℝ) ≤ (Bad1.card : ℝ) ^ t_reps := by
          exact_mod_cast hfail
        calc _ ≤ (Bad1.card : ℝ) ^ t_reps := h1
          _ ≤ ((1 - p_blk) * (2 : ℝ) ^ b_rep) ^ t_reps :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hBad1_le t_reps
          _ = (1 - p_blk) ^ t_reps * (2 : ℝ) ^ ℓ_A := by
                rw [mul_pow, ← pow_mul, mul_comm b_rep t_reps]
          _ ≤ Real.exp (-1) * (2 : ℝ) ^ ℓ_A :=
                mul_le_mul_of_nonneg_right (one_sub_pow_le_exp_neg_one hp1 hm_ge1) (by positivity)
          _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ ℓ_A :=
                mul_le_mul_of_nonneg_right exp_neg_one_lt_half.le (by positivity)
      have hcompl : (acceptCount V_u x ℓ_A : ℝ) + (acceptCount (fun q => !V_u q) x ℓ_A : ℝ) =
          (2 : ℝ) ^ ℓ_A := by
        exact_mod_cast acceptCount_add_acceptCount_not V_u x ℓ_A
      linarith
    -- Combine Stage 1 (`GoodS`) and Stage 2 (`hstage2`) via `acceptCount_two_stage_ge`.
    set m2 : ℕ := 2 ^ (ℓ_A - 1)
    have hℓA_pos : 1 ≤ ℓ_A := Nat.mul_pos Nat.one_le_two_pow (Nat.mul_pos ha1 (by omega))
    have hm2_r : (m2 : ℝ) = (1 / 2 : ℝ) * (2 : ℝ) ^ ℓ_A := by
      have h2m : 2 * m2 = 2 ^ ℓ_A := by
        dsimp only [m2]; rw [← pow_succ', Nat.sub_add_cancel hℓA_pos]
      have h2m_r : (2 : ℝ) * (m2 : ℝ) = (2 : ℝ) ^ ℓ_A := by exact_mod_cast h2m
      linarith
    have htwo := acceptCount_two_stage_ge (stage3Verifier k num den D_A T N_0 num_z den_z) x
      ℓ_S ℓ_A GoodS m2 fun u hu => by
        have h := hstage2 u hu
        rw [← hm2_r] at h; exact_mod_cast h
    have hacc_ge : (1 / 4 : ℝ) * (2 : ℝ) ^ (ℓ_S + ℓ_A) ≤
        (acceptCount (stage3Verifier k num den D_A T N_0 num_z den_z) x (ℓ_S + ℓ_A) : ℝ) := by
      have h1 : (GoodS.card : ℝ) * (m2 : ℝ) ≤
          (acceptCount (stage3Verifier k num den D_A T N_0 num_z den_z) x (ℓ_S + ℓ_A) : ℝ) := by
        exact_mod_cast htwo
      calc (1 / 4 : ℝ) * (2 : ℝ) ^ (ℓ_S + ℓ_A)
          = ((1 / 2 : ℝ) * (2 : ℝ) ^ ℓ_S) * ((1 / 2 : ℝ) * (2 : ℝ) ^ ℓ_A) := by
              rw [pow_add]; ring
        _ ≤ (GoodS.card : ℝ) * (m2 : ℝ) := by
              rw [hm2_r]; exact mul_le_mul_of_nonneg_right hGoodS_ge (by positivity)
        _ ≤ _ := h1
    have hcompl_tot :
        (acceptCount (stage3Verifier k num den D_A T N_0 num_z den_z) x (ℓ_S + ℓ_A) : ℝ) +
        (acceptCount (fun p => !stage3Verifier k num den D_A T N_0 num_z den_z p) x (ℓ_S + ℓ_A) :
          ℝ) = (2 : ℝ) ^ (ℓ_S + ℓ_A) := by
      exact_mod_cast acceptCount_add_acceptCount_not
        (stage3Verifier k num den D_A T N_0 num_z den_z) x (ℓ_S + ℓ_A)
    linarith

/-! ### Factored arithmetic bound and multi-tape TM complexity of `stage3Verifier` -/

private theorem stage3_then_sum_le {a0 a1 a2 a3 M Q U K : ℕ}
    (h0 : a0 ≤ 4 * (Q * U)) (h1 : a1 ≤ Q * U) (h2 : a2 ≤ Q * U) (h3 : a3 ≤ 2 * (Q * U))
    (hK : 128 * (M * (Q * U)) + 128 * (Q * U) + 32 * U + 128 ≤ K * (U + 1)) :
    a0 + a1 + (a0 + a2 + a3) ≤ K * (U + 1) := by omega

private theorem stage3_else_sum_le {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 M Q U K : ℕ}
    (h0 : a0 ≤ 4 * (Q * U)) (h1 : a1 ≤ Q * U) (h2 : a2 ≤ Q * U) (h3 : a3 ≤ U)
    (h4 : a4 ≤ Q * U) (h5 : a5 ≤ Q * U) (h6 : a6 ≤ Q * U) (h7 : a7 ≤ Q * U)
    (h8 : a8 ≤ Q * U) (h9 : a9 ≤ Q * U) (h10 : a10 ≤ 8 * (M * (Q * U)))
    (h11 : a11 ≤ 4 * (Q * U))
    (hK : 128 * (M * (Q * U)) + 128 * (Q * U) + 32 * U + 128 ≤ K * (U + 1)) :
    a0 + a1 +
      ((a0 + a2 +
        (a0 + a3 +
          ((a0 +
            (((a0 + a4 +
              ((a0 + (a0 + a5)) + a6)) + a7) +
             ((a0 + (a0 + a5)) + a8))) +
            (a0 + a9)) +
          a0)) +
        a10 +
      (4 * a11 + 4)) ≤ K * (U + 1) := by omega

private abbrev stage3MonoLhs (k num den D_A T N_0 num_z den_z
    d_lt d_tot d_prep d_q0 d_Sb d_nm d_mat d_tk d_dr d_S d_sm d_q C_sm C_H : ℕ)
    (p : ProfileInput k × List Bool) : ℕ :=
  let encIn := encPair (encProfileInput k) encBits
  let x := p.1
  let n := x.G.n
  let m_S := (2 * (k + 4) * n + T - 1) / T
  let a_fixed := n / D_A
  let e_reps := (num_z * a_fixed + den_z - 1) / den_z
  let t_reps := 2 ^ e_reps
  let total := k ^ m_S * (2 ^ k * (k * k + k)) * t_reps
  let Sx := ∑ i ∈ Finset.range ((num * n) / den + 1), n.choose i
  let R_it := (2 ^ (n - a_fixed) + 2 ^ k * Sx + 1) * ((k + 4) * (n + 1)) ^ d_q +
    (C_sm * (p.2.length + 1) * (n + 1) ^ 2) ^ d_sm + C_H * (Sx + 1) * (n + 1)
  let B_it := 2 * (C_H * (Sx + 1) * (n + 1)) + C_sm * (p.2.length + 1) * (n + 1) ^ 2 + 1
  let encW := (encPair encBits encUnary (p.2, m_S * (n + 10))).length
  let encSArg :=
    (encPair (encPair encUnary encUnary) encBits
      ((n, m_S), p.2.take (m_S * (n + 10)))).length
  (encIn p).length + ((encProfileInput k x).length + 1) ^ d_lt +
    (if decide (n < N_0) = true then
      (encIn p).length + ((encProfileInput k x).length + 1) ^ d_q0 +
        ((2 ^ n + 1) * (n + 1) ^ d_q)
     else
       ((encIn p).length + ((encProfileInput k x).length + 1) ^ d_tot +
         ((encIn p).length + (Sx + 1) * (n + 1) ^ d_prep +
           (((encIn p).length +
             ((((encIn p).length + ((encProfileInput k x).length + 1) ^ d_nm +
               (((encIn p).length + ((encIn p).length + ((encProfileInput k x).length + 1) ^
                 d_Sb)) + (encW + 1) ^ d_tk)) + (encSArg + 1) ^ d_S) +
              (((encIn p).length + ((encIn p).length + ((encProfileInput k x).length + 1) ^
                d_Sb)) + (encW + 1) ^ d_dr))) +
             ((encIn p).length + ((encProfileInput k x).length + 1) ^ d_mat)) +
           (encIn p).length)) +
         (total + 1) * (R_it + B_it + ((encNat total).length + 1) ^ 2) +
       (4 * B_it + 4))

private abbrev stage3MonoRhs (k num den D_A T num_z den_z d_w d_p : ℕ)
    (p : ProfileInput k × List Bool) : ℕ :=
  let n := p.1.G.n
  let m_S := (2 * (k + 4) * n + T - 1) / T
  let a_fixed := n / D_A
  let e_reps := (num_z * a_fixed + den_z - 1) / den_z
  let t_reps := 2 ^ e_reps
  let Sx := ∑ i ∈ Finset.range ((num * n) / den + 1), n.choose i
  (k ^ m_S * t_reps + 1) *
    (2 ^ (n - a_fixed) + Sx + (p.2.length + 1) ^ d_w + 1) * (n + 1) ^ d_p

private theorem stage3Verifier_mono_core
    {k num den D_A T N_0 num_z den_z
      d_lt d_tot d_prep d_q0 d_Sb d_nm d_mat d_tk d_dr d_S d_sm d_q
      d_w d_x d_p M_S M_e M_rt C_sm C_H Q_c K : ℕ}
    (hdw1 : 1 ≤ d_w) (hd_lt_x : d_lt ≤ d_x) (hd_tot_x : d_tot ≤ d_x)
    (hd_q0_x : d_q0 ≤ d_x) (hd_Sb_x : d_Sb ≤ d_x) (hd_nm_x : d_nm ≤ d_x)
    (hd_mat_x : d_mat ≤ d_x) (hd_S_w : d_S ≤ d_w) (hd_sm_w : d_sm ≤ d_w)
    (hd_tk_w : d_tk ≤ d_w) (hd_dr_w : d_dr ≤ d_w) (hd_w_dp : 2 * d_w ≤ d_p)
    (hd_x_dp : 2 * d_x ≤ d_p) (hd_q_dp : d_q ≤ d_p) (hd_prep_dp : d_prep ≤ d_p)
    (hd_2_dp : 2 ≤ d_p) (hMS1 : 1 ≤ M_S) (hMrt1 : 1 ≤ M_rt) (hCsm1 : 1 ≤ C_sm)
    (hQ1 : 1 ≤ Q_c) (hMS_ge : 2 * (k + 4) + T ≤ M_S) (hMe_ge : num_z + den_z ≤ M_e)
    (hMrt_ge : 2 ^ k * (k * k + k) ≤ M_rt)
    (hQ_5k : (5 * k + 32) ^ (d_x + 1) ≤ Q_c) (hQ_2k : 2 ^ k * (k + 4) ^ d_q ≤ Q_c)
    (hQ_Csm : C_sm ^ (d_w + 1) ≤ Q_c) (hQ_CH : C_H ≤ Q_c)
    (hQ_sq : (M_S * (k.size + 1) + M_e + M_rt.size + 4) ^ 2 ≤ Q_c)
    (hQ_MS : (32 * M_S) ^ (d_w + 1) ≤ Q_c) (hQ_N0 : 2 ^ N_0 ≤ Q_c)
    (hK_ge : 128 * (M_rt * Q_c) + 128 * Q_c + 32 ≤ K) (hK128 : 128 ≤ K)
    (p : ProfileInput k × List Bool) :
    stage3MonoLhs k num den D_A T N_0 num_z den_z
      d_lt d_tot d_prep d_q0 d_Sb d_nm d_mat d_tk d_dr d_S d_sm d_q C_sm C_H p ≤
      K * (stage3MonoRhs k num den D_A T num_z den_z d_w d_p p + 1) := by
  rcases p with ⟨x, w⟩
  dsimp only [stage3MonoLhs, stage3MonoRhs]
  let encIn := encPair (encProfileInput k) encBits
  let n := x.G.n
  let m_S := (2 * (k + 4) * n + T - 1) / T
  let a_fixed := n / D_A
  let e_reps := (num_z * a_fixed + den_z - 1) / den_z
  let t_reps := 2 ^ e_reps
  let total := k ^ m_S * (2 ^ k * (k * k + k)) * t_reps
  let Sx := ∑ i ∈ Finset.range ((num * n) / den + 1), n.choose i
  let N := n + 1
  let W_core := 2 ^ (n - a_fixed) + Sx + (w.length + 1) ^ d_w + 1
  let U := (k ^ m_S * t_reps + 1) * W_core * N ^ d_p
  let R_it := (2 ^ (n - a_fixed) + 2 ^ k * Sx + 1) * ((k + 4) * N) ^ d_q +
    (C_sm * (w.length + 1) * N ^ 2) ^ d_sm + C_H * (Sx + 1) * N
  let B_it := 2 * (C_H * (Sx + 1) * N) + C_sm * (w.length + 1) * N ^ 2 + 1
  have hd_S_dp : 2 * d_S ≤ d_p := (Nat.mul_le_mul_left 2 hd_S_w).trans hd_w_dp
  have hd_sm_dp : 2 * d_sm ≤ d_p := (Nat.mul_le_mul_left 2 hd_sm_w).trans hd_w_dp
  have hd_1_dp : 1 ≤ d_p := le_trans (by decide) hd_2_dp
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have hNp : 1 ≤ N ^ d_p := Nat.one_le_pow _ _ hN1
  have hWc1 : 1 ≤ W_core := Nat.succ_pos _
  have hKT1 : 1 ≤ k ^ m_S * t_reps + 1 := Nat.succ_pos _
  have hU_ge_N : N ^ d_p ≤ U := Nat.le_mul_of_pos_left _ (Nat.mul_pos hKT1 hWc1)
  have hU_ge_Wc : W_core * N ^ d_p ≤ U := by
    dsimp only [U]
    calc W_core * N ^ d_p = 1 * W_core * N ^ d_p := by ring
      _ ≤ (k ^ m_S * t_reps + 1) * W_core * N ^ d_p :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hKT1)
  have hSx_Wc : Sx + 1 ≤ W_core := by
    have h1 : Sx ≤ 2 ^ (n - a_fixed) + Sx := Nat.le_add_left _ _
    have h2 : Sx ≤ 2 ^ (n - a_fixed) + Sx + (w.length + 1) ^ d_w := h1.trans (Nat.le_add_right _ _)
    exact Nat.succ_le_succ h2
  have hpw_Wc : w.length + 1 ≤ W_core := by
    have h1 : w.length + 1 ≤ (w.length + 1) ^ d_w := Nat.le_self_pow (Nat.ne_of_gt hdw1) _
    exact (h1.trans (Nat.le_add_left _ _)).trans (Nat.le_succ _)
  have hpw_pow_Wc : ∀ q, q ≤ d_w → (w.length + 1) ^ q ≤ W_core := fun q hq => by
    have h1 : (w.length + 1) ^ q ≤ (w.length + 1) ^ d_w :=
      Nat.pow_le_pow_right (Nat.succ_pos _) hq
    exact (h1.trans (Nat.le_add_left _ _)).trans (Nat.le_succ _)
  have hmS_le : m_S ≤ M_S * N := by
    have h1 : m_S ≤ 2 * (k + 4) * n + T := (Nat.div_le_self _ _).trans (by omega)
    have h2 : T ≤ T * N := Nat.le_mul_of_pos_right T hN1
    have h3 : 2 * (k + 4) * n ≤ 2 * (k + 4) * N := Nat.mul_le_mul_left _ (Nat.le_succ n)
    have h4 : (2 * (k + 4) + T) * N ≤ M_S * N := Nat.mul_le_mul_right N hMS_ge
    have hdist : (2 * (k + 4) + T) * N = 2 * (k + 4) * N + T * N := by ring
    omega
  have ha_le : a_fixed ≤ N := (Nat.div_le_self n D_A).trans (Nat.le_succ n)
  have he_le : e_reps ≤ M_e * N := by
    have h1 : e_reps ≤ num_z * a_fixed + den_z := (Nat.div_le_self _ _).trans (by omega)
    have h2 : num_z * a_fixed ≤ num_z * N := Nat.mul_le_mul_left num_z ha_le
    have h3 : den_z ≤ den_z * N := Nat.le_mul_of_pos_right den_z hN1
    have h4 : (num_z + den_z) * N ≤ M_e * N := Nat.mul_le_mul_right N hMe_ge
    have hdist : (num_z + den_z) * N = num_z * N + den_z * N := by ring
    omega
  have hSb_le : m_S * (n + 10) ≤ 10 * M_S * N ^ 2 := by
    have h1 : n + 10 ≤ 10 * N := by dsimp only [N]; omega
    calc _ ≤ (M_S * N) * (10 * N) := Nat.mul_le_mul hmS_le h1
      _ = 10 * M_S * N ^ 2 := by ring
  have hLx : (encProfileInput k x).length + 1 ≤ (5 * k + 32) * N ^ 2 :=
    length_encProfileInput_poly k x
  have hLx_p : ∀ q, q ≤ d_x → ((encProfileInput k x).length + 1) ^ q ≤ Q_c * U := fun q hq => by
    have h1 : ((encProfileInput k x).length + 1) ^ q ≤ (5 * k + 32) ^ (d_x + 1) * N ^ d_p := by
      calc _ ≤ ((5 * k + 32) * N ^ 2) ^ q := Nat.pow_le_pow_left hLx q
        _ = (5 * k + 32) ^ q * N ^ (2 * q) := by rw [Nat.mul_pow, ← pow_mul]
        _ ≤ (5 * k + 32) ^ (d_x + 1) * N ^ d_p :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (hq.trans (Nat.le_succ _)))
              (Nat.pow_le_pow_right hN1 ((Nat.mul_le_mul_left 2 hq).trans hd_x_dp))
    exact h1.trans (Nat.mul_le_mul hQ_5k hU_ge_N)
  have hlt_b := hLx_p d_lt hd_lt_x
  have htot_b := hLx_p d_tot hd_tot_x
  have hq0_b := hLx_p d_q0 hd_q0_x
  have hSb_b := hLx_p d_Sb hd_Sb_x
  have hnm_b := hLx_p d_nm hd_nm_x
  have hmat_b := hLx_p d_mat hd_mat_x
  have hIn_le : (encIn (x, w)).length ≤ 4 * (Q_c * U) := by
    dsimp only [encIn]; rw [length_encPair, encBits_apply]; dsimp only
    have h1 : (encProfileInput k x).length + 1 ≤ Q_c * U := by
      have ha : (5 * k + 32) * N ^ 2 ≤ (5 * k + 32) ^ (d_x + 1) * N ^ d_p :=
        Nat.mul_le_mul (Nat.le_self_pow (Nat.succ_ne_zero _) _) (Nat.pow_le_pow_right hN1 hd_2_dp)
      exact hLx.trans (ha.trans (Nat.mul_le_mul hQ_5k hU_ge_N))
    have h2 : w.length ≤ Q_c * U :=
      ((Nat.le_succ _).trans hpw_Wc |>.trans (Nat.le_mul_of_pos_right _ hNp) |>.trans
        hU_ge_Wc).trans (Nat.le_mul_of_pos_left _ hQ1)
    omega
  have hW_enc : (encPair encBits encUnary (w, m_S * (n + 10))).length + 1 ≤
      (32 * M_S) * ((w.length + 1) * N ^ 2) := by
    rw [length_encPair, encBits_apply, encUnary_apply, List.length_replicate]; dsimp only
    have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
    have h1 : w.length + 1 ≤ M_S * ((w.length + 1) * N ^ 2) :=
      (Nat.le_mul_of_pos_right _ hN2).trans (Nat.le_mul_of_pos_left _ hMS1)
    have h2 : m_S * (n + 10) ≤ 10 * (M_S * ((w.length + 1) * N ^ 2)) := by
      have ha : M_S * N ^ 2 ≤ M_S * ((w.length + 1) * N ^ 2) :=
        Nat.mul_le_mul_left M_S (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      have hdist : 10 * M_S * N ^ 2 = 10 * (M_S * N ^ 2) := by ring
      omega
    have hdist : (32 * M_S) * ((w.length + 1) * N ^ 2) = 32 * (M_S * ((w.length + 1) * N ^ 2)) :=
      by ring
    omega
  have hW_pow : ∀ q, q ≤ d_w →
      ((encPair encBits encUnary (w, m_S * (n + 10))).length + 1) ^ q ≤ Q_c * U := fun q hq => by
    have h1 : ((32 * M_S) * ((w.length + 1) * N ^ 2)) ^ q =
        (32 * M_S) ^ q * ((w.length + 1) ^ q * N ^ (2 * q)) := by
      rw [Nat.mul_pow (32 * M_S), Nat.mul_pow (w.length + 1), ← pow_mul]
    have h2 : ((encPair encBits encUnary (w, m_S * (n + 10))).length + 1) ^ q ≤
        Q_c * (W_core * N ^ d_p) := by
      calc _ ≤ ((32 * M_S) * ((w.length + 1) * N ^ 2)) ^ q := Nat.pow_le_pow_left hW_enc q
        _ = (32 * M_S) ^ q * ((w.length + 1) ^ q * N ^ (2 * q)) := h1
        _ ≤ Q_c * (W_core * N ^ d_p) :=
            Nat.mul_le_mul
              ((Nat.pow_le_pow_right (Nat.mul_pos (by decide) hMS1)
                (hq.trans (Nat.le_succ _))).trans hQ_MS)
              (Nat.mul_le_mul (hpw_pow_Wc q hq)
                (Nat.pow_le_pow_right hN1 ((Nat.mul_le_mul_left 2 hq).trans hd_w_dp)))
    exact h2.trans (Nat.mul_le_mul_left Q_c hU_ge_Wc)
  have htk_b := hW_pow d_tk hd_tk_w
  have hdr_b := hW_pow d_dr hd_dr_w
  have hSArg_b :
      ((encPair (encPair encUnary encUnary) encBits
        ((n, m_S), w.take (m_S * (n + 10)))).length + 1) ^ d_S ≤ Q_c * U := by
    have hlen : (encPair (encPair encUnary encUnary) encBits
        ((n, m_S), w.take (m_S * (n + 10)))).length + 1 ≤ (32 * M_S) * N ^ 2 := by
      rw [length_encPair, length_encPair, encUnary_apply, encUnary_apply, encBits_apply,
        List.length_replicate, List.length_replicate]; dsimp only
      have htake : (w.take (m_S * (n + 10))).length ≤ 10 * M_S * N ^ 2 :=
        (List.length_take_le _ _).trans hSb_le
      have hN_sq : N ≤ N ^ 2 := Nat.le_self_pow (by decide) N
      have h1 : n ≤ M_S * N ^ 2 :=
        ((Nat.le_succ n).trans hN_sq).trans (Nat.le_mul_of_pos_left _ hMS1)
      have h2 : m_S ≤ M_S * N ^ 2 := hmS_le.trans (Nat.mul_le_mul_left M_S hN_sq)
      have h3 : 1 ≤ M_S * N ^ 2 := Nat.mul_pos hMS1 (Nat.one_le_pow 2 N hN1)
      have hdist1 : 10 * M_S * N ^ 2 = 10 * (M_S * N ^ 2) := by ring
      have hdist2 : (32 * M_S) * N ^ 2 = 32 * (M_S * N ^ 2) := by ring
      omega
    calc _ ≤ ((32 * M_S) * N ^ 2) ^ d_S := Nat.pow_le_pow_left hlen d_S
      _ = (32 * M_S) ^ d_S * N ^ (2 * d_S) := by rw [Nat.mul_pow, ← pow_mul]
      _ ≤ Q_c * U :=
          Nat.mul_le_mul
            ((Nat.pow_le_pow_right (Nat.mul_pos (by decide) hMS1)
              (hd_S_w.trans (Nat.le_succ _))).trans hQ_MS)
            ((Nat.pow_le_pow_right hN1 hd_S_dp).trans hU_ge_N)
  have hprep_b : (Sx + 1) * N ^ d_prep ≤ U :=
    (Nat.mul_le_mul hSx_Wc (Nat.pow_le_pow_right hN1 hd_prep_dp)).trans hU_ge_Wc
  have hH_enc_b : C_H * (Sx + 1) * N ≤ Q_c * (W_core * N ^ d_p) := by
    calc C_H * (Sx + 1) * N = C_H * ((Sx + 1) * N) := by ring
      _ ≤ Q_c * (W_core * N ^ d_p) :=
          Nat.mul_le_mul hQ_CH (Nat.mul_le_mul hSx_Wc (Nat.le_self_pow (Nat.ne_of_gt hd_1_dp) N))
  have hsm_b : C_sm * (w.length + 1) * N ^ 2 ≤ Q_c * (W_core * N ^ d_p) := by
    have hCsm1' : C_sm ≤ Q_c := (Nat.le_self_pow (Nat.succ_ne_zero d_w) C_sm).trans hQ_Csm
    calc C_sm * (w.length + 1) * N ^ 2 = C_sm * ((w.length + 1) * N ^ 2) := by ring
      _ ≤ Q_c * (W_core * N ^ d_p) :=
          Nat.mul_le_mul hCsm1' (Nat.mul_le_mul hpw_Wc (Nat.pow_le_pow_right hN1 hd_2_dp))
  have hsm_pow_b : (C_sm * (w.length + 1) * N ^ 2) ^ d_sm ≤ Q_c * (W_core * N ^ d_p) := by
    have h1 : C_sm ^ d_sm ≤ Q_c :=
      (Nat.pow_le_pow_right hCsm1 (hd_sm_w.trans (Nat.le_succ _))).trans hQ_Csm
    calc _ = C_sm ^ d_sm * ((w.length + 1) ^ d_sm * N ^ (2 * d_sm)) := by
          rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, mul_assoc]
      _ ≤ Q_c * (W_core * N ^ d_p) :=
          Nat.mul_le_mul h1
            (Nat.mul_le_mul (hpw_pow_Wc d_sm hd_sm_w) (Nat.pow_le_pow_right hN1 hd_sm_dp))
  have hR1_b : (2 ^ (n - a_fixed) + 2 ^ k * Sx + 1) * ((k + 4) * N) ^ d_q ≤
      Q_c * (W_core * N ^ d_p) := by
    have h1 : 2 ^ (n - a_fixed) + 2 ^ k * Sx + 1 ≤ 2 ^ k * W_core := by
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have ha : 2 ^ (n - a_fixed) ≤ 2 ^ k * 2 ^ (n - a_fixed) := Nat.le_mul_of_pos_left _ h2k
      have hdist : 2 ^ k * W_core =
          2 ^ k * 2 ^ (n - a_fixed) + 2 ^ k * Sx + 2 ^ k * (w.length + 1) ^ d_w + 2 ^ k * 1 := by
        dsimp only [W_core]; ring
      omega
    have h2 : ((k + 4) * N) ^ d_q ≤ (k + 4) ^ d_q * N ^ d_p := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 hd_q_dp)
    calc _ ≤ (2 ^ k * W_core) * ((k + 4) ^ d_q * N ^ d_p) := Nat.mul_le_mul h1 h2
      _ = (2 ^ k * (k + 4) ^ d_q) * (W_core * N ^ d_p) := by ring
      _ ≤ Q_c * (W_core * N ^ d_p) := Nat.mul_le_mul_right _ hQ_2k
  have hR_it_b : R_it ≤ 3 * (Q_c * (W_core * N ^ d_p)) := by
    have h := Nat.add_le_add (Nat.add_le_add hR1_b hsm_pow_b) hH_enc_b
    exact h.trans (by ring_nf; exact le_rfl)
  have hB_it_b : B_it ≤ 4 * (Q_c * (W_core * N ^ d_p)) := by
    have h1 : 1 ≤ Q_c * (W_core * N ^ d_p) := Nat.mul_pos hQ1 (Nat.mul_pos hWc1 hNp)
    have h := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hH_enc_b) hsm_b) h1
    exact h.trans (by ring_nf; exact le_rfl)
  have htot_enc : ((encNat total).length + 1) ^ 2 ≤ Q_c * (W_core * N ^ d_p) := by
    have hlen : (encNat total).length ≤ m_S * k.size + M_rt.size + e_reps + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      have h1 : total < 2 ^ (m_S * k.size + M_rt.size + e_reps + 1) := by
        have hk_lt : k ^ m_S ≤ 2 ^ (m_S * k.size) := by
          calc k ^ m_S ≤ (2 ^ k.size) ^ m_S := Nat.pow_le_pow_left (Nat.lt_size_self _).le _
            _ = 2 ^ (k.size * m_S) := by rw [← pow_mul]
            _ = 2 ^ (m_S * k.size) := by rw [Nat.mul_comm]
        have hmrt_lt : 2 ^ k * (k * k + k) ≤ 2 ^ M_rt.size :=
          hMrt_ge.trans (Nat.lt_size_self M_rt).le
        calc total = k ^ m_S * (2 ^ k * (k * k + k)) * 2 ^ e_reps := rfl
          _ ≤ 2 ^ (m_S * k.size) * 2 ^ M_rt.size * 2 ^ e_reps :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hk_lt hmrt_lt)
          _ = 2 ^ (m_S * k.size + M_rt.size + e_reps) := by rw [← pow_add, ← pow_add]
          _ < 2 ^ (m_S * k.size + M_rt.size + e_reps + 1) :=
              Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
      exact Nat.size_le.mpr h1
    have h1 : (encNat total).length + 1 ≤ (M_S * (k.size + 1) + M_e + M_rt.size + 4) * N := by
      have hm1 : m_S * k.size ≤ M_S * (k.size + 1) * N := by
        calc m_S * k.size ≤ (M_S * N) * (k.size + 1) :=
              Nat.mul_le_mul hmS_le (Nat.le_succ _)
          _ = M_S * (k.size + 1) * N := by ring
      have hm2 : M_rt.size ≤ M_rt.size * N := Nat.le_mul_of_pos_right _ hN1
      have hdist : (M_S * (k.size + 1) + M_e + M_rt.size + 4) * N =
          M_S * (k.size + 1) * N + M_e * N + M_rt.size * N + 4 * N := by ring
      omega
    have h2 : ((encNat total).length + 1) ^ 2 ≤
        (M_S * (k.size + 1) + M_e + M_rt.size + 4) ^ 2 * N ^ 2 := by
      calc _ ≤ ((M_S * (k.size + 1) + M_e + M_rt.size + 4) * N) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = (M_S * (k.size + 1) + M_e + M_rt.size + 4) ^ 2 * N ^ 2 := by ring
    exact h2.trans (Nat.mul_le_mul hQ_sq
      ((Nat.pow_le_pow_right hN1 hd_2_dp).trans (Nat.le_mul_of_pos_left _ hWc1)))
  have hloop_b : (total + 1) * (R_it + B_it + ((encNat total).length + 1) ^ 2) ≤
      8 * (M_rt * (Q_c * U)) := by
    have htot_le : total + 1 ≤ M_rt * (k ^ m_S * t_reps + 1) := by
      have h1 : total ≤ M_rt * (k ^ m_S * t_reps) := by
        calc total = (2 ^ k * (k * k + k)) * (k ^ m_S * t_reps) := by dsimp only [total]; ring
          _ ≤ M_rt * (k ^ m_S * t_reps) := Nat.mul_le_mul_right _ hMrt_ge
      have hdist : M_rt * (k ^ m_S * t_reps + 1) = M_rt * (k ^ m_S * t_reps) + M_rt := by ring
      omega
    have hbody : R_it + B_it + ((encNat total).length + 1) ^ 2 ≤
        8 * (Q_c * (W_core * N ^ d_p)) := by
      have h := Nat.add_le_add (Nat.add_le_add hR_it_b hB_it_b) htot_enc
      exact h.trans (by ring_nf; exact le_rfl)
    calc _ ≤ (M_rt * (k ^ m_S * t_reps + 1)) * (8 * (Q_c * (W_core * N ^ d_p))) :=
          Nat.mul_le_mul htot_le hbody
      _ = 8 * (M_rt * (Q_c * U)) := by dsimp only [U]; ring
  have hB_U : B_it ≤ 4 * (Q_c * U) := hB_it_b.trans (Nat.mul_le_mul_left 4
    (Nat.mul_le_mul_left Q_c hU_ge_Wc))
  have hsmall_n : n < N_0 → (2 ^ n + 1) * N ^ d_q ≤ 2 * (Q_c * U) := fun hlt => by
    have h2 : 2 ^ n + 1 ≤ 2 * Q_c := by
      have : 2 ^ n ≤ 2 ^ N_0 := Nat.pow_le_pow_right (by decide) hlt.le
      omega
    calc (2 ^ n + 1) * N ^ d_q ≤ (2 * Q_c) * U :=
          Nat.mul_le_mul h2 ((Nat.pow_le_pow_right hN1 hd_q_dp).trans hU_ge_N)
      _ = 2 * (Q_c * U) := by ring
  have hK_bd : 128 * (M_rt * (Q_c * U)) + 128 * (Q_c * U) + 32 * U + 128 ≤ K * (U + 1) := by
    calc _ = (128 * (M_rt * Q_c) + 128 * Q_c + 32) * U + 128 := by ring
      _ ≤ K * U + K := Nat.add_le_add (Nat.mul_le_mul_right U hK_ge) hK128
      _ = K * (U + 1) := by ring
  split_ifs with hlt
  · exact stage3_then_sum_le hIn_le hlt_b hq0_b (hsmall_n (decide_eq_true_eq.mp hlt)) hK_bd
  · exact stage3_else_sum_le hIn_le hlt_b htot_b hprep_b hnm_b hSb_b htk_b hSArg_b hdr_b hmat_b
      hloop_b hB_U hK_bd

private theorem stage3Verifier_mono_bound (k num den D_A T N_0 num_z den_z
    d_lt d_tot d_prep d_q0 d_Sb d_nm d_mat d_tk d_dr d_S d_sm d_q : ℕ) :
    let d_w := max (max d_sm d_S) (max d_tk (max d_dr 1))
    let d_x := max (max (max d_lt d_tot) (max d_q0 d_Sb)) (max d_nm d_mat)
    let d_p := max (max (max d_q d_prep) (2 * d_w + 4)) (2 * d_x + 4)
    let M_S := 2 * (k + 4) + T + 2
    let M_e := num_z + den_z + 2
    let M_rt := 2 ^ k * (k * k + k) + 1
    let C_sm := 16 * (5 * k + 32) + 32 * M_S + 16 * (M_S * (k.size + 1) + M_e + M_rt.size + 4) +
      128
    let C_H := 2 ^ k * (4 * k + 16) + 16
    ∃ K, ∀ p : ProfileInput k × List Bool,
      stage3MonoLhs k num den D_A T N_0 num_z den_z
        d_lt d_tot d_prep d_q0 d_Sb d_nm d_mat d_tk d_dr d_S d_sm d_q C_sm C_H p ≤
        K * (stage3MonoRhs k num den D_A T num_z den_z d_w d_p p + 1) := by
  intro d_w d_x d_p M_S M_e M_rt C_sm C_H
  have hsum9 : ∀ a b c d e f g h : ℕ,
      let Q := a + b + c + d + e + f + g + h + 64
      1 ≤ Q ∧ a ≤ Q ∧ b ≤ Q ∧ c ≤ Q ∧ d ≤ Q ∧ e ≤ Q ∧ f ≤ Q ∧ g ≤ Q := by
    intro a b c d e f g h; dsimp only; omega
  have hQ := hsum9 ((5 * k + 32) ^ (d_x + 1)) (2 ^ k * (k + 4) ^ d_q) (C_sm ^ (d_w + 1)) C_H
    ((M_S * (k.size + 1) + M_e + M_rt.size + 4) ^ 2) ((32 * M_S) ^ (d_w + 1)) (2 ^ N_0) M_rt
  let Q_c := (5 * k + 32) ^ (d_x + 1) + 2 ^ k * (k + 4) ^ d_q + C_sm ^ (d_w + 1) + C_H +
    (M_S * (k.size + 1) + M_e + M_rt.size + 4) ^ 2 + (32 * M_S) ^ (d_w + 1) + 2 ^ N_0 + M_rt + 64
  let K := 256 * (M_rt * Q_c + Q_c) + 512
  refine ⟨K, fun p => ?_⟩
  refine stage3Verifier_mono_core
    (d_w := d_w) (d_x := d_x) (d_p := d_p) (M_S := M_S) (M_e := M_e) (M_rt := M_rt)
    (C_sm := C_sm) (C_H := C_H) (Q_c := Q_c) (K := K) (p := p)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp only [d_w]; omega
  · dsimp only [d_x]; omega
  · dsimp only [d_x]; omega
  · dsimp only [d_x]; omega
  · dsimp only [d_x]; omega
  · dsimp only [d_x]; omega
  · dsimp only [d_x]; omega
  · dsimp only [d_w]; omega
  · dsimp only [d_w]; omega
  · dsimp only [d_w]; omega
  · dsimp only [d_w]; omega
  · dsimp only [d_p]; omega
  · dsimp only [d_p]; omega
  · dsimp only [d_p]; omega
  · dsimp only [d_p]; omega
  · dsimp only [d_p]; omega
  · dsimp only [M_S]; omega
  · exact Nat.succ_pos _
  · dsimp only [C_sm]; omega
  · exact hQ.1
  · dsimp only [M_S]; omega
  · dsimp only [M_e]; omega
  · exact Nat.le_succ _
  · exact hQ.2.1
  · exact hQ.2.2.1
  · exact hQ.2.2.2.1
  · exact hQ.2.2.2.2.1
  · exact hQ.2.2.2.2.2.1
  · exact hQ.2.2.2.2.2.2.1
  · exact hQ.2.2.2.2.2.2.2
  · dsimp only [K]; omega
  · dsimp only [K]; omega

/-- Multi-tape TM complexity of `stage3Verifier`: the coin-length exponent `d_w` is independent
of `D_A, T, N_0, num_z, den_z`, while the polynomial degree `d_p` on `(n + 1)` may depend on
them. -/
theorem computableInO_stage3Verifier (k num den : ℕ) :
    ∃ d_w, ∀ D_A T N_0 num_z den_z, ∃ d_p,
      ComputableInO (stage3Verifier k num den D_A T N_0 num_z den_z)
        (encPair (encProfileInput k) encBits) encBool
        (fun p =>
          let x := p.1
          let n := x.G.n
          let m_S := (2 * (k + 4) * n + T - 1) / T
          let a_fixed := n / D_A
          let e_reps := (num_z * a_fixed + den_z - 1) / den_z
          let t_reps := 2 ^ e_reps
          let Sx := ∑ i ∈ Finset.range ((num * n) / den + 1), n.choose i
          (k ^ m_S * t_reps + 1) *
            (2 ^ (n - a_fixed) + Sx + (p.2.length + 1) ^ d_w + 1) * (n + 1) ^ d_p)
        (fun p =>
          let x := p.1
          let n := x.G.n
          let m_S := (2 * (k + 4) * n + T - 1) / T
          let a_fixed := n / D_A
          let e_reps := (num_z * a_fixed + den_z - 1) / den_z
          let t_reps := 2 ^ e_reps
          let Sx := ∑ i ∈ Finset.range ((num * n) / den + 1), n.choose i
          (k ^ m_S * t_reps + 1) *
            (2 ^ (n - a_fixed) + Sx + (p.2.length + 1) ^ d_w + 1) * (n + 1) ^ d_p) := by
  obtain ⟨d_sm, d_q, hstep_o⟩ := computableInO_stage3VerifierStep k
  have htk_raw : ComputableInPolyTime (fun q : List Bool × ℕ => q.1.take q.2)
      (encPair encBits encUnary) encBits :=
    bitsTakeWithInput (fst encBits encUnary) (snd encBits encUnary)
  have hdr_raw : ComputableInPolyTime (fun q : List Bool × ℕ => q.1.drop q.2)
      (encPair encBits encUnary) encBits :=
    bitsDropWithInput (fst encBits encUnary) (snd encBits encUnary)
  obtain ⟨d_tk, _, htk_deg⟩ := htk_raw.exists_degree
  obtain ⟨d_dr, _, hdr_deg⟩ := hdr_raw.exists_degree
  obtain ⟨d_S, _, hS_deg⟩ := computableInPolyTime_stage3SampleS.exists_degree
  let d_w := max (max d_sm d_S) (max d_tk (max d_dr 1))
  refine ⟨d_w, fun D_A T N_0 num_z den_z => ?_⟩
  let encIn := encPair (encProfileInput k) encBits
  let encCtx := encPair (encPair (encProfileInput k) (encPair (encList encUnary) encBits))
    (encPair (encPair encUnary encUnary) encNat)
  let encSmall := encPair encCtx (encPair encNat encBool)
  let encSt := encPair encForcingTable encSmall
  obtain ⟨d_prep, hprep⟩ := computableInO_preprocessForcing k num den
  obtain ⟨d_qf, hqf⟩ := computableInO_queryForcingFromHits k
  have hn := computableInPolyTime_adjGraph_n_unary.comp (computableInPolyTime_profileInput_G k)
  have hlt := unary_lt' hn (const N_0)
  have hmS : ComputableInPolyTime (fun x : ProfileInput k => (2 * (k + 4) * x.G.n + T - 1) / T)
      (encProfileInput k) encUnary :=
    (unary_div_const T).comp (unary_sub' (unary_add' (unary_mul' (const (2 * (k + 4))) hn)
      (const T)) (const 1))
  have ha : ComputableInPolyTime (fun x : ProfileInput k => x.G.n / D_A)
      (encProfileInput k) encUnary := (unary_div_const D_A).comp hn
  have he : ComputableInPolyTime
      (fun x : ProfileInput k => (num_z * (x.G.n / D_A) + den_z - 1) / den_z)
      (encProfileInput k) encUnary :=
    (unary_div_const den_z).comp (unary_sub' (unary_add' (unary_mul' (const num_z) ha)
      (const den_z)) (const 1))
  have hSb := unary_mul' hmS (unary_add' hn (const 10))
  have hnm := hn.prod hmS
  have htreps : ComputableInPolyTime
      (fun x : ProfileInput k => 2 ^ ((num_z * (x.G.n / D_A) + den_z - 1) / den_z))
      (encProfileInput k) encNat := binary_two_pow.comp he
  have hmat := (hmS.prod ha).prod htreps
  have htot : ComputableInPolyTime
      (fun x : ProfileInput k =>
        k ^ ((2 * (k + 4) * x.G.n + T - 1) / T) * (2 ^ k * (k * k + k)) *
          2 ^ ((num_z * (x.G.n / D_A) + den_z - 1) / den_z))
      (encProfileInput k) encNat :=
    binary_mul.comp ((binary_mul.comp ((binary_pow' (const k) hmS).prod
      (const (2 ^ k * (k * k + k))))).prod htreps)
  have hmkQ0 : ComputableInPolyTime
      (fun x : ProfileInput k =>
        (((⟨x.G, x.p, ∅, ∅⟩ : ForcingQueryInput k), ([] : List (List Bool))) :
          ForcingQueryInput k × List (List Bool)))
      (encProfileInput k) (encPair (encForcingQueryInput k) (encList encBits)) := by
    have hA0 : ComputableInPolyTime
        (fun x : ProfileInput k => bitsOfFinset (∅ : Finset (Fin x.G.n)))
        (encProfileInput k) encBits :=
      (bitsReplicate false).comp hn |>.of_enc_eq fun x => congrArg encBits (by
        dsimp only [Function.comp_apply]
        apply List.ext_getElem (by rw [length_bitsOfFinset]; simp)
        intro i hi _
        rw [length_bitsOfFinset] at hi
        have h1 := getD_bitsOfFinset (∅ : Finset (Fin x.G.n)) ⟨i, hi⟩
        rw [List.getD_eq_getElem _ _ (by rw [length_bitsOfFinset]; exact hi)] at h1
        rw [h1]; simp)
    have hR0 : ComputableInPolyTime (fun _ : ProfileInput k => paletteBits k ∅)
        (encProfileInput k) encBits := const (paletteBits k ∅)
    have hq0 : ComputableInPolyTime
        (fun x : ProfileInput k => (⟨x.G, x.p, ∅, ∅⟩ : ForcingQueryInput k))
        (encProfileInput k) (encForcingQueryInput k) :=
      (id'.prod (hA0.prod hR0)).of_enc_eq fun x => by
        rw [encForcingQueryInput_apply]
    exact hq0.prod (const ([] : List (List Bool)))
  obtain ⟨d_lt, _, hlt_deg⟩ := hlt.exists_degree
  obtain ⟨d_tot, _, htot_deg⟩ := htot.exists_degree
  obtain ⟨d_q0, _, hq0_deg⟩ := hmkQ0.exists_degree
  obtain ⟨d_Sb, _, hSb_deg⟩ := hSb.exists_degree
  obtain ⟨d_nm, _, hnm_deg⟩ := hnm.exists_degree
  obtain ⟨d_mat, _, hmat_deg⟩ := hmat.exists_degree
  have hxfst : ComputableInO (fun p : ProfileInput k × List Bool => p.1) encIn (encProfileInput k)
      (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ComputableInO.fst (encProfileInput k) encBits
  have hwsnd : ComputableInO (fun p : ProfileInput k × List Bool => p.2) encIn encBits
      (fun p => (encIn p).length) (fun p => (encIn p).length) :=
    ComputableInO.snd (encProfileInput k) encBits
  have hbrSmall := hqf.comp (hq0_deg.inO.comp hxfst)
  have hwSb := hwsnd.prod (hSb_deg.inO.comp hxfst)
  have hwS_o := htk_deg.inO.comp hwSb
  have hwA_o := hdr_deg.inO.comp hwSb
  have hS_o := hS_deg.inO.comp ((hnm_deg.inO.comp hxfst).prod hwS_o)
  have hcount_o := htot_deg.inO.comp hxfst
  have hH_o := hprep.comp hxfst
  have hinit_o := hH_o.prod
    (((hxfst.prod (hS_o.prod hwA_o)).prod (hmat_deg.inO.comp hxfst)).prod
      (ComputableInO.const (encIn := encIn) (encMid := encPair encNat encBool) (0, false)))
  let M_S := 2 * (k + 4) + T + 2
  let M_e := num_z + den_z + 2
  let M_rt := 2 ^ k * (k * k + k) + 1
  let C_sm := 16 * (5 * k + 32) + 32 * M_S + 16 * (M_S * (k.size + 1) + M_e + M_rt.size + 4) + 128
  let C_H := 2 ^ k * (4 * k + 16) + 16
  let d_qmax := max d_q d_qf
  have hmS_le_n : ∀ x : ProfileInput k, (2 * (k + 4) * x.G.n + T - 1) / T ≤ M_S * (x.G.n + 1) :=
    fun x => by
      have h1 : (2 * (k + 4) * x.G.n + T - 1) / T ≤ 2 * (k + 4) * x.G.n + T :=
        (Nat.div_le_self _ _).trans (by omega)
      have h2 : T ≤ T * (x.G.n + 1) := Nat.le_mul_of_pos_right T (Nat.succ_pos _)
      have h3 : 2 * (k + 4) * x.G.n ≤ 2 * (k + 4) * (x.G.n + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      have hdist : M_S * (x.G.n + 1) = 2 * (k + 4) * (x.G.n + 1) + T * (x.G.n + 1) + 2 * (x.G.n + 1)
          := by dsimp only [M_S]; ring
      omega
  have he_le_n : ∀ x : ProfileInput k,
      (num_z * (x.G.n / D_A) + den_z - 1) / den_z ≤ M_e * (x.G.n + 1) := fun x => by
    have ha : x.G.n / D_A ≤ x.G.n + 1 := (Nat.div_le_self _ _).trans (Nat.le_succ _)
    have h1 : (num_z * (x.G.n / D_A) + den_z - 1) / den_z ≤ num_z * (x.G.n / D_A) + den_z :=
      (Nat.div_le_self _ _).trans (by omega)
    have h2 : num_z * (x.G.n / D_A) ≤ num_z * (x.G.n + 1) := Nat.mul_le_mul_left _ ha
    have h3 : den_z ≤ den_z * (x.G.n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hdist : M_e * (x.G.n + 1) = num_z * (x.G.n + 1) + den_z * (x.G.n + 1) + 2 * (x.G.n + 1) :=
      by dsimp only [M_e]; ring
    omega
  have hH_enc_le : ∀ x : ProfileInput k,
      let H := preprocessForcing k num den x
      let Sx := ∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i
      (encForcingTable H).length ≤ C_H * (Sx + 1) * (x.G.n + 1) ∧
      H.length ≤ 2 ^ k * Sx ∧
      listMax (fun e => e.1.length + e.2.length) H ≤ k + x.G.n := by
    intro x H Sx
    obtain ⟨hHlen, hHw⟩ := preprocessForcing_bounds k num den x
    have hlm : listMax (fun e => e.1.length + e.2.length) H ≤ k + x.G.n :=
      listMax_le fun e he => by obtain ⟨h1, h2⟩ := hHw e he; omega
    have henc : (encForcingTable H).length ≤ C_H * (Sx + 1) * (x.G.n + 1) := by
      rw [encForcingTable_apply]
      have h1 := length_encList_le (encPair encBits encBits) H (b := 2 * k + x.G.n + 1)
        fun e he => by
          rw [length_encPair, encBits_apply, encBits_apply]
          obtain ⟨he1, he2⟩ := hHw e he; omega
      have h2 : 2 * (2 * k + x.G.n + 1) + 1 ≤ (4 * k + 16) * (x.G.n + 1) := by
        have hk_le : 4 * k ≤ 4 * k * (x.G.n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have hdist : (4 * k + 16) * (x.G.n + 1) = 4 * k * (x.G.n + 1) + 16 * x.G.n + 16 := by ring
        omega
      calc (encList (encPair encBits encBits) H).length
          ≤ H.length * (2 * (2 * k + x.G.n + 1) + 1) := h1
        _ ≤ (2 ^ k * Sx) * ((4 * k + 16) * (x.G.n + 1)) := Nat.mul_le_mul hHlen h2
        _ = (2 ^ k * (4 * k + 16)) * Sx * (x.G.n + 1) := by ring
        _ ≤ C_H * (Sx + 1) * (x.G.n + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (by dsimp only [C_H]; omega) (Nat.le_succ Sx))
    exact ⟨henc, hHlen, hlm⟩
  have hsmall_len : ∀ (p : ProfileInput k × List Bool) (j : ℕ),
      let x := p.1
      let n := x.G.n
      let m_S := (2 * (k + 4) * n + T - 1) / T
      let a_fixed := n / D_A
      let e_reps := (num_z * a_fixed + den_z - 1) / den_z
      let t_reps := 2 ^ e_reps
      let total := k ^ m_S * (2 ^ k * (k * k + k)) * t_reps
      j ≤ total →
      let S := stage3SampleS n m_S (p.2.take (m_S * (n + 10)))
      let w_A := p.2.drop (m_S * (n + 10))
      let st := (stage3VerifierStep k)^[j]
        (preprocessForcing k num den x, (((x, (S, w_A)), ((m_S, a_fixed), t_reps)), (0, false)))
      (encSmall st.2).length + 1 ≤ C_sm * (p.2.length + 1) * (n + 1) ^ 2 := by
    rintro ⟨x, w⟩ j; dsimp only; intro hj
    set n := x.G.n
    set m_S := (2 * (k + 4) * n + T - 1) / T
    set a_fixed := n / D_A
    set e_reps := (num_z * a_fixed + den_z - 1) / den_z
    set t_reps := 2 ^ e_reps
    set total := k ^ m_S * (2 ^ k * (k * k + k)) * t_reps
    set S := stage3SampleS n m_S (w.take (m_S * (n + 10)))
    set w_A := w.drop (m_S * (n + 10))
    set st := (stage3VerifierStep k)^[j]
      (preprocessForcing k num den x, (((x, (S, w_A)), ((m_S, a_fixed), t_reps)), (0, false)))
    obtain ⟨_, h2, h3, _⟩ := stage3VerifierStep_iter_spec k
      (preprocessForcing k num den x) (((x, (S, w_A)), ((m_S, a_fixed), t_reps))) j
    have h23 : st.2 = (((x, (S, w_A)), ((m_S, a_fixed), t_reps)), (j, st.2.2.2)) :=
      Prod.ext h2 (Prod.ext h3 rfl)
    rw [h23]
    simp only [encSmall, encCtx, length_encPair, encUnary_apply, encBits_apply, encBool_apply,
      List.length_replicate, List.length_singleton]
    have hxp := length_encProfileInput_poly k x
    have hmS1 : m_S ≤ M_S * (n + 1) := hmS_le_n x
    have he1 : e_reps ≤ M_e * (n + 1) := he_le_n x
    have ha1 : a_fixed ≤ n + 1 := (Nat.div_le_self _ _).trans (Nat.le_succ _)
    have hN1 : 1 ≤ n + 1 := Nat.succ_pos _
    have hN2 : n + 1 ≤ (n + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hN1
    have hpw : 1 ≤ (n + 1) ^ 2 := hN1.trans hN2
    have hS_enc : (encList encUnary S).length ≤ 3 * M_S * (n + 1) ^ 2 := by
      have h1 := length_encList_le encUnary S (b := n) fun v hv => by
        rw [encUnary_apply, List.length_replicate]
        rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
        · dsimp only [S] at hv
          rw [stage3SampleS_eq, List.mem_map] at hv
          rcases hv with ⟨_, _, rfl⟩; simp [hn0]
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
          have him : i < m_S := by rw [length_stage3SampleS] at hi; exact hi
          have hget : S[i] = S.getD i n := (List.getD_eq_getElem _ _ hi).symm
          rw [hget, getD_stage3SampleS hn_pos _ him]; exact (Nat.mod_lt _ hn_pos).le
      rw [length_stage3SampleS] at h1
      have h2 : 2 * n + 1 ≤ 3 * (n + 1) := by omega
      calc (encList encUnary S).length ≤ m_S * (2 * n + 1) := h1
        _ ≤ (M_S * (n + 1)) * (3 * (n + 1)) := Nat.mul_le_mul hmS1 h2
        _ = 3 * M_S * (n + 1) ^ 2 := by ring
    have hwA_le : w_A.length ≤ w.length := by
      dsimp only [w_A]; rw [List.length_drop]; exact Nat.sub_le _ _
    have htr_sz : (encNat t_reps).length ≤ e_reps + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
    have hj_sz : (encNat j).length ≤ m_S * k.size + M_rt.size + e_reps + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      have h1 : total < 2 ^ (m_S * k.size + M_rt.size + e_reps + 1) := by
        have hk_lt : k ^ m_S ≤ 2 ^ (m_S * k.size) := by
          calc k ^ m_S ≤ (2 ^ k.size) ^ m_S := Nat.pow_le_pow_left (Nat.lt_size_self _).le _
            _ = 2 ^ (k.size * m_S) := by rw [← pow_mul]
            _ = 2 ^ (m_S * k.size) := by rw [Nat.mul_comm]
        have hmrt_lt : 2 ^ k * (k * k + k) ≤ 2 ^ M_rt.size :=
          (Nat.le_succ _).trans (Nat.lt_size_self M_rt).le
        calc total = k ^ m_S * (2 ^ k * (k * k + k)) * 2 ^ e_reps := rfl
          _ ≤ 2 ^ (m_S * k.size) * 2 ^ M_rt.size * 2 ^ e_reps :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hk_lt hmrt_lt)
          _ = 2 ^ (m_S * k.size + M_rt.size + e_reps) := by rw [← pow_add, ← pow_add]
          _ < 2 ^ (m_S * k.size + M_rt.size + e_reps + 1) :=
              Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
      exact (Nat.size_le_size hj).trans (Nat.size_le.mpr h1)
    have hC_ge : 16 * (5 * k + 32) * (n + 1) ^ 2 + 32 * M_S * (n + 1) ^ 2 +
        16 * (M_S * (k.size + 1) + M_e + M_rt.size + 4) * (n + 1) ^ 2 +
        128 * (w.length + 1) * (n + 1) ^ 2 ≤ C_sm * (w.length + 1) * (n + 1) ^ 2 := by
      have h1 : 1 ≤ w.length + 1 := Nat.succ_pos _
      let A_c := 16 * (5 * k + 32) + 32 * M_S + 16 * (M_S * (k.size + 1) + M_e + M_rt.size + 4)
      have h2 := Nat.mul_le_mul_left A_c (Nat.le_mul_of_pos_left ((n + 1) ^ 2) h1)
      have h3 : C_sm * (w.length + 1) * (n + 1) ^ 2 =
          A_c * ((w.length + 1) * (n + 1) ^ 2) + 128 * (w.length + 1) * (n + 1) ^ 2 := by
        dsimp only [C_sm, A_c]; ring
      have h4 : A_c * (n + 1) ^ 2 =
          16 * (5 * k + 32) * (n + 1) ^ 2 + 32 * M_S * (n + 1) ^ 2 +
          16 * (M_S * (k.size + 1) + M_e + M_rt.size + 4) * (n + 1) ^ 2 := by
        dsimp only [A_c]; ring
      omega
    have hsum1 : 8 * (encProfileInput k x).length ≤ 16 * (5 * k + 32) * (n + 1) ^ 2 := by
      have h1 : 16 * (5 * k + 32) * (n + 1) ^ 2 = 16 * ((5 * k + 32) * (n + 1) ^ 2) := by ring
      dsimp only [n] at h1 ⊢
      omega
    have hsum2 : 8 * (encList encUnary S).length ≤ 32 * M_S * (n + 1) ^ 2 := by
      have h1 : 8 * (3 * M_S * (n + 1) ^ 2) = 24 * M_S * (n + 1) ^ 2 := by ring
      have h2 : 24 * M_S * (n + 1) ^ 2 ≤ 32 * M_S * (n + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      omega
    have hsum3 : 8 * m_S + 8 * a_fixed + 8 * (encNat t_reps).length + 8 * (encNat j).length ≤
        16 * (M_S * (k.size + 1) + M_e + M_rt.size + 4) * (n + 1) ^ 2 := by
      have hmk : m_S * k.size ≤ M_S * k.size * (n + 1) := by
        calc m_S * k.size ≤ (M_S * (n + 1)) * k.size := Nat.mul_le_mul_right _ hmS1
          _ = M_S * k.size * (n + 1) := by ring
      have hmrt : M_rt.size ≤ M_rt.size * (n + 1) := Nat.le_mul_of_pos_right _ hN1
      have hdist : 16 * (M_S * (k.size + 1) + M_e + M_rt.size + 4) * (n + 1) =
          16 * (M_S * k.size * (n + 1)) + 16 * (M_S * (n + 1)) + 16 * (M_e * (n + 1)) +
          16 * (M_rt.size * (n + 1)) + 64 * (n + 1) := by ring
      have hle1 : 8 * m_S + 8 * a_fixed + 8 * (encNat t_reps).length + 8 * (encNat j).length ≤
          16 * (M_S * (k.size + 1) + M_e + M_rt.size + 4) * (n + 1) := by omega
      exact hle1.trans (Nat.mul_le_mul_left _ hN2)
    have hsum4 : 8 * w_A.length + 64 ≤ 128 * (w.length + 1) * (n + 1) ^ 2 := by
      have h1 : 8 * w_A.length + 64 ≤ 128 * (w.length + 1) := by omega
      exact h1.trans (Nat.le_mul_of_pos_right _ hpw)
    omega
  let R_it (p : ProfileInput k × List Bool) : ℕ :=
    let x := p.1
    let n := x.G.n
    let a_fixed := n / D_A
    let Sx := ∑ i ∈ Finset.range ((num * n) / den + 1), n.choose i
    (2 ^ (n - a_fixed) + 2 ^ k * Sx + 1) * ((k + 4) * (n + 1)) ^ d_qmax +
    (C_sm * (p.2.length + 1) * (n + 1) ^ 2) ^ d_sm +
    C_H * (Sx + 1) * (n + 1)
  let B_it (p : ProfileInput k × List Bool) : ℕ :=
    let x := p.1
    let n := x.G.n
    let Sx := ∑ i ∈ Finset.range ((num * n) / den + 1), n.choose i
    2 * (C_H * (Sx + 1) * (n + 1)) + C_sm * (p.2.length + 1) * (n + 1) ^ 2 + 1
  have hstep_uni : ∀ (p : ProfileInput k × List Bool) (j : ℕ),
      let x := p.1
      let n := x.G.n
      let m_S := (2 * (k + 4) * n + T - 1) / T
      let a_fixed := n / D_A
      let e_reps := (num_z * a_fixed + den_z - 1) / den_z
      let t_reps := 2 ^ e_reps
      let total := k ^ m_S * (2 ^ k * (k * k + k)) * t_reps
      j ≤ total →
      let S := stage3SampleS n m_S (p.2.take (m_S * (n + 10)))
      let w_A := p.2.drop (m_S * (n + 10))
      let st := (stage3VerifierStep k)^[j]
        (preprocessForcing k num den x, (((x, (S, w_A)), ((m_S, a_fixed), t_reps)), (0, false)))
      (2 ^ (st.2.1.1.1.G.n - st.2.1.2.1.2) + st.1.length + 1) *
        (st.2.1.1.1.G.n + listMax (fun e => e.1.length + e.2.length) st.1 + 1) ^ d_q +
      ((encSmall st.2).length + 1) ^ d_sm + (encForcingTable st.1).length ≤ R_it p ∧
      (encSt st).length ≤ B_it p := by
    rintro ⟨x, w⟩ j; dsimp only; intro hj
    set n := x.G.n
    set m_S := (2 * (k + 4) * n + T - 1) / T
    set a_fixed := n / D_A
    set e_reps := (num_z * a_fixed + den_z - 1) / den_z
    set t_reps := 2 ^ e_reps
    set S := stage3SampleS n m_S (w.take (m_S * (n + 10)))
    set w_A := w.drop (m_S * (n + 10))
    set st := (stage3VerifierStep k)^[j]
      (preprocessForcing k num den x, (((x, (S, w_A)), ((m_S, a_fixed), t_reps)), (0, false)))
    obtain ⟨h1, h2, _, _⟩ := stage3VerifierStep_iter_spec k
      (preprocessForcing k num den x) (((x, (S, w_A)), ((m_S, a_fixed), t_reps))) j
    obtain ⟨hHenc, hHlen, hHlm⟩ := hH_enc_le x
    have hsm := hsmall_len (x, w) j hj
    have hsm_pow : ((encSmall st.2).length + 1) ^ d_sm ≤
        (C_sm * (w.length + 1) * (n + 1) ^ 2) ^ d_sm := Nat.pow_le_pow_left hsm d_sm
    have hM_le : n + listMax (fun e => e.1.length + e.2.length)
        (preprocessForcing k num den x) + 1 ≤ (k + 4) * (n + 1) := by
      have hk_le : k ≤ k * (n + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos _)
      have hdist : (k + 4) * (n + 1) = k * (n + 1) + 4 * n + 4 := by ring
      omega
    have hM_pow : (n + listMax (fun e => e.1.length + e.2.length)
        (preprocessForcing k num den x) + 1) ^ d_q ≤ ((k + 4) * (n + 1)) ^ d_qmax :=
      (Nat.pow_le_pow_left hM_le d_q).trans
        (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (Nat.succ_pos _)) (le_max_left _ _))
    have hterm1 :
        (2 ^ (st.2.1.1.1.G.n - st.2.1.2.1.2) + st.1.length + 1) *
          (st.2.1.1.1.G.n + listMax (fun e => e.1.length + e.2.length) st.1 + 1) ^ d_q ≤
        (2 ^ (n - a_fixed) + 2 ^ k *
          (∑ i ∈ Finset.range ((num * n) / den + 1), n.choose i) + 1) *
          ((k + 4) * (n + 1)) ^ d_qmax := by
      rw [h1, h2]; dsimp only
      exact Nat.mul_le_mul (by dsimp only [n]; omega) hM_pow
    refine ⟨?_, ?_⟩
    · dsimp only [R_it]
      exact Nat.add_le_add (Nat.add_le_add hterm1 hsm_pow) (by rw [h1]; exact hHenc)
    · dsimp only [encSt, B_it]; rw [length_encPair, h1, Nat.add_right_comm]
      exact Nat.add_le_add_right
        (Nat.add_le_add (Nat.mul_le_mul_left 2 hHenc) ((Nat.le_succ _).trans hsm)) 1
  have _ : Inhabited (ProfileInput k) :=
    ⟨⟨⟨0, [], rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ hi _ _ => absurd hi (Nat.not_lt_zero _)⟩, ⟨fun _ => 0, by simp⟩⟩⟩
  have hiter := ComputableInO.iterate hcount_o hinit_o hstep_o (R := R_it) (Q := R_it) (B := B_it)
    (fun p j hj => (hstep_uni p j hj).1)
    (fun p j hj => (hstep_uni p j hj).1)
    (fun p j hj => (hstep_uni p j hj).2)
  have hext : ComputableInO (fun st : ForcingTable × Stage3Small k => st.2.2.2) encSt encBool
      (fun st => 4 * (encSt st).length + 4) (fun st => 4 * (encSt st).length + 4) := by
    have h1 := (ComputableInO.snd encNat encBool).comp
      ((ComputableInO.snd encCtx (encPair encNat encBool)).comp
        (ComputableInO.snd encForcingTable encSmall))
    refine h1.mono 1 (fun st => ?_) (fun st => ?_)
    all_goals
      dsimp only [Function.comp_apply, encSt, encSmall]
      rw [length_encPair, length_encPair]
      omega
  have hiter_ext := hext.comp hiter
  have hfin : ComputableInO (stage3Verifier k num den D_A T N_0 num_z den_z) encIn encBool _ _ :=
    (ComputableInO.ite (hlt_deg.inO.comp hxfst) hbrSmall hiter_ext).of_enc_eq fun p =>
      congrArg encBool (by
        dsimp only [stage3Verifier, Function.comp_apply]
        by_cases h : p.1.G.n < N_0 <;> simp [h])
  let d_x := max (max (max d_lt d_tot) (max d_q0 d_Sb)) (max d_nm d_mat)
  let d_p := max (max (max d_qmax d_prep) (2 * d_w + 4)) (2 * d_x + 4)
  obtain ⟨K, hbd_both⟩ := stage3Verifier_mono_bound k num den D_A T N_0 num_z den_z
    d_lt d_tot d_prep d_q0 d_Sb d_nm d_mat d_tk d_dr d_S d_sm d_qmax
  refine ⟨d_p, hfin.mono K (fun p => ?_) (fun p => ?_)⟩
  · have h := hbd_both p
    have hstF := (hstep_uni p (k ^ ((2 * (k + 4) * p.1.G.n + T - 1) / T) *
      (2 ^ k * (k * k + k)) * 2 ^ ((num_z * (p.1.G.n / D_A) + den_z - 1) / den_z)) le_rfl).2
    have hlm0 : listMax List.length ([] : List (List Bool)) = 0 :=
      Nat.le_zero.mp (listMax_le fun _ h => absurd h List.not_mem_nil)
    have hbrS : (2 ^ (p.1.G.n - (∅ : Finset (Fin p.1.G.n)).card) +
        ([] : List (List Bool)).length + 1) *
        (p.1.G.n + listMax List.length ([] : List (List Bool)) + 1) ^ d_qf ≤
        (2 ^ p.1.G.n + 1) * (p.1.G.n + 1) ^ d_qmax := by
      simp only [Finset.card_empty, Nat.sub_zero, List.length_nil, add_zero, hlm0]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
    dsimp only [Function.comp_apply, stage3MonoLhs, stage3MonoRhs, R_it, B_it, M_S, M_e, M_rt,
      C_sm, C_H, encIn, d_x, d_p, d_w, d_qmax] at h hstF hbrS ⊢
    split_ifs at h ⊢ <;> omega
  · have h := hbd_both p
    have hstF := (hstep_uni p (k ^ ((2 * (k + 4) * p.1.G.n + T - 1) / T) *
      (2 ^ k * (k * k + k)) * 2 ^ ((num_z * (p.1.G.n / D_A) + den_z - 1) / den_z)) le_rfl).2
    have hlm0 : listMax List.length ([] : List (List Bool)) = 0 :=
      Nat.le_zero.mp (listMax_le fun _ h => absurd h List.not_mem_nil)
    have hbrS : (2 ^ (p.1.G.n - (∅ : Finset (Fin p.1.G.n)).card) +
        ([] : List (List Bool)).length + 1) *
        (p.1.G.n + listMax List.length ([] : List (List Bool)) + 1) ^ d_qf ≤
        (2 ^ p.1.G.n + 1) * (p.1.G.n + 1) ^ d_qmax := by
      simp only [Finset.card_empty, Nat.sub_zero, List.length_nil, add_zero, hlm0]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
    set total := k ^ ((2 * (k + 4) * p.1.G.n + T - 1) / T) *
      (2 ^ k * (k * k + k)) * 2 ^ ((num_z * (p.1.G.n / D_A) + den_z - 1) / den_z)
    have hnat_sq : (encNat total).length ≤ ((encNat total).length + 1) ^ 2 := by
      rw [sq]; exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hsub_loop : R_it p + B_it p + (encNat total).length ≤
        (total + 1) * (R_it p + B_it p + ((encNat total).length + 1) ^ 2) :=
      (Nat.add_le_add_left hnat_sq _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    dsimp only [Function.comp_apply, stage3MonoLhs, stage3MonoRhs, R_it, B_it, M_S, M_e, M_rt,
      C_sm, C_H, encIn, d_x, d_p, d_w, d_qmax, total] at h hstF hbrS hsub_loop ⊢
    split_ifs at h ⊢ <;> omega

end Papers.arxiv_2607_27159
