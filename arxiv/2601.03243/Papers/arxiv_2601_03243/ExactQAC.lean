module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, Kewen Wu,
   "$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)",
   arXiv:2601.03243, https://arxiv.org/abs/2601.03243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2601_03243.BaseQACNekomata
public import Papers.arxiv_2601_03243.NekomataParity
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact $O(2^n)$-Size $\mathsf{QAC}$ Nekomata, Parity, and Polylogarithmic Fanout

This module proves Corollaries `cor:exact_qac0`, `cor:qac0_exact_intro`, and `cor:poly-log-fan`
of `arXiv:2601.03243`: exact $n$-qubit nekomata preparation and exact parity computation in
constant-depth $O(2^n)$-size $\mathsf{QAC}$, and exact fanout $\mathsf{F}_{\log^d n}$ in
constant-depth $\mathrm{poly}(n)$-size $\mathsf{QAC}$.

## Main results

* `Papers.arxiv_2601_03243.cor_exact_qac0`: exact $n$-qubit nekomata in constant-depth
  $O(2^n)$-size $\mathsf{QAC}$.
* `Papers.arxiv_2601_03243.cor_qac0_exact_intro`: exact parity in constant-depth
  $O(2^n)$-size $\mathsf{QAC}$.
* `Papers.arxiv_2601_03243.cor_poly_log_fan`: exact polylogarithmic fanout in constant-depth
  polynomial-size $\mathsf{QAC}$.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset

/-- Helper: `4 L^2 + 2 L + 1 ≤ 2^L` for all `L ≥ 10`. -/
private theorem quad_le_two_pow_of_ten_le {L : ℕ} (hL : 10 ≤ L) :
    4 * L ^ 2 + 2 * L + 1 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    rw [hsq, Nat.pow_succ 2 k]
    nlinarith

/-- Helper: `8 * L ≤ 2 ^ L` for all `L ≥ 10`. -/
private theorem eight_mul_le_two_pow {L : ℕ} (hL : 10 ≤ L) : 8 * L ≤ 2 ^ L := by
  have := quad_le_two_pow_of_ten_le hL; nlinarith

/-- **Corollary `cor:exact_qac0`** (`arXiv:2601.03243`, §3):
There exists a constant-depth `O(2^n)`-size `QAC` circuit that **exactly** prepares an
`n`-qubit nekomata. -/
theorem cor_exact_qac0 :
    ∃ (d c : ℕ), ∀ n : ℕ, ∃ (m : ℕ) (C : LayeredCircuit (n + m)),
      C.IsOver QACGateSet ∧ C.depth ≤ d ∧ C.size ≤ c * 2 ^ n ∧
      IsNekomata n m (C.run (zeroStr (n + m))) := by
  refine ⟨1024, 5000, fun n => ?_⟩
  by_cases hn : n < 1024
  · obtain ⟨C, hCB, hCd, hCg, hnek⟩ := small_cat_nekomata n
    refine ⟨0, C, hCB, by omega, ?_, hnek⟩
    have hsz : C.size ≤ 2 * n := by rw [LayeredCircuit.size_eq_gateCount_add]; omega
    have hn_le : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    nlinarith [Nat.one_le_two_pow (n := n)]
  · push Not at hn
    let L : ℕ := Nat.log 2 n
    have hL_ge : 10 ≤ L := by
      have : 10 = Nat.log 2 1024 := by decide
      rw [this]; exact Nat.log_mono_right hn
    have h2L_le : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    let k : ℕ := 4 * L
    have hk_ge : 40 ≤ k := by dsimp only [k]; omega
    let r : ℕ := (n + k - 1) / k
    have hr_ge : 2 ≤ r := by
      have h80 : 2 * k ≤ n + k - 1 := by
        have h8L : 8 * L ≤ 2 ^ L := eight_mul_le_two_pow hL_ge
        dsimp only [k]; omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h80
    have hrk_ge : n ≤ r * k := by
      have hdiv := Nat.div_add_mod (n + k - 1) k
      have hmod := Nat.mod_lt (n + k - 1) (by omega : 0 < k)
      have hmul : k * r = r * k := mul_comm k r
      dsimp only [r] at hmul ⊢; omega
    have hr_le : r ≤ n / k + 1 := by
      have : n + k - 1 ≤ n + k := by omega
      calc r = (n + k - 1) / k := rfl
        _ ≤ (n + k) / k := Nat.div_le_div_right this
        _ = n / k + 1 := Nat.add_div_right n (by omega)
    -- Bound `r * (2 * r) ^ r ≤ 2 ^ n` and `r * k * (2 * k) ^ k ≤ 2 ^ n`!
    have hr_exp : r * (2 * r) ^ r ≤ 2 ^ n := by
      have h2r_le : 2 * r ≤ 2 ^ (L + 1) := by
        have hnk : n / k ≤ n / 4 := Nat.div_le_div_left (by omega) (by omega)
        have : 2 * r ≤ n := by omega
        omega
      have hr_le_2 : r ≤ 2 ^ (L + 1) := by omega
      have hexp_le : (r + 1) * (L + 1) ≤ n := by
        have hmul : k * (n / k) ≤ n := Nat.mul_div_le n k
        have h2L1 : 2 * (L + 1) ≤ k := by dsimp only [k]; omega
        have h1 : (n / k) * (L + 1) * 2 ≤ n := by nlinarith
        have h2 : 4 * (L + 1) ≤ 2 ^ L := by
          have := eight_mul_le_two_pow hL_ge; omega
        nlinarith
      calc r * (2 * r) ^ r
          ≤ 2 ^ (L + 1) * (2 ^ (L + 1)) ^ r :=
            Nat.mul_le_mul hr_le_2 (Nat.pow_le_pow_left h2r_le r)
        _ = 2 ^ ((r + 1) * (L + 1)) := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hexp_le
    have hk_exp : r * (k * (2 * k) ^ k) ≤ 2 ^ n := by
      have h2k_le : 2 * k ≤ 2 ^ L := by
        dsimp only [k]; have := eight_mul_le_two_pow hL_ge; omega
      have hk_le : k ≤ 2 ^ L := by omega
      have hr_le_n : r ≤ 2 ^ (L + 1) := by
        have hnk : n / k ≤ n / 4 := Nat.div_le_div_left (by omega) (by omega)
        omega
      have hexp : L + 1 + L + L * k ≤ 2 ^ L := by
        have hq := quad_le_two_pow_of_ten_le hL_ge
        dsimp only [k]; nlinarith
      calc r * (k * (2 * k) ^ k)
          ≤ 2 ^ (L + 1) * (2 ^ L * (2 ^ L) ^ k) :=
            Nat.mul_le_mul hr_le_n (Nat.mul_le_mul hk_le (Nat.pow_le_pow_left h2k_le k))
        _ = 2 ^ (L + 1 + L + L * k) := by
            rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
        _ ≤ 2 ^ (2 ^ L) := Nat.pow_le_pow_right (by norm_num) hexp
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h2L_le
    -- Build exact `r`-qubit nekomata `U_r` and exact `F_{k-1}` fanout circuit `F_k`!
    obtain ⟨m_r, U_r, hUrB, hUrd, hUrg, hUrq, hUrnek⟩ := base_qac_nekomata r hr_ge
    obtain ⟨m_k, U_k, hUkB, hUkd, hUkg, hUkq, hUknek⟩ := base_qac_nekomata (k - 1) (by omega)
    obtain ⟨P_k, hPkB, hPkd, hPkg, hPkpar⟩ :=
      parity_of_nekomata subset_rfl gateSetInvClosed_QAC U_k hUkB hUknek
    obtain ⟨F_k, hFkB, hFkd, hFkg, hFkfan⟩ := fanout_of_parity subset_rfl P_k hPkB hPkpar
    -- Fan out each of the `r` qubits of `U_r` by `k - 1` copies in parallel!
    -- Total qubits: `r * k` data qubits (first `n` are nekomata, rest `r*k - n` in garbage)
    --   + `m_r` (from `U_r`) + `r * a_k` (clean ancillas for the `r` copies of `F_k`),
    -- where `a_k = (k - 1) + m_k`.
    let a_k : ℕ := (k - 1) + m_k
    let m_tot : ℕ := (r * k - n) + m_r + r * a_k
    let Ntot : ℕ := n + m_tot
    have hNtot : Ntot = r * k + m_r + r * a_k := by dsimp only [Ntot, m_tot]; omega
    -- Wire embeddings:
    -- `U_r` acts on `{0, k, 2k, ..., (r-1)k}` (the first qubit of each block of `k`) + `m_r` block!
    let eUr : Fin (r + m_r) ↪ Fin Ntot :=
      ⟨fun i =>
        if hi : i.1 < r then ⟨i.1 * k, by
          have h1 := Nat.mul_le_mul_right k (show i.1 + 1 ≤ r by omega)
          rw [add_mul, one_mul] at h1; omega⟩
        else ⟨r * k + (i.1 - r), by omega⟩,
       fun a b h => by
        have hv := congrArg Fin.val h; dsimp only at hv
        split_ifs at hv with ha hb hb
        · dsimp only at hv
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) hv)
        · have h1 := Nat.mul_le_mul_right k (show a.1 + 1 ≤ r by omega)
          rw [add_mul, one_mul] at h1; dsimp only at hv; omega
        · have h1 := Nat.mul_le_mul_right k (show b.1 + 1 ≤ r by omega)
          rw [add_mul, one_mul] at h1; dsimp only at hv; omega
        · dsimp only at hv; exact Fin.ext (by omega)⟩
    -- Copy `j ∈ Fin r` of `F_k : LayeredCircuit ((k - 1) + 1 + a_k)` acts on:
    --   control `j * k`, targets `j * k + 1 .. j * k + (k - 1)`, ancillas `r*k + m_r + j*a_k ..`.
    let eFk (j : Fin r) : Fin ((k - 1) + 1 + a_k) ↪ Fin Ntot :=
      ⟨fun t =>
        if ht : t.1 < k then ⟨j.1 * k + t.1, by
          have h1 := Nat.mul_le_mul_right k (show j.1 + 1 ≤ r by omega)
          rw [add_mul, one_mul] at h1; omega⟩
        else ⟨r * k + m_r + j.1 * a_k + (t.1 - k), by
          have h1 := Nat.mul_le_mul_right a_k (show j.1 + 1 ≤ r by omega)
          rw [add_mul, one_mul] at h1; omega⟩,
       fun a b h => by
        have hv := congrArg Fin.val h; dsimp only at hv
        split_ifs at hv with ha hb hb
        · dsimp only at hv; exact Fin.ext (by omega)
        · have h1 := Nat.mul_le_mul_right k (show j.1 + 1 ≤ r by omega)
          rw [add_mul, one_mul] at h1; dsimp only at hv; omega
        · have h1 := Nat.mul_le_mul_right k (show j.1 + 1 ≤ r by omega)
          rw [add_mul, one_mul] at h1; dsimp only at hv; omega
        · dsimp only at hv; exact Fin.ext (by omega)⟩
    have heFk_apply : ∀ (j : Fin r) (t : Fin ((k - 1) + 1 + a_k)),
        (eFk j t : ℕ) = if t.1 < k then j.1 * k + t.1 else r * k + m_r + j.1 * a_k + (t.1 - k) :=
      fun j t => by
        change (if ht : t.1 < k then (⟨j.1 * k + t.1, _⟩ : Fin Ntot)
          else ⟨r * k + m_r + j.1 * a_k + (t.1 - k), _⟩).1 = _
        split_ifs <;> rfl
    have hFk_disj : ((List.finRange r).map fun j => F_k.mapWires (eFk j)).Pairwise
        (fun C₁ C₂ => ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) := by
      rw [List.pairwise_map]
      exact (List.nodup_finRange r).imp fun {j₁ j₂} hj =>
        LayeredCircuit.disjoint_mapWires_of_disjoint (fun a b heq => by
          have hv := congrArg Fin.val heq
          rw [heFk_apply, heFk_apply] at hv
          split_ifs at hv with ha hb hb
          · have hq := congrArg (· / k) (show k * j₁.1 + a.1 = k * j₂.1 + b.1 by
              rw [mul_comm k j₁.1, mul_comm k j₂.1]; exact hv)
            rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
              Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb] at hq
            exact hj (Fin.ext (by omega))
          · have h1 := Nat.mul_le_mul_right k (show j₁.1 + 1 ≤ r by omega)
            rw [add_mul, one_mul] at h1; omega
          · have h1 := Nat.mul_le_mul_right k (show j₂.1 + 1 ≤ r by omega)
            rw [add_mul, one_mul] at h1; omega
          · have ha' : a.1 - k < a_k := by omega
            have hb' : b.1 - k < a_k := by omega
            have hak : 0 < a_k := by dsimp only [a_k]; omega
            have hq := congrArg (· / a_k)
              (show a_k * j₁.1 + (a.1 - k) = a_k * j₂.1 + (b.1 - k) by
                rw [mul_comm a_k j₁.1, mul_comm a_k j₂.1]; omega)
            rw [Nat.mul_add_div hak, Nat.mul_add_div hak,
              Nat.div_eq_of_lt ha', Nat.div_eq_of_lt hb'] at hq
            exact hj (Fin.ext (by omega))) _ _
    let CUr : LayeredCircuit Ntot := U_r.mapWires eUr
    let CFpar : LayeredCircuit Ntot :=
      LayeredCircuit.parallel ((List.finRange r).map fun j => F_k.mapWires (eFk j)) hFk_disj
    let C : LayeredCircuit Ntot := CUr.comp CFpar
    have hCB : C.IsOver QACGateSet :=
      LayeredCircuit.isOver_comp (LayeredCircuit.isOver_mapWires eUr hUrB)
        (LayeredCircuit.isOver_parallel _ hFk_disj fun D hD => by
          rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
          exact LayeredCircuit.isOver_mapWires _ hFkB)
    have hCd : C.depth ≤ 1024 := by
      have hFk_d : F_k.depth ≤ 4 * 110 + 11 := by omega
      have hCFd : CFpar.depth ≤ 4 * 110 + 11 :=
        LayeredCircuit.depth_parallel_le _ hFk_disj fun D hD => by
          rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
          rw [LayeredCircuit.depth_mapWires]; exact hFk_d
      simp only [C, CUr, LayeredCircuit.depth_comp, LayeredCircuit.depth_mapWires]; omega
    have hCsz : C.size ≤ 5000 * 2 ^ n := by
      have h1pow : (2 * (k - 1)) ^ (k - 1) ≤ (2 * k) ^ k := by
        calc (2 * (k - 1)) ^ (k - 1) ≤ (2 * k) ^ (k - 1) := Nat.pow_le_pow_left (by omega) _
          _ ≤ (2 * k) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have h1prod : 2 * (k - 1) * (2 * (k - 1)) ^ (k - 1) ≤ 2 * k * (2 * k) ^ k :=
        Nat.mul_le_mul (by omega) h1pow
      have hak_bd : a_k ≤ 2 * k * (2 * k) ^ k + 10 := by dsimp only [a_k]; omega
      have hFkg_bd : F_k.gateCount ≤ 2020 * (k * (2 * k) ^ k + k) + 30 := by
        have hmk : m_k ≤ 2 * k * (2 * k) ^ k + 10 := by omega
        have hUkg' : U_k.gateCount ≤ 500 * (k * (2 * k) ^ k + k) := by
          calc U_k.gateCount ≤ 500 * ((k - 1) * (2 * (k - 1)) ^ (k - 1) + (k - 1)) := hUkg
            _ ≤ 500 * (k * (2 * k) ^ k + k) := by
              have : (k - 1) * (2 * (k - 1)) ^ (k - 1) ≤ k * (2 * k) ^ k :=
                Nat.mul_le_mul (by omega) h1pow
              omega
        have h2k : 2 * k * (2 * k) ^ k = 2 * (k * (2 * k) ^ k) := by ring
        omega
      have hCFg : CFpar.gateCount ≤ r * (2020 * (k * (2 * k) ^ k + k) + 30) := by
        dsimp only [CFpar]; rw [LayeredCircuit.gateCount_parallel]
        calc (((List.finRange r).map fun j => F_k.mapWires (eFk j)).map
                LayeredCircuit.gateCount).sum
            ≤ ((List.finRange r).map fun _ => 2020 * (k * (2 * k) ^ k + k) + 30).sum := by
              rw [List.map_map]
              refine List.sum_le_sum fun j _ => ?_
              simp only [Function.comp_apply, LayeredCircuit.gateCount_mapWires]; exact hFkg_bd
          _ = r * (2020 * (k * (2 * k) ^ k + k) + 30) := by simp
      have h2n_ge : 1024 ≤ 2 ^ n := by
        calc 1024 = 2 ^ 10 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h80 : 80 ≤ (2 * k) ^ k :=
        (show 80 ≤ (2 * k) ^ 1 by rw [pow_one]; omega).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
      have hrk_small : 80 * (r * k) ≤ 2 ^ n := by
        calc 80 * (r * k) = r * (k * 80) := by ring
          _ ≤ r * (k * (2 * k) ^ k) := Nat.mul_le_mul_left r (Nat.mul_le_mul_left k h80)
          _ ≤ 2 ^ n := hk_exp
      have hr_small : 80 * r ≤ 2 ^ n :=
        (Nat.mul_le_mul_left 80 (Nat.le_mul_of_pos_right r (by omega : 0 < k))).trans hrk_small
      have hCg_tot : C.gateCount ≤ 4900 * 2 ^ n := by
        simp only [C, CUr, LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_mapWires]
        have hexpCF : r * (2020 * (k * (2 * k) ^ k + k) + 30) =
            2020 * (r * (k * (2 * k) ^ k)) + 2020 * (r * k) + 30 * r := by ring
        have hexpUr : 500 * (r * (2 * r) ^ r + r) = 500 * (r * (2 * r) ^ r) + 500 * r := by ring
        rw [hexpCF] at hCFg
        rw [hexpUr] at hUrg
        omega
      have hNtot_bd : Ntot ≤ 100 * 2 ^ n := by
        have hmr_bd : m_r ≤ 2 * r * (2 * r) ^ r + 10 := by omega
        have h2rr : 2 * r * (2 * r) ^ r = 2 * (r * (2 * r) ^ r) := by ring
        have hrak : r * a_k ≤ r * (2 * k * (2 * k) ^ k + 10) := Nat.mul_le_mul_left r hak_bd
        have hrak2 : r * (2 * k * (2 * k) ^ k + 10) =
            2 * (r * (k * (2 * k) ^ k)) + 10 * r := by ring
        rw [h2rr] at hmr_bd
        rw [hrak2] at hrak
        omega
      rw [LayeredCircuit.size_eq_gateCount_add]; omega
    -- Verify `IsNekomata n m_tot (C.run (zeroStr Ntot))`!
    obtain ⟨φ₀, φ₁, hφ₀, hφ₁, hUr_eq⟩ := isNekomata_iff.mp hUrnek
    -- After `CUr`, we have `(1/√2) (|0^{rk}⟩|φ₀⟩ + |b_1⟩|φ₁⟩) |0^{r a_k}⟩`, and `CFpar` maps
    -- `0^{rk}` to `0^{rk}` and `b_1` (1 at each `j*k`) to `1^{rk}` while preserving `φ₀, φ₁` and
    -- keeping all `r * a_k` ancillas `0`!
    let mkState (c : Bool) (φ : Qubits m_r) : Qubits m_tot :=
      WithLp.toLp 2 fun y =>
        if (∀ t : Fin (r * k - n), y ⟨t.1, by dsimp only [m_tot]; omega⟩ = c) ∧
            (∀ t : Fin (r * a_k), y ⟨(r * k - n) + m_r + t.1, by dsimp only [m_tot]; omega⟩ = false)
        then φ.ofLp fun i => y ⟨(r * k - n) + i.1, by dsimp only [m_tot]; omega⟩
        else 0
    have hmk_norm : ∀ (c : Bool) (φ : Qubits m_r), ‖φ‖ = 1 → ‖mkState c φ‖ = 1 := by
      intro c φ hφ
      have hsq : ‖mkState c φ‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        let emb (u : Fin m_r → Bool) : Fin m_tot → Bool := fun i =>
          if h1 : i.1 < r * k - n then c
          else if h2 : i.1 < (r * k - n) + m_r then u ⟨i.1 - (r * k - n), by omega⟩
          else false
        have hemb_inj : Function.Injective emb := by
          intro u₁ u₂ h; funext i
          have := congrFun h ⟨(r * k - n) + i.1, by dsimp only [m_tot]; omega⟩
          have h1 : ¬((r * k - n) + i.1 < r * k - n) := by omega
          have h2 : (r * k - n) + i.1 < (r * k - n) + m_r := by omega
          simpa [emb, h1, h2] using this
        have hsum_eq : ∑ y : Fin m_tot → Bool, ‖(mkState c φ).ofLp y‖ ^ 2 =
            ∑ u : Fin m_r → Bool, ‖φ.ofLp u‖ ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
          · rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp only [mkState]
            have hcond : (∀ t : Fin (r * k - n), emb u ⟨t.1, by dsimp only [m_tot]; omega⟩ = c) ∧
                (∀ t : Fin (r * a_k),
                  emb u ⟨(r * k - n) + m_r + t.1, by dsimp only [m_tot]; omega⟩ = false) := by
              refine ⟨fun t => by simp [emb, t.2], fun t => ?_⟩
              have h1 : ¬((r * k - n) + m_r + t.1 < r * k - n) := by omega
              have h2 : ¬((r * k - n) + m_r + t.1 < (r * k - n) + m_r) := by omega
              simp [emb, h1, h2]
            rw [ite_eq_left hcond]
            have harg : (fun i : Fin m_r => emb u ⟨(r * k - n) +
              i.1, by dsimp only [m_tot]; omega⟩) = u := by
              funext i
              have h1 : ¬((r * k - n) + i.1 < r * k - n) := by omega
              have h2 : (r * k - n) + i.1 < (r * k - n) + m_r := by omega
              simp [emb, h1, h2]
            rw [harg]
          · intro y _ hy
            simp only [mkState]
            split_ifs with hcond
            · exfalso; apply hy; rw [Finset.mem_image]
              refine ⟨fun i => y ⟨(r * k - n) + i.1, by dsimp only [m_tot]; omega⟩,
                Finset.mem_univ _, ?_⟩
              funext i; dsimp only [emb]
              split_ifs with h1 h2
              · exact (hcond.1 ⟨i.1, h1⟩).symm
              · congr 1; apply Fin.ext; dsimp; omega
              · have hlt : i.1 - ((r * k - n) + m_r) < r * a_k := by dsimp only [m_tot] at *; omega
                have := (hcond.2 ⟨i.1 - ((r * k - n) + m_r), hlt⟩).symm
                convert this using 2; apply Fin.ext; dsimp; omega
            · simp
        rw [hsum_eq, ← EuclideanSpace.norm_sq_eq, hφ, one_pow]
      nlinarith [norm_nonneg (mkState c φ)]
    refine ⟨m_tot, C, hCB, hCd, hCsz, isNekomata_iff.mpr ⟨mkState false φ₀, mkState true φ₁,
      hmk_norm false φ₀ hφ₀, hmk_norm true φ₁ hφ₁, ?_⟩⟩
    -- Show `CFpar.eval (embedState eUr (zeroStr Ntot) (tensorState (ket (if c then oneStr r else
    -- zeroStr r)) φ))`
    -- equals `tensorState (ket (if c then oneStr n else zeroStr n)) (mkState c φ)`!
    have hCF_branch : ∀ (c : Bool) (φ : Qubits m_r),
        CFpar.eval (embedState eUr (zeroStr Ntot)
          (tensorState (ket (fun _ : Fin r => c)) φ)) =
        tensorState (ket (fun _ : Fin n => c)) (mkState c φ) := by
      intro c φ
      have heUr_val : ∀ i : Fin (r + m_r),
          (eUr i : ℕ) = if i.1 < r then i.1 * k else r * k + (i.1 - r) := fun i => by
        change (if hi : i.1 < r then (⟨i.1 * k, _⟩ : Fin Ntot) else ⟨r * k + (i.1 - r), _⟩).1 = _
        split_ifs <;> rfl
      rw [embedState_eq_sum, map_sum]
      have hket_CF : ∀ (u : Fin m_r → Bool),
          CFpar.eval (ket (glue eUr (joinBits (fun _ : Fin r => c) u) (zeroStr Ntot))) =
            ket (fun q : Fin Ntot =>
              if h1 : q.1 < r * k then c
              else if h2 : q.1 < r * k + m_r then u ⟨q.1 - r * k, by omega⟩
              else false) := by
        intro u
        let xStart : Fin Ntot → Bool := glue eUr (joinBits (fun _ : Fin r => c) u) (zeroStr Ntot)
        dsimp only [CFpar]; rw [LayeredCircuit.eval_parallel]
        have hstep : ∀ (t : ℕ) (ht : t ≤ r),
            (LayeredCircuit.concat (((List.finRange r).take t).map fun j =>
              F_k.mapWires (eFk j))).eval (ket xStart) =
              ket (fun q : Fin Ntot =>
                if q.1 < t * k then c else xStart q) := by
          intro t ht
          induction t with
          | zero => simp
          | succ t ih =>
            have hlt : t < (List.finRange r).length := by simp; omega
            rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton]
            have hcat_app : ∀ (A B : List (LayeredCircuit Ntot)) (ψ : Qubits Ntot),
                (LayeredCircuit.concat (A ++ B)).eval ψ =
                  (LayeredCircuit.concat B).eval ((LayeredCircuit.concat A).eval ψ) := by
              intro A B ψ; induction A generalizing ψ with
              | nil => simp
              | cons a A ihA => simp [ihA]
            rw [hcat_app, ih (by omega)]
            simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
              LayeredCircuit.eval_comp, LayeredCircuit.eval_empty]
            let j₀ : Fin r := ⟨t, ht⟩
            have hget : (List.finRange r)[t]'hlt = j₀ := by simp [j₀]
            rw [hget]
            let y0 : Fin Ntot → Bool := fun q => if q.1 < t * k then c else xStart q
            have hcomp : y0 ∘ eFk j₀ = joinBits (Fin.cons c (zeroStr (k - 1))) (zeroStr a_k) := by
              funext s
              rw [Function.comp_apply]
              dsimp only [y0]
              have hvFk : (eFk j₀ s : ℕ) =
                  if s.1 < k then t * k + s.1 else r * k + m_r + t * a_k + (s.1 - k) :=
                heFk_apply j₀ s
              by_cases hs : s.1 < k
              · rw [ite_eq_left hs] at hvFk
                have hnotlt : ¬((eFk j₀ s : ℕ) < t * k) := by omega
                rw [ite_eq_right hnotlt]
                by_cases hs0 : s.1 = 0
                · have heq : eFk j₀ s = eUr ⟨t, by omega⟩ := by
                    apply Fin.ext; rw [hvFk, heUr_val]
                    have ht' : t < r := by omega
                    simp [ht', hs0]
                  dsimp only [xStart]; rw [heq, glue_apply_emb]
                  have hs' : s = Fin.castAdd a_k 0 := Fin.ext (by simp [hs0])
                  rw [hs', joinBits_castAdd, Fin.cons_zero]
                  have hcast : (⟨t, by omega⟩ : Fin (r + m_r)) = Fin.castAdd m_r ⟨t, ht⟩ :=
                    Fin.ext rfl
                  rw [hcast, joinBits_castAdd]
                · have hnotUr : ∀ i : Fin (r + m_r), eUr i ≠ eFk j₀ s := by
                    intro i hi
                    have hv := congrArg Fin.val hi; rw [heUr_val, hvFk] at hv
                    split_ifs at hv with hi1
                    · have hmod := congrArg (· % k) (show k * i.1 = k * t + s.1 by
                        rw [mul_comm k i.1, mul_comm k t]; exact hv)
                      rw [Nat.mul_mod_right, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hs] at hmod
                      omega
                    · have h1 := Nat.mul_le_mul_right k (show t + 1 ≤ r by omega)
                      rw [add_mul, one_mul] at h1; omega
                  dsimp only [xStart]; rw [glue_of_not eUr _ _ hnotUr]
                  have hs' : s = Fin.castAdd a_k ⟨s.1, by omega⟩ := Fin.ext rfl
                  have hs_succ : (⟨s.1, by omega⟩ : Fin ((k - 1) + 1)) =
                      Fin.succ ⟨s.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
                  rw [hs', joinBits_castAdd, hs_succ, Fin.cons_succ]; simp
              · rw [ite_eq_right hs] at hvFk
                have hnotlt : ¬((eFk j₀ s : ℕ) < t * k) := by
                  have h1 := Nat.mul_le_mul_right k (show t ≤ r by omega); omega
                rw [ite_eq_right hnotlt]
                have hnotUr : ∀ i : Fin (r + m_r), eUr i ≠ eFk j₀ s := by
                  intro i hi; have hv := congrArg Fin.val hi; rw [heUr_val, hvFk] at hv
                  split_ifs at hv with hi1
                  · have h1 := Nat.mul_le_mul_right k (show i.1 + 1 ≤ r by omega)
                    rw [add_mul, one_mul] at h1; omega
                  · omega
                dsimp only [xStart]; rw [glue_of_not eUr _ _ hnotUr]
                have hs' : s = Fin.natAdd ((k - 1) + 1) ⟨s.1 - k, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hs', joinBits_natAdd]; simp
            have hky : ket y0 = embedState (eFk j₀) y0
                (ket (joinBits (Fin.cons c (zeroStr (k - 1))) (zeroStr a_k))) := by
              rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl (eFk j₀) y0)]
            rw [show (fun q : Fin Ntot => if q.1 < t * k then c else xStart q) = y0 from rfl,
              hky, LayeredCircuit.eval_mapWires_embedState, ← LayeredCircuit.run_eq_eval_ket,
              cleanFanout_iff.mp hFkfan c (zeroStr (k - 1)), embedState_ket]
            congr 1; funext q
            by_cases hmem : ∃ s : Fin ((k - 1) + 1 + a_k), eFk j₀ s = q
            · obtain ⟨s, rfl⟩ := hmem
              rw [glue_apply_emb]
              have hvFk := heFk_apply j₀ s
              by_cases hs : s.1 < k
              · rw [ite_eq_left hs] at hvFk
                have hlt_tk : (eFk j₀ s : ℕ) < (t + 1) * k := by
                  rw [hvFk, add_mul, one_mul]; dsimp only [j₀]; omega
                rw [ite_eq_left hlt_tk]
                have hs' : s = Fin.castAdd a_k ⟨s.1, by omega⟩ := Fin.ext rfl
                rw [hs', joinBits_castAdd]
                by_cases hs0 : s.1 = 0
                · have : (⟨s.1, by omega⟩ : Fin ((k - 1) + 1)) = 0 := Fin.ext hs0
                  rw [this, Fin.cons_zero]
                · have : (⟨s.1, by omega⟩ : Fin ((k - 1) + 1)) =
                      Fin.succ ⟨s.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
                  rw [this, Fin.cons_succ]; simp
              · rw [ite_eq_right hs] at hvFk
                have hge_tk : ¬((eFk j₀ s : ℕ) < (t + 1) * k) := by
                  have h1 := Nat.mul_le_mul_right k (show t + 1 ≤ r by omega)
                  rw [hvFk]; omega
                rw [ite_eq_right hge_tk]
                have hs' : s = Fin.natAdd ((k - 1) + 1) ⟨s.1 - k, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                conv_lhs => rw [hs', joinBits_natAdd]
                have hnotUr : ∀ i : Fin (r + m_r), eUr i ≠ eFk j₀ s := by
                  intro i hi; have hv := congrArg Fin.val hi; rw [heUr_val, hvFk] at hv
                  split_ifs at hv with hi1
                  · have h1 := Nat.mul_le_mul_right k (show i.1 + 1 ≤ r by omega)
                    rw [add_mul, one_mul] at h1; omega
                  · omega
                dsimp only [xStart]; rw [glue_of_not eUr _ _ hnotUr]; simp
            · rw [glue_of_not (eFk j₀) _ _ (forall_not_of_not_exists hmem)]
              dsimp only [y0]
              have hnot_in : ¬(t * k ≤ q.1 ∧ q.1 < (t + 1) * k) := by
                rintro ⟨h1, h2⟩
                apply hmem
                refine ⟨⟨q.1 - t * k, by rw [add_mul, one_mul] at h2; omega⟩, ?_⟩
                apply Fin.ext; rw [heFk_apply]
                have hlt' : q.1 - t * k < k := by rw [add_mul, one_mul] at h2; omega
                rw [ite_eq_left hlt']; dsimp only [j₀]; omega
              by_cases h1 : q.1 < t * k
              · have h2 : q.1 < (t + 1) * k := by rw [add_mul, one_mul]; omega
                simp [h1, h2]
              · have h2 : ¬(q.1 < (t + 1) * k) := fun h => hnot_in ⟨by omega, h⟩
                simp [h1, h2]
        have h := hstep r le_rfl
        rw [List.take_of_length_le (by simp)] at h
        rw [h]; congr 1; funext q
        by_cases h1 : q.1 < r * k
        · simp [h1]
        · rw [ite_eq_right h1, dite_eq_right h1]
          by_cases h2 : q.1 < r * k + m_r
          · rw [dite_eq_left h2]
            have heq : q = eUr ⟨r + (q.1 - r * k), by omega⟩ := by
              apply Fin.ext; rw [heUr_val]
              have hnr : ¬(r + (q.1 - r * k) < r) := by omega
              rw [ite_eq_right hnr]; dsimp only; omega
            conv_lhs => rw [show xStart q =
              glue eUr (joinBits (fun _ : Fin r => c) u) (zeroStr Ntot) q from rfl, heq,
              glue_apply_emb]
            have hnat : (⟨r + (q.1 - r * k), by omega⟩ : Fin (r + m_r)) =
                Fin.natAdd r ⟨q.1 - r * k, by omega⟩ := Fin.ext rfl
            rw [hnat, joinBits_natAdd]
          · rw [dite_eq_right h2]
            have hnotUr : ∀ i : Fin (r + m_r), eUr i ≠ q := by
              intro i hi; have hv := congrArg Fin.val hi; rw [heUr_val] at hv
              split_ifs at hv with hi1
              · have h3 := Nat.mul_le_mul_right k (show i.1 + 1 ≤ r by omega)
                rw [add_mul, one_mul] at h3; omega
              · omega
            exact glue_of_not eUr _ _ hnotUr
      ext z
      simp only [WithLp.ofLp_sum, Finset.sum_apply, tensorState_apply, ket_apply, mkState]
      -- Simplify the sum over `v : Fin (r + m_r) → Bool`: only `v = joinBits (fun _ => c) u`
      -- survives!
      have hsum_u : (∑ v : Fin (r + m_r) → Bool,
          (if (splitBits (n := r) (m := m_r) v).1 = fun _ => c then 1 else 0) *
            φ.ofLp (splitBits v).2 * (CFpar.eval (ket (glue eUr v (zeroStr Ntot)))).ofLp z) =
          ∑ u : Fin m_r → Bool,
            φ.ofLp u * (CFpar.eval (ket (glue eUr (joinBits (fun _ : Fin r => c) u)
              (zeroStr Ntot)))).ofLp z := by
        let eqv : (Fin (r + m_r) → Bool) ≃ (Fin r → Bool) × (Fin m_r → Bool) :=
          { toFun := splitBits
            invFun := fun p => joinBits p.1 p.2
            left_inv := fun v => by
              funext q; refine Fin.addCases (fun i => ?_) (fun j => ?_) q <;> simp
            right_inv := fun ⟨a, b⟩ => by ext i <;> simp }
        rw [Fintype.sum_equiv eqv _ (fun p =>
          (if p.1 = fun _ => c then 1 else 0) * φ.ofLp p.2 *
            (CFpar.eval (ket (glue eUr (joinBits p.1 p.2) (zeroStr Ntot)))).ofLp z)
          (fun v => by simp [eqv]), Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (fun _ : Fin r => c)]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [hsum_u]
      simp_rw [hket_CF, ket_apply]
      let u0 : Fin m_r → Bool := fun i => z ⟨r * k + i.1, by omega⟩
      rw [Finset.sum_eq_single u0]
      · have hz_iff : z = (fun q : Fin Ntot =>
            if h1 : q.1 < r * k then c
            else if h2 : q.1 < r * k + m_r then u0 ⟨q.1 - r * k, by omega⟩ else false) ↔
            (splitBits (n := n) (m := m_tot) z).1 = (fun _ : Fin n => c) ∧
            (∀ t : Fin (r * k - n),
              (splitBits (n := n) (m := m_tot) z).2 ⟨t.1, by dsimp only [m_tot]; omega⟩ = c) ∧
            (∀ t : Fin (r * a_k),
              (splitBits (n := n) (m := m_tot) z).2
                ⟨(r * k - n) + m_r + t.1, by dsimp only [m_tot]; omega⟩ = false) := by
          constructor
          · intro h
            refine ⟨funext fun i => ?_, fun t => ?_, fun t => ?_⟩
            · have := congrFun h (Fin.castAdd m_tot i)
              have hlt : i.1 < r * k := by omega
              simpa [hlt] using this
            · have := congrFun h (Fin.natAdd n ⟨t.1, by dsimp only [m_tot]; omega⟩)
              have hlt : n + t.1 < r * k := by omega
              simpa [hlt] using this
            · have := congrFun h (Fin.natAdd n ⟨(r * k - n) + m_r +
              t.1, by dsimp only [m_tot]; omega⟩)
              have h1 : ¬(n + ((r * k - n) + m_r + t.1) < r * k) := by omega
              have h2 : ¬(n + ((r * k - n) + m_r + t.1) < r * k + m_r) := by omega
              simpa [h1, h2] using this
          · rintro ⟨h1, h2, h3⟩
            funext q
            by_cases hqn : q.1 < n
            · have hqk : q.1 < r * k := by omega
              rw [dite_eq_left hqk]
              exact congrFun h1 ⟨q.1, hqn⟩
            · by_cases hqk : q.1 < r * k
              · rw [dite_eq_left hqk]
                have := h2 ⟨q.1 - n, by omega⟩
                simpa [show Fin.natAdd n ⟨q.1 - n, by dsimp only [m_tot]; omega⟩ = q from
                  Fin.ext (by dsimp; omega)] using this
              · rw [dite_eq_right hqk]
                by_cases hqm : q.1 < r * k + m_r
                · rw [dite_eq_left hqm]; simp only [u0]; congr 1; apply Fin.ext; dsimp; omega
                · rw [dite_eq_right hqm]
                  have hlt : q.1 - (r * k + m_r) < r * a_k := by omega
                  have := h3 ⟨q.1 - (r * k + m_r), hlt⟩
                  simpa [show Fin.natAdd n ⟨(r * k - n) + m_r + (q.1 - (r * k + m_r)),
                      by dsimp only [m_tot]; omega⟩ = q from Fin.ext (by dsimp; omega)] using this
        rw [if_congr hz_iff rfl rfl]
        have hu0_eq : u0 = fun i : Fin m_r =>
            (splitBits (n := n) (m :=
              m_tot) z).2 ⟨(r * k - n) + i.1, by dsimp only [m_tot]; omega⟩ := by
          funext i; simp only [u0]; congr 1; apply Fin.ext; dsimp; omega
        rw [← hu0_eq]
        by_cases h1 : (splitBits (n := n) (m := m_tot) z).1 = fun _ => c <;> simp [h1]
      · intro u _ hu
        have hne : z ≠ fun q : Fin Ntot =>
            if h1 : q.1 < r * k then c
            else if h2 : q.1 < r * k + m_r then u ⟨q.1 - r * k, by omega⟩ else false := by
          intro h; apply hu; funext i
          have := congrFun h ⟨r * k + i.1, by omega⟩
          have h1 : ¬(r * k + i.1 < r * k) := by omega
          have h2 : r * k + i.1 < r * k + m_r := by omega
          simpa [u0, h1, h2] using this.symm
        rw [ite_eq_right hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Combine both branches!
    have hCUr_run : CUr.eval (ket (zeroStr Ntot)) =
        embedState eUr (zeroStr Ntot) (U_r.run (zeroStr (r + m_r))) := by
      have hk : ket (zeroStr Ntot) = embedState eUr (zeroStr Ntot) (ket (zeroStr (r + m_r))) := by
        rw [embedState_ket]; congr 1; funext j
        by_cases hj : ∃ i, eUr i = j
        · obtain ⟨i, rfl⟩ := hj; simp
        · rw [glue_of_not eUr _ _ (forall_not_of_not_exists hj)]
      rw [hk]; dsimp only [CUr]
      rw [LayeredCircuit.eval_mapWires_embedState, LayeredCircuit.run_eq_eval_ket]
    rw [LayeredCircuit.run_eq_eval_ket]
    change (CUr.comp CFpar).eval (ket (zeroStr Ntot)) = _
    rw [LayeredCircuit.eval_comp, hCUr_run, hUr_eq, map_add, map_smul, map_smul,
      map_add, map_smul, map_smul, show zeroStr r = fun _ => false from rfl,
      show oneStr r = fun _ => true from rfl, hCF_branch false φ₀, hCF_branch true φ₁]
    rfl

/-- **Corollary `cor:qac0_exact_intro`** (`arXiv:2601.03243`, §1):
Parity can be **exactly** (and cleanly) computed by constant-depth $O(2^n)$-size $\mathsf{QAC}$
circuits. -/
theorem cor_qac0_exact_intro :
    ∃ (d c : ℕ), ∀ n : ℕ, ∃ (a : ℕ) (C : LayeredCircuit (n + a + 1)),
      C.IsOver QACGateSet ∧ C.depth ≤ d ∧ C.size ≤ c * 2 ^ n ∧
      CleanComputes C (Cslib.parity n) := by
  obtain ⟨d, c, hnek⟩ := cor_exact_qac0
  refine ⟨4 * d + 9, 10 * c + 20, fun n => ?_⟩
  obtain ⟨m, U, hUB, hUd, hUsz, hUnek⟩ := hnek n
  obtain ⟨C, hCB, hCd, hCg, hCclean⟩ :=
    parity_of_nekomata subset_rfl gateSetInvClosed_QAC U hUB hUnek
  refine ⟨n + m, C, hCB, by omega, ?_, hCclean⟩
  have hUg : U.gateCount ≤ c * 2 ^ n := by
    have := hUsz; rw [LayeredCircuit.size_eq_gateCount_add] at this; omega
  have hUm : n + m ≤ c * 2 ^ n := by
    have := hUsz; rw [LayeredCircuit.size_eq_gateCount_add] at this; omega
  have hn_le : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  rw [LayeredCircuit.size_eq_gateCount_add]
  nlinarith [Nat.one_le_two_pow (n := n)]

/-- **Exact `O(2^t)`-size constant-depth `QAC` fanout `F_t`** (direct consequence of
`cor_qac0_exact_intro` and `fanout_of_parity`). -/
theorem exact_qac_fanout_exp :
    ∃ (d c : ℕ), ∀ t : ℕ, ∃ (a : ℕ) (C : LayeredCircuit (t + 1 + a)),
      C.IsOver QACGateSet ∧ C.depth ≤ d ∧ C.size ≤ c * 2 ^ t ∧ CleanFanout C := by
  obtain ⟨d, c, hpar⟩ := cor_qac0_exact_intro
  refine ⟨d + 2, c + 5, fun t => ?_⟩
  obtain ⟨a, Cpar, hCB, hCd, hCsz, hCclean⟩ := hpar t
  obtain ⟨Cfan, hFB, hFd, hFg, hFclean⟩ := fanout_of_parity subset_rfl Cpar hCB hCclean
  refine ⟨a, Cfan, hFB, by omega, ?_, hFclean⟩
  have ht_le : t ≤ 2 ^ t := Nat.lt_two_pow_self.le
  have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hmul : (c + 5) * 2 ^ t = c * 2 ^ t + 5 * 2 ^ t := by ring
  rw [LayeredCircuit.size_eq_gateCount_add] at hCsz ⊢
  omega

/-! ### Exact Polylogarithmic Fanout (`cor:poly-log-fan`) -/

/-- **Corollary `cor:poly-log-fan`** (`arXiv:2601.03243`, §3):
For any constant `d ≥ 1`, there exist a constant depth `D` and a polynomially bounded size
function `s(n)` such that for every `n` and every fanout degree `t ≤ (Nat.log 2 n + 1) ^ d`,
there is a depth-`≤ D`, size-`≤ s(n)` `QAC` circuit that cleanly computes `F_t`. -/
theorem cor_poly_log_fan (d : ℕ) (hd : 1 ≤ d) :
    ∃ (D : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ (n t : ℕ), t ≤ (Nat.log 2 n + 1) ^ d →
        ∃ (a : ℕ) (C : LayeredCircuit (t + 1 + a)),
          C.IsOver QACGateSet ∧ C.depth ≤ D ∧ C.size ≤ s n ∧ CleanFanout C := by
  obtain ⟨D₀, c₀, hexp⟩ := exact_qac_fanout_exp
  induction d, hd using Nat.le_induction with
  | base =>
    refine ⟨D₀, fun n => 2 * c₀ * (n + 1), by fun_prop, fun n t ht => ?_⟩
    simp only [pow_one] at ht
    obtain ⟨a, C, hCB, hCd, hCsz, hF⟩ := hexp t
    refine ⟨a, C, hCB, hCd, ?_, hF⟩
    have h2t : 2 ^ t ≤ 2 * (n + 1) := by
      have h1 : 2 ^ t ≤ 2 ^ (Nat.log 2 n + 1) := Nat.pow_le_pow_right (by norm_num) ht
      by_cases hn0 : n = 0
      · subst hn0; norm_num at h1 ⊢; omega
      · have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
        rw [Nat.pow_succ] at h1; omega
    nlinarith
  | succ k hk ih =>
    obtain ⟨Dk, sk, hsk_poly, hsk⟩ := ih
    let sNew (n : ℕ) : ℕ :=
      4 * c₀ * (n + 1) + (Nat.log 2 n + 1) * sk n + 2 * (Nat.log 2 n + 1) + 4
    have hsNew_poly : PolynomiallyBounded sNew := by
      have hlog : PolynomiallyBounded (fun n => Nat.log 2 n + 1) :=
        polynomiallyBounded_iff_le.mpr ⟨1, 1, fun n => by
          simp only [one_mul, pow_one]
          exact Nat.succ_le_succ (Nat.log_le_self 2 n)⟩
      change PolynomiallyBounded (fun n =>
        4 * c₀ * (n + 1) + (Nat.log 2 n + 1) * sk n + 2 * (Nat.log 2 n + 1) + 4)
      fun_prop
    refine ⟨2 * D₀ + Dk, sNew, hsNew_poly, fun n t ht => ?_⟩
    let K : ℕ := Nat.log 2 n + 1
    have hK_pos : 1 ≤ K := by dsimp only [K]; omega
    by_cases htK : t ≤ K ^ k
    · obtain ⟨a, C, hCB, hCd, hCsz, hF⟩ := hsk n t htK
      refine ⟨a, C, hCB, by omega, hCsz.trans ?_, hF⟩
      dsimp only [sNew]
      have h1 : 1 * sk n ≤ K * sk n := Nat.mul_le_mul_right (sk n) hK_pos
      dsimp only [K] at h1; omega
    · -- Split the `t` targets into `K` disjoint blocks `B_0, ..., B_{K-1}`, each of size `≤ K^k`!
      let q : ℕ := t / K
      let rem : ℕ := t % K
      let sz (j : Fin K) : ℕ := q + if j.1 < rem then 1 else 0
      have hsz_le : ∀ j : Fin K, sz j ≤ K ^ k := by
        intro j
        have h1 : t ≤ K ^ k * K := by rwa [← pow_succ]
        have hq_lt : q < K ^ k ∨ (q = K ^ k ∧ rem = 0) := by
          have hdiv := Nat.div_add_mod t K
          by_cases hq_eq : q = K ^ k
          · right; refine ⟨hq_eq, ?_⟩
            have hcomm : K * q = K ^ k * K := by rw [hq_eq, mul_comm]
            dsimp only [q, rem] at hcomm ⊢; omega
          · left
            have hq_le : q ≤ K ^ k := (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by nlinarith)
            omega
        rcases hq_lt with hlt | ⟨heq, hrem0⟩
        · dsimp only [sz]; split_ifs <;> omega
        · dsimp only [sz]; simp [heq, hrem0]
      have hsum_sz : ∑ j : Fin K, sz j = t := by
        have hsplit : ∑ j : Fin K, (q + if j.1 < rem then 1 else 0) =
            K * q + ∑ j : Fin K, if j.1 < rem then 1 else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
        have hrem_sum : (∑ j : Fin K, if j.1 < rem then 1 else 0) = rem := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hcard : (Finset.univ.filter fun j : Fin K => j.1 < rem).card = rem := by
            have hlt : rem < K := Nat.mod_lt t (by omega)
            refine Finset.card_eq_of_bijective (fun i hi => ⟨i, by omega⟩)
              (fun a ha => ⟨a.1, (Finset.mem_filter.mp ha).2, rfl⟩)
              (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
              (fun _ _ _ _ h => congrArg Fin.val h)
          exact hcard
        rw [hsplit, hrem_sum, Nat.div_add_mod]
      -- Prefix offsets `off j = ∑_{l < j} sz l`:
      let off (j : ℕ) : ℕ := j * q + min j rem
      have hoff_succ : ∀ j : Fin K, off (j.1 + 1) = off j.1 + sz j := by
        intro j; dsimp only [off, sz]; rw [add_mul, one_mul]
        by_cases h : j.1 < rem
        · rw [ite_eq_left h, Nat.min_eq_left (by omega : j.1 ≤ rem),
            Nat.min_eq_left (by omega : j.1 + 1 ≤ rem)]; omega
        · rw [ite_eq_right h, Nat.min_eq_right (by omega : rem ≤ j.1),
            Nat.min_eq_right (by omega : rem ≤ j.1 + 1)]; omega
      have hoff_K : off K = t := by
        have hrem : rem < K := Nat.mod_lt t (by omega)
        dsimp only [off, q, rem]; rw [Nat.min_eq_right hrem.le, Nat.div_add_mod]
      have hoff_end : ∀ j : Fin K, off j.1 + sz j ≤ t := fun j => by
        rw [← hoff_succ j, ← hoff_K]
        dsimp only [off]
        have h1 : (j.1 + 1) * q ≤ K * q := Nat.mul_le_mul_right q j.2
        have h2 : min (j.1 + 1) rem ≤ min K rem := by omega
        omega
      -- Build top-level `F_{K - 1}` (copies control `b` onto `K - 1` clean ancillas) and
      -- `K` parallel child circuits `C_j` for `F_{sz j}`!
      obtain ⟨aTop, CTop, hCTopB, hCTopd, hCTopsz, hCTopF⟩ := hexp (K - 1)
      have hChild : ∀ j : Fin K, ∃ (a : ℕ) (C : LayeredCircuit (sz j + 1 + a)),
          C.IsOver QACGateSet ∧ C.depth ≤ Dk ∧ C.size ≤ sk n ∧ CleanFanout C :=
        fun j => hsk n (sz j) (hsz_le j)
      choose aChild CChild hChB hChd hChsz hChF using hChild
      let aChildOff (j : ℕ) : ℕ :=
        ((List.finRange K).take j).foldr (fun l acc => aChild l + acc) 0
      let aChildTot : ℕ := aChildOff K
      have haOff_succ : ∀ j : Fin K, aChildOff (j.1 + 1) = aChildOff j.1 + aChild j := by
        intro j
        have hlt : j.1 < (List.finRange K).length := by simp [j.2]
        dsimp only [aChildOff]
        rw [List.take_succ_eq_append_getElem hlt, List.foldr_append]
        have hfold_add : ∀ (L : List (Fin K)) (v : ℕ),
            L.foldr (fun l acc => aChild l + acc) v =
              L.foldr (fun l acc => aChild l + acc) 0 + v := by
          intro L v; induction L with
          | nil => simp
          | cons l L ihL => simp [ihL]; omega
        simp only [List.foldr_cons, List.foldr_nil, add_zero, List.getElem_finRange]
        exact hfold_add _ _
      have haOff_mono : ∀ {i j : ℕ}, i ≤ j → aChildOff i ≤ aChildOff j := by
        intro i j hij
        induction hij with
        | refl => exact le_rfl
        | @step m hm ih =>
          rw [Nat.succ_eq_add_one]
          by_cases hmK : m < K
          · have h1 := haOff_succ ⟨m, hmK⟩; dsimp only at h1; omega
          · have heq : aChildOff (m + 1) = aChildOff m := by
              dsimp only [aChildOff]
              rw [List.take_of_length_le (by simp; omega),
                List.take_of_length_le (by simp; omega)]
            omega
      have haTot_eq : aChildTot = ∑ j : Fin K, aChild j := by
        have hgen : ∀ m (hm : m ≤ K),
            aChildOff m = ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.1 < m), aChild j := by
          intro m hm; induction m with
          | zero => simp [aChildOff]
          | succ m ihm =>
            rw [haOff_succ ⟨m, hm⟩, ihm (by omega)]
            have hfilt : Finset.univ.filter (fun j : Fin K => j.1 < m + 1) =
                insert ⟨m, hm⟩ (Finset.univ.filter fun j : Fin K => j.1 < m) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff]; omega
            rw [hfilt, Finset.sum_insert (by simp), add_comm]
        have h := hgen K le_rfl
        have hall : Finset.univ.filter (fun j : Fin K => j.1 < K) = Finset.univ := by
          ext j; simp
        rwa [hall] at h
      -- Total ancillas: `(K - 1)` copies + `aTop` + `aChildTot`.
      let aTot : ℕ := (K - 1) + aTop + aChildTot
      let Ntot : ℕ := t + 1 + aTot
      -- Embedding for `CTop : LayeredCircuit ((K - 1) + 1 + aTop)`:
      -- wire 0 -> 0 (control), wires `1..K-1` -> `t + 1 .. t + K - 1`, ancillas -> `t + K .. t + K
      -- + aTop - 1`.
      let eTop : Fin ((K - 1) + 1 + aTop) ↪ Fin Ntot :=
        ⟨fun i =>
          if hi : i.1 = 0 then ⟨0, by omega⟩
          else ⟨t + i.1, by dsimp only [Ntot, aTot]; omega⟩,
         fun a b h => by
          have hv := congrArg Fin.val h; dsimp only at hv
          split_ifs at hv <;> (dsimp only at hv; exact Fin.ext (by omega))⟩
      -- Embedding for child `j : Fin K` (`CChild j : LayeredCircuit (sz j + 1 + aChild j)`):
      -- wire 0 -> if `j = 0` then `0` else `t + j.1`;
      -- wires `1..sz j` -> `1 + off j.1 .. off j.1 + sz j`;
      -- ancillas `sz j + 1 .. sz j + aChild j` -> `t + K + aTop + aChildOff j.1 + ...`.
      let eCh (j : Fin K) : Fin (sz j + 1 + aChild j) ↪ Fin Ntot :=
        ⟨fun i =>
          if h0 : i.1 = 0 then
            if hj : j.1 = 0 then ⟨0, by omega⟩
            else ⟨t + j.1, by dsimp only [Ntot, aTot]; omega⟩
          else if h1 : i.1 < sz j + 1 then
            ⟨off j.1 + i.1, by have := hoff_end j; omega⟩
          else
            ⟨t + K + aTop + aChildOff j.1 + (i.1 - (sz j + 1)), by
              have hle : aChildOff (j.1 + 1) ≤ aChildTot := haOff_mono j.2
              rw [haOff_succ j] at hle; dsimp only [Ntot, aTot]; omega⟩,
         fun a b h => by
          have hv := congrArg Fin.val h; dsimp only at hv
          have hle := hoff_end j
          split_ifs at hv <;> (dsimp only at hv; exact Fin.ext (by omega))⟩
      have heCh_apply : ∀ (j : Fin K) (i : Fin (sz j + 1 + aChild j)),
          eCh j i =
            if h0 : i.1 = 0 then
              if hj : j.1 = 0 then ⟨0, by omega⟩
              else ⟨t + j.1, by dsimp only [Ntot, aTot]; omega⟩
            else if h1 : i.1 < sz j + 1 then
              ⟨off j.1 + i.1, by have := hoff_end j; omega⟩
            else
              ⟨t + K + aTop + aChildOff j.1 + (i.1 - (sz j + 1)), by
                have hle : aChildOff (j.1 + 1) ≤ aChildTot := haOff_mono j.2
                rw [haOff_succ j] at hle; dsimp only [Ntot, aTot]; omega⟩ := fun _ _ => rfl
      have hCh_disj : ((List.finRange K).map fun j => (CChild j).mapWires (eCh j)).Pairwise
          (fun C₁ C₂ => ∀ g₁ ∈ C₁.toCircuit, ∀ g₂ ∈ C₂.toCircuit, PlacedGateDisjoint g₁ g₂) := by
        rw [List.pairwise_map]
        have hlt_pw : (List.finRange K).Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]
          intro i₁ i₂ h₁ h₂ hlt; simp [Fin.lt_def, hlt]
        exact hlt_pw.imp fun {j₁ j₂} hj =>
          LayeredCircuit.disjoint_mapWires_of_disjoint (fun a b heq => by
            have hv := congrArg Fin.val heq
            rw [heCh_apply, heCh_apply] at hv
            have hlt_val : j₁.1 < j₂.1 := hj
            have hoff_lt : off (j₁.1 + 1) ≤ off j₂.1 := by
              dsimp only [off]
              have h1 : (j₁.1 + 1) * q ≤ j₂.1 * q := Nat.mul_le_mul_right q (by omega)
              have h2 : min (j₁.1 + 1) rem ≤ min j₂.1 rem := by omega
              omega
            rw [hoff_succ j₁] at hoff_lt
            have hoff_end1 : off j₁.1 + sz j₁ ≤ t := hoff_end j₁
            have hoff_end2 : off j₂.1 + sz j₂ ≤ t := hoff_end j₂
            have ha_lt : aChildOff (j₁.1 + 1) ≤ aChildOff j₂.1 := haOff_mono (by omega)
            rw [haOff_succ j₁] at ha_lt
            split_ifs at hv <;> (dsimp only at hv; omega)) _ _
      let TopC : LayeredCircuit Ntot := CTop.mapWires eTop
      let ParC : LayeredCircuit Ntot :=
        LayeredCircuit.parallel ((List.finRange K).map fun j => (CChild j).mapWires (eCh j))
          hCh_disj
      let C : LayeredCircuit Ntot := (TopC.comp ParC).comp TopC
      refine ⟨aTot, C, ?_, ?_, ?_, ?_⟩
      · exact LayeredCircuit.isOver_comp
          (LayeredCircuit.isOver_comp (LayeredCircuit.isOver_mapWires eTop hCTopB)
            (LayeredCircuit.isOver_parallel _ hCh_disj fun D hD => by
              rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
              exact LayeredCircuit.isOver_mapWires _ (hChB j)))
          (LayeredCircuit.isOver_mapWires eTop hCTopB)
      · have hPd : ParC.depth ≤ Dk :=
          LayeredCircuit.depth_parallel_le _ hCh_disj fun D hD => by
            rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
            rw [LayeredCircuit.depth_mapWires]; exact hChd j
        simp only [C, TopC, LayeredCircuit.depth_comp, LayeredCircuit.depth_mapWires]; omega
      · -- Size bound: `C.size ≤ sNew n`!
        have h2K : 2 ^ (K - 1) ≤ n + 1 := by
          have : K - 1 = Nat.log 2 n := by dsimp only [K]; omega
          rw [this]
          by_cases hn0 : n = 0
          · subst hn0; norm_num
          · exact (Nat.pow_log_le_self 2 hn0).trans (Nat.le_succ n)
        have hCTop_bd : CTop.gateCount + ((K - 1) + 1 + aTop) ≤ c₀ * (n + 1) := by
          have := hCTopsz; rw [LayeredCircuit.size_eq_gateCount_add] at this
          exact this.trans (Nat.mul_le_mul_left c₀ h2K)
        have hPar_g : ParC.gateCount + t + aChildTot ≤ K * sk n := by
          dsimp only [ParC]; rw [LayeredCircuit.gateCount_parallel, haTot_eq, ← hsum_sz]
          have hsum_map : (((List.finRange K).map fun j => (CChild j).mapWires (eCh j)).map
              LayeredCircuit.gateCount).sum = ∑ j : Fin K, (CChild j).gateCount := by
            rw [List.map_map,
              show (LayeredCircuit.gateCount ∘ fun j => (CChild j).mapWires (eCh j)) =
                (fun j => (CChild j).gateCount) from funext fun j =>
                  LayeredCircuit.gateCount_mapWires _ _,
              Finset.sum_eq_multiset_sum, ← Multiset.sum_coe]; rfl
          rw [hsum_map, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          calc ∑ j : Fin K, ((CChild j).gateCount + sz j + aChild j)
              ≤ ∑ _j : Fin K, sk n := by
                refine Finset.sum_le_sum fun j _ => ?_
                have := hChsz j; rw [LayeredCircuit.size_eq_gateCount_add] at this; omega
            _ = K * sk n := by simp
        have h4c0 : 4 * c₀ * (n + 1) = 4 * (c₀ * (n + 1)) := by ring
        simp only [C, TopC, LayeredCircuit.size_eq_gateCount_add, LayeredCircuit.gateCount_comp,
          LayeredCircuit.gateCount_mapWires, Ntot, aTot, sNew]
        dsimp only [K] at hK_pos hCTop_bd hPar_g ⊢
        omega
      · -- Clean fanout verification:
        -- Step 1 (`TopC`): copies `b` onto `t + 1 .. t + K - 1`, leaves `x` & ancillas clean.
        -- Step 2 (`ParC`): each `CChild j` XORs `b` into block `j` of `x` cleanly.
        -- Step 3 (`TopC`): XORs `b` onto `t + 1 .. t + K - 1` again, restoring `0^{K-1}`!
        rw [cleanFanout_iff]
        intro b x
        have heTop_apply : ∀ i : Fin ((K - 1) + 1 + aTop),
            eTop i = if hi : i.1 = 0 then ⟨0, by omega⟩
              else ⟨t + i.1, by dsimp only [Ntot, aTot]; omega⟩ := fun _ => rfl
        let st (copies : Bool) (targets : Fin t → Bool) : Fin Ntot → Bool := fun q =>
          if h0 : q.1 = 0 then b
          else if h1 : q.1 < t + 1 then targets ⟨q.1 - 1, by omega⟩
          else if h2 : q.1 < t + K then copies
          else false
        have hTop_eval : ∀ (copies : Bool) (targets : Fin t → Bool),
            TopC.eval (ket (st copies targets)) = ket (st (copies ^^ b) targets) := by
          intro copies targets
          have hcomp : st copies targets ∘ eTop =
              joinBits (Fin.cons b (fun _ : Fin (K - 1) => copies)) (zeroStr aTop) := by
            funext i
            rw [Function.comp_apply, heTop_apply]
            by_cases hi0 : i.1 = 0
            · rw [dite_eq_left hi0]
              have hi' : i = Fin.castAdd aTop 0 := Fin.ext (by simp [hi0])
              conv_rhs => rw [hi', joinBits_castAdd, Fin.cons_zero]
              dsimp only [st]; rw [dite_eq_left rfl]
            · rw [dite_eq_right hi0]
              by_cases hiK : i.1 < K
              · have h1 : ¬(t + i.1 = 0) := by omega
                have h2 : ¬(t + i.1 < t + 1) := by omega
                have h3 : t + i.1 < t + K := by omega
                have hi' : i = Fin.castAdd aTop ⟨i.1, by omega⟩ := Fin.ext rfl
                have his : (⟨i.1, by omega⟩ : Fin ((K - 1) + 1)) =
                    Fin.succ ⟨i.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
                conv_rhs => rw [hi', joinBits_castAdd, his, Fin.cons_succ]
                dsimp only [st]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
              · have h1 : ¬(t + i.1 = 0) := by omega
                have h2 : ¬(t + i.1 < t + 1) := by omega
                have h3 : ¬(t + i.1 < t + K) := by omega
                have hi' : i = Fin.natAdd ((K - 1) + 1) ⟨i.1 - K, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                conv_rhs => rw [hi', joinBits_natAdd, zeroStr_apply]
                dsimp only [st]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
          have hky : ket (st copies targets) =
              embedState eTop (st copies targets)
                (ket (joinBits (Fin.cons b (fun _ : Fin (K - 1) => copies)) (zeroStr aTop))) := by
            rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl eTop _)]
          rw [hky]; dsimp only [TopC]
          rw [LayeredCircuit.eval_mapWires_embedState, ← LayeredCircuit.run_eq_eval_ket,
            cleanFanout_iff.mp hCTopF b (fun _ : Fin (K - 1) => copies), embedState_ket]
          congr 1; funext q
          by_cases hmem : ∃ i : Fin ((K - 1) + 1 + aTop), eTop i = q
          · obtain ⟨i, rfl⟩ := hmem
            rw [glue_apply_emb, heTop_apply]
            by_cases hi0 : i.1 = 0
            · rw [dite_eq_left hi0]
              have hi' : i = Fin.castAdd aTop 0 := Fin.ext (by simp [hi0])
              conv_lhs => rw [hi', joinBits_castAdd, Fin.cons_zero]
              dsimp only [st]; rw [dite_eq_left rfl]
            · rw [dite_eq_right hi0]
              by_cases hiK : i.1 < K
              · have h1 : ¬(t + i.1 = 0) := by omega
                have h2 : ¬(t + i.1 < t + 1) := by omega
                have h3 : t + i.1 < t + K := by omega
                have hi' : i = Fin.castAdd aTop ⟨i.1, by omega⟩ := Fin.ext rfl
                have his : (⟨i.1, by omega⟩ : Fin ((K - 1) + 1)) =
                    Fin.succ ⟨i.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
                conv_lhs => rw [hi', joinBits_castAdd, his, Fin.cons_succ]
                dsimp only [st]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
              · have h1 : ¬(t + i.1 = 0) := by omega
                have h2 : ¬(t + i.1 < t + 1) := by omega
                have h3 : ¬(t + i.1 < t + K) := by omega
                have hi' : i = Fin.natAdd ((K - 1) + 1) ⟨i.1 - K, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                conv_lhs => rw [hi', joinBits_natAdd, zeroStr_apply]
                dsimp only [st]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
          · rw [glue_of_not eTop _ _ (forall_not_of_not_exists hmem)]
            have hnot_copy : ¬(t + 1 ≤ q.1 ∧ q.1 < t + K) := by
              rintro ⟨h1, h2⟩
              apply hmem
              refine ⟨⟨q.1 - t, by omega⟩, ?_⟩
              apply Fin.ext; rw [heTop_apply]
              have hne : q.1 - t ≠ 0 := by omega
              rw [dite_eq_right hne]; dsimp only; omega
            dsimp only [st]
            split_ifs with h0 h1 h2
            · rfl
            · rfl
            · exfalso; exact hnot_copy ⟨by omega, h2⟩
            · rfl
        have hPar_eval :
            ParC.eval (ket (st b x)) = ket (st b (fun i => x i ^^ b)) := by
          dsimp only [ParC]; rw [LayeredCircuit.eval_parallel]
          have hstep : ∀ (m : ℕ) (hm : m ≤ K),
              (LayeredCircuit.concat (((List.finRange K).take m).map fun j =>
                (CChild j).mapWires (eCh j))).eval (ket (st b x)) =
                ket (st b (fun i => if i.1 < off m then x i ^^ b else x i)) := by
            intro m hm
            induction m with
            | zero => simp [off]
            | succ m ihm =>
              have hlt : m < (List.finRange K).length := by simp; omega
              rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton]
              have hcat_app : ∀ (A B : List (LayeredCircuit Ntot)) (ψ : Qubits Ntot),
                  (LayeredCircuit.concat (A ++ B)).eval ψ =
                    (LayeredCircuit.concat B).eval ((LayeredCircuit.concat A).eval ψ) := by
                intro A B ψ; induction A generalizing ψ with
                | nil => simp
                | cons a A ihA => simp [ihA]
              rw [hcat_app, ihm (by omega)]
              simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
                LayeredCircuit.eval_comp, LayeredCircuit.eval_empty]
              let j₀ : Fin K := ⟨m, hm⟩
              have hget : (List.finRange K)[m]'hlt = j₀ := by simp [j₀]
              rw [hget]
              let curT : Fin t → Bool := fun i => if i.1 < off m then x i ^^ b else x i
              have hoff_j0 : off m + sz j₀ ≤ t := hoff_end j₀
              let blk : Fin (sz j₀) → Bool := fun s =>
                x ⟨off m + s.1, by omega⟩
              have hcomp : st b curT ∘ eCh j₀ =
                joinBits (Fin.cons b blk) (zeroStr (aChild j₀)) := by
                funext i
                rw [Function.comp_apply, heCh_apply]
                by_cases hi0 : i.1 = 0
                · rw [dite_eq_left hi0]
                  have hi' : i = Fin.castAdd (aChild j₀) 0 := Fin.ext (by simp [hi0])
                  conv_rhs => rw [hi', joinBits_castAdd, Fin.cons_zero]
                  by_cases hm0 : m = 0
                  · have hj0 : j₀.1 = 0 := hm0
                    rw [dite_eq_left hj0]; dsimp only [st]; rw [dite_eq_left rfl]
                  · have hj0 : j₀.1 ≠ 0 := hm0
                    rw [dite_eq_right hj0]
                    have h1 : ¬(t + j₀.1 = 0) := by dsimp only [j₀]; omega
                    have h2 : ¬(t + j₀.1 < t + 1) := by dsimp only [j₀]; omega
                    have h3 : t + j₀.1 < t + K := by dsimp only [j₀]; omega
                    dsimp only [st]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
                · rw [dite_eq_right hi0]
                  by_cases hi1 : i.1 < sz j₀ + 1
                  · rw [dite_eq_left hi1]
                    have hle : off j₀.1 + i.1 < t + 1 := by change off m + i.1 < t + 1; omega
                    have hnz : ¬(off j₀.1 + i.1 = 0) := by omega
                    have hnotlt : ¬(off j₀.1 + i.1 - 1 < off m) := by
                      change ¬(off m + i.1 - 1 < off m); omega
                    have hi' : i = Fin.castAdd (aChild j₀) ⟨i.1, hi1⟩ := Fin.ext rfl
                    have his : (⟨i.1, hi1⟩ : Fin (sz j₀ + 1)) =
                        Fin.succ ⟨i.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
                    conv_rhs => rw [hi', joinBits_castAdd, his, Fin.cons_succ]
                    dsimp only [st]; rw [dite_eq_right hnz, dite_eq_left hle]
                    dsimp only [curT]; rw [ite_eq_right hnotlt]
                    dsimp only [blk]; congr 1; apply Fin.ext; dsimp [j₀]; omega
                  · rw [dite_eq_right hi1]
                    have h1 : ¬(t + K + aTop + aChildOff j₀.1 + (i.1 - (sz j₀ + 1)) = 0) := by omega
                    have h2 : ¬(t + K + aTop + aChildOff j₀.1 + (i.1 - (sz j₀ + 1)) < t + 1) := by
                      omega
                    have h3 : ¬(t + K + aTop + aChildOff j₀.1 + (i.1 - (sz j₀ + 1)) < t + K) := by
                      omega
                    have hi' : i = Fin.natAdd (sz j₀ + 1) ⟨i.1 - (sz j₀ + 1), by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    conv_rhs => rw [hi', joinBits_natAdd, zeroStr_apply]
                    dsimp only [st]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
              have hky : ket (st b curT) =
                  embedState (eCh j₀) (st b curT)
                    (ket (joinBits (Fin.cons b blk) (zeroStr (aChild j₀)))) := by
                rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl (eCh j₀) _)]
              rw [hky, LayeredCircuit.eval_mapWires_embedState, ← LayeredCircuit.run_eq_eval_ket,
                cleanFanout_iff.mp (hChF j₀) b blk, embedState_ket]
              congr 1; funext q
              by_cases hmem : ∃ i : Fin (sz j₀ + 1 + aChild j₀), eCh j₀ i = q
              · obtain ⟨i, rfl⟩ := hmem
                rw [glue_apply_emb, heCh_apply]
                by_cases hi0 : i.1 = 0
                · rw [dite_eq_left hi0]
                  have hi' : i = Fin.castAdd (aChild j₀) 0 := Fin.ext (by simp [hi0])
                  conv_lhs => rw [hi', joinBits_castAdd, Fin.cons_zero]
                  by_cases hm0 : m = 0
                  · have hj0 : j₀.1 = 0 := hm0
                    rw [dite_eq_left hj0]; dsimp only [st]; rw [dite_eq_left rfl]
                  · have hj0 : j₀.1 ≠ 0 := hm0
                    rw [dite_eq_right hj0]
                    have h1 : ¬(t + j₀.1 = 0) := by dsimp only [j₀]; omega
                    have h2 : ¬(t + j₀.1 < t + 1) := by dsimp only [j₀]; omega
                    have h3 : t + j₀.1 < t + K := by dsimp only [j₀]; omega
                    dsimp only [st]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
                · rw [dite_eq_right hi0]
                  by_cases hi1 : i.1 < sz j₀ + 1
                  · rw [dite_eq_left hi1]
                    have hi' : i = Fin.castAdd (aChild j₀) ⟨i.1, hi1⟩ := Fin.ext rfl
                    have his : (⟨i.1, hi1⟩ : Fin (sz j₀ + 1)) =
                        Fin.succ ⟨i.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
                    conv_lhs => rw [hi', joinBits_castAdd, his, Fin.cons_succ]
                    have hle : off j₀.1 + i.1 < t + 1 := by change off m + i.1 < t + 1; omega
                    have hnz : ¬(off j₀.1 + i.1 = 0) := by omega
                    have hoff_m : off (m + 1) = off m + sz j₀ := hoff_succ j₀
                    have hlt_next : off j₀.1 + i.1 - 1 < off (m + 1) := by
                      change off m + i.1 - 1 < off (m + 1); omega
                    dsimp only [st]; rw [dite_eq_right hnz, dite_eq_left hle, ite_eq_left hlt_next]
                    dsimp only [blk]; congr 2; apply Fin.ext; dsimp [j₀]; omega
                  · rw [dite_eq_right hi1]
                    have hi' : i = Fin.natAdd (sz j₀ + 1) ⟨i.1 - (sz j₀ + 1), by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    conv_lhs => rw [hi', joinBits_natAdd, zeroStr_apply]
                    have h1 : ¬(t + K + aTop + aChildOff j₀.1 + (i.1 - (sz j₀ + 1)) = 0) := by omega
                    have h2 : ¬(t + K + aTop + aChildOff j₀.1 + (i.1 - (sz j₀ + 1)) < t + 1) := by
                      omega
                    have h3 : ¬(t + K + aTop + aChildOff j₀.1 + (i.1 - (sz j₀ + 1)) < t + K) := by
                      omega
                    dsimp only [st]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
              · rw [glue_of_not (eCh j₀) _ _ (forall_not_of_not_exists hmem)]
                have hnot_blk : ¬(off m + 1 ≤ q.1 ∧ q.1 ≤ off m + sz j₀) := by
                  rintro ⟨h1, h2⟩
                  apply hmem
                  refine ⟨⟨q.1 - off m, by omega⟩, ?_⟩
                  apply Fin.ext; rw [heCh_apply]
                  have hne0 : q.1 - off m ≠ 0 := by omega
                  have hlt1 : q.1 - off m < sz j₀ + 1 := by omega
                  rw [dite_eq_right hne0, dite_eq_left hlt1]; dsimp only [j₀]; omega
                dsimp only [st]
                by_cases h0 : q.1 = 0
                · rw [dite_eq_left h0, dite_eq_left h0]
                · rw [dite_eq_right h0, dite_eq_right h0]
                  by_cases h1 : q.1 < t + 1
                  · rw [dite_eq_left h1, dite_eq_left h1]
                    dsimp only [curT]
                    have hoff_m : off (m + 1) = off m + sz j₀ := hoff_succ j₀
                    have hiff : q.1 - 1 < off m ↔ q.1 - 1 < off (m + 1) := by omega
                    rw [if_congr hiff rfl rfl]
                  · rw [dite_eq_right h1, dite_eq_right h1]
          have h := hstep K le_rfl
          rw [List.take_of_length_le (by simp), hoff_K] at h
          rw [h]; congr 1; funext q
          dsimp only [st]
          by_cases h0 : q.1 = 0
          · rw [dite_eq_left h0, dite_eq_left h0]
          · rw [dite_eq_right h0, dite_eq_right h0]
            by_cases h1 : q.1 < t + 1
            · rw [dite_eq_left h1, dite_eq_left h1, ite_eq_left (by omega : q.1 - 1 < t)]
            · rw [dite_eq_right h1, dite_eq_right h1]
        have hst_init : joinBits (Fin.cons b x) (zeroStr aTot) = st false x := by
          funext q
          by_cases h0 : q.1 = 0
          · have hq : q = Fin.castAdd aTot 0 := Fin.ext (by simp [h0])
            rw [hq, joinBits_castAdd, Fin.cons_zero]; dsimp only [st]; rw [dite_eq_left (by simp)]
          · by_cases h1 : q.1 < t + 1
            · have hq : q = Fin.castAdd aTot ⟨q.1, h1⟩ := Fin.ext rfl
              have hs : (⟨q.1, h1⟩ : Fin (t + 1)) = Fin.succ ⟨q.1 - 1, by omega⟩ :=
                Fin.ext (by simp; omega)
              conv_lhs => rw [hq]
              rw [joinBits_castAdd, hs, Fin.cons_succ]
              dsimp only [st]; rw [dite_eq_right h0, dite_eq_left h1]
            · have hq : q = Fin.natAdd (t + 1) ⟨q.1 - (t + 1), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              conv_lhs => rw [hq]
              rw [joinBits_natAdd, zeroStr_apply]
              dsimp only [st]; rw [dite_eq_right h0, dite_eq_right h1]; split_ifs <;> rfl
        have hst_out : joinBits (Fin.cons b (fun i => x i ^^ b)) (zeroStr aTot) =
            st false (fun i => x i ^^ b) := by
          funext q
          by_cases h0 : q.1 = 0
          · have hq : q = Fin.castAdd aTot 0 := Fin.ext (by simp [h0])
            rw [hq, joinBits_castAdd, Fin.cons_zero]; dsimp only [st]; rw [dite_eq_left (by simp)]
          · by_cases h1 : q.1 < t + 1
            · have hq : q = Fin.castAdd aTot ⟨q.1, h1⟩ := Fin.ext rfl
              have hs : (⟨q.1, h1⟩ : Fin (t + 1)) = Fin.succ ⟨q.1 - 1, by omega⟩ :=
                Fin.ext (by simp; omega)
              conv_lhs => rw [hq]
              rw [joinBits_castAdd, hs, Fin.cons_succ]
              dsimp only [st]; rw [dite_eq_right h0, dite_eq_left h1]
            · have hq : q = Fin.natAdd (t + 1) ⟨q.1 - (t + 1), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              conv_lhs => rw [hq]
              rw [joinBits_natAdd, zeroStr_apply]
              dsimp only [st]; rw [dite_eq_right h0, dite_eq_right h1]; split_ifs <;> rfl
        rw [LayeredCircuit.run_eq_eval_ket, hst_init, hst_out]
        simp only [C, LayeredCircuit.eval_comp, hTop_eval, Bool.false_xor, hPar_eval, Bool.xor_self]

end Papers.arxiv_2601_03243
