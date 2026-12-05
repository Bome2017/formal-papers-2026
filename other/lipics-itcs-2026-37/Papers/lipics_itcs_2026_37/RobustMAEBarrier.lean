module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Yang Hu, and Hanlin Ren, "New
   Algebrization Barriers to Circuit Lower Bounds via Communication Complexity of Missing-String",
   lipics-itcs-2026-37, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.37. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_37.Defs
public import Papers.lipics_itcs_2026_37.RobustMAEStage

import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Basic.Countable.Defs
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2026_37.MultilinearSimulation
import Papers.lipics_itcs_2026_37.OracleSliceCircuits

/-!
# Half-Exponential Algebrization Barrier for `E` and Robust `MA_E` (Theorem 7)

This module proves **Theorem 7** (Sections 1.3–1.4): for every super-half-exponential function
`h : ℕ → ℕ` (`IsSuperHalfExponential h`), there exists an oracle `A₃` and its multilinear
extension `mleOracle A₃` such that:

1. Every language in `E^{Ã₃}` has `A₃`-oracle circuits of wire size at most `h n` on all
   sufficiently large input lengths `n` (and `O(h n + 1)` on all input lengths `n`).
2. Every `MA_E ∩ coMA_E` machine that is robust against `h`-size oracle circuits fails to decide
   any language relative to `mleOracle A₃` (so `Rob_h-MA_E^{Ã₃} = ∅ ⊆ SIZE^{A₃}[h]`).

## Proof outline

At each input length `j`, oracle `A₃` encodes an instance `(X_j, Y_j)` of
`XOR-Missing-String(2 ^ j, 2 ^ (h j / 4))` at strictly increasing arities `h j / 4 + j + 1`.
Using `IsSuperHalfExponential h`, we construct an interleaved schedule `(i_r, k_r)` with
`i_0 < k_0 < i_1 < k_1 < ...` where each robust `MA_E` machine `enumMAE r` is refuted at length
`i_r` during step `k_r` (via `shrink_rect_robust_MAE` and Lemma 8), while each deterministic `E`
machine `enumE s` is refuted at every length `j ≥ k_s` (via `shrink_rect_det_E` and Lemma 17).
Compactness (`koenig_infinite_branch`) extracts the infinite oracle `A₃`.
-/

public section

namespace Papers.lipics_itcs_2026_37

open Cslib Cslib.BitString Cslib.Communication Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Complexity Turing Turing.MultiTapePTM Finset

/-! ### Candidate Enumerations (`E` and `MA_E`) -/

private structure ECandidate : Type where
  k : ℕ
  m : ℕ
  M : MultiTapePTM k Bool (Fin m) Unit
  c : ℕ
  d : ℕ

private instance instCountableECandidate : Countable ECandidate := by
  have : ∀ k m, Countable (MultiTapePTM k Bool (Fin m) Unit) :=
    fun k m => (finite_multiTapePTM k m).to_countable
  let enc : ECandidate → Σ k m : ℕ, MultiTapePTM k Bool (Fin m) Unit × ℕ × ℕ :=
    fun x => ⟨x.k, x.m, x.M, x.c, x.d⟩
  refine Function.Injective.countable (f := enc) ?_
  intro a b h
  cases a; cases b
  dsimp only [enc] at h
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h1)
  have h3 := eq_of_heq h2
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl, rfl⟩ := h3
  rfl

private instance instNonemptyECandidate : Nonempty ECandidate :=
  ⟨⟨0, 1,
    { initial := 0
      tr := fun _ _ _ _ _ => .step ⟨0, fun i => i.elim0, none, none⟩ (fun _ => none) (fun _ => 0) },
    1, 1⟩⟩

private noncomputable def enumE (s : ℕ) : ECandidate :=
  (exists_surjective_nat ECandidate).choose s

private theorem enumE_surjective : Function.Surjective enumE :=
  (exists_surjective_nat ECandidate).choose_spec

private instance instCountableMAEMachine : Countable MAEMachine := by
  have : ∀ k m, Countable (MultiTapePTM k Bool (Fin m) Unit) :=
    fun k m => (finite_multiTapePTM k m).to_countable
  let enc : MAEMachine →
      Σ k₀ k₁ m₀ m₁ : ℕ,
        MultiTapePTM k₀ Bool (Fin m₀) Unit × MultiTapePTM k₁ Bool (Fin m₁) Unit ×
          ℕ × ℕ × ℕ × ℕ :=
    fun M => ⟨M.k₀, M.k₁, M.m₀, M.m₁, M.V₀, M.V₁, M.c, M.d, M.cπ, M.dπ⟩
  refine Function.Injective.countable (f := enc) ?_
  intro a b h
  cases a; cases b
  dsimp only [enc] at h
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h1)
  obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h2)
  obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h3)
  have h5 := eq_of_heq h4
  simp only [Prod.mk.injEq] at h5
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h5
  rfl

private instance instNonemptyMAEMachine : Nonempty MAEMachine :=
  let dummy : MultiTapePTM 0 Bool (Fin 1) Unit :=
    { initial := 0
      tr := fun _ _ _ _ _ => .step ⟨0, fun i => i.elim0, none, none⟩ (fun _ => none) (fun _ => 0) }
  ⟨⟨0, 0, 1, 1, dummy, dummy, 1, 1, 1, 1⟩⟩

private noncomputable def enumMAE (r : ℕ) : MAEMachine :=
  (exists_surjective_nat MAEMachine).choose r

private theorem enumMAE_surjective : Function.Surjective enumMAE :=
  (exists_surjective_nat MAEMachine).choose_spec

/-! ### Quantitative Cost Bounds for `E` and `MA_E` Candidates -/

private noncomputable def eExpBound (s : ℕ) : ℕ :=
  2 * (enumE s).d + 2 * (enumE s).c + 10

private noncomputable def ePrefixExp (r : ℕ) : ℕ :=
  2 + ∑ s ∈ Finset.range (r + 1), eExpBound s

private theorem ePrefixExp_mono : Monotone ePrefixExp := by
  intro a b hab
  unfold ePrefixExp
  have hsub : Finset.range (a + 1) ⊆ Finset.range (b + 1) :=
    Finset.range_mono (Nat.succ_le_succ hab)
  have hle := Finset.sum_le_sum_of_subset hsub (f := eExpBound)
  omega

private theorem eExpBound_le_ePrefixExp {s r : ℕ} (hsr : s ≤ r) :
    eExpBound s ≤ ePrefixExp r := by
  unfold ePrefixExp
  have hmem : s ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hsr)
  have hle := Finset.single_le_sum (f := eExpBound) (fun _ _ => Nat.zero_le _) hmem
  omega

private theorem eStep_cost_le {s j : ℕ} (hj : 1 ≤ j) :
    2 ^ j * (2 * ((enumE s).c * 2 ^ ((enumE s).d * j)) ^ 2) + (2 * 2 ^ j + 2) ≤
      2 ^ (eExpBound s * j) := by
  set c := (enumE s).c
  set d := (enumE s).d
  have hc : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
  have hT2 : 2 * (c * 2 ^ (d * j)) ^ 2 ≤ 2 ^ (2 * d * j + 2 * c + 1) := by
    calc 2 * (c * 2 ^ (d * j)) ^ 2 = 2 * c ^ 2 * (2 ^ (d * j)) ^ 2 := by ring
      _ ≤ 2 * (2 ^ c) ^ 2 * (2 ^ (d * j)) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hc 2))
      _ = 2 ^ (2 * d * j + 2 * c + 1) := by
          rw [← Nat.pow_mul, ← Nat.pow_mul, mul_assoc, ← Nat.pow_add, mul_comm 2, ← Nat.pow_succ]
          congr 1; rw [Nat.succ_eq_add_one]; ring
  have h1 : 2 ^ j * (2 * (c * 2 ^ (d * j)) ^ 2) ≤ 2 ^ ((2 * d + 1) * j + 2 * c + 2) := by
    calc 2 ^ j * (2 * (c * 2 ^ (d * j)) ^ 2)
        ≤ 2 ^ j * 2 ^ (2 * d * j + 2 * c + 1) := Nat.mul_le_mul_left _ hT2
      _ = 2 ^ ((2 * d + 1) * j + 2 * c + 1) := by rw [← Nat.pow_add]; congr 1; ring
      _ ≤ 2 ^ ((2 * d + 1) * j + 2 * c + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 * 2 ^ j + 2 ≤ 2 ^ ((2 * d + 1) * j + 2 * c + 2) := by
    have h4 : 2 * 2 ^ j + 2 ≤ 2 ^ (j + 2) := by
      have : 1 ≤ 2 ^ j := Nat.two_pow_pos j
      rw [Nat.pow_add]; norm_num; omega
    exact h4.trans (Nat.pow_le_pow_right (by decide) (by
      have : j ≤ (2 * d + 1) * j := by nlinarith
      omega))
  have hexp : (2 * d + 1) * j + 2 * c + 3 ≤ eExpBound s * j := by
    unfold eExpBound
    dsimp only [c, d]
    nlinarith
  calc 2 ^ j * (2 * (c * 2 ^ (d * j)) ^ 2) + (2 * 2 ^ j + 2)
      ≤ 2 * 2 ^ ((2 * d + 1) * j + 2 * c + 2) := by omega
    _ = 2 ^ ((2 * d + 1) * j + 2 * c + 3) := by rw [mul_comm 2, ← Nat.pow_succ]
    _ ≤ 2 ^ (eExpBound s * j) := Nat.pow_le_pow_right (by decide) hexp

private noncomputable def maExp (r : ℕ) : ℕ :=
  4 * ((enumMAE r).c + (enumMAE r).d + (enumMAE r).cπ + (enumMAE r).dπ + 4)

private noncomputable def maFmaCost (r i : ℕ) : ℕ :=
  let M := enumMAE r
  (2 ^ i + 2 ^ i * (M.cπ * 2 ^ (M.dπ * i))) +
  2 ^ i * (18 * (i + 4)) * (2 * (M.c * 2 ^ (M.d * i)) ^ 2)

private noncomputable def maDetCost (r i : ℕ) : ℕ :=
  let M := enumMAE r
  let L := M.cπ * 2 ^ (M.dπ * i)
  let T := M.c * 2 ^ (M.d * i)
  2 ^ i * 2 ^ L * 2 ^ T * (4 * T ^ 2) + 1

private theorem eighteen_mul_le_two_pow {i : ℕ} (hi : 10 ≤ i) : 18 * (i + 4) ≤ 2 ^ i := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ, mul_comm (2 ^ k) 2]
    omega

private theorem maFmaCost_le {r i : ℕ} (hi : 10 ≤ i) : maFmaCost r i ≤ 2 ^ (maExp r * i) := by
  set M := enumMAE r
  have h18 := eighteen_mul_le_two_pow hi
  have hc : M.c ≤ 2 ^ M.c := Nat.lt_two_pow_self.le
  have hcπ : M.cπ ≤ 2 ^ M.cπ := Nat.lt_two_pow_self.le
  have hT : M.c * 2 ^ (M.d * i) ≤ 2 ^ ((M.c + M.d) * i) := by
    calc M.c * 2 ^ (M.d * i) ≤ 2 ^ M.c * 2 ^ (M.d * i) := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (M.c + M.d * i) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ ((M.c + M.d) * i) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hL : M.cπ * 2 ^ (M.dπ * i) ≤ 2 ^ ((M.cπ + M.dπ) * i) := by
    calc M.cπ * 2 ^ (M.dπ * i) ≤ 2 ^ M.cπ * 2 ^ (M.dπ * i) := Nat.mul_le_mul_right _ hcπ
      _ = 2 ^ (M.cπ + M.dπ * i) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ ((M.cπ + M.dπ) * i) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  set B := (2 * M.c + 2 * M.d + M.cπ + M.dπ + 4) * i
  have hterm1 : 2 ^ i ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by dsimp only [B]; nlinarith)
  have hterm2 : 2 ^ i * (M.cπ * 2 ^ (M.dπ * i)) ≤ 2 ^ B := by
    calc 2 ^ i * (M.cπ * 2 ^ (M.dπ * i))
        ≤ 2 ^ i * 2 ^ ((M.cπ + M.dπ) * i) := Nat.mul_le_mul_left _ hL
      _ = 2 ^ ((M.cπ + M.dπ + 1) * i) := by rw [← Nat.pow_add]; congr 1; ring
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by dsimp only [B]; nlinarith)
  have hterm3 : 2 ^ i * (18 * (i + 4)) * (2 * (M.c * 2 ^ (M.d * i)) ^ 2) ≤ 2 ^ B := by
    calc 2 ^ i * (18 * (i + 4)) * (2 * (M.c * 2 ^ (M.d * i)) ^ 2)
        ≤ 2 ^ i * 2 ^ i * (2 * (2 ^ ((M.c + M.d) * i)) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h18)
            (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hT 2))
      _ = 2 ^ (2 * i + 1 + 2 * (M.c + M.d) * i) := by
          rw [← Nat.pow_mul, ← Nat.pow_add, mul_comm 2, ← Nat.pow_succ, ← Nat.pow_add]
          congr 1; rw [Nat.succ_eq_add_one]; ring
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by dsimp only [B]; nlinarith)
  have hB_exp : B + 2 ≤ maExp r * i := by
    unfold maExp
    dsimp only [B, M]
    nlinarith
  unfold maFmaCost
  dsimp only [M]
  calc (2 ^ i + 2 ^ i * (M.cπ * 2 ^ (M.dπ * i))) +
        2 ^ i * (18 * (i + 4)) * (2 * (M.c * 2 ^ (M.d * i)) ^ 2)
      ≤ 3 * 2 ^ B := by omega
    _ ≤ 2 ^ 2 * 2 ^ B := by omega
    _ = 2 ^ (B + 2) := by rw [← Nat.pow_add, add_comm]
    _ ≤ 2 ^ (maExp r * i) := Nat.pow_le_pow_right (by decide) hB_exp

private theorem maDetCost_le {r i : ℕ} (hi : 10 ≤ i) :
    maDetCost r i ≤ 2 ^ (2 ^ (maExp r * i)) := by
  set M := enumMAE r
  set L := M.cπ * 2 ^ (M.dπ * i)
  set T := M.c * 2 ^ (M.d * i)
  have hc : M.c ≤ 2 ^ M.c := Nat.lt_two_pow_self.le
  have hcπ : M.cπ ≤ 2 ^ M.cπ := Nat.lt_two_pow_self.le
  have hT : T ≤ 2 ^ ((M.c + M.d) * i) := by
    calc T ≤ 2 ^ M.c * 2 ^ (M.d * i) := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (M.c + M.d * i) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ ((M.c + M.d) * i) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hL : L ≤ 2 ^ ((M.cπ + M.dπ) * i) := by
    calc L ≤ 2 ^ M.cπ * 2 ^ (M.dπ * i) := Nat.mul_le_mul_right _ hcπ
      _ = 2 ^ (M.cπ + M.dπ * i) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ ((M.cπ + M.dπ) * i) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have h4T2 : 4 * T ^ 2 ≤ 2 ^ (2 * (M.c + M.d) * i + 2) := by
    calc 4 * T ^ 2 ≤ 4 * (2 ^ ((M.c + M.d) * i)) ^ 2 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hT 2)
      _ = 2 ^ (2 * (M.c + M.d) * i + 2) := by
          rw [← Nat.pow_mul, show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add]
          congr 1; ring
  have hprod : 2 ^ i * 2 ^ L * 2 ^ T * (4 * T ^ 2) + 1 ≤
      2 ^ (i + L + T + 2 * (M.c + M.d) * i + 3) := by
    have h1 : 2 ^ i * 2 ^ L * 2 ^ T * (4 * T ^ 2) ≤
        2 ^ (i + L + T + 2 * (M.c + M.d) * i + 2) := by
      calc 2 ^ i * 2 ^ L * 2 ^ T * (4 * T ^ 2)
          ≤ 2 ^ i * 2 ^ L * 2 ^ T * 2 ^ (2 * (M.c + M.d) * i + 2) := Nat.mul_le_mul_left _ h4T2
        _ = 2 ^ (i + L + T + 2 * (M.c + M.d) * i + 2) := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; congr 1
    have hpos : 1 ≤ 2 ^ (i + L + T + 2 * (M.c + M.d) * i + 2) := Nat.two_pow_pos _
    calc 2 ^ i * 2 ^ L * 2 ^ T * (4 * T ^ 2) + 1
        ≤ 2 * 2 ^ (i + L + T + 2 * (M.c + M.d) * i + 2) := by omega
      _ = 2 ^ (i + L + T + 2 * (M.c + M.d) * i + 3) := by rw [mul_comm 2, ← Nat.pow_succ]
  have hexp_le : i + L + T + 2 * (M.c + M.d) * i + 3 ≤ 2 ^ (maExp r * i) := by
    set E := (M.c + M.d + M.cπ + M.dπ + 2) * i
    have hA : i + 2 * (M.c + M.d) * i + 3 ≤ 2 ^ (2 * E) := by
      have hlin : i + 2 * (M.c + M.d) * i + 3 ≤ 2 * E := by dsimp only [E]; nlinarith
      exact hlin.trans Nat.lt_two_pow_self.le
    have hB : L ≤ 2 ^ (2 * E) :=
      hL.trans (Nat.pow_le_pow_right (by decide) (by dsimp only [E]; nlinarith))
    have hC : T ≤ 2 ^ (2 * E) :=
      hT.trans (Nat.pow_le_pow_right (by decide) (by dsimp only [E]; nlinarith))
    have h2E : 2 * E + 2 ≤ maExp r * i := by
      unfold maExp; dsimp only [E, M]; nlinarith
    calc i + L + T + 2 * (M.c + M.d) * i + 3
        = (i + 2 * (M.c + M.d) * i + 3) + L + T := by ring
      _ ≤ 3 * 2 ^ (2 * E) := by omega
      _ ≤ 2 ^ 2 * 2 ^ (2 * E) := by omega
      _ = 2 ^ (2 * E + 2) := by rw [← Nat.pow_add, add_comm]
      _ ≤ 2 ^ (maExp r * i) := Nat.pow_le_pow_right (by decide) h2E
  unfold maDetCost
  exact hprod.trans (Nat.pow_le_pow_right (by decide) hexp_le)

/-! ### Super-Half-Exponential Schedule `(i_r, k_r)` -/

section WithSuperHalfExp

variable (h : ℕ → ℕ) (hh : IsSuperHalfExponential h)

private abbrev bitM7 (j : ℕ) : ℕ := h j / 4
private abbrev halfLen7 (j : ℕ) : ℕ := h j / 4 + j
private abbrev n7 (j : ℕ) : ℕ := 2 ^ j
private abbrev m7 (j : ℕ) : ℕ := 2 ^ (h j / 4)

include hh in
private theorem halfLen7_strictMono : StrictMono (halfLen7 h) := by
  intro a b hab
  have hle : h a / 4 ≤ h b / 4 := Nat.div_le_div_right (hh.1 hab.le)
  dsimp only [halfLen7]
  omega

private noncomputable def jCirc7 : ℕ := max 10 (hh.2.1 20).choose

private theorem twenty_mul_le_of_ge_jCirc7 {j : ℕ} (hj : jCirc7 h hh ≤ j) : 20 * j ≤ h j :=
  (hh.2.1 20).choose_spec j (le_trans (le_max_right 10 _) hj)

private theorem ten_le_jCirc7 : 10 ≤ jCirc7 h hh := le_max_left 10 _

private theorem circ_wire_le_h {j : ℕ} (hj : jCirc7 h hh ≤ j) :
    2 * (bitM7 h j + j + 1) + 6 ≤ h j := by
  have h20 := twenty_mul_le_of_ge_jCirc7 h hh hj
  have h10 : 10 ≤ j := le_trans (ten_le_jCirc7 h hh) hj
  unfold bitM7
  omega

/-- Existence of the next schedule length `i_r` satisfying all 6 growth inequalities. -/
private theorem exists_next_schedI (r prevK prevMASum : ℕ) :
    ∃ i : ℕ,
      prevK + 1 ≤ i ∧
      jCirc7 h hh ≤ i ∧
      16 * (r + 10) ≤ h i ∧
      prevMASum + 2 ^ (h i / 8) + 3 * 2 ^ i + 2 ^ (maExp r * i) + 6 ≤ 2 * 2 ^ (h i / 8) ∧
      36 * 2 ^ (maExp r * i) * (2 * 2 ^ (h i / 8)) ≤ 2 ^ (h i / 4) ∧
      let c_r := 16 * (ePrefixExp r + 6)
      i + 1 ≤ h i / c_r ∧
      2 ^ (maExp r * i) ≤ h (h i / c_r) / 8 ∧
      ∀ j ≥ h i / c_r, (ePrefixExp r + 6) * j + (r + 10) ≤ h j / 8 := by
  let c_r := 16 * (ePrefixExp r + 6)
  have hc_pos : 1 ≤ c_r := by dsimp only [c_r]; omega
  -- Condition A: `h n ≥ (16 * (maExp r + 8) + 16 * c_r + 16 * (ePrefixExp r + 6) + 16 * (r + 10) +
  -- 100) * n`.
  let bigC : ℕ := 16 * (maExp r + 8) + 16 * c_r + 16 * (ePrefixExp r + 6) + 16 * (r + 10) + 100
  obtain ⟨N₁, hN₁⟩ := hh.2.1 bigC
  -- Condition B: `h (h n / c_r) ≥ 2 ^ ((maExp r + 4) * n)`.
  obtain ⟨N₂, hN₂⟩ := hh.2.2 c_r (maExp r + 4) hc_pos
  -- Condition C: `prevMASum ≤ 2 ^ n` (take `N₃ = prevMASum`).
  let i : ℕ := max (max (prevK + 1) (jCirc7 h hh)) (max (max N₁ N₂) (prevMASum + r + 20))
  have hi_prevK : prevK + 1 ≤ i := le_trans (le_max_left _ _) (le_max_left _ _)
  have hi_circ : jCirc7 h hh ≤ i := le_trans (le_max_right _ _) (le_max_left _ _)
  have hi_N₁ : N₁ ≤ i := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hi_N₂ : N₂ ≤ i := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hi_big : prevMASum + r + 20 ≤ i := le_trans (le_max_right _ _) (le_max_right _ _)
  have hbig_i : bigC * i ≤ h i := hN₁ i hi_N₁
  have hsuper_i : 2 ^ ((maExp r + 4) * i) ≤ h (h i / c_r) := hN₂ i hi_N₂
  refine ⟨i, hi_prevK, hi_circ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `16 * (r + 10) ≤ h i`.
    have : 16 * (r + 10) ≤ bigC * i := by dsimp only [bigC]; nlinarith
    exact this.trans hbig_i
  · -- `prevMASum + 2^(h i / 8) + 3 * 2^i + 2^(maExp r * i) + 6 ≤ 2 * 2^(h i / 8)`.
    have hhi8 : (maExp r + 4) * i ≤ h i / 8 := by
      have : 8 * ((maExp r + 4) * i) + 8 ≤ bigC * i := by dsimp only [bigC]; nlinarith
      omega
    have h1 : prevMASum ≤ 2 ^ (maExp r * i) := by
      have : prevMASum ≤ maExp r * i := by unfold maExp; nlinarith
      exact this.trans Nat.lt_two_pow_self.le
    have h2 : 3 * 2 ^ i + 6 ≤ 2 ^ (maExp r * i + 2) := by
      have : 1 ≤ maExp r := by unfold maExp; omega
      have hpow : 2 ^ i ≤ 2 ^ (maExp r * i) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      have h4 : 4 * 2 ^ (maExp r * i) = 2 ^ (maExp r * i + 2) := by
        rw [Nat.pow_add]; norm_num; ring
      have hpos : 6 ≤ 2 ^ i := by
        have : 10 ≤ i := by omega
        calc 6 ≤ 2 ^ 10 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) this
      omega
    have h3 : 2 ^ (maExp r * i) + 2 ^ (maExp r * i) + 2 ^ (maExp r * i + 2) ≤ 2 ^ (h i / 8) := by
      have hsum : 2 ^ (maExp r * i) + 2 ^ (maExp r * i) + 2 ^ (maExp r * i + 2) ≤
          2 ^ (maExp r * i + 3) := by
        rw [Nat.pow_add, Nat.pow_add]; norm_num; omega
      exact hsum.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
    omega
  · -- `36 * 2^(maExp r * i) * (2 * 2^(h i / 8)) ≤ 2^(h i / 4)`.
    have h72 : 72 ≤ 2 ^ 7 := by decide
    have hexp : 7 + maExp r * i + h i / 8 ≤ h i / 4 := by
      have hdiff : 8 * (7 + maExp r * i) + 16 ≤ bigC * i := by dsimp only [bigC]; nlinarith
      omega
    calc 36 * 2 ^ (maExp r * i) * (2 * 2 ^ (h i / 8))
        = 72 * 2 ^ (maExp r * i) * 2 ^ (h i / 8) := by ring
      _ ≤ 2 ^ 7 * 2 ^ (maExp r * i) * 2 ^ (h i / 8) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h72)
      _ = 2 ^ (7 + maExp r * i + h i / 8) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ ≤ 2 ^ (h i / 4) := Nat.pow_le_pow_right (by decide) hexp
  · -- `i + 1 ≤ h i / c_r`.
    have : c_r * (i + 1) ≤ bigC * i := by dsimp only [bigC]; nlinarith
    exact (Nat.le_div_iff_mul_le hc_pos).mpr (by rw [mul_comm]; exact this.trans hbig_i)
  · -- `2 ^ (maExp r * i) ≤ h (h i / c_r) / 8`.
    have h8 : 8 * 2 ^ (maExp r * i) ≤ 2 ^ ((maExp r + 4) * i) := by
      have : 8 * 2 ^ (maExp r * i) = 2 ^ (maExp r * i + 3) := by
        rw [Nat.pow_add]; norm_num; ring
      rw [this]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [mul_comm]; exact h8.trans hsuper_i)
  · -- `∀ j ≥ h i / c_r, (ePrefixExp r + 6) * j + (r + 10) ≤ h j / 8`.
    intro j hj
    have hi_le_j : i ≤ j := by
      have : c_r * (i + 1) ≤ bigC * i := by dsimp only [bigC]; nlinarith
      have h1 : i + 1 ≤ h i / c_r :=
        (Nat.le_div_iff_mul_le hc_pos).mpr (by rw [mul_comm]; exact this.trans hbig_i)
      exact le_trans (by omega : i ≤ i + 1) (h1.trans hj)
    have hbig_j : bigC * j ≤ h j := hN₁ j (hi_N₁.trans hi_le_j)
    have hbound : 8 * ((ePrefixExp r + 6) * j + (r + 10)) + 8 ≤ bigC * j := by
      dsimp only [bigC]; nlinarith
    omega

/-- Recursive 3-tuple schedule `(i_r, k_r, sumMA_r)` for Theorem 7. -/
private noncomputable def sched7 : ℕ → ℕ × ℕ × ℕ
  | 0 =>
    let i₀ := (exists_next_schedI h hh 0 (jCirc7 h hh) 0).choose
    let k₀ := h i₀ / (16 * (ePrefixExp 0 + 6))
    (i₀, k₀, maDetCost 0 i₀)
  | r + 1 =>
    let prev := sched7 r
    let i_next := (exists_next_schedI h hh (r + 1) prev.2.1 prev.2.2).choose
    let k_next := h i_next / (16 * (ePrefixExp (r + 1) + 6))
    (i_next, k_next, prev.2.2 + maDetCost (r + 1) i_next)

private noncomputable def schedI (r : ℕ) : ℕ := (sched7 h hh r).1
private noncomputable def schedK (r : ℕ) : ℕ := (sched7 h hh r).2.1
private noncomputable def schedMASum (r : ℕ) : ℕ := (sched7 h hh r).2.2

private noncomputable def schedPrevK : ℕ → ℕ
  | 0 => jCirc7 h hh
  | r + 1 => schedK h hh r

private noncomputable def schedPrevMASum : ℕ → ℕ
  | 0 => 0
  | r + 1 => schedMASum h hh r

private theorem schedI_spec (r : ℕ) :
    schedPrevK h hh r + 1 ≤ schedI h hh r ∧
    jCirc7 h hh ≤ schedI h hh r ∧
    16 * (r + 10) ≤ h (schedI h hh r) ∧
    schedPrevMASum h hh r + 2 ^ (h (schedI h hh r) / 8) + 3 * 2 ^ (schedI h hh r) +
      2 ^ (maExp r * schedI h hh r) + 6 ≤ 2 * 2 ^ (h (schedI h hh r) / 8) ∧
    36 * 2 ^ (maExp r * schedI h hh r) * (2 * 2 ^ (h (schedI h hh r) / 8)) ≤
      2 ^ (h (schedI h hh r) / 4) ∧
    schedI h hh r + 1 ≤ schedK h hh r ∧
    2 ^ (maExp r * schedI h hh r) ≤ h (schedK h hh r) / 8 ∧
    ∀ j ≥ schedK h hh r, (ePrefixExp r + 6) * j + (r + 10) ≤ h j / 8 := by
  cases r with
  | zero =>
    exact (exists_next_schedI h hh 0 (jCirc7 h hh) 0).choose_spec
  | succ r =>
    exact (exists_next_schedI h hh (r + 1) (sched7 h hh r).2.1 (sched7 h hh r).2.2).choose_spec

private theorem schedK_eq (r : ℕ) :
    schedK h hh r = h (schedI h hh r) / (16 * (ePrefixExp r + 6)) := by
  cases r <;> rfl

private theorem schedMASum_eq_sum (r : ℕ) :
    schedPrevMASum h hh r = ∑ s ∈ Finset.range r, maDetCost s (schedI h hh s) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Finset.sum_range_succ, ← ih]
    cases r with
    | zero => simp [schedPrevMASum, schedMASum, schedI, sched7]
    | succ r => rfl

private theorem schedK_strictMono : StrictMono (schedK h hh) := by
  refine strictMono_nat_of_lt_succ fun r => ?_
  have h1 := (schedI_spec h hh (r + 1)).1
  have h2 := (schedI_spec h hh (r + 1)).2.2.2.2.2.1
  change schedK h hh r + 1 ≤ schedI h hh (r + 1) at h1
  omega

private theorem le_schedK (r : ℕ) : r ≤ schedK h hh r := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    have hlt := schedK_strictMono h hh (Nat.lt_succ_self r)
    rw [Nat.succ_eq_add_one] at hlt
    omega

private theorem jCirc7_le_schedK (r : ℕ) : jCirc7 h hh ≤ schedK h hh r := by
  have h1 := (schedI_spec h hh r).2.1
  have h2 := (schedI_spec h hh r).2.2.2.2.2.1
  omega

/-! ### Finite-Horizon Ambient Space, Query Dependencies, and Shrinking Loop -/

private abbrev StagePair7 (j : ℕ) : Type :=
  XorList (n7 j) (m7 h j) × XorList (n7 j) (m7 h j)

private abbrev AllX7 (N : ℕ) : Type := ∀ j : Fin N, XorList (n7 j.val) (m7 h j.val)
private abbrev AllY7 (N : ℕ) : Type := ∀ j : Fin N, XorList (n7 j.val) (m7 h j.val)

private def halfOracle7 (N : ℕ) (Z : AllX7 h N) : Language Bool :=
  halfOracleOf (halfLen7 h) fun j =>
    if hj : j < N then encodeXorHalfBit j (bitM7 h j) (Z ⟨j, hj⟩) else fun _ => false

private def fullOracle7 (N : ℕ) (X : AllX7 h N) (Y : AllY7 h N) : Language Bool :=
  combineOracleHalves false (halfOracle7 h N X) (halfOracle7 h N Y)

private theorem fullOracle7_eq_fullOracleOf (N : ℕ) (X : AllX7 h N) (Y : AllY7 h N) :
    fullOracle7 h N X Y =
      fullOracleOf (halfLen7 h)
        (fun j => if hj : j < N then encodeXorHalfBit j (bitM7 h j) (X ⟨j, hj⟩) else fun _ => false)
        (fun j => if hj : j < N then encodeXorHalfBit j (bitM7 h j) (Y ⟨j,
          hj⟩) else fun _ => false) :=
  rfl

include hh in
private theorem fullOracle7_slice {N : ℕ} (idx : Fin N) (X : AllX7 h N) (Y : AllY7 h N) :
    (fullOracle7 h N X Y).slice (bitM7 h idx.val + idx.val + 1) =
      encodeXorSliceBit idx.val (bitM7 h idx.val) (X idx) (Y idx) := by
  rw [fullOracle7_eq_fullOracleOf]
  have hsl := slice_fullOracleOf (halfLen7_strictMono h hh).injective
    (fun j => if hj : j < N then encodeXorHalfBit j (bitM7 h j) (X ⟨j, hj⟩) else fun _ => false)
    (fun j => if hj : j < N then encodeXorHalfBit j (bitM7 h j) (Y ⟨j, hj⟩) else fun _ => false)
    idx.val
  funext u
  have hu := congrFun hsl u
  rw [encodeXorSliceBit_apply]
  simpa [idx.isLt] using hu

/-- Query horizon for all `E` machines active at length `j`. -/
private noncomputable def eQueryDep (j : ℕ) : ℕ :=
  1 + j + ∑ s ∈ Finset.range (j + 1), (enumE s).c * 2 ^ ((enumE s).d * j)

/-- Query horizon for `enumMAE r` at length `schedI h hh r`. -/
private noncomputable def maQueryDep (r : ℕ) : ℕ :=
  1 + schedI h hh r + (enumMAE r).c * 2 ^ ((enumMAE r).d * schedI h hh r)

/-- Split `AllX7 h N` at coordinate `idx : Fin N`. -/
private def splitAll7 {N : ℕ} (idx : Fin N) :
    AllX7 h N ≃
      XorList (n7 idx.val) (m7 h idx.val) ×
        (∀ j : {j : Fin N // j ≠ idx}, XorList (n7 j.1.val) (m7 h j.1.val)) where
  toFun X := (X idx, fun j => X j.1)
  invFun p j := if hj : j = idx then hj ▸ p.1 else p.2 ⟨j, hj⟩
  left_inv X := by
    funext j; by_cases hj : j = idx
    · subst hj; simp
    · simp [hj]
  right_inv p := by
    rcases p with ⟨x0, rest⟩
    refine Prod.ext (by simp) ?_
    funext j
    simp [j.2]

private theorem card_allX7_split {N : ℕ} (idx : Fin N) :
    Fintype.card (AllX7 h N) * Fintype.card (AllY7 h N) =
      2 ^ (2 * 2 ^ idx.val * 2 ^ (bitM7 h idx.val)) *
        Fintype.card (∀ j : {j : Fin N // j ≠ idx}, XorList (n7 j.1.val) (m7 h j.1.val)) *
        Fintype.card (∀ j : {j : Fin N // j ≠ idx}, XorList (n7 j.1.val) (m7 h j.1.val)) := by
  have hc : Fintype.card (AllX7 h N) =
      2 ^ (2 ^ idx.val * 2 ^ (bitM7 h idx.val)) *
        Fintype.card (∀ j : {j : Fin N // j ≠ idx}, XorList (n7 j.1.val) (m7 h j.1.val)) := by
    rw [Fintype.card_congr (splitAll7 h idx), Fintype.card_prod]
    congr 1
    exact XorList.card (n7 idx.val) (m7 h idx.val)
  change Fintype.card (AllX7 h N) * Fintype.card (AllX7 h N) = _
  rw [hc]
  have hpow : 2 ^ (2 ^ idx.val * 2 ^ (bitM7 h idx.val)) *
      2 ^ (2 ^ idx.val * 2 ^ (bitM7 h idx.val)) =
      2 ^ (2 * 2 ^ idx.val * 2 ^ (bitM7 h idx.val)) := by
    rw [← Nat.pow_add]; congr 1; ring
  calc _ = (2 ^ (2 ^ idx.val * 2 ^ (bitM7 h idx.val)) *
            2 ^ (2 ^ idx.val * 2 ^ (bitM7 h idx.val))) *
            Fintype.card (∀ j : {j : Fin N // j ≠ idx}, XorList (n7 j.1.val) (m7 h j.1.val)) *
            Fintype.card (∀ j : {j : Fin N // j ≠ idx}, XorList (n7 j.1.val) (m7 h j.1.val)) := by
          ring
    _ = _ := by rw [hpow]

/-- Exact deficiency budget accumulated before `step`. -/
private noncomputable def deficMA (step : ℕ) : ℕ :=
  ∑ r ∈ Finset.range step, if schedK h hh r < step then maDetCost r (schedI h hh r) else 0

private noncomputable def deficE (step : ℕ) : ℕ :=
  ∑ j ∈ Finset.range step, ∑ s ∈ Finset.range (j + 1),
    if schedK h hh s ≤ j then 2 ^ (eExpBound s * j) else 0

/-- Finite-horizon shrinking invariant: existence of a large rectangle at `step ≤ N` refuting all
scheduled robust `MA_E` machines with `k_r < step` and all `E` machines at lengths `j < step`. -/
private theorem exists_shrunk_rect (N : ℕ) :
    ∀ step ≤ N,
      ∃ (𝒜 : Finset (AllX7 h N)) (ℬ : Finset (AllY7 h N)),
        Fintype.card (AllX7 h N) * Fintype.card (AllY7 h N) ≤
          2 ^ (deficMA h hh step + deficE h hh step) * (𝒜.card * ℬ.card) ∧
        (∀ X ∈ 𝒜, ∀ Y ∈ ℬ,
          ∀ (r : ℕ), schedK h hh r < step → maQueryDep h hh r ≤ N →
            (enumMAE r).IsRobustAgainst h →
            ¬∃ f : BitString (schedI h hh r) → Bool,
              ∀ x : BitString (schedI h hh r),
                (enumMAE r).DecidesAt (mleOracle (fullOracle7 h N X Y)) (List.ofFn x) (f x)) ∧
        (∀ X ∈ 𝒜, ∀ Y ∈ ℬ,
          ∀ (j : Fin N), j.val < step → eQueryDep j.val ≤ N →
            ∀ (s : ℕ), schedK h hh s ≤ j.val →
              ¬(xorMissingString (n7 j.val) (m7 h j.val)).rel (X j) (Y j)
                (fun ix : Fin (2 ^ j.val) =>
                  decodeBoolOut (runWithCoins (enumE s).M (mleOracle (fullOracle7 h N X Y))
                    ((enumE s).c * 2 ^ ((enumE s).d * j.val))
                    (List.ofFn ((BitString.equivFin j.val).symm ix)) (fun _ => false)))) := by
  classical
  intro step
  induction step with
  | zero =>
    intro _
    refine ⟨Finset.univ, Finset.univ, ?_, fun _ _ _ _ _ hlt => by omega,
      fun _ _ _ _ _ hlt => by omega⟩
    simp [deficMA, deficE]
  | succ step ih =>
    intro hstepN
    obtain ⟨𝒜₀, ℬ₀, hdef₀, hMA₀, hE₀⟩ := ih (Nat.le_of_succ_le hstepN)
    -- Phase A: Refute the unique `r` with `schedK r = step` (if any, robust, and within horizon
    -- `N`).
    have hPhaseA :
        ∃ (𝒜₁ : Finset (AllX7 h N)) (ℬ₁ : Finset (AllY7 h N)),
          𝒜₁ ⊆ 𝒜₀ ∧ ℬ₁ ⊆ ℬ₀ ∧
          Fintype.card (AllX7 h N) * Fintype.card (AllY7 h N) ≤
            2 ^ (deficMA h hh (step + 1) + deficE h hh step) * (𝒜₁.card * ℬ₁.card) ∧
          (∀ X ∈ 𝒜₁, ∀ Y ∈ ℬ₁,
            ∀ (r : ℕ), schedK h hh r = step → maQueryDep h hh r ≤ N →
              (enumMAE r).IsRobustAgainst h →
              ¬∃ f : BitString (schedI h hh r) → Bool,
                ∀ x : BitString (schedI h hh r),
                  (enumMAE r).DecidesAt (mleOracle (fullOracle7 h N X Y)) (List.ofFn x) (f x)) := by
      -- Express `deficMA (step + 1)` in terms of `deficMA step`.
      by_cases hex : ∃ r : ℕ, schedK h hh r = step ∧ maQueryDep h hh r ≤ N ∧
          (enumMAE r).IsRobustAgainst h
      · obtain ⟨r, hrK, hrDep, hrRob⟩ := hex
        have hr_le_step : r ≤ step := hrK ▸ le_schedK h hh r
        have hi_lt_N : schedI h hh r < N := by
          have := (schedI_spec h hh r).2.2.2.2.2.1
          omega
        let idxI : Fin N := ⟨schedI h hh r, hi_lt_N⟩
        have hD_MA_le : deficMA h hh step ≤ schedPrevMASum h hh r := by
          rw [schedMASum_eq_sum h hh r]
          unfold deficMA
          have h1 : ∀ s ∈ Finset.range step,
              (if schedK h hh s < step then maDetCost s (schedI h hh s) else 0) ≤
              (if s < r then maDetCost s (schedI h hh s) else 0) := fun s _ => by
            by_cases hlt : schedK h hh s < step
            · have hsr : s < r := by
                by_contra hge
                have hle := schedK_strictMono h hh |>.monotone (not_lt.mp hge)
                omega
              simp [hlt, hsr]
            · simp [hlt]
          calc _ ≤ ∑ s ∈ Finset.range step, if s < r then maDetCost s (schedI h hh s) else 0 :=
                Finset.sum_le_sum h1
            _ = ∑ s ∈ (Finset.range step).filter (fun s => s < r), maDetCost s (schedI h hh s) := by
                rw [Finset.sum_filter]
            _ ≤ ∑ s ∈ Finset.range r, maDetCost s (schedI h hh s) := by
                refine Finset.sum_le_sum_of_subset fun s hs => ?_
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
        have hD_E_le : deficE h hh step ≤ 2 ^ (h (schedI h hh r) / 8) := by
          unfold deficE
          have heach : ∀ j ∈ Finset.range step,
              (∑ s ∈ Finset.range (j + 1), if schedK h hh s ≤ j then 2 ^ (eExpBound s * j) else 0) ≤
                (r + 1) * 2 ^ (ePrefixExp r * step) := by
            intro j hj
            have hjlt : j < step := Finset.mem_range.mp hj
            have hsub : ∀ s ∈ Finset.range (j + 1),
                (if schedK h hh s ≤ j then 2 ^ (eExpBound s * j) else 0) ≤
                (if s ≤ r then 2 ^ (ePrefixExp r * step) else 0) := fun s _ => by
              by_cases hs : schedK h hh s ≤ j
              · have hsr : s ≤ r := by
                  by_contra hgt
                  have hlt := schedK_strictMono h hh (not_le.mp hgt)
                  omega
                simp only [hs, hsr, ite_true]
                exact Nat.pow_le_pow_right (by decide)
                  (Nat.mul_le_mul (eExpBound_le_ePrefixExp hsr) hjlt.le)
              · simp [hs]
            calc _ ≤ ∑ s ∈ Finset.range (j + 1), if s ≤ r then 2 ^ (ePrefixExp r * step) else 0 :=
                  Finset.sum_le_sum hsub
              _ = ((Finset.range (j + 1)).filter fun s => s ≤ r).card *
                    2 ^ (ePrefixExp r * step) := by
                  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
              _ ≤ (r + 1) * 2 ^ (ePrefixExp r * step) := by
                  refine Nat.mul_le_mul_right _ ?_
                  have hsub2 : (Finset.range (j + 1)).filter (fun s => s ≤
                    r) ⊆ Finset.range (r + 1) := by
                    intro s hs
                    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2)
                  exact (Finset.card_le_card hsub2).trans (by simp)
          have hsum_le : deficE h hh step ≤ step * ((r + 1) * 2 ^ (ePrefixExp r * step)) := by
            calc _ ≤ ∑ _j ∈ Finset.range step, (r + 1) * 2 ^ (ePrefixExp r * step) :=
                  Finset.sum_le_sum heach
              _ = step * ((r + 1) * 2 ^ (ePrefixExp r * step)) := by
                  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          have hstep_pow : step ≤ 2 ^ step := Nat.lt_two_pow_self.le
          have hr_pow : r + 1 ≤ 2 ^ (r + 1) := Nat.lt_two_pow_self.le
          have hstep_eq : step = h (schedI h hh r) / (16 * (ePrefixExp r + 6)) :=
            hrK.symm.trans (schedK_eq h hh r)
          have hexp_le : step + (r + 1) + ePrefixExp r * step ≤ h (schedI h hh r) / 8 := by
            have hmul : (16 * (ePrefixExp r + 6)) * step ≤ h (schedI h hh r) := by
              rw [hstep_eq]
              exact Nat.mul_div_le _ _
            have hr16 := (schedI_spec h hh r).2.2.1
            have h1 : (ePrefixExp r + 1) * step ≤ h (schedI h hh r) / 16 := by
              have : 16 * ((ePrefixExp r + 1) * step) ≤ h (schedI h hh r) := by nlinarith
              omega
            have hadd : step + ePrefixExp r * step = (ePrefixExp r + 1) * step := by ring
            omega
          calc deficE h hh step ≤ 2 ^ step * (2 ^ (r + 1) * 2 ^ (ePrefixExp r * step)) :=
                hsum_le.trans (Nat.mul_le_mul hstep_pow (Nat.mul_le_mul_right _ hr_pow))
            _ = 2 ^ (step + (r + 1) + ePrefixExp r * step) := by
                rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; ring
            _ ≤ 2 ^ (h (schedI h hh r) / 8) := Nat.pow_le_pow_right (by decide) hexp_le
        -- Map `𝒜₀, ℬ₀` through `splitAll7 h idxI` and apply `shrink_rect_robust_MAE`.
        let e := splitAll7 h idxI
        let 𝒜_sp := 𝒜₀.map e.toEmbedding
        let ℬ_sp := ℬ₀.map e.toEmbedding
        have hdef_sp : 2 ^ (2 * 2 ^ idxI.val * 2 ^ (bitM7 h idxI.val)) *
            Fintype.card (∀ j : {j : Fin N // j ≠ idxI}, XorList (n7 j.1.val) (m7 h j.1.val)) *
            Fintype.card (∀ j : {j : Fin N // j ≠ idxI}, XorList (n7 j.1.val) (m7 h j.1.val)) ≤
            2 ^ (deficMA h hh step + deficE h hh step) * (𝒜_sp.card * ℬ_sp.card) := by
          rw [Finset.card_map, Finset.card_map, ← card_allX7_split h idxI]
          exact hdef₀
        have hi10 : 10 ≤ schedI h hh r :=
          le_trans (ten_le_jCirc7 h hh) (schedI_spec h hh r).2.1
        have hC_le : (fmaFromMAEMachine (enumMAE r)
            (fun p => halfOracle7 h N (e.symm p))
            (fun q => halfOracle7 h N (e.symm q))).complexity ≤ 2 ^ (maExp r * schedI h hh r) := by
          rw [fmaFromMAEMachine_complexity]
          exact maFmaCost_le hi10
        have hbudget :
            let C := (fmaFromMAEMachine (enumMAE r)
              (fun p => halfOracle7 h N (e.symm p))
              (fun q => halfOracle7 h N (e.symm q))).complexity
            36 * C * ((deficMA h hh step + deficE h hh step) + 3 * 2 ^ idxI.val + C + 6) ≤
              2 ^ (bitM7 h idxI.val) := by
          dsimp only
          have hspec := schedI_spec h hh r
          have hsum_le :
              (deficMA h hh step + deficE h hh step) + 3 * 2 ^ schedI h hh r +
                (fmaFromMAEMachine (enumMAE r) (fun p => halfOracle7 h N (e.symm p))
                  (fun q => halfOracle7 h N (e.symm q))).complexity + 6 ≤
                2 * 2 ^ (h (schedI h hh r) / 8) := by
            have h4 := hspec.2.2.2.1
            omega
          exact (Nat.mul_le_mul (Nat.mul_le_mul_left 36 hC_le) hsum_le).trans hspec.2.2.2.2.1
        have hslice_sp : ∀ p q,
            (combineOracleHalves false (halfOracle7 h N (e.symm p))
              (halfOracle7 h N (e.symm q))).slice (bitM7 h idxI.val + idxI.val + 1) =
              encodeXorSliceBit idxI.val (bitM7 h idxI.val) p.1 q.1 := by
          intro p q
          have hsl := fullOracle7_slice h hh idxI (e.symm p) (e.symm q)
          have hp1 : e.symm p idxI = p.1 := by simp [e, splitAll7]
          have hq1 : e.symm q idxI = q.1 := by simp [e, splitAll7]
          simpa [fullOracle7, hp1, hq1] using hsl
        obtain ⟨𝒜_sp', ℬ_sp', hAsub, hBsub, hdef', hbad'⟩ :=
          shrink_rect_robust_MAE (enumMAE r) hrRob
            (circ_wire_le_h h hh (schedI_spec h hh r).2.1)
            (fun p => halfOracle7 h N (e.symm p)) (fun q => halfOracle7 h N (e.symm q))
            hslice_sp 𝒜_sp ℬ_sp hdef_sp hbudget
        let 𝒜₁ := 𝒜_sp'.map e.symm.toEmbedding
        let ℬ₁ := ℬ_sp'.map e.symm.toEmbedding
        have hMA_step : deficMA h hh step + maDetCost r (schedI h hh r) ≤
          deficMA h hh (step + 1) := by
          unfold deficMA
          rw [Finset.sum_range_succ]
          have h1 : ∑ s ∈ Finset.range step,
              (if schedK h hh s < step then maDetCost s (schedI h hh s) else 0) +
              (if r < step then maDetCost r (schedI h hh r) else 0) ≤
              ∑ s ∈ Finset.range step,
                if schedK h hh s < step + 1 then maDetCost s (schedI h hh s) else 0 := by
            by_cases hlt : r < step
            · simp only [hlt, ite_true]
              have hmem : r ∈ Finset.range step := Finset.mem_range.mpr hlt
              rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
              have hlt_r : ¬(schedK h hh r < step) := by omega
              have hlt_r1 : schedK h hh r < step + 1 := by omega
              simp only [hlt_r, ite_false, zero_add, hlt_r1, ite_true]
              rw [add_comm]
              refine Nat.add_le_add_left (Finset.sum_le_sum fun s _ => ?_) _
              split_ifs <;> omega
            · simp only [hlt, ite_false, add_zero]
              exact Finset.sum_le_sum fun s _ => by split_ifs <;> omega
          by_cases hlt : r < step
          · simp only [hlt, ite_true] at h1
            omega
          · have hreq : r = step := by omega
            simp only [hlt, ite_false, add_zero] at h1
            have hks : schedK h hh step < step + 1 := by rw [← hreq, hrK]; omega
            simp only [hks, ite_true, hreq]
            omega
        refine ⟨𝒜₁, ℬ₁, ?_, ?_, ?_, ?_⟩
        · intro X hX
          obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hX
          obtain ⟨X', hX', hpeq⟩ := Finset.mem_map.mp (hAsub hp)
          rw [← hpeq]; simpa [e] using hX'
        · intro Y hY
          obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hY
          obtain ⟨Y', hY', hqeq⟩ := Finset.mem_map.mp (hBsub hq)
          rw [← hqeq]; simpa [e] using hY'
        · dsimp only [𝒜₁, ℬ₁]
          rw [Finset.card_map, Finset.card_map]
          rw [← card_allX7_split h idxI] at hdef'
          have hexp_eq :
              deficMA h hh step + deficE h hh step +
                (2 ^ idxI.val * 2 ^ ((enumMAE r).cπ * 2 ^ ((enumMAE r).dπ * idxI.val)) *
                  2 ^ ((enumMAE r).c * 2 ^ ((enumMAE r).d * idxI.val)) *
                  (4 * ((enumMAE r).c * 2 ^ ((enumMAE r).d * idxI.val)) ^ 2)) + 1 ≤
                deficMA h hh (step + 1) + deficE h hh step := by
            unfold maDetCost at hMA_step
            dsimp only at hMA_step
            dsimp only [idxI]
            omega
          exact hdef'.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp_eq))
        · intro X hX Y hY r' hr'K _ _
          have hr'eq : r' = r := (schedK_strictMono h hh).injective (hr'K.trans hrK.symm)
          subst hr'eq
          obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hX
          obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hY
          exact hbad' p hp q hq
      · -- No robust `MA_E` machine scheduled at `step` within horizon `N`: keep `𝒜₀, ℬ₀`.
        have hMA_mono : deficMA h hh step ≤ deficMA h hh (step + 1) := by
          unfold deficMA
          rw [Finset.sum_range_succ]
          refine le_trans (Finset.sum_le_sum fun s _ => by split_ifs <;> omega)
            (Nat.le_add_right _ _)
        refine ⟨𝒜₀, ℬ₀, Finset.Subset.rfl, Finset.Subset.rfl,
          hdef₀.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))), ?_⟩
        intro _ _ _ _ r hrK hrDep hrRob
        exact (hex ⟨r, hrK, hrDep, hrRob⟩).elim
    obtain ⟨𝒜₁, ℬ₁, hA₁, hB₁, hdef₁, hMA₁⟩ := hPhaseA
    -- Phase B: Refute all `E` machines `s ≤ step` with `schedK s ≤ step` at length `step` (if
    -- `eQueryDep step ≤ N`).
    let idxS : Fin N := ⟨step, hstepN⟩
    have hPhaseB :
        ∀ (m : ℕ), m ≤ step + 1 →
          ∃ (𝒜 : Finset (AllX7 h N)) (ℬ : Finset (AllY7 h N)),
            𝒜 ⊆ 𝒜₁ ∧ ℬ ⊆ ℬ₁ ∧
            Fintype.card (AllX7 h N) * Fintype.card (AllY7 h N) ≤
              2 ^ (deficMA h hh (step + 1) + deficE h hh step +
                ∑ s ∈ Finset.range m, if schedK h hh s ≤
                  step then 2 ^ (eExpBound s * step) else 0) *
                (𝒜.card * ℬ.card) ∧
            (∀ X ∈ 𝒜, ∀ Y ∈ ℬ, eQueryDep step ≤ N →
              ∀ s < m, schedK h hh s ≤ step →
                ¬(xorMissingString (n7 step) (m7 h step)).rel (X idxS) (Y idxS)
                  (fun ix : Fin (2 ^ step) =>
                    decodeBoolOut (runWithCoins (enumE s).M (mleOracle (fullOracle7 h N X Y))
                      ((enumE s).c * 2 ^ ((enumE s).d * step))
                      (List.ofFn ((BitString.equivFin step).symm ix)) (fun _ => false)))) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨𝒜₁, ℬ₁, Finset.Subset.rfl, Finset.Subset.rfl, by simpa using hdef₁,
          fun _ _ _ _ _ _ hlt => by omega⟩
      | succ m ihm =>
        intro hm_le
        obtain ⟨𝒜m, ℬm, hAm, hBm, hdefm, hEm⟩ := ihm (Nat.le_of_succ_le hm_le)
        by_cases hact : schedK h hh m ≤ step ∧ eQueryDep step ≤ N
        · obtain ⟨hKm, hDepS⟩ := hact
          -- Find the largest `rMax` with `schedK rMax ≤ step`.
          let activeR := (Finset.range (step + 1)).filter fun r => schedK h hh r ≤ step
          have hm_mem : m ∈ activeR := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hKm⟩
          let rMax := activeR.max' ⟨m, hm_mem⟩
          have hrMax_mem : rMax ∈ activeR := Finset.max'_mem activeR ⟨m, hm_mem⟩
          have hrMax_K : schedK h hh rMax ≤ step := (Finset.mem_filter.mp hrMax_mem).2
          have hm_le_rMax : m ≤ rMax := Finset.le_max' activeR m hm_mem
          have hstep_circ : jCirc7 h hh ≤ step := (jCirc7_le_schedK h hh rMax).trans hrMax_K
          have hstep_pos : 1 ≤ step := by have := ten_le_jCirc7 h hh; omega
          have h20step : 20 * step ≤ h step := twenty_mul_le_of_ge_jCirc7 h hh hstep_circ
          -- Bound `deficMA (step + 1) ≤ (step + 1) * 2 ^ (h step / 8)`.
          have hMA_bound : deficMA h hh (step + 1) ≤ (step + 1) * 2 ^ (h step / 8) := by
            unfold deficMA
            calc ∑ r ∈ Finset.range (step + 1),
                    (if schedK h hh r < step + 1 then maDetCost r (schedI h hh r) else 0)
                ≤ ∑ _r ∈ Finset.range (step + 1), 2 ^ (h step / 8) := by
                  refine Finset.sum_le_sum fun r _ => ?_
                  split_ifs with hlt
                  · have hKr_le : schedK h hh r ≤ step := Nat.le_of_lt_succ hlt
                    have hi10 : 10 ≤ schedI h hh r :=
                      le_trans (ten_le_jCirc7 h hh) (schedI_spec h hh r).2.1
                    have hdet := maDetCost_le (r := r) hi10
                    have hexp := (schedI_spec h hh r).2.2.2.2.2.2.1
                    have hmono : h (schedK h hh r) / 8 ≤ h step / 8 :=
                      Nat.div_le_div_right (hh.1 hKr_le)
                    exact hdet.trans (Nat.pow_le_pow_right (by decide) (hexp.trans hmono))
                  · exact Nat.zero_le _
              _ = (step + 1) * 2 ^ (h step / 8) := by
                  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          -- Bound `deficE step + ∑ s < m+1 ≤ 2 ^ (h step / 8)` using `schedI_spec rMax`.
          have hE_bound :
              deficE h hh step +
                ∑ s ∈ Finset.range (m + 1),
                  (if schedK h hh s ≤ step then 2 ^ (eExpBound s * step) else 0) ≤
                2 ^ (h step / 8) := by
            have hall_s : ∀ j ≤ step, ∀ s, schedK h hh s ≤ j → s ≤ rMax := fun j hj s hs => by
              have hs_le : schedK h hh s ≤ step := hs.trans hj
              have hs_lt : s < step + 1 := Nat.lt_succ_of_le ((le_schedK h hh s).trans hs_le)
              exact Finset.le_max' activeR s
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_lt, hs_le⟩)
            have hrow_le : ∀ j ≤ step,
                (∑ s ∈ Finset.range (j + 1),
                  if schedK h hh s ≤ j then 2 ^ (eExpBound s * j) else 0) ≤
                  (rMax + 1) * 2 ^ (ePrefixExp rMax * step) := fun j hj => by
              have h1 : ∀ s ∈ Finset.range (j + 1),
                  (if schedK h hh s ≤ j then 2 ^ (eExpBound s * j) else 0) ≤
                  (if s ≤ rMax then 2 ^ (ePrefixExp rMax * step) else 0) := fun s _ => by
                split_ifs with hs1 hs2
                · exact Nat.pow_le_pow_right (by decide)
                    (Nat.mul_le_mul (eExpBound_le_ePrefixExp hs2) hj)
                · exact (hs2 (hall_s j hj s hs1)).elim
                · exact Nat.zero_le _
                · exact le_rfl
              calc _ ≤ ∑ s ∈ Finset.range (j + 1),
                      if s ≤ rMax then 2 ^ (ePrefixExp rMax * step) else 0 := Finset.sum_le_sum h1
                _ = ((Finset.range (j + 1)).filter fun s => s ≤ rMax).card *
                      2 ^ (ePrefixExp rMax * step) := by
                    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
                _ ≤ (rMax + 1) * 2 ^ (ePrefixExp rMax * step) := by
                    refine Nat.mul_le_mul_right _ ?_
                    have hsub : (Finset.range (j + 1)).filter (fun s => s ≤ rMax) ⊆
                        Finset.range (rMax + 1) := fun s hs =>
                      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hs).2)
                    exact (Finset.card_le_card hsub).trans (by simp)
            have hsum_step : deficE h hh step ≤
              step * ((rMax + 1) * 2 ^ (ePrefixExp rMax * step)) := by
              unfold deficE
              calc _ ≤ ∑ _j ∈ Finset.range step, (rMax + 1) * 2 ^ (ePrefixExp rMax * step) :=
                    Finset.sum_le_sum fun j hj => hrow_le j (Nat.le_of_lt (Finset.mem_range.mp hj))
                _ = step * ((rMax + 1) * 2 ^ (ePrefixExp rMax * step)) := by
                    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
            have hcur_le :
                (∑ s ∈ Finset.range (m + 1),
                  if schedK h hh s ≤ step then 2 ^ (eExpBound s * step) else 0) ≤
                  (rMax + 1) * 2 ^ (ePrefixExp rMax * step) := by
              refine le_trans ?_ (hrow_le step le_rfl)
              exact Finset.sum_le_sum_of_subset (Finset.range_mono hm_le)
            have htot_E :
                deficE h hh step +
                  (∑ s ∈ Finset.range (m + 1),
                    if schedK h hh s ≤ step then 2 ^ (eExpBound s * step) else 0) ≤
                  (step + 1) * (rMax + 1) * 2 ^ (ePrefixExp rMax * step) := by nlinarith
            have h1 : step + 1 ≤ 2 ^ (step + 1) := Nat.lt_two_pow_self.le
            have h2 : rMax + 1 ≤ 2 ^ (rMax + 1) := Nat.lt_two_pow_self.le
            have hspec_rMax := (schedI_spec h hh rMax).2.2.2.2.2.2.2 step hrMax_K
            have hexp : (step + 1) + (rMax + 1) + ePrefixExp rMax * step ≤ h step / 8 := by
              nlinarith
            calc _ ≤ 2 ^ (step + 1) * 2 ^ (rMax + 1) * 2 ^ (ePrefixExp rMax * step) :=
                  htot_E.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2))
              _ = 2 ^ ((step + 1) + (rMax + 1) + ePrefixExp rMax * step) := by
                  rw [← Nat.pow_add, ← Nat.pow_add]
              _ ≤ 2 ^ (h step / 8) := Nat.pow_le_pow_right (by decide) hexp
          -- Verify `shrink_rect_det_E` budget: `D_cur + d_E + 2 ≤ 2 ^ (bitM7 h step)`.
          let Dcur := deficMA h hh (step + 1) + deficE h hh step +
            ∑ s ∈ Finset.range m, if schedK h hh s ≤ step then 2 ^ (eExpBound s * step) else 0
          have hcost_m :
              2 ^ step * (2 * ((enumE m).c * 2 ^ ((enumE m).d * step)) ^ 2) + (2 * 2 ^ step + 2) ≤
                2 ^ (eExpBound m * step) := eStep_cost_le hstep_pos
          have hbudget_E :
              Dcur + 2 ^ step * (2 * ((enumE m).c * 2 ^ ((enumE m).d * step)) ^ 2) + 2 ≤
                2 ^ (bitM7 h step) := by
            have hsum_m1 :
                (∑ s ∈ Finset.range m, if schedK h hh s ≤
                  step then 2 ^ (eExpBound s * step) else 0) +
                  2 ^ (eExpBound m * step) =
                ∑ s ∈ Finset.range (m + 1),
                  if schedK h hh s ≤ step then 2 ^ (eExpBound s * step) else 0 := by
              rw [Finset.sum_range_succ]
              simp only [hKm, ite_true]
            have hle1 : Dcur + 2 ^ step * (2 * ((enumE m).c * 2 ^ ((enumE m).d * step)) ^ 2) + 2 ≤
                (step + 2) * 2 ^ (h step / 8) := by
              have hlin : (step + 1) * 2 ^ (h step / 8) + 2 ^ (h step / 8) =
                  (step + 2) * 2 ^ (h step / 8) := by ring
              dsimp only [Dcur]
              omega
            have hstep2_pow : step + 2 ≤ 2 ^ (step + 2) := Nat.lt_two_pow_self.le
            have hexp_fin : (step + 2) + h step / 8 ≤ bitM7 h step := by
              unfold bitM7
              have : 10 ≤ step := le_trans (ten_le_jCirc7 h hh) hstep_circ
              omega
            calc _ ≤ 2 ^ (step + 2) * 2 ^ (h step / 8) :=
                  hle1.trans (Nat.mul_le_mul_right _ hstep2_pow)
              _ = 2 ^ ((step + 2) + h step / 8) := (Nat.pow_add 2 _ _).symm
              _ ≤ 2 ^ (bitM7 h step) := Nat.pow_le_pow_right (by decide) hexp_fin
          -- Apply `shrink_rect_det_E` via `splitAll7 h idxS`.
          let e := splitAll7 h idxS
          let 𝒜_sp := 𝒜m.map e.toEmbedding
          let ℬ_sp := ℬm.map e.toEmbedding
          have hdef_sp : 2 ^ (2 * 2 ^ idxS.val * 2 ^ (bitM7 h idxS.val)) *
              Fintype.card (∀ j : {j : Fin N // j ≠ idxS}, XorList (n7 j.1.val) (m7 h j.1.val)) *
              Fintype.card (∀ j : {j : Fin N // j ≠ idxS}, XorList (n7 j.1.val) (m7 h j.1.val)) ≤
              2 ^ Dcur * (𝒜_sp.card * ℬ_sp.card) := by
            rw [Finset.card_map, Finset.card_map, ← card_allX7_split h idxS]
            exact hdefm
          obtain ⟨𝒜_sp', ℬ_sp', hAsub, hBsub, hdef', hbad'⟩ :=
            shrink_rect_det_E (T := (enumE m).c * 2 ^ ((enumE m).d * step)) (D := Dcur)
              (enumE m).M (fun p => halfOracle7 h N (e.symm p))
                (fun q => halfOracle7 h N (e.symm q))
              𝒜_sp ℬ_sp hdef_sp hbudget_E
          let 𝒜' := 𝒜_sp'.map e.symm.toEmbedding
          let ℬ' := ℬ_sp'.map e.symm.toEmbedding
          have hA'sub : 𝒜' ⊆ 𝒜m := fun X hX => by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hX
            obtain ⟨X', hX', hpeq⟩ := Finset.mem_map.mp (hAsub hp)
            rw [← hpeq]; simpa [e] using hX'
          have hB'sub : ℬ' ⊆ ℬm := fun Y hY => by
            obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hY
            obtain ⟨Y', hY', hqeq⟩ := Finset.mem_map.mp (hBsub hq)
            rw [← hqeq]; simpa [e] using hY'
          refine ⟨𝒜', ℬ', hA'sub.trans hAm, hB'sub.trans hBm, ?_, ?_⟩
          · dsimp only [𝒜', ℬ']
            rw [Finset.card_map, Finset.card_map]
            rw [← card_allX7_split h idxS] at hdef'
            have hexp_le :
                Dcur + 2 ^ step * (2 * ((enumE m).c * 2 ^ ((enumE m).d * step)) ^ 2) +
                  (2 * 2 ^ step + 2) ≤
                deficMA h hh (step + 1) + deficE h hh step +
                  ∑ s ∈ Finset.range (m + 1),
                    if schedK h hh s ≤ step then 2 ^ (eExpBound s * step) else 0 := by
              rw [Finset.sum_range_succ]
              simp only [hKm, ite_true]
              dsimp only [Dcur]
              omega
            exact hdef'.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp_le))
          · intro X hX Y hY hdep s hs hKs
            rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
            · exact hEm X (hA'sub hX) Y (hB'sub hY) hdep s hlt hKs
            · obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hX
              obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hY
              have hp1 : e.symm p idxS = p.1 := by simp [e, splitAll7]
              have hq1 : e.symm q idxS = q.1 := by simp [e, splitAll7]
              simpa [fullOracle7, hp1, hq1] using hbad' p hp q hq
        · -- Either `¬(schedK m ≤ step)` or `¬(eQueryDep step ≤ N)`: keep `𝒜m, ℬm`.
          have hsum_le :
              (∑ s ∈ Finset.range m, if schedK h hh s ≤ step then 2 ^ (eExpBound s * step) else 0) ≤
              ∑ s ∈ Finset.range (m + 1),
                if schedK h hh s ≤ step then 2 ^ (eExpBound s * step) else 0 := by
            rw [Finset.sum_range_succ]
            exact Nat.le_add_right _ _
          refine ⟨𝒜m, ℬm, hAm, hBm,
            hdefm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))), ?_⟩
          intro X hX Y hY hdep s hs hKs
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
          · exact hEm X hX Y hY hdep s hlt hKs
          · exact (hact ⟨hKs, hdep⟩).elim
    obtain ⟨𝒜₂, ℬ₂, hA₂, hB₂, hdef₂, hE₂⟩ := hPhaseB (step + 1) le_rfl
    have hdefE_succ :
        deficE h hh step +
          (∑ s ∈ Finset.range (step + 1),
            if schedK h hh s ≤ step then 2 ^ (eExpBound s * step) else 0) =
        deficE h hh (step + 1) := by
      unfold deficE
      conv_rhs => rw [Finset.sum_range_succ]
    refine ⟨𝒜₂, ℬ₂, by rw [← hdefE_succ, ← add_assoc]; exact hdef₂, ?_, ?_⟩
    · intro X hX Y hY r hrK hrDep hrRob
      rcases Nat.lt_succ_iff_lt_or_eq.mp hrK with hlt | heq
      · exact hMA₀ X (hA₁ (hA₂ hX)) Y (hB₁ (hB₂ hY)) r hlt hrDep hrRob
      · exact hMA₁ X (hA₂ hX) Y (hB₂ hY) r heq hrDep hrRob
    · intro X hX Y hY j hj hdep s hKs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact hE₀ X (hA₁ (hA₂ hX)) Y (hB₁ (hB₂ hY)) j hlt hdep s hKs
      · have hj_eq : j = idxS := Fin.ext heq
        subst hj_eq
        have hs_lt : s < step + 1 := Nat.lt_succ_of_le ((le_schedK h hh s).trans hKs)
        exact hE₂ X hX Y hY hdep s hs_lt hKs

/-! ### Compactness (`koenig_infinite_branch`) and Oracle `A₃` -/

private def Good3 (N : ℕ) (p : ∀ j : Fin N, StagePair7 h j.val) : Prop :=
  let X : AllX7 h N := fun j => (p j).1
  let Y : AllY7 h N := fun j => (p j).2
  (∀ r : ℕ, schedK h hh r < N → maQueryDep h hh r ≤ N → (enumMAE r).IsRobustAgainst h →
    ¬∃ f : BitString (schedI h hh r) → Bool,
      ∀ x : BitString (schedI h hh r),
        (enumMAE r).DecidesAt (mleOracle (fullOracle7 h N X Y)) (List.ofFn x) (f x)) ∧
  (∀ (j : Fin N), eQueryDep j.val ≤ N → ∀ s : ℕ, schedK h hh s ≤ j.val →
    ¬(xorMissingString (n7 j.val) (m7 h j.val)).rel (X j) (Y j)
      (fun ix : Fin (2 ^ j.val) =>
        decodeBoolOut (runWithCoins (enumE s).M (mleOracle (fullOracle7 h N X Y))
          ((enumE s).c * 2 ^ ((enumE s).d * j.val))
          (List.ofFn ((BitString.equivFin j.val).symm ix)) (fun _ => false))))

private theorem fullOracle7_agree_of_le {N₁ N₂ L : ℕ}
    (p₁ : ∀ j : Fin N₁, StagePair7 h j.val) (p₂ : ∀ j : Fin N₂, StagePair7 h j.val)
    (hL₁ : L ≤ N₁) (hL₂ : L ≤ N₂)
    (hagree : ∀ (j : ℕ) (h1 : j < N₁) (h2 : j < N₂), j < L → p₁ ⟨j, h1⟩ = p₂ ⟨j, h2⟩)
    {w : List Bool} (hw : w.length ≤ L) :
    w ∈ fullOracle7 h N₁ (fun j => (p₁ j).1) (fun j => (p₁ j).2) ↔
      w ∈ fullOracle7 h N₂ (fun j => (p₂ j).1) (fun j => (p₂ j).2) := by
  rw [fullOracle7_eq_fullOracleOf, fullOracle7_eq_fullOracleOf]
  refine fullOracleOf_agree_le (L := L) ?_ ?_ hw
  · intro j hj
    have hjlt : j < L := by dsimp only [halfLen7] at hj; omega
    have h1 : j < N₁ := lt_of_lt_of_le hjlt hL₁
    have h2 : j < N₂ := lt_of_lt_of_le hjlt hL₂
    simp [h1, h2, hagree j h1 h2 hjlt]
  · intro j hj
    have hjlt : j < L := by dsimp only [halfLen7] at hj; omega
    have h1 : j < N₁ := lt_of_lt_of_le hjlt hL₁
    have h2 : j < N₂ := lt_of_lt_of_le hjlt hL₂
    simp [h1, h2, hagree j h1 h2 hjlt]

private theorem good3_down {N : ℕ} (p : ∀ j : Fin (N + 1), StagePair7 h j.val)
    (hp : Good3 h hh (N + 1) p) : Good3 h hh N (fun j => p j.castSucc) := by
  constructor
  · intro r hrK hrDep hrRob hdec
    apply hp.1 r (Nat.lt_succ_of_lt hrK) (le_trans hrDep (Nat.le_succ N)) hrRob
    obtain ⟨f, hf⟩ := hdec
    refine ⟨f, fun x => ?_⟩
    have hfuel : (enumMAE r).c * 2 ^ ((enumMAE r).d * schedI h hh r) ≤ N := by
      unfold maQueryDep at hrDep; omega
    have hagree : ∀ w : List Bool, w.length ≤ (enumMAE r).c * 2 ^ ((enumMAE r).d * schedI h hh r) →
        (w ∈ fullOracle7 h N (fun j => (p j.castSucc).1) (fun j => (p j.castSucc).2) ↔
         w ∈ fullOracle7 h (N + 1) (fun j => (p j).1) (fun j => (p j).2)) := fun w hw =>
      fullOracle7_agree_of_le h (fun j => p j.castSucc) p hfuel (le_trans hfuel (Nat.le_succ N))
        (fun _ _ _ _ => rfl) hw
    have hx := hf x
    rw [MAEMachine.decidesAt_iff] at hx ⊢
    simp only [List.length_ofFn] at hx ⊢
    cases hfx : f x with
    | true =>
      simp only [hfx, ↓reduceIte] at hx ⊢
      refine ⟨?_, ?_⟩
      · obtain ⟨π, hπ⟩ := hx.1
        exact ⟨π, by rwa [← machineProb_mleOracle_congr _ hagree]⟩
      · intro π
        rw [← machineProb_mleOracle_congr _ hagree]
        exact hx.2 π
    | false =>
      simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hx ⊢
      refine ⟨?_, ?_⟩
      · obtain ⟨π, hπ⟩ := hx.1
        exact ⟨π, by rwa [← machineProb_mleOracle_congr _ hagree]⟩
      · intro π
        rw [← machineProb_mleOracle_congr _ hagree]
        exact hx.2 π
  · intro j hdep s hKs
    have hs_le : s ≤ j.val := (le_schedK h hh s).trans hKs
    have hfuel : (enumE s).c * 2 ^ ((enumE s).d * j.val) ≤ N := by
      unfold eQueryDep at hdep
      have hsingle := Finset.single_le_sum (s := Finset.range (j.val + 1))
        (f := fun t => (enumE t).c * 2 ^ ((enumE t).d * j.val)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hs_le))
      omega
    have hagree : ∀ w : List Bool, w.length ≤ (enumE s).c * 2 ^ ((enumE s).d * j.val) →
        (w ∈ fullOracle7 h N (fun k => (p k.castSucc).1) (fun k => (p k.castSucc).2) ↔
         w ∈ fullOracle7 h (N + 1) (fun k => (p k).1) (fun k => (p k).2)) := fun w hw =>
      fullOracle7_agree_of_le h (fun k => p k.castSucc) p hfuel (le_trans hfuel (Nat.le_succ N))
        (fun _ _ _ _ => rfl) hw
    have hbad := hp.2 j.castSucc (le_trans hdep (Nat.le_succ N)) s hKs
    have hcongr :
        (fun ix : Fin (2 ^ j.val) =>
          decodeBoolOut (runWithCoins (enumE s).M
            (mleOracle (fullOracle7 h N (fun k => (p k.castSucc).1) (fun k => (p k.castSucc).2)))
            ((enumE s).c * 2 ^ ((enumE s).d * j.val))
            (List.ofFn ((BitString.equivFin j.val).symm ix)) (fun _ => false))) =
        (fun ix : Fin (2 ^ j.val) =>
          decodeBoolOut (runWithCoins (enumE s).M
            (mleOracle (fullOracle7 h (N + 1) (fun k => (p k).1) (fun k => (p k).2)))
            ((enumE s).c * 2 ^ ((enumE s).d * j.val))
            (List.ofFn ((BitString.equivFin j.val).symm ix)) (fun _ => false))) := by
      funext ix
      rw [runWithCoins_mleOracle_congr _ hagree]
    rw [hcongr]
    exact hbad

private theorem good3_nonempty (N : ℕ) : ∃ p : ∀ j : Fin N, StagePair7 h j.val, Good3 h hh N p := by
  obtain ⟨𝒜, ℬ, hdef, hMA, hE⟩ := exists_shrunk_rect h hh N N le_rfl
  have hpos : 0 < 𝒜.card * ℬ.card := by
    by_contra h0
    have hzero : 𝒜.card * ℬ.card = 0 := by omega
    rw [hzero, mul_zero] at hdef
    have hcard_pos : 0 < Fintype.card (AllX7 h N) * Fintype.card (AllY7 h N) :=
      Nat.mul_pos Fintype.card_pos Fintype.card_pos
    omega
  obtain ⟨X, hX⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_right hpos)
  obtain ⟨Y, hY⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left hpos)
  exact ⟨fun j => (X j, Y j),
    fun r hrK hrDep hrRob => hMA X hX Y hY r hrK hrDep hrRob,
    fun j hdep s hKs => hE X hX Y hY j j.isLt hdep s hKs⟩

private noncomputable def infPairs7 : ∀ j : ℕ, StagePair7 h j :=
  (koenig_infinite_branch (Good3 h hh) (fun _ hp => good3_down h hh _ hp)
    (good3_nonempty h hh)).choose

private theorem infPairs7_good (N : ℕ) : Good3 h hh N (fun j => infPairs7 h hh j.val) :=
  (koenig_infinite_branch (Good3 h hh) (fun _ hp => good3_down h hh _ hp)
    (good3_nonempty h hh)).choose_spec N

private noncomputable def oracleA3 : Language Bool :=
  fullOracleOf (halfLen7 h)
    (fun j => encodeXorHalfBit j (bitM7 h j) (infPairs7 h hh j).1)
    (fun j => encodeXorHalfBit j (bitM7 h j) (infPairs7 h hh j).2)

private theorem oracleA3_agree_prefix {N L : ℕ} (hLN : L ≤ N) {w : List Bool} (hw : w.length ≤ L) :
    w ∈ oracleA3 h hh ↔
      w ∈ fullOracle7 h N (fun j => (infPairs7 h hh j.val).1)
        (fun j => (infPairs7 h hh j.val).2) := by
  rw [oracleA3, fullOracle7_eq_fullOracleOf]
  refine fullOracleOf_agree_le (L := L) ?_ ?_ hw
  · intro j hj
    have hjlt : j < L := by dsimp only [halfLen7] at hj; omega
    simp [lt_of_lt_of_le hjlt hLN]
  · intro j hj
    have hjlt : j < L := by dsimp only [halfLen7] at hj; omega
    simp [lt_of_lt_of_le hjlt hLN]

end WithSuperHalfExp

/-! ### Main Result: Theorem 7 -/

/-- **Theorem 7** (Sections 1.3–1.4): for every super-half-exponential function `h : ℕ → ℕ`,
there exists an oracle `A₃` and its multilinear extension `mleOracle A₃` such that:

1. Every language `L ∈ E^{Ã₃}` has `A₃`-oracle circuits of wire size at most `h n` on all
   sufficiently large input lengths `n` (and wire size `O(h n + 1)` on all input lengths `n`).
2. `Rob_h-MA_E^{Ã₃} ⊆ SIZE^{A₃}[h]` (in fact, no `h`-robust `MA_E ∩ coMA_E` machine decides any
   language relative to `mleOracle A₃`). -/
theorem theorem7_robust_maE_half_exp_barrier {h : ℕ → ℕ} (hh : IsSuperHalfExponential h) :
    ∃ A₃ : Language Bool,
      (∀ L ∈ EWithOracle (mleOracle A₃),
        (∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ C : Circuit oracleSignature n 1,
          oracleCircuitWireSize C ≤ h n ∧
          OracleCircuitSolvesSlice A₃ (PromiseProblem.ofSet (L : Set (List Bool))) n C) ∧
        (∃ K : ℕ, L ∈ OracleSIZE A₃ (fun n => K * (h n + 1)))) ∧
      RobustMAEWithOracle h A₃ ⊆ OracleSIZE A₃ h := by
  classical
  refine ⟨oracleA3 h hh, ?_, ?_⟩
  · -- Part 1: `E^{Ã₃}` admits `h(n)`-size circuits eventually and `O(h(n)+1)` everywhere.
    rintro L ⟨k, Control, hfin, M, c, d, hL⟩
    let _ := Fintype.ofFinite Control
    let eCtrl := Fintype.equivFin Control
    let M' : MultiTapePTM k Bool (Fin (Fintype.card Control)) Unit := relabelPTM M eCtrl
    obtain ⟨s, hs⟩ := enumE_surjective ⟨k, Fintype.card Control, M', c, d⟩
    let N₀ := schedK h hh s
    have hlarge : ∀ n ≥ N₀, ∃ C : Circuit oracleSignature n 1,
        oracleCircuitWireSize C ≤ h n ∧
        OracleCircuitSolvesSlice (oracleA3 h hh)
          (PromiseProblem.ofSet (L : Set (List Bool))) n C := by
      intro n hn
      let N := eQueryDep n
      have hn_lt_N : n < N := by dsimp only [N]; unfold eQueryDep; omega
      have hs_le : s ≤ n := (le_schedK h hh s).trans hn
      have hfuel_le : (enumE s).c * 2 ^ ((enumE s).d * n) ≤ N := by
        dsimp only [N]; unfold eQueryDep
        have hsingle := Finset.single_le_sum (s := Finset.range (n + 1))
          (f := fun t => (enumE t).c * 2 ^ ((enumE t).d * n)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hs_le))
        omega
      have hbad := (infPairs7_good h hh N).2 ⟨n, hn_lt_N⟩ le_rfl s hn
      have hagree : ∀ w : List Bool, w.length ≤ (enumE s).c * 2 ^ ((enumE s).d * n) →
          (w ∈ oracleA3 h hh ↔
           w ∈ fullOracle7 h N (fun j => (infPairs7 h hh j.val).1)
             (fun j => (infPairs7 h hh j.val).2)) := fun w hw =>
        oracleA3_agree_prefix h hh hfuel_le hw
      have htt_eq :
          (fun ix : Fin (2 ^ n) =>
            decodeBoolOut (runWithCoins (enumE s).M
              (mleOracle (fullOracle7 h N (fun j => (infPairs7 h hh j.val).1)
                (fun j => (infPairs7 h hh j.val).2)))
              ((enumE s).c * 2 ^ ((enumE s).d * n))
              (List.ofFn ((BitString.equivFin n).symm ix)) (fun _ => false))) =
          (fun ix : Fin (2 ^ n) =>
            decide (List.ofFn ((BitString.equivFin n).symm ix) ∈ L)) := by
        funext ix
        rw [← runWithCoins_mleOracle_congr _ hagree, hs]
        dsimp only
        rw [runWithCoins_relabel]
        have hlen : (List.ofFn ((BitString.equivFin n).symm ix)).length = n := List.length_ofFn
        have hrun_eq :
            runWithCoins M (mleOracle (oracleA3 h hh))
              (c * 2 ^ (d * (List.ofFn ((BitString.equivFin n).symm ix)).length))
              (List.ofFn ((BitString.equivFin n).symm ix)) (fun _ => false) =
            runWithCoins M (mleOracle (oracleA3 h hh)) (c * 2 ^ (d * n))
              (List.ofFn ((BitString.equivFin n).symm ix)) (fun _ => false) := by
          generalize (List.ofFn ((BitString.equivFin n).symm ix)).length = m at hlen ⊢
          subst hlen
          rfl
        have hx := hL (List.ofFn ((BitString.equivFin n).symm ix))
        rw [hrun_eq] at hx
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        exact hx.symm
      rw [htt_eq] at hbad
      rw [xorMissingString_rel_iff] at hbad
      push Not at hbad
      obtain ⟨a, b, hab⟩ := hbad
      let C := xorNonSolCircuitBit n (bitM7 h n) a b
      refine ⟨C, ?_, ?_⟩
      · dsimp only [C]
        rw [wireSize_xorNonSolCircuitBit]
        exact circ_wire_le_h h hh ((jCirc7_le_schedK h hh s).trans hn)
      · have hslice : (oracleA3 h hh).slice (bitM7 h n + n + 1) =
            encodeXorSliceBit n (bitM7 h n) (infPairs7 h hh n).1 (infPairs7 h hh n).2 :=
          slice_fullOracleOf (halfLen7_strictMono h hh).injective _ _ n
        have heval : ∀ x : BitString n,
            C.eval (oracleInterpretation (oracleA3 h hh)) x 0 = decide (List.ofFn x ∈ L) := by
          intro x
          dsimp only [C]
          rw [eval_xorNonSolCircuitBit n (bitM7 h n) (oracleA3 h hh) _ _ hslice a b x]
          have h1 := (congrFun hab (BitString.equivFin n x)).symm
          simpa [(BitString.equivFin n).symm_apply_apply] using h1
        constructor
        · intro x hx; rw [heval x]; exact decide_eq_true hx
        · intro x hx; rw [heval x]; exact decide_eq_false hx
    -- Combine `hlarge` with universal De Morgan formulas (`Formula.exists_computes`) on `n < N₀`.
    have hsmall : ∀ n < N₀, ∃ C : Circuit oracleSignature n 1,
        OracleCircuitSolvesSlice (oracleA3 h hh)
          (PromiseProblem.ofSet (L : Set (List Bool))) n C := by
      intro n _
      obtain ⟨F, hF⟩ := Formula.exists_computes (fun x : BitString n => decide (List.ofFn x ∈ L))
      refine ⟨F.toCircuit.mapOp toOracle, ?_, ?_⟩
      · intro x hx
        rw [Circuit.eval_mapOp (I := interpretation), Formula.eval_toCircuit, hF x]
        exact decide_eq_true hx
      · intro x hx
        rw [Circuit.eval_mapOp (I := interpretation), Formula.eval_toCircuit, hF x]
        exact decide_eq_false hx
    let Ksmall : ℕ :=
      (Finset.range N₀).sup fun n =>
        if hn : n < N₀ then oracleCircuitWireSize (hsmall n hn).choose else 0
    refine ⟨⟨N₀, hlarge⟩, Ksmall + 1, fun n => ?_⟩
    by_cases hn : n < N₀
    · refine ⟨(hsmall n hn).choose, ?_, (hsmall n hn).choose_spec⟩
      have hle : oracleCircuitWireSize (hsmall n hn).choose ≤ Ksmall := by
        have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr hn
        have hsup := Finset.le_sup (f := fun k =>
          if hk : k < N₀ then oracleCircuitWireSize (hsmall k hk).choose else 0) hmem
        simpa [hn] using hsup
      nlinarith
    · obtain ⟨C, hCsize, hCsol⟩ := hlarge n (not_lt.mp hn)
      exact ⟨C, by nlinarith, hCsol⟩
  · -- Part 2: `Rob_h-MA_E^{Ã₃} = ∅ ⊆ SIZE^{A₃}[h]`.
    rintro L ⟨M, hrob, hdec⟩
    exfalso
    obtain ⟨r, hr⟩ := enumMAE_surjective M
    let N := max (schedK h hh r + 1) (maQueryDep h hh r)
    have hgood :=
      (infPairs7_good h hh N).1 r (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
      (le_max_right _ _) (hr.symm ▸ hrob)
    apply hgood
    refine ⟨fun x => decide (List.ofFn x ∈ L), fun x => ?_⟩
    have hfuel : (enumMAE r).c * 2 ^ ((enumMAE r).d * schedI h hh r) ≤ N := by
      have : maQueryDep h hh r ≤ N := le_max_right _ _
      unfold maQueryDep at this; omega
    have hagree : ∀ w : List Bool, w.length ≤ (enumMAE r).c * 2 ^ ((enumMAE r).d * schedI h hh r) →
        (w ∈ oracleA3 h hh ↔
         w ∈ fullOracle7 h N (fun j => (infPairs7 h hh j.val).1)
           (fun j => (infPairs7 h hh j.val).2)) := fun w hw =>
      oracleA3_agree_prefix h hh hfuel hw
    have hx_orig := hdec (List.ofFn x)
    have hdec_at : (enumMAE r).DecidesAt (mleOracle (oracleA3 h hh)) (List.ofFn x)
        (decide (List.ofFn x ∈ L)) := by
      rw [hr]
      by_cases hmem : List.ofFn x ∈ L
      · simpa [hmem] using hx_orig.1 hmem
      · simpa [hmem] using hx_orig.2 hmem
    rw [MAEMachine.decidesAt_iff] at hdec_at ⊢
    simp only [List.length_ofFn] at hdec_at ⊢
    cases hbit : decide (List.ofFn x ∈ L) with
    | true =>
      simp only [hbit, ↓reduceIte] at hdec_at ⊢
      refine ⟨?_, ?_⟩
      · obtain ⟨π, hπ⟩ := hdec_at.1
        exact ⟨π, by rwa [← machineProb_mleOracle_congr _ hagree]⟩
      · intro π
        rw [← machineProb_mleOracle_congr _ hagree]
        exact hdec_at.2 π
    | false =>
      simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hdec_at ⊢
      refine ⟨?_, ?_⟩
      · obtain ⟨π, hπ⟩ := hdec_at.1
        exact ⟨π, by rwa [← machineProb_mleOracle_congr _ hagree]⟩
      · intro π
        rw [← machineProb_mleOracle_congr _ hagree]
        exact hdec_at.2 π

end Papers.lipics_itcs_2026_37
