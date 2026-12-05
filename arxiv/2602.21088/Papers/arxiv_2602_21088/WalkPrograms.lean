module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Edenhofer, "A Space-space Trade-off
   for Directed st-Connectivity", arXiv:2602.21088, https://arxiv.org/abs/2602.21088. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.STCON
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Reversible Walk-Propagation Programs for Catalytic Directed st-Connectivity

This module formalizes the mathematical core of Sections 2 and 3 of Roman Edenhofer,
*"A Space-space Trade-off for Directed st-Connectivity"* (`arXiv:2602.21088`):

* Directed walk counts `walkCount adj ℓ u v` ($N_\ell(u, v)$), walk concatenation, upper bounds
  $N_\ell(u, v) \le n^\ell$, and equivalence with `Cslib.Complexity.STCON` via adding a self-loop
  at the target vertex `t`.
* Section 2's reversible register programs $P^{(\ell)}(U, V, W_1, \dots, W_r)$ (`progP`) and
  their inverses (`progPInv`), proving Claim 2.1 (`progP_preserves_other_blocks`), Claim 2.2
  (`alpha_add_sub` and `alpha_add_single_sub`), and register-level correctness of Algorithm 1.
* Section 3's residue-partitioned reversible programs $P^{(\ell)}_{i, j}$ (`progPMod`) and their
  inverses (`progPModInv`), proving Claim 3.1 (`progPMod_preserves_other_blocks`), Claim 3.2
  (`alphaMod_add_sub` and `alphaMod_add_single_sub`), and register-level correctness of Algorithm 2.

## Main definitions

* `Papers.arxiv_2602_21088.walkCount`: number of directed walks of length `ℓ` from `u` to `v`.
* `Papers.arxiv_2602_21088.withTargetLoop`: graph obtained by adding a self-loop at target `t`.
* `Papers.arxiv_2602_21088.progP`, `progPInv`, `alpha`, `alg1Run`: Section 2 recursive
  reversible walk-propagation program, its inverse, added value `α_{ℓ, v}(τ)`, and Algorithm 1.
* `Papers.arxiv_2602_21088.progPMod`, `progPModInv`, `alphaMod`, `alg2Run`: Section 3
  residue-partitioned recursive reversible program, inverse, `α^{(i, j)}_{ℓ, v}(τ)`, Algorithm 2.

## Main results

* `Papers.arxiv_2602_21088.walkCount_add`: walk concatenation
  `∑ i, walkCount adj ℓ₁ j i * walkCount adj ℓ₂ i v = walkCount adj (ℓ₁ + ℓ₂) j v`.
* `Papers.arxiv_2602_21088.mem_STCON_iff_walkCount_withTargetLoop_ne_zero`: `STCON` reduces to
  testing whether `walkCount` in the target-self-loop graph is nonzero.
* `Papers.arxiv_2602_21088.progP_preserves_other_blocks`: Claim 2.1.
* `Papers.arxiv_2602_21088.alpha_add_sub`, `alpha_add_single_sub`: Claim 2.2.
* `Papers.arxiv_2602_21088.alg1Run_eq`: register-level correctness and restoration of
  Algorithm 1.
* `Papers.arxiv_2602_21088.progPMod_preserves_other_blocks`: Claim 3.1.
* `Papers.arxiv_2602_21088.alphaMod_add_sub`, `alphaMod_add_single_sub`: Claim 3.2.
* `Papers.arxiv_2602_21088.alg2Run_eq`: register-level correctness and restoration of
  Algorithm 2.
-/

public section

namespace Papers.arxiv_2602_21088

open Finset Cslib.Complexity

/-! ### Directed walk counts -/

section WalkCount

variable {n : ℕ} (adj : Fin n → Fin n → Bool)

/-- Number of directed walks of length `ℓ` from `u` to `v` in the directed graph given by `adj`,
allowing repeated vertices and self-loops (`N_ℓ(u, v)`). -/
def walkCount : ℕ → Fin n → Fin n → ℕ
  | 0, u, v => if u = v then 1 else 0
  | ℓ + 1, u, v => ∑ w : Fin n, (if adj u w then 1 else 0) * walkCount ℓ w v

@[simp]
theorem walkCount_zero (u v : Fin n) :
    walkCount adj 0 u v = if u = v then 1 else 0 := by
  simp [walkCount]

theorem walkCount_succ (ℓ : ℕ) (u v : Fin n) :
    walkCount adj (ℓ + 1) u v =
      ∑ w : Fin n, (if adj u w then 1 else 0) * walkCount adj ℓ w v := by
  rw [walkCount]

@[simp]
theorem walkCount_one (u v : Fin n) :
    walkCount adj 1 u v = if adj u v then 1 else 0 := by
  rw [walkCount_succ]
  simp [walkCount_zero]

/-- Walk concatenation: `∑ i, N_{ℓ₁}(u, i) * N_{ℓ₂}(i, v) = N_{ℓ₁ + ℓ₂}(u, v)`. -/
theorem walkCount_add (ℓ₁ ℓ₂ : ℕ) (u v : Fin n) :
    ∑ i : Fin n, walkCount adj ℓ₁ u i * walkCount adj ℓ₂ i v =
      walkCount adj (ℓ₁ + ℓ₂) u v := by
  induction ℓ₁ generalizing u with
  | zero =>
    simp [walkCount_zero]
  | succ ℓ₁ ih =>
    rw [Nat.succ_add, walkCount_succ]
    simp_rw [walkCount_succ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← ih w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- Upper bound on the number of walks of length `ℓ` from `u` to `v`: at most `n ^ ℓ`. -/
theorem walkCount_le_pow (ℓ : ℕ) (u v : Fin n) :
    walkCount adj ℓ u v ≤ n ^ ℓ := by
  induction ℓ generalizing u with
  | zero =>
    simp only [walkCount_zero, pow_zero]
    split_ifs <;> omega
  | succ ℓ ih =>
    rw [walkCount_succ, pow_succ']
    calc ∑ w : Fin n, (if adj u w then 1 else 0) * walkCount adj ℓ w v
        ≤ ∑ _w : Fin n, n ^ ℓ := Finset.sum_le_sum fun w _ => by
          split_ifs
          · simpa using ih w
          · simp
      _ = n * n ^ ℓ := by simp

/-- Existence of a directed walk of exact length `ℓ` from `u` to `v`. -/
def HasWalk (ℓ : ℕ) (u v : Fin n) : Prop :=
  ∃ f : Fin (ℓ + 1) → Fin n, f 0 = u ∧ f (Fin.last ℓ) = v ∧
    ∀ i : Fin ℓ, adj (f i.castSucc) (f i.succ) = true

private theorem hasWalk_zero_iff (u v : Fin n) :
    HasWalk adj 0 u v ↔ u = v := by
  constructor
  · rintro ⟨f, h0, hl, -⟩
    exact h0.symm.trans hl
  · rintro rfl
    exact ⟨fun _ => u, rfl, rfl, fun i => i.elim0⟩

private theorem hasWalk_succ_iff (ℓ : ℕ) (u v : Fin n) :
    HasWalk adj (ℓ + 1) u v ↔ ∃ w : Fin n, adj u w = true ∧ HasWalk adj ℓ w v := by
  constructor
  · rintro ⟨f, h0, hl, hstep⟩
    refine ⟨f 1, ?_, fun j => f j.succ, rfl, ?_, fun j => ?_⟩
    · have := hstep 0
      simpa [h0] using this
    · simpa [Fin.succ_last] using hl
    · simpa using hstep j.succ
  · rintro ⟨w, huw, f, hf0, hfl, hstep⟩
    refine ⟨Fin.cons u f, rfl, by simpa using hfl, fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · simpa [hf0] using huw
    · intro j
      simpa using hstep j

private theorem hasWalk_snoc {ℓ : ℕ} {u w v : Fin n}
    (h : HasWalk adj ℓ u w) (hwv : adj w v = true) : HasWalk adj (ℓ + 1) u v := by
  obtain ⟨f, h0, hl, hstep⟩ := h
  refine ⟨Fin.snoc f v, ?_, ?_, fun i => ?_⟩
  · simpa [Fin.snoc_castSucc] using h0
  · simp
  · refine Fin.lastCases ?_ ?_ i
    · simpa [Fin.snoc_castSucc, hl] using hwv
    · intro j
      rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact hstep j

/-- Existence of a walk of length `ℓ` from `u` to `v` is equivalent to `0 < walkCount adj ℓ u v`. -/
theorem walkCount_pos_iff_hasWalk (ℓ : ℕ) (u v : Fin n) :
    0 < walkCount adj ℓ u v ↔ HasWalk adj ℓ u v := by
  induction ℓ generalizing u with
  | zero =>
    rw [walkCount_zero, hasWalk_zero_iff]
    split_ifs with h <;> simp [h]
  | succ ℓ ih =>
    rw [walkCount_succ, hasWalk_succ_iff,
      Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    constructor
    · rintro ⟨w, _, hw⟩
      have hadj : adj u w = true := by
        by_contra h
        simp [h] at hw
      have hpos : 0 < walkCount adj ℓ w v := by simpa [hadj] using hw
      exact ⟨w, hadj, (ih w).mp hpos⟩
    · rintro ⟨w, hadj, hw⟩
      exact ⟨w, Finset.mem_univ w, by simpa [hadj] using (ih w).mpr hw⟩

private theorem reflTransGen_iff_exists_hasWalk (u v : Fin n) :
    Relation.ReflTransGen (fun a b => adj a b = true) u v ↔ ∃ ℓ, HasWalk adj ℓ u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, (hasWalk_zero_iff adj u u).mpr rfl⟩
    | tail _ hab ih =>
      obtain ⟨ℓ, hℓ⟩ := ih
      exact ⟨ℓ + 1, hasWalk_snoc adj hℓ hab⟩
  · rintro ⟨ℓ, hℓ⟩
    induction ℓ generalizing u with
    | zero =>
      rw [hasWalk_zero_iff] at hℓ
      subst hℓ
      exact .refl
    | succ ℓ ih =>
      rw [hasWalk_succ_iff] at hℓ
      obtain ⟨w, huw, hwv⟩ := hℓ
      exact (ih w hwv).head huw

/-- Adding a self-loop at `t` to an adjacency matrix. -/
def withTargetLoop (t : Fin n) : Fin n → Fin n → Bool :=
  fun u v => adj u v || (decide (u = t) && decide (v = t))

theorem withTargetLoop_apply (t u v : Fin n) :
    withTargetLoop adj t u v = (adj u v || (decide (u = t) && decide (v = t))) := by
  rfl

@[simp]
theorem withTargetLoop_self (t : Fin n) : withTargetLoop adj t t t = true := by
  simp [withTargetLoop]

theorem withTargetLoop_of_adj {t u v : Fin n} (h : adj u v = true) :
    withTargetLoop adj t u v = true := by
  simp [withTargetLoop, h]

/-- Any path in `withTargetLoop adj t` to `t` already yields a path in `adj` to `t`. -/
theorem reflTransGen_of_withTargetLoop {t u : Fin n}
    (h : Relation.ReflTransGen (fun a b => withTargetLoop adj t a b = true) u t) :
    Relation.ReflTransGen (fun a b => adj a b = true) u t := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab _ ih =>
    simp only [withTargetLoop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab
    rcases hab with hab | ⟨rfl, rfl⟩
    · exact ih.head hab
    · exact .refl

/-- Any path in `adj` from `u` to `v` has a simple walk of length `≤ n - 1`. -/
theorem exists_hasWalk_le_of_reflTransGen {u v : Fin n}
    (h : Relation.ReflTransGen (fun a b => adj a b = true) u v) :
    ∃ d ≤ n - 1, HasWalk adj d u v := by
  classical
  have hex : ∃ d, HasWalk adj d u v := (reflTransGen_iff_exists_hasWalk adj u v).mp h
  let d := Nat.find hex
  have hd : HasWalk adj d u v := Nat.find_spec hex
  refine ⟨d, ?_, hd⟩
  by_contra hgt
  have hn : n ≤ d := by
    have hpos : 0 < n := Fin.pos u
    omega
  obtain ⟨f, hf0, hfl, hfstep⟩ := hd
  have hlt_card : Fintype.card (Fin n) < Fintype.card (Fin (d + 1)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt_card
  have shortcut : ∀ a b : Fin (d + 1), a < b → f a = f b →
      ∃ d' < d, HasWalk adj d' u v := by
    intro a b hab hfab
    have ha_le : a.val < b.val := hab
    have hb_le : b.val ≤ d := Nat.le_of_lt_succ b.isLt
    let d' := a.val + (d - b.val)
    have hd'_lt : d' < d := by dsimp [d']; omega
    refine ⟨d', hd'_lt, fun idx : Fin (d' + 1) =>
        if hidx : idx.val ≤ a.val then f ⟨idx.val, by omega⟩
        else f ⟨b.val + (idx.val - a.val), by omega⟩, ?_, ?_, ?_⟩
    · simp [hf0]
    · dsimp only
      split_ifs with hlast
      · have hbe : b.val = d := by simp only [Fin.val_last, d'] at hlast; omega
        have hae : a.val = d' := by simp only [Fin.val_last] at hlast; omega
        have hfeq : (⟨(Fin.last d').val, by omega⟩ : Fin (d + 1)) = a := Fin.ext (by simp [hae])
        rw [hfeq, hfab]
        have hbeq : b = Fin.last d := Fin.ext hbe
        rw [hbeq, hfl]
      · have hfeq : (⟨b.val + ((Fin.last d').val - a.val), by omega⟩ : Fin (d + 1)) =
            Fin.last d := by
          apply Fin.ext; simp only [Fin.val_last, d']; omega
        rw [hfeq, hfl]
    · intro idx
      dsimp only
      by_cases h1 : idx.val + 1 ≤ a.val
      · have h0 : idx.val ≤ a.val := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
        exact hfstep ⟨idx.val, by omega⟩
      · by_cases h0 : idx.val ≤ a.val
        · have heq : idx.val = a.val := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
          have hfa : (⟨idx.val, by omega⟩ : Fin (d + 1)) = a := Fin.ext heq
          rw [hfa, hfab]
          have hstep := hfstep ⟨b.val, by omega⟩
          have hleft : (⟨b.val, by omega⟩ : Fin d).castSucc = b := Fin.ext rfl
          have hright : (⟨b.val, by omega⟩ : Fin d).succ =
              ⟨b.val + (idx.val + 1 - a.val), by omega⟩ := Fin.ext (by simp [heq])
          rwa [hleft, hright] at hstep
        · simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
          have hstep := hfstep ⟨b.val + (idx.val - a.val), by omega⟩
          have hleft : (⟨b.val + (idx.val - a.val), by omega⟩ : Fin d).castSucc =
              ⟨b.val + (idx.val - a.val), by omega⟩ := Fin.ext rfl
          have hright : (⟨b.val + (idx.val - a.val), by omega⟩ : Fin d).succ =
              ⟨b.val + (idx.val + 1 - a.val), by omega⟩ := Fin.ext (by simp; omega)
          rwa [hleft, hright] at hstep
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · obtain ⟨d', hd'lt, hd'w⟩ := shortcut i j hlt hfij
    exact Nat.find_min hex hd'lt hd'w
  · obtain ⟨d', hd'lt, hd'w⟩ := shortcut j i hgt hfij.symm
    exact Nat.find_min hex hd'lt hd'w

/-- Padding a walk to `t` with the self-loop at `t` reaches any target length `ℓ ≥ d`. -/
theorem hasWalk_withTargetLoop_of_le {t u : Fin n} {d ℓ : ℕ} (hdℓ : d ≤ ℓ)
    (h : HasWalk (withTargetLoop adj t) d u t) :
    HasWalk (withTargetLoop adj t) ℓ u t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hdℓ
  clear hdℓ
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [← Nat.add_assoc]
    exact hasWalk_snoc (withTargetLoop adj t) ih (withTargetLoop_self adj t)

/-- `STCON` membership is equivalent to having a nonzero number of length-`ℓ` walks from `s` to
`t` in the graph with a self-loop added at `t`, for any `ℓ ≥ I.n - 1` (in particular `ℓ = I.n - 1`
for `I.n ≥ 2`, or `ℓ = I.n` for all `I`). -/
theorem mem_STCON_iff_walkCount_withTargetLoop_ne_zero (I : STCONInstance) {ℓ : ℕ}
    (hℓ : I.n - 1 ≤ ℓ) :
    I ∈ STCON ↔ walkCount (withTargetLoop I.adj I.t) ℓ I.s I.t ≠ 0 := by
  rw [mem_STCON, ← Nat.pos_iff_ne_zero, walkCount_pos_iff_hasWalk]
  constructor
  · intro h
    obtain ⟨d, hd, hw⟩ := exists_hasWalk_le_of_reflTransGen I.adj h
    have hw' : HasWalk (withTargetLoop I.adj I.t) d I.s I.t := by
      obtain ⟨f, hf0, hfl, hstep⟩ := hw
      exact ⟨f, hf0, hfl, fun i => withTargetLoop_of_adj I.adj (hstep i)⟩
    exact hasWalk_withTargetLoop_of_le I.adj (hd.trans hℓ) hw'
  · intro hw
    exact reflTransGen_of_withTargetLoop I.adj
      ((reflTransGen_iff_exists_hasWalk (withTargetLoop I.adj I.t) I.s I.t).mpr ⟨ℓ, hw⟩)

end WalkCount

/-! ### Ceiling / floor halving arithmetic for Savitch recursion -/

/-- Ceiling of `ℓ / 2`, matching `⌈ℓ / 2⌉` in the paper. -/
@[expose] def ceilHalf (ℓ : ℕ) : ℕ := (ℓ + 1) / 2

theorem ceilHalf_eq_div (ℓ : ℕ) : ceilHalf ℓ = (ℓ + 1) / 2 := rfl

/-- Floor of `ℓ / 2`, matching `⌊ℓ / 2⌋` in the paper. -/
@[expose] def floorHalf (ℓ : ℕ) : ℕ := ℓ / 2

theorem floorHalf_eq_div (ℓ : ℕ) : floorHalf ℓ = ℓ / 2 := rfl

theorem ceilHalf_add_floorHalf (ℓ : ℕ) : ceilHalf ℓ + floorHalf ℓ = ℓ := by
  unfold ceilHalf floorHalf; omega

theorem ceilHalf_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 1 ≤ ceilHalf ℓ := by
  unfold ceilHalf; omega

theorem floorHalf_pos {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 1 ≤ floorHalf ℓ := by
  unfold floorHalf; omega

theorem ceilHalf_lt {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : ceilHalf ℓ < ℓ := by
  unfold ceilHalf; omega

theorem floorHalf_lt {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : floorHalf ℓ < ℓ := by
  unfold floorHalf; omega

theorem clog_ceilHalf_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Nat.clog 2 (ceilHalf ℓ) ≤ Nat.clog 2 ℓ - 1 := by
  have hpos : 1 ≤ Nat.clog 2 ℓ := by
    have : 0 < Nat.clog 2 ℓ := Nat.clog_pos (by norm_num) (by omega)
    omega
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  have hle : ℓ ≤ 2 ^ Nat.clog 2 ℓ := Nat.le_pow_clog (by norm_num) ℓ
  have hpow : 2 ^ Nat.clog 2 ℓ = 2 * 2 ^ (Nat.clog 2 ℓ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  unfold ceilHalf
  omega

theorem clog_floorHalf_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Nat.clog 2 (floorHalf ℓ) ≤ Nat.clog 2 ℓ - 1 :=
  (Nat.clog_mono_right 2 (by unfold floorHalf ceilHalf; omega)).trans (clog_ceilHalf_le hℓ)

/-! ### Distinctness predicate for register blocks -/

/-- Distinctness predicate for the blocks `U, V, W_1, ..., W_r` passed to a recursive program. -/
def DistinctBlocks {m r : ℕ} (uIdx vIdx : Fin m) (ws : Fin r → Fin m) : Prop :=
  uIdx ≠ vIdx ∧ (∀ i, ws i ≠ uIdx) ∧ (∀ i, ws i ≠ vIdx) ∧ Function.Injective ws

theorem distinctBlocks_mk {m r : ℕ} {uIdx vIdx : Fin m} {ws : Fin r → Fin m}
    (huv : uIdx ≠ vIdx) (hu : ∀ i, ws i ≠ uIdx) (hv : ∀ i, ws i ≠ vIdx)
    (hinj : Function.Injective ws) : DistinctBlocks uIdx vIdx ws :=
  ⟨huv, hu, hv, hinj⟩

theorem distinctBlocks_first {m r : ℕ} {uIdx vIdx : Fin m} {ws : Fin r → Fin m}
    (h : DistinctBlocks uIdx vIdx ws) (hr : 0 < r) :
    DistinctBlocks uIdx (ws ⟨r - 1, by omega⟩) (fun j : Fin (r - 1) => ws ⟨j.val, by omega⟩) := by
  refine ⟨(h.2.1 _).symm, fun j => h.2.1 _, fun j heq => ?_, fun j₁ j₂ heq => ?_⟩
  · have := h.2.2.2 heq
    have : j.val = r - 1 := congrArg Fin.val this
    omega
  · have hinj : (⟨j₁.val, by omega⟩ : Fin r) = ⟨j₂.val, by omega⟩ := h.2.2.2 heq
    have hval : j₁.val = j₂.val := congrArg (Fin.val (n := r)) hinj
    exact Fin.ext hval

theorem distinctBlocks_second {m r : ℕ} {uIdx vIdx : Fin m} {ws : Fin r → Fin m}
    (h : DistinctBlocks uIdx vIdx ws) (hr : 0 < r) :
    DistinctBlocks (ws ⟨r - 1, by omega⟩) vIdx (fun j : Fin (r - 1) => ws ⟨j.val, by omega⟩) := by
  refine ⟨h.2.2.1 _, fun j heq => ?_, fun j => h.2.2.1 _, fun j₁ j₂ heq => ?_⟩
  · have := h.2.2.2 heq
    have : j.val = r - 1 := congrArg Fin.val this
    omega
  · have hinj : (⟨j₁.val, by omega⟩ : Fin r) = ⟨j₂.val, by omega⟩ := h.2.2.2 heq
    have hval : j₁.val = j₂.val := congrArg (Fin.val (n := r)) hinj
    exact Fin.ext hval

/-! ### Section 2: Catalytic Variant of Savitch's Algorithm (`P^{(ℓ)}`) -/

section Section2

variable {n q : ℕ} (adj : Fin n → Fin n → Bool)

/-- A register block configuration for `m` blocks, each storing a vector in `(ZMod q)^n`. -/
abbrev BlockState (m n q : ℕ) : Type := Fin m → Fin n → ZMod q

/-- Base update `P^{(1)}(U, V)` (or its inverse when `sign = -1`): for every directed edge
`(u, v) ∈ E`, updates `V[v] ← V[v] + sign * U[u] (mod q)`. -/
def baseUpdate (sign : ZMod q) {m : ℕ} (uIdx vIdx : Fin m) (st : BlockState m n q) :
    BlockState m n q :=
  Function.update st vIdx fun v =>
    st vIdx v + sign * ∑ u : Fin n, if adj u v then st uIdx u else 0

/-- Reversible walk-propagation program `P^{(ℓ)}(U, V, W_1, ..., W_r)` (when `sign = 1`) and its
inverse `(P^{(ℓ)})^{-1}` (when `sign = -1`). -/
def progPSigned (sign : ZMod q) {m : ℕ} :
    (ℓ : ℕ) → Fin m → Fin m → (r : ℕ) → (Fin r → Fin m) → BlockState m n q → BlockState m n q
  | 0, _, _, _, _, st => st
  | 1, uIdx, vIdx, _, _, st => baseUpdate adj sign uIdx vIdx st
  | ℓ + 2, uIdx, vIdx, r, ws, st =>
    if hr : 0 < r then
      let wTop : Fin m := ws ⟨r - 1, by omega⟩
      let ws' : Fin (r - 1) → Fin m := fun j => ws ⟨j.val, by omega⟩
      let st₁ := progPSigned 1 (ceilHalf (ℓ + 2)) uIdx wTop (r - 1) ws' st
      let st₂ := progPSigned sign (floorHalf (ℓ + 2)) wTop vIdx (r - 1) ws' st₁
      progPSigned (-1) (ceilHalf (ℓ + 2)) uIdx wTop (r - 1) ws' st₂
    else
      st
termination_by ℓ => ℓ
decreasing_by
  · exact ceilHalf_lt (by omega)
  · exact floorHalf_lt (by omega)
  · exact ceilHalf_lt (by omega)

/-- Forward program `P^{(ℓ)}(U, V, W_1, ..., W_r)`. -/
abbrev progP {m : ℕ} (ℓ : ℕ) (uIdx vIdx : Fin m) (r : ℕ) (ws : Fin r → Fin m) :
    BlockState m n q → BlockState m n q :=
  progPSigned adj 1 ℓ uIdx vIdx r ws

/-- Inverse program `(P^{(ℓ)})^{-1}(U, V, W_1, ..., W_r)`. -/
abbrev progPInv {m : ℕ} (ℓ : ℕ) (uIdx vIdx : Fin m) (r : ℕ) (ws : Fin r → Fin m) :
    BlockState m n q → BlockState m n q :=
  progPSigned adj (-1) ℓ uIdx vIdx r ws

/-- Net vector `α_{ℓ, ·}(τ)` added to block `V` by executing `P^{(ℓ)}(U, V, W_1, ..., W_r)` when
`U` holds `τ` and scratch blocks `W_1, ..., W_r` hold `wsVals`. -/
def alpha : (ℓ : ℕ) → (r : ℕ) → (Fin n → ZMod q) → (Fin r → Fin n → ZMod q) → Fin n → ZMod q
  | 0, _, _, _ => 0
  | 1, _, τ, _ => fun v => ∑ u : Fin n, if adj u v then τ u else 0
  | ℓ + 2, r, τ, wsVals =>
    if hr : 0 < r then
      let σ : Fin n → ZMod q := wsVals ⟨r - 1, by omega⟩
      let ws' : Fin (r - 1) → Fin n → ZMod q := fun j => wsVals ⟨j.val, by omega⟩
      alpha (floorHalf (ℓ + 2)) (r - 1) (σ + alpha (ceilHalf (ℓ + 2)) (r - 1) τ ws') ws'
    else
      0
termination_by ℓ => ℓ
decreasing_by
  · exact ceilHalf_lt (by omega)
  · exact floorHalf_lt (by omega)

/-- Exact characterization of `progPSigned`: for distinct blocks and `Nat.clog 2 ℓ ≤ r`,
`progPSigned adj sign ℓ uIdx vIdx r ws st` modifies only block `vIdx`, adding
`sign • alpha adj ℓ r (st uIdx) (fun j => st (ws j))`. -/
theorem progPSigned_eq_update {m : ℕ} (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (sign : ZMod q)
    (uIdx vIdx : Fin m) (r : ℕ) (hr : Nat.clog 2 ℓ ≤ r) (ws : Fin r → Fin m)
    (hdist : DistinctBlocks uIdx vIdx ws) (st : BlockState m n q) :
    progPSigned adj sign ℓ uIdx vIdx r ws st =
      Function.update st vIdx
        (st vIdx + sign • alpha adj ℓ r (st uIdx) (fun j => st (ws j))) := by
  induction ℓ using Nat.strongRecOn generalizing sign uIdx vIdx r st with
  | ind ℓ ih =>
    match ℓ with
    | 0 => omega
    | 1 =>
      funext idx v
      simp only [progPSigned, baseUpdate, alpha]
      by_cases h : idx = vIdx
      · subst h; simp
      · simp [Function.update_of_ne h]
    | ℓ' + 2 =>
      have hclog_pos : 0 < Nat.clog 2 (ℓ' + 2) := Nat.clog_pos (by norm_num) (by omega)
      have hrpos : 0 < r := lt_of_lt_of_le hclog_pos hr
      let wTop : Fin m := ws ⟨r - 1, by omega⟩
      let ws' : Fin (r - 1) → Fin m := fun j => ws ⟨j.val, by omega⟩
      have hdist1 := distinctBlocks_first hdist hrpos
      have hdist2 := distinctBlocks_second hdist hrpos
      have hr1 : Nat.clog 2 (ceilHalf (ℓ' + 2)) ≤ r - 1 :=
        (clog_ceilHalf_le (by omega)).trans (Nat.sub_le_sub_right hr 1)
      have hr2 : Nat.clog 2 (floorHalf (ℓ' + 2)) ≤ r - 1 :=
        (clog_floorHalf_le (by omega)).trans (Nat.sub_le_sub_right hr 1)
      have hwTop_ne_u : wTop ≠ uIdx := hdist.2.1 _
      have hwTop_ne_v : wTop ≠ vIdx := hdist.2.2.1 _
      have hws'_ne_wTop : ∀ j : Fin (r - 1), ws' j ≠ wTop := fun j heq => by
        have := hdist.2.2.2 heq
        have : j.val = r - 1 := congrArg Fin.val this
        omega
      have hws'_ne_v : ∀ j : Fin (r - 1), ws' j ≠ vIdx := fun j => hdist.2.2.1 _
      rw [progPSigned]
      simp only [hrpos, ↓reduceDIte]
      have h1 := ih (ceilHalf (ℓ' + 2)) (ceilHalf_lt (by omega)) (ceilHalf_pos (by omega))
        1 uIdx wTop (r - 1) hr1 ws' hdist1 st
      rw [h1]
      set δ₁ := alpha adj (ceilHalf (ℓ' + 2)) (r - 1) (st uIdx) (fun j => st (ws' j))
      set st₁ := Function.update st wTop (st wTop + (1 : ZMod q) • δ₁)
      have h2 := ih (floorHalf (ℓ' + 2)) (floorHalf_lt (by omega)) (floorHalf_pos (by omega))
        sign wTop vIdx (r - 1) hr2 ws' hdist2 st₁
      rw [h2]
      have hst₁_wTop : st₁ wTop = st wTop + δ₁ := by
        funext v; simp [st₁]
      have hst₁_ws' : (fun j => st₁ (ws' j)) = (fun j => st (ws' j)) := by
        funext j; simp [st₁, Function.update_of_ne (hws'_ne_wTop j)]
      have hst₁_v : st₁ vIdx = st vIdx := by
        simp [st₁, Function.update_of_ne hwTop_ne_v.symm]
      set δ₂ := alpha adj (floorHalf (ℓ' + 2)) (r - 1) (st wTop + δ₁) (fun j => st (ws' j))
      have hδ₂_eq : alpha adj (floorHalf (ℓ' + 2)) (r - 1) (st₁ wTop) (fun j => st₁ (ws' j)) =
          δ₂ := by rw [hst₁_wTop, hst₁_ws']
      rw [hδ₂_eq, hst₁_v]
      set st₂ := Function.update st₁ vIdx (st vIdx + sign • δ₂)
      have h3 := ih (ceilHalf (ℓ' + 2)) (ceilHalf_lt (by omega)) (ceilHalf_pos (by omega))
        (-1) uIdx wTop (r - 1) hr1 ws' hdist1 st₂
      rw [h3]
      have hst₂_u : st₂ uIdx = st uIdx := by
        simp [st₂, st₁, Function.update_of_ne hdist.1, Function.update_of_ne hwTop_ne_u.symm]
      have hst₂_ws' : (fun j => st₂ (ws' j)) = (fun j => st (ws' j)) := by
        funext j
        simp [st₂, st₁, Function.update_of_ne (hws'_ne_v j), Function.update_of_ne (hws'_ne_wTop j)]
      have hst₂_wTop : st₂ wTop = st wTop + δ₁ := by
        simp [st₂, Function.update_of_ne hwTop_ne_v, hst₁_wTop]
      rw [hst₂_u, hst₂_ws', hst₂_wTop]
      have halpha : alpha adj (ℓ' + 2) r (st uIdx) (fun j => st (ws j)) = δ₂ := by
        rw [alpha]; simp only [hrpos, ↓reduceDIte]; rfl
      rw [halpha]
      funext idx v
      by_cases hv : idx = vIdx
      · subst hv
        simp [st₂, Function.update_of_ne hwTop_ne_v.symm]
      · by_cases hw : idx = wTop
        · subst hw
          simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Function.update_of_ne hv]
          ring
        · simp [st₂, st₁, Function.update_of_ne hw, Function.update_of_ne hv]

/-- **Claim 2.1 (`clm:only-V-changes`)**: for every `ℓ ≥ 1`, executing
`P^{(ℓ)}(U, V, W_1, ..., W_r)` leaves all registers unchanged except those in block `V`. -/
theorem progP_preserves_other_blocks {m : ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {uIdx vIdx : Fin m} {r : ℕ} (hr : Nat.clog 2 ℓ ≤ r) {ws : Fin r → Fin m}
    (hdist : DistinctBlocks uIdx vIdx ws) (st : BlockState m n q)
    {idx : Fin m} (hidx : idx ≠ vIdx) :
    progP adj ℓ uIdx vIdx r ws st idx = st idx := by
  rw [progP, progPSigned_eq_update adj ℓ hℓ 1 uIdx vIdx r hr ws hdist st,
    Function.update_of_ne hidx]

/-- Exact reversibility: `(P^{(ℓ)})^{-1} ∘ P^{(ℓ)} = id`. -/
theorem progPInv_progP {m : ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {uIdx vIdx : Fin m} {r : ℕ} (hr : Nat.clog 2 ℓ ≤ r) {ws : Fin r → Fin m}
    (hdist : DistinctBlocks uIdx vIdx ws) (st : BlockState m n q) :
    progPInv adj ℓ uIdx vIdx r ws (progP adj ℓ uIdx vIdx r ws st) = st := by
  rw [progP, progPInv, progPSigned_eq_update adj ℓ hℓ 1 uIdx vIdx r hr ws hdist st]
  set st₁ := Function.update st vIdx
    (st vIdx + (1 : ZMod q) • alpha adj ℓ r (st uIdx) (fun j => st (ws j)))
  rw [progPSigned_eq_update adj ℓ hℓ (-1) uIdx vIdx r hr ws hdist st₁]
  have hu : st₁ uIdx = st uIdx := Function.update_of_ne hdist.1 _ _
  have hws : (fun j => st₁ (ws j)) = (fun j => st (ws j)) := by
    funext j; exact Function.update_of_ne (hdist.2.2.1 j) _ _
  rw [hu, hws]
  funext idx v
  by_cases h : idx = vIdx
  · subst h
    simp only [st₁, Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    ring
  · simp [st₁, Function.update_of_ne h]

/-- Exact reversibility: `P^{(ℓ)} ∘ (P^{(ℓ)})^{-1} = id`. -/
theorem progP_progPInv {m : ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {uIdx vIdx : Fin m} {r : ℕ} (hr : Nat.clog 2 ℓ ≤ r) {ws : Fin r → Fin m}
    (hdist : DistinctBlocks uIdx vIdx ws) (st : BlockState m n q) :
    progP adj ℓ uIdx vIdx r ws (progPInv adj ℓ uIdx vIdx r ws st) = st := by
  rw [progP, progPInv, progPSigned_eq_update adj ℓ hℓ (-1) uIdx vIdx r hr ws hdist st]
  set st₁ := Function.update st vIdx
    (st vIdx + (-1 : ZMod q) • alpha adj ℓ r (st uIdx) (fun j => st (ws j)))
  rw [progPSigned_eq_update adj ℓ hℓ 1 uIdx vIdx r hr ws hdist st₁]
  have hu : st₁ uIdx = st uIdx := Function.update_of_ne hdist.1 _ _
  have hws : (fun j => st₁ (ws j)) = (fun j => st (ws j)) := by
    funext j; exact Function.update_of_ne (hdist.2.2.1 j) _ _
  rw [hu, hws]
  funext idx v
  by_cases h : idx = vIdx
  · subst h
    simp only [st₁, Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    ring
  · simp [st₁, Function.update_of_ne h]

/-- **Claim 2.2 (`claim: alpha-diff is number of walks`)**: for every `ℓ ≥ 1`,
`τ, b : Fin n → ZMod q`, fixed scratch blocks `wsVals`, and `v : Fin n`,
`α_{ℓ, v}(τ + b) - α_{ℓ, v}(τ) = ∑ i, b i * N_ℓ(i, v)` in `ZMod q`. -/
theorem alpha_add_sub (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {r : ℕ} (hr : Nat.clog 2 ℓ ≤ r)
    (τ b : Fin n → ZMod q) (wsVals : Fin r → Fin n → ZMod q) (v : Fin n) :
    alpha adj ℓ r (τ + b) wsVals v - alpha adj ℓ r τ wsVals v =
      ∑ i : Fin n, b i * (walkCount adj ℓ i v : ZMod q) := by
  induction ℓ using Nat.strongRecOn generalizing r τ b v with
  | ind ℓ ih =>
    match ℓ with
    | 0 => omega
    | 1 =>
      simp only [alpha, Pi.add_apply, walkCount_one]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : adj i v = true <;> simp [h]
    | ℓ' + 2 =>
      have hclog_pos : 0 < Nat.clog 2 (ℓ' + 2) := Nat.clog_pos (by norm_num) (by omega)
      have hrpos : 0 < r := lt_of_lt_of_le hclog_pos hr
      have hr1 : Nat.clog 2 (ceilHalf (ℓ' + 2)) ≤ r - 1 :=
        (clog_ceilHalf_le (by omega)).trans (Nat.sub_le_sub_right hr 1)
      have hr2 : Nat.clog 2 (floorHalf (ℓ' + 2)) ≤ r - 1 :=
        (clog_floorHalf_le (by omega)).trans (Nat.sub_le_sub_right hr 1)
      rw [alpha, alpha]
      simp only [hrpos, ↓reduceDIte]
      set σ : Fin n → ZMod q := wsVals ⟨r - 1, by omega⟩
      set ws' : Fin (r - 1) → Fin n → ZMod q := fun j => wsVals ⟨j.val, by omega⟩
      set a₁ := alpha adj (ceilHalf (ℓ' + 2)) (r - 1) τ ws'
      set a₂ := alpha adj (ceilHalf (ℓ' + 2)) (r - 1) (τ + b) ws'
      have hsplit : σ + a₂ = (σ + a₁) + (a₂ - a₁) := by
        funext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
      rw [hsplit]
      rw [ih (floorHalf (ℓ' + 2)) (floorHalf_lt (by omega)) (floorHalf_pos (by omega))
        hr2 (σ + a₁) (a₂ - a₁) ws' v]
      have hdiff : ∀ i : Fin n, (a₂ - a₁) i =
          ∑ j : Fin n, b j * (walkCount adj (ceilHalf (ℓ' + 2)) j i : ZMod q) := fun i =>
        ih (ceilHalf (ℓ' + 2)) (ceilHalf_lt (by omega)) (ceilHalf_pos (by omega)) hr1 τ b ws' i
      simp_rw [hdiff, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hconcat := walkCount_add adj (ceilHalf (ℓ' + 2)) (floorHalf (ℓ' + 2)) j v
      rw [ceilHalf_add_floorHalf] at hconcat
      rw [← hconcat, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_mul, mul_assoc]

/-- Unit-vector specialization of Claim 2.2: when `b = Pi.single s 1`,
`α_{ℓ, t}(τ + b) - α_{ℓ, t}(τ) = N_ℓ(s, t)` in `ZMod q`. -/
theorem alpha_add_single_sub (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {r : ℕ} (hr : Nat.clog 2 ℓ ≤ r)
    (τ : Fin n → ZMod q) (wsVals : Fin r → Fin n → ZMod q) (s t : Fin n) :
    alpha adj ℓ r (τ + Pi.single s 1) wsVals t - alpha adj ℓ r τ wsVals t =
      (walkCount adj ℓ s t : ZMod q) := by
  rw [alpha_add_sub adj ℓ hℓ hr τ (Pi.single s 1) wsVals t]
  rw [Finset.sum_eq_single s]
  · simp
  · intro i _ his
    simp [Pi.single_eq_of_ne his]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- Register-level execution of Algorithm 1 (Catalytic Savitch): runs `P^{(ℓ)}` twice
(`c = 0` and `c = 1`), uncomputing after each run, returning `(α_1 - α_0, finalState)`. -/
def alg1Run {m : ℕ} (ℓ : ℕ) (uIdx vIdx : Fin m) (r : ℕ) (ws : Fin r → Fin m)
    (s t : Fin n) (st : BlockState m n q) : ZMod q × BlockState m n q :=
  let st1 := progP adj ℓ uIdx vIdx r ws st
  let α₀ := st1 vIdx t
  let st2 := progPInv adj ℓ uIdx vIdx r ws st1
  let st3 := Function.update st2 uIdx (st2 uIdx + Pi.single s 1)
  let st4 := progP adj ℓ uIdx vIdx r ws st3
  let α₁ := st4 vIdx t
  let st5 := progPInv adj ℓ uIdx vIdx r ws st4
  let st6 := Function.update st5 uIdx (st5 uIdx - Pi.single s 1)
  (α₁ - α₀, st6)

/-- Correctness and exact catalyst restoration of Algorithm 1 at the register-program level. -/
theorem alg1Run_eq {m : ℕ} (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (uIdx vIdx : Fin m)
    (r : ℕ) (hr : Nat.clog 2 ℓ ≤ r) (ws : Fin r → Fin m)
    (hdist : DistinctBlocks uIdx vIdx ws) (s t : Fin n) (st : BlockState m n q) :
    alg1Run adj ℓ uIdx vIdx r ws s t st = ((walkCount adj ℓ s t : ZMod q), st) := by
  unfold alg1Run
  dsimp only
  have hst2 : progPInv adj ℓ uIdx vIdx r ws (progP adj ℓ uIdx vIdx r ws st) = st :=
    progPInv_progP adj hℓ hr hdist st
  have hα₀ : progP adj ℓ uIdx vIdx r ws st vIdx t =
      st vIdx t + alpha adj ℓ r (st uIdx) (fun j => st (ws j)) t := by
    rw [progP, progPSigned_eq_update adj ℓ hℓ 1 uIdx vIdx r hr ws hdist st]
    simp
  rw [hst2, hα₀]
  set st3 := Function.update st uIdx (st uIdx + Pi.single s 1)
  have hst5 : progPInv adj ℓ uIdx vIdx r ws (progP adj ℓ uIdx vIdx r ws st3) = st3 :=
    progPInv_progP adj hℓ hr hdist st3
  have hst6 : Function.update st3 uIdx (st3 uIdx - Pi.single s 1) = st := by
    funext idx v
    by_cases h : idx = uIdx
    · subst h; simp [st3]
    · simp [st3, Function.update_of_ne h]
  have hα₁ : progP adj ℓ uIdx vIdx r ws st3 vIdx t =
      st vIdx t + alpha adj ℓ r (st uIdx + Pi.single s 1) (fun j => st (ws j)) t := by
    rw [progP, progPSigned_eq_update adj ℓ hℓ 1 uIdx vIdx r hr ws hdist st3]
    have hv : st3 vIdx = st vIdx := Function.update_of_ne hdist.1.symm _ _
    have hu : st3 uIdx = st uIdx + Pi.single s 1 := Function.update_self _ _ _
    have hws : (fun j => st3 (ws j)) = (fun j => st (ws j)) := by
      funext j; exact Function.update_of_ne (hdist.2.1 j) _ _
    rw [hv, hu, hws]
    simp
  rw [hst5, hst6, hα₁]
  refine Prod.ext ?_ rfl
  have hsub := alpha_add_single_sub adj ℓ hℓ hr (st uIdx) (fun j => st (ws j)) s t
  rw [← hsub]
  ring

end Section2

/-! ### Section 3: Residue-Partitioned Catalytic Savitch (`P^{(ℓ)}_{i, j}`) -/

section Section3

variable {n k q : ℕ} (adj : Fin n → Fin n → Bool)

/-- Number of registers per block in the `k`-way residue partition: `⌈n / k⌉ = (n + k - 1) / k`. -/
@[expose] def blockLen (n k : ℕ) : ℕ := (n + k - 1) / k

theorem blockLen_eq_div (n k : ℕ) : blockLen n k = (n + k - 1) / k := rfl

theorem div_lt_blockLen {v : ℕ} (hv : v < n) (hk : 0 < k) : v / k < blockLen n k := by
  unfold blockLen
  have h1 : (v / k + 1) * k ≤ n + k - 1 := by
    have : v / k * k ≤ v := Nat.div_mul_le_self v k
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 : v / k + 1 ≤ (n + k - 1) / k := (Nat.le_div_iff_mul_le hk).mpr h1
  omega

/-- Index `λ_v = ⌊v / k⌋` of vertex `v` within its residue class modulo `k`. -/
@[expose] def slotOf (hk : 0 < k) (v : Fin n) : Fin (blockLen n k) :=
  ⟨v.val / k, div_lt_blockLen v.isLt hk⟩

theorem slotOf_val (hk : 0 < k) (v : Fin n) : (slotOf hk v).val = v.val / k := rfl

theorem slotOf_injective_on_residue (hk : 0 < k) {u v : Fin n}
    (hres : u.val % k = v.val % k) (hslot : slotOf hk u = slotOf hk v) : u = v := by
  have hdiv : u.val / k = v.val / k := congrArg Fin.val hslot
  apply Fin.ext
  rw [← Nat.div_add_mod u.val k, ← Nat.div_add_mod v.val k, hdiv, hres]

/-- Block state for the `k`-way residue-partitioned program: `m` blocks of `⌈n / k⌉` registers
modulo `q`. -/
abbrev ModBlockState (m n k q : ℕ) : Type := Fin m → Fin (blockLen n k) → ZMod q

/-- Base update `P^{(1)}_{i, j}(U, V)` (or its inverse when `sign = -1`): for every edge
`(u, v) ∈ E` with `u ≡ i (mod k)` and `v ≡ j (mod k)`, updates
`V[λ_v] ← V[λ_v] + sign * U[λ_u] (mod q)`. -/
@[expose] def baseUpdateMod (hk : 0 < k) (sign : ZMod q) (i j : ℕ) {m : ℕ}
    (uIdx vIdx : Fin m) (st : ModBlockState m n k q) : ModBlockState m n k q :=
  Function.update st vIdx fun lam =>
    if h : lam.val * k + j % k < n then
      st vIdx lam + sign *
        ∑ u : Fin n, if u.val % k = i % k ∧ adj u ⟨lam.val * k + j % k, h⟩ = true
          then st uIdx (slotOf hk u) else 0
    else
      st vIdx lam

theorem baseUpdateMod_eq_update (hk : 0 < k) (sign : ZMod q) (i j : ℕ) {m : ℕ}
    (uIdx vIdx : Fin m) (st : ModBlockState m n k q) :
    baseUpdateMod adj hk sign i j uIdx vIdx st =
      Function.update st vIdx fun lam =>
        if h : lam.val * k + j % k < n then
          st vIdx lam + sign *
            ∑ u : Fin n, if u.val % k = i % k ∧ adj u ⟨lam.val * k + j % k, h⟩ = true
              then st uIdx (slotOf hk u) else 0
        else
          st vIdx lam := rfl

/-- Recursive residue-partitioned program `P^{(ℓ)}_{i, j}(U, V, W_1, ..., W_r)` (when `sign = 1`)
and its inverse `(P^{(ℓ)}_{i, j})^{-1}` (when `sign = -1`). -/
def progPModSigned (hk : 0 < k) (sign : ZMod q) {m : ℕ} :
    (ℓ : ℕ) → ℕ → ℕ → Fin m → Fin m → (r : ℕ) → (Fin r → Fin m) →
      ModBlockState m n k q → ModBlockState m n k q
  | 0, _, _, _, _, _, _, st => st
  | 1, i, j, uIdx, vIdx, _, _, st => baseUpdateMod adj hk sign i j uIdx vIdx st
  | ℓ + 2, i, j, uIdx, vIdx, r, ws, st =>
    if hr : 0 < r then
      let wTop : Fin m := ws ⟨r - 1, by omega⟩
      let ws' : Fin (r - 1) → Fin m := fun idx => ws ⟨idx.val, by omega⟩
      (List.range k).foldl (fun cur mid =>
        let st₁ := progPModSigned hk 1 (ceilHalf (ℓ + 2)) i mid uIdx wTop (r - 1) ws' cur
        let st₂ := progPModSigned hk sign (floorHalf (ℓ + 2)) mid j wTop vIdx (r - 1) ws' st₁
        progPModSigned hk (-1) (ceilHalf (ℓ + 2)) i mid uIdx wTop (r - 1) ws' st₂) st
    else
      st
termination_by ℓ => ℓ
decreasing_by
  · exact ceilHalf_lt (by omega)
  · exact floorHalf_lt (by omega)
  · exact ceilHalf_lt (by omega)

/-- Forward residue-partitioned program `P^{(ℓ)}_{i, j}`. -/
abbrev progPMod (hk : 0 < k) {m : ℕ} (ℓ i j : ℕ) (uIdx vIdx : Fin m)
    (r : ℕ) (ws : Fin r → Fin m) : ModBlockState m n k q → ModBlockState m n k q :=
  progPModSigned adj hk 1 ℓ i j uIdx vIdx r ws

@[simp]
theorem progPModSigned_zero (hk : 0 < k) (sign : ZMod q) {m : ℕ} (i j : ℕ)
    (uIdx vIdx : Fin m) (r : ℕ) (ws : Fin r → Fin m) (st : ModBlockState m n k q) :
    progPModSigned adj hk sign 0 i j uIdx vIdx r ws st = st := by
  rw [progPModSigned]

@[simp]
theorem progPModSigned_one (hk : 0 < k) (sign : ZMod q) {m : ℕ} (i j : ℕ)
    (uIdx vIdx : Fin m) (r : ℕ) (ws : Fin r → Fin m) (st : ModBlockState m n k q) :
    progPModSigned adj hk sign 1 i j uIdx vIdx r ws st =
      baseUpdateMod adj hk sign i j uIdx vIdx st := by
  rw [progPModSigned]

theorem progPModSigned_succ_succ (hk : 0 < k) (sign : ZMod q) {m : ℕ} (ℓ i j : ℕ)
    (uIdx vIdx : Fin m) (r : ℕ) (ws : Fin r → Fin m) (st : ModBlockState m n k q) :
    progPModSigned adj hk sign (ℓ + 2) i j uIdx vIdx r ws st =
      if hr : 0 < r then
        let wTop : Fin m := ws ⟨r - 1, by omega⟩
        let ws' : Fin (r - 1) → Fin m := fun idx => ws ⟨idx.val, by omega⟩
        (List.range k).foldl (fun cur mid =>
          let st₁ := progPModSigned adj hk 1 (ceilHalf (ℓ + 2)) i mid uIdx wTop (r - 1) ws' cur
          let st₂ := progPModSigned adj hk sign (floorHalf (ℓ + 2)) mid j wTop vIdx (r - 1)
            ws' st₁
          progPModSigned adj hk (-1) (ceilHalf (ℓ + 2)) i mid uIdx wTop (r - 1) ws' st₂) st
      else st := by
  rw [progPModSigned]

/-- Inverse residue-partitioned program `(P^{(ℓ)}_{i, j})^{-1}`. -/
abbrev progPModInv (hk : 0 < k) {m : ℕ} (ℓ i j : ℕ) (uIdx vIdx : Fin m)
    (r : ℕ) (ws : Fin r → Fin m) : ModBlockState m n k q → ModBlockState m n k q :=
  progPModSigned adj hk (-1) ℓ i j uIdx vIdx r ws

/-- Net vector `α^{(i, j)}_{ℓ, ·}(τ)` added to block `V` by executing `P^{(ℓ)}_{i, j}`, indexed by
position `λ : Fin (blockLen n k)` within residue class `j mod k`. -/
def alphaModVec (hk : 0 < k) :
    (ℓ : ℕ) → ℕ → ℕ → (r : ℕ) → (Fin (blockLen n k) → ZMod q) →
      (Fin r → Fin (blockLen n k) → ZMod q) → Fin (blockLen n k) → ZMod q
  | 0, _, _, _, _, _ => 0
  | 1, i, j, _, τ, _ => fun lam =>
    if h : lam.val * k + j % k < n then
      ∑ u : Fin n, if u.val % k = i % k ∧ adj u ⟨lam.val * k + j % k, h⟩ = true
        then τ (slotOf hk u) else 0
    else 0
  | ℓ + 2, i, j, r, τ, wsVals =>
    if hr : 0 < r then
      let σ := wsVals ⟨r - 1, by omega⟩
      let ws' : Fin (r - 1) → Fin (blockLen n k) → ZMod q := fun idx => wsVals ⟨idx.val, by omega⟩
      fun lam =>
        ∑ mid ∈ Finset.range k,
          alphaModVec hk (floorHalf (ℓ + 2)) mid j (r - 1)
            (σ + alphaModVec hk (ceilHalf (ℓ + 2)) i mid (r - 1) τ ws') ws' lam
    else
      0
termination_by ℓ => ℓ
decreasing_by
  · exact ceilHalf_lt (by omega)
  · exact floorHalf_lt (by omega)

/-- Vertex-indexed value `α^{(i, j)}_{ℓ, v}(τ)` for `v : Fin n` (evaluated at slot `λ_v`). -/
def alphaMod (hk : 0 < k) (ℓ i j r : ℕ) (τ : Fin (blockLen n k) → ZMod q)
    (wsVals : Fin r → Fin (blockLen n k) → ZMod q) (v : Fin n) : ZMod q :=
  alphaModVec adj hk ℓ i j r τ wsVals (slotOf hk v)

/-- Exact characterization of `progPModSigned`: for distinct blocks and `Nat.clog 2 ℓ ≤ r`,
`progPModSigned` modifies only block `vIdx`, adding `sign • alphaModVec`. -/
theorem progPModSigned_eq_update (hk : 0 < k) {m : ℕ} (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (sign : ZMod q)
    (i j : ℕ) (uIdx vIdx : Fin m) (r : ℕ) (hr : Nat.clog 2 ℓ ≤ r) (ws : Fin r → Fin m)
    (hdist : DistinctBlocks uIdx vIdx ws) (st : ModBlockState m n k q) :
    progPModSigned adj hk sign ℓ i j uIdx vIdx r ws st =
      Function.update st vIdx
        (st vIdx + sign • alphaModVec adj hk ℓ i j r (st uIdx) (fun idx => st (ws idx))) := by
  induction ℓ using Nat.strongRecOn generalizing sign i j uIdx vIdx r st with
  | ind ℓ ih =>
    match ℓ with
    | 0 => omega
    | 1 =>
      funext idx lam
      simp only [progPModSigned, baseUpdateMod, alphaModVec]
      by_cases hidx : idx = vIdx
      · subst hidx
        simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp
      · simp [Function.update_of_ne hidx]
    | ℓ' + 2 =>
      have hclog_pos : 0 < Nat.clog 2 (ℓ' + 2) := Nat.clog_pos (by norm_num) (by omega)
      have hrpos : 0 < r := lt_of_lt_of_le hclog_pos hr
      let wTop : Fin m := ws ⟨r - 1, by omega⟩
      let ws' : Fin (r - 1) → Fin m := fun idx => ws ⟨idx.val, by omega⟩
      have hdist1 := distinctBlocks_first hdist hrpos
      have hdist2 := distinctBlocks_second hdist hrpos
      have hr1 : Nat.clog 2 (ceilHalf (ℓ' + 2)) ≤ r - 1 :=
        (clog_ceilHalf_le (by omega)).trans (Nat.sub_le_sub_right hr 1)
      have hr2 : Nat.clog 2 (floorHalf (ℓ' + 2)) ≤ r - 1 :=
        (clog_floorHalf_le (by omega)).trans (Nat.sub_le_sub_right hr 1)
      have hwTop_ne_u : wTop ≠ uIdx := hdist.2.1 _
      have hwTop_ne_v : wTop ≠ vIdx := hdist.2.2.1 _
      have hws'_ne_wTop : ∀ idx : Fin (r - 1), ws' idx ≠ wTop := fun idx heq => by
        have := hdist.2.2.2 heq
        have : idx.val = r - 1 := congrArg Fin.val this
        omega
      have hws'_ne_v : ∀ idx : Fin (r - 1), ws' idx ≠ vIdx := fun idx => hdist.2.2.1 _
      rw [progPModSigned]
      simp only [hrpos, ↓reduceDIte]
      have hiter : ∀ (cur : ModBlockState m n k q) (mid : ℕ),
          (let st₁ := progPModSigned adj hk 1 (ceilHalf (ℓ' + 2)) i mid uIdx wTop (r - 1) ws' cur
           let st₂ := progPModSigned adj hk sign (floorHalf (ℓ' + 2)) mid j wTop vIdx (r - 1)
             ws' st₁
           progPModSigned adj hk (-1) (ceilHalf (ℓ' + 2)) i mid uIdx wTop (r - 1) ws' st₂) =
          Function.update cur vIdx
            (cur vIdx + sign • alphaModVec adj hk (floorHalf (ℓ' + 2)) mid j (r - 1)
              (cur wTop + alphaModVec adj hk (ceilHalf (ℓ' + 2)) i mid (r - 1)
                (cur uIdx) (fun idx => cur (ws' idx)))
              (fun idx => cur (ws' idx))) := by
        intro cur mid
        dsimp only
        rw [ih (ceilHalf (ℓ' + 2)) (ceilHalf_lt (by omega)) (ceilHalf_pos (by omega))
          1 i mid uIdx wTop (r - 1) hr1 ws' hdist1 cur]
        set δ₁ := alphaModVec adj hk (ceilHalf (ℓ' + 2)) i mid (r - 1)
          (cur uIdx) (fun idx => cur (ws' idx))
        set st₁ := Function.update cur wTop (cur wTop + (1 : ZMod q) • δ₁)
        rw [ih (floorHalf (ℓ' + 2)) (floorHalf_lt (by omega)) (floorHalf_pos (by omega))
          sign mid j wTop vIdx (r - 1) hr2 ws' hdist2 st₁]
        have hst₁_wTop : st₁ wTop = cur wTop + δ₁ := by
          funext lam; simp [st₁]
        have hst₁_ws' : (fun idx => st₁ (ws' idx)) = (fun idx => cur (ws' idx)) := by
          funext idx; simp [st₁, Function.update_of_ne (hws'_ne_wTop idx)]
        have hst₁_v : st₁ vIdx = cur vIdx := by
          simp [st₁, Function.update_of_ne hwTop_ne_v.symm]
        rw [hst₁_wTop, hst₁_ws', hst₁_v]
        set δ₂ := alphaModVec adj hk (floorHalf (ℓ' + 2)) mid j (r - 1)
          (cur wTop + δ₁) (fun idx => cur (ws' idx))
        set st₂ := Function.update st₁ vIdx (cur vIdx + sign • δ₂)
        rw [ih (ceilHalf (ℓ' + 2)) (ceilHalf_lt (by omega)) (ceilHalf_pos (by omega))
          (-1) i mid uIdx wTop (r - 1) hr1 ws' hdist1 st₂]
        have hst₂_u : st₂ uIdx = cur uIdx := by
          simp [st₂, st₁, Function.update_of_ne hdist.1, Function.update_of_ne hwTop_ne_u.symm]
        have hst₂_ws' : (fun idx => st₂ (ws' idx)) = (fun idx => cur (ws' idx)) := by
          funext idx
          simp [st₂, st₁, Function.update_of_ne (hws'_ne_v idx),
            Function.update_of_ne (hws'_ne_wTop idx)]
        have hst₂_wTop : st₂ wTop = cur wTop + δ₁ := by
          simp [st₂, Function.update_of_ne hwTop_ne_v, hst₁_wTop]
        rw [hst₂_u, hst₂_ws', hst₂_wTop]
        funext idx lam
        by_cases hv : idx = vIdx
        · subst hv; simp [st₂, Function.update_of_ne hwTop_ne_v.symm]
        · by_cases hw : idx = wTop
          · subst hw
            simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Function.update_of_ne hv]
            ring
          · simp [st₂, st₁, Function.update_of_ne hw, Function.update_of_ne hv]
      let term (mid : ℕ) : Fin (blockLen n k) → ZMod q :=
        sign • alphaModVec adj hk (floorHalf (ℓ' + 2)) mid j (r - 1)
          (st wTop + alphaModVec adj hk (ceilHalf (ℓ' + 2)) i mid (r - 1)
            (st uIdx) (fun idx => st (ws' idx)))
          (fun idx => st (ws' idx))
      have hfold : ∀ (l : List ℕ) (vVal : Fin (blockLen n k) → ZMod q),
          l.foldl (fun cur mid =>
            let st₁ := progPModSigned adj hk 1 (ceilHalf (ℓ' + 2)) i mid uIdx wTop (r - 1) ws' cur
            let st₂ := progPModSigned adj hk sign (floorHalf (ℓ' + 2)) mid j wTop vIdx (r - 1)
              ws' st₁
            progPModSigned adj hk (-1) (ceilHalf (ℓ' + 2)) i mid uIdx wTop (r - 1) ws' st₂)
            (Function.update st vIdx vVal) =
          Function.update st vIdx (vVal + (l.map term).sum) := by
        intro l
        induction l with
        | nil =>
          intro vVal
          funext idx lam
          by_cases h : idx = vIdx
          · subst h; simp
          · simp [Function.update_of_ne h]
        | cons mid mids ihm =>
          intro vVal
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          rw [hiter]
          have hu : Function.update st vIdx vVal uIdx = st uIdx :=
            Function.update_of_ne hdist.1 _ _
          have hw : Function.update st vIdx vVal wTop = st wTop :=
            Function.update_of_ne hwTop_ne_v _ _
          have hws' : (fun idx => Function.update st vIdx vVal (ws' idx)) =
              (fun idx => st (ws' idx)) := by
            funext idx; exact Function.update_of_ne (hws'_ne_v idx) _ _
          rw [hu, hw, hws', Function.update_self, Function.update_idem]
          rw [ihm (vVal + term mid)]
          funext idx lam
          by_cases h : idx = vIdx
          · subst h; simp only [Function.update_self, Pi.add_apply]; ring
          · simp [Function.update_of_ne h]
      have hupd : Function.update st vIdx (st vIdx) = st := Function.update_eq_self vIdx st
      conv_lhs => rw [← hupd]
      rw [hfold (List.range k) (st vIdx)]
      rw [alphaModVec]
      simp only [hrpos, ↓reduceDIte]
      funext idx lam
      by_cases h : idx = vIdx
      · subst h
        simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        congr 1
        have hlist : ∀ (l : List ℕ),
            ((l.map term).sum) lam =
              sign * (l.map fun mid =>
                alphaModVec adj hk (floorHalf (ℓ' + 2)) mid j (r - 1)
                  (st wTop + alphaModVec adj hk (ceilHalf (ℓ' + 2)) i mid (r - 1)
                    (st uIdx) (fun idx => st (ws' idx)))
                  (fun idx => st (ws' idx)) lam).sum := by
          intro l
          induction l with
          | nil => simp
          | cons a as iha =>
            simp only [List.map_cons, List.sum_cons, Pi.add_apply, iha, term,
              Pi.smul_apply, smul_eq_mul]
            ring
        rw [hlist (List.range k)]
        rfl
      · simp [Function.update_of_ne h]

/-- **Claim 3.1 (`clm:only-V-changes-tradeoff`)**: for every `ℓ ≥ 1` and `i, j`, executing
`P^{(ℓ)}_{i, j}(U, V, W_1, ..., W_r)` leaves all registers unchanged except those in block `V`. -/
theorem progPMod_preserves_other_blocks (hk : 0 < k) {m : ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (i j : ℕ) {uIdx vIdx : Fin m} {r : ℕ} (hr : Nat.clog 2 ℓ ≤ r) {ws : Fin r → Fin m}
    (hdist : DistinctBlocks uIdx vIdx ws) (st : ModBlockState m n k q)
    {idx : Fin m} (hidx : idx ≠ vIdx) :
    progPMod adj hk ℓ i j uIdx vIdx r ws st idx = st idx := by
  rw [progPMod, progPModSigned_eq_update adj hk ℓ hℓ 1 i j uIdx vIdx r hr ws hdist st,
    Function.update_of_ne hidx]

/-- Exact reversibility: `(P^{(ℓ)}_{i, j})^{-1} ∘ P^{(ℓ)}_{i, j} = id`. -/
theorem progPModInv_progPMod (hk : 0 < k) {m : ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (i j : ℕ)
    {uIdx vIdx : Fin m} {r : ℕ} (hr : Nat.clog 2 ℓ ≤ r) {ws : Fin r → Fin m}
    (hdist : DistinctBlocks uIdx vIdx ws) (st : ModBlockState m n k q) :
    progPModInv adj hk ℓ i j uIdx vIdx r ws (progPMod adj hk ℓ i j uIdx vIdx r ws st) = st := by
  rw [progPMod, progPModInv,
    progPModSigned_eq_update adj hk ℓ hℓ 1 i j uIdx vIdx r hr ws hdist st]
  set st₁ := Function.update st vIdx
    (st vIdx + (1 : ZMod q) • alphaModVec adj hk ℓ i j r (st uIdx) (fun idx => st (ws idx)))
  rw [progPModSigned_eq_update adj hk ℓ hℓ (-1) i j uIdx vIdx r hr ws hdist st₁]
  have hu : st₁ uIdx = st uIdx := Function.update_of_ne hdist.1 _ _
  have hws : (fun idx => st₁ (ws idx)) = (fun idx => st (ws idx)) := by
    funext idx; exact Function.update_of_ne (hdist.2.2.1 idx) _ _
  rw [hu, hws]
  funext idx lam
  by_cases h : idx = vIdx
  · subst h
    simp only [st₁, Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    ring
  · simp [st₁, Function.update_of_ne h]

/-- Exact reversibility: `P^{(ℓ)}_{i, j} ∘ (P^{(ℓ)}_{i, j})^{-1} = id`. -/
theorem progPMod_progPModInv (hk : 0 < k) {m : ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (i j : ℕ)
    {uIdx vIdx : Fin m} {r : ℕ} (hr : Nat.clog 2 ℓ ≤ r) {ws : Fin r → Fin m}
    (hdist : DistinctBlocks uIdx vIdx ws) (st : ModBlockState m n k q) :
    progPMod adj hk ℓ i j uIdx vIdx r ws (progPModInv adj hk ℓ i j uIdx vIdx r ws st) = st := by
  rw [progPMod, progPModInv,
    progPModSigned_eq_update adj hk ℓ hℓ (-1) i j uIdx vIdx r hr ws hdist st]
  set st₁ := Function.update st vIdx
    (st vIdx + (-1 : ZMod q) • alphaModVec adj hk ℓ i j r (st uIdx) (fun idx => st (ws idx)))
  rw [progPModSigned_eq_update adj hk ℓ hℓ 1 i j uIdx vIdx r hr ws hdist st₁]
  have hu : st₁ uIdx = st uIdx := Function.update_of_ne hdist.1 _ _
  have hws : (fun idx => st₁ (ws idx)) = (fun idx => st (ws idx)) := by
    funext idx; exact Function.update_of_ne (hdist.2.2.1 idx) _ _
  rw [hu, hws]
  funext idx lam
  by_cases h : idx = vIdx
  · subst h
    simp only [st₁, Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    ring
  · simp [st₁, Function.update_of_ne h]

/-- **Claim 3.2 (`claim: alpha-ij-diff-is-number-of-walks`)**: for every `ℓ ≥ 1`, residues `i, j`,
vectors `τ, b : Fin (blockLen n k) → ZMod q`, and vertex `v` with `v ≡ j (mod k)`,
`α^{(i, j)}_{ℓ, v}(τ + b) - α^{(i, j)}_{ℓ, v}(τ) = ∑_{u ≡ i (mod k)} b_{λ_u} * N_ℓ(u, v)`
in `ZMod q`. -/
theorem alphaMod_add_sub (hk : 0 < k) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {r : ℕ} (hr : Nat.clog 2 ℓ ≤ r)
    (i j : ℕ) (τ b : Fin (blockLen n k) → ZMod q)
    (wsVals : Fin r → Fin (blockLen n k) → ZMod q)
    (v : Fin n) (hv : v.val % k = j % k) :
    alphaMod adj hk ℓ i j r (τ + b) wsVals v - alphaMod adj hk ℓ i j r τ wsVals v =
      ∑ u : Fin n, if u.val % k = i % k then b (slotOf hk u) * (walkCount adj ℓ u v : ZMod q)
        else 0 := by
  induction ℓ using Nat.strongRecOn generalizing i j r τ b v with
  | ind ℓ ih =>
    match ℓ with
    | 0 => omega
    | 1 =>
      unfold alphaMod alphaModVec
      have hv_eq : (slotOf hk v).val * k + j % k = v.val := by
        simp only [slotOf, ← hv]
        have := Nat.div_add_mod v.val k
        rw [Nat.mul_comm] at this
        exact this
      have hv_lt : (slotOf hk v).val * k + j % k < n := by rw [hv_eq]; exact v.isLt
      simp only [hv_lt, ↓reduceDIte, Pi.add_apply, walkCount_one]
      have hfin : (⟨(slotOf hk v).val * k + j % k, hv_lt⟩ : Fin n) = v := Fin.ext hv_eq
      rw [hfin, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u.val % k = i % k
      · by_cases hadj : adj u v = true <;> simp [hu, hadj]
      · simp [hu]
    | ℓ' + 2 =>
      have hclog_pos : 0 < Nat.clog 2 (ℓ' + 2) := Nat.clog_pos (by norm_num) (by omega)
      have hrpos : 0 < r := lt_of_lt_of_le hclog_pos hr
      have hr1 : Nat.clog 2 (ceilHalf (ℓ' + 2)) ≤ r - 1 :=
        (clog_ceilHalf_le (by omega)).trans (Nat.sub_le_sub_right hr 1)
      have hr2 : Nat.clog 2 (floorHalf (ℓ' + 2)) ≤ r - 1 :=
        (clog_floorHalf_le (by omega)).trans (Nat.sub_le_sub_right hr 1)
      unfold alphaMod
      rw [alphaModVec, alphaModVec]
      simp only [hrpos, ↓reduceDIte]
      set σ := wsVals ⟨r - 1, by omega⟩
      set ws' : Fin (r - 1) → Fin (blockLen n k) → ZMod q := fun idx => wsVals ⟨idx.val, by omega⟩
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ mid ∈ Finset.range k,
          alphaModVec adj hk (floorHalf (ℓ' + 2)) mid j (r - 1)
            (σ + alphaModVec adj hk (ceilHalf (ℓ' + 2)) i mid (r - 1) (τ + b) ws') ws'
            (slotOf hk v) -
          alphaModVec adj hk (floorHalf (ℓ' + 2)) mid j (r - 1)
            (σ + alphaModVec adj hk (ceilHalf (ℓ' + 2)) i mid (r - 1) τ ws') ws'
            (slotOf hk v) =
          ∑ u : Fin n, if u.val % k = mid % k then
            (∑ w : Fin n, if w.val % k = i % k then
              b (slotOf hk w) * (walkCount adj (ceilHalf (ℓ' + 2)) w u : ZMod q) else 0) *
            (walkCount adj (floorHalf (ℓ' + 2)) u v : ZMod q) else 0 := by
        intro mid _
        set a₁ := alphaModVec adj hk (ceilHalf (ℓ' + 2)) i mid (r - 1) τ ws'
        set a₂ := alphaModVec adj hk (ceilHalf (ℓ' + 2)) i mid (r - 1) (τ + b) ws'
        have hsplit : σ + a₂ = (σ + a₁) + (a₂ - a₁) := by
          funext lam; simp only [Pi.add_apply, Pi.sub_apply]; ring
        rw [hsplit]
        change alphaMod adj hk (floorHalf (ℓ' + 2)) mid j (r - 1) ((σ + a₁) + (a₂ - a₁)) ws' v -
            alphaMod adj hk (floorHalf (ℓ' + 2)) mid j (r - 1) (σ + a₁) ws' v = _
        rw [ih (floorHalf (ℓ' + 2)) (floorHalf_lt (by omega)) (floorHalf_pos (by omega))
          hr2 mid j (σ + a₁) (a₂ - a₁) ws' v hv]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs with hu
        · congr 1
          exact ih (ceilHalf (ℓ' + 2)) (ceilHalf_lt (by omega)) (ceilHalf_pos (by omega))
            hr1 i mid τ b ws' u hu
        · rfl
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.sum_comm]
      have hpart : ∀ u : Fin n,
          (∑ mid ∈ Finset.range k,
            if u.val % k = mid % k then
              (∑ w : Fin n, if w.val % k = i % k then
                b (slotOf hk w) * (walkCount adj (ceilHalf (ℓ' + 2)) w u : ZMod q) else 0) *
              (walkCount adj (floorHalf (ℓ' + 2)) u v : ZMod q)
            else 0) =
          (∑ w : Fin n, if w.val % k = i % k then
            b (slotOf hk w) * (walkCount adj (ceilHalf (ℓ' + 2)) w u : ZMod q) else 0) *
          (walkCount adj (floorHalf (ℓ' + 2)) u v : ZMod q) := by
        intro u
        rw [Finset.sum_eq_single (u.val % k)]
        · simp
        · intro mid hmid hne
          rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hmid)]
          simp [Ne.symm hne]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.mod_lt u.val hk)) hnot
      simp_rw [hpart, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : w.val % k = i % k
      · simp only [hw, ↓reduceIte]
        have hconcat := walkCount_add adj (ceilHalf (ℓ' + 2)) (floorHalf (ℓ' + 2)) w v
        rw [ceilHalf_add_floorHalf] at hconcat
        rw [← hconcat, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Nat.cast_mul, mul_assoc]
      · simp [hw]

/-- Unit-vector specialization of Claim 3.2: when `b = Pi.single (slotOf hk s) 1`,
`α^{(s, t)}_{ℓ, t}(τ + b) - α^{(s, t)}_{ℓ, t}(τ) = N_ℓ(s, t)` in `ZMod q`. -/
theorem alphaMod_add_single_sub (hk : 0 < k) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {r : ℕ} (hr : Nat.clog 2 ℓ ≤ r)
    (τ : Fin (blockLen n k) → ZMod q) (wsVals : Fin r → Fin (blockLen n k) → ZMod q)
    (s t : Fin n) :
    alphaMod adj hk ℓ s.val t.val r (τ + Pi.single (slotOf hk s) 1) wsVals t -
      alphaMod adj hk ℓ s.val t.val r τ wsVals t =
      (walkCount adj ℓ s t : ZMod q) := by
  rw [alphaMod_add_sub adj hk ℓ hℓ hr s.val t.val τ (Pi.single (slotOf hk s) 1) wsVals t rfl]
  rw [Finset.sum_eq_single s]
  · simp
  · intro u _ hus
    split_ifs with hres
    · have hne : slotOf hk u ≠ slotOf hk s := fun heq =>
        hus (slotOf_injective_on_residue hk hres heq)
      simp [Pi.single_eq_of_ne hne]
    · rfl
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- Register-level execution of Algorithm 2 (Space–Space Trade-off Catalytic Savitch). -/
@[expose] def alg2Run (hk : 0 < k) {m : ℕ} (ℓ : ℕ) (uIdx vIdx : Fin m) (r : ℕ) (ws : Fin r → Fin m)
    (s t : Fin n) (st : ModBlockState m n k q) : ZMod q × ModBlockState m n k q :=
  let st1 := progPMod adj hk ℓ s.val t.val uIdx vIdx r ws st
  let α₀ := st1 vIdx (slotOf hk t)
  let st2 := progPModInv adj hk ℓ s.val t.val uIdx vIdx r ws st1
  let st3 := Function.update st2 uIdx (st2 uIdx + Pi.single (slotOf hk s) 1)
  let st4 := progPMod adj hk ℓ s.val t.val uIdx vIdx r ws st3
  let α₁ := st4 vIdx (slotOf hk t)
  let st5 := progPModInv adj hk ℓ s.val t.val uIdx vIdx r ws st4
  let st6 := Function.update st5 uIdx (st5 uIdx - Pi.single (slotOf hk s) 1)
  (α₁ - α₀, st6)

theorem alg2Run_eq_steps (hk : 0 < k) {m : ℕ} (ℓ : ℕ) (uIdx vIdx : Fin m) (r : ℕ)
    (ws : Fin r → Fin m) (s t : Fin n) (st : ModBlockState m n k q) :
    alg2Run adj hk ℓ uIdx vIdx r ws s t st =
      let st1 := progPMod adj hk ℓ s.val t.val uIdx vIdx r ws st
      let α₀ := st1 vIdx (slotOf hk t)
      let st2 := progPModInv adj hk ℓ s.val t.val uIdx vIdx r ws st1
      let st3 := Function.update st2 uIdx (st2 uIdx + Pi.single (slotOf hk s) 1)
      let st4 := progPMod adj hk ℓ s.val t.val uIdx vIdx r ws st3
      let α₁ := st4 vIdx (slotOf hk t)
      let st5 := progPModInv adj hk ℓ s.val t.val uIdx vIdx r ws st4
      let st6 := Function.update st5 uIdx (st5 uIdx - Pi.single (slotOf hk s) 1)
      (α₁ - α₀, st6) := rfl

/-- Correctness and exact catalyst restoration of Algorithm 2 at the register-program level. -/
theorem alg2Run_eq (hk : 0 < k) {m : ℕ} (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (uIdx vIdx : Fin m)
    (r : ℕ) (hr : Nat.clog 2 ℓ ≤ r) (ws : Fin r → Fin m)
    (hdist : DistinctBlocks uIdx vIdx ws) (s t : Fin n) (st : ModBlockState m n k q) :
    alg2Run adj hk ℓ uIdx vIdx r ws s t st = ((walkCount adj ℓ s t : ZMod q), st) := by
  unfold alg2Run
  dsimp only
  have hst2 := progPModInv_progPMod adj hk hℓ s.val t.val hr hdist st
  have hα₀ : progPMod adj hk ℓ s.val t.val uIdx vIdx r ws st vIdx (slotOf hk t) =
      st vIdx (slotOf hk t) +
        alphaMod adj hk ℓ s.val t.val r (st uIdx) (fun idx => st (ws idx)) t := by
    rw [progPMod, progPModSigned_eq_update adj hk ℓ hℓ 1 s.val t.val uIdx vIdx r hr ws hdist st]
    simp [alphaMod]
  rw [hst2, hα₀]
  set st3 := Function.update st uIdx (st uIdx + Pi.single (slotOf hk s) 1)
  have hst5 := progPModInv_progPMod adj hk hℓ s.val t.val hr hdist st3
  have hst6 : Function.update st3 uIdx (st3 uIdx - Pi.single (slotOf hk s) 1) = st := by
    funext idx lam
    by_cases h : idx = uIdx
    · subst h; simp [st3]
    · simp [st3, Function.update_of_ne h]
  have hα₁ : progPMod adj hk ℓ s.val t.val uIdx vIdx r ws st3 vIdx (slotOf hk t) =
      st vIdx (slotOf hk t) +
        alphaMod adj hk ℓ s.val t.val r (st uIdx + Pi.single (slotOf hk s) 1)
          (fun idx => st (ws idx)) t := by
    rw [progPMod, progPModSigned_eq_update adj hk ℓ hℓ 1 s.val t.val uIdx vIdx r hr ws hdist st3]
    have hv : st3 vIdx = st vIdx := Function.update_of_ne hdist.1.symm _ _
    have hu : st3 uIdx = st uIdx + Pi.single (slotOf hk s) 1 := Function.update_self _ _ _
    have hws : (fun idx => st3 (ws idx)) = (fun idx => st (ws idx)) := by
      funext idx; exact Function.update_of_ne (hdist.2.1 idx) _ _
    rw [hv, hu, hws]
    simp [alphaMod]
  rw [hst5, hst6, hα₁]
  refine Prod.ext ?_ rfl
  have hsub := alphaMod_add_single_sub adj hk ℓ hℓ hr (st uIdx) (fun idx => st (ws idx)) s t
  rw [← hsub]
  ring

end Section3

end Papers.arxiv_2602_21088
