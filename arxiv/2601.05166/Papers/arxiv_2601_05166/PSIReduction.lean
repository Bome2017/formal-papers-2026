module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Opler, "Inapproximability of
   Counting Permutation Patterns", arXiv:2601.05166, https://arxiv.org/abs/2601.05166. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained.ThreeOccurrenceReduction
public import Papers.arxiv_2601_05166.MatrixDecomp
public import Papers.arxiv_2601_05166.PSI
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Beneš-Routing Reduction from `3-SAT` to Balanced `PSI`

Constructive combinatorial reduction `satToPSI` mapping a `3-CNF` formula `φ` and a valid
Beneš routing table `tbl` of order `t ≥ 1` (`r = 2^t`) to a `PSI` instance `(G, H, c)` with
`|V_G| = |E_G| = 4 * t * 2^t` and `|V_H| ≤ 4 * t * 2^t * 2 ^ (3 * B)` where
`B ≤ 4 * φ.length / 2^t + 1`.

This reduction underlies our self-contained proof of the `f(k) * n^(o(k / log k))` ETH lower bound
for `PSI` (Marx 2010 Corollary 6.3 and Bringmann et al. 2016) used in Section 3 (`thm:appm-hard`)
of Michal Opler, "Inapproximability of Counting Permutation Patterns" (`arXiv:2601.05166`).
Correctness (`satToPSI_mem_iff`) is proved in `PSICorrectness.lean`.

## Main definitions

* `pow2Cap`, `flipBitCap`, `benesEdgesG`: unary-safe Beneš graph construction on `4 * t * r`
  vertices (`(2t + 1) * r` Beneš vertices plus `(2t - 1) * r` isolated vertices).
* `maskOfBits`: natural-number bitmask encoding `Δ` Boolean bits.
* `psiBlockSize`, `psiIncidences`, `psiDemandMat`, `psiExpandSlots`, `psiAssignSlots`:
  block-partitioning of `toThreeOccurrenceDense φ` and slot routing via `padMatrix`/`decompMatrix`.
* `satToPSIOfBound`, `satToPSI`: the complete reduction parameterized by the mask-table bound.

## Main results

* `satToPSI_k_eq`, `satToPSI_numEdgesG_eq`: exact balanced graph size `|V_G| = |E_G| = 4*t*2^t`.
* `satToPSI_n_le`: host graph size `|V_H| ≤ (4 * t * 2^t) * 2 ^ (3 * psiBlockSize tbl φ)`.
-/

public section

namespace Papers.arxiv_2601_05166

open Cslib.Complexity Cslib.Logic.PL

/-! ### Capped powers of two, Beneš edges, and bitmasks -/

/-- `min r (2 ^ b)` computed by `b` unary-bounded doublings starting from `min r 1`. -/
@[expose] def pow2Cap (b r : ℕ) : ℕ :=
  (fun v => min r (2 * v))^[b] (min r 1)

/-- For `2 ^ b ≤ r`, `pow2Cap b r = 2 ^ b`. -/
theorem pow2Cap_eq {b r : ℕ} (h : 2 ^ b ≤ r) : pow2Cap b r = 2 ^ b := by
  induction b with
  | zero =>
    simp only [pow2Cap, Function.iterate_zero, id_eq, pow_zero]
    exact min_eq_right (by simpa using h)
  | succ b ih =>
    have hb : 2 ^ b ≤ r := (Nat.pow_le_pow_right (by omega) (Nat.le_succ b)).trans h
    rw [pow2Cap, Function.iterate_succ_apply', ← pow2Cap, ih hb]
    have h2 : 2 * 2 ^ b = 2 ^ (b + 1) := by rw [pow_succ]; ring
    rw [h2]
    exact min_eq_right h

/-- Unary-safe bit flip using `pow2Cap`. -/
@[expose] def flipBitCap (r b u : ℕ) : ℕ :=
  let p := pow2Cap b r
  if (u / p) % 2 = 0 then u + p else u - p

/-- When bit `b` of `u` (at capped power `pow2Cap b r`) is `0`, `flipBitCap` adds `pow2Cap b r`. -/
theorem flipBitCap_of_bit_zero {r b u : ℕ} (h : (u / pow2Cap b r) % 2 = 0) :
    flipBitCap r b u = u + pow2Cap b r := by
  simp [flipBitCap, h]

/-- When bit `b` of `u` (at capped power `pow2Cap b r`) is `1`, `flipBitCap` subtracts it. -/
theorem flipBitCap_of_bit_one {r b u : ℕ} (h : (u / pow2Cap b r) % 2 ≠ 0) :
    flipBitCap r b u = u - pow2Cap b r := by
  simp [flipBitCap, h]

/-- When `2 ^ b ≤ r`, `flipBitCap r b u = flipBit b u`. -/
theorem flipBitCap_eq {r b u : ℕ} (h : 2 ^ b ≤ r) : flipBitCap r b u = flipBit b u := by
  by_cases h0 : (u / 2 ^ b) % 2 = 0
  · rw [flipBit_of_bit_zero h0, flipBitCap_of_bit_zero (by rwa [pow2Cap_eq h]), pow2Cap_eq h]
  · rw [flipBit_of_bit_one h0, flipBitCap_of_bit_one (by rwa [pow2Cap_eq h]), pow2Cap_eq h]

/-- Edge list of the Beneš network `B_t` on vertices `0, ..., (2t + 1) * r - 1`:
each `(ℓ, u)` (`ℓ < 2t`, `u < r`) connects to `(ℓ + 1, u)` and
`(ℓ + 1, flipBitCap r (benesBit t ℓ) u)`. -/
@[expose] def benesEdgesG (t r : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 * t)).flatMap fun ℓ =>
    (List.range r).flatMap fun u =>
      [(ℓ * r + u, (ℓ + 1) * r + u),
       (ℓ * r + u, (ℓ + 1) * r + flipBitCap r (benesBit t ℓ) u)]

/-- Exact characterization of adjacency in `benesEdgesG t (2 ^ t)`. -/
theorem edgeAdj_benesEdgesG_iff {t : ℕ} {a b : ℕ}
    (ha : a < 4 * t * 2 ^ t) (hb : b < 4 * t * 2 ^ t) :
    edgeAdj (benesEdgesG t (2 ^ t)) a b ↔
      (∃ ℓ < 2 * t, ∃ u < 2 ^ t, ∃ w < 2 ^ t, BenesStep t ℓ u w ∧
        ((a = ℓ * 2 ^ t + u ∧ b = (ℓ + 1) * 2 ^ t + w) ∨
         (b = ℓ * 2 ^ t + u ∧ a = (ℓ + 1) * 2 ^ t + w))) := by
  set r := 2 ^ t
  have hr : 0 < r := Nat.two_pow_pos t
  have hmem (x y : ℕ) : (x, y) ∈ benesEdgesG t r ↔
      ∃ ℓ < 2 * t, ∃ u < r, ∃ w < r, BenesStep t ℓ u w ∧
        x = ℓ * r + u ∧ y = (ℓ + 1) * r + w := by
    simp only [benesEdgesG, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨ℓ, hℓ, u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨ℓ, hℓ, u, hu, u, hu, Or.inl rfl, rfl, rfl⟩
      · have hbt : benesBit t ℓ < t := benesBit_lt hℓ
        have hpow : 2 ^ benesBit t ℓ ≤ r := Nat.pow_le_pow_right (by omega) hbt.le
        rw [flipBitCap_eq hpow]
        exact ⟨ℓ, hℓ, u, hu, flipBit (benesBit t ℓ) u, flipBit_lt hbt hu, Or.inr rfl, rfl, rfl⟩
    · rintro ⟨ℓ, hℓ, u, hu, w, _, hw, rfl, rfl⟩
      have hbt : benesBit t ℓ < t := benesBit_lt hℓ
      have hpow : 2 ^ benesBit t ℓ ≤ r := Nat.pow_le_pow_right (by omega) hbt.le
      refine ⟨ℓ, hℓ, u, hu, ?_⟩
      rcases hw with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · right; rw [flipBitCap_eq hpow]; exact ⟨rfl, rfl⟩
  constructor
  · rintro ⟨_, h1 | h2⟩
    · obtain ⟨ℓ, hℓ, u, hu, w, hw, hst, rfl, rfl⟩ := (hmem _ _).mp h1
      exact ⟨ℓ, hℓ, u, hu, w, hw, hst, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨ℓ, hℓ, u, hu, w, hw, hst, rfl, rfl⟩ := (hmem _ _).mp h2
      exact ⟨ℓ, hℓ, u, hu, w, hw, hst, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨ℓ, hℓ, u, hu, w, hw, hst, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨by nlinarith, Or.inl ((hmem _ _).mpr ⟨ℓ, hℓ, u, hu, w, hw, hst, rfl, rfl⟩)⟩
    · refine ⟨by nlinarith, Or.inr ((hmem _ _).mpr ⟨ℓ, hℓ, u, hu, w, hw, hst, rfl, rfl⟩)⟩

/-- Any `PSIInstance` with `k = 4 * t * 2^t` and `edgesG = benesEdgesG t (2^t)` has
exact undirected simple edge count `numEdgesG = 4 * t * 2^t = k`. -/
theorem numEdgesG_benesEdgesG {t n : ℕ} (eH : List (ℕ × ℕ)) (col : List ℕ) :
    (PSIInstance.mk (4 * t * 2 ^ t) (benesEdgesG t (2 ^ t)) n eH col).numEdgesG =
      4 * t * 2 ^ t := by
  classical
  set r := 2 ^ t
  set k := 4 * t * r
  have hr : 0 < r := Nat.two_pow_pos t
  have hdiv (ℓ u : ℕ) (hu : u < r) : (ℓ * r + u) / r = ℓ := by
    rw [Nat.mul_comm ℓ r, Nat.mul_add_div hr, Nat.div_eq_of_lt hu, Nat.add_zero]
  have hmod (ℓ u : ℕ) (hu : u < r) : (ℓ * r + u) % r = u := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu]
  let S := (Finset.univ : Finset (Fin k × Fin k)).filter
    fun p => p.1.val < p.2.val ∧ edgeAdj (benesEdgesG t r) p.1.val p.2.val
  let I := Fin (2 * t) × Fin r × Bool
  let toEdge : I → Fin k × Fin k := fun ⟨ℓ, u, b⟩ =>
    let w := if b then flipBit (benesBit t ℓ.val) u.val else u.val
    (⟨ℓ.val * r + u.val, by
      have h1 : ℓ.val + 1 ≤ 2 * t := ℓ.isLt
      have h2 : (ℓ.val + 1) * r ≤ 2 * t * r := Nat.mul_le_mul_right r h1
      have h3 : (ℓ.val + 1) * r = ℓ.val * r + r := by ring
      have h4 : 2 * t * r ≤ k := by dsimp [k]; nlinarith
      omega⟩,
     ⟨(ℓ.val + 1) * r + w, by
      have hw : w < r := by
        dsimp only [w]; split_ifs
        · exact flipBit_lt (benesBit_lt ℓ.isLt) u.isLt
        · exact u.isLt
      have h1 : ℓ.val + 2 ≤ 2 * t + 1 := by omega
      have h2 : (ℓ.val + 2) * r ≤ (2 * t + 1) * r := Nat.mul_le_mul_right r h1
      have h3 : (ℓ.val + 2) * r = (ℓ.val + 1) * r + r := by ring
      have h4 : (2 * t + 1) * r ≤ k := by dsimp [k]; nlinarith
      omega⟩)
  have hbij : Finset.card S = Fintype.card I := by
    symm
    refine Finset.card_bij (fun (q : I) _ => toEdge q) ?_ ?_ ?_
    · intro ⟨ℓ, u, b⟩ _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hw : (if b then flipBit (benesBit t ℓ.val) u.val else u.val) < r := by
        split_ifs
        · exact flipBit_lt (benesBit_lt ℓ.isLt) u.isLt
        · exact u.isLt
      refine ⟨by dsimp [toEdge]; have := u.isLt; rw [Nat.add_mul, Nat.one_mul]; omega, ?_⟩
      rw [edgeAdj_benesEdgesG_iff (toEdge (ℓ, u, b)).1.isLt (toEdge (ℓ, u, b)).2.isLt]
      refine ⟨ℓ.val, ℓ.isLt, u.val, u.isLt, _, hw, ?_, Or.inl ⟨rfl, rfl⟩⟩
      cases b
      · exact BenesStep.refl _ _ _
      · exact BenesStep.flip _ _ _
    · intro ⟨ℓ₁, u₁, b₁⟩ _ ⟨ℓ₂, u₂, b₂⟩ _ heq
      have h1 : ℓ₁.val * r + u₁.val = ℓ₂.val * r + u₂.val :=
        congrArg (fun p : Fin k × Fin k => p.1.val) heq
      have h2 : (ℓ₁.val + 1) * r + (if b₁ then flipBit (benesBit t ℓ₁.val) u₁.val else u₁.val) =
          (ℓ₂.val + 1) * r + (if b₂ then flipBit (benesBit t ℓ₂.val) u₂.val else u₂.val) :=
        congrArg (fun p : Fin k × Fin k => p.2.val) heq
      have hℓ : ℓ₁ = ℓ₂ := Fin.ext (by rw [← hdiv ℓ₁.val u₁.val u₁.isLt, h1,
        hdiv ℓ₂.val u₂.val u₂.isLt])
      have hu : u₁ = u₂ := Fin.ext (by rw [← hmod ℓ₁.val u₁.val u₁.isLt, h1,
        hmod ℓ₂.val u₂.val u₂.isLt])
      subst hℓ hu
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂
        · rfl
        · exfalso
          have hneq := flipBit_ne (benesBit t ℓ₁.val) u₁.val
          simp only [Bool.false_eq_true, ↓reduceIte] at h2
          omega
        · exfalso
          have hneq := flipBit_ne (benesBit t ℓ₁.val) u₁.val
          simp only [Bool.false_eq_true, ↓reduceIte] at h2
          omega
        · rfl
      subst hb; rfl
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨hlt, hadj⟩ := hp
      rw [edgeAdj_benesEdgesG_iff p.1.isLt p.2.isLt] at hadj
      obtain ⟨ℓ, hℓ, u, hu, w, hw, hst, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hadj
      · rcases hst with hwu | hwu
        · refine ⟨(⟨ℓ, hℓ⟩, ⟨u, hu⟩, false), Finset.mem_univ _, ?_⟩
          exact Prod.ext (Fin.ext h1.symm)
            (Fin.ext (by simpa [toEdge, hwu] using h2.symm))
        · refine ⟨(⟨ℓ, hℓ⟩, ⟨u, hu⟩, true), Finset.mem_univ _, ?_⟩
          exact Prod.ext (Fin.ext h1.symm)
            (Fin.ext (by simpa [toEdge, hwu] using h2.symm))
      · exfalso; nlinarith
  change S.card = k
  rw [hbij]
  simp only [I, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, k]
  ring

/-- LSB-first bitmask encoding bits `f 0, ..., f (Δ - 1)` as a natural number `< 2 ^ Δ`. -/
@[expose] def maskOfBits : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | Δ + 1, f => 2 * maskOfBits Δ (fun s => f (s + 1)) + (f 0).toNat

/-- `maskOfBits Δ f < 2 ^ Δ`. -/
theorem maskOfBits_lt : ∀ (Δ : ℕ) (f : ℕ → Bool), maskOfBits Δ f < 2 ^ Δ
  | 0, _ => by simp [maskOfBits]
  | Δ + 1, f => by
    have ih := maskOfBits_lt Δ (fun s => f (s + 1))
    have hb : (f 0).toNat ≤ 1 := Bool.toNat_le _
    simp only [maskOfBits, pow_succ]
    omega

/-- Bit `s` of `maskOfBits Δ f` equals `f s` for every `s < Δ`. -/
theorem testBit_maskOfBits : ∀ (Δ : ℕ) (f : ℕ → Bool) {s : ℕ}, s < Δ →
    (maskOfBits Δ f).testBit s = f s
  | 0, _, _, hs => by omega
  | Δ + 1, f, 0, _ => by
    simp only [maskOfBits, Nat.testBit_zero]
    cases f 0 <;> simp
  | Δ + 1, f, s + 1, hs => by
    have ih := testBit_maskOfBits Δ (fun i => f (i + 1)) (s := s) (by omega)
    simp only [maskOfBits, Nat.testBit_succ]
    cases f 0
    · have hdiv : (2 * maskOfBits Δ (fun i => f (i + 1)) + 0) / 2 =
          maskOfBits Δ (fun i => f (i + 1)) := by omega
      simp only [Bool.toNat_false, hdiv, ih]
    · have hdiv : (2 * maskOfBits Δ (fun i => f (i + 1)) + 1) / 2 =
          maskOfBits Δ (fun i => f (i + 1)) := by omega
      simp only [Bool.toNat_true, hdiv, ih]

/-! ### Block partitioning, incidences, and slot assignment -/

/-- Block size `B = max 1 (max ⌈|ψ|/r⌉ ⌈numVars ψ / r⌉)` where `r` is read from `tbl`. -/
@[expose] def psiBlockSize (tbl : RoutingTable) (φ : CNF ℕ) : ℕ :=
  let r := (tbl.2.headD ([], [])).1.length
  if r = 0 then 1
  else
    let ψ := toThreeOccurrenceDense φ
    max 1 (max ((ψ.length + r - 1) / r) ((ψ.numVars + r - 1) / r))

/-- List of all literal incidences `((clauseIdx, cappedVar), polarity)` of `ψ`.
Variables are capped by `ψ.numVars` so every coordinate is unary-bounded; on dense formulas
`toThreeOccurrenceDense φ` every occurring variable satisfies `v < ψ.numVars`. -/
@[expose] def psiIncidences (ψ : CNF ℕ) : List ((ℕ × ℕ) × Bool) :=
  let nv := ψ.numVars
  (List.range ψ.length).flatMap fun c =>
    (ψ.getD c []).map fun lit => ((c, min lit.1 nv), lit.2)

/-- Flat `r × r` demand matrix counting incidences between clause block `i` and
variable block `j`. -/
@[expose] def psiDemandMat (r B : ℕ) (incs : List ((ℕ × ℕ) × Bool)) : List ℕ :=
  (List.range (r * r)).map fun idx =>
    (incs.filter fun e => decide (e.1.1 / B = idx / r ∧ e.1.2 / B = idx % r)).length

/-- Expand a Birkhoff–von Neumann weighted decomposition into a flat list of `≤ Δ` routing entries
(capping each multiplicity by `Δ` for polynomial-time safety on arbitrary inputs). -/
@[expose] def psiExpandSlots (Δ : ℕ) (decomp : List (ℕ × RoutingEntry)) : List RoutingEntry :=
  decomp.flatMap fun p => List.replicate (min p.1 Δ) p.2

/-- Assign each incidence index `idx < incs.length` a routing slot `< slots.length`. -/
@[expose] def psiAssignSlots (r B : ℕ) (incs : List ((ℕ × ℕ) × Bool))
    (slots : List RoutingEntry) : List ℕ :=
  (List.range incs.length).map fun idx =>
    let e := incs.getD idx ((0, 0), false)
    let i := e.1.1 / B
    let j := e.1.2 / B
    let ord := ((incs.take idx).filter fun e' =>
      decide (e'.1.1 / B = i ∧ e'.1.2 / B = j)).length
    let cellSlots := (List.range slots.length).filter fun s =>
      decide ((slots.getD s ([], [])).1.getD i r = j)
    cellSlots.getD ord 0

/-- Layer-`0` clause satisfaction check on a `Δ`-bit mask at clause block `i`. -/
@[expose] def maskValidLayer0 (B numClauses : ℕ) (incs : List ((ℕ × ℕ) × Bool))
    (incSlots : List ℕ) (i mask : ℕ) : Bool :=
  ((List.range numClauses).filter fun c => decide (c / B = i)).all fun c =>
    (List.range incs.length).any fun idx =>
      decide ((incs.getD idx ((0, 0), false)).1.1 = c) &&
      (mask.testBit (incSlots.getD idx 0) == (incs.getD idx ((0, 0), false)).2)

/-- Layer-`2t` variable consistency check on a `Δ`-bit mask at variable block `j`:
all incidences referring to the same variable in block `j` must agree on their bit in `mask`. -/
@[expose] def maskValidLayerLast (B : ℕ) (incs : List ((ℕ × ℕ) × Bool))
    (incSlots : List ℕ) (j mask : ℕ) : Bool :=
  (List.range incs.length).all fun idx₁ =>
    let e₁ := incs.getD idx₁ ((0, 0), false)
    !decide (e₁.1.2 / B = j) ||
    (List.range incs.length).all fun idx₂ =>
      let e₂ := incs.getD idx₂ ((0, 0), false)
      !decide (e₂.1.2 = e₁.1.2) ||
      (mask.testBit (incSlots.getD idx₁ 0) == mask.testBit (incSlots.getD idx₂ 0))

/-- Edge compatibility between `(ℓ, u, mask₁)` and `(ℓ + 1, w, mask₂)`: every slot whose wire
moves from `(ℓ, u)` to `(ℓ + 1, w)` carries the same bit in `mask₁` and `mask₂`. -/
@[expose] def edgeCompat (r : ℕ) (slots : List RoutingEntry) (ℓ u w mask₁ mask₂ : ℕ) : Bool :=
  (List.range slots.length).all fun s =>
    let e := slots.getD s ([], [])
    !((List.range r).any fun i =>
      decide ((e.2.getD i []).getD ℓ r = u ∧ (e.2.getD i []).getD (ℓ + 1) r = w)) ||
    (mask₁.testBit s == mask₂.testBit s)

/-- Build the host-graph edge list of `H` for a single Beneš edge `(ℓ, u) → (ℓ + 1, w)`. -/
@[expose] def benesHostEdgesStep (t r B numClauses bound : ℕ) (incs : List ((ℕ × ℕ) × Bool))
    (slots : List RoutingEntry) (incSlots : List ℕ) (ℓ u w : ℕ) : List (ℕ × ℕ) :=
  (List.range bound).flatMap fun m₁ =>
    if !decide (ℓ = 0) || maskValidLayer0 B numClauses incs incSlots u m₁ then
      ((List.range bound).filter fun m₂ =>
        (!decide (ℓ + 1 = 2 * t) || maskValidLayerLast B incs incSlots w m₂) &&
        edgeCompat r slots ℓ u w m₁ m₂).map fun m₂ =>
          ((ℓ * r + u) * bound + m₁, ((ℓ + 1) * r + w) * bound + m₂)
    else []

/-- Complete host-graph edge list of `H`. -/
@[expose] def benesHostEdgesH (t r B numClauses bound : ℕ) (incs : List ((ℕ × ℕ) × Bool))
    (slots : List RoutingEntry) (incSlots : List ℕ) : List (ℕ × ℕ) :=
  (List.range (2 * t)).flatMap fun ℓ =>
    (List.range r).flatMap fun u =>
      benesHostEdgesStep t r B numClauses bound incs slots incSlots ℓ u u ++
      benesHostEdgesStep t r B numClauses bound incs slots incSlots ℓ u
        (flipBitCap r (benesBit t ℓ) u)

/-- Coloring list of `H`: each of the `(2t + 1) * r` Beneš vertices gets `bound` copies, and each
of the `(2t - 1) * r` isolated vertices gets `1` copy. -/
@[expose] def benesHostColor (t r bound : ℕ) : List ℕ :=
  ((List.range ((2 * t + 1) * r * bound)).map fun idx => idx / bound) ++
  ((List.range ((2 * t - 1) * r)).map fun d => (2 * t + 1) * r + d)

/-- Universal polynomial-time reduction `((tbl, φ), bound) ↦ PSIInstance`, where `bound` is
supplied in unary (instantiated with `bound = 2 ^ (3 * psiBlockSize tbl φ)` in `satToPSI`). -/
@[expose] def satToPSIOfBound (p : (RoutingTable × CNF ℕ) × ℕ) : PSIInstance :=
  let tbl := p.1.1
  let φ := p.1.2
  let bound := p.2
  let t := tbl.1
  let r := (tbl.2.headD ([], [])).1.length
  if !(φ.all fun c => decide (c.length ≤ 3)) || decide (t = 0) || decide (r = 0) ||
      decide (bound = 0) then
    ⟨4 * t * r, benesEdgesG t r, 0, [], []⟩
  else
    let ψ := toThreeOccurrenceDense φ
    let B := max 1 (max ((ψ.length + r - 1) / r) ((ψ.numVars + r - 1) / r))
    let Δ := 3 * B
    let incs := psiIncidences ψ
    let mat0 := psiDemandMat r B incs
    let mat := padMatrix r Δ mat0
    let decomp := decompMatrix r tbl.2 mat
    let slots := psiExpandSlots Δ decomp
    let incSlots := psiAssignSlots r B incs slots
    let n := (2 * t + 1) * r * bound + (2 * t - 1) * r
    ⟨4 * t * r, benesEdgesG t r, n,
      benesHostEdgesH t r B ψ.length bound incs slots incSlots,
      benesHostColor t r bound⟩

/-- The `3-SAT → PSI` reduction instantiated with `bound = 2 ^ (3 * psiBlockSize tbl φ)`. -/
@[expose] def satToPSI (tbl : RoutingTable) (φ : CNF ℕ) : PSIInstance :=
  satToPSIOfBound ((tbl, φ), 2 ^ (3 * psiBlockSize tbl φ))

/-! ### Structural properties and size bounds of `satToPSI` -/

/-- For any valid `RoutingTable`, the head permutation length equals `2 ^ tbl.1`. -/
theorem validRoutingTable_head_len {tbl : RoutingTable} (htbl : ValidRoutingTable tbl) :
    (tbl.2.headD ([], [])).1.length = 2 ^ tbl.1 := by
  obtain ⟨e, he, _⟩ := htbl.2.2 (Equiv.refl _)
  cases hl : tbl.2 with
  | nil => simp [hl] at he
  | cons a rest =>
    have ha : a ∈ tbl.2 := by simp [hl]
    exact (htbl.2.1 a ha).1

/-- Block size bound on width-`≤ 3` formulas: `psiBlockSize tbl φ ≤ 4 * φ.length / 2^tbl.1 + 1`. -/
theorem psiBlockSize_le {tbl : RoutingTable} (htbl : ValidRoutingTable tbl) {φ : CNF ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ 3) :
    psiBlockSize tbl φ ≤ 4 * φ.length / 2 ^ tbl.1 + 1 := by
  have hr_eq := validRoutingTable_head_len htbl
  have hr : 0 < 2 ^ tbl.1 := Nat.two_pow_pos tbl.1
  unfold psiBlockSize
  simp only [hr_eq, hr.ne', ↓reduceIte]
  have hcl : (toThreeOccurrenceDense φ).length ≤ 4 * φ.length :=
    length_toThreeOccurrenceDense_le_mul_length hw
  have hnv : (toThreeOccurrenceDense φ).numVars ≤ 3 * φ.length :=
    numVars_toThreeOccurrenceDense_le_mul_length hw
  have hdiv_le (a : ℕ) (ha : a ≤ 4 * φ.length) :
      (a + 2 ^ tbl.1 - 1) / 2 ^ tbl.1 ≤ 4 * φ.length / 2 ^ tbl.1 + 1 := by
    have h1 : a + 2 ^ tbl.1 - 1 ≤ 4 * φ.length + 2 ^ tbl.1 := by omega
    have h2 := Nat.div_le_div_right (c := 2 ^ tbl.1) h1
    rwa [Nat.add_div_right _ hr] at h2
  exact max_le (Nat.le_add_left 1 _) (max_le (hdiv_le _ hcl) (hdiv_le _ (by omega)))

/-- Exact vertex count of `G` in `satToPSI`: `k = 4 * tbl.1 * 2 ^ tbl.1`. -/
theorem satToPSI_k_eq {tbl : RoutingTable} (htbl : ValidRoutingTable tbl) (φ : CNF ℕ) :
    (satToPSI tbl φ).k = 4 * tbl.1 * 2 ^ tbl.1 := by
  unfold satToPSI satToPSIOfBound
  dsimp only
  rw [validRoutingTable_head_len htbl]
  split_ifs <;> rfl

/-- Exact undirected edge count of `G` in `satToPSI`: `numEdgesG = 4 * tbl.1 * 2 ^ tbl.1`. -/
theorem satToPSI_numEdgesG_eq {tbl : RoutingTable} (htbl : ValidRoutingTable tbl) (φ : CNF ℕ) :
    (satToPSI tbl φ).numEdgesG = 4 * tbl.1 * 2 ^ tbl.1 := by
  unfold satToPSI satToPSIOfBound
  dsimp only
  rw [validRoutingTable_head_len htbl]
  split_ifs <;> exact numEdgesG_benesEdgesG _ _

/-- Host graph vertex bound: `n ≤ (4 * tbl.1 * 2 ^ tbl.1) * 2 ^ (3 * psiBlockSize tbl φ)`. -/
theorem satToPSI_n_le {tbl : RoutingTable} (htbl : ValidRoutingTable tbl) (φ : CNF ℕ) :
    (satToPSI tbl φ).n ≤ (4 * tbl.1 * 2 ^ tbl.1) * 2 ^ (3 * psiBlockSize tbl φ) := by
  unfold satToPSI satToPSIOfBound
  dsimp only
  rw [validRoutingTable_head_len htbl]
  have ht := htbl.1
  have h1 : 1 ≤ 2 ^ (3 * psiBlockSize tbl φ) := Nat.one_le_two_pow
  split_ifs
  · exact Nat.zero_le _
  · dsimp only
    have hsum : (2 * tbl.1 + 1) * 2 ^ tbl.1 + (2 * tbl.1 - 1) * 2 ^ tbl.1 =
        4 * tbl.1 * 2 ^ tbl.1 := by
      have : (2 * tbl.1 + 1) + (2 * tbl.1 - 1) = 4 * tbl.1 := by omega
      rw [← Nat.add_mul, this]
    have hmul : (2 * tbl.1 - 1) * 2 ^ tbl.1 ≤
        (2 * tbl.1 - 1) * 2 ^ tbl.1 * 2 ^ (3 * psiBlockSize tbl φ) :=
      Nat.le_mul_of_pos_right _ (by omega)
    calc (2 * tbl.1 + 1) * 2 ^ tbl.1 * 2 ^ (3 * psiBlockSize tbl φ) +
            (2 * tbl.1 - 1) * 2 ^ tbl.1
        ≤ (2 * tbl.1 + 1) * 2 ^ tbl.1 * 2 ^ (3 * psiBlockSize tbl φ) +
            (2 * tbl.1 - 1) * 2 ^ tbl.1 * 2 ^ (3 * psiBlockSize tbl φ) :=
          Nat.add_le_add_left hmul _
      _ = ((2 * tbl.1 + 1) * 2 ^ tbl.1 + (2 * tbl.1 - 1) * 2 ^ tbl.1) *
            2 ^ (3 * psiBlockSize tbl φ) := (Nat.add_mul _ _ _).symm
      _ = (4 * tbl.1 * 2 ^ tbl.1) * 2 ^ (3 * psiBlockSize tbl φ) := by rw [hsum]

/-! ### Semantic API lemmas for `PSIReduction` components -/

/-- When the table's head permutation has length `0`, `psiBlockSize` returns `1`. -/
theorem psiBlockSize_of_head_zero {tbl : RoutingTable} {φ : CNF ℕ}
    (hr : (tbl.2.headD ([], [])).1.length = 0) :
    psiBlockSize tbl φ = 1 := by
  unfold psiBlockSize
  simp only [hr, ↓reduceIte]

/-- When the table's head permutation has positive length `r`, `psiBlockSize` computes
`max 1 (max ⌈|ψ|/r⌉ ⌈numVars ψ / r⌉)` on `ψ = toThreeOccurrenceDense φ`. -/
theorem psiBlockSize_of_head_pos {tbl : RoutingTable} {φ : CNF ℕ} {r : ℕ}
    (hr_eq : (tbl.2.headD ([], [])).1.length = r) (hr : r ≠ 0) :
    let ψ := toThreeOccurrenceDense φ
    psiBlockSize tbl φ =
      max 1 (max ((ψ.length + r - 1) / r) ((ψ.numVars + r - 1) / r)) := by
  unfold psiBlockSize
  simp only [hr_eq, hr, ↓reduceIte]

/-- Membership characterization for `psiIncidences` on dense formulas. -/
theorem psiIncidences_mem_iff (ψ : CNF ℕ)
    (hdense : ∀ c ∈ ψ, ∀ l ∈ c, l.1 < ψ.numVars) (e : (ℕ × ℕ) × Bool) :
    e ∈ psiIncidences ψ ↔
      ∃ c < ψ.length, (e.1.2, e.2) ∈ ψ.getD c [] ∧ e.1.1 = c := by
  simp only [psiIncidences, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨c, hc, ⟨v, b⟩, hlit, heq⟩
    have hcmem : ψ.getD c [] ∈ ψ := by
      rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc
    have hv : v < ψ.numVars := hdense _ hcmem (v, b) hlit
    rw [Nat.min_eq_left hv.le] at heq
    rcases e with ⟨⟨ec, ev⟩, eb⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨c, hc, hlit, rfl⟩
  · rintro ⟨c, hc, hlit, hec⟩
    have hcmem : ψ.getD c [] ∈ ψ := by
      rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc
    have hv : e.1.2 < ψ.numVars := hdense _ hcmem (e.1.2, e.2) hlit
    refine ⟨c, hc, (e.1.2, e.2), hlit, ?_⟩
    rcases e with ⟨⟨ec, ev⟩, eb⟩
    dsimp only at hec hv ⊢
    rw [Nat.min_eq_left hv.le, hec]

/-- Number of incidences in `psiIncidences ψ` belonging to clause index `c`. -/
theorem psiIncidences_filter_clause_length (ψ : CNF ℕ) (c : ℕ) :
    ((psiIncidences ψ).filter fun e => decide (e.1.1 = c)).length =
      if c < ψ.length then (ψ.getD c []).length else 0 := by
  have hstep (k : ℕ) :
      (((ψ.getD k []).map fun lit => ((k, min lit.1 ψ.numVars), lit.2)).filter
        fun e => decide (e.1.1 = c)).length =
      if k = c then (ψ.getD k []).length else 0 := by
    split_ifs with hkc
    · subst hkc
      rw [List.filter_eq_self.mpr ?_, List.length_map]
      intro x hx
      rcases List.mem_map.mp hx with ⟨lit, _, rfl⟩
      simp
    · rw [List.filter_eq_nil_iff.mpr ?_, List.length_nil]
      intro x hx
      rcases List.mem_map.mp hx with ⟨lit, _, rfl⟩
      simp [hkc]
  have haux : ∀ n : ℕ, (((List.range n).flatMap fun k =>
      (ψ.getD k []).map fun lit => ((k, min lit.1 ψ.numVars), lit.2)).filter
      fun e => decide (e.1.1 = c)).length =
      if c < n then (ψ.getD c []).length else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.filter_append,
        List.length_append, ih, hstep n]
      by_cases hlt : c < n
      · have hne : n ≠ c := by omega
        have hlt' : c < n + 1 := by omega
        simp [hlt, hne, hlt']
      · by_cases heq : n = c
        · subst heq
          simp
        · have hnot' : ¬(c < n + 1) := by omega
          simp [hlt, heq, hnot']
  exact haux ψ.length

/-- Length of `psiDemandMat r B incs` is `r * r`. -/
@[simp] theorem psiDemandMat_length (r B : ℕ) (incs : List ((ℕ × ℕ) × Bool)) :
    (psiDemandMat r B incs).length = r * r := by
  simp [psiDemandMat]

/-- Entry `(i, j)` of `psiDemandMat r B incs` counts incidences from block `i` to block `j`. -/
theorem psiDemandMat_getD {r B i j : ℕ} (hi : i < r) (hj : j < r)
    (incs : List ((ℕ × ℕ) × Bool)) :
    (psiDemandMat r B incs).getD (i * r + j) 0 =
      (incs.filter fun e => decide (e.1.1 / B = i ∧ e.1.2 / B = j)).length := by
  have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have hlt : i * r + j < r * r := by nlinarith
  have hdiv : (i * r + j) / r = i := by
    rw [Nat.mul_comm i r, Nat.mul_add_div hr, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (i * r + j) % r = j := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
  unfold psiDemandMat
  rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range, hdiv, hmod]

/-- Expanding an empty weighted decomposition yields the empty list. -/
@[simp] theorem psiExpandSlots_nil (Δ : ℕ) : psiExpandSlots Δ [] = [] := by
  simp [psiExpandSlots]

/-- Expanding a cons weighted decomposition prepends `min p.1 Δ` copies of `p.2`. -/
@[simp] theorem psiExpandSlots_cons (Δ : ℕ) (p : ℕ × RoutingEntry)
    (rest : List (ℕ × RoutingEntry)) :
    psiExpandSlots Δ (p :: rest) = List.replicate (min p.1 Δ) p.2 ++ psiExpandSlots Δ rest := by
  simp [psiExpandSlots]

/-- Length of `psiAssignSlots r B incs slots` equals `incs.length`. -/
@[simp] theorem psiAssignSlots_length (r B : ℕ) (incs : List ((ℕ × ℕ) × Bool))
    (slots : List RoutingEntry) :
    (psiAssignSlots r B incs slots).length = incs.length := by
  simp [psiAssignSlots]

/-- Slot assigned by `psiAssignSlots` to incidence `idx < incs.length`. -/
theorem psiAssignSlots_getD {r B idx : ℕ} {incs : List ((ℕ × ℕ) × Bool)}
    {slots : List RoutingEntry} (hidx : idx < incs.length) :
    (psiAssignSlots r B incs slots).getD idx 0 =
      let e := incs.getD idx ((0, 0), false)
      let i := e.1.1 / B
      let j := e.1.2 / B
      let ord := ((incs.take idx).filter fun e' =>
        decide (e'.1.1 / B = i ∧ e'.1.2 / B = j)).length
      let cellSlots := (List.range slots.length).filter fun s =>
        decide ((slots.getD s ([], [])).1.getD i r = j)
      cellSlots.getD ord 0 := by
  unfold psiAssignSlots
  rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]

/-- Semantic characterization of `maskValidLayer0`. -/
theorem maskValidLayer0_eq_true_iff {B numClauses i mask : ℕ}
    {incs : List ((ℕ × ℕ) × Bool)} {incSlots : List ℕ} :
    maskValidLayer0 B numClauses incs incSlots i mask = true ↔
      ∀ c < numClauses, c / B = i →
        ∃ idx < incs.length, (incs.getD idx ((0, 0), false)).1.1 = c ∧
          mask.testBit (incSlots.getD idx 0) = (incs.getD idx ((0, 0), false)).2 := by
  simp only [maskValidLayer0, List.all_eq_true, List.mem_filter, List.mem_range,
    decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, and_imp]

/-- Semantic characterization of `maskValidLayerLast`. -/
theorem maskValidLayerLast_eq_true_iff {B j mask : ℕ}
    {incs : List ((ℕ × ℕ) × Bool)} {incSlots : List ℕ} :
    maskValidLayerLast B incs incSlots j mask = true ↔
      ∀ idx₁ < incs.length, (incs.getD idx₁ ((0, 0), false)).1.2 / B = j →
        ∀ idx₂ < incs.length,
          (incs.getD idx₂ ((0, 0), false)).1.2 = (incs.getD idx₁ ((0, 0), false)).1.2 →
          mask.testBit (incSlots.getD idx₁ 0) = mask.testBit (incSlots.getD idx₂ 0) := by
  simp only [maskValidLayerLast, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
  constructor
  · intro h idx₁ h₁ hj idx₂ h₂ hv
    exact ((h idx₁ h₁).resolve_left (not_not.mpr hj) idx₂ h₂).resolve_left (not_not.mpr hv)
  · intro h idx₁ h₁
    by_cases hj : (incs.getD idx₁ ((0, 0), false)).1.2 / B = j
    · right
      intro idx₂ h₂
      by_cases hv : (incs.getD idx₂ ((0, 0), false)).1.2 = (incs.getD idx₁ ((0, 0), false)).1.2
      · exact Or.inr (h idx₁ h₁ hj idx₂ h₂ hv)
      · exact Or.inl hv
    · exact Or.inl hj

/-- Semantic characterization of `edgeCompat`. -/
theorem edgeCompat_eq_true_iff {r ℓ u w mask₁ mask₂ : ℕ} {slots : List RoutingEntry} :
    edgeCompat r slots ℓ u w mask₁ mask₂ = true ↔
      ∀ s < slots.length,
        (∃ i < r, ((slots.getD s ([], [])).2.getD i []).getD ℓ r = u ∧
          ((slots.getD s ([], [])).2.getD i []).getD (ℓ + 1) r = w) →
        mask₁.testBit s = mask₂.testBit s := by
  simp only [edgeCompat, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_false, decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h s hs ⟨i, hi, hu, hw⟩
    rcases h s hs with hno | heq
    · exact (hno i hi ⟨hu, hw⟩).elim
    · exact heq
  · intro h s hs
    by_cases hmv : ∃ i < r,
        ((slots.getD s ([], [])).2.getD i []).getD ℓ r = u ∧
        ((slots.getD s ([], [])).2.getD i []).getD (ℓ + 1) r = w
    · exact Or.inr (h s hs hmv)
    · exact Or.inl fun i hi hp => hmv ⟨i, hi, hp⟩

/-- Membership characterization for `benesHostEdgesStep`. -/
theorem mem_benesHostEdgesStep_iff {t r B numClauses bound : ℕ}
    {incs : List ((ℕ × ℕ) × Bool)} {slots : List RoutingEntry} {incSlots : List ℕ}
    (ℓ u w a b : ℕ) :
    (a, b) ∈ benesHostEdgesStep t r B numClauses bound incs slots incSlots ℓ u w ↔
      ∃ x₁ < bound, ∃ x₂ < bound,
        (ℓ = 0 → maskValidLayer0 B numClauses incs incSlots u x₁ = true) ∧
        (ℓ + 1 = 2 * t → maskValidLayerLast B incs incSlots w x₂ = true) ∧
        edgeCompat r slots ℓ u w x₁ x₂ = true ∧
        a = (ℓ * r + u) * bound + x₁ ∧ b = ((ℓ + 1) * r + w) * bound + x₂ := by
  unfold benesHostEdgesStep
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨x₁, hx₁, hmem⟩
    split_ifs at hmem with h0
    · simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, Prod.mk.injEq] at hmem
      obtain ⟨x₂, ⟨hx₂, ⟨hlast, hcomp⟩⟩, ha, hb⟩ := hmem
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h0
      refine ⟨x₁, hx₁, x₂, hx₂, fun h => h0.resolve_left (not_not.mpr h),
        fun h => hlast.resolve_left (not_not.mpr h), hcomp, ha.symm, hb.symm⟩
    · simp at hmem
  · rintro ⟨x₁, hx₁, x₂, hx₂, h0, hlast, hcomp, rfl, rfl⟩
    refine ⟨x₁, hx₁, ?_⟩
    have h0b : (!decide (ℓ = 0) || maskValidLayer0 B numClauses incs incSlots u x₁) = true := by
      by_cases h : ℓ = 0
      · simp [h, h0 h]
      · simp [h]
    have hlb : (!decide (ℓ + 1 = 2 * t) || maskValidLayerLast B incs incSlots w x₂) = true := by
      by_cases h : ℓ + 1 = 2 * t
      · simp [h, hlast h]
      · simp [h]
    simp only [h0b, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true]
    exact ⟨x₂, ⟨hx₂, hlb, hcomp⟩, rfl⟩

/-- Directed edge membership in `benesHostEdgesH` on Beneš vertices. -/
theorem mem_benesHostEdgesH_iff {t B numClauses bound : ℕ} (hbound : 0 < bound)
    (incs : List ((ℕ × ℕ) × Bool)) (slots : List RoutingEntry) (incSlots : List ℕ)
    {ℓa ℓb ua ub ma mb : ℕ} (hua : ua < 2 ^ t) (hub : ub < 2 ^ t)
    (hma : ma < bound) (hmb : mb < bound) :
    ((ℓa * 2 ^ t + ua) * bound + ma, (ℓb * 2 ^ t + ub) * bound + mb) ∈
      benesHostEdgesH t (2 ^ t) B numClauses bound incs slots incSlots ↔
      ℓa < 2 * t ∧ ℓb = ℓa + 1 ∧ BenesStep t ℓa ua ub ∧
        (ℓa = 0 → maskValidLayer0 B numClauses incs incSlots ua ma = true) ∧
        (ℓa + 1 = 2 * t → maskValidLayerLast B incs incSlots ub mb = true) ∧
        edgeCompat (2 ^ t) slots ℓa ua ub ma mb = true := by
  set r := 2 ^ t
  have hr : 0 < r := Nat.two_pow_pos t
  have hdiv_b (v m : ℕ) (hm : m < bound) : (v * bound + m) / bound = v := by
    rw [Nat.mul_comm v bound, Nat.mul_add_div hbound, Nat.div_eq_of_lt hm, Nat.add_zero]
  have hmod_b (v m : ℕ) (hm : m < bound) : (v * bound + m) % bound = m := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hm]
  have hdiv_r (ℓ u : ℕ) (hu : u < r) : (ℓ * r + u) / r = ℓ := by
    rw [Nat.mul_comm ℓ r, Nat.mul_add_div hr, Nat.div_eq_of_lt hu, Nat.add_zero]
  have hmod_r (ℓ u : ℕ) (hu : u < r) : (ℓ * r + u) % r = u := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu]
  unfold benesHostEdgesH
  simp only [List.mem_flatMap, List.mem_range, List.mem_append, mem_benesHostEdgesStep_iff]
  constructor
  · rintro ⟨ℓ, hℓ, u, hu, hcase⟩
    have hbt : benesBit t ℓ < t := benesBit_lt hℓ
    have hpow : 2 ^ benesBit t ℓ ≤ r := Nat.pow_le_pow_right (by omega) hbt.le
    rw [flipBitCap_eq hpow] at hcase
    rcases hcase with ⟨x₁, hx₁, x₂, hx₂, h0, hlast, hcomp, ha, hb⟩ |
      ⟨x₁, hx₁, x₂, hx₂, h0, hlast, hcomp, ha, hb⟩
    · have hma' : ma = x₁ := by
        rw [← hmod_b (ℓa * r + ua) ma hma, ha, hmod_b (ℓ * r + u) x₁ hx₁]
      have hmb' : mb = x₂ := by
        rw [← hmod_b (ℓb * r + ub) mb hmb, hb, hmod_b ((ℓ + 1) * r + u) x₂ hx₂]
      have hva : ℓa * r + ua = ℓ * r + u := by
        rw [← hdiv_b (ℓa * r + ua) ma hma, ha, hdiv_b (ℓ * r + u) x₁ hx₁]
      have hvb : ℓb * r + ub = (ℓ + 1) * r + u := by
        rw [← hdiv_b (ℓb * r + ub) mb hmb, hb, hdiv_b ((ℓ + 1) * r + u) x₂ hx₂]
      have hℓa' : ℓa = ℓ := by rw [← hdiv_r ℓa ua hua, hva, hdiv_r ℓ u hu]
      have hua' : ua = u := by rw [← hmod_r ℓa ua hua, hva, hmod_r ℓ u hu]
      have hℓb' : ℓb = ℓ + 1 := by rw [← hdiv_r ℓb ub hub, hvb, hdiv_r (ℓ + 1) u hu]
      have hub' : ub = u := by rw [← hmod_r ℓb ub hub, hvb, hmod_r (ℓ + 1) u hu]
      subst hma' hmb' hℓa' hua' hℓb' hub'
      exact ⟨hℓ, rfl, BenesStep.refl _ _ _, h0, hlast, hcomp⟩
    · have hwf : flipBit (benesBit t ℓ) u < r := flipBit_lt hbt hu
      have hma' : ma = x₁ := by
        rw [← hmod_b (ℓa * r + ua) ma hma, ha, hmod_b (ℓ * r + u) x₁ hx₁]
      have hmb' : mb = x₂ := by
        rw [← hmod_b (ℓb * r + ub) mb hmb, hb,
          hmod_b ((ℓ + 1) * r + flipBit (benesBit t ℓ) u) x₂ hx₂]
      have hva : ℓa * r + ua = ℓ * r + u := by
        rw [← hdiv_b (ℓa * r + ua) ma hma, ha, hdiv_b (ℓ * r + u) x₁ hx₁]
      have hvb : ℓb * r + ub = (ℓ + 1) * r + flipBit (benesBit t ℓ) u := by
        rw [← hdiv_b (ℓb * r + ub) mb hmb, hb,
          hdiv_b ((ℓ + 1) * r + flipBit (benesBit t ℓ) u) x₂ hx₂]
      have hℓa' : ℓa = ℓ := by rw [← hdiv_r ℓa ua hua, hva, hdiv_r ℓ u hu]
      have hua' : ua = u := by rw [← hmod_r ℓa ua hua, hva, hmod_r ℓ u hu]
      have hℓb' : ℓb = ℓ + 1 := by rw [← hdiv_r ℓb ub hub, hvb, hdiv_r (ℓ + 1) _ hwf]
      have hub' : ub = flipBit (benesBit t ℓ) u := by
        rw [← hmod_r ℓb ub hub, hvb, hmod_r (ℓ + 1) _ hwf]
      subst hma' hmb' hℓa' hua' hℓb' hub'
      exact ⟨hℓ, rfl, BenesStep.flip _ _ _, h0, hlast, hcomp⟩
  · rintro ⟨hℓ, rfl, hst, h0, hlast, hcomp⟩
    have hbt : benesBit t ℓa < t := benesBit_lt hℓ
    have hpow : 2 ^ benesBit t ℓa ≤ r := Nat.pow_le_pow_right (by omega) hbt.le
    refine ⟨ℓa, hℓ, ua, hua, ?_⟩
    rcases hst with rfl | rfl
    · exact Or.inl ⟨ma, hma, mb, hmb, h0, hlast, hcomp, rfl, rfl⟩
    · right; rw [flipBitCap_eq hpow]
      exact ⟨ma, hma, mb, hmb, h0, hlast, hcomp, rfl, rfl⟩

/-- Entry `x` of `benesHostColor t r bound` on valid host vertices. -/
theorem benesHostColor_getD {t r bound x : ℕ}
    (hx : x < (2 * t + 1) * r * bound + (2 * t - 1) * r) :
    (benesHostColor t r bound).getD x (4 * t * r) =
      if x < (2 * t + 1) * r * bound then x / bound
      else (2 * t + 1) * r + (x - (2 * t + 1) * r * bound) := by
  unfold benesHostColor
  have hlen1 : ((List.range ((2 * t + 1) * r * bound)).map (· / bound)).length =
      (2 * t + 1) * r * bound := by simp
  have hlen_tot : (((List.range ((2 * t + 1) * r * bound)).map (· / bound)) ++
      ((List.range ((2 * t - 1) * r)).map fun d => (2 * t + 1) * r + d)).length =
      (2 * t + 1) * r * bound + (2 * t - 1) * r := by simp
  rw [List.getD_eq_getElem _ _ (by rw [hlen_tot]; exact hx)]
  split_ifs with hlt
  · rw [List.getElem_append_left (by rw [hlen1]; exact hlt), List.getElem_map, List.getElem_range]
  · rw [List.getElem_append_right (by rw [hlen1]; omega)]
    simp only [hlen1, List.getElem_map, List.getElem_range]

/-- Explicit expansion of `satToPSI tbl φ` when `tbl` is valid and `φ` has clause width `≤ 3`. -/
theorem satToPSI_eq_of_valid {tbl : RoutingTable} (htbl : ValidRoutingTable tbl) {φ : CNF ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ 3) :
    let t := tbl.1
    let r := 2 ^ t
    let ψ := toThreeOccurrenceDense φ
    let B := max 1 (max ((ψ.length + r - 1) / r) ((ψ.numVars + r - 1) / r))
    let Δ := 3 * B
    let bound := 2 ^ Δ
    let incs := psiIncidences ψ
    let mat0 := psiDemandMat r B incs
    let mat := padMatrix r Δ mat0
    let decomp := decompMatrix r tbl.2 mat
    let slots := psiExpandSlots Δ decomp
    let incSlots := psiAssignSlots r B incs slots
    let n := (2 * t + 1) * r * bound + (2 * t - 1) * r
    satToPSI tbl φ =
      ⟨4 * t * r, benesEdgesG t r, n,
        benesHostEdgesH t r B ψ.length bound incs slots incSlots,
        benesHostColor t r bound⟩ := by
  have ht : 1 ≤ tbl.1 := htbl.1
  have hr : 0 < 2 ^ tbl.1 := Nat.two_pow_pos tbl.1
  have hr_eq : (tbl.2.headD ([], [])).1.length = 2 ^ tbl.1 := validRoutingTable_head_len htbl
  have hwall : (φ.all fun c => decide (c.length ≤ 3)) = true := by
    simpa [List.all_eq_true] using hw
  have hB_eq := psiBlockSize_of_head_pos hr_eq hr.ne' (φ := φ)
  have hcond : (!(φ.all fun c => decide (c.length ≤ 3)) || decide (tbl.1 = 0) ||
      decide (2 ^ tbl.1 = 0) ||
      decide (2 ^ (3 * max 1 (max (((toThreeOccurrenceDense φ).length + 2 ^ tbl.1 - 1) /
        2 ^ tbl.1) (((toThreeOccurrenceDense φ).numVars + 2 ^ tbl.1 - 1) / 2 ^ tbl.1))) = 0)) =
      false := by
    simp [hwall, Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one ht)]
  unfold satToPSI satToPSIOfBound
  dsimp only
  rw [hB_eq, hr_eq]
  change (if (!(φ.all fun c => decide (c.length ≤ 3)) || decide (tbl.1 = 0) ||
      decide (2 ^ tbl.1 = 0) || decide (_ = 0)) = true then _ else _) = _
  rw [hcond]
  rfl

/-- Explicit fallback value of `satToPSI tbl φ` when `φ` has a clause of width `> 3`. -/
theorem satToPSI_eq_of_not_width {tbl : RoutingTable} (htbl : ValidRoutingTable tbl) {φ : CNF ℕ}
    (hw : ¬∀ c ∈ φ, c.length ≤ 3) :
    satToPSI tbl φ = ⟨4 * tbl.1 * 2 ^ tbl.1, benesEdgesG tbl.1 (2 ^ tbl.1), 0, [], []⟩ := by
  have hr_eq : (tbl.2.headD ([], [])).1.length = 2 ^ tbl.1 := validRoutingTable_head_len htbl
  have hwall : (φ.all fun c => decide (c.length ≤ 3)) = false := by
    simpa [List.all_eq_true] using hw
  unfold satToPSI satToPSIOfBound
  dsimp only
  rw [hr_eq, hwall]
  simp

end Papers.arxiv_2601_05166
