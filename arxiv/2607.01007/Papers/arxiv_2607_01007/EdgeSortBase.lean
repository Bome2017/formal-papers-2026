module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Máximo
   Pérez-López, Simon R. Tarnow, "Tighter Bounds for Wheeler Determinization", arXiv:2607.01007,
   https://arxiv.org/abs/2607.01007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01007.Wheeler
public import Papers.arxiv_2607_01007.ColoredRange
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Linear-Time Rank-Space Relabelling and Sorted CSR Construction

This module implements the `O(n + m)` Word-RAM preprocessing foundation for Lemma 2
(`EdgeDiscovery.lean`) and Theorem 1 (`Determinization.lean`): given the unsorted edge list of a
sorted Wheeler NFA `A` (over an arbitrary linearly ordered alphabet embedded into `ℕ`), two stable
counting sorts (by head vertex `v`, then linear-scan rank-space relabelling `a ↦ a' ∈ [0, σ_eff)`
recording `origLabel[a']`, then stable counting sort by tail vertex `u`) produce a `(u, a', v)`-
sorted compressed sparse row representation `(outOff, L, Head, origLabel)` in `O(n + m)` time and
space.

## Main definitions

* `Papers.arxiv_2607_01007.EdgeListEncodes`: flat input edge list encoding of `A`.
* `Papers.arxiv_2607_01007.CSREncodes`: `(u, a', v)`-sorted CSR + rank-space invariant.
* `Papers.arxiv_2607_01007.edSpace`: total workspace size `3 * n + 35 * m + 32` words for
  edge discovery.
* `Papers.arxiv_2607_01007.edBuildCSRCode`: Word-RAM `O(n + m)` rank-space & CSR builder.

## Main results

* `Papers.arxiv_2607_01007.edBuildCSRCode_spec`: builds `CSREncodes` in `O(n + m)` instructions.
* `Papers.arxiv_2607_01007.csr_first_last_eq_stepSet`: proves that for any Wheeler NFA `A` and
  vertex interval `[i, j]`, the first and last occurrences of any rank-space label `a'` in
  `L[outOff[i] .. outOff[j + 1] - 1]` yield the exact interval `A.stepSet [i, j] (origLabel[a'])`.
-/

public section

namespace Papers.arxiv_2607_01007

open Cslib.WordRAM

/-! ### Edge list encoding, workspace layout, and sorted CSR invariant -/

/-- Flat input edge list of length `m` at `eBase` (storing `(u, v, code a)` at `eBase + 3*k`)
encoding the edge relation of `A : Automaton (Fin n) α` via an order embedding `code : α ↪o ℕ`. -/
@[expose]
def EdgeListEncodes {n : ℕ} {α : Type*} [LinearOrder α]
    (A : Automaton (Fin n) α) (code : α ↪o ℕ) (m eBase : ℕ) (mem : ℕ → ℕ) : Prop :=
  (∀ k < m, ∃ (u v : Fin n) (a : α),
    mem (eBase + 3 * k) = u.val ∧ mem (eBase + 3 * k + 1) = v.val ∧
    mem (eBase + 3 * k + 2) = code a ∧ (u, v, a) ∈ A.edges) ∧
  (∀ k₁ k₂, k₁ < m → k₂ < m →
    mem (eBase + 3 * k₁) = mem (eBase + 3 * k₂) →
    mem (eBase + 3 * k₁ + 1) = mem (eBase + 3 * k₂ + 1) →
    mem (eBase + 3 * k₁ + 2) = mem (eBase + 3 * k₂ + 2) → k₁ = k₂) ∧
  (∀ (u v : Fin n) (a : α), (u, v, a) ∈ A.edges →
    ∃ k < m, mem (eBase + 3 * k) = u.val ∧ mem (eBase + 3 * k + 1) = v.val ∧
      mem (eBase + 3 * k + 2) = code a)

/-- Base address storing the effective alphabet size `σEff`. -/
abbrev edSigmaAddr (eb : ℕ) : ℕ := eb
/-- Base address of CSR out-edge offset array `outOff[0..n]`. -/
abbrev edOutOffAddr (eb : ℕ) : ℕ := eb + 1
/-- Base address of rank-space edge label array `L[0..m)`. -/
abbrev edLAddr (eb n : ℕ) : ℕ := eb + n + 2
/-- Base address of CSR edge head-vertex array `Head[0..m)`. -/
abbrev edHeadAddr (eb n m : ℕ) : ℕ := eb + n + m + 2
/-- Base address of rank-to-original label code array `Orig[0..σEff)`. -/
abbrev edOrigAddr (eb n m : ℕ) : ℕ := eb + n + 2 * m + 2
/-- Base address of edge-discovery output label queue `Q[0..occ)`. -/
abbrev edQAddr (eb n m : ℕ) : ℕ := eb + n + 3 * m + 2
/-- Base address of discovered lower-endpoint table `Elo[0..σEff)`. -/
abbrev edEloAddr (eb n m : ℕ) : ℕ := eb + n + 4 * m + 2
/-- Base address of discovered upper-endpoint table `Ehi[0..σEff)`. -/
abbrev edEhiAddr (eb n m : ℕ) : ℕ := eb + n + 5 * m + 2
/-- Base address of temporary CRQ output buffer `tmpOut[0..m)`. -/
abbrev edTmpOutAddr (eb n m : ℕ) : ℕ := eb + n + 6 * m + 2
/-- Base address of first-occurrence CRQ structure on `L`. -/
abbrev edCrqFirstAddr (eb n m : ℕ) : ℕ := eb + n + 7 * m + 2
/-- Base address of last-occurrence CRQ structure on `L`. -/
abbrev edCrqLastAddr (eb n m : ℕ) : ℕ := eb + n + 19 * m + 9
/-- Base address of counting-sort histogram array `cnt[0..n)`. -/
abbrev edCntAddr (eb n m : ℕ) : ℕ := eb + n + 31 * m + 16
/-- Base address of counting-sort write-cursor array `pos[0..n)`. -/
abbrev edPosAddr (eb n m : ℕ) : ℕ := eb + 2 * n + 31 * m + 16
/-- Base address of radix-sort temporary tail array `tmpU[0..m)`. -/
abbrev edTmpUAddr (eb n m : ℕ) : ℕ := eb + 3 * n + 31 * m + 16
/-- Base address of radix-sort temporary head array `tmpV[0..m)`. -/
abbrev edTmpVAddr (eb n m : ℕ) : ℕ := eb + 3 * n + 32 * m + 16
/-- Base address of radix-sort temporary original-label array `tmpA[0..m)`. -/
abbrev edTmpAAddr (eb n m : ℕ) : ℕ := eb + 3 * n + 33 * m + 16
/-- Base address of radix-sort temporary rank-label array `tmpR[0..m)`. -/
abbrev edTmpRAddr (eb n m : ℕ) : ℕ := eb + 3 * n + 34 * m + 16
/-- Total word footprint of the edge-discovery workspace for `n` vertices and `m` edges. -/
abbrev edSpace (n m : ℕ) : ℕ := 3 * n + 35 * m + 32

/-- `(u, a', v)`-sorted CSR + rank-space relabelling invariant at workspace `eb`. -/
structure CSREncodes {n : ℕ} {α : Type*} [LinearOrder α]
    (A : Automaton (Fin n) α) (code : α ↪o ℕ) (m eb : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Effective alphabet size `σEff` stored at `eb`. -/
  sigma_le : mem (edSigmaAddr eb) ≤ m
  sigma_pos : 1 ≤ m → 1 ≤ mem (edSigmaAddr eb)
  sigma_zero : m = 0 → mem (edSigmaAddr eb) = 0
  /-- CSR offset boundaries and monotonicity. -/
  off_zero : mem (edOutOffAddr eb) = 0
  off_end : mem (edOutOffAddr eb + n) = m
  off_mono : ∀ u < n, mem (edOutOffAddr eb + u) ≤ mem (edOutOffAddr eb + (u + 1))
  /-- Rank-space table `origLabel[0..σEff-1]` is strictly increasing and maps into `Set.range code`.
  -/
  orig_strict : ∀ r₁ r₂, r₁ < r₂ → r₂ < mem (edSigmaAddr eb) →
    mem (edOrigAddr eb n m + r₁) < mem (edOrigAddr eb n m + r₂)
  orig_mem : ∀ r < mem (edSigmaAddr eb), ∃ a : α, code a = mem (edOrigAddr eb n m + r)
  /-- Bounds on `L[e]` and `Head[e]`. -/
  L_lt : ∀ e < m, mem (edLAddr eb n + e) < mem (edSigmaAddr eb)
  Head_lt : ∀ e < m, mem (edHeadAddr eb n m + e) < n
  /-- Exact outgoing edges per vertex `u : Fin n`. -/
  edge_of_slot : ∀ (u : Fin n) (e : ℕ),
    mem (edOutOffAddr eb + u.val) ≤ e → e < mem (edOutOffAddr eb + (u.val + 1)) →
    ∃ (v : Fin n) (a : α), v.val = mem (edHeadAddr eb n m + e) ∧
      code a = mem (edOrigAddr eb n m + mem (edLAddr eb n + e)) ∧ (u, v, a) ∈ A.edges
  slot_of_edge : ∀ (u v : Fin n) (a : α), (u, v, a) ∈ A.edges →
    ∃ e, mem (edOutOffAddr eb + u.val) ≤ e ∧ e < mem (edOutOffAddr eb + (u.val + 1)) ∧
      mem (edOrigAddr eb n m + mem (edLAddr eb n + e)) = code a ∧
      mem (edHeadAddr eb n m + e) = v.val
  /-- Within each vertex `u`, outgoing edges are sorted by `(L[e], Head[e])`. -/
  sorted_within : ∀ u < n, ∀ e₁ e₂,
    mem (edOutOffAddr eb + u) ≤ e₁ → e₁ ≤ e₂ → e₂ < mem (edOutOffAddr eb + (u + 1)) →
    mem (edLAddr eb n + e₁) < mem (edLAddr eb n + e₂) ∨
      (mem (edLAddr eb n + e₁) = mem (edLAddr eb n + e₂) ∧
       mem (edHeadAddr eb n m + e₁) ≤ mem (edHeadAddr eb n m + e₂))

/-! ### Key Wheeler theorem: first/last occurrence in CSR equals `stepSet` interval -/

theorem csr_off_mono_le {n : ℕ} {α : Type*} [LinearOrder α]
    {A : Automaton (Fin n) α} {code : α ↪o ℕ} {m eb : ℕ} {mem : ℕ → ℕ}
    (hcsr : CSREncodes A code m eb mem) {u₁ u₂ : ℕ} (h12 : u₁ ≤ u₂) (hu₂ : u₂ ≤ n) :
    mem (edOutOffAddr eb + u₁) ≤ mem (edOutOffAddr eb + u₂) := by
  induction u₂ with
  | zero =>
    have : u₁ = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    by_cases h : u₁ ≤ k
    · exact le_trans (ih h (by omega)) (hcsr.off_mono k (by omega))
    · have : u₁ = k + 1 := by omega
      subst this; exact le_rfl

/-- Every edge slot `e ∈ [outOff[i], outOff[j + 1])` belongs to a unique tail vertex
`u ∈ [i, j]`. -/
theorem csr_owner_of_slot {n : ℕ} {α : Type*} [LinearOrder α]
    {A : Automaton (Fin n) α} {code : α ↪o ℕ} {m eb i j e : ℕ} {mem : ℕ → ℕ}
    (_hcsr : CSREncodes A code m eb mem) (hij : i ≤ j) (hj : j < n)
    (he1 : mem (edOutOffAddr eb + i) ≤ e) (he2 : e < mem (edOutOffAddr eb + (j + 1))) :
    ∃ u : Fin n, i ≤ u.val ∧ u.val ≤ j ∧
      mem (edOutOffAddr eb + u.val) ≤ e ∧ e < mem (edOutOffAddr eb + (u.val + 1)) := by
  let S := (Finset.Icc i j).filter (fun u ↦ mem (edOutOffAddr eb + u) ≤ e)
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, hij⟩, he1⟩⟩
  let u := S.max' hS
  have huS : u ∈ S := S.max'_mem hS
  have huIcc := (Finset.mem_filter.1 huS).1
  have huLe := (Finset.mem_filter.1 huS).2
  have hu1 : i ≤ u := (Finset.mem_Icc.1 huIcc).1
  have hu2 : u ≤ j := (Finset.mem_Icc.1 huIcc).2
  refine ⟨⟨u, by omega⟩, hu1, hu2, huLe, ?_⟩
  by_cases huj : u = j
  · change e < mem (edOutOffAddr eb + (u + 1)); rw [huj]; exact he2
  · by_contra hge
    push Not at hge
    have hu1S : u + 1 ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hge⟩
    have := S.le_max' (u + 1) hu1S
    omega

/-- In a Wheeler NFA's sorted CSR, any two edges `e₁ ≤ e₂` with the same label `L[e₁] = L[e₂]`
satisfy `Head[e₁] ≤ Head[e₂]` (combining W2 across vertices with within-vertex sorting). -/
theorem csr_head_le_of_same_label {n : ℕ} {α : Type*} [LinearOrder α]
    {A : Automaton (Fin n) α} {code : α ↪o ℕ} {m eb e₁ e₂ : ℕ} {mem : ℕ → ℕ}
    (hW : A.IsWheeler) (hcsr : CSREncodes A code m eb mem)
    (he12 : e₁ ≤ e₂) (he2 : e₂ < m)
    (hL : mem (edLAddr eb n + e₁) = mem (edLAddr eb n + e₂)) :
    mem (edHeadAddr eb n m + e₁) ≤ mem (edHeadAddr eb n m + e₂) := by
  have hn : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have h0 := hcsr.off_zero; have he := hcsr.off_end; rw [Nat.add_zero] at he; omega
  obtain ⟨u₁, _, _, hu₁_lo, hu₁_hi⟩ := csr_owner_of_slot hcsr (i := 0) (j := n - 1) (e := e₁)
    (Nat.zero_le _) (by omega) (by rw [Nat.add_zero, hcsr.off_zero]; exact Nat.zero_le _)
    (by rw [Nat.sub_add_cancel hn, hcsr.off_end]; omega)
  obtain ⟨u₂, _, _, hu₂_lo, hu₂_hi⟩ := csr_owner_of_slot hcsr (i := 0) (j := n - 1) (e := e₂)
    (Nat.zero_le _) (by omega) (by rw [Nat.add_zero, hcsr.off_zero]; exact Nat.zero_le _)
    (by rw [Nat.sub_add_cancel hn, hcsr.off_end]; exact he2)
  have hu_le : u₁.val ≤ u₂.val := by
    by_contra hgt
    have hle := csr_off_mono_le hcsr (u₁ := u₂.val + 1) (u₂ := u₁.val) (by omega) (by omega)
    omega
  by_cases hueq : u₁ = u₂
  · subst hueq
    rcases hcsr.sorted_within u₁.val u₁.isLt e₁ e₂ hu₁_lo he12 hu₂_hi with hlt | ⟨_, hle⟩
    · omega
    · exact hle
  · have hult : u₁ < u₂ :=
      Fin.lt_def.2 (by have : u₁.val ≠ u₂.val := fun h ↦ hueq (Fin.ext h); omega)
    obtain ⟨v₁, a₁, hv₁, ha₁, hedge₁⟩ := hcsr.edge_of_slot u₁ e₁ hu₁_lo hu₁_hi
    obtain ⟨v₂, a₂, hv₂, ha₂, hedge₂⟩ := hcsr.edge_of_slot u₂ e₂ hu₂_lo hu₂_hi
    have ha_eq : a₁ = a₂ := code.injective (by rw [ha₁, ha₂, hL])
    subst ha_eq
    have hv_le : v₁ ≤ v₂ := hW.w2 u₁ v₁ u₂ v₂ a₁ hedge₁ hedge₂ hult
    rw [← hv₁, ← hv₂]
    exact Fin.le_def.1 hv_le

/-- **Core Lemma 2 mathematical identity**: for a Wheeler NFA `A` with sorted CSR `mem`, any
interval `I = [i, j]` (`i ≤ j < n`), let `i_e = outOff[i]` and `j_e_excl = outOff[j + 1]`.
If `i_e < j_e_excl` and `wFirst` (resp. `wLast`) is the first (resp. last) occurrence of rank
label `r` in `L[i_e .. j_e_excl - 1]`, with `a : α` satisfying `code a = orig[r]`, then
`[Head[wFirst], Head[wLast]]` is the EXACT set `A.stepSet I.toSet a`! -/
theorem csr_first_last_eq_stepSet {n : ℕ} {α : Type*} [LinearOrder α]
    {A : Automaton (Fin n) α} {code : α ↪o ℕ} {m eb : ℕ} {mem : ℕ → ℕ}
    (hW : A.IsWheeler) (hcsr : CSREncodes A code m eb mem)
    (I : Interval n) {wFirst wLast r : ℕ} {a : α}
    (hie_lt : mem (edOutOffAddr eb + I.lo.val) < mem (edOutOffAddr eb + (I.hi.val + 1)))
    (hF : IsCRQTarget false (fun e ↦ mem (edLAddr eb n + e))
      (mem (edOutOffAddr eb + I.lo.val)) (mem (edOutOffAddr eb + (I.hi.val + 1)) - 1) wFirst)
    (hL : IsCRQTarget true (fun e ↦ mem (edLAddr eb n + e))
      (mem (edOutOffAddr eb + I.lo.val)) (mem (edOutOffAddr eb + (I.hi.val + 1)) - 1) wLast)
    (hFr : mem (edLAddr eb n + wFirst) = r)
    (hLr : mem (edLAddr eb n + wLast) = r)
    (ha : code a = mem (edOrigAddr eb n m + r)) :
    mem (edHeadAddr eb n m + wFirst) ≤ mem (edHeadAddr eb n m + wLast) ∧
    mem (edHeadAddr eb n m + wLast) < n ∧
    ∀ v : Fin n, v ∈ A.stepSet I.toSet a ↔
      mem (edHeadAddr eb n m + wFirst) ≤ v.val ∧ v.val ≤ mem (edHeadAddr eb n m + wLast) := by
  have hj_le_m : mem (edOutOffAddr eb + (I.hi.val + 1)) ≤ m := by
    rw [← hcsr.off_end]
    exact csr_off_mono_le hcsr (by omega) le_rfl
  have hF_lo : mem (edOutOffAddr eb + I.lo.val) ≤ wFirst := hF.1
  have hF_hi : wFirst ≤ mem (edOutOffAddr eb + (I.hi.val + 1)) - 1 := hF.2.1
  have hL_lo : mem (edOutOffAddr eb + I.lo.val) ≤ wLast := hL.1
  have hL_hi : wLast ≤ mem (edOutOffAddr eb + (I.hi.val + 1)) - 1 := hL.2.1
  have hFL_le : wFirst ≤ wLast := by
    by_contra hgt
    exact (isCRQTarget_false_iff.1 hF).2.2 wLast hL_lo (by omega) (hLr.trans hFr.symm)
  have hHead_le : mem (edHeadAddr eb n m + wFirst) ≤ mem (edHeadAddr eb n m + wLast) :=
    csr_head_le_of_same_label hW hcsr hFL_le (by omega) (hFr.trans hLr.symm)
  have hHead_lt : mem (edHeadAddr eb n m + wLast) < n := hcsr.Head_lt wLast (by omega)
  refine ⟨hHead_le, hHead_lt, fun v ↦ ?_⟩
  constructor
  · intro hv
    rw [Automaton.mem_stepSet_iff] at hv
    obtain ⟨u, huI, hedge⟩ := hv
    rw [Interval.mem_toSet, Interval.mem_iff] at huI
    obtain ⟨e, he1, he2, heOrig, heHead⟩ := hcsr.slot_of_edge u v a hedge
    have he_lo : mem (edOutOffAddr eb + I.lo.val) ≤ e :=
      le_trans (csr_off_mono_le hcsr (Fin.le_def.1 huI.1) (by omega)) he1
    have he_hi : e ≤ mem (edOutOffAddr eb + (I.hi.val + 1)) - 1 := by
      have h1 := csr_off_mono_le hcsr (u₁ := u.val + 1) (u₂ := I.hi.val + 1)
        (by have := Fin.le_def.1 huI.2; omega) (by omega)
      omega
    have he_r : mem (edLAddr eb n + e) = r := by
      have hlt1 := hcsr.L_lt e (by omega)
      have hlt2 := hcsr.L_lt wFirst (by omega)
      rw [hFr] at hlt2
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have := hcsr.orig_strict _ _ h1 hlt2; omega
      · have := hcsr.orig_strict _ _ h2 hlt1; omega
    have hwF_le_e : wFirst ≤ e := by
      by_contra hgt
      exact (isCRQTarget_false_iff.1 hF).2.2 e he_lo (by omega) (he_r.trans hFr.symm)
    have he_le_wL : e ≤ wLast := by
      by_contra hgt
      exact (isCRQTarget_true_iff.1 hL).2.2 e (by omega) he_hi (he_r.trans hLr.symm)
    rw [← heHead]
    exact ⟨csr_head_le_of_same_label hW hcsr hwF_le_e (by omega) (hFr.trans he_r.symm),
      csr_head_le_of_same_label hW hcsr he_le_wL (by omega) (he_r.trans hLr.symm)⟩
  · intro ⟨hv1, hv2⟩
    -- Both `Head[wFirst]` and `Head[wLast]` are in `A.stepSet I.toSet a`, which is an interval!
    obtain ⟨uF, huF1, huF2, huF_lo, huF_hi⟩ := csr_owner_of_slot hcsr (Fin.le_def.1 I.le) I.hi.isLt
      hF_lo (by omega)
    obtain ⟨vF, aF, hvF_eq, haF_eq, hedgeF⟩ := hcsr.edge_of_slot uF wFirst huF_lo huF_hi
    have haF : aF = a := code.injective (by rw [haF_eq, hFr, ha])
    subst haF
    have hvF_mem : vF ∈ A.stepSet I.toSet aF :=
      (Automaton.mem_stepSet_iff _ _ _ _).2
        ⟨uF, (Interval.mem_toSet _ _).2 ((Interval.mem_iff _ _).2
          ⟨Fin.le_def.2 huF1, Fin.le_def.2 huF2⟩), hedgeF⟩
    obtain ⟨uL, huL1, huL2, huL_lo, huL_hi⟩ := csr_owner_of_slot hcsr (Fin.le_def.1 I.le) I.hi.isLt
      hL_lo (by omega)
    obtain ⟨vL, aL, hvL_eq, haL_eq, hedgeL⟩ := hcsr.edge_of_slot uL wLast huL_lo huL_hi
    have haL : aL = aF := code.injective (by rw [haL_eq, hLr, ha])
    subst haL
    have hvL_mem : vL ∈ A.stepSet I.toSet aL :=
      (Automaton.mem_stepSet_iff _ _ _ _).2
        ⟨uL, (Interval.mem_toSet _ _).2 ((Interval.mem_iff _ _).2
          ⟨Fin.le_def.2 huL1, Fin.le_def.2 huL2⟩), hedgeL⟩
    obtain ⟨J, hJ⟩ := stepSet_isInterval hW I aL ⟨vF, hvF_mem⟩
    rw [← hJ, Interval.mem_toSet, Interval.mem_iff] at hvF_mem hvL_mem ⊢
    exact ⟨le_trans hvF_mem.1 (Fin.le_def.2 (by rw [hvF_eq]; exact hv1)),
      le_trans (Fin.le_def.2 (by rw [hvL_eq]; exact hv2)) hvL_mem.2⟩

/-! ### Pure closed-form counting-sort bijection lemma -/

/-- Number of indices `j < k` with `key j = v`. -/
@[expose]
def countLt (key : ℕ → ℕ) (k v : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j ↦ key j = v)).card

/-- Starting slot of bucket `v` in a stable counting sort of `m` elements by `key`. -/
@[expose]
def bucketStart (key : ℕ → ℕ) (m v : ℕ) : ℕ :=
  (Finset.range v).sum (fun v' ↦ countLt key m v')

/-- Destination index of item `j` in a stable counting sort of `m` elements by `key`. -/
@[expose]
def sortSlot (key : ℕ → ℕ) (m j : ℕ) : ℕ :=
  bucketStart key m (key j) + countLt key j (key j)

theorem countLt_zero (key : ℕ → ℕ) (v : ℕ) : countLt key 0 v = 0 := by
  simp [countLt]

theorem countLt_le (key : ℕ → ℕ) (k v : ℕ) : countLt key k v ≤ k := by
  unfold countLt; exact (Finset.card_filter_le _ _).trans (by simp)

theorem sortSlot_eq_add (key : ℕ → ℕ) (m j : ℕ) :
    sortSlot key m j = bucketStart key m (key j) + countLt key j (key j) :=
  rfl

theorem countLt_succ (key : ℕ → ℕ) (k v : ℕ) :
    countLt key (k + 1) v = countLt key k v + if key k = v then 1 else 0 := by
  unfold countLt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem bucketStart_zero (key : ℕ → ℕ) (m : ℕ) : bucketStart key m 0 = 0 := by
  simp [bucketStart]

theorem bucketStart_succ (key : ℕ → ℕ) (m v : ℕ) :
    bucketStart key m (v + 1) = bucketStart key m v + countLt key m v := by
  simp [bucketStart, Finset.sum_range_succ]

theorem bucketStart_end {key : ℕ → ℕ} {m n : ℕ} (hkey : ∀ j < m, key j < n) :
    bucketStart key m n = m := by
  unfold bucketStart countLt
  have hpart := Finset.card_eq_sum_card_fiberwise (s := Finset.range m) (t := Finset.range n)
    (f := key) (fun j hj ↦ Finset.mem_range.2 (hkey j (Finset.mem_range.1 hj)))
  simpa only [Finset.card_range] using hpart.symm

theorem bucketStart_mono {key : ℕ → ℕ} {m v₁ v₂ : ℕ} (h : v₁ ≤ v₂) :
    bucketStart key m v₁ ≤ bucketStart key m v₂ := by
  induction v₂ with
  | zero =>
    have hv : v₁ = 0 := by omega
    subst hv; exact le_rfl
  | succ k ih =>
    by_cases h1 : v₁ ≤ k
    · exact le_trans (ih h1) (by rw [bucketStart_succ]; omega)
    · have hv : v₁ = k + 1 := by omega
      subst hv; exact le_rfl

private theorem countLt_lt_of_lt {key : ℕ → ℕ} {j₁ j₂ : ℕ} (h12 : j₁ < j₂)
    (heq : key j₁ = key j₂) : countLt key j₁ (key j₁) < countLt key j₂ (key j₂) := by
  rw [← heq]
  unfold countLt
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset_filter _ (Finset.range_mono (le_of_lt h12)), fun h ↦ ?_⟩
  have hmem : j₁ ∈ (Finset.range j₂).filter (fun j ↦ key j = key j₁) :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 h12, rfl⟩
  rw [← h] at hmem
  simp at hmem

private theorem countLt_lt_total {key : ℕ → ℕ} {j m : ℕ} (hj : j < m) :
    countLt key j (key j) < countLt key m (key j) := by
  unfold countLt
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset_filter _ (Finset.range_mono (le_of_lt hj)), fun h ↦ ?_⟩
  have hmem : j ∈ (Finset.range m).filter (fun i ↦ key i = key j) :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, rfl⟩
  rw [← h] at hmem
  simp at hmem

theorem sortSlot_lt {key : ℕ → ℕ} {m n j : ℕ} (hkey : ∀ i < m, key i < n) (hj : j < m) :
    sortSlot key m j < m := by
  unfold sortSlot
  have h1 : countLt key j (key j) < countLt key m (key j) := countLt_lt_total hj
  have h2 : bucketStart key m (key j + 1) ≤ bucketStart key m n :=
    bucketStart_mono (by have := hkey j hj; omega)
  rw [bucketStart_succ, bucketStart_end hkey] at h2
  omega

private theorem sortSlot_lt_of_key_lt {key : ℕ → ℕ} {m j₁ j₂ : ℕ} (hj₁ : j₁ < m)
    (hk : key j₁ < key j₂) : sortSlot key m j₁ < sortSlot key m j₂ := by
  unfold sortSlot
  have h1 := countLt_lt_total (key := key) hj₁
  have h2 := bucketStart_mono (key := key) (m := m) (v₁ := key j₁ + 1) (v₂ := key j₂) (by omega)
  rw [bucketStart_succ] at h2
  omega

theorem sortSlot_inj {key : ℕ → ℕ} {m j₁ j₂ : ℕ} (hj₁ : j₁ < m) (hj₂ : j₂ < m)
    (heq : sortSlot key m j₁ = sortSlot key m j₂) : j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h12 | h21
  · by_cases hk : key j₁ = key j₂
    · have hlt := countLt_lt_of_lt h12 hk
      unfold sortSlot at heq; rw [hk] at heq hlt; omega
    · rcases lt_or_gt_of_ne hk with hk1 | hk2
      · exact absurd heq (ne_of_lt (sortSlot_lt_of_key_lt hj₁ hk1))
      · exact absurd heq.symm (ne_of_lt (sortSlot_lt_of_key_lt hj₂ hk2))
  · by_cases hk : key j₂ = key j₁
    · have hlt := countLt_lt_of_lt h21 hk
      unfold sortSlot at heq; rw [hk] at heq hlt; omega
    · rcases lt_or_gt_of_ne hk with hk1 | hk2
      · exact absurd heq.symm (ne_of_lt (sortSlot_lt_of_key_lt hj₂ hk1))
      · exact absurd heq (ne_of_lt (sortSlot_lt_of_key_lt hj₁ hk2))

theorem sortSlot_surj {key : ℕ → ℕ} {m n p : ℕ} (hkey : ∀ i < m, key i < n) (hp : p < m) :
    ∃ j < m, sortSlot key m j = p := by
  let f : Fin m → Fin m := fun j ↦ ⟨sortSlot key m j.val, sortSlot_lt hkey j.isLt⟩
  have hinj : Function.Injective f := fun i j h ↦
    Fin.ext (sortSlot_inj i.isLt j.isLt (congrArg Fin.val h))
  obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.1 hinj ⟨p, hp⟩
  exact ⟨j.val, j.isLt, congrArg Fin.val hj⟩

theorem sortSlot_stable {key : ℕ → ℕ} {m j₁ j₂ : ℕ} (_hj₁ : j₁ < m) (hj₂ : j₂ < m)
    (hle : sortSlot key m j₁ ≤ sortSlot key m j₂) :
    key j₁ < key j₂ ∨ (key j₁ = key j₂ ∧ j₁ ≤ j₂) := by
  by_cases hk : key j₁ = key j₂
  · refine Or.inr ⟨hk, ?_⟩
    by_contra hgt
    have hlt := countLt_lt_of_lt (show j₂ < j₁ by omega) hk.symm
    unfold sortSlot at hle; rw [hk] at hle hlt; omega
  · rcases lt_or_gt_of_ne hk with h1 | h2
    · exact Or.inl h1
    · have := sortSlot_lt_of_key_lt hj₂ h2; omega

theorem sortSlot_mem_bucket_iff {key : ℕ → ℕ} {m n j v : ℕ}
    (_hkey : ∀ i < m, key i < n) (hj : j < m) (_hv : v < n) :
    (bucketStart key m v ≤ sortSlot key m j ∧ sortSlot key m j < bucketStart key m (v + 1)) ↔
      key j = v := by
  constructor
  · intro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h3 := countLt_lt_total (key := key) hj
      have h4 := bucketStart_mono (key := key) (m := m) (v₁ := key j + 1) (v₂ := v) (by omega)
      rw [bucketStart_succ] at h4
      unfold sortSlot at h1; omega
    · have h4 := bucketStart_mono (key := key) (m := m) (v₁ := v + 1) (v₂ := key j) (by omega)
      unfold sortSlot at h2; omega
  · intro heq
    rw [← heq, bucketStart_succ]
    unfold sortSlot
    have := countLt_lt_total (key := key) hj
    omega

/-! ### Word-RAM subroutines for `O(n + m)` rank-space & CSR construction -/

namespace EdSortReg

/-- Vertex count `n`. -/ abbrev sN : Fin 20 := ⟨0, by decide⟩
/-- Edge count `m`. -/ abbrev sM : Fin 20 := ⟨1, by decide⟩
/-- Input edge-list base address `eBase`. -/ abbrev sEBase : Fin 20 := ⟨2, by decide⟩
/-- Workspace base address `eb`. -/ abbrev sEb : Fin 20 := ⟨3, by decide⟩
/-- Constant register `1`. -/ abbrev sOne : Fin 20 := ⟨4, by decide⟩
/-- Constant register `0`. -/ abbrev sZero : Fin 20 := ⟨5, by decide⟩
/-- Loop index register `i`. -/ abbrev sI : Fin 20 := ⟨6, by decide⟩
/-- Base address of `cnt` array. -/ abbrev sCnt : Fin 20 := ⟨7, by decide⟩
/-- Base address of `pos` array. -/ abbrev sPos : Fin 20 := ⟨8, by decide⟩
/-- Base address of `tmpU` array. -/ abbrev sTmpU : Fin 20 := ⟨9, by decide⟩
/-- Base address of `tmpV` array. -/ abbrev sTmpV : Fin 20 := ⟨10, by decide⟩
/-- Base address of `tmpA` array. -/ abbrev sTmpA : Fin 20 := ⟨11, by decide⟩
/-- Base address of `tmpR` array. -/ abbrev sTmpR : Fin 20 := ⟨12, by decide⟩
/-- Primary scratch address register. -/ abbrev sAddr : Fin 20 := ⟨13, by decide⟩
/-- Secondary scratch address register. -/ abbrev sAddr2 : Fin 20 := ⟨14, by decide⟩
/-- Primary scratch value register. -/ abbrev sVal : Fin 20 := ⟨15, by decide⟩
/-- Secondary scratch value register. -/ abbrev sVal2 : Fin 20 := ⟨16, by decide⟩
/-- Primary scratch temporary register. -/ abbrev sTmp : Fin 20 := ⟨17, by decide⟩
/-- Secondary scratch temporary register. -/ abbrev sTmp2 : Fin 20 := ⟨18, by decide⟩
/-- Effective alphabet size register `σEff`. -/ abbrev sSig : Fin 20 := ⟨19, by decide⟩

end EdSortReg

open EdSortReg

/-- Compute base pointers for scratch arrays `cnt, pos, tmpU, tmpV, tmpA, tmpR` into registers
`sCnt..sTmpR` (17 instructions). -/
@[expose]
def edInitPtrsCode : Code .standard 20 :=
  (ram[
    sOne ← #1;
    sZero ← #0;
    sTmp ← #31;
    sTmp ← sTmp * sM;
    sTmp2 ← #16;
    sCnt ← sEb + sN;
    sCnt ← sCnt + sTmp;
    sCnt ← sCnt + sTmp2
  ]).seq (ram[
    sPos ← sCnt + sN;
    sTmpU ← sPos + sN;
    sTmpV ← sTmpU + sM;
    sTmpA ← sTmpV + sM;
    sTmpR ← sTmpA + sM
  ])

/-- Pass 1: counting sort input edge triples `(u_k, v_k, a_k)` at `sEBase` by head `v_k ∈ [0, n)`
into `(tmpU, tmpV, tmpA)` in `O(n + m)` instructions. -/
@[expose]
def edPass1Code : Code .standard 20 :=
  -- Zero `cnt[0..n-1]`
  (ram[ sI ← #0 ]).seq ((Code.loop (.lt sI sN)
    (ram[ sAddr ← sCnt + sI; *sAddr ← sZero; sI ← sI + sOne ])).seq
  -- Count heads `v_k = mem[eBase + 3*k + 1]`
  ((ram[ sI ← #0; sTmp ← #0 ]).seq ((Code.loop (.lt sI sM)
    (ram[
      sAddr ← sEBase + sTmp;
      sAddr ← sAddr + sOne;
      sVal ← *sAddr;
      sAddr2 ← sCnt + sVal;
      sVal2 ← *sAddr2;
      sVal2 ← sVal2 + sOne;
      *sAddr2 ← sVal2;
      sTmp2 ← #3;
      sTmp ← sTmp + sTmp2;
      sI ← sI + sOne
    ])).seq
  -- Prefix sums `pos[0..n-1]`
  ((ram[ sI ← #0; sTmp ← #0 ]).seq ((Code.loop (.lt sI sN)
    (ram[
      sAddr ← sPos + sI;
      *sAddr ← sTmp;
      sAddr2 ← sCnt + sI;
      sVal ← *sAddr2;
      sTmp ← sTmp + sVal;
      sI ← sI + sOne
    ])).seq
  -- Scatter triples `(u_k, v_k, a_k)` to `(tmpU, tmpV, tmpA)`
  ((ram[ sI ← #0; sTmp ← #0 ]).seq (Code.loop (.lt sI sM)
    ((ram[
      sAddr ← sEBase + sTmp;
      sVal ← *sAddr;
      sAddr ← sAddr + sOne;
      sVal2 ← *sAddr;
      sAddr2 ← sPos + sVal2;
      sSig ← *sAddr2;
      sTmp2 ← sSig + sOne;
      *sAddr2 ← sTmp2;
      sAddr2 ← sTmpU + sSig;
      *sAddr2 ← sVal
    ]).seq (ram[
      sAddr2 ← sTmpV + sSig;
      *sAddr2 ← sVal2;
      sAddr ← sAddr + sOne;
      sVal ← *sAddr;
      sAddr2 ← sTmpA + sSig;
      *sAddr2 ← sVal;
      sTmp2 ← #3;
      sTmp ← sTmp + sTmp2;
      sI ← sI + sOne
    ])))))))))

/-- Pass 2: linear-scan rank-space relabelling of head-sorted `tmpA[0..m-1]` into
`origLabel[0..σEff-1]` at `edOrigAddr eb n m` and `tmpR[0..m-1]`, storing `σEff` at `edSigmaAddr`.
Assumes `1 ≤ m`. -/
@[expose]
def edPass2Code : Code .standard 20 :=
  (ram[
    sAddr2 ← sEb + sN;
    sAddr2 ← sAddr2 + sM;
    sAddr2 ← sAddr2 + sM;
    sTmp2 ← #2;
    sAddr2 ← sAddr2 + sTmp2;
    sVal ← *sTmpA;
    *sAddr2 ← sVal;
    *sTmpR ← sZero;
    sSig ← #1;
    sI ← #1
  ]).seq ((Code.loop (.lt sI sM)
    ((ram[
      sAddr ← sTmpA + sI;
      sVal2 ← *sAddr
    ]).seq ((Code.branch (.eq sVal2 sVal)
      (ram[
        sTmp ← sSig - sOne;
        sAddr ← sTmpR + sI;
        *sAddr ← sTmp
      ])
      (ram[
        sAddr ← sAddr2 + sSig;
        *sAddr ← sVal2;
        sAddr ← sTmpR + sI;
        *sAddr ← sSig;
        sSig ← sSig + sOne;
        sVal ← sVal2
      ])).seq (ram[ sI ← sI + sOne ])))).seq
  (ram[ *sEb ← sSig ]))

/-- Pass 3: stable counting sort of `(tmpU, tmpV, tmpR)` by tail `tmpU[p] ∈ [0, n)` into
`outOff[0..n]` at `eb + 1`, `L[0..m-1]` at `eb + n + 2`, and `Head[0..m-1]` at `eb + n + m + 2`.
-/
@[expose]
def edPass3Code : Code .standard 20 :=
  -- Zero `cnt[0..n-1]`
  (ram[ sI ← #0 ]).seq ((Code.loop (.lt sI sN)
    (ram[ sAddr ← sCnt + sI; *sAddr ← sZero; sI ← sI + sOne ])).seq
  -- Count tails `tmpU[p]`
  ((ram[ sI ← #0 ]).seq ((Code.loop (.lt sI sM)
    (ram[
      sAddr ← sTmpU + sI;
      sVal ← *sAddr;
      sAddr2 ← sCnt + sVal;
      sVal2 ← *sAddr2;
      sVal2 ← sVal2 + sOne;
      *sAddr2 ← sVal2;
      sI ← sI + sOne
    ])).seq
  -- Prefix sums into BOTH `outOff[0..n]` and `pos[0..n-1]`
  ((ram[ sI ← #0; sTmp ← #0; sAddr ← sEb + sOne ]).seq ((Code.loop (.lt sI sN)
    (ram[
      sAddr2 ← sAddr + sI;
      *sAddr2 ← sTmp;
      sAddr2 ← sPos + sI;
      *sAddr2 ← sTmp;
      sAddr2 ← sCnt + sI;
      sVal ← *sAddr2;
      sTmp ← sTmp + sVal;
      sI ← sI + sOne
    ])).seq ((ram[
      sAddr2 ← sAddr + sN;
      *sAddr2 ← sTmp;
      sTmp ← sEb + sN;
      sTmp2 ← #2;
      sTmp ← sTmp + sTmp2;
      sSig ← sTmp + sM;
      sI ← #0
    ]).seq (Code.loop (.lt sI sM)
    ((ram[
      sAddr ← sTmpU + sI;
      sVal ← *sAddr;
      sAddr2 ← sPos + sVal;
      sVal2 ← *sAddr2;
      sTmp2 ← sVal2 + sOne;
      *sAddr2 ← sTmp2
    ]).seq (ram[
      sAddr ← sTmpR + sI;
      sVal ← *sAddr;
      sAddr2 ← sTmp + sVal2;
      *sAddr2 ← sVal;
      sAddr ← sTmpV + sI;
      sVal ← *sAddr;
      sAddr2 ← sSig + sVal2;
      *sAddr2 ← sVal;
      sI ← sI + sOne
    ])))))))))

/-- Complete `O(n + m)` rank-space relabelling & sorted CSR builder (handles both `m = 0` and
`m ≥ 1`). -/
@[expose]
def edBuildCSRCode : Code .standard 20 :=
  edInitPtrsCode.seq (Code.branch (.eq sM sZero)
    ((ram[ *sEb ← sZero; sAddr ← sEb + sOne; sI ← #0; sTmp ← sN + sOne ]).seq
      (Code.loop (.lt sI sTmp)
        (ram[ sAddr2 ← sAddr + sI; *sAddr2 ← sZero; sI ← sI + sOne ])))
    (edPass1Code.seq (edPass2Code.seq edPass3Code)))

/-! ### Pass-by-pass Word-RAM correctness proofs -/

theorem edInitPtrsCode_spec {n m w eBase eb : ℕ}
    (hfit : Fits w (eb + edSpace n m))
    {x : Data 20} (hN : x.regs sN = n) (hM : x.regs sM = m)
    (hE : x.regs sEBase = eBase) (hEb : x.regs sEb = eb) :
    ∃ y, ExecWithin w edInitPtrsCode x y 13 ∧ y.mem = x.mem ∧
      y.regs sN = n ∧ y.regs sM = m ∧ y.regs sEBase = eBase ∧ y.regs sEb = eb ∧
      y.regs sOne = 1 ∧ y.regs sZero = 0 ∧
      y.regs sCnt = edCntAddr eb n m ∧ y.regs sPos = edPosAddr eb n m ∧
      y.regs sTmpU = edTmpUAddr eb n m ∧ y.regs sTmpV = edTmpVAddr eb n m ∧
      y.regs sTmpA = edTmpAAddr eb n m ∧ y.regs sTmpR = edTmpRAddr eb n m := by
  have hfitE : Fits w (eb + 3 * n + 35 * m + 32) := by
    have : eb + edSpace n m = eb + 3 * n + 35 * m + 32 := by unfold edSpace; omega
    rwa [← this]
  have hcnt : eb + n + 31 * m + 16 = edCntAddr eb n m := by unfold edCntAddr; omega
  have hpos : edCntAddr eb n m + n = edPosAddr eb n m := by unfold edCntAddr edPosAddr; omega
  have htu : edPosAddr eb n m + n = edTmpUAddr eb n m := by unfold edPosAddr edTmpUAddr; omega
  have htv : edTmpUAddr eb n m + m = edTmpVAddr eb n m := by unfold edTmpUAddr edTmpVAddr; omega
  have hta : edTmpVAddr eb n m + m = edTmpAAddr eb n m := by unfold edTmpVAddr edTmpAAddr; omega
  have htr : edTmpAAddr eb n m + m = edTmpRAddr eb n m := by unfold edTmpAAddr edTmpRAddr; omega
  let p1 : Code .standard 20 :=
    ram[ sOne ← #1; sZero ← #0; sTmp ← #31; sTmp ← sTmp * sM; sTmp2 ← #16;
         sCnt ← sEb + sN; sCnt ← sCnt + sTmp; sCnt ← sCnt + sTmp2 ]
  let p2 : Code .standard 20 :=
    ram[ sPos ← sCnt + sN; sTmpU ← sPos + sN; sTmpV ← sTmpU + sM;
         sTmpA ← sTmpV + sM; sTmpR ← sTmpA + sM ]
  obtain ⟨s₁, hs₁, hs₁_mem, hs₁_r⟩ :
      ∃ z, ExecWithin w p1 x z 8 ∧ z.mem = x.mem ∧
        (z.regs sN = n ∧ z.regs sM = m ∧ z.regs sEBase = eBase ∧ z.regs sEb = eb ∧
         z.regs sOne = 1 ∧ z.regs sZero = 0 ∧ z.regs sCnt = edCntAddr eb n m) := by
    refine WP.exists_execWithin (by
      dsimp only [p1]
      wram_exec [hN, hM, hEb]
      exact ⟨rfl, by wram_simp [hN], by wram_simp [hM], by wram_simp [hE], by wram_simp [hEb],
        by wram_simp, by wram_simp, by wram_simp [hcnt]⟩)
  obtain ⟨y, hy, hy_mem, hy_r⟩ :
      ∃ z, ExecWithin w p2 s₁ z 5 ∧ z.mem = s₁.mem ∧
        (z.regs sN = n ∧ z.regs sM = m ∧ z.regs sEBase = eBase ∧ z.regs sEb = eb ∧
         z.regs sOne = 1 ∧ z.regs sZero = 0 ∧ z.regs sCnt = edCntAddr eb n m ∧
         z.regs sPos = edPosAddr eb n m ∧ z.regs sTmpU = edTmpUAddr eb n m ∧
         z.regs sTmpV = edTmpVAddr eb n m ∧ z.regs sTmpA = edTmpAAddr eb n m ∧
         z.regs sTmpR = edTmpRAddr eb n m) := by
    refine WP.exists_execWithin (by
      dsimp only [p2]
      wram_exec [hs₁_r.1, hs₁_r.2.1, hs₁_r.2.2.2.2.2.2]
      exact ⟨rfl, by wram_simp [hs₁_r.1], by wram_simp [hs₁_r.2.1], by wram_simp [hs₁_r.2.2.1],
        by wram_simp [hs₁_r.2.2.2.1], by wram_simp [hs₁_r.2.2.2.2.1],
        by wram_simp [hs₁_r.2.2.2.2.2.1], by wram_simp [hs₁_r.2.2.2.2.2.2],
        by wram_simp [hpos], by wram_simp [hpos, htu], by wram_simp [hpos, htu, htv],
        by wram_simp [hpos, htu, htv, hta], by wram_simp [hpos, htu, htv, hta, htr]⟩)
  exact ⟨y, hs₁.seq hy, hy_mem.trans hs₁_mem, hy_r.1, hy_r.2.1, hy_r.2.2.1, hy_r.2.2.2.1,
    hy_r.2.2.2.2.1, hy_r.2.2.2.2.2.1, hy_r.2.2.2.2.2.2.1, hy_r.2.2.2.2.2.2.2.1,
    hy_r.2.2.2.2.2.2.2.2.1, hy_r.2.2.2.2.2.2.2.2.2.1, hy_r.2.2.2.2.2.2.2.2.2.2.1,
    hy_r.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Pass 1 sub-loop 4 (scatter): scatters `(u_k, v_k, a_k)` into `(tmpU, tmpV, tmpA)` using the
precomputed head-bucket offsets `pos[0..n-1]`. -/
private theorem edPass1Scatter_spec {n m w eBase eb : ℕ}
    (hfit : Fits w (eb + edSpace n m)) (hfitE : Fits w (eBase + 3 * m))
    (hE_disj : ∀ j < 3 * m, ¬ (Block.mk (edCntAddr eb n m) (2 * n + 3 * m)).Owns (eBase + j))
    {x s₃ : Data 20} (hV_lt : ∀ k < m, x.mem (eBase + 3 * k + 1) < n)
    (hN : s₃.regs sN = n) (hM : s₃.regs sM = m) (hE : s₃.regs sEBase = eBase)
    (hEb : s₃.regs sEb = eb) (h1 : s₃.regs sOne = 1) (h0 : s₃.regs sZero = 0)
    (hCnt : s₃.regs sCnt = edCntAddr eb n m) (hPos : s₃.regs sPos = edPosAddr eb n m)
    (hTU : s₃.regs sTmpU = edTmpUAddr eb n m) (hTV : s₃.regs sTmpV = edTmpVAddr eb n m)
    (hTA : s₃.regs sTmpA = edTmpAAddr eb n m) (hTR : s₃.regs sTmpR = edTmpRAddr eb n m)
    (hpos0 : ∀ v < n, s₃.mem (edPosAddr eb n m + v) =
      bucketStart (fun k ↦ x.mem (eBase + 3 * k + 1)) m v)
    (hmod0 : Modifies (Block.mk (edCntAddr eb n m) (2 * n + 3 * m)).footprint x.mem s₃.mem) :
    let keyV : ℕ → ℕ := fun k ↦ x.mem (eBase + 3 * k + 1)
    let sc1 : Code .standard 20 :=
      ram[ sAddr ← sEBase + sTmp; sVal ← *sAddr; sAddr ← sAddr + sOne; sVal2 ← *sAddr;
           sAddr2 ← sPos + sVal2; sSig ← *sAddr2; sTmp2 ← sSig + sOne; *sAddr2 ← sTmp2;
           sAddr2 ← sTmpU + sSig; *sAddr2 ← sVal ]
    let sc2 : Code .standard 20 :=
      ram[ sAddr2 ← sTmpV + sSig; *sAddr2 ← sVal2; sAddr ← sAddr + sOne; sVal ← *sAddr;
           sAddr2 ← sTmpA + sSig; *sAddr2 ← sVal; sTmp2 ← #3; sTmp ← sTmp + sTmp2; sI ← sI + sOne ]
    ∃ y, ExecWithin w ((ram[ sI ← #0; sTmp ← #0 ]).seq (Code.loop (.lt sI sM) (sc1.seq sc2)))
        s₃ y (21 * m + 4) ∧
      y.regs sN = n ∧ y.regs sM = m ∧ y.regs sEBase = eBase ∧ y.regs sEb = eb ∧
      y.regs sOne = 1 ∧ y.regs sZero = 0 ∧
      y.regs sCnt = edCntAddr eb n m ∧ y.regs sPos = edPosAddr eb n m ∧
      y.regs sTmpU = edTmpUAddr eb n m ∧ y.regs sTmpV = edTmpVAddr eb n m ∧
      y.regs sTmpA = edTmpAAddr eb n m ∧ y.regs sTmpR = edTmpRAddr eb n m ∧
      (∀ k < m,
        let p := sortSlot keyV m k
        y.mem (edTmpUAddr eb n m + p) = x.mem (eBase + 3 * k) ∧
        y.mem (edTmpVAddr eb n m + p) = x.mem (eBase + 3 * k + 1) ∧
        y.mem (edTmpAAddr eb n m + p) = x.mem (eBase + 3 * k + 2)) ∧
      Modifies (Block.mk (edCntAddr eb n m) (2 * n + 3 * m)).footprint x.mem y.mem := by
  intro keyV sc1 sc2
  have hfitS : Fits w (eb + 3 * n + 35 * m + 32) := by
    have : eb + edSpace n m = eb + 3 * n + 35 * m + 32 := by unfold edSpace; omega
    rwa [← this]
  let modBlk := Block.mk (edCntAddr eb n m) (2 * n + 3 * m)
  let BaseRegs (s : Data 20) : Prop :=
    s.regs sN = n ∧ s.regs sM = m ∧ s.regs sEBase = eBase ∧ s.regs sEb = eb ∧
    s.regs sOne = 1 ∧ s.regs sZero = 0 ∧
    s.regs sCnt = edCntAddr eb n m ∧ s.regs sPos = edPosAddr eb n m ∧
    s.regs sTmpU = edTmpUAddr eb n m ∧ s.regs sTmpV = edTmpVAddr eb n m ∧
    s.regs sTmpA = edTmpAAddr eb n m ∧ s.regs sTmpR = edTmpRAddr eb n m
  let init2 : Code .standard 20 := ram[ sI ← #0; sTmp ← #0 ]
  obtain ⟨t₀, ht₀, ht₀_mem, ht₀_B, ht₀_I, ht₀_T⟩ :
      ∃ z, ExecWithin w init2 s₃ z 2 ∧ z.mem = s₃.mem ∧
        BaseRegs z ∧ z.regs sI = 0 ∧ z.regs sTmp = 0 := by
    refine WP.exists_execWithin (by
      dsimp only [init2]
      wram_exec
      exact ⟨rfl, ⟨by wram_simp [hN], by wram_simp [hM], by wram_simp [hE], by wram_simp [hEb],
        by wram_simp [h1], by wram_simp [h0], by wram_simp [hCnt], by wram_simp [hPos],
        by wram_simp [hTU], by wram_simp [hTV], by wram_simp [hTA], by wram_simp [hTR]⟩,
        by wram_simp, by wram_simp⟩)
  let SInv (k : ℕ) (s : Data 20) : Prop :=
    BaseRegs s ∧ k ≤ m ∧ s.regs sTmp = 3 * k ∧
    (∀ v < n, s.mem (edPosAddr eb n m + v) = bucketStart keyV m v + countLt keyV k v) ∧
    (∀ j < k,
      let p := sortSlot keyV m j
      s.mem (edTmpUAddr eb n m + p) = x.mem (eBase + 3 * j) ∧
      s.mem (edTmpVAddr eb n m + p) = x.mem (eBase + 3 * j + 1) ∧
      s.mem (edTmpAAddr eb n m + p) = x.mem (eBase + 3 * j + 2)) ∧
    Modifies modBlk.footprint x.mem s.mem
  obtain ⟨y, hy, hSy, _⟩ := ExecWithin.loop_count (w := w) (index := sI) (limit := sM)
    (N := m) (T := 19) (body := sc1.seq sc2) (x := t₀) SInv (fun s hs ↦ hs.1.2.1) (by
    intro s hs hlt
    obtain ⟨hB, _, htmp, hpos, hscat, hmod⟩ := hs
    set k := s.regs sI with hk_reg
    have hmem_u : s.mem (eBase + 3 * k) = x.mem (eBase + 3 * k) :=
      hmod _ (by rw [Block.mem_footprint]; exact hE_disj (3 * k) (by omega))
    have hmem_v : s.mem (eBase + 3 * k + 1) = keyV k :=
      hmod _ (by rw [Block.mem_footprint]; exact hE_disj (3 * k + 1) (by omega))
    have hmem_a : s.mem (eBase + 3 * k + 2) = x.mem (eBase + 3 * k + 2) :=
      hmod _ (by rw [Block.mem_footprint]; exact hE_disj (3 * k + 2) (by omega))
    have hvk_lt : keyV k < n := hV_lt k hlt
    set slot := sortSlot keyV m k
    have hslot_eq : s.mem (edPosAddr eb n m + keyV k) = slot := hpos (keyV k) hvk_lt
    have hslot_lt : slot < m := sortSlot_lt hV_lt hlt
    obtain ⟨w₁, hw₁, hw₁_reg, hw₁_addr, hw₁_v2, hw₁_sig, hw₁_mem⟩ :
        ∃ z, ExecWithin w sc1 s z 10 ∧
          (∀ r : Fin 20, r ≠ sAddr → r ≠ sAddr2 → r ≠ sVal → r ≠ sVal2 → r ≠ sSig → r ≠ sTmp2 →
            z.regs r = s.regs r) ∧
          z.regs sAddr = eBase + 3 * k + 1 ∧ z.regs sVal2 = keyV k ∧ z.regs sSig = slot ∧
          z.mem = Function.update (Function.update s.mem (edPosAddr eb n m + keyV k) (slot + 1))
            (edTmpUAddr eb n m + slot) (x.mem (eBase + 3 * k)) := by
      refine WP.exists_execWithin (by
        dsimp only [sc1]
        wram_exec [hB.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.1, htmp]
        · refine ⟨fun r h1 h2 h3 h4 h5 h6 ↦ ?_, by wram_simp, by wram_simp [hmem_v],
            by wram_simp [hmem_v, hslot_eq], by wram_simp [hmem_u, hmem_v, hslot_eq]⟩
          wram_simp [h1, h2, h3, h4, h5, h6]
        all_goals exact hfitS.of_le (by
          rw [hmem_v]; (try rw [hslot_eq]);
          (try unfold edPosAddr); (try unfold edTmpUAddr); omega))
    have hw₁_mem_a : w₁.mem (eBase + 3 * k + 2) = x.mem (eBase + 3 * k + 2) := by
      rw [hw₁_mem,
        Function.update_of_ne (fun h ↦ hE_disj (3 * k + 2) (by omega) (by
          simp only [Block.Owns, show eBase + (3 * k + 2) = edTmpUAddr eb n m + slot by omega,
            edCntAddr, edTmpUAddr]; omega)),
        Function.update_of_ne (fun h ↦ hE_disj (3 * k + 2) (by omega) (by
          simp only [Block.Owns, show eBase + (3 * k + 2) = edPosAddr eb n m + keyV k by omega,
            edCntAddr, edPosAddr]; omega)),
        hmem_a]
    obtain ⟨s', hw₂, hw₂_reg, hw₂_tmp, hw₂_I, hw₂_mem⟩ :
        ∃ z, ExecWithin w sc2 w₁ z 9 ∧
          (∀ r : Fin 20, r ≠ sAddr → r ≠ sAddr2 → r ≠ sVal → r ≠ sTmp2 → r ≠ sTmp → r ≠ sI →
            z.regs r = w₁.regs r) ∧
          z.regs sTmp = 3 * (k + 1) ∧ z.regs sI = k + 1 ∧
          z.mem = Function.update (Function.update w₁.mem (edTmpVAddr eb n m + slot) (keyV k))
            (edTmpAAddr eb n m + slot) (x.mem (eBase + 3 * k + 2)) := by
      refine WP.exists_execWithin (by
        dsimp only [sc2]
        wram_exec [hw₁_reg sOne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide), hB.2.2.2.2.1,
          hw₁_reg sTmpV (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hB.2.2.2.2.2.2.2.2.2.1,
          hw₁_reg sTmpA (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hB.2.2.2.2.2.2.2.2.2.2.1,
          hw₁_reg sTmp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          htmp,
          hw₁_reg sI (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          ← hk_reg, hw₁_addr, hw₁_v2, hw₁_sig]
        · refine ⟨fun r h1 h2 h3 h4 h5 h6 ↦ ?_, by wram_simp; omega, by wram_simp, ?_⟩
          · wram_simp [h1, h2, h3, h4, h5, h6]
          · have hne_va : eBase + 3 * k + 1 + 1 ≠ edTmpVAddr eb n m + slot := fun h ↦
              hE_disj (3 * k + 2) (by omega) (by
                simp only [Block.Owns,
                  show eBase + (3 * k + 2) = edTmpVAddr eb n m + slot by omega,
                  edCntAddr, edTmpVAddr]; omega)
            wram_simp [hne_va, show eBase + 3 * k + 1 + 1 = eBase + 3 * k + 2 by omega, hw₁_mem_a]
        all_goals exact hfitS.of_le (by (try unfold edTmpVAddr); (try unfold edTmpAAddr); omega))
    have hs'_B : BaseRegs s' := by
      have hpres : ∀ r : Fin 20, r = sN ∨ r = sM ∨ r = sEBase ∨ r = sEb ∨ r = sOne ∨ r = sZero ∨
          r = sCnt ∨ r = sPos ∨ r = sTmpU ∨ r = sTmpV ∨ r = sTmpA ∨ r = sTmpR →
          s'.regs r = s.regs r := by
        intro r hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · rw [hw₂_reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hw₁_reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact ⟨(hpres sN (by simp)).trans hB.1, (hpres sM (by simp)).trans hB.2.1,
        (hpres sEBase (by simp)).trans hB.2.2.1, (hpres sEb (by simp)).trans hB.2.2.2.1,
        (hpres sOne (by simp)).trans hB.2.2.2.2.1, (hpres sZero (by simp)).trans hB.2.2.2.2.2.1,
        (hpres sCnt (by simp)).trans hB.2.2.2.2.2.2.1,
        (hpres sPos (by simp)).trans hB.2.2.2.2.2.2.2.1,
        (hpres sTmpU (by simp)).trans hB.2.2.2.2.2.2.2.2.1,
        (hpres sTmpV (by simp)).trans hB.2.2.2.2.2.2.2.2.2.1,
        (hpres sTmpA (by simp)).trans hB.2.2.2.2.2.2.2.2.2.2.1,
        (hpres sTmpR (by simp)).trans hB.2.2.2.2.2.2.2.2.2.2.2⟩
    refine ⟨s', hw₁.seq hw₂, ⟨hs'_B, by omega, hw₂_tmp, ?_, ?_, ?_⟩, hw₂_I⟩
    · intro v hv
      rw [hw₂_mem, hw₁_mem,
        Function.update_of_ne (by unfold edPosAddr edTmpAAddr; omega),
        Function.update_of_ne (by unfold edPosAddr edTmpVAddr; omega),
        Function.update_of_ne (by unfold edPosAddr edTmpUAddr; omega), countLt_succ]
      by_cases hveq : v = keyV k
      · subst hveq; simp only [Function.update_self, ↓reduceIte, slot, sortSlot]; omega
      · rw [Function.update_of_ne (by omega), hpos v hv]
        simp only [show keyV k ≠ v from Ne.symm hveq, ↓reduceIte, Nat.add_zero]
    · intro j hj
      by_cases hjk : j = k
      · subst hjk
        rw [hw₂_mem, hw₁_mem]
        refine ⟨?_, ?_, Function.update_self _ _ _⟩
        · rw [Function.update_of_ne (by unfold edTmpUAddr edTmpAAddr; omega),
            Function.update_of_ne (by unfold edTmpUAddr edTmpVAddr; omega), Function.update_self]
        · rw [Function.update_of_ne (by unfold edTmpVAddr edTmpAAddr; omega), Function.update_self]
      · have hne_slot : sortSlot keyV m j ≠ slot := fun h ↦ hjk (sortSlot_inj (by omega) hlt h)
        have hj_slot_lt : sortSlot keyV m j < m := sortSlot_lt hV_lt (by omega)
        rw [hw₂_mem, hw₁_mem]
        refine ⟨?_, ?_, ?_⟩
        · rw [Function.update_of_ne (by unfold edTmpUAddr edTmpAAddr; omega),
            Function.update_of_ne (by unfold edTmpUAddr edTmpVAddr; omega),
            Function.update_of_ne (by omega),
            Function.update_of_ne (by unfold edTmpUAddr edPosAddr; omega)]
          exact (hscat j (by omega)).1
        · rw [Function.update_of_ne (by unfold edTmpVAddr edTmpAAddr; omega),
            Function.update_of_ne (by omega),
            Function.update_of_ne (by unfold edTmpVAddr edTmpUAddr; omega),
            Function.update_of_ne (by unfold edTmpVAddr edPosAddr; omega)]
          exact (hscat j (by omega)).2.1
        · rw [Function.update_of_ne (by omega),
            Function.update_of_ne (by unfold edTmpAAddr edTmpVAddr; omega),
            Function.update_of_ne (by unfold edTmpAAddr edTmpUAddr; omega),
            Function.update_of_ne (by unfold edTmpAAddr edPosAddr; omega)]
          exact (hscat j (by omega)).2.2
    · intro a ha
      have h1 : a ≠ edTmpAAddr eb n m + slot := fun h ↦ ha (by
        simp only [modBlk, Block.mem_footprint, Block.Owns, h, edCntAddr, edTmpAAddr]; omega)
      have h2 : a ≠ edTmpVAddr eb n m + slot := fun h ↦ ha (by
        simp only [modBlk, Block.mem_footprint, Block.Owns, h, edCntAddr, edTmpVAddr]; omega)
      have h3 : a ≠ edTmpUAddr eb n m + slot := fun h ↦ ha (by
        simp only [modBlk, Block.mem_footprint, Block.Owns, h, edCntAddr, edTmpUAddr]; omega)
      have h4 : a ≠ edPosAddr eb n m + keyV k := fun h ↦ ha (by
        simp only [modBlk, Block.mem_footprint, Block.Owns, h, edCntAddr, edPosAddr]; omega)
      rw [hw₂_mem, hw₁_mem, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h3, Function.update_of_ne h4]
      exact hmod a ha)
    (by rw [ht₀_I]; exact Nat.zero_le _)
    ⟨ht₀_B, by rw [ht₀_I]; exact Nat.zero_le _, by rw [ht₀_I, ht₀_T],
     fun v hv ↦ by rw [ht₀_I, countLt_zero, Nat.add_zero, ht₀_mem]; exact hpos0 v hv,
     fun _ h ↦ by rw [ht₀_I] at h; omega, by rw [ht₀_mem]; exact hmod0⟩
  have hchain := ht₀.seq hy
  rw [ht₀_I, Nat.sub_zero] at hchain
  exact ⟨y, hchain.mono (by omega), hSy.1.1, hSy.1.2.1, hSy.1.2.2.1, hSy.1.2.2.2.1,
    hSy.1.2.2.2.2.1, hSy.1.2.2.2.2.2.1, hSy.1.2.2.2.2.2.2.1, hSy.1.2.2.2.2.2.2.2.1,
    hSy.1.2.2.2.2.2.2.2.2.1, hSy.1.2.2.2.2.2.2.2.2.2.1, hSy.1.2.2.2.2.2.2.2.2.2.2.1,
    hSy.1.2.2.2.2.2.2.2.2.2.2.2, hSy.2.2.2.2.1, hSy.2.2.2.2.2⟩

/-- Pass 1 spec: sorts `(u_k, v_k, a_k)` by head `v_k` into `(tmpU, tmpV, tmpA)` via the explicit
bijection `sortSlot keyV m`. -/
theorem edPass1Code_spec {n m w eBase eb : ℕ}
    (hfit : Fits w (eb + edSpace n m)) (hfitE : Fits w (eBase + 3 * m))
    (hE_disj : ∀ j < 3 * m, ¬ (Block.mk (edCntAddr eb n m) (2 * n + 3 * m)).Owns (eBase + j))
    {x : Data 20} (hV_lt : ∀ k < m, x.mem (eBase + 3 * k + 1) < n)
    (hN : x.regs sN = n) (hM : x.regs sM = m) (hE : x.regs sEBase = eBase) (hEb : x.regs sEb = eb)
    (h1 : x.regs sOne = 1) (h0 : x.regs sZero = 0)
    (hCnt : x.regs sCnt = edCntAddr eb n m) (hPos : x.regs sPos = edPosAddr eb n m)
    (hTU : x.regs sTmpU = edTmpUAddr eb n m) (hTV : x.regs sTmpV = edTmpVAddr eb n m)
    (hTA : x.regs sTmpA = edTmpAAddr eb n m) (hTR : x.regs sTmpR = edTmpRAddr eb n m) :
    let keyV : ℕ → ℕ := fun k ↦ x.mem (eBase + 3 * k + 1)
    ∃ y, ExecWithin w edPass1Code x y (13 * n + 33 * m + 16) ∧
      y.regs sN = n ∧ y.regs sM = m ∧ y.regs sEBase = eBase ∧ y.regs sEb = eb ∧
      y.regs sOne = 1 ∧ y.regs sZero = 0 ∧
      y.regs sCnt = edCntAddr eb n m ∧ y.regs sPos = edPosAddr eb n m ∧
      y.regs sTmpU = edTmpUAddr eb n m ∧ y.regs sTmpV = edTmpVAddr eb n m ∧
      y.regs sTmpA = edTmpAAddr eb n m ∧ y.regs sTmpR = edTmpRAddr eb n m ∧
      (∀ k < m,
        let p := sortSlot keyV m k
        y.mem (edTmpUAddr eb n m + p) = x.mem (eBase + 3 * k) ∧
        y.mem (edTmpVAddr eb n m + p) = x.mem (eBase + 3 * k + 1) ∧
        y.mem (edTmpAAddr eb n m + p) = x.mem (eBase + 3 * k + 2)) ∧
      Modifies (Block.mk (edCntAddr eb n m) (2 * n + 3 * m)).footprint x.mem y.mem := by
  intro keyV
  have hfitS : Fits w (eb + 3 * n + 35 * m + 32) := by
    have : eb + edSpace n m = eb + 3 * n + 35 * m + 32 := by unfold edSpace; omega
    rwa [← this]
  let modBlk := Block.mk (edCntAddr eb n m) (2 * n + 3 * m)
  let BaseRegs (s : Data 20) : Prop :=
    s.regs sN = n ∧ s.regs sM = m ∧ s.regs sEBase = eBase ∧ s.regs sEb = eb ∧
    s.regs sOne = 1 ∧ s.regs sZero = 0 ∧
    s.regs sCnt = edCntAddr eb n m ∧ s.regs sPos = edPosAddr eb n m ∧
    s.regs sTmpU = edTmpUAddr eb n m ∧ s.regs sTmpV = edTmpVAddr eb n m ∧
    s.regs sTmpA = edTmpAAddr eb n m ∧ s.regs sTmpR = edTmpRAddr eb n m
  -- Sub-loop 1: zero `cnt[0..n-1]`
  let zBody : Code .standard 20 := ram[ sAddr ← sCnt + sI; *sAddr ← sZero; sI ← sI + sOne ]
  have hz0 : ExecWithin (B := .standard) w (ram[ sI ← #0 ]) x (x.set sI 0) 1 :=
    ExecWithin.const (hfitS.of_le (by omega))
  let ZInv (k : ℕ) (s : Data 20) : Prop :=
    BaseRegs s ∧ k ≤ n ∧ (∀ v < k, s.mem (edCntAddr eb n m + v) = 0) ∧
    Modifies modBlk.footprint x.mem s.mem
  obtain ⟨s₁, hs₁, hZs₁, _⟩ := ExecWithin.loop_count (w := w) (index := sI) (limit := sN)
    (N := n) (T := 3) (body := zBody) (x := x.set sI 0) ZInv (fun s hs ↦ hs.1.1) (by
    intro s hs hlt
    obtain ⟨hB, _, hzero, hmod⟩ := hs
    set v := s.regs sI with hv_reg
    refine WP.exists_execWithin (by
      dsimp only [zBody]
      wram_exec [hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1, ← hv_reg]
      · refine ⟨⟨⟨by wram_simp [hB.1], by wram_simp [hB.2.1], by wram_simp [hB.2.2.1],
            by wram_simp [hB.2.2.2.1], by wram_simp [hB.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.1],
            by wram_simp [hB.2.2.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.2.2.1],
            by wram_simp [hB.2.2.2.2.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.2.2.2.2.1],
            by wram_simp [hB.2.2.2.2.2.2.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.2.2.2.2.2.2]⟩,
            by omega, ?_, ?_⟩, by wram_simp [← hv_reg]⟩
        · intro v' hv'
          by_cases heq : v' = v
          · subst heq; wram_simp
          · wram_simp [show edCntAddr eb n m + v' ≠ edCntAddr eb n m + v by omega]
            exact hzero v' (by omega)
        · intro a ha
          have hne : a ≠ edCntAddr eb n m + v := fun h ↦ ha (by
            simp only [modBlk, Block.mem_footprint, Block.Owns, h, edCntAddr]; omega)
          wram_simp [hne]; exact hmod a ha
      exact hfitS.of_le (by unfold edCntAddr; omega)))
    (by wram_simp; exact Nat.zero_le _)
    ⟨⟨by wram_simp [hN], by wram_simp [hM], by wram_simp [hE], by wram_simp [hEb],
      by wram_simp [h1], by wram_simp [h0], by wram_simp [hCnt], by wram_simp [hPos],
      by wram_simp [hTU], by wram_simp [hTV], by wram_simp [hTA], by wram_simp [hTR]⟩,
     by wram_simp; exact Nat.zero_le _, fun _ h ↦ by wram_simp at h, fun _ _ ↦ rfl⟩
  -- Sub-loop 2: count heads `v_k`
  let init2 : Code .standard 20 := ram[ sI ← #0; sTmp ← #0 ]
  let cBody : Code .standard 20 :=
    ram[ sAddr ← sEBase + sTmp; sAddr ← sAddr + sOne; sVal ← *sAddr;
         sAddr2 ← sCnt + sVal; sVal2 ← *sAddr2; sVal2 ← sVal2 + sOne; *sAddr2 ← sVal2;
         sTmp2 ← #3; sTmp ← sTmp + sTmp2; sI ← sI + sOne ]
  obtain ⟨c₀, hc₀, hc₀_mem, hc₀_B, hc₀_I, hc₀_T⟩ :
      ∃ z, ExecWithin w init2 s₁ z 2 ∧ z.mem = s₁.mem ∧
        BaseRegs z ∧ z.regs sI = 0 ∧ z.regs sTmp = 0 := by
    refine WP.exists_execWithin (by
      dsimp only [init2]
      wram_exec
      exact ⟨rfl, ⟨by wram_simp [hZs₁.1.1], by wram_simp [hZs₁.1.2.1], by wram_simp [hZs₁.1.2.2.1],
        by wram_simp [hZs₁.1.2.2.2.1], by wram_simp [hZs₁.1.2.2.2.2.1],
        by wram_simp [hZs₁.1.2.2.2.2.2.1], by wram_simp [hZs₁.1.2.2.2.2.2.2.1],
        by wram_simp [hZs₁.1.2.2.2.2.2.2.2.1], by wram_simp [hZs₁.1.2.2.2.2.2.2.2.2.1],
        by wram_simp [hZs₁.1.2.2.2.2.2.2.2.2.2.1], by wram_simp [hZs₁.1.2.2.2.2.2.2.2.2.2.2.1],
        by wram_simp [hZs₁.1.2.2.2.2.2.2.2.2.2.2.2]⟩, by wram_simp, by wram_simp⟩)
  let CInv (k : ℕ) (s : Data 20) : Prop :=
    BaseRegs s ∧ k ≤ m ∧ s.regs sTmp = 3 * k ∧
    (∀ v < n, s.mem (edCntAddr eb n m + v) = countLt keyV k v) ∧
    Modifies modBlk.footprint x.mem s.mem
  obtain ⟨s₂, hs₂, hCs₂, _⟩ := ExecWithin.loop_count (w := w) (index := sI) (limit := sM)
    (N := m) (T := 10) (body := cBody) (x := c₀) CInv (fun s hs ↦ hs.1.2.1) (by
    intro s hs hlt
    obtain ⟨hB, _, htmp, hcnt, hmod⟩ := hs
    set k := s.regs sI with hk_reg
    have hmem_v : s.mem (eBase + 3 * k + 1) = keyV k :=
      hmod _ (by rw [Block.mem_footprint]; exact hE_disj (3 * k + 1) (by omega))
    have hvk_lt : keyV k < n := hV_lt k hlt
    have hcnt_le : countLt keyV k (keyV k) ≤ k := by
      unfold countLt; exact (Finset.card_filter_le _ _).trans (by simp)
    refine WP.exists_execWithin (by
      dsimp only [cBody]
      wram_exec [hB.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.2.1, htmp, ← hk_reg]
      · refine ⟨⟨⟨by wram_simp [hB.1], by wram_simp [hB.2.1], by wram_simp [hB.2.2.1],
            by wram_simp [hB.2.2.2.1], by wram_simp [hB.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.1],
            by wram_simp [hB.2.2.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.2.2.1],
            by wram_simp [hB.2.2.2.2.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.2.2.2.2.1],
            by wram_simp [hB.2.2.2.2.2.2.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.2.2.2.2.2.2]⟩,
            by omega, by wram_simp; omega, ?_, ?_⟩, by wram_simp [← hk_reg]⟩
        · intro v hv
          rw [countLt_succ]
          by_cases hveq : v = keyV k
          · subst hveq; wram_simp [hmem_v, hcnt _ hvk_lt]
          · have hne : edCntAddr eb n m + v ≠ edCntAddr eb n m + keyV k := by omega
            have hne' : keyV k ≠ v := Ne.symm hveq
            wram_simp [hmem_v, hne, hne']; exact hcnt v hv
        · intro a ha
          have hne : a ≠ edCntAddr eb n m + keyV k := fun h ↦ ha (by
            simp only [modBlk, Block.mem_footprint, Block.Owns, h, edCntAddr]; omega)
          wram_simp [hmem_v, hne]; exact hmod a ha
      all_goals exact hfitS.of_le (by
        rw [hmem_v]; (try rw [hcnt _ hvk_lt]); (try unfold edCntAddr); omega)))
    (by rw [hc₀_I]; exact Nat.zero_le _)
    ⟨hc₀_B, by rw [hc₀_I]; exact Nat.zero_le _, by rw [hc₀_I, hc₀_T],
     fun v hv ↦ by rw [hc₀_I, countLt_zero, hc₀_mem]; exact hZs₁.2.2.1 v hv,
     by rw [hc₀_mem]; exact hZs₁.2.2.2⟩
  -- Sub-loop 3: prefix sums `pos[0..n-1]`
  let pBody : Code .standard 20 :=
    ram[ sAddr ← sPos + sI; *sAddr ← sTmp; sAddr2 ← sCnt + sI; sVal ← *sAddr2;
         sTmp ← sTmp + sVal; sI ← sI + sOne ]
  obtain ⟨p₀, hp₀, hp₀_mem, hp₀_B, hp₀_I, hp₀_T⟩ :
      ∃ z, ExecWithin w init2 s₂ z 2 ∧ z.mem = s₂.mem ∧
        BaseRegs z ∧ z.regs sI = 0 ∧ z.regs sTmp = 0 := by
    refine WP.exists_execWithin (by
      dsimp only [init2]
      wram_exec
      exact ⟨rfl, ⟨by wram_simp [hCs₂.1.1], by wram_simp [hCs₂.1.2.1], by wram_simp [hCs₂.1.2.2.1],
        by wram_simp [hCs₂.1.2.2.2.1], by wram_simp [hCs₂.1.2.2.2.2.1],
        by wram_simp [hCs₂.1.2.2.2.2.2.1], by wram_simp [hCs₂.1.2.2.2.2.2.2.1],
        by wram_simp [hCs₂.1.2.2.2.2.2.2.2.1], by wram_simp [hCs₂.1.2.2.2.2.2.2.2.2.1],
        by wram_simp [hCs₂.1.2.2.2.2.2.2.2.2.2.1], by wram_simp [hCs₂.1.2.2.2.2.2.2.2.2.2.2.1],
        by wram_simp [hCs₂.1.2.2.2.2.2.2.2.2.2.2.2]⟩, by wram_simp, by wram_simp⟩)
  let PInv (v : ℕ) (s : Data 20) : Prop :=
    BaseRegs s ∧ v ≤ n ∧ s.regs sTmp = bucketStart keyV m v ∧
    (∀ v' < n, s.mem (edCntAddr eb n m + v') = countLt keyV m v') ∧
    (∀ v' < v, s.mem (edPosAddr eb n m + v') = bucketStart keyV m v') ∧
    Modifies modBlk.footprint x.mem s.mem
  obtain ⟨s₃, hs₃, hPs₃, _⟩ := ExecWithin.loop_count (w := w) (index := sI) (limit := sN)
    (N := n) (T := 6) (body := pBody) (x := p₀) PInv (fun s hs ↦ hs.1.1) (by
    intro s hs hlt
    obtain ⟨hB, _, htmp, hcnt, hpos, hmod⟩ := hs
    set v := s.regs sI with hv_reg
    have hnext_le : bucketStart keyV m (v + 1) ≤ m :=
      le_trans (bucketStart_mono (by omega)) (le_of_eq (bucketStart_end hV_lt))
    refine WP.exists_execWithin (by
      dsimp only [pBody]
      wram_exec [hB.2.2.2.2.1, hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1, htmp, ← hv_reg]
      · refine ⟨⟨⟨by wram_simp [hB.1], by wram_simp [hB.2.1], by wram_simp [hB.2.2.1],
            by wram_simp [hB.2.2.2.1], by wram_simp [hB.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.1],
            by wram_simp [hB.2.2.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.2.2.1],
            by wram_simp [hB.2.2.2.2.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.2.2.2.2.1],
            by wram_simp [hB.2.2.2.2.2.2.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.2.2.2.2.2.2]⟩,
            by omega, by
              have hne_cp : edCntAddr eb n m + v ≠ edPosAddr eb n m + v := by
                unfold edCntAddr edPosAddr; omega
              wram_simp [Data.write_mem, Data.set_mem, Function.update_of_ne hne_cp,
                hcnt v hlt, bucketStart_succ],
            ?_, ?_, ?_⟩, by wram_simp [← hv_reg]⟩
        · intro v' hv'
          have hne_cp : edCntAddr eb n m + v' ≠ edPosAddr eb n m + v := by
            unfold edCntAddr edPosAddr; omega
          wram_simp [Data.write_mem, Data.set_mem, Function.update_of_ne hne_cp]
          exact hcnt v' hv'
        · intro v' hv'
          by_cases heq : v' = v
          · subst heq; wram_simp [Data.write_mem, Data.set_mem, Function.update_self]
          · have hne_pp : edPosAddr eb n m + v' ≠ edPosAddr eb n m + v := by omega
            wram_simp [Data.write_mem, Data.set_mem, Function.update_of_ne hne_pp]
            exact hpos v' (by omega)
        · intro a ha
          have hne : a ≠ edPosAddr eb n m + v := fun h ↦ ha (by
            simp only [modBlk, Block.mem_footprint, Block.Owns, h, edCntAddr, edPosAddr]; omega)
          wram_simp [Data.write_mem, Data.set_mem, Function.update_of_ne hne]; exact hmod a ha
      all_goals exact hfitS.of_le (by
        (try simp only [Data.write_mem, Data.set_mem])
        (try rw [Function.update_of_ne (by unfold edCntAddr edPosAddr; omega)])
        (try rw [hcnt v hlt]); (try rw [← bucketStart_succ])
        (try unfold edPosAddr); (try unfold edCntAddr); omega)))
    (by rw [hp₀_I]; exact Nat.zero_le _)
    ⟨hp₀_B, by rw [hp₀_I]; exact Nat.zero_le _, by rw [hp₀_I, hp₀_T, bucketStart_zero],
     fun v hv ↦ by rw [hp₀_mem]; exact hCs₂.2.2.2.1 v hv,
     fun _ h ↦ by rw [hp₀_I] at h; omega, by rw [hp₀_mem]; exact hCs₂.2.2.2.2⟩
  -- Sub-loop 4: scatter triples `(u_k, v_k, a_k)` to `(tmpU, tmpV, tmpA)`
  obtain ⟨y, hy, yr1, yr2, yr3, yr4, yr5, yr6, yr7, yr8, yr9, yr10, yr11, yr12, hscat, hmod⟩ :=
    edPass1Scatter_spec hfit hfitE hE_disj hV_lt hPs₃.1.1 hPs₃.1.2.1 hPs₃.1.2.2.1 hPs₃.1.2.2.2.1
      hPs₃.1.2.2.2.2.1 hPs₃.1.2.2.2.2.2.1 hPs₃.1.2.2.2.2.2.2.1 hPs₃.1.2.2.2.2.2.2.2.1
      hPs₃.1.2.2.2.2.2.2.2.2.1 hPs₃.1.2.2.2.2.2.2.2.2.2.1 hPs₃.1.2.2.2.2.2.2.2.2.2.2.1
      hPs₃.1.2.2.2.2.2.2.2.2.2.2.2 hPs₃.2.2.2.2.1 hPs₃.2.2.2.2.2
  have hchain := hz0.seq (hs₁.seq (hc₀.seq (hs₂.seq (hp₀.seq (hs₃.seq hy)))))
  rw [show (x.set sI 0).regs sI = 0 by wram_simp, hc₀_I, hp₀_I,
    Nat.sub_zero, Nat.sub_zero] at hchain
  exact ⟨y, hchain.mono (by omega), yr1, yr2, yr3, yr4, yr5, yr6, yr7, yr8, yr9, yr10, yr11, yr12,
    hscat, hmod⟩


end Papers.arxiv_2607_01007
