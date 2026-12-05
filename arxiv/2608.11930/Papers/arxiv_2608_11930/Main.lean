module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "Nonisomorphic Graphs Can
   Share an Arbitrarily Large Fraction of Their Vertex-Deleted Cards", arXiv:2608.11930,
   https://arxiv.org/abs/2608.11930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11930.Blowup
public import PaperLib.Combinatorics.SimpleGraph.VertexDeck
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Fixed-$r$ Common-Card Overlap Bound and Asymptotic Limsup (`arXiv:2608.11930`)

Formalizes the fixed-$r$ family `(G_{r,t}, H_{r,t})` for every even `r = 2k ≥ 4` and `t ≥ 1`,
the main overlap theorem, the `limsup = 1` corollary,
and the Section 5 rational identities from Sergey Ivanov,
*"Nonisomorphic Graphs Can Share an Arbitrarily Large Fraction of Their Vertex-Deleted Cards"*
(`arXiv:2608.11930`, `Common_Card_Overlap_Fixed_r_v4.tex`).

## Main declarations

* `Papers.arxiv_2608_11930.aVec`, `Papers.arxiv_2608_11930.bVec`,
  `Papers.arxiv_2608_11930.orderCount`, `Papers.arxiv_2608_11930.overlapLowerBound`,
  `Papers.arxiv_2608_11930.mainGraphG`, `Papers.arxiv_2608_11930.mainGraphH`:
  port-class size vectors `(t + 1, t + 2, ..., t + 2k)` and `(t + 2, t + 1, t + 3, ..., t + 2k)`,
  order `n_{2k, t}`, overlap lower bound `L_{2k, t}`, and graphs `G_{2k, t}`, `H_{2k, t}` on
  `Fin (orderCount k t)`.
* `Papers.arxiv_2608_11930.mainGraphG_connected`,
  `Papers.arxiv_2608_11930.mainGraphH_connected`,
  `Papers.arxiv_2608_11930.mainGraph_not_iso`,
  `Papers.arxiv_2608_11930.mainGraph_sameDegreeSequence`,
  `Papers.arxiv_2608_11930.mainGraph_deckOverlap_ge`,
  `Papers.arxiv_2608_11930.tendsto_overlapLowerBound_div_orderCount`,
  `Papers.arxiv_2608_11930.le_liminf_mainGraph_overlap_fraction`,
  `Papers.arxiv_2608_11930.thm_main`:
  the fixed-$r$ overlap bound.
* `Papers.arxiv_2608_11930.exists_ge_connected_not_iso_sameDegreeSequence_overlap_gt`,
  `Papers.arxiv_2608_11930.infinite_connected_not_iso_sameDegreeSequence_overlap_gt`,
  `Papers.arxiv_2608_11930.limsup_maxDeckOverlap_div_eq_one`:
  arbitrarily large orders exceeding `(1 - ε) n` and `limsup B(n) / n = 1`.
* `Papers.arxiv_2608_11930.overlapFraction_eq_two`,
  `Papers.arxiv_2608_11930.overlapFraction_eq_three`,
  `Papers.arxiv_2608_11930.overlapFraction_eq_five`:
  exact rational identities for `r = 4, 6, 10`.

## Source correspondence

* Section 3: `aVec`, `bVec`, `orderCount`, `overlapLowerBound`,
  `mainGraphG`, `mainGraphH`.
* `\label{thm:main}`: `mainGraphG_connected`, `mainGraphH_connected`, `mainGraph_not_iso`,
  `mainGraph_sameDegreeSequence`, `mainGraph_deckOverlap_ge`,
  `tendsto_overlapLowerBound_div_orderCount`, `le_liminf_mainGraph_overlap_fraction`, `thm_main`.
* `\label{cor:limsup}`: `exists_ge_connected_not_iso_sameDegreeSequence_overlap_gt`,
  `infinite_connected_not_iso_sameDegreeSequence_overlap_gt`, `limsup_maxDeckOverlap_div_eq_one`.
* Section 5: `overlapFraction_eq_two`, `overlapFraction_eq_three`,
  `overlapFraction_eq_five`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_11930

/-! ### Port-Class Size Vectors, Order, and Overlap Lower Bound -/

section SizeVectorsAndCounts

/-- Port-class size vector `(t + 1, t + 2, ..., t + 2k)` for the graph `G_{2k, t}`. -/
def aVec (k t : ℕ) (i : Fin (2 * k)) : ℕ :=
  t + i.1 + 1

/-- Definitional unfolding lemma for `aVec`. -/
theorem aVec_def (k t : ℕ) (i : Fin (2 * k)) :
    aVec k t i = t + i.1 + 1 := rfl

/-- Transposition swapping the first two ports `0` and `1` on `Fin (2 * k)` when `1 ≤ k` (and `1`
when `k = 0`). -/
def swap01 (k : ℕ) : Equiv.Perm (Fin (2 * k)) :=
  if hk : 1 ≤ k then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ else 1

/-- Definitional unfolding lemma for `swap01`. -/
theorem swap01_def (k : ℕ) :
    swap01 k =
      if hk : 1 ≤ k then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      else (1 : Equiv.Perm (Fin (2 * k))) := rfl

/-- Explicit formula for `swap01 k` as `Equiv.swap 0 1` when `1 ≤ k`. -/
theorem swap01_eq {k : ℕ} (hk : 1 ≤ k) :
    swap01 k = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ :=
  dite_eq_left hk

@[simp]
theorem swap01_self (k : ℕ) (i : Fin (2 * k)) :
    swap01 k (swap01 k i) = i := by
  by_cases hk : 1 ≤ k
  · rw [swap01_eq hk, Equiv.swap_apply_self]
  · have h0 : k = 0 := by omega
    subst h0
    exact Fin.elim0 i

/-- For `1 ≤ k`, the transposition `swap01 k` is an odd permutation. -/
theorem sign_swap01 {k : ℕ} (hk : 1 ≤ k) :
    Equiv.Perm.sign (swap01 k) = -1 := by
  rw [swap01_eq hk, Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]

@[simp]
theorem swap01_apply_zero {k : ℕ} (hk : 1 ≤ k) :
    swap01 k ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  rw [swap01_eq hk, Equiv.swap_apply_left]

@[simp]
theorem swap01_apply_one {k : ℕ} (hk : 1 ≤ k) :
    swap01 k ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
  rw [swap01_eq hk, Equiv.swap_apply_right]

/-- Ports with index at least `2` are fixed by `swap01 k`. -/
theorem swap01_apply_of_two_le {k : ℕ} (hk : 1 ≤ k) {i : Fin (2 * k)} (hi : 2 ≤ i.1) :
    swap01 k i = i := by
  rw [swap01_eq hk]
  exact Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
    (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)

/-- Port-class size vector `(t + 2, t + 1, t + 3, ..., t + 2k)` for the graph `H_{2k, t}`,
obtained by swapping the first two entries of `aVec k t`. -/
def bVec (k t : ℕ) : Fin (2 * k) → ℕ :=
  aVec k t ∘ swap01 k

/-- Definitional unfolding lemma for `bVec`. -/
theorem bVec_def (k t : ℕ) :
    bVec k t = aVec k t ∘ swap01 k := rfl

@[simp, grind =]
theorem bVec_apply (k t : ℕ) (i : Fin (2 * k)) :
    bVec k t i = aVec k t (swap01 k i) := rfl

/-- Applying `swap01 k` to `bVec k t` recovers `aVec k t`. -/
theorem aVec_eq_bVec_swap01 (k t : ℕ) (i : Fin (2 * k)) :
    aVec k t i = bVec k t (swap01 k i) := by
  dsimp [bVec]
  rw [swap01_self]

/-- At index `0`, `bVec k t` evaluates to `t + 2` for `1 ≤ k`. -/
theorem bVec_zero {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    bVec k t ⟨0, by omega⟩ = t + 2 := by
  dsimp [bVec, aVec]
  rw [swap01_apply_zero hk]

/-- At index `1`, `bVec k t` evaluates to `t + 1` for `1 ≤ k`. -/
theorem bVec_one {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    bVec k t ⟨1, by omega⟩ = t + 1 := by
  dsimp [bVec, aVec]
  rw [swap01_apply_one hk]
  rfl

/-- At indices `i ≥ 2`, `bVec k t i = t + i.1 + 1` for `1 ≤ k`. -/
theorem bVec_of_two_le {k : ℕ} (hk : 1 ≤ k) (t : ℕ) {i : Fin (2 * k)} (hi : 2 ≤ i.1) :
    bVec k t i = t + i.1 + 1 := by
  dsimp [bVec, aVec]
  rw [swap01_apply_of_two_le hk hi]

/-- Every port-class size in `aVec k t` is at least `2` when `1 ≤ t`. -/
theorem two_le_aVec (k : ℕ) {t : ℕ} (ht : 1 ≤ t) (i : Fin (2 * k)) :
    2 ≤ aVec k t i := by
  dsimp [aVec]
  omega

/-- Every port-class size in `bVec k t` is at least `2` when `1 ≤ t`. -/
theorem two_le_bVec (k : ℕ) {t : ℕ} (ht : 1 ≤ t) (i : Fin (2 * k)) :
    2 ≤ bVec k t i :=
  two_le_aVec k ht (swap01 k i)

private lemma two_mul_sum_fin_val (n : ℕ) :
    2 * ∑ i : Fin n, i.1 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
    rw [ih]
    cases n with
    | zero => simp
    | succ m =>
      have hm : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hm]
      ring

/-- Sum of port-class sizes for `aVec k t`: `∑ i, (t + i + 1) = 2kt + k(2k + 1)`. -/
theorem sum_aVec (k t : ℕ) :
    ∑ i : Fin (2 * k), aVec k t i = 2 * k * t + k * (2 * k + 1) := by
  have hsplit : ∑ i : Fin (2 * k), aVec k t i =
      ∑ _i : Fin (2 * k), (t + 1) + ∑ i : Fin (2 * k), i.1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [aVec]
    omega
  rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h2 := two_mul_sum_fin_val (2 * k)
  cases k with
  | zero => simp at h2 ⊢
  | succ m =>
    have hpred : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hpred] at h2
    have hsum : ∑ i : Fin (2 * (m + 1)), i.1 = (m + 1) * (2 * m + 1) := by
      have : 2 * ((m + 1) * (2 * m + 1)) = 2 * (m + 1) * (2 * m + 1) := by ring
      omega
    rw [hsum]
    ring

/-- Sum of port-class sizes for `bVec k t`: `∑ i, bVec k t i = 2kt + k(2k + 1)`. -/
theorem sum_bVec (k t : ℕ) :
    ∑ i : Fin (2 * k), bVec k t i = 2 * k * t + k * (2 * k + 1) := by
  calc ∑ i : Fin (2 * k), bVec k t i
      = ∑ i : Fin (2 * k), aVec k t (swap01 k i) := rfl
    _ = ∑ i : Fin (2 * k), aVec k t i := Equiv.sum_comp (swap01 k) (aVec k t)
    _ = 2 * k * t + k * (2 * k + 1) := sum_aVec k t

/-- Exact vertex count `n_{2k, t} = 2kt + k(2k + 1) + C_{2k}` of `G_{2k, t}` and `H_{2k, t}`. -/
noncomputable def orderCount (k t : ℕ) : ℕ :=
  2 * k * t + k * (2 * k + 1) + nonportCount k

/-- Definitional unfolding lemma for `orderCount`. -/
theorem orderCount_def (k t : ℕ) :
    orderCount k t = 2 * k * t + k * (2 * k + 1) + nonportCount k := rfl

/-- Order formula written directly in terms of `r = 2 * k`:
`n_{r, t} = r * t + r * (r + 1) / 2 + C_r`. -/
theorem orderCount_eq (k t : ℕ) :
    orderCount k t = (2 * k) * t + (2 * k) * (2 * k + 1) / 2 + nonportCount k := by
  have hdiv : (2 * k) * (2 * k + 1) / 2 = k * (2 * k + 1) := by
    have hmul : (2 * k) * (2 * k + 1) = 2 * (k * (2 * k + 1)) := by ring
    rw [hmul, Nat.mul_div_right _ two_pos]
  rw [orderCount_def, hdiv]

/-- Exact cardinality of `BlowupVertex k (aVec k t)`. -/
theorem card_blowupVertex_aVec (k t : ℕ) :
    Fintype.card (BlowupVertex k (aVec k t)) = orderCount k t := by
  rw [card_blowupVertex, sum_aVec, orderCount_def]

/-- Exact cardinality of `BlowupVertex k (bVec k t)`. -/
theorem card_blowupVertex_bVec (k t : ℕ) :
    Fintype.card (BlowupVertex k (bVec k t)) = orderCount k t := by
  rw [card_blowupVertex, sum_bVec, orderCount_def]

/-- Overlap lower bound `L_{2k, t} = (2k - 1)t + k(2k + 1) - 1` on `b(G_{2k, t}, H_{2k, t})`. -/
def overlapLowerBound (k t : ℕ) : ℕ :=
  (2 * k - 1) * t + k * (2 * k + 1) - 1

/-- Definitional unfolding lemma for `overlapLowerBound`. -/
theorem overlapLowerBound_def (k t : ℕ) :
    overlapLowerBound k t = (2 * k - 1) * t + k * (2 * k + 1) - 1 := rfl

/-- Overlap lower bound written directly in terms of `r = 2 * k`:
`L_{r, t} = (r - 1) * t + r * (r + 1) / 2 - 1`. -/
theorem overlapLowerBound_eq (k t : ℕ) :
    overlapLowerBound k t = (2 * k - 1) * t + (2 * k) * (2 * k + 1) / 2 - 1 := by
  have hdiv : (2 * k) * (2 * k + 1) / 2 = k * (2 * k + 1) := by
    have hmul : (2 * k) * (2 * k + 1) = 2 * (k * (2 * k + 1)) := by ring
    rw [hmul, Nat.mul_div_right _ two_pos]
  rw [overlapLowerBound_def, hdiv]

/-- The sum of all port-class sizes `aVec k t j` with `0 < j.1` equals `overlapLowerBound k t`. -/
theorem sum_aVec_pos {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * k) ↦ 0 < j.1), aVec k t j =
      overlapLowerBound k t := by
  classical
  let j0 : Fin (2 * k) := ⟨0, by omega⟩
  have hfilt : Finset.univ.filter (fun j : Fin (2 * k) ↦ 0 < j.1) = Finset.univ.erase j0 := by
    ext j
    simp [Fin.ext_iff, j0, Nat.pos_iff_ne_zero]
  have hsum := Finset.add_sum_erase (Finset.univ : Finset (Fin (2 * k))) (aVec k t)
    (Finset.mem_univ j0)
  rw [← hfilt, sum_aVec] at hsum
  have hj0 : aVec k t j0 = t + 1 := by simp [aVec, j0]
  rw [hj0] at hsum
  have h2k : 2 * k = (2 * k - 1) + 1 := by omega
  have hprod : 1 ≤ k * (2 * k + 1) := Nat.mul_pos hk (by omega)
  have hmul : 2 * k * t = (2 * k - 1) * t + t := by
    conv_lhs => rw [h2k]
    ring
  rw [overlapLowerBound_def]
  omega

end SizeVectorsAndCounts

/-! ### Graphs `G_{r,t}` and `H_{r,t}` and the Fixed-`r` Overlap Theorem (`thm:main`) -/

section FixedROverlap

/-- The graph `G_{2k, t} = S_{2k}(a(t))` realized on `Fin (orderCount k t)`. -/
noncomputable def mainGraphG (k t : ℕ) : SimpleGraph (Fin (orderCount k t)) :=
  (blowupGraph k (aVec k t)).overFin (card_blowupVertex_aVec k t)

/-- The graph `H_{2k, t} = S_{2k}(b(t))` realized on `Fin (orderCount k t)`. -/
noncomputable def mainGraphH (k t : ℕ) : SimpleGraph (Fin (orderCount k t)) :=
  (blowupGraph k (bVec k t)).overFin (card_blowupVertex_bVec k t)

/-- Definitional unfolding lemma for `mainGraphG`. -/
theorem mainGraphG_def (k t : ℕ) :
    mainGraphG k t = (blowupGraph k (aVec k t)).overFin (card_blowupVertex_aVec k t) := rfl

/-- Definitional unfolding lemma for `mainGraphH`. -/
theorem mainGraphH_def (k t : ℕ) :
    mainGraphH k t = (blowupGraph k (bVec k t)).overFin (card_blowupVertex_bVec k t) := rfl

/-- Graph isomorphism between `mainGraphG k t` and `blowupGraph k (aVec k t)`. -/
noncomputable def mainGraphG_iso_blowup (k t : ℕ) :
    mainGraphG k t ≃g blowupGraph k (aVec k t) :=
  ((blowupGraph k (aVec k t)).overFinIso (card_blowupVertex_aVec k t)).symm

/-- Graph isomorphism between `mainGraphH k t` and `blowupGraph k (bVec k t)`. -/
noncomputable def mainGraphH_iso_blowup (k t : ℕ) :
    mainGraphH k t ≃g blowupGraph k (bVec k t) :=
  ((blowupGraph k (bVec k t)).overFinIso (card_blowupVertex_bVec k t)).symm

/-- For every `k ≥ 2` and `t : ℕ`, `mainGraphG k t` is connected. -/
theorem mainGraphG_connected {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    (mainGraphG k t).Connected := by
  refine (mainGraphG_iso_blowup k t).connected_iff.mpr ?_
  exact blowupGraph_connected hk fun i ↦ by dsimp [aVec]; omega

/-- For every `k ≥ 2` and `t : ℕ`, `mainGraphH k t` is connected. -/
theorem mainGraphH_connected {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    (mainGraphH k t).Connected := by
  refine (mainGraphH_iso_blowup k t).connected_iff.mpr ?_
  exact blowupGraph_connected hk fun i ↦ by dsimp [bVec, aVec]; omega

/-- For every `k ≥ 2` and `t ≥ 1`, `mainGraphG k t` and `mainGraphH k t` are nonisomorphic. -/
theorem mainGraph_not_iso {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) :
    IsEmpty (mainGraphG k t ≃g mainGraphH k t) := by
  refine ⟨fun φ ↦ ?_⟩
  have hiso : Nonempty (blowupGraph k (aVec k t) ≃g blowupGraph k (bVec k t)) :=
    ⟨(mainGraphG_iso_blowup k t).symm.trans (φ.trans (mainGraphH_iso_blowup k t))⟩
  obtain ⟨σ, hσ, hsizes⟩ :=
    (blowupGraph_iso_iff hk (two_le_aVec k ht) (two_le_bVec k ht)).mp hiso
  have hswap : σ = swap01 k := by
    ext i
    have hi := hsizes i
    dsimp [bVec, aVec] at hi
    have hval : i.1 = (swap01 k (σ i)).1 := by omega
    have heq : i = swap01 k (σ i) := Fin.ext hval
    have hact := congrArg (swap01 k) heq
    rw [swap01_self] at hact
    exact congrArg Fin.val hact.symm
  rw [hswap, sign_swap01 (by omega)] at hσ
  cases hσ

/-- For every `k ≥ 2` and `t : ℕ`, `mainGraphG k t` and `mainGraphH k t` have the same degree
sequence. -/
theorem mainGraph_sameDegreeSequence {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    SimpleGraph.SameDegreeSequence (mainGraphG k t) (mainGraphH k t) := by
  have h1 : SimpleGraph.SameDegreeSequence (mainGraphG k t) (blowupGraph k (aVec k t)) :=
    (mainGraphG_iso_blowup k t).sameDegreeSequence
  have h2 : SimpleGraph.SameDegreeSequence (blowupGraph k (bVec k t)) (mainGraphH k t) :=
    (mainGraphH_iso_blowup k t).symm.sameDegreeSequence
  have hmid :
      SimpleGraph.SameDegreeSequence (blowupGraph k (aVec k t)) (blowupGraph k (bVec k t)) :=
    blowupGraph_sameDegreeSequence_of_perm hk (swap01 k) (aVec_eq_bVec_swap01 k t)
  exact h1.trans (hmid.trans h2)

private noncomputable def goodPortSet (k t : ℕ) : Finset (BlowupVertex k (aVec k t)) := by
  classical
  exact Finset.univ.filter fun v ↦
    match v with
    | .port j _ => 0 < j.1
    | _ => False

private lemma mem_goodPortSet_iff {k t : ℕ} {v : BlowupVertex k (aVec k t)} :
    v ∈ goodPortSet k t ↔ ∃ j u, v = .port j u ∧ 0 < j.1 := by
  classical
  rw [goodPortSet, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  cases v with
  | port j u => exact ⟨fun hj ↦ ⟨j, u, rfl, hj⟩, fun ⟨j', _, h, hj'⟩ ↦ by cases h; exact hj'⟩
  | pair q => exact ⟨fun h ↦ False.elim h, fun ⟨_, _, h, _⟩ ↦ by cases h⟩
  | sel F => exact ⟨fun h ↦ False.elim h, fun ⟨_, _, h, _⟩ ↦ by cases h⟩

private lemma card_goodPortSet {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    (goodPortSet k t).card = overlapLowerBound k t := by
  classical
  let posPorts : Finset (Fin (2 * k)) := Finset.univ.filter (fun j : Fin (2 * k) ↦ 0 < j.1)
  let e : {v : BlowupVertex k (aVec k t) // v ∈ goodPortSet k t} ≃
      Σ j : posPorts, Fin (aVec k t j.1) :=
    { toFun := fun ⟨v, hv⟩ ↦
        match v, hv with
        | .port j u, hv =>
            ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              obtain ⟨j', u', heq, hj'⟩ := mem_goodPortSet_iff.mp hv
              rw [(blowupPort_inj_val heq).1]
              exact hj'⟩⟩, u⟩
        | .pair _, hv => False.elim (by simp [goodPortSet] at hv)
        | .sel _, hv => False.elim (by simp [goodPortSet] at hv)
      invFun := fun ⟨⟨j, hj⟩, u⟩ ↦
        ⟨.port j u, mem_goodPortSet_iff.mpr ⟨j, u, rfl, (Finset.mem_filter.mp hj).2⟩⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with ⟨j, u⟩ | q | F
        · rfl
        · exact False.elim (by simp [goodPortSet] at hv)
        · exact False.elim (by simp [goodPortSet] at hv)
      right_inv := fun ⟨⟨j, hj⟩, u⟩ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum : (∑ j : posPorts, aVec k t j.1) = ∑ j ∈ posPorts, aVec k t j :=
    Finset.sum_coe_sort posPorts (aVec k t)
  rw [hsum, sum_aVec_pos hk t]

private def matchGoodPort (k t : ℕ) :
    BlowupVertex k (aVec k t) → BlowupVertex k (bVec k t)
  | .port j u =>
      if hj1 : j.1 = 1 then
        .port ⟨0, by omega⟩ (Fin.cast (by
          have hk1 : 1 ≤ k := by omega
          rw [bVec_zero hk1, aVec_def, hj1]) u)
      else if hj2 : 2 ≤ j.1 then
        .port j (Fin.cast (by
          have hk1 : 1 ≤ k := by omega
          rw [bVec_of_two_le hk1 t hj2, aVec_def]) u)
      else .sel ⟨seedGraph k, seedGraph_mem_orbitFamily k⟩
  | .pair _ => .sel ⟨seedGraph k, seedGraph_mem_orbitFamily k⟩
  | .sel _ => .sel ⟨seedGraph k, seedGraph_mem_orbitFamily k⟩

private lemma matchGoodPort_injOn (k t : ℕ) :
    Set.InjOn (matchGoodPort k t) (goodPortSet k t) := by
  intro v₁ hv₁ v₂ hv₂ hEq
  obtain ⟨j₁, u₁, rfl, hj₁⟩ := mem_goodPortSet_iff.mp (Finset.mem_coe.mp hv₁)
  obtain ⟨j₂, u₂, rfl, hj₂⟩ := mem_goodPortSet_iff.mp (Finset.mem_coe.mp hv₂)
  by_cases h11 : j₁.1 = 1 <;> by_cases h21 : j₂.1 = 1
  · simp only [matchGoodPort, h11, ↓reduceDIte, h21] at hEq
    have hu := (blowupPort_inj_val hEq).2
    simp only [Fin.val_cast] at hu
    exact blowupPort_eq_of_eq (Fin.ext (by omega)) hu
  · have h22 : 2 ≤ j₂.1 := by omega
    simp only [matchGoodPort, h11, ↓reduceDIte, h21, h22] at hEq
    have hj := (blowupPort_inj_val hEq).1
    have hval := congrArg Fin.val hj
    simp at hval
    omega
  · have h12 : 2 ≤ j₁.1 := by omega
    simp only [matchGoodPort, h11, ↓reduceDIte, h12, h21] at hEq
    have hj := (blowupPort_inj_val hEq).1
    have hval := congrArg Fin.val hj
    simp at hval
    omega
  · have h12 : 2 ≤ j₁.1 := by omega
    have h22 : 2 ≤ j₂.1 := by omega
    simp only [matchGoodPort, h11, ↓reduceDIte, h12, h21, h22] at hEq
    have hpair := blowupPort_inj_val hEq
    simp only [Fin.val_cast] at hpair
    exact blowupPort_eq_of_eq hpair.1 hpair.2

private noncomputable def goodPortCardIso {k t : ℕ} (hk : 2 ≤ k)
    (v : BlowupVertex k (aVec k t)) (hv : v ∈ goodPortSet k t) :
    (blowupGraph k (aVec k t)).vertexCard v ≃g
      (blowupGraph k (bVec k t)).vertexCard (matchGoodPort k t v) := by
  cases v with
  | pair _ => exact False.elim (by simp [goodPortSet] at hv)
  | sel _ => exact False.elim (by simp [goodPortSet] at hv)
  | port j u =>
    have hj : 0 < j.1 := by
      obtain ⟨j', u', heq, hj'⟩ := mem_goodPortSet_iff.mp hv
      rw [(blowupPort_inj_val heq).1]
      exact hj'
    have hk1 : 1 ≤ k := by omega
    by_cases hj1 : j.1 = 1
    · have htarget : matchGoodPort k t (.port j u) =
          .port ⟨0, by omega⟩ (Fin.cast (by rw [bVec_zero hk1, aVec_def, hj1]) u) := by
        simp [matchGoodPort, hj1]
      rw [htarget]
      have hab : ∀ i : Fin (2 * k),
          Function.update (aVec k t) j (aVec k t j - 1) i =
            Function.update (bVec k t) ⟨0, by omega⟩ (bVec k t ⟨0, by omega⟩ - 1)
              ((1 : Equiv.Perm (Fin (2 * k))) i) := by
        intro i
        rw [Equiv.Perm.coe_one, id_eq]
        by_cases hi0 : i = ⟨0, by omega⟩
        · subst hi0
          have hij : (⟨0, by omega⟩ : Fin (2 * k)) ≠ j := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          rw [Function.update_of_ne hij, Function.update_self, aVec_def, bVec_zero hk1]
          simp
        · by_cases hij : i = j
          · subst hij
            rw [Function.update_self, Function.update_of_ne hi0]
            have hi1 : i = ⟨1, by omega⟩ := Fin.ext hj1
            rw [hi1, aVec_def, bVec_one hk1]
            simp
          · rw [Function.update_of_ne hij, Function.update_of_ne hi0]
            have hi2 : 2 ≤ i.1 := by
              by_contra hlt
              have h01 : i.1 = 0 ∨ i.1 = 1 := by omega
              rcases h01 with h0 | h1
              · exact hi0 (Fin.ext h0)
              · exact hij (Fin.ext (by omega))
            rw [bVec_of_two_le hk1 t hi2, aVec_def]
      exact (blowupVertexCardPortIso k (aVec k t) j u).trans
        ((blowupIsoOfEvenPerm (1 : Equiv.Perm (Fin (2 * k))) Equiv.Perm.sign_one hab).trans
          (blowupVertexCardPortIso k (bVec k t) ⟨0, by omega⟩ _).symm)
    · have hj2 : 2 ≤ j.1 := by omega
      have htarget : matchGoodPort k t (.port j u) =
          .port j (Fin.cast (by rw [bVec_of_two_le hk1 t hj2, aVec_def]) u) := by
        simp [matchGoodPort, hj1, hj2]
      rw [htarget]
      let jPrev : Fin (2 * k) := ⟨j.1 - 1, by omega⟩
      have hjPrev_ne : jPrev ≠ j := by
        intro h; have := congrArg Fin.val h; dsimp [jPrev] at this; omega
      let σ : Equiv.Perm (Fin (2 * k)) := swap01 k * Equiv.swap jPrev j
      have hσ : Equiv.Perm.sign σ = 1 := by
        rw [Equiv.Perm.sign_mul, sign_swap01 hk1, Equiv.Perm.sign_swap hjPrev_ne]
        decide
      have hswapj : swap01 k j = j := swap01_apply_of_two_le hk1 hj2
      have hswap_ne_j : ∀ x : Fin (2 * k), x ≠ j → swap01 k x ≠ j := fun x hx h ↦
        hx ((swap01 k).injective (h.trans hswapj.symm))
      have hab : ∀ i : Fin (2 * k),
          Function.update (aVec k t) j (aVec k t j - 1) i =
            Function.update (bVec k t) j (bVec k t j - 1) (σ i) := by
        intro i
        by_cases hijP : i = jPrev
        · subst i
          rw [Function.update_of_ne hjPrev_ne]
          have hσP : σ jPrev = j := by
            change swap01 k (Equiv.swap jPrev j jPrev) = j
            rw [Equiv.swap_apply_left, hswapj]
          rw [hσP, Function.update_self, bVec_of_two_le hk1 t hj2, aVec_def]
          dsimp [jPrev]
          omega
        · by_cases hij : i = j
          · subst i
            rw [Function.update_self]
            have hσj : σ j = swap01 k jPrev := by
              change swap01 k (Equiv.swap jPrev j j) = swap01 k jPrev
              rw [Equiv.swap_apply_right]
            rw [hσj, Function.update_of_ne (hswap_ne_j jPrev hjPrev_ne), ← aVec_eq_bVec_swap01]
            rw [aVec_def, aVec_def]
            dsimp [jPrev]
            omega
          · rw [Function.update_of_ne hij]
            have hσi : σ i = swap01 k i := by
              change swap01 k (Equiv.swap jPrev j i) = swap01 k i
              rw [Equiv.swap_apply_of_ne_of_ne hijP hij]
            rw [hσi, Function.update_of_ne (hswap_ne_j i hij), ← aVec_eq_bVec_swap01]
      exact (blowupVertexCardPortIso k (aVec k t) j u).trans
        ((blowupIsoOfEvenPerm σ hσ hab).trans
          (blowupVertexCardPortIso k (bVec k t) j _).symm)

/-- Fixed-$r$ overlap bound: for every `k ≥ 2` and `t : ℕ`,
`b(G_{2k, t}, H_{2k, t}) ≥ L_{2k, t} = (2k - 1)t + k(2k + 1) - 1`. -/
theorem mainGraph_deckOverlap_ge {k : ℕ} (hk : 2 ≤ k) (t : ℕ) :
    overlapLowerBound k t ≤ (mainGraphG k t).deckOverlap (mainGraphH k t) := by
  let eG : Fin (orderCount k t) ≃ BlowupVertex k (aVec k t) :=
    (mainGraphG_iso_blowup k t).toEquiv
  let eH : Fin (orderCount k t) ≃ BlowupVertex k (bVec k t) :=
    (mainGraphH_iso_blowup k t).toEquiv
  let S : Finset (Fin (orderCount k t)) := (goodPortSet k t).map eG.symm.toEmbedding
  have hS : S.card = overlapLowerBound k t := by
    rw [Finset.card_map, card_goodPortSet (by omega)]
  rw [← hS]
  let ι : Fin (orderCount k t) → Fin (orderCount k t) :=
    fun x ↦ eH.symm (matchGoodPort k t (eG x))
  refine SimpleGraph.le_deckOverlap_of_injOn
      (G := mainGraphG k t) (H := mainGraphH k t) (S := S) (ι := ι) ?_ ?_
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding, S] at hx hy
    rcases hx with ⟨vx, hvx, rfl⟩
    rcases hy with ⟨vy, hvy, rfl⟩
    have hxy' : ι (eG.symm vx) = ι (eG.symm vy) := hxy
    dsimp [ι] at hxy'
    rw [eG.apply_symm_apply, eG.apply_symm_apply] at hxy'
    have hmap : matchGoodPort k t vx = matchGoodPort k t vy := eH.symm.injective hxy'
    have hveq : vx = vy := matchGoodPort_injOn k t hvx hvy hmap
    rw [hveq]
  · intro x hx
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, S] at hx
    rcases hx with ⟨v, hv, rfl⟩
    let ψ := goodPortCardIso hk v hv
    have e1 : (mainGraphG k t).vertexCard (eG.symm v) ≃g
        (blowupGraph k (aVec k t)).vertexCard v := by
      have h := (mainGraphG_iso_blowup k t).vertexCard (eG.symm v)
      have happly : (mainGraphG_iso_blowup k t) (eG.symm v) = v := eG.apply_symm_apply v
      rwa [happly] at h
    have e2 : (blowupGraph k (bVec k t)).vertexCard (matchGoodPort k t v) ≃g
        (mainGraphH k t).vertexCard (ι (eG.symm v)) := by
      have h := (mainGraphH_iso_blowup k t).symm.vertexCard (matchGoodPort k t v)
      have happly : (mainGraphH_iso_blowup k t).symm (matchGoodPort k t v) = ι (eG.symm v) := by
        change eH.symm (matchGoodPort k t v) = eH.symm (matchGoodPort k t (eG (eG.symm v)))
        rw [eG.apply_symm_apply]
      rwa [happly] at h
    exact ⟨e1.trans (ψ.trans e2)⟩

/-- For fixed `k ≥ 2`, the guaranteed overlap ratio `L_{2k, t} / n_{2k, t}` converges to
`1 - 1 / (2k)` as `t → ∞`. -/
theorem tendsto_overlapLowerBound_div_orderCount {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto
      (fun t : ℕ ↦ (overlapLowerBound k t : ℝ) / (orderCount k t : ℝ))
      Filter.atTop (nhds (1 - 1 / (2 * k : ℝ))) := by
  have hk0 : (2 * k : ℝ) ≠ 0 := by positivity
  have h1 : 1 ≤ k * (2 * k + 1) := by nlinarith
  have h2k : 1 ≤ 2 * k := by omega
  have hfn : (fun t : ℕ ↦ (overlapLowerBound k t : ℝ) / (orderCount k t : ℝ)) =
      fun t : ℕ ↦
        (((k * (2 * k + 1) - 1 : ℕ) : ℝ) + ((2 * k - 1 : ℕ) : ℝ) * (t : ℝ)) /
          (((k * (2 * k + 1) + nonportCount k : ℕ) : ℝ) + ((2 * k : ℕ) : ℝ) * (t : ℝ)) := by
    ext t
    have hnum_nat : overlapLowerBound k t = (k * (2 * k + 1) - 1) + (2 * k - 1) * t := by
      rw [overlapLowerBound_def]
      omega
    have hden_nat : orderCount k t = (k * (2 * k + 1) + nonportCount k) + (2 * k) * t := by
      rw [orderCount_def]
      ring
    rw [hnum_nat, hden_nat]
    push_cast
    rfl
  have hlim := tendsto_add_mul_div_add_mul_atTop_nhds
    (((k * (2 * k + 1) - 1 : ℕ) : ℝ))
    (((k * (2 * k + 1) + nonportCount k : ℕ) : ℝ))
    (((2 * k - 1 : ℕ) : ℝ))
    (d := ((2 * k : ℕ) : ℝ)) (by exact_mod_cast (by omega : 2 * k ≠ 0))
  have hval : (((2 * k - 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ)) = 1 - 1 / (2 * k : ℝ) := by
    rw [Nat.cast_sub h2k, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hk0]
  rw [hfn, ← hval]
  exact hlim

/-- Asymptotic `liminf` bound of the main fixed-$r$ theorem:
`1 - 1 / (2k) ≤ liminf_{t → ∞} b(G_{2k, t}, H_{2k, t}) / n_{2k, t}`. -/
theorem le_liminf_mainGraph_overlap_fraction {k : ℕ} (hk : 2 ≤ k) :
    1 - 1 / (2 * k : ℝ) ≤
      Filter.liminf
        (fun t : ℕ ↦ (((mainGraphG k t).deckOverlap (mainGraphH k t) : ℝ) / (orderCount k t : ℝ)))
        Filter.atTop := by
  let u : ℕ → ℝ := fun t ↦ (overlapLowerBound k t : ℝ) / (orderCount k t : ℝ)
  let v : ℕ → ℝ :=
    fun t ↦ (((mainGraphG k t).deckOverlap (mainGraphH k t) : ℝ) / (orderCount k t : ℝ))
  have hlim : Filter.liminf u Filter.atTop = 1 - 1 / (2 * k : ℝ) :=
    (tendsto_overlapLowerBound_div_orderCount hk).liminf_eq
  have hle : ∀ᶠ t in Filter.atTop, u t ≤ v t := Filter.Eventually.of_forall fun t ↦ by
    have hden : (0 : ℝ) ≤ (orderCount k t : ℝ) := Nat.cast_nonneg _
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (mainGraph_deckOverlap_ge hk t)) hden
  have hu_bdd : Filter.atTop.IsBoundedUnder (· ≥ ·) u :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun t ↦
      show (0 : ℝ) ≤ u t from div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))⟩
  have hv_le1 : ∀ t : ℕ, v t ≤ 1 := fun t ↦ by
    have hpos : 0 < orderCount k t := by
      rw [orderCount_def]
      nlinarith
    have hcard : (mainGraphG k t).deckOverlap (mainGraphH k t) ≤ orderCount k t := by
      simpa using (mainGraphG k t).deckOverlap_le_card (mainGraphH k t)
    exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (Nat.cast_le.mpr hcard)
  have hv_cobdd : Filter.atTop.IsCoboundedUnder (· ≥ ·) v :=
    Filter.IsBoundedUnder.isCoboundedUnder_ge
      ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall hv_le1)⟩
  rw [← hlim]
  exact Filter.liminf_le_liminf hle hu_bdd hv_cobdd

/-- Combined fixed-$r$ overlap theorem: for every even `r = 2k ≥ 4` and `t ≥ 1`, `mainGraphG k t`
and `mainGraphH k t` are connected, nonisomorphic, have equal degree sequences, have order
`orderCount k t`, and satisfy `overlapLowerBound k t ≤ b(G_{2k, t}, H_{2k, t})` with asymptotic
ratio `liminf ≥ 1 - 1 / (2k)`. -/
theorem thm_main {k : ℕ} (hk : 2 ≤ k) :
    (∀ t ≥ 1,
      (mainGraphG k t).Connected ∧
      (mainGraphH k t).Connected ∧
      IsEmpty (mainGraphG k t ≃g mainGraphH k t) ∧
      SimpleGraph.SameDegreeSequence (mainGraphG k t) (mainGraphH k t) ∧
      Fintype.card (Fin (orderCount k t)) = orderCount k t ∧
      overlapLowerBound k t ≤ (mainGraphG k t).deckOverlap (mainGraphH k t)) ∧
    1 - 1 / (2 * k : ℝ) ≤
      Filter.liminf
        (fun t : ℕ ↦ (((mainGraphG k t).deckOverlap (mainGraphH k t) : ℝ) / (orderCount k t : ℝ)))
        Filter.atTop := by
  refine ⟨fun t ht ↦ ?_, le_liminf_mainGraph_overlap_fraction hk⟩
  exact ⟨mainGraphG_connected hk t, mainGraphH_connected hk t, mainGraph_not_iso hk ht,
    mainGraph_sameDegreeSequence hk t, Fintype.card_fin (orderCount k t),
    mainGraph_deckOverlap_ge hk t⟩

end FixedROverlap

/-! ### Full-Deck Limit Corollary (`cor:limsup`) -/

section LimsupCorollary

/-- For every `ε > 0` and every `N : ℕ`, there exists an order `n ≥ N` having connected
nonisomorphic graphs `G, H : SimpleGraph (Fin n)` with the same degree sequence and
`b(G, H) > (1 - ε) n`. -/
theorem exists_ge_connected_not_iso_sameDegreeSequence_overlap_gt
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n ≥ N, ∃ G H : SimpleGraph (Fin n),
      G.Connected ∧ H.Connected ∧ IsEmpty (G ≃g H) ∧ SimpleGraph.SameDegreeSequence G H ∧
        (1 - ε) * (n : ℝ) < (G.deckOverlap H : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  let k : ℕ := max 2 (m + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hmk : (m : ℝ) + 1 ≤ (2 * k : ℝ) := by
    have hle : m + 1 ≤ 2 * k := by omega
    exact_mod_cast hle
  have hinv : 1 / (2 * k : ℝ) < ε := by
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    exact (one_div_le_one_div_of_le hpos hmk).trans_lt hm
  have hlt : 1 - ε < 1 - 1 / (2 * k : ℝ) := by linarith
  have htend := tendsto_overlapLowerBound_div_orderCount hk2
  have hev : ∀ᶠ t : ℕ in Filter.atTop,
      1 - ε < (overlapLowerBound k t : ℝ) / (orderCount k t : ℝ) :=
    (tendsto_order.1 htend).1 (1 - ε) hlt
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T, hT⟩ := hev
  let t : ℕ := max 1 (max T N)
  have ht1 : 1 ≤ t := le_max_left _ _
  have htT : T ≤ t := (le_max_left T N).trans (le_max_right 1 _)
  have htN : N ≤ t := (le_max_right T N).trans (le_max_right 1 _)
  have hnN : N ≤ orderCount k t := by
    rw [orderCount_def]
    have h2kt : t ≤ 2 * k * t := by nlinarith
    omega
  have hfrac : 1 - ε < (overlapLowerBound k t : ℝ) / (orderCount k t : ℝ) := hT t htT
  have hn_pos : (0 : ℝ) < (orderCount k t : ℝ) := by
    have hpos : 0 < orderCount k t := by rw [orderCount_def]; nlinarith
    exact Nat.cast_pos.mpr hpos
  have hmul_lt : (1 - ε) * (orderCount k t : ℝ) < (overlapLowerBound k t : ℝ) :=
    (lt_div_iff₀ hn_pos).mp hfrac
  have hover_le : (overlapLowerBound k t : ℝ) ≤
      ((mainGraphG k t).deckOverlap (mainGraphH k t) : ℝ) :=
    Nat.cast_le.mpr (mainGraph_deckOverlap_ge hk2 t)
  exact ⟨orderCount k t, hnN, mainGraphG k t, mainGraphH k t, mainGraphG_connected hk2 t,
    mainGraphH_connected hk2 t, mainGraph_not_iso hk2 ht1, mainGraph_sameDegreeSequence hk2 t,
    hmul_lt.trans_le hover_le⟩

/-- For every `ε > 0`, infinitely many orders `n` have connected nonisomorphic graphs with the same
degree sequence and more than `(1 - ε) n` common cards. -/
theorem infinite_connected_not_iso_sameDegreeSequence_overlap_gt
    {ε : ℝ} (hε : 0 < ε) :
    Set.Infinite {n : ℕ | ∃ G H : SimpleGraph (Fin n),
      G.Connected ∧ H.Connected ∧ IsEmpty (G ≃g H) ∧ SimpleGraph.SameDegreeSequence G H ∧
        (1 - ε) * (n : ℝ) < (G.deckOverlap H : ℝ)} := by
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  obtain ⟨n, hn, G, H, hG, hH, hne, hdeg, hov⟩ :=
    exists_ge_connected_not_iso_sameDegreeSequence_overlap_gt hε (N + 1)
  exact ⟨n, ⟨G, H, hG, hH, hne, hdeg, hov⟩, by omega⟩

/-- Maximum deck-overlap asymptotic: `limsup_{n → ∞} maxDeckOverlap n / n = 1`. -/
theorem limsup_maxDeckOverlap_div_eq_one :
    Filter.limsup (fun n : ℕ ↦ (SimpleGraph.maxDeckOverlap n : ℝ) / (n : ℝ)) Filter.atTop = 1 := by
  let f : ℕ → ℝ := fun n ↦ (SimpleGraph.maxDeckOverlap n : ℝ) / (n : ℝ)
  have hf_le1 : ∀ n : ℕ, f n ≤ 1 := fun n ↦ by
    cases n with
    | zero => simp [f]
    | succ m =>
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hle : (SimpleGraph.maxDeckOverlap (m + 1) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (SimpleGraph.maxDeckOverlap_le (m + 1))
      exact (div_le_one hpos).mpr hle
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hf_bdd : Filter.atTop.IsBoundedUnder (· ≤ ·) f :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall hf_le1)⟩
  have hf_cobdd : Filter.atTop.IsCoboundedUnder (· ≤ ·) f :=
    Filter.IsBoundedUnder.isCoboundedUnder_le
      ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ show (0 : ℝ) ≤ f n from
        hf_nonneg n)⟩
  have hupper : Filter.limsup f Filter.atTop ≤ 1 :=
    Filter.limsup_le_of_le hf_cobdd
      (Filter.eventually_map.mpr (Filter.Eventually.of_forall hf_le1))
  have hlower_eps : ∀ ε : ℝ, 0 < ε → 1 - ε ≤ Filter.limsup f Filter.atTop := by
    intro ε hε
    refine Filter.le_limsup_of_frequently_le ?_ hf_bdd
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, G, H, _, _, hne, _, hov⟩ :=
      exists_ge_connected_not_iso_sameDegreeSequence_overlap_gt hε (max N 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := (le_max_right N 1).trans hn
      exact Nat.cast_pos.mpr this
    have hfrac_lt : 1 - ε < (G.deckOverlap H : ℝ) / (n : ℝ) := (lt_div_iff₀ hn_pos).mpr hov
    have hle_max : (G.deckOverlap H : ℝ) / (n : ℝ) ≤ f n :=
      div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (SimpleGraph.le_maxDeckOverlap_of_not_iso hne)) hn_pos.le
    exact ⟨n, (le_max_left N 1).trans hn, (hfrac_lt.trans_le hle_max).le⟩
  refine le_antisymm hupper ?_
  by_contra hlt
  push Not at hlt
  have hpos : 0 < (1 - Filter.limsup f Filter.atTop) / 2 := by linarith
  have hle := hlower_eps ((1 - Filter.limsup f Filter.atTop) / 2) hpos
  linarith

end LimsupCorollary

/-! ### Exact Rational Identities for `r = 4, 6, 10` (`sec:plot`) -/

section PlotIdentities

/-- Exact size `|F_6| = 60` of the even-permutation seed orbit for `k = 3` (`r = 6`). -/
theorem card_orbitFamily_three : (orbitFamily 3).card = 60 := by
  have h := card_orbitFamily_mul (k := 3) (by omega)
  norm_num [Nat.factorial] at h
  omega

/-- Exact size `|F_{10}| = 15120` of the even-permutation seed orbit for `k = 5` (`r = 10`). -/
theorem card_orbitFamily_five : (orbitFamily 5).card = 15120 := by
  have h := card_orbitFamily_mul (k := 5) (by omega)
  norm_num [Nat.factorial] at h
  omega

/-- Exact nonport count `C_6 = 75` for `k = 3` (`r = 6`). -/
theorem nonportCount_three : nonportCount 3 = 75 := by
  have hcho : (2 * 3).choose 2 = 15 := by decide
  have horb := card_orbitFamily_three
  have hcard := card_orbitFamily (k := 3) (by omega)
  have hnp := nonportCount_eq (k := 3) (by omega)
  omega

/-- Exact nonport count `C_{10} = 15165` for `k = 5` (`r = 10`). -/
theorem nonportCount_five : nonportCount 5 = 15165 := by
  have hcho : (2 * 5).choose 2 = 45 := by decide
  have horb := card_orbitFamily_five
  have hcard := card_orbitFamily (k := 5) (by omega)
  have hnp := nonportCount_eq (k := 5) (by omega)
  omega

/-- Linear formula `n_{4, t} = 4t + 22` for `k = 2`. -/
theorem orderCount_two (t : ℕ) : orderCount 2 t = 4 * t + 22 := by
  have h := nonportCount_two
  rw [orderCount_def]
  omega

/-- Linear formula `L_{4, t} = 3t + 9` for `k = 2`. -/
theorem overlapLowerBound_two (t : ℕ) : overlapLowerBound 2 t = 3 * t + 9 := by
  rw [overlapLowerBound_def]
  omega

/-- Linear formula `n_{6, t} = 6t + 96` for `k = 3`. -/
theorem orderCount_three (t : ℕ) : orderCount 3 t = 6 * t + 96 := by
  have h := nonportCount_three
  rw [orderCount_def]
  omega

/-- Linear formula `L_{6, t} = 5t + 20` for `k = 3`. -/
theorem overlapLowerBound_three (t : ℕ) : overlapLowerBound 3 t = 5 * t + 20 := by
  rw [overlapLowerBound_def]
  omega

/-- Linear formula `n_{10, t} = 10t + 15220` for `k = 5`. -/
theorem orderCount_five (t : ℕ) : orderCount 5 t = 10 * t + 15220 := by
  have h := nonportCount_five
  rw [orderCount_def]
  omega

/-- Linear formula `L_{10, t} = 9t + 54` for `k = 5`. -/
theorem overlapLowerBound_five (t : ℕ) : overlapLowerBound 5 t = 9 * t + 54 := by
  rw [overlapLowerBound_def]
  omega

/-- Exact rational identity for `r = 4` (`k = 2`):
`L_{4,t} / n_{4,t} = 3 / 4 - 7.5 / n_{4,t}`. -/
theorem overlapFraction_eq_two (t : ℕ) :
    (overlapLowerBound 2 t : ℝ) / (orderCount 2 t : ℝ) =
      3 / 4 - (15 / 2 : ℝ) / (orderCount 2 t : ℝ) := by
  rw [overlapLowerBound_two, orderCount_two]
  push_cast
  have hden : (4 * (t : ℝ) + 22) ≠ 0 := by positivity
  calc (3 * (t : ℝ) + 9) / (4 * (t : ℝ) + 22)
      = ((3 / 4 : ℝ) * (4 * (t : ℝ) + 22) - 15 / 2) / (4 * (t : ℝ) + 22) := by ring
    _ = 3 / 4 - (15 / 2 : ℝ) / (4 * (t : ℝ) + 22) := by
        rw [sub_div, mul_div_cancel_right₀ _ hden]

/-- Exact rational identity for `r = 6` (`k = 3`):
`L_{6,t} / n_{6,t} = 5 / 6 - 60 / n_{6,t}`. -/
theorem overlapFraction_eq_three (t : ℕ) :
    (overlapLowerBound 3 t : ℝ) / (orderCount 3 t : ℝ) =
      5 / 6 - (60 : ℝ) / (orderCount 3 t : ℝ) := by
  rw [overlapLowerBound_three, orderCount_three]
  push_cast
  have hden : (6 * (t : ℝ) + 96) ≠ 0 := by positivity
  calc (5 * (t : ℝ) + 20) / (6 * (t : ℝ) + 96)
      = ((5 / 6 : ℝ) * (6 * (t : ℝ) + 96) - 60) / (6 * (t : ℝ) + 96) := by ring
    _ = 5 / 6 - (60 : ℝ) / (6 * (t : ℝ) + 96) := by
        rw [sub_div, mul_div_cancel_right₀ _ hden]

/-- Exact rational identity for `r = 10` (`k = 5`):
`L_{10,t} / n_{10,t} = 9 / 10 - 13644 / n_{10,t}`. -/
theorem overlapFraction_eq_five (t : ℕ) :
    (overlapLowerBound 5 t : ℝ) / (orderCount 5 t : ℝ) =
      9 / 10 - (13644 : ℝ) / (orderCount 5 t : ℝ) := by
  rw [overlapLowerBound_five, orderCount_five]
  push_cast
  have hden : (10 * (t : ℝ) + 15220) ≠ 0 := by positivity
  calc (9 * (t : ℝ) + 54) / (10 * (t : ℝ) + 15220)
      = ((9 / 10 : ℝ) * (10 * (t : ℝ) + 15220) - 13644) / (10 * (t : ℝ) + 15220) := by ring
    _ = 9 / 10 - (13644 : ℝ) / (10 * (t : ℝ) + 15220) := by
        rw [sub_div, mul_div_cancel_right₀ _ hden]

end PlotIdentities

end Papers.arxiv_2608_11930
