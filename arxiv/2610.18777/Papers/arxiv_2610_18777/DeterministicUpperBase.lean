module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mehra, Sagnik Mukhopadhyay, Vihan
   Shah, "Bipartite Matching with Few Rounds of Demand Queries", arXiv:2610.18777,
   https://arxiv.org/abs/2610.18777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18777.Models

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Upper Bounds for Demand and Demand-OR Queries

Formalizes Section 6.1 and the one-round Demand-OR vertex-cover proposition of
"Bipartite Matching with Few Rounds of Demand Queries" (`arXiv:2610.18777`, `deterministic.tex`).

## Main definitions

- `depthParam`: `D = 1 + ⌈log₂ n⌉`.
- `lambdaParam`: `Λ = log(2 + k q / n)`.
- `listRecoveryAlg`, `batchGreedyAlg`, `groupsAlg`, `blocksAlg`, `onePassAlg`:
  explicit deterministic Demand-OR and demand-query algorithms.

## Main results

- `deterministic_list_recovery` (`lem:deterministic-list-recovery`):
  parallel recovery of `min b |N_S(u)|` neighbours in `D` rounds and `≤ 2b` Demand-OR queries.
- `deterministic_batch_greedy` (`lem:deterministic-batch`):
  sequential greedy execution on a batch of size `≤ b` in `D` rounds and `≤ 2b²` Demand-OR
  queries.
- `deterministic_groups` (`lem:deterministic-groups`):
  `2g`-approximation with matching/cover certificate (and maximal matching for `g = 1`) in
  `D * (2√2 n / √(g q) + 2)` rounds and `≤ q` Demand-OR queries per round.
- `deterministic_blocks` (`lem:deterministic-blocks`):
  one-round `O(n² / q)`-approximation with matching and vertex-cover certificate.
- `deterministic_one_pass` (`lem:deterministic-one-pass`):
  `k`-round `q`-query single-pass algorithm with `|C| ≤ (⌈n/k⌉ + 1) |M|`.
- `deterministic_tradeoff_upper_with_cover`:
  upper-bound part of `thm:deterministic-tradeoff` together with matching/cover certificates
  (`cor:deterministic-certificates`).
- `deterministic_or_vertex_cover_one_round` (`prop:deterministic-or-vertex-cover`):
  one-round `O(n² / q)`-approximate minimum vertex cover via Demand-OR queries.
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Section 6 parameters -/

/-- Logarithmic depth parameter `D = 1 + ⌈log₂ n⌉`. -/
def depthParam (n : ℕ) : ℕ := 1 + Nat.clog 2 n

/-- Logarithmic adversary parameter `Λ = log(2 + k q / n)`. -/
noncomputable def lambdaParam (n k q : ℕ) : ℝ :=
  Real.log (2 + (k * q : ℝ) / n)

/-- `depthParam n` unfolds to `1 + Nat.clog 2 n`. -/
theorem depthParam_eq (n : ℕ) : depthParam n = 1 + Nat.clog 2 n := by rfl

/-- `lambdaParam n k q` unfolds to `Real.log (2 + (k * q : ℝ) / n)`. -/
theorem lambdaParam_eq (n k q : ℕ) : lambdaParam n k q = Real.log (2 + (k * q : ℝ) / n) := by rfl

/-- `depthParam n` is strictly positive for all `n`. -/
theorem depthParam_pos (n : ℕ) : 0 < depthParam n := by
  unfold depthParam
  omega

/-- `lambdaParam n k q` is strictly positive whenever `n > 0`. -/
theorem lambdaParam_pos {n k q : ℕ} (hn : 0 < n) : 0 < lambdaParam n k q := by
  unfold lambdaParam
  apply Real.log_pos
  have hnn : (0 : ℝ) ≤ (k * q : ℝ) / n := by positivity
  linarith

/-! ### Lemma `lem:deterministic-list-recovery` -/

section ListRecovery

/-- Dyadic cell at level `j` (`0 ≤ j ≤ d`) with index `idx`, intersected with `S`. -/
private def dyadicCell {n : ℕ} (d : ℕ) (S : Finset (Fin n)) (j idx : ℕ) : Finset (Fin n) :=
  S.filter fun v ↦ v.val / 2 ^ (d - j) = idx

private lemma dyadicCell_zero {n : ℕ} {d : ℕ} (hd : n ≤ 2 ^ d) (S : Finset (Fin n)) :
    dyadicCell d S 0 0 = S := by
  ext v
  simp only [dyadicCell, Finset.mem_filter, Nat.sub_zero, and_iff_left_iff_imp]
  intro _
  exact Nat.div_eq_of_lt (lt_of_lt_of_le v.isLt hd)

private lemma dyadicCell_split {n : ℕ} {d j : ℕ} (hj : j < d) (S : Finset (Fin n))
    (idx : ℕ) (v : Fin n) :
    v ∈ dyadicCell d S j idx ↔
      v ∈ dyadicCell d S (j + 1) (2 * idx) ∨ v ∈ dyadicCell d S (j + 1) (2 * idx + 1) := by
  simp only [dyadicCell, Finset.mem_filter]
  have hpow : 2 ^ (d - j) = 2 ^ (d - (j + 1)) * 2 := by
    have : d - j = d - (j + 1) + 1 := by omega
    rw [this, pow_succ]
  constructor
  · rintro ⟨hvS, hdiv⟩
    rw [hpow, ← Nat.div_div_eq_div_mul] at hdiv
    set q := v.val / 2 ^ (d - (j + 1))
    have hrem : q = 2 * (q / 2) ∨ q = 2 * (q / 2) + 1 := by omega
    rw [hdiv] at hrem
    rcases hrem with h | h
    · exact Or.inl ⟨hvS, h⟩
    · exact Or.inr ⟨hvS, h⟩
  · rintro (⟨hvS, hdiv⟩ | ⟨hvS, hdiv⟩)
    · refine ⟨hvS, ?_⟩
      rw [hpow, ← Nat.div_div_eq_div_mul, hdiv]
      omega
    · refine ⟨hvS, ?_⟩
      rw [hpow, ← Nat.div_div_eq_div_mul, hdiv]
      omega

private def listRecoveryDescent {n : ℕ} (d b : ℕ) (u : Fin n) (S : Finset (Fin n)) :
    (rem j : ℕ) → (idxs : List ℕ) → idxs.length ≤ b →
      DetDemandORAlg n (List ℕ) rem (2 * b)
  | 0, _, idxs, _ => .done idxs
  | rem + 1, j, idxs, hlen =>
      let children : List ℕ := idxs.flatMap fun idx ↦ [2 * idx, 2 * idx + 1]
      let queries : List (DemandORQuery n) :=
        children.map fun c ↦ ⟨u, dyadicCell d S (j + 1) c⟩
      have hqlen : queries.length ≤ 2 * b := by
        have hclen : children.length = 2 * idxs.length := by
          dsimp only [children]
          clear hlen
          induction idxs with
          | nil => simp
          | cons a as ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
            omega
        rw [List.length_map, hclen]
        omega
      .step queries hqlen fun ans ↦
        let posChildren : List ℕ :=
          (List.finRange children.length).filterMap fun i ↦
            if ans ⟨i.1, by simp [queries]⟩ then some children[i] else none
        let retained : List ℕ := posChildren.take b
        listRecoveryDescent d b u S rem (j + 1) retained (by simp [retained])

private lemma listRecoveryDescent_inv {n : ℕ} (d b : ℕ) (G : BipartiteGraph n)
    (u : Fin n) (S : Finset (Fin n)) :
    ∀ (rem j : ℕ), j + rem = d → ∀ (idxs : List ℕ) (hlen : idxs.length ≤ b),
      idxs.Nodup →
      (∀ idx ∈ idxs, (leftNeighborsIn G (dyadicCell d S j idx) u).Nonempty) →
      (idxs.length = b ∨ ∀ v ∈ leftNeighborsIn G S u, v.val / 2 ^ (d - j) ∈ idxs) →
      let res := (listRecoveryDescent d b u S rem j idxs hlen).eval G
      res.Nodup ∧ res.length ≤ b ∧
        (∀ idx ∈ res, (leftNeighborsIn G (dyadicCell d S d idx) u).Nonempty) ∧
        (res.length = b ∨ ∀ v ∈ leftNeighborsIn G S u, v.val ∈ res) := by
  intro rem
  induction rem with
  | zero =>
    intro j hj idxs hlen hnd hpos hcov
    have hjd : j = d := by omega
    subst hjd
    simp only [listRecoveryDescent, DetDemandORAlg.eval_done]
    refine ⟨hnd, hlen, hpos, ?_⟩
    rcases hcov with heq | hall
    · exact Or.inl heq
    · right
      intro v hv
      simpa using hall v hv
  | succ rem ih =>
    intro j hj idxs hlen hnd hpos hcov
    simp only [listRecoveryDescent, DetDemandORAlg.eval_step, Fin.getElem_fin]
    set children : List ℕ := idxs.flatMap fun idx ↦ [2 * idx, 2 * idx + 1]
    set queries : List (DemandORQuery n) :=
      children.map fun c ↦ ⟨u, dyadicCell d S (j + 1) c⟩
    set posChildren : List ℕ :=
      (List.finRange children.length).filterMap fun i ↦
        if demOR G (queries[i.1]'(by simp [queries])) then some children[i.1] else none
    set retained : List ℕ := posChildren.take b
    have hchildren_nd : children.Nodup := by
      have : ∀ l : List ℕ, l.Nodup → (l.flatMap fun idx ↦ [2 * idx, 2 * idx + 1]).Nodup := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ih' =>
          rw [List.nodup_cons] at hl
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
          refine ⟨?_, ?_, ih' hl.2⟩
          · intro hmem
            rcases List.mem_cons.mp hmem with heq | hmem'
            · omega
            · rcases List.mem_flatMap.mp hmem' with ⟨x, hx, hxmem⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hxmem
              rcases hxmem with h | h
              · have hax : a = x := by omega
                exact hl.1 (hax ▸ hx)
              · omega
          · intro hmem
            rcases List.mem_flatMap.mp hmem with ⟨x, hx, hxmem⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hxmem
            rcases hxmem with h | h
            · omega
            · have hax : a = x := by omega
              exact hl.1 (hax ▸ hx)
      exact this idxs hnd
    have hmem_pos : ∀ c : ℕ, c ∈ posChildren ↔
        c ∈ children ∧ (leftNeighborsIn G (dyadicCell d S (j + 1) c) u).Nonempty := by
      intro c
      simp only [posChildren, List.mem_filterMap, List.mem_finRange, true_and]
      constructor
      · rintro ⟨i, hi⟩
        split_ifs at hi with hdem
        · simp only [Option.some.injEq] at hi
          subst hi
          refine ⟨List.getElem_mem i.isLt, ?_⟩
          simp only [queries, List.getElem_map, demOR_eq_true_iff] at hdem
          rcases hdem with ⟨v, hvcell, hGuv⟩
          exact ⟨v, mem_leftNeighborsIn.mpr ⟨hvcell, hGuv⟩⟩
      · rintro ⟨hc, ⟨v, hv⟩⟩
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc
        refine ⟨i, ?_⟩
        have hdem : demOR G (queries[i.1]'(by simp [queries])) = true := by
          simp only [queries, List.getElem_map, demOR_eq_true_iff]
          exact ⟨v, (mem_leftNeighborsIn.mp hv).1, (mem_leftNeighborsIn.mp hv).2⟩
        simp [hdem]
    have hpos_nd : posChildren.Nodup := by
      have hinj : ∀ (i₁ i₂ : Fin children.length), children[i₁] = children[i₂] → i₁ = i₂ := by
        intro i₁ i₂ heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hchildren_nd).mp heq)
      have h1 : (List.finRange children.length).Nodup := List.nodup_finRange _
      have : ∀ (l : List (Fin children.length)), l.Nodup →
          (l.filterMap fun i ↦
            if demOR G (queries[i.1]'(by simp [queries]))
            then some children[i.1] else none).Nodup := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ih' =>
          rw [List.nodup_cons] at hl
          simp only [List.filterMap_cons]
          split_ifs with hdem
          · rw [List.nodup_cons]
            refine ⟨?_, ih' hl.2⟩
            intro hmem
            simp only [List.mem_filterMap] at hmem
            rcases hmem with ⟨x, hx, hfx⟩
            split_ifs at hfx with hdx
            · simp only [Option.some.injEq] at hfx
              have hax : x = a := hinj x a hfx
              exact hl.1 (hax ▸ hx)
          · exact ih' hl.2
      exact this _ h1
    have hret_nd : retained.Nodup := hpos_nd.take
    have hret_pos : ∀ c ∈ retained,
        (leftNeighborsIn G (dyadicCell d S (j + 1) c) u).Nonempty := by
      intro c hc
      exact (hmem_pos c).mp (List.mem_of_mem_take hc) |>.2
    have hret_cov : retained.length = b ∨
        ∀ v ∈ leftNeighborsIn G S u, v.val / 2 ^ (d - (j + 1)) ∈ retained := by
      by_cases hge : b ≤ posChildren.length
      · left
        simp [retained, Nat.min_eq_left hge]
      · have hlt : posChildren.length < b := lt_of_not_ge hge
        have hret_eq : retained = posChildren := List.take_of_length_le hlt.le
        rcases hcov with hfull | hall
        · exfalso
          have hjlt : j < d := by omega
          have hex : ∀ idx ∈ idxs, ∃ c ∈ posChildren, c / 2 = idx := by
            intro idx hidx
            obtain ⟨v, hv⟩ := hpos idx hidx
            rw [mem_leftNeighborsIn] at hv
            rcases (dyadicCell_split hjlt S idx v).mp hv.1 with hL | hR
            · refine ⟨2 * idx, (hmem_pos _).mpr ⟨?_, ⟨v, mem_leftNeighborsIn.mpr ⟨hL, hv.2⟩⟩⟩,
                by omega⟩
              exact List.mem_flatMap.mpr ⟨idx, hidx, by simp⟩
            · refine ⟨2 * idx + 1,
                (hmem_pos _).mpr ⟨?_, ⟨v, mem_leftNeighborsIn.mpr ⟨hR, hv.2⟩⟩⟩, by omega⟩
              exact List.mem_flatMap.mpr ⟨idx, hidx, by simp⟩
          have hsub : idxs.toFinset ⊆ posChildren.toFinset.image (· / 2) := by
            intro idx hidx
            rw [List.mem_toFinset] at hidx
            obtain ⟨c, hc, hdiv⟩ := hex idx hidx
            exact Finset.mem_image.mpr ⟨c, List.mem_toFinset.mpr hc, hdiv⟩
          have hcard : b ≤ posChildren.length := by
            calc
              b = idxs.length := hfull.symm
              _ = idxs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
              _ ≤ (posChildren.toFinset.image (· / 2)).card := Finset.card_le_card hsub
              _ ≤ posChildren.toFinset.card := Finset.card_image_le
              _ = posChildren.length := List.toFinset_card_of_nodup hpos_nd
          omega
        · right
          rw [hret_eq]
          intro v hv
          have hjlt : j < d := by omega
          have hidx : v.val / 2 ^ (d - j) ∈ idxs := hall v hv
          have hvG : G (u, v) = true := (mem_leftNeighborsIn.mp hv).2
          have hpow : 2 ^ (d - j) = 2 ^ (d - (j + 1)) * 2 := by
            have : d - j = d - (j + 1) + 1 := by omega
            rw [this, pow_succ]
          set c := v.val / 2 ^ (d - (j + 1))
          have hc_eq : c = 2 * (v.val / 2 ^ (d - j)) ∨ c = 2 * (v.val / 2 ^ (d - j)) + 1 := by
            have h1 : v.val / 2 ^ (d - j) = c / 2 := by
              rw [hpow, ← Nat.div_div_eq_div_mul]
            omega
          refine (hmem_pos c).mpr ⟨?_, ⟨v, mem_leftNeighborsIn.mpr ⟨by
            simp [dyadicCell, (mem_leftNeighborsIn.mp hv).1, c], hvG⟩⟩⟩
          exact List.mem_flatMap.mpr ⟨v.val / 2 ^ (d - j), hidx, by
            rcases hc_eq with h | h <;> simp [h]⟩
    exact ih (j + 1) (by omega) retained (by simp [retained]) hret_nd hret_pos hret_cov

/-- **Lemma `lem:deterministic-list-recovery`** (`deterministic.tex:68`):
Given `u ∈ L`, `S ⊆ R`, and `b ≥ 1`, recovers `min b |N_S(u)|` distinct neighbours in
`D = 1 + ⌈log₂ n⌉` rounds and at most `2 b` Demand-OR queries per round. -/
def listRecoveryAlg (n b : ℕ) (hb : 1 ≤ b) (u : Fin n) (S : Finset (Fin n)) :
    DetDemandORAlg n (Finset (Fin n)) (depthParam n) (2 * b) :=
  have h1 : 1 ≤ 2 * b := by omega
  have hD : depthParam n = Nat.clog 2 n + 1 := by unfold depthParam; omega
  let rootAlg : DetDemandORAlg n (Finset (Fin n)) (Nat.clog 2 n + 1) (2 * b) :=
    .step [⟨u, S⟩] (by simpa using h1) fun ans ↦
      let initIdxs : List ℕ := if ans ⟨0, by simp⟩ then [0] else []
      have hinit : initIdxs.length ≤ b := by
        dsimp [initIdxs]
        split_ifs <;> simp [hb]
      (listRecoveryDescent (Nat.clog 2 n) b u S (Nat.clog 2 n) 0 initIdxs hinit).map
        fun idxs ↦
          (idxs.filterMap fun idx ↦ if h : idx < n then some ⟨idx, h⟩ else none).toFinset
  hD.symm ▸ rootAlg

theorem deterministic_list_recovery {n b : ℕ} (hb : 1 ≤ b) (u : Fin n) (S : Finset (Fin n))
    (G : BipartiteGraph n) :
    let out := (listRecoveryAlg n b hb u S).eval G
    out ⊆ leftNeighborsIn G S u ∧ out.card = min b (leftDegIn G S u) := by
  have hcast : ∀ (m₁ m₂ : ℕ) (heq : m₁ = m₂)
      (a : DetDemandORAlg n (Finset (Fin n)) m₁ (2 * b)),
      (heq ▸ a).eval G = a.eval G := by
    rintro m₁ _ rfl a; rfl
  dsimp only [listRecoveryAlg]
  rw [hcast]
  simp only [DetDemandORAlg.eval_step, DetDemandORAlg.eval_map, Fin.getElem_fin,
    List.getElem_cons_zero]
  set d := Nat.clog 2 n
  have hd : n ≤ 2 ^ d := Nat.le_pow_clog (by norm_num) n
  set ans0 : Bool := demOR G ⟨u, S⟩
  set initIdxs : List ℕ := if ans0 then [0] else []
  have hinit_len : initIdxs.length ≤ b := by
    dsimp [initIdxs]; split_ifs <;> simp [hb]
  have hinit_nd : initIdxs.Nodup := by
    dsimp [initIdxs]; split_ifs <;> simp
  have hinit_pos : ∀ idx ∈ initIdxs,
      (leftNeighborsIn G (dyadicCell d S 0 idx) u).Nonempty := by
    intro idx hidx
    dsimp [initIdxs] at hidx
    split_ifs at hidx with h0
    · simp only [List.mem_singleton] at hidx
      subst hidx
      rw [dyadicCell_zero hd S]
      rcases demOR_eq_true_iff.mp h0 with ⟨v, hvS, hG⟩
      exact ⟨v, mem_leftNeighborsIn.mpr ⟨hvS, hG⟩⟩
    · simp at hidx
  have hinit_cov : initIdxs.length = b ∨
      ∀ v ∈ leftNeighborsIn G S u, v.val / 2 ^ (d - 0) ∈ initIdxs := by
    right
    intro v hv
    have h0 : ans0 = true := demOR_eq_true_iff.mpr
      ⟨v, (mem_leftNeighborsIn.mp hv).1, (mem_leftNeighborsIn.mp hv).2⟩
    have hdiv : v.val / 2 ^ (d - 0) = 0 := by
      simp only [Nat.sub_zero]
      exact Nat.div_eq_of_lt (lt_of_lt_of_le v.isLt hd)
    rw [hdiv]
    simp [initIdxs, h0]
  obtain ⟨hnd, hlen, hpos, hcov⟩ :=
    listRecoveryDescent_inv d b G u S d 0 (by omega) initIdxs hinit_len hinit_nd hinit_pos hinit_cov
  set idxs := (listRecoveryDescent d b u S d 0 initIdxs hinit_len).eval G
  set resList : List (Fin n) :=
    idxs.filterMap fun idx ↦ if h : idx < n then some ⟨idx, h⟩ else none
  have hlt_all : ∀ idx ∈ idxs, idx < n := by
    intro idx hidx
    obtain ⟨v, hv⟩ := hpos idx hidx
    have hcell : v ∈ dyadicCell d S d idx := (mem_leftNeighborsIn.mp hv).1
    simp only [dyadicCell, Finset.mem_filter, Nat.sub_self, pow_zero, Nat.div_one] at hcell
    omega
  have hsub : resList.toFinset ⊆ leftNeighborsIn G S u := by
    intro v hv
    rw [List.mem_toFinset] at hv
    simp only [resList, List.mem_filterMap] at hv
    rcases hv with ⟨idx, hidx, hfx⟩
    split_ifs at hfx with hlt
    · simp only [Option.some.injEq] at hfx
      obtain ⟨w, hw⟩ := hpos idx hidx
      have hcell := (mem_leftNeighborsIn.mp hw).1
      simp only [dyadicCell, Finset.mem_filter, Nat.sub_self, pow_zero, Nat.div_one] at hcell
      have hvw : v = w := by
        rw [← hfx]
        exact Fin.ext hcell.2.symm
      rw [hvw]
      exact mem_leftNeighborsIn.mpr ⟨hcell.1, (mem_leftNeighborsIn.mp hw).2⟩
  have hres_card : resList.toFinset.card = idxs.length := by
    have hcard_map : resList.length = idxs.length := by
      have : ∀ l : List ℕ, (∀ x ∈ l, x < n) →
          (l.filterMap fun idx ↦ if h : idx < n then some (⟨idx, h⟩ : Fin n) else none).length =
            l.length := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ih' =>
          have ha : a < n := hl a (by simp)
          simp [ha, ih' fun x hx ↦ hl x (by simp [hx])]
      exact this idxs hlt_all
    have hres_nd : resList.Nodup := by
      have : ∀ l : List ℕ, l.Nodup → (∀ x ∈ l, x < n) →
          (l.filterMap fun idx ↦ if h : idx < n then some (⟨idx, h⟩ : Fin n) else none).Nodup := by
        intro l hln hl
        induction l with
        | nil => simp
        | cons a as ih' =>
          rw [List.nodup_cons] at hln
          have ha : a < n := hl a (by simp)
          simp only [List.filterMap_cons, ha, ↓reduceDIte, List.nodup_cons]
          refine ⟨?_, ih' hln.2 fun x hx ↦ hl x (by simp [hx])⟩
          intro hmem
          simp only [List.mem_filterMap] at hmem
          rcases hmem with ⟨x, hx, hfx⟩
          split_ifs at hfx with hxl
          · simp only [Option.some.injEq, Fin.mk.injEq] at hfx
            exact hln.1 (hfx ▸ hx)
      exact this idxs hnd hlt_all
    rw [List.toFinset_card_of_nodup hres_nd, hcard_map]
  refine ⟨hsub, ?_⟩
  have hle_deg : resList.toFinset.card ≤ leftDegIn G S u := by
    rw [leftDegIn_eq_card]
    exact Finset.card_le_card hsub
  rcases hcov with hfull | hall
  · rw [hres_card, hfull]
    have hb_le : b ≤ leftDegIn G S u := by rwa [hres_card, hfull] at hle_deg
    exact (Nat.min_eq_left hb_le).symm
  · have hsup : leftNeighborsIn G S u ⊆ resList.toFinset := by
      intro v hv
      rw [List.mem_toFinset]
      simp only [resList, List.mem_filterMap]
      exact ⟨v.val, hall v hv, by simp [v.isLt]⟩
    have heq : resList.toFinset = leftNeighborsIn G S u := Finset.Subset.antisymm hsub hsup
    rw [heq, ← leftDegIn_eq_card]
    have hdeg_le : leftDegIn G S u ≤ b := by
      rw [leftDegIn_eq_card, ← heq, hres_card]
      exact hlen
    exact (Nat.min_eq_right hdeg_le).symm

end ListRecovery

/-! ### Lemmas `lem:deterministic-batch` and `lem:deterministic-groups` -/

section BatchAndGroups

private def greedyBatchFold {n : ℕ} :
    List (Fin n × Finset (Fin n)) → Finset (Fin n × Fin n) × Finset (Fin n) →
      Finset (Fin n × Fin n) × Finset (Fin n)
  | [], st => st
  | (u, nbrs) :: rest, (M, S) =>
      let avail := nbrs ∩ S
      if h : avail.Nonempty then
        let v := avail.min' h
        greedyBatchFold rest (insert (u, v) M, S.erase v)
      else
        greedyBatchFold rest (M, S)

private lemma greedyBatchFold_spec {n : ℕ} (G : BipartiteGraph n)
    (pairs : List (Fin n × Finset (Fin n))) (M₀ : Finset (Fin n × Fin n)) (S₀ : Finset (Fin n))
    (hM₀ : IsMatching G M₀)
    (hS₀_disj : ∀ e ∈ M₀, e.2 ∉ S₀)
    (hL_disj : ∀ p ∈ pairs, ∀ e ∈ M₀, e.1 ≠ p.1)
    (hnd : (pairs.map Prod.fst).Nodup)
    (hsub : ∀ p ∈ pairs, p.2 ⊆ leftNeighborsIn G S₀ p.1)
    (hrec : ∀ p ∈ pairs, pairs.length ≤ p.2.card ∨ leftNeighborsIn G S₀ p.1 ⊆ p.2) :
    let res := greedyBatchFold pairs (M₀, S₀)
    IsMatching G res.1 ∧
      M₀ ⊆ res.1 ∧
      res.2 ⊆ S₀ ∧
      (∀ e ∈ res.1, e.2 ∉ res.2) ∧
      (∀ e ∈ res.1 \ M₀, e.1 ∈ pairs.map Prod.fst ∧ e.2 ∈ S₀) ∧
      (∀ v ∈ S₀ \ res.2, ∃ u, (u, v) ∈ res.1) ∧
      (∀ p ∈ pairs, (∃ v, (p.1, v) ∈ res.1) ∨ leftNeighborsIn G res.2 p.1 = ∅) := by
  have hgen : ∀ (k : ℕ) (ps : List (Fin n × Finset (Fin n))) (M : Finset (Fin n × Fin n))
      (S : Finset (Fin n)),
      S ⊆ S₀ →
      (S₀ \ S).card + ps.length ≤ k →
      IsMatching G M →
      (∀ e ∈ M, e.2 ∉ S) →
      (∀ p ∈ ps, ∀ e ∈ M, e.1 ≠ p.1) →
      (ps.map Prod.fst).Nodup →
      (∀ p ∈ ps, p.2 ⊆ leftNeighborsIn G S₀ p.1) →
      (∀ p ∈ ps, k ≤ p.2.card ∨ leftNeighborsIn G S₀ p.1 ⊆ p.2) →
      let res := greedyBatchFold ps (M, S)
      IsMatching G res.1 ∧
        M ⊆ res.1 ∧
        res.2 ⊆ S ∧
        (∀ e ∈ res.1, e.2 ∉ res.2) ∧
        (∀ e ∈ res.1 \ M, e.1 ∈ ps.map Prod.fst ∧ e.2 ∈ S) ∧
        (∀ v ∈ S \ res.2, ∃ u, (u, v) ∈ res.1) ∧
        (∀ p ∈ ps, (∃ v, (p.1, v) ∈ res.1) ∨ leftNeighborsIn G res.2 p.1 = ∅) := by
    intro k ps
    induction ps with
    | nil =>
      intro M S _ _ hM hMS _ _ _ _
      simp only [greedyBatchFold]
      exact ⟨hM, Finset.Subset.rfl, Finset.Subset.rfl, hMS, by simp, by simp, by simp⟩
    | cons p rest ih =>
      rcases p with ⟨u, nbrs⟩
      intro M S hSS₀ hk hM hMS hLM hnd' hsub' hrec'
      simp only [List.map_cons, List.nodup_cons] at hnd'
      simp only [greedyBatchFold]
      set avail := nbrs ∩ S
      by_cases hav : avail.Nonempty
      · simp only [hav, ↓reduceDIte]
        set v := avail.min' hav
        have hv_mem : v ∈ avail := Finset.min'_mem avail hav
        have hv_nbrs : v ∈ nbrs := (Finset.mem_inter.mp hv_mem).1
        have hv_S : v ∈ S := (Finset.mem_inter.mp hv_mem).2
        have hv_G : G (u, v) = true :=
          (mem_leftNeighborsIn.mp (hsub' (u, nbrs) (by simp) hv_nbrs)).2
        have hM' : IsMatching G (insert (u, v) M) := by
          refine ⟨?_, ?_, ?_⟩
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | heM
            · exact hv_G
            · exact hM.1 e heM
          · intro a b₁ b₂ h₁ h₂
            rcases Finset.mem_insert.mp h₁ with h1 | h1 <;>
            rcases Finset.mem_insert.mp h₂ with h2 | h2
            · exact (Prod.mk.inj (h1.trans h2.symm)).2
            · exfalso
              exact hLM (u, nbrs) (by simp) (a, b₂) h2 (Prod.mk.inj h1).1
            · exfalso
              exact hLM (u, nbrs) (by simp) (a, b₁) h1 (Prod.mk.inj h2).1
            · exact hM.2.1 a b₁ b₂ h1 h2
          · intro a₁ a₂ b h₁ h₂
            rcases Finset.mem_insert.mp h₁ with h1 | h1 <;>
            rcases Finset.mem_insert.mp h₂ with h2 | h2
            · exact (Prod.mk.inj (h1.trans h2.symm)).1
            · exfalso
              have := hMS (a₂, b) h2
              rw [(Prod.mk.inj h1).2] at this
              exact this hv_S
            · exfalso
              have := hMS (a₁, b) h1
              rw [(Prod.mk.inj h2).2] at this
              exact this hv_S
            · exact hM.2.2 a₁ a₂ b h1 h2
        have hS'sub : S.erase v ⊆ S₀ := (Finset.erase_subset v S).trans hSS₀
        have hsdiff_card : (S₀ \ S.erase v).card = (S₀ \ S).card + 1 := by
          have heq : S₀ \ S.erase v = insert v (S₀ \ S) := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
            by_cases hxv : x = v
            · subst hxv
              simp [hSS₀ hv_S]
            · simp [hxv]
          rw [heq, Finset.card_insert_of_notMem (by simp [hv_S])]
        have hk' : (S₀ \ S.erase v).card + rest.length ≤ k := by
          rw [hsdiff_card]
          simp only [List.length_cons] at hk
          omega
        have hMS' : ∀ e ∈ insert (u, v) M, e.2 ∉ S.erase v := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | heM
          · simp
          · intro hmem
            exact hMS e heM (Finset.mem_of_mem_erase hmem)
        have hLM' : ∀ q ∈ rest, ∀ e ∈ insert (u, v) M, e.1 ≠ q.1 := by
          intro q hq e he
          rcases Finset.mem_insert.mp he with rfl | heM
          · intro heq
            exact hnd'.1 (List.mem_map.mpr ⟨q, hq, heq.symm⟩)
          · exact hLM q (by simp [hq]) e heM
        obtain ⟨hresM, hresSub, hresS, hresMS, hresNew, hresRem, hresCov⟩ :=
          ih (insert (u, v) M) (S.erase v) hS'sub hk' hM' hMS' hLM' hnd'.2
            (fun q hq ↦ hsub' q (by simp [hq])) (fun q hq ↦ hrec' q (by simp [hq]))
        refine ⟨hresM, (Finset.subset_insert (u, v) M).trans hresSub,
          hresS.trans (Finset.erase_subset v S), hresMS, ?_, ?_, ?_⟩
        · intro e he
          rw [Finset.mem_sdiff] at he
          by_cases huv : e = (u, v)
          · subst huv
            exact ⟨by simp, hv_S⟩
          · have hmem : e ∈ (greedyBatchFold rest (insert (u, v) M, S.erase v)).1 \
                insert (u, v) M := by
              rw [Finset.mem_sdiff]
              exact ⟨he.1, by simp [huv, he.2]⟩
            have := hresNew e hmem
            exact ⟨by simp [this.1], Finset.mem_of_mem_erase this.2⟩
        · intro w hw
          rw [Finset.mem_sdiff] at hw
          by_cases hwv : w = v
          · subst hwv
            exact ⟨u, hresSub (Finset.mem_insert_self (u, v) M)⟩
          · exact hresRem w (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwv, hw.1⟩, hw.2⟩)
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact Or.inl ⟨v, hresSub (Finset.mem_insert_self (u, v) M)⟩
          · exact hresCov q hq'
      · simp only [hav, ↓reduceDIte]
        have hnone : leftNeighborsIn G S u = ∅ := by
          rcases hrec' (u, nbrs) (by simp) with hge | hfull
          · exfalso
            dsimp only at hge
            have hdisj : nbrs ⊆ S₀ \ S := by
              intro w hw
              refine Finset.mem_sdiff.mpr
                ⟨(mem_leftNeighborsIn.mp (hsub' (u, nbrs) (by simp) hw)).1, ?_⟩
              intro hwS
              exact hav ⟨w, Finset.mem_inter.mpr ⟨hw, hwS⟩⟩
            have hcard := Finset.card_le_card hdisj
            simp only [List.length_cons] at hk
            omega
          · ext w
            simp only [mem_leftNeighborsIn, Finset.notMem_empty, iff_false, not_and]
            intro hwS hwG
            have hw_nbrs : w ∈ nbrs := hfull (mem_leftNeighborsIn.mpr ⟨hSS₀ hwS, hwG⟩)
            exact hav ⟨w, Finset.mem_inter.mpr ⟨hw_nbrs, hwS⟩⟩
        have hk' : (S₀ \ S).card + rest.length ≤ k := by
          simp only [List.length_cons] at hk; omega
        obtain ⟨hresM, hresSub, hresS, hresMS, hresNew, hresRem, hresCov⟩ :=
          ih M S hSS₀ hk' hM hMS (fun q hq ↦ hLM q (by simp [hq])) hnd'.2
            (fun q hq ↦ hsub' q (by simp [hq])) (fun q hq ↦ hrec' q (by simp [hq]))
        refine ⟨hresM, hresSub, hresS, hresMS, ?_, hresRem, ?_⟩
        · intro e he
          have := hresNew e he
          exact ⟨by simp [this.1], this.2⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · right
            have hsubN := leftNeighborsIn_mono (G := G) hresS u
            rw [hnone] at hsubN
            exact Finset.subset_empty.mp hsubN
          · exact hresCov q hq'
  exact hgen pairs.length pairs M₀ S₀ Finset.Subset.rfl (by simp) hM₀ hS₀_disj hL_disj hnd hsub hrec

/-- **Lemma `lem:deterministic-batch`** (`deterministic.tex:94`):
Given a batch `B ⊆ L` of size at most `b ≥ 1`, a current matching `M₀`, and unmatched right
vertices `S₀`, there is a `D`-round Demand-OR algorithm using at most `2 b²` queries per round
that extends `M₀` by a valid sequential greedy matching execution on `B` relative to `S₀`. -/
def batchGreedyAlg {n : ℕ} (b : ℕ) (hb : 1 ≤ b) (B : List (Fin n)) (hB : B.length ≤ b)
    (M₀ : Finset (Fin n × Fin n)) (S₀ : Finset (Fin n)) :
    DetDemandORAlg n (Finset (Fin n × Fin n) × Finset (Fin n)) (depthParam n) (2 * b ^ 2) :=
  let algs := B.map fun u ↦ listRecoveryAlg n b hb u S₀
  have hbud : algs.length * (2 * b) ≤ 2 * b ^ 2 := by
    rw [List.length_map]
    calc
      B.length * (2 * b) ≤ b * (2 * b) := Nat.mul_le_mul_right _ hB
      _ = 2 * b ^ 2 := by ring
  ((DetDemandORAlg.parList algs).weakenBudget hbud).map fun lists ↦
    greedyBatchFold (B.zip lists) (M₀, S₀)

theorem deterministic_batch_greedy {n : ℕ} {b : ℕ} (hb : 1 ≤ b) {B : List (Fin n)}
    (hB : B.length ≤ b) (hBnd : B.Nodup) {M₀ : Finset (Fin n × Fin n)} {S₀ : Finset (Fin n)}
    {G : BipartiteGraph n} (hM₀ : IsMatching G M₀)
    (hS₀_disj : ∀ e ∈ M₀, e.2 ∉ S₀) (hL_disj : ∀ u ∈ B, ∀ e ∈ M₀, e.1 ≠ u) :
    let res := (batchGreedyAlg b hb B hB M₀ S₀).eval G
    IsMatching G res.1 ∧
      M₀ ⊆ res.1 ∧
      res.2 ⊆ S₀ ∧
      (∀ e ∈ res.1, e.2 ∉ res.2) ∧
      (∀ e ∈ res.1 \ M₀, e.1 ∈ B ∧ e.2 ∈ S₀) ∧
      (∀ v ∈ S₀ \ res.2, ∃ u, (u, v) ∈ res.1) ∧
      (∀ u ∈ B, (∃ v, (u, v) ∈ res.1) ∨ leftNeighborsIn G res.2 u = ∅) := by
  dsimp only [batchGreedyAlg]
  rw [DetDemandORAlg.eval_map, DetDemandORAlg.eval_weakenBudget, DetDemandORAlg.eval_parList]
  set lists := (B.map fun u ↦ listRecoveryAlg n b hb u S₀).map (fun a ↦ a.eval G)
  have hlists_eq : lists = B.map fun u ↦ (listRecoveryAlg n b hb u S₀).eval G := by
    simp [lists]
  have hlen_lists : lists.length = B.length := by rw [hlists_eq, List.length_map]
  set pairs := B.zip lists
  have hlen_pairs : pairs.length = B.length := by simp [pairs, hlen_lists]
  have hmap_fst : pairs.map Prod.fst = B := List.map_fst_zip (by omega)
  have hmem_pairs : ∀ p ∈ pairs, p.1 ∈ B ∧ p.2 = (listRecoveryAlg n b hb p.1 S₀).eval G := by
    intro p hp
    rcases List.mem_iff_get.mp hp with ⟨i, hi⟩
    rw [← hi]
    have hiB : i.1 < B.length := by
      have := i.isLt
      omega
    simp only [pairs, List.get_eq_getElem, List.getElem_zip, hlists_eq, List.getElem_map]
    exact ⟨List.getElem_mem hiB, trivial⟩
  have hspec := greedyBatchFold_spec G pairs M₀ S₀ hM₀ hS₀_disj
    (fun p hp ↦ hL_disj p.1 (hmem_pairs p hp).1) (hmap_fst ▸ hBnd)
    (fun p hp ↦ by
      rw [(hmem_pairs p hp).2]
      exact (deterministic_list_recovery hb p.1 S₀ G).1)
    (fun p hp ↦ by
      rw [(hmem_pairs p hp).2, hlen_pairs]
      have hcard := (deterministic_list_recovery hb p.1 S₀ G).2
      have hsub := (deterministic_list_recovery hb p.1 S₀ G).1
      rw [leftDegIn_eq_card] at hcard
      by_cases hle : b ≤ (leftNeighborsIn G S₀ p.1).card
      · left
        rw [hcard, Nat.min_eq_left hle]
        exact hB
      · right
        have hlt : (leftNeighborsIn G S₀ p.1).card < b := lt_of_not_ge hle
        rw [Nat.min_eq_right hlt.le] at hcard
        exact (Finset.eq_of_subset_of_card_le hsub hcard.symm.le).symm.subset)
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, ?_, hspec.2.2.2.2.2.1, ?_⟩
  · intro e he
    have := hspec.2.2.2.2.1 e he
    exact ⟨hmap_fst ▸ this.1, this.2⟩
  · intro u hu
    have hex : ∃ p ∈ pairs, p.1 = u := by
      have hu' : u ∈ pairs.map Prod.fst := hmap_fst ▸ hu
      exact List.mem_map.mp hu'
    rcases hex with ⟨p, hp, rfl⟩
    exact hspec.2.2.2.2.2.2 p hp

/-- Run `t` batches of size at most `b` across `g` groups in parallel, taking `t * D` rounds and
at most `2 * g * b²` Demand-OR queries per round. -/
private def runGroupBatches {n g b : ℕ} (hb : 1 ≤ b)
    (batches : Fin g → ℕ → List (Fin n))
    (hblen : ∀ i r, (batches i r).length ≤ b) :
    (rem r : ℕ) → (Fin g → Finset (Fin n × Fin n) × Finset (Fin n)) →
      DetDemandORAlg n (Fin g → Finset (Fin n × Fin n) × Finset (Fin n))
        (rem * depthParam n) (g * (2 * b ^ 2))
  | 0, _, st => (Nat.zero_mul (depthParam n)).symm ▸ .done st
  | rem + 1, r, st =>
      let algs : List (DetDemandORAlg n (Finset (Fin n × Fin n) × Finset (Fin n))
          (depthParam n) (2 * b ^ 2)) :=
        (List.finRange g).map fun i ↦
          batchGreedyAlg b hb (batches i r) (hblen i r) (st i).1 (st i).2
      have hlen : algs.length * (2 * b ^ 2) = g * (2 * b ^ 2) := by
        simp [algs]
      let oneBatch : DetDemandORAlg n (Fin g → Finset (Fin n × Fin n) × Finset (Fin n))
          (depthParam n) (g * (2 * b ^ 2)) :=
        hlen ▸ ((DetDemandORAlg.parList algs).map fun res i ↦ res.getD i.1 (st i))
      have hr : (rem + 1) * depthParam n = depthParam n + rem * depthParam n := by ring
      hr.symm ▸ oneBatch.bind fun st' ↦ runGroupBatches hb batches hblen rem (r + 1) st'

private lemma runGroupBatches_inv {n g b : ℕ} (hb : 1 ≤ b)
    (batches : Fin g → ℕ → List (Fin n))
    (hblen : ∀ i r, (batches i r).length ≤ b)
    (hnd : ∀ i r, (batches i r).Nodup)
    (hdisj : ∀ i r₁ r₂, r₁ ≠ r₂ → ∀ u ∈ batches i r₁, u ∉ batches i r₂)
    (G : BipartiteGraph n) :
    ∀ (rem r : ℕ) (st : Fin g → Finset (Fin n × Fin n) × Finset (Fin n)),
      (∀ i, IsMatching G (st i).1 ∧
        (∀ e ∈ (st i).1, e.2 ∉ (st i).2) ∧
        (∀ v ∉ (st i).2, ∃ u, (u, v) ∈ (st i).1) ∧
        (∀ e ∈ (st i).1, ∃ s < r, e.1 ∈ batches i s) ∧
        (∀ s < r, ∀ u ∈ batches i s,
          (∃ v, (u, v) ∈ (st i).1) ∨ leftNeighborsIn G (st i).2 u = ∅)) →
      let res := (runGroupBatches hb batches hblen rem r st).eval G
      ∀ i, IsMatching G (res i).1 ∧
        (∀ e ∈ (res i).1, e.2 ∉ (res i).2) ∧
        (∀ v ∉ (res i).2, ∃ u, (u, v) ∈ (res i).1) ∧
        (∀ e ∈ (res i).1, ∃ s < r + rem, e.1 ∈ batches i s) ∧
        (∀ s < r + rem, ∀ u ∈ batches i s,
          (∃ v, (u, v) ∈ (res i).1) ∨ leftNeighborsIn G (res i).2 u = ∅) := by
  have hcastR : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
      (a : DetDemandORAlg n (Fin g → Finset (Fin n × Fin n) × Finset (Fin n))
        m₁ (g * (2 * b ^ 2))),
      (hm ▸ a).eval G = a.eval G := by
    rintro m₁ _ rfl a; rfl
  intro rem
  induction rem with
  | zero =>
    intro r st hst
    dsimp only
    intro i
    have h0 : (runGroupBatches hb batches hblen 0 r st).eval G = st := by
      unfold runGroupBatches
      rw [hcastR, DetDemandORAlg.eval_done]
    simpa [h0] using hst i
  | succ rem ih =>
    intro r st hst
    have hcastQ : ∀ (q₁ q₂ : ℕ) (hq : q₁ = q₂)
        (a : DetDemandORAlg n (Fin g → Finset (Fin n × Fin n) × Finset (Fin n))
          (depthParam n) q₁),
        (hq ▸ a).eval G = a.eval G := by
      rintro q₁ _ rfl a; rfl
    simp only [runGroupBatches]
    rw [hcastR, DetDemandORAlg.eval_bind, hcastQ, DetDemandORAlg.eval_map,
      DetDemandORAlg.eval_parList]
    set st' : Fin g → Finset (Fin n × Fin n) × Finset (Fin n) := fun i ↦
      (((List.finRange g).map fun j ↦
          batchGreedyAlg b hb (batches j r) (hblen j r) (st j).1 (st j).2).map
        fun a ↦ a.eval G).getD i.1 (st i)
    have hst'_eq : ∀ i : Fin g,
        st' i = (batchGreedyAlg b hb (batches i r) (hblen i r) (st i).1 (st i).2).eval G := by
      intro i
      simp only [st', List.map_map, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show i.1 < ((List.finRange g).map _).length by simp),
        Option.getD_some, List.getElem_map, List.getElem_finRange, Function.comp_apply,
        Fin.cast_mk, Fin.eta]
    have hst' : ∀ i, IsMatching G (st' i).1 ∧
        (∀ e ∈ (st' i).1, e.2 ∉ (st' i).2) ∧
        (∀ v ∉ (st' i).2, ∃ u, (u, v) ∈ (st' i).1) ∧
        (∀ e ∈ (st' i).1, ∃ s < r + 1, e.1 ∈ batches i s) ∧
        (∀ s < r + 1, ∀ u ∈ batches i s,
          (∃ v, (u, v) ∈ (st' i).1) ∨ leftNeighborsIn G (st' i).2 u = ∅) := by
      intro i
      rw [hst'_eq i]
      obtain ⟨hM, hMS, hSrem, hLprev, hcovprev⟩ := hst i
      have hLdisj : ∀ u ∈ batches i r, ∀ e ∈ (st i).1, e.1 ≠ u := by
        intro u hu e he heq
        obtain ⟨s, hs, hes⟩ := hLprev e he
        exact hdisj i s r (by omega) e.1 hes (heq ▸ hu)
      obtain ⟨hM', hMsub, hSsub, hMS', hNew, hSrem', hCov'⟩ :=
        deterministic_batch_greedy hb (hblen i r) (hnd i r) hM hMS hLdisj
      refine ⟨hM', hMS', ?_, ?_, ?_⟩
      · intro v hv
        by_cases hv0 : v ∈ (st i).2
        · exact hSrem' v (Finset.mem_sdiff.mpr ⟨hv0, hv⟩)
        · obtain ⟨u, hu⟩ := hSrem v hv0
          exact ⟨u, hMsub hu⟩
      · intro e he
        by_cases he0 : e ∈ (st i).1
        · obtain ⟨s, hs, hes⟩ := hLprev e he0
          exact ⟨s, by omega, hes⟩
        · exact ⟨r, by omega, (hNew e (Finset.mem_sdiff.mpr ⟨he, he0⟩)).1⟩
      · intro s hs u hu
        by_cases hsr : s < r
        · rcases hcovprev s hsr u hu with ⟨v, hv⟩ | hnone
          · exact Or.inl ⟨v, hMsub hv⟩
          · right
            have hsubN := leftNeighborsIn_mono (G := G) hSsub u
            rw [hnone] at hsubN
            exact Finset.subset_empty.mp hsubN
        · have heq : s = r := by omega
          subst heq
          exact hCov' u hu
    have hfinal := ih (r + 1) st' hst'
    intro i
    have hi := hfinal i
    have hr' : r + 1 + rem = r + (rem + 1) := by omega
    rw [hr'] at hi
    exact hi

/-- **Lemma `lem:deterministic-groups`** (`deterministic.tex:117`):
For `1 ≤ g ≤ min n (q / 2)`, there is a deterministic Demand-OR algorithm using at most `q`
queries per round and `k_g` rounds with `(k_g : ℝ) ≤ D * (2 * √2 * n / √(g * q) + 2)` that outputs
a matching `M` and a vertex cover `C` satisfying `C.size ≤ 2 * g * M.card` (hence
`μ(G) ≤ 2 * g * M.card`). When `g = 1`, `M` is a maximal matching of `G`. -/
theorem deterministic_groups {n g q : ℕ} (hg1 : 1 ≤ g) (hgn : g ≤ n) (hgq : 2 * g ≤ q) :
    ∃ (k : ℕ) (alg : DetDemandORAlg n (Finset (Fin n × Fin n) × VertexCover (Fin n) (Fin n)) k q),
      (k : ℝ) ≤ (depthParam n : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) / Real.sqrt (g * q : ℝ) + 2) ∧
      ∀ G : BipartiteGraph n,
        let res := alg.eval G
        IsMatching G res.1 ∧ IsVertexCover G res.2 ∧
          res.2.size ≤ 2 * g * res.1.card ∧
          maxMatchingSize G ≤ 2 * g * res.1.card ∧
          (g = 1 → IsMaximalMatching G res.1) := by
  have hn1 : 1 ≤ n := hg1.trans hgn
  set b : ℕ := Nat.sqrt (q / (2 * g))
  have hb1 : 1 ≤ b := by
    have hqdiv : 1 ≤ q / (2 * g) := Nat.div_pos hgq (by omega)
    exact Nat.le_sqrt.mpr (by simpa using hqdiv)
  have hbud : g * (2 * b ^ 2) ≤ q := by
    have hsq : b * b ≤ q / (2 * g) := Nat.sqrt_le (q / (2 * g))
    calc
      g * (2 * b ^ 2) = 2 * g * (b * b) := by ring
      _ ≤ 2 * g * (q / (2 * g)) := Nat.mul_le_mul_left _ hsq
      _ ≤ q := Nat.mul_div_le q (2 * g)
  let group : Fin g → List (Fin n) := fun i ↦
    (List.finRange n).filter fun u ↦ u.val % g = i.val
  have hgroup_nd : ∀ i, (group i).Nodup := fun i ↦ (List.nodup_finRange n).filter _
  have hgroup_len : ∀ i, (group i).length ≤ (n - 1) / g + 1 := by
    intro i
    have hcard : (group i).toFinset.card ≤ (Finset.range ((n - 1) / g + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun u : Fin n ↦ u.val / g) ?_ ?_
      · intro u hu
        simp only [Finset.mem_coe, List.mem_toFinset] at hu
        simp only [Finset.mem_coe, Finset.mem_range]
        have : u.val / g ≤ (n - 1) / g := Nat.div_le_div_right (by omega)
        omega
      · intro u₁ hu₁ u₂ hu₂ heq
        simp only [Finset.mem_coe, List.mem_toFinset, group, List.mem_filter,
          List.mem_finRange, true_and, decide_eq_true_eq] at hu₁ hu₂
        dsimp only at heq
        apply Fin.ext
        have h1 := Nat.div_add_mod u₁.val g
        have h2 := Nat.div_add_mod u₂.val g
        rw [heq, hu₁] at h1
        rw [hu₂] at h2
        omega
    calc
      (group i).length = (group i).toFinset.card := (List.toFinset_card_of_nodup (hgroup_nd i)).symm
      _ ≤ (Finset.range ((n - 1) / g + 1)).card := hcard
      _ = (n - 1) / g + 1 := Finset.card_range _
  set numBatches : ℕ := ((n - 1) / g) / b + 1
  let batches : Fin g → ℕ → List (Fin n) := fun i r ↦ ((group i).drop (r * b)).take b
  have hblen : ∀ i r, (batches i r).length ≤ b := fun i r ↦ by
    simp [batches]
  have hbnd : ∀ i r, (batches i r).Nodup := fun i r ↦
    ((hgroup_nd i).drop).sublist (List.take_sublist _ _)
  have hbdisj : ∀ i r₁ r₂, r₁ ≠ r₂ → ∀ u ∈ batches i r₁, u ∉ batches i r₂ := by
    intro i r₁ r₂ hne u hu₁ hu₂
    have hget₁ : ∃ k₁ : Fin (group i).length,
        r₁ * b ≤ k₁.1 ∧ k₁.1 < r₁ * b + b ∧ (group i)[k₁] = u := by
      rcases List.mem_iff_get.mp hu₁ with ⟨j, hj⟩
      have hjlt : j.1 < b := lt_of_lt_of_le j.isLt (hblen i r₁)
      have hjdrop : j.1 < ((group i).drop (r₁ * b)).length := by
        have := j.isLt
        simp only [batches, List.length_take] at this
        omega
      have hklt : r₁ * b + j.1 < (group i).length := by
        rw [List.length_drop] at hjdrop; omega
      refine ⟨⟨r₁ * b + j.1, hklt⟩, Nat.le_add_right _ _, Nat.add_lt_add_left hjlt _, ?_⟩
      simpa [batches] using hj
    have hget₂ : ∃ k₂ : Fin (group i).length,
        r₂ * b ≤ k₂.1 ∧ k₂.1 < r₂ * b + b ∧ (group i)[k₂] = u := by
      rcases List.mem_iff_get.mp hu₂ with ⟨j, hj⟩
      have hjlt : j.1 < b := lt_of_lt_of_le j.isLt (hblen i r₂)
      have hjdrop : j.1 < ((group i).drop (r₂ * b)).length := by
        have := j.isLt
        simp only [batches, List.length_take] at this
        omega
      have hklt : r₂ * b + j.1 < (group i).length := by
        rw [List.length_drop] at hjdrop; omega
      refine ⟨⟨r₂ * b + j.1, hklt⟩, Nat.le_add_right _ _, Nat.add_lt_add_left hjlt _, ?_⟩
      simpa [batches] using hj
    rcases hget₁ with ⟨k₁, hk₁l, hk₁u, heq₁⟩
    rcases hget₂ with ⟨k₂, hk₂l, hk₂u, heq₂⟩
    have hk_eq : k₁.1 = k₂.1 := (List.Nodup.getElem_inj_iff (hgroup_nd i)).mp (heq₁.trans heq₂.symm)
    have hr_eq : r₁ = r₂ := by
      have h1 : k₁.1 / b = r₁ := by
        have : r₁ * b ≤ k₁.1 ∧ k₁.1 < (r₁ + 1) * b := ⟨hk₁l, by linarith⟩
        exact Nat.div_eq_of_lt_le this.1 this.2
      have h2 : k₂.1 / b = r₂ := by
        have : r₂ * b ≤ k₂.1 ∧ k₂.1 < (r₂ + 1) * b := ⟨hk₂l, by linarith⟩
        exact Nat.div_eq_of_lt_le this.1 this.2
      rw [← h1, hk_eq, h2]
    exact hne hr_eq
  have hbcov : ∀ (i : Fin g) (u : Fin n), u ∈ group i → ∃ s < numBatches, u ∈ batches i s := by
    intro i u hu
    rcases List.mem_iff_get.mp hu with ⟨idx, hidx⟩
    set s := idx.1 / b
    have hs_lt : s < numBatches := by
      have hidx_le : idx.1 ≤ (n - 1) / g := by
        have := idx.isLt
        have := hgroup_len i
        omega
      have : idx.1 / b ≤ ((n - 1) / g) / b := Nat.div_le_div_right hidx_le
      omega
    refine ⟨s, hs_lt, ?_⟩
    have hrem : idx.1 % b < b := Nat.mod_lt _ hb1
    have hdecomp : s * b + idx.1 % b = idx.1 := by
      rw [mul_comm]
      exact Nat.div_add_mod idx.1 b
    have hlt_take : idx.1 % b < (batches i s).length := by
      simp only [batches, List.length_take, List.length_drop]
      omega
    rw [List.mem_iff_get]
    refine ⟨⟨idx.1 % b, hlt_take⟩, ?_⟩
    simp only [batches, List.get_eq_getElem, List.getElem_take, List.getElem_drop, hdecomp]
    exact hidx
  let initSt : Fin g → Finset (Fin n × Fin n) × Finset (Fin n) := fun _ ↦ (∅, Finset.univ)
  let rawAlg := (runGroupBatches hb1 batches hblen numBatches 0 initSt).weakenBudget hbud
  let post : (Fin g → Finset (Fin n × Fin n) × Finset (Fin n)) →
      Finset (Fin n × Fin n) × VertexCover (Fin n) (Fin n) := fun res ↦
    let bestI : Fin g :=
      (Finset.univ : Finset (Fin g)).max' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    -- Pick a group maximizing `(res i).1.card`.
    let bestCard : ℕ := (Finset.univ : Finset (Fin g)).sup fun i ↦ (res i).1.card
    let bestGroup : Fin g :=
      match (List.finRange g).find? fun i ↦ (res i).1.card = bestCard with
      | some i => i
      | none => bestI
    let C : VertexCover (Fin n) (Fin n) :=
      ⟨Finset.univ.biUnion fun i ↦ (res i).1.image Prod.fst,
       Finset.univ.biUnion fun i ↦ (res i).1.image Prod.snd⟩
    ((res bestGroup).1, C)
  refine ⟨numBatches * depthParam n, rawAlg.map post, ?_, ?_⟩
  · -- Round count bound: `numBatches * D ≤ D * (2 * √2 * n / √(g * q) + 2)`.
    rw [Nat.cast_mul, mul_comm (numBatches : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hnb_le : (numBatches : ℝ) ≤ (n : ℝ) / ((g : ℝ) * b) + 1 := by
      have hdiv : ((n - 1) / g) / b = (n - 1) / (g * b) := Nat.div_div_eq_div_mul _ _ _
      have hnat : (((n - 1) / (g * b) : ℕ) : ℝ) ≤ (n : ℝ) / ((g : ℝ) * b) := by
        have hgb : (0 : ℝ) < (g : ℝ) * b := by positivity
        rw [le_div_iff₀ hgb]
        have h1 : (n - 1) / (g * b) * (g * b) ≤ n - 1 := Nat.div_mul_le_self _ _
        have h2 : (n - 1) / (g * b) * (g * b) ≤ n := h1.trans (Nat.sub_le n 1)
        have h3 : (((n - 1) / (g * b) : ℕ) : ℝ) * (((g * b : ℕ) : ℝ)) ≤ (n : ℝ) := by
          exact_mod_cast h2
        simpa [Nat.cast_mul] using h3
      simp only [numBatches, hdiv, Nat.cast_add, Nat.cast_one]
      linarith
    have hb_lb : Real.sqrt ((q : ℝ) / (2 * g)) / 2 ≤ (b : ℝ) := by
      have hsucc : q / (2 * g) < (b + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt (q / (2 * g))
        nlinarith
      have hreal : (q : ℝ) / (2 * g) < ((b + 1 : ℕ) : ℝ) ^ 2 := by
        have hqle : q < (q / (2 * g) + 1) * (2 * g) := by
          have := Nat.div_add_mod q (2 * g)
          have hmod := Nat.mod_lt q (show 0 < 2 * g by omega)
          nlinarith
        have hle2 : q / (2 * g) + 1 ≤ (b + 1) ^ 2 := hsucc
        have hqlt : q < (b + 1) ^ 2 * (2 * g) := lt_of_lt_of_le hqle (Nat.mul_le_mul_right _ hle2)
        have h2g : (0 : ℝ) < 2 * (g : ℝ) := by positivity
        rw [div_lt_iff₀ h2g]
        exact_mod_cast hqlt
      have hsqrt : Real.sqrt ((q : ℝ) / (2 * g)) ≤ (b + 1 : ℕ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hreal.le⟩
      have hb2 : ((b + 1 : ℕ) : ℝ) ≤ 2 * (b : ℝ) := by
        have : b + 1 ≤ 2 * b := by omega
        exact_mod_cast this
      linarith
    have hq1 : 1 ≤ q := by omega
    have hgb_lb : Real.sqrt ((g : ℝ) * q) / (2 * Real.sqrt 2) ≤ (g : ℝ) * b := by
      have hgpos : (0 : ℝ) < g := by positivity
      have hqpos : (0 : ℝ) < q := by positivity
      have h1 : Real.sqrt ((g : ℝ) * q) / (2 * Real.sqrt 2) =
          (g : ℝ) * (Real.sqrt ((q : ℝ) / (2 * g)) / 2) := by
        rw [Real.sqrt_div hqpos.le, Real.sqrt_mul (by norm_num) (g : ℝ)]
        have hgsq : Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) = g := Real.mul_self_sqrt hgpos.le
        have hsqrtg_pos : 0 < Real.sqrt (g : ℝ) := Real.sqrt_pos.mpr hgpos
        have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        rw [Real.sqrt_mul hgpos.le]
        field_simp
        rw [sq, hgsq]
      rw [h1]
      exact mul_le_mul_of_nonneg_left hb_lb hgpos.le
    have hdiv_le : (n : ℝ) / ((g : ℝ) * b) ≤ 2 * Real.sqrt 2 * (n : ℝ) / Real.sqrt (g * q : ℝ) := by
      have hpos1 : 0 < Real.sqrt ((g : ℝ) * q) / (2 * Real.sqrt 2) := by positivity
      have h2 := div_le_div_of_nonneg_left (Nat.cast_nonneg n) hpos1 hgb_lb
      calc
        (n : ℝ) / ((g : ℝ) * b) ≤ (n : ℝ) / (Real.sqrt ((g : ℝ) * q) / (2 * Real.sqrt 2)) := h2
        _ = 2 * Real.sqrt 2 * (n : ℝ) / Real.sqrt (g * q : ℝ) := by
          rw [div_div_eq_mul_div, mul_comm (n : ℝ)]
    linarith
  · -- Correctness on every graph `G`.
    intro G
    simp only [DetDemandORAlg.eval_map, rawAlg, DetDemandORAlg.eval_weakenBudget]
    set res := (runGroupBatches hb1 batches hblen numBatches 0 initSt).eval G
    have hinv := runGroupBatches_inv hb1 batches hblen hbnd hbdisj G numBatches 0 initSt (by
      intro i
      refine ⟨⟨by simp [initSt], by simp [initSt], by simp [initSt]⟩, by simp [initSt],
        by simp [initSt], by simp [initSt], by simp⟩)
    set bestCard : ℕ := (Finset.univ : Finset (Fin g)).sup fun i ↦ (res i).1.card
    have hex_best : ∃ i : Fin g, (res i).1.card = bestCard := by
      have hne : (Finset.univ : Finset (Fin g)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i ↦ (res i).1.card)
      exact ⟨i, hi.symm⟩
    set bestGroup : Fin g :=
      match (List.finRange g).find? fun i ↦ (res i).1.card = bestCard with
      | some i => i
      | none => (Finset.univ : Finset (Fin g)).max' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hbest_eq : (res bestGroup).1.card = bestCard := by
      dsimp only [bestGroup]
      cases hfind : (List.finRange g).find? (fun i ↦ decide ((res i).1.card = bestCard)) with
      | some i =>
        simpa using List.find?_some hfind
      | none =>
        exfalso
        obtain ⟨i, hi⟩ := hex_best
        have hfalse := List.find?_eq_none.mp hfind i (List.mem_finRange i)
        simp [hi] at hfalse
    have hbest_ge : ∀ i : Fin g, (res i).1.card ≤ (res bestGroup).1.card := by
      intro i
      rw [hbest_eq]
      exact Finset.le_sup (f := fun j ↦ (res j).1.card) (Finset.mem_univ i)
    have hM : IsMatching G (res bestGroup).1 := (hinv bestGroup).1
    set C : VertexCover (Fin n) (Fin n) :=
      ⟨Finset.univ.biUnion fun i ↦ (res i).1.image Prod.fst,
       Finset.univ.biUnion fun i ↦ (res i).1.image Prod.snd⟩
    have hC : IsVertexCover G C := by
      intro u v huv
      let i : Fin g := ⟨u.val % g, Nat.mod_lt u.val hg1⟩
      have hu_grp : u ∈ group i := by
        simp [group, i]
      obtain ⟨s, hs, hus⟩ := hbcov i u hu_grp
      obtain ⟨_, _, hSrem, _, hcov⟩ := hinv i
      simp only [zero_add] at hcov
      rcases hcov s hs u hus with ⟨v', hv'⟩ | hnone
      · left
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_image.mpr ⟨(u, v'), hv', rfl⟩⟩
      · right
        have hv_notS : v ∉ (res i).2 := by
          intro hvS
          have hvmem : v ∈ leftNeighborsIn G (res i).2 u := mem_leftNeighborsIn.mpr ⟨hvS, huv⟩
          rw [hnone] at hvmem
          exact Finset.notMem_empty v hvmem
        obtain ⟨u', hu'⟩ := hSrem v hv_notS
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_image.mpr ⟨(u', v), hu', rfl⟩⟩
    have hCsize : C.size ≤ 2 * g * (res bestGroup).1.card := by
      unfold VertexCover.size
      have hL : (Finset.univ.biUnion fun i : Fin g ↦ (res i).1.image Prod.fst).card ≤
          g * (res bestGroup).1.card := by
        calc
          (Finset.univ.biUnion fun i : Fin g ↦ (res i).1.image Prod.fst).card
              ≤ ∑ i : Fin g, ((res i).1.image Prod.fst).card := Finset.card_biUnion_le
          _ ≤ ∑ i : Fin g, (res i).1.card := Finset.sum_le_sum fun i _ ↦ Finset.card_image_le
          _ ≤ ∑ _i : Fin g, (res bestGroup).1.card := Finset.sum_le_sum fun i _ ↦ hbest_ge i
          _ = g * (res bestGroup).1.card := by simp
      have hR : (Finset.univ.biUnion fun i : Fin g ↦ (res i).1.image Prod.snd).card ≤
          g * (res bestGroup).1.card := by
        calc
          (Finset.univ.biUnion fun i : Fin g ↦ (res i).1.image Prod.snd).card
              ≤ ∑ i : Fin g, ((res i).1.image Prod.snd).card := Finset.card_biUnion_le
          _ ≤ ∑ i : Fin g, (res i).1.card := Finset.sum_le_sum fun i _ ↦ Finset.card_image_le
          _ ≤ ∑ _i : Fin g, (res bestGroup).1.card := Finset.sum_le_sum fun i _ ↦ hbest_ge i
          _ = g * (res bestGroup).1.card := by simp
      linarith
    have hmu : maxMatchingSize G ≤ 2 * g * (res bestGroup).1.card := by
      rw [maxMatchingSize_eq_minVertexCoverSize]
      exact (minVertexCoverSize_le_of_isVertexCover hC).trans hCsize
    refine ⟨hM, hC, hCsize, hmu, ?_⟩
    intro hg_eq
    rw [isMaximalMatching_iff]
    refine ⟨hM, fun u v huv ↦ ?_⟩
    have hi_eq : bestGroup = ⟨0, by omega⟩ := by
      ext; omega
    have hu_grp : u ∈ group bestGroup := by
      simp [group, hi_eq, hg_eq, Nat.mod_one]
    obtain ⟨s, hs, hus⟩ := hbcov bestGroup u hu_grp
    obtain ⟨_, _, hSrem, _, hcov⟩ := hinv bestGroup
    simp only [zero_add] at hcov
    rcases hcov s hs u hus with ⟨v', hv'⟩ | hnone
    · exact Or.inl ⟨v', hv'⟩
    · right
      have hv_notS : v ∉ (res bestGroup).2 := by
        intro hvS
        have hvmem : v ∈ leftNeighborsIn G (res bestGroup).2 u := mem_leftNeighborsIn.mpr ⟨hvS, huv⟩
        rw [hnone] at hvmem
        exact Finset.notMem_empty v hvmem
      exact hSrem v hv_notS

end BatchAndGroups


end Papers.arxiv_2610_18777
