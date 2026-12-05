module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumou Fei, Ronitt Rubinfeld, "Testing
   Bipartiteness in Logarithmic Rounds", arXiv:2606.13583, https://arxiv.org/abs/2606.13583.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Streaming.MultiPass
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2606_13583.Defs
public import Papers.arxiv_2606_13583.RandomWalkAlgorithm
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2606_13583.Analysis
import Papers.arxiv_2606_13583.BasicLemmas

/-!
# Multi-Pass Streaming Algorithm for `MaxCut[1, 1 - ε]` (`thm:streaming`)

This module formalizes Definition 1.4 (`def:max-cut-gap`) and Theorem 1.6 (`thm:streaming`) of
Fei and Rubinfeld, *"Testing Bipartiteness in Logarithmic Rounds"* (`arXiv:2606.13583`), on top
of `Cslib.Streaming.MultiPass.Randomized` and `Cslib.Streaming.MultiPass.Randomized.SpaceLE`.

## Main definitions

- `SolvesMaxCutGap`: a randomized multi-pass streaming algorithm solves `\mathsf{MaxCut}[c, s]`
  on streams of length at most `M` if it accepts every yes-instance (`val_MC(G) ≥ c`) with
  probability at least `2 / 3` and rejects every no-instance (`val_MC(G) ≤ s`) with probability
  at least `2 / 3`.
- `IsEdgeStreamOf`: adversarial-order edge-stream representation of a loopless multigraph `A`.
- `BipStreamState`, `bipTestStreaming`: a `(4t + 1)`-pass randomized streaming implementation of
  `BipTest(G, 4t, ε')` via Knuth reservoir sampling in `O_{ε, c}(√n log n)` bits of memory.

## Main results

- `bipTestStreaming_run_eq`: on every edge stream `s` of a multigraph `A` with `1 ≤ |s| ≤ M`,
  the output distribution of `bipTestStreaming` after `4t + 1` passes equals `bipTest A hE (4t) ε'`.
- `thm_streaming` (`thm:streaming`): for every `ε ∈ (0, 1)` and polynomial edge-count exponent
  `c : ℕ`, there is an `O_ε(log n)`-pass, `O_{ε, c}(√n log n)`-space randomized streaming
  algorithm solving `\mathsf{MaxCut}[1, 1 - ε]` on `n`-vertex multigraphs with `≤ n ^ c` edges
  (with one-sided error: yes-instances are accepted with probability `1`).
-/

public section

namespace Papers.arxiv_2606_13583

open Finset BigOperators
open Cslib.WeightedCut Cslib.Probability.PMF Cslib.Streaming

section EdgeStreams

/-- An adversarially ordered list `s` of directed vertex pairs represents the loopless multigraph
`A` on `Fin n` if `s` has no self-loops and each undirected edge multiplicity `A u v` equals the
number of occurrences of `(u, v)` and `(v, u)` in `s`. -/
structure IsEdgeStreamOf {n : ℕ} (A : Fin n → Fin n → ℕ) (s : List (Fin n × Fin n)) : Prop where
  loopless_stream : ∀ e ∈ s, e.1 ≠ e.2
  adj_eq_count : ∀ u v : Fin n, A u v = s.count (u, v) + s.count (v, u)

theorem IsEdgeStreamOf.isMultigraph {n : ℕ} {A : Fin n → Fin n → ℕ}
    {s : List (Fin n × Fin n)} (hs : IsEdgeStreamOf A s) : IsMultigraph A := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · rw [hs.adj_eq_count u v, hs.adj_eq_count v u, add_comm]
  · rw [hs.adj_eq_count u u]
    have h0 : s.count (u, u) = 0 :=
      List.count_eq_zero.mpr fun hmem ↦ hs.loopless_stream (u, u) hmem rfl
    omega

/-- The list of neighbors of `v` along edges in `s` incident to `v`, in stream order. -/
def incidentNeighbors {n : ℕ} (v : Fin n) (s : List (Fin n × Fin n)) : List (Fin n) :=
  s.filterMap fun e ↦ if e.1 = v then some e.2 else if e.2 = v then some e.1 else none

private theorem incidentNeighbors_append {n : ℕ} (v : Fin n) (s₁ s₂ : List (Fin n × Fin n)) :
    incidentNeighbors v (s₁ ++ s₂) = incidentNeighbors v s₁ ++ incidentNeighbors v s₂ := by
  simp [incidentNeighbors, List.filterMap_append]

private theorem incidentNeighbors_length_le {n : ℕ} (v : Fin n) (s : List (Fin n × Fin n)) :
    (incidentNeighbors v s).length ≤ s.length :=
  List.length_filterMap_le _ s

private theorem incidentNeighbors_count {n : ℕ} {A : Fin n → Fin n → ℕ}
    {s : List (Fin n × Fin n)} (hs : IsEdgeStreamOf A s) (v u : Fin n) :
    (incidentNeighbors v s).count u = A v u := by
  rw [hs.adj_eq_count v u]
  have hloopless := hs.loopless_stream
  clear hs
  induction s with
  | nil => simp [incidentNeighbors]
  | cons e tl ih =>
    have he : e.1 ≠ e.2 := hloopless e (List.mem_cons_self ..)
    have htl : ∀ e' ∈ tl, e'.1 ≠ e'.2 := fun e' he' ↦ hloopless e' (List.mem_cons_of_mem _ he')
    have ih' := ih htl
    simp only [incidentNeighbors, List.filterMap_cons, List.count_cons, beq_iff_eq] at ih' ⊢
    rcases e with ⟨a, b⟩
    dsimp only at he ⊢
    by_cases hav : a = v
    · subst hav
      have hbv : b ≠ a := Ne.symm he
      by_cases hbu : b = u
      · subst hbu; simp [hbv.symm, ih']; omega
      · simp [hbu, hbv, ih']
    · by_cases hbv : b = v
      · subst hbv
        by_cases hau : a = u
        · subst hau; simp [hav, ih']; omega
        · simp [hau, hav, ih']
      · simp [hav, hbv, ih']

private theorem sum_list_count_eq_length {α : Type*} [Fintype α] [DecidableEq α] (xs : List α) :
    ∑ u : α, xs.count u = xs.length := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.count_cons, beq_iff_eq, List.length_cons]
    have hsplit : ∑ u : α, (tl.count u + if x = u then 1 else 0) =
        (∑ u : α, tl.count u) + ∑ u : α, (if x = u then 1 else 0) := sum_add_distrib
    rw [hsplit, ih, sum_eq_single x (fun u _ hux ↦ by simp [hux.symm])
      (fun h ↦ absurd (Finset.mem_univ x) h)]
    simp

theorem IsEdgeStreamOf.incidentNeighbors_length {n : ℕ} {A : Fin n → Fin n → ℕ}
    {s : List (Fin n × Fin n)} (hs : IsEdgeStreamOf A s) (v : Fin n) :
    (incidentNeighbors v s).length = rowDeg A v := by
  rw [← sum_list_count_eq_length (incidentNeighbors v s)]
  simp only [rowDeg]
  exact sum_congr rfl fun u _ ↦ incidentNeighbors_count hs v u

theorem IsEdgeStreamOf.totalDoubledWeight_eq {n : ℕ} {A : Fin n → Fin n → ℕ}
    {s : List (Fin n × Fin n)} (hs : IsEdgeStreamOf A s) :
    totalDoubledWeight A = 2 * s.length := by
  simp only [totalDoubledWeight, rowDeg]
  have h1 : ∑ u : Fin n, ∑ v : Fin n, A u v =
      (∑ u : Fin n, ∑ v : Fin n, s.count (u, v)) + ∑ u : Fin n, ∑ v : Fin n, s.count (v, u) := by
    simp_rw [hs.adj_eq_count, sum_add_distrib]
  rw [h1, ← Fintype.sum_prod_type', sum_list_count_eq_length s]
  have h2 : ∑ u : Fin n, ∑ v : Fin n, s.count (v, u) = s.length := by
    rw [sum_comm, ← Fintype.sum_prod_type', sum_list_count_eq_length s]
  rw [h2]; omega

/-- **Definition 1.4** (`def:max-cut-gap`) instantiated for randomized multi-pass streaming
algorithms: `μ` solves `\mathsf{MaxCut}[c, s]` in `p` passes on edge streams of length at most `M`
if it accepts every yes-instance (`c ≤ val_MC(G)`) with probability at least `2 / 3` and rejects
every no-instance (`val_MC(G) ≤ s`) with probability at least `2 / 3`. -/
def SolvesMaxCutGap {σ : Type*} {n : ℕ} (μ : MultiPass.Randomized σ (Fin n × Fin n) Bool)
    (p M : ℕ) (c s : ℝ) : Prop :=
  ∀ (A : Fin n → Fin n → ℕ) (es : List (Fin n × Fin n)),
    IsEdgeStreamOf A es → 1 ≤ es.length → es.length ≤ M →
      (c ≤ maxCutVal A → (2 / 3 : ℝ) ≤ (μ.map (fun alg ↦ alg.run p es) true).toReal) ∧
      (maxCutVal A ≤ s → (2 / 3 : ℝ) ≤ (μ.map (fun alg ↦ alg.run p es) false).toReal)

theorem solvesMaxCutGap_iff {σ : Type*} {n : ℕ}
    (μ : MultiPass.Randomized σ (Fin n × Fin n) Bool) (p M : ℕ) (c s : ℝ) :
    SolvesMaxCutGap μ p M c s ↔
      ∀ (A : Fin n → Fin n → ℕ) (es : List (Fin n × Fin n)),
        IsEdgeStreamOf A es → 1 ≤ es.length → es.length ≤ M →
          (c ≤ maxCutVal A → (2 / 3 : ℝ) ≤ (μ.map (fun alg ↦ alg.run p es) true).toReal) ∧
          (maxCutVal A ≤ s → (2 / 3 : ℝ) ≤ (μ.map (fun alg ↦ alg.run p es) false).toReal) := by
  rfl

end EdgeStreams

/-! ### Knuth Reservoir Sampling -/

section ReservoirSampling

/-- Random coin tape for Knuth reservoir sampling over a stream of length at most `M`. -/
abbrev ResCoin (M : ℕ) : Type :=
  (j : Fin M) → Fin (j.val + 1)

/-- Uniform distribution on `ResCoin M` (mutually independent uniform `Fin (j + 1)` draws). -/
noncomputable def resCoinPMF (M : ℕ) : PMF (ResCoin M) :=
  uniformOfFintype (ResCoin M)

/-- One step of Knuth reservoir sampling: on seeing the `j`-th item (`j < M`), replace the
candidate with probability `1 / (j + 1)` (i.e., when `coin ⟨j, _⟩ = 0`) and increment `j`. -/
def reservoirStep {α : Type*} {M : ℕ} (coin : ResCoin M) (st : α × Fin (M + 1)) (x : α) :
    α × Fin (M + 1) :=
  if h : st.2.val < M then
    let cand' := if coin ⟨st.2.val, h⟩ = ⟨0, Nat.succ_pos _⟩ then x else st.1
    (cand', ⟨st.2.val + 1, by omega⟩)
  else
    st

/-- Running Knuth reservoir sampling over a list `xs` starting from default candidate `dflt`. -/
def reservoirRun {α : Type*} {M : ℕ} (coin : ResCoin M) (dflt : α) (xs : List α) :
    α × Fin (M + 1) :=
  xs.foldl (reservoirStep coin) (dflt, ⟨0, Nat.succ_pos _⟩)

private theorem reservoirRun_snd {α : Type*} {M : ℕ} (coin : ResCoin M) (dflt : α)
    (xs : List α) (hM : xs.length ≤ M) : (reservoirRun coin dflt xs).2.val = xs.length := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    simp only [reservoirRun, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlen : xs.length < M := by simp at hM; omega
    have ih' := ih (by omega)
    unfold reservoirRun at ih'
    simp only [reservoirStep, ih', hlen, ↓reduceDIte, List.length_append, List.length_singleton]

private theorem reservoirRun_depends_prefix {α : Type*} {M : ℕ} (c₁ c₂ : ResCoin M) (dflt : α)
    (xs : List α) (hM : xs.length ≤ M) (hpre : ∀ j : Fin M, j.val < xs.length → c₁ j = c₂ j) :
    reservoirRun c₁ dflt xs = reservoirRun c₂ dflt xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    have hlen : xs.length < M := by simp at hM; omega
    have hxs := ih (by omega) fun j hj ↦ hpre j (by simp; omega)
    have hlast : c₁ ⟨xs.length, hlen⟩ = c₂ ⟨xs.length, hlen⟩ :=
      hpre ⟨xs.length, hlen⟩ (by simp)
    have hsnd := reservoirRun_snd c₁ dflt xs (by omega)
    simp only [reservoirRun, List.foldl_append, List.foldl_cons, List.foldl_nil] at hxs hsnd ⊢
    rw [← hxs]
    rcases hst : xs.foldl (reservoirStep c₁) (dflt, ⟨0, Nat.succ_pos _⟩) with ⟨cand, cnt⟩
    rw [hst] at hsnd
    dsimp only at hsnd
    have hcnt : cnt = ⟨xs.length, by omega⟩ := Fin.ext hsnd
    rw [hcnt]
    simp only [reservoirStep, hlen, ↓reduceDIte, hlast]

private theorem pmf_map_apply_toReal_stream {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (b : β) :
    (p.map f b).toReal = ∑ a : α, if b = f a then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ ↦ by
    split_ifs
    · exact PMF.apply_ne_top p a
    · exact ENNReal.zero_ne_top)]
  refine sum_congr rfl fun a _ ↦ ?_
  split_ifs <;> simp

private theorem pmf_bind_apply_toReal_stream {α β : Type*} [Fintype α] (p : PMF α)
    (f : α → PMF β) (b : β) :
    (p.bind f b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum
    (fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top p a) (PMF.apply_ne_top (f a) b))]
  exact sum_congr rfl fun a _ ↦ ENNReal.toReal_mul

private theorem pmf_ofReal_eq_stream {α : Type*} {p q : PMF α}
    (h : ∀ a, (p a).toReal = (q a).toReal) : p = q := by
  ext a
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top p a) (PMF.apply_ne_top q a)).mp (h a)

private theorem uniformOfFintype_map_toReal {α β : Type*} [Fintype α] [Nonempty α]
    [DecidableEq β] (f : α → β) (y : β) :
    ((uniformOfFintype α).map f y).toReal =
      ((Finset.univ.filter fun a : α ↦ f a = y).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [pmf_map_apply_toReal_stream]
  have hconst : ∀ a : α, (uniformOfFintype α a).toReal = (Fintype.card α : ℝ)⁻¹ := fun a ↦ by
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hconst]
  have hswap : ∀ a : α, (if y = f a then (Fintype.card α : ℝ)⁻¹ else 0) =
      if f a = y then (Fintype.card α : ℝ)⁻¹ else 0 := fun a ↦ if_congr eq_comm rfl rfl
  simp_rw [hswap, ← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- **Reservoir sampling uniformity**: for any nonempty list `xs` of length at most `M`,
`reservoirRun c dflt xs` under `c ~ resCoinPMF M` returns each item `y` with exact probability
`xs.count y / xs.length`. -/
private theorem reservoir_uniform {α : Type*} [DecidableEq α] {M : ℕ} (dflt : α)
    (xs : List α) (hpos : 1 ≤ xs.length) (hM : xs.length ≤ M) (y : α) :
    ((resCoinPMF M).map (fun c ↦ (reservoirRun c dflt xs).1) y).toReal =
      (xs.count y : ℝ) / (xs.length : ℝ) := by
  induction xs using List.reverseRecOn with
  | nil => simp at hpos
  | append_singleton xs x ih =>
    by_cases hxs : xs.length = 0
    · have hnil : xs = [] := List.eq_nil_of_length_eq_zero hxs
      subst hnil
      simp only [List.nil_append, List.length_singleton, Nat.cast_one, div_one, List.count_cons,
        List.count_nil, beq_iff_eq, zero_add]
      have hMpos : 0 < M := by simp at hM; omega
      have hconst : ∀ c : ResCoin M, (reservoirRun c dflt [x]).1 = x := fun c ↦ by
        simp only [reservoirRun, List.foldl_cons, List.foldl_nil, reservoirStep, hMpos, ↓reduceDIte]
        have h0 : c ⟨0, hMpos⟩ = ⟨0, Nat.succ_pos 0⟩ :=
          Fin.ext (Nat.lt_one_iff.mp (c ⟨0, hMpos⟩).isLt)
        simp [h0]
      unfold resCoinPMF
      rw [uniformOfFintype_map_toReal]
      simp_rw [hconst]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, Finset.filter_true, card_univ, Nat.cast_one]
        have hcard : (Fintype.card (ResCoin M) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        exact div_self hcard
      · simp [hxy]
    · have hxs_pos : 1 ≤ xs.length := by omega
      have hxs_lt : xs.length < M := by simp at hM; omega
      have ih' := ih hxs_pos (by omega)
      set d := xs.length
      let j₀ : Fin M := ⟨d, hxs_lt⟩
      let Rest := (j : { j : Fin M // j ≠ j₀ }) → Fin (j.val.val + 1)
      let e : ResCoin M ≃ Fin (d + 1) × Rest :=
        { toFun := fun c ↦ (c j₀, fun j ↦ c j.val)
          invFun := fun p j ↦ if h : j = j₀ then h ▸ p.1 else p.2 ⟨j, h⟩
          left_inv := fun c ↦ by
            funext j
            by_cases h : j = j₀
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨k, r⟩ ↦ by
            apply Prod.ext
            · simp
            · funext ⟨j, hj⟩; simp [hj] }
      have hcard_eq : Fintype.card (ResCoin M) = (d + 1) * Fintype.card Rest := by
        rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
      have hstep_val : ∀ (k : Fin (d + 1)) (r : Rest),
          (reservoirRun (e.symm (k, r)) dflt (xs ++ [x])).1 =
            if k = ⟨0, Nat.succ_pos d⟩ then x
            else (reservoirRun (e.symm (⟨0, Nat.succ_pos d⟩, r)) dflt xs).1 := by
        intro k r
        have hsnd := reservoirRun_snd (e.symm (k, r)) dflt xs (by omega)
        have hpre : reservoirRun (e.symm (k, r)) dflt xs =
            reservoirRun (e.symm (⟨0, Nat.succ_pos d⟩, r)) dflt xs := by
          refine reservoirRun_depends_prefix _ _ dflt xs (by omega) fun j hj ↦ ?_
          have hne : j ≠ j₀ := fun h ↦ by subst h; simp [j₀, d] at hj
          simp [e, hne]
        simp only [reservoirRun, List.foldl_append, List.foldl_cons, List.foldl_nil] at hsnd hpre ⊢
        rcases hst : xs.foldl (reservoirStep (e.symm (k, r))) (dflt, ⟨0, Nat.succ_pos _⟩) with
          ⟨cand, cnt⟩
        rw [hst] at hsnd hpre
        dsimp only at hsnd
        have hcnt : cnt = ⟨d, by omega⟩ := Fin.ext hsnd
        rw [hcnt]
        simp only [reservoirStep, hxs_lt, ↓reduceDIte]
        have hkj' : e.symm (k, r) j₀ = k := by simp [e]
        change (if e.symm (k, r) j₀ = ⟨0, Nat.succ_pos d⟩ then x else cand) = _
        rw [hkj']
        split_ifs
        · rfl
        · exact congrArg Prod.fst hpre
      have hpre_cnt : ((Finset.univ.filter fun r : Rest ↦
          (reservoirRun (e.symm (⟨0, Nat.succ_pos d⟩, r)) dflt xs).1 = y).card : ℝ) /
          (Fintype.card Rest : ℝ) = (xs.count y : ℝ) / (d : ℝ) := by
        rw [← ih']
        unfold resCoinPMF
        rw [uniformOfFintype_map_toReal]
        have hbij : (Finset.univ.filter fun c : ResCoin M ↦ (reservoirRun c dflt xs).1 = y).card =
            (d + 1) * (Finset.univ.filter fun r : Rest ↦
              (reservoirRun (e.symm (⟨0, Nat.succ_pos d⟩, r)) dflt xs).1 = y).card := by
          have h1 : (Finset.univ.filter fun c : ResCoin M ↦ (reservoirRun c dflt xs).1 = y).card =
              (Finset.univ.filter fun p : Fin (d + 1) × Rest ↦
                (reservoirRun (e.symm p) dflt xs).1 = y).card := by
            refine Finset.card_bij (fun c _ ↦ e c) ?_ ?_ ?_
            · intro c hc; simp only [mem_filter, Finset.mem_univ, true_and] at hc ⊢; simpa using hc
            · intro c₁ _ c₂ _ h; exact e.injective h
            · intro p hp
              simp only [mem_filter, Finset.mem_univ, true_and] at hp
              exact ⟨e.symm p, by simp [hp], e.apply_symm_apply p⟩
          rw [h1]
          have h2 : (Finset.univ.filter fun p : Fin (d + 1) × Rest ↦
              (reservoirRun (e.symm p) dflt xs).1 = y) =
              (Finset.univ : Finset (Fin (d + 1))) ×ˢ (Finset.univ.filter fun r : Rest ↦
                (reservoirRun (e.symm (⟨0, Nat.succ_pos d⟩, r)) dflt xs).1 = y) := by
            ext ⟨k, r⟩
            simp only [mem_filter, Finset.mem_univ, true_and, mem_product]
            have hdep : reservoirRun (e.symm (k, r)) dflt xs =
                reservoirRun (e.symm (⟨0, Nat.succ_pos d⟩, r)) dflt xs := by
              refine reservoirRun_depends_prefix _ _ dflt xs (by omega) fun j hj ↦ ?_
              have hne : j ≠ j₀ := fun h ↦ by subst h; simp [j₀, d] at hj
              simp [e, hne]
            rw [hdep]
          rw [h2, card_product, card_univ, Fintype.card_fin]
        rw [hbij, hcard_eq, Nat.cast_mul, Nat.cast_mul]
        have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hd1]
      unfold resCoinPMF
      rw [uniformOfFintype_map_toReal]
      have hcnt_all : (Finset.univ.filter fun c : ResCoin M ↦
          (reservoirRun c dflt (xs ++ [x])).1 = y).card =
          (if x = y then Fintype.card Rest else 0) +
          d * (Finset.univ.filter fun r : Rest ↦
            (reservoirRun (e.symm (⟨0, Nat.succ_pos d⟩, r)) dflt xs).1 = y).card := by
        have h1 : (Finset.univ.filter fun c : ResCoin M ↦
            (reservoirRun c dflt (xs ++ [x])).1 = y).card =
            (Finset.univ.filter fun p : Fin (d + 1) × Rest ↦
              (reservoirRun (e.symm p) dflt (xs ++ [x])).1 = y).card := by
          refine Finset.card_bij (fun c _ ↦ e c) ?_ ?_ ?_
          · intro c hc; simp only [mem_filter, Finset.mem_univ, true_and] at hc ⊢; simpa using hc
          · intro c₁ _ c₂ _ h; exact e.injective h
          · intro p hp
            simp only [mem_filter, Finset.mem_univ, true_and] at hp
            exact ⟨e.symm p, by simp [hp], e.apply_symm_apply p⟩
        rw [h1]
        have hpart : (Finset.univ.filter fun p : Fin (d + 1) × Rest ↦
            (reservoirRun (e.symm p) dflt (xs ++ [x])).1 = y).card =
            ∑ k : Fin (d + 1), (Finset.univ.filter fun r : Rest ↦
              (reservoirRun (e.symm (k, r)) dflt (xs ++ [x])).1 = y).card := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          refine sum_congr rfl fun k _ ↦ (Finset.card_filter _ _).symm
        rw [hpart, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)))]
        congr 1
        · simp only [hstep_val ⟨0, Nat.succ_pos d⟩, ↓reduceIte]
          by_cases hxy : x = y
          · simp [hxy]
          · simp [hxy]
        · have hne_term : ∀ k ∈ (Finset.univ : Finset (Fin (d + 1))).erase ⟨0, Nat.succ_pos d⟩,
              (Finset.univ.filter fun r : Rest ↦
                (reservoirRun (e.symm (k, r)) dflt (xs ++ [x])).1 = y).card =
              (Finset.univ.filter fun r : Rest ↦
                (reservoirRun (e.symm (⟨0, Nat.succ_pos d⟩, r)) dflt xs).1 = y).card := by
            intro k hk
            have hk0 : k ≠ ⟨0, Nat.succ_pos d⟩ := ne_of_mem_erase hk
            simp_rw [hstep_val k, ite_eq_right hk0]
          rw [sum_congr rfl hne_term, sum_const,
            card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_fin]
          simp [smul_eq_mul]
      rw [hcnt_all, hcard_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
      have hRest_ne : (Fintype.card Rest : ℝ) ≠ 0 := by
        have : Nonempty Rest := ⟨fun j ↦ ⟨0, Nat.succ_pos _⟩⟩
        exact_mod_cast Fintype.card_ne_zero
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hpre_mul : ((Finset.univ.filter fun r : Rest ↦
          (reservoirRun (e.symm (⟨0, Nat.succ_pos d⟩, r)) dflt xs).1 = y).card : ℝ) =
          ((xs.count y : ℝ) / (d : ℝ)) * (Fintype.card Rest : ℝ) := by
        exact (div_eq_iff hRest_ne).mp hpre_cnt
      rw [hpre_mul]
      have hcnt_append : ((xs ++ [x]).count y : ℝ) =
          (xs.count y : ℝ) + if x = y then 1 else 0 := by
        rw [List.count_append, List.count_singleton]
        by_cases hxy : x = y
        · subst hxy; simp
        · simp [hxy]
      have hlen_append : ((xs ++ [x]).length : ℝ) = ((d + 1 : ℕ) : ℝ) := by
        simp [d]
      rw [hcnt_append, hlen_append]
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte]
        field_simp [hRest_ne, hd_ne, hd1_ne]
        ring
      · simp only [hxy, ↓reduceIte, Nat.cast_zero, zero_add, add_zero]
        field_simp [hRest_ne, hd_ne, hd1_ne]

end ReservoirSampling

/-! ### Multi-Pass Streaming Implementation of `BipTest` -/

section StreamingAlgorithm

/-- Memory state of the multi-pass streaming implementation of `BipTest` with `L` starts,
`k` walks per start, maximum walk length `m`, and stream length bound `M`. -/
structure BipStreamState (n M m L k : ℕ) where
  /-- Current pass index (`0` = start sampling, `1..m` = walk steps, `m + 1` = finished). -/
  passNum : Fin (m + 2)
  /-- Current vertex of each walk `(a, i)`. -/
  cur : Fin L → Fin k → Fin n
  /-- Reservoir candidate for the next vertex of each walk `(a, i)`. -/
  cand : Fin L → Fin k → Fin n
  /-- Number of relevant items seen in the current pass (saturated at `M`). -/
  seen : Fin L → Fin k → Fin (M + 1)
  /-- Sampled `\mathrm{Bin}(m, 1/2)` walk length for each walk `(a, i)`. -/
  len : Fin L → Fin k → Fin (m + 1)

private def bipStreamStateEquiv (n M m L k : ℕ) :
    BipStreamState n M m L k ≃
      Fin (m + 2) × (Fin L → Fin k → Fin n) × (Fin L → Fin k → Fin n) ×
      (Fin L → Fin k → Fin (M + 1)) × (Fin L → Fin k → Fin (m + 1)) where
  toFun q := (q.passNum, q.cur, q.cand, q.seen, q.len)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_bipStreamState (n M m L k : ℕ) :
    @Fintype.card (BipStreamState n M m L k)
      (Fintype.ofEquiv _ (bipStreamStateEquiv n M m L k).symm) =
      (m + 2) * (n * n * (M + 1) * (m + 1)) ^ (L * k) := by
  rw [@Fintype.card_congr _ _ (Fintype.ofEquiv _ _) _ (bipStreamStateEquiv n M m L k)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hexp : ∀ a : ℕ, (a ^ k) ^ L = a ^ (L * k) := fun a ↦ by
    rw [← pow_mul, mul_comm]
  rw [hexp n, hexp (M + 1), hexp (m + 1)]
  rw [mul_pow, mul_pow, mul_pow]
  ring

/-- One deterministic realization of the `(m + 1)`-pass streaming `BipTest` algorithm for fixed
public-coin tapes `startCoins`, `lengths`, and `stepCoins`. -/
noncomputable def bipTestStreamDet (n : ℕ) (hn : 0 < n) (M m L k : ℕ)
    (startCoins : Fin L → ResCoin M × Bool)
    (lengths : Fin L → Fin k → Fin (m + 1))
    (stepCoins : Fin L → Fin k → Fin m → ResCoin M) :
    MultiPass (BipStreamState n M m L k) (Fin n × Fin n) Bool where
  init :=
    { passNum := ⟨0, Nat.succ_pos _⟩
      cur := fun _ _ ↦ ⟨0, hn⟩
      cand := fun _ _ ↦ ⟨0, hn⟩
      seen := fun _ _ ↦ ⟨0, Nat.succ_pos _⟩
      len := lengths }
  update q e :=
    if q.passNum.val = 0 then
      { q with
        cand := fun a i ↦
          (reservoirStep (startCoins a).1 (q.cand a i, q.seen a i)
            (if (startCoins a).2 then e.2 else e.1)).1
        seen := fun a i ↦
          (reservoirStep (startCoins a).1 (q.cand a i, q.seen a i)
            (if (startCoins a).2 then e.2 else e.1)).2 }
    else if hlt : q.passNum.val - 1 < m then
      let r : Fin m := ⟨q.passNum.val - 1, hlt⟩
      let upd : Fin L → Fin k → Fin n × Fin (M + 1) := fun a i ↦
        if r.val < (q.len a i).val then
          if e.1 = q.cur a i then
            reservoirStep (stepCoins a i r) (q.cand a i, q.seen a i) e.2
          else if e.2 = q.cur a i then
            reservoirStep (stepCoins a i r) (q.cand a i, q.seen a i) e.1
          else (q.cand a i, q.seen a i)
        else (q.cand a i, q.seen a i)
      { q with
        cand := fun a i ↦ (upd a i).1
        seen := fun a i ↦ (upd a i).2 }
    else q
  endPass q :=
    if q.passNum.val = 0 then
      { passNum := ⟨1, by omega⟩
        cur := q.cand
        cand := q.cand
        seen := fun _ _ ↦ ⟨0, Nat.succ_pos _⟩
        len := q.len }
    else if hlt : q.passNum.val - 1 < m then
      let cur' : Fin L → Fin k → Fin n := fun a i ↦
        if q.passNum.val - 1 < (q.len a i).val then q.cand a i else q.cur a i
      { passNum := ⟨q.passNum.val + 1, by omega⟩
        cur := cur'
        cand := cur'
        seen := fun _ _ ↦ ⟨0, Nat.succ_pos _⟩
        len := q.len }
    else q
  output q :=
    decide (∀ a : Fin L, noParityClashBool (fun i ↦ (q.cur a i, q.len a i)) = true)

/-- Randomized `(m + 1)`-pass streaming algorithm simulating `BipTest` with `L` starts and `k`
walks per start on streams of length at most `M`. -/
noncomputable def bipTestStreamingAux (n : ℕ) (hn : 0 < n) (M m L k : ℕ) :
    MultiPass.Randomized (BipStreamState n M m L k) (Fin n × Fin n) Bool :=
  (iid (uniformOfFintype (ResCoin M × Bool)) L).bind fun startCoins ↦
  (iid (iid (binomPMF m) k) L).bind fun lengths ↦
  (iid (iid (iid (resCoinPMF M) m) k) L).map fun stepCoins ↦
    bipTestStreamDet n hn M m L k startCoins lengths stepCoins

/-- The streaming `BipTest(G, 4t, ε')` algorithm on `n`-vertex graphs with edge-stream length at
most `M`. -/
noncomputable def bipTestStreaming (n : ℕ) (hn : 0 < n) (M t : ℕ) (ε' : ℝ) :
    MultiPass.Randomized
      (BipStreamState n M (4 * t) (bipTestNumStarts ε') (bipTestNumWalks n ε'))
      (Fin n × Fin n) Bool :=
  bipTestStreamingAux n hn M (4 * t) (bipTestNumStarts ε') (bipTestNumWalks n ε')

private def simStartVertex {n M : ℕ} (hn : 0 < n) (sc : ResCoin M × Bool)
    (s : List (Fin n × Fin n)) : Fin n :=
  (reservoirRun sc.1 ⟨0, hn⟩ (s.map fun e ↦ if sc.2 then e.2 else e.1)).1

private def simWalkStep {n M : ℕ} (s : List (Fin n × Fin n)) (v : Fin n) (c : ResCoin M) : Fin n :=
  (reservoirRun c v (incidentNeighbors v s)).1

private def simWalkPrefix {n M m : ℕ} (s : List (Fin n × Fin n)) (v : Fin n) (ℓ : ℕ)
    (sc : Fin m → ResCoin M) : (r : ℕ) → r ≤ m → Fin n
  | 0, _ => v
  | r + 1, hr =>
    let prev := simWalkPrefix s v ℓ sc r (by omega)
    if r < ℓ then simWalkStep s prev (sc ⟨r, by omega⟩) else prev

private theorem foldl_incident_eq_reservoirRun {n M : ℕ} (v : Fin n) (coin : ResCoin M)
    (init : Fin n × Fin (M + 1)) (s : List (Fin n × Fin n)) :
    s.foldl (fun st e ↦
        if e.1 = v then reservoirStep coin st e.2
        else if e.2 = v then reservoirStep coin st e.1
        else st) init =
      (incidentNeighbors v s).foldl (reservoirStep coin) init := by
  induction s generalizing init with
  | nil => rfl
  | cons e tl ih =>
    simp only [List.foldl_cons, incidentNeighbors, List.filterMap_cons]
    by_cases h1 : e.1 = v
    · simp only [h1, ↓reduceIte, List.foldl_cons]; exact ih _
    · by_cases h2 : e.2 = v
      · simp only [h1, h2, ↓reduceIte, List.foldl_cons]; exact ih _
      · simp only [h1, h2, ↓reduceIte]; exact ih _

private theorem bipTestStreamDet_passes_one {n : ℕ} (hn : 0 < n) (M m L k : ℕ)
    (startCoins : Fin L → ResCoin M × Bool) (lengths : Fin L → Fin k → Fin (m + 1))
    (stepCoins : Fin L → Fin k → Fin m → ResCoin M) (s : List (Fin n × Fin n)) :
    let alg := bipTestStreamDet n hn M m L k startCoins lengths stepCoins
    alg.passes s 1 =
      { passNum := ⟨1, by omega⟩
        cur := fun a _ ↦ simStartVertex hn (startCoins a) s
        cand := fun a _ ↦ simStartVertex hn (startCoins a) s
        seen := fun _ _ ↦ ⟨0, Nat.succ_pos _⟩
        len := lengths } := by
  intro alg
  have hfold : ∀ (s : List (Fin n × Fin n)) (q : BipStreamState n M m L k),
      q.passNum.val = 0 →
      (alg.stateFrom q s).passNum = q.passNum ∧
      (alg.stateFrom q s).len = q.len ∧
      ∀ a i, ((alg.stateFrom q s).cand a i, (alg.stateFrom q s).seen a i) =
        (s.map fun e ↦ if (startCoins a).2 then e.2 else e.1).foldl
          (reservoirStep (startCoins a).1) (q.cand a i, q.seen a i) := by
    intro s
    induction s with
    | nil => intro q _; exact ⟨rfl, rfl, fun _ _ ↦ rfl⟩
    | cons e tl ih =>
      intro q h0
      have hupd : (alg.update q e).passNum = q.passNum ∧
          (alg.update q e).len = q.len ∧
          ∀ a i, ((alg.update q e).cand a i, (alg.update q e).seen a i) =
            reservoirStep (startCoins a).1 (q.cand a i, q.seen a i)
              (if (startCoins a).2 then e.2 else e.1) := by
        have hq0 : q.passNum = 0 := Fin.ext h0
        refine ⟨?_, ?_, fun a i ↦ ?_⟩ <;> simp [alg, bipTestStreamDet, hq0]
      obtain ⟨hp, hl, hcs⟩ := ih (alg.update q e) (hupd.1.symm ▸ h0)
      refine ⟨hp.trans hupd.1, hl.trans hupd.2.1, fun a i ↦ ?_⟩
      simp only [Algorithm.stateFrom_cons, List.map_cons, List.foldl_cons]
      rw [hcs a i, hupd.2.2 a i]
  have h1 := hfold s alg.init rfl
  rw [MultiPass.passes_succ, MultiPass.passes_zero, MultiPass.pass]
  have hp0 : (alg.stateFrom alg.init s).passNum.val = 0 := by rw [h1.1]; rfl
  change (if (alg.stateFrom alg.init s).passNum.val = 0 then _ else _) = _
  rw [ite_eq_left hp0]
  congr 1
  · funext a i; exact congrArg Prod.fst (h1.2.2 a i)
  · funext a i; exact congrArg Prod.fst (h1.2.2 a i)
  · exact h1.2.1

private theorem bipTestStreamDet_passes_succ {n : ℕ} (hn : 0 < n) (M m L k : ℕ)
    (startCoins : Fin L → ResCoin M × Bool) (lengths : Fin L → Fin k → Fin (m + 1))
    (stepCoins : Fin L → Fin k → Fin m → ResCoin M) (s : List (Fin n × Fin n))
    (r : ℕ) (hr : r ≤ m) :
    let alg := bipTestStreamDet n hn M m L k startCoins lengths stepCoins
    alg.passes s (r + 1) =
      { passNum := ⟨r + 1, by omega⟩
        cur := fun a i ↦ simWalkPrefix s (simStartVertex hn (startCoins a) s)
          (lengths a i).val (stepCoins a i) r hr
        cand := fun a i ↦ simWalkPrefix s (simStartVertex hn (startCoins a) s)
          (lengths a i).val (stepCoins a i) r hr
        seen := fun _ _ ↦ ⟨0, Nat.succ_pos _⟩
        len := lengths } := by
  intro alg
  induction r with
  | zero => exact bipTestStreamDet_passes_one hn M m L k startCoins lengths stepCoins s
  | succ r ih =>
    have ih' := ih (by omega)
    rw [MultiPass.passes_succ, MultiPass.pass, ih']
    set q₀ : BipStreamState n M m L k :=
      { passNum := ⟨r + 1, by omega⟩
        cur := fun a i ↦ simWalkPrefix s (simStartVertex hn (startCoins a) s)
          (lengths a i).val (stepCoins a i) r (by omega)
        cand := fun a i ↦ simWalkPrefix s (simStartVertex hn (startCoins a) s)
          (lengths a i).val (stepCoins a i) r (by omega)
        seen := fun _ _ ↦ ⟨0, Nat.succ_pos _⟩
        len := lengths }
    have hfold : ∀ (es : List (Fin n × Fin n)) (q : BipStreamState n M m L k),
        q.passNum = ⟨r + 1, by omega⟩ → q.cur = q₀.cur → q.len = lengths →
        (alg.stateFrom q es).passNum = ⟨r + 1, by omega⟩ ∧
        (alg.stateFrom q es).cur = q₀.cur ∧
        (alg.stateFrom q es).len = lengths ∧
        ∀ a i, r < (lengths a i).val →
          ((alg.stateFrom q es).cand a i, (alg.stateFrom q es).seen a i) =
            (incidentNeighbors (q₀.cur a i) es).foldl (reservoirStep (stepCoins a i ⟨r, by omega⟩))
              (q.cand a i, q.seen a i) := by
      intro es
      induction es with
      | nil =>
        intro q hp hcur hlen
        exact ⟨hp, hcur, hlen, fun _ _ _ ↦ rfl⟩
      | cons e tl ihtl =>
        intro q hp hcur hlen
        rcases q with ⟨pN, cur, cand, seen, len'⟩
        dsimp only at hp hcur hlen
        subst pN; subst cur; subst len'
        have hrm : r < m := by omega
        have hp' : (alg.update ⟨⟨r + 1, by omega⟩, q₀.cur, cand, seen, lengths⟩ e).passNum =
            ⟨r + 1, by omega⟩ := by
          simp [alg, bipTestStreamDet, hrm]
        have hcur' : (alg.update ⟨⟨r + 1, by omega⟩, q₀.cur, cand, seen, lengths⟩ e).cur =
            q₀.cur := by
          simp [alg, bipTestStreamDet, hrm]
        have hlen' : (alg.update ⟨⟨r + 1, by omega⟩, q₀.cur, cand, seen, lengths⟩ e).len =
            lengths := by
          simp [alg, bipTestStreamDet, hrm]
        obtain ⟨hp2, hcur2, hlen2, hcs2⟩ := ihtl _ hp' hcur' hlen'
        refine ⟨hp2, hcur2, hlen2, fun a i hri ↦ ?_⟩
        simp only [Algorithm.stateFrom_cons]
        rw [hcs2 a i hri]
        have hstep_eq :
            ((alg.update ⟨⟨r + 1, by omega⟩, q₀.cur, cand, seen, lengths⟩ e).cand a i,
              (alg.update ⟨⟨r + 1, by omega⟩, q₀.cur, cand, seen, lengths⟩ e).seen a i) =
            (if e.1 = q₀.cur a i then
              reservoirStep (stepCoins a i ⟨r, by omega⟩) (cand a i, seen a i) e.2
            else if e.2 = q₀.cur a i then
              reservoirStep (stepCoins a i ⟨r, by omega⟩) (cand a i, seen a i) e.1
            else (cand a i, seen a i)) := by
          simp only [alg, bipTestStreamDet, hrm, ↓reduceDIte, Nat.add_one_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel, hri]
        rw [hstep_eq]
        simp only [incidentNeighbors, List.filterMap_cons]
        by_cases h1 : e.1 = q₀.cur a i
        · simp [h1]
        · by_cases h2 : e.2 = q₀.cur a i
          · simp [h1, h2]
          · simp [h1, h2]
    obtain ⟨hp, hcur, hlen, hcs⟩ := hfold s q₀ rfl rfl rfl
    rcases hst : alg.stateFrom q₀ s with ⟨pN, cur, cand, seen, len'⟩
    rw [hst] at hp hcur hlen hcs
    dsimp only at hp hcur hlen hcs
    subst pN; subst cur; subst len'
    have hrm : r < m := by omega
    simp only [alg, bipTestStreamDet, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      hrm, ↓reduceDIte]
    have hcur_eq : (fun a i ↦ if r < (lengths a i).val then cand a i else q₀.cur a i) =
        (fun a i ↦ simWalkPrefix s (simStartVertex hn (startCoins a) s)
          (lengths a i).val (stepCoins a i) (r + 1) hr) := by
      funext a i
      simp only [simWalkPrefix]
      by_cases hri : r < (lengths a i).val
      · simp only [hri, ↓reduceIte]
        exact congrArg Prod.fst (hcs a i hri)
      · simp [hri, q₀]
    congr 1

private theorem simStartVertex_dist {n M : ℕ} (hn : 0 < n) {A : Fin n → Fin n → ℕ}
    {s : List (Fin n × Fin n)} (hs : IsEdgeStreamOf A s) (hs1 : 1 ≤ s.length) (hsM : s.length ≤ M)
    (hE : 0 < totalDoubledWeight A) :
    (uniformOfFintype (ResCoin M × Bool)).map (fun sc ↦ simStartVertex hn sc s) =
      stationaryDist A hE := by
  refine pmf_ofReal_eq_stream fun v ↦ ?_
  rw [stationaryDist_toReal, degWeight_eq, hs.totalDoubledWeight_eq]
  have hunif : uniformOfFintype (ResCoin M × Bool) =
      (uniformOfFintype Bool).bind fun b ↦ (resCoinPMF M).map fun c ↦ (c, b) := by
    refine pmf_ofReal_eq_stream fun ⟨c, b⟩ ↦ ?_
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,
      pmf_bind_apply_toReal_stream]
    rw [sum_eq_single b]
    · rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_bool, Nat.cast_ofNat, pmf_map_apply_toReal_stream, sum_eq_single c]
      · simp only [↓reduceIte, resCoinPMF, uniformOfFintype_apply, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
        ring
      · intro c' _ hc'; simp [hc'.symm]
      · intro h; exact absurd (Finset.mem_univ c) h
    · intro b' _ hb'
      rw [pmf_map_apply_toReal_stream]
      have h0 : ∑ a : ResCoin M, (if (c, b) = (a, b') then (resCoinPMF M a).toReal else 0) = 0 :=
        sum_eq_zero fun a _ ↦ by simp [hb'.symm]
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [hunif, PMF.map_bind]
  simp_rw [PMF.map_comp]
  rw [pmf_bind_apply_toReal_stream, Fintype.sum_bool]
  have hb_prob : ∀ b : Bool, (uniformOfFintype Bool b).toReal = (1 / 2 : ℝ) := fun b ↦ by
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_bool]
    norm_num
  rw [hb_prob true, hb_prob false]
  have htrue : ((resCoinPMF M).map (fun c ↦ simStartVertex hn (c, true) s) v).toReal =
      ((s.map Prod.snd).count v : ℝ) / (s.length : ℝ) := by
    have hlen : (s.map Prod.snd).length = s.length := List.length_map _
    have hres := reservoir_uniform (M := M) (⟨0, hn⟩ : Fin n) (s.map Prod.snd)
      (by omega) (by omega) v
    simpa [simStartVertex, hlen] using hres
  have hfalse : ((resCoinPMF M).map (fun c ↦ simStartVertex hn (c, false) s) v).toReal =
      ((s.map Prod.fst).count v : ℝ) / (s.length : ℝ) := by
    have hlen : (s.map Prod.fst).length = s.length := List.length_map _
    have hres := reservoir_uniform (M := M) (⟨0, hn⟩ : Fin n) (s.map Prod.fst)
      (by omega) (by omega) v
    simpa [simStartVertex, hlen] using hres
  dsimp only [Function.comp_def]
  rw [htrue, hfalse]
  have hdeg_eq : (s.map Prod.snd).count v + (s.map Prod.fst).count v = rowDeg A v := by
    rw [← hs.incidentNeighbors_length v]
    have haux : ∀ s' : List (Fin n × Fin n), (∀ e' ∈ s', e'.1 ≠ e'.2) →
        (s'.map Prod.snd).count v + (s'.map Prod.fst).count v =
          (incidentNeighbors v s').length := by
      intro s'
      induction s' with
      | nil => intro _; simp [incidentNeighbors]
      | cons e tl ih =>
        intro hloopless
        have he : e.1 ≠ e.2 := hloopless e (List.mem_cons_self ..)
        have ih' := ih fun e' he' ↦ hloopless e' (List.mem_cons_of_mem _ he')
        simp only [List.map_cons, List.count_cons, beq_iff_eq, incidentNeighbors,
          List.filterMap_cons] at ih' ⊢
        by_cases h1 : e.1 = v
        · have h2 : e.2 ≠ v := fun h ↦ he (h1.trans h.symm)
          simp [h1, h2]; omega
        · by_cases h2 : e.2 = v
          · simp [h1, h2]; omega
          · simp [h1, h2]; omega
    exact haux s hs.loopless_stream
  rw [← mul_add, ← add_div, ← Nat.cast_add, hdeg_eq, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem simWalkStep_dist {n M : ℕ} {A : Fin n → Fin n → ℕ}
    {s : List (Fin n × Fin n)} (hs : IsEdgeStreamOf A s) (hsM : s.length ≤ M)
    {v : Fin n} (hv : 0 < rowDeg A v) :
    (resCoinPMF M).map (fun c ↦ simWalkStep s v c) = simpleWalkStep A v := by
  refine pmf_ofReal_eq_stream fun u ↦ ?_
  rw [simpleWalkStep_toReal_of_pos hv]
  have hlen : (incidentNeighbors v s).length = rowDeg A v := hs.incidentNeighbors_length v
  have hle : (incidentNeighbors v s).length ≤ M :=
    (incidentNeighbors_length_le v s).trans hsM
  have hres := reservoir_uniform (M := M) v (incidentNeighbors v s) (by omega) hle u
  rw [hlen, incidentNeighbors_count hs v u] at hres
  exact hres

private theorem simpleWalkDist_support_nonisolated {V : Type*} [Fintype V] {A : V → V → ℕ}
    (hA : IsMultigraph A) {v : V} (hv : 0 < rowDeg A v) (r : ℕ) :
    ∀ u ∈ (simpleWalkDist A v r).support, 0 < rowDeg A u := by
  induction r with
  | zero =>
    intro u hu
    rw [simpleWalkDist_zero, PMF.support_pure, Set.mem_singleton_iff] at hu
    rwa [hu]
  | succ r ih =>
    intro u hu
    rw [simpleWalkDist_succ, PMF.mem_support_bind_iff] at hu
    obtain ⟨w, hw, hwu⟩ := hu
    have hAwu : 0 < A w u := (mem_support_simpleWalkStep_iff (ih w hw) u).mp hwu
    have hAuw : 0 < A u w := by rwa [hA.1 u w]
    exact lt_of_lt_of_le hAuw
      (Finset.single_le_sum (f := fun j ↦ A u j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w))

private theorem simWalkPrefix_depends {n M m : ℕ} (s : List (Fin n × Fin n)) (v : Fin n) (ℓ : ℕ)
    (sc₁ sc₂ : Fin m → ResCoin M) (r : ℕ) (hr : r ≤ m)
    (hpre : ∀ j : Fin m, j.val < r → sc₁ j = sc₂ j) :
    simWalkPrefix s v ℓ sc₁ r hr = simWalkPrefix s v ℓ sc₂ r hr := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [simWalkPrefix]
    have h1 := ih (by omega) fun j hj ↦ hpre j (by omega)
    have h2 : sc₁ ⟨r, by omega⟩ = sc₂ ⟨r, by omega⟩ := hpre ⟨r, by omega⟩ (by dsimp; omega)
    rw [h1, h2]

private theorem simWalkPrefix_dist {n M m : ℕ} {A : Fin n → Fin n → ℕ}
    {s : List (Fin n × Fin n)} (hs : IsEdgeStreamOf A s) (hsM : s.length ≤ M)
    {v : Fin n} (hv : 0 < rowDeg A v) (ℓ : ℕ) (r : ℕ) (hr : r ≤ m) :
    (iid (resCoinPMF M) m).map (fun sc ↦ simWalkPrefix s v ℓ sc r hr) =
      simpleWalkDist A v (min r ℓ) := by
  induction r with
  | zero =>
    simp only [simWalkPrefix, Nat.zero_min, simpleWalkDist_zero]
    exact PMF.map_const _ _
  | succ r ih =>
    by_cases hrl : r < ℓ
    · have hmin : min (r + 1) ℓ = min r ℓ + 1 := by omega
      rw [hmin, simpleWalkDist_succ, ← ih (by omega)]
      let j₀ : Fin m := ⟨r, by omega⟩
      let Rest := { j : Fin m // j ≠ j₀ } → ResCoin M
      let e : (Fin m → ResCoin M) ≃ ResCoin M × Rest :=
        { toFun := fun sc ↦ (sc j₀, fun j ↦ sc j.val)
          invFun := fun p j ↦ if h : j = j₀ then p.1 else p.2 ⟨j, h⟩
          left_inv := fun sc ↦ by
            funext j; by_cases h : j = j₀
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨c, rest⟩ ↦ by
            apply Prod.ext
            · simp
            · funext ⟨j, hj⟩; simp [hj] }
      have hiid_split : iid (resCoinPMF M) m =
          (iid (resCoinPMF M) m).bind fun sc₁ ↦
          (resCoinPMF M).map fun c ↦ e.symm (c, fun j ↦ sc₁ j.val) := by
        refine pmf_ofReal_eq_stream fun sc ↦ ?_
        rw [pmf_bind_apply_toReal_stream]
        have hterm : ∀ sc₁ : Fin m → ResCoin M,
            (((resCoinPMF M).map fun c ↦ e.symm (c, fun j ↦ sc₁ j.val)) sc).toReal =
            if (∀ j : Fin m, j ≠ j₀ → sc₁ j = sc j) then (resCoinPMF M (sc j₀)).toReal else 0 := by
          intro sc₁
          rw [pmf_map_apply_toReal_stream]
          by_cases hmatch : ∀ j : Fin m, j ≠ j₀ → sc₁ j = sc j
          · rw [ite_eq_left hmatch, sum_eq_single (sc j₀)]
            · have heq : sc = e.symm (sc j₀, fun j ↦ sc₁ j.val) := by
                funext j
                by_cases hj : j = j₀
                · subst hj; simp [e]
                · simp [e, hj, hmatch j hj]
              rw [ite_eq_left heq]
            · intro c _ hc
              have hne : sc ≠ e.symm (c, fun j ↦ sc₁ j.val) := fun h ↦ by
                have := congrFun h j₀
                simp [e] at this
                exact hc this.symm
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [ite_eq_right hmatch]
            refine sum_eq_zero fun c _ ↦ ?_
            have hne : sc ≠ e.symm (c, fun j ↦ sc₁ j.val) := fun h ↦ by
              apply hmatch
              intro j hj
              have := congrFun h j
              simp [e, hj] at this
              exact this.symm
            simp [hne]
        simp_rw [hterm]
        have hsum_eq : ∑ sc₁ : Fin m → ResCoin M,
            (iid (resCoinPMF M) m sc₁).toReal *
              (if ∀ j : Fin m, j ≠ j₀ → sc₁ j = sc j then (resCoinPMF M (sc j₀)).toReal else 0) =
            (resCoinPMF M (sc j₀)).toReal *
              ∑ c : ResCoin M, (iid (resCoinPMF M) m (e.symm (c, fun j ↦ sc j.val))).toReal := by
          simp_rw [mul_ite, mul_zero]
          rw [← sum_filter, mul_sum]
          refine Finset.sum_bij (fun sc₁ _ ↦ sc₁ j₀) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb h
            simp only [mem_filter, Finset.mem_univ, true_and] at ha hb
            funext j
            by_cases hj : j = j₀
            · subst hj; exact h
            · exact (ha j hj).trans (hb j hj).symm
          · intro c _
            refine ⟨e.symm (c, fun j ↦ sc j.val), ?_, by simp [e]⟩
            simp only [mem_filter, Finset.mem_univ, true_and]
            intro j hj; simp [e, hj]
          · intro sc₁ hsc₁
            simp only [mem_filter, Finset.mem_univ, true_and] at hsc₁
            have heq : e.symm (sc₁ j₀, fun j ↦ sc j.val) = sc₁ := by
              funext j
              by_cases hj : j = j₀
              · subst hj; simp [e]
              · simp [e, hj, hsc₁ j hj]
            rw [heq, mul_comm]
        rw [hsum_eq]
        have hprod_split : ∀ c : ResCoin M,
            (iid (resCoinPMF M) m (e.symm (c, fun j ↦ sc j.val))).toReal =
            (resCoinPMF M c).toReal *
              ∏ j ∈ (Finset.univ : Finset (Fin m)).erase j₀, (resCoinPMF M (sc j)).toReal := by
          intro c
          rw [iid_apply, ENNReal.toReal_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
          congr 1
          · simp [e]
          · refine prod_congr rfl fun j hj ↦ ?_
            simp [e, ne_of_mem_erase hj]
        simp_rw [hprod_split, ← sum_mul]
        have hsum1 : ∑ c : ResCoin M, (resCoinPMF M c).toReal = 1 := by
          have h := (resCoinPMF M).tsum_coe
          rw [tsum_fintype] at h
          have h1 := congrArg ENNReal.toReal h
          rwa [ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), ENNReal.toReal_one] at h1
        rw [hsum1, one_mul, iid_apply, ENNReal.toReal_prod,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
      conv_lhs => rw [hiid_split, PMF.map_bind]
      have hinner : ∀ sc₁ : Fin m → ResCoin M,
          ((resCoinPMF M).map fun c ↦ e.symm (c, fun j ↦ sc₁ j.val)).map
            (fun sc ↦ simWalkPrefix s v ℓ sc (r + 1) hr) =
          (resCoinPMF M).map (simWalkStep s (simWalkPrefix s v ℓ sc₁ r (by omega))) := by
        intro sc₁
        rw [PMF.map_comp]
        congr 1; funext c
        simp only [Function.comp_apply, simWalkPrefix, hrl, ↓reduceIte]
        have hprev_same : simWalkPrefix s v ℓ (e.symm (c, fun j ↦ sc₁ j.val)) r (by omega) =
            simWalkPrefix s v ℓ sc₁ r (by omega) := by
          refine simWalkPrefix_depends s v ℓ _ _ r (by omega) fun j hj ↦ ?_
          have hne : j ≠ j₀ := fun h ↦ by subst h; simp [j₀] at hj
          simp [e, hne]
        have hc_eq : e.symm (c, fun j ↦ sc₁ j.val) ⟨r, by omega⟩ = c := by
          change e.symm (c, fun j ↦ sc₁ j.val) j₀ = c
          simp [e]
        rw [hprev_same, hc_eq]
      simp_rw [hinner]
      have hbm : ((iid (resCoinPMF M) m).map fun sc₁ ↦ simWalkPrefix s v ℓ sc₁ r (by omega)).bind
          (fun w ↦ (resCoinPMF M).map (simWalkStep s w)) =
          (iid (resCoinPMF M) m).bind fun sc₁ ↦
            (resCoinPMF M).map (simWalkStep s (simWalkPrefix s v ℓ sc₁ r (by omega))) :=
        PMF.bind_map _ _ _
      rw [← hbm, ih (by omega)]
      refine pmf_ofReal_eq_stream fun u ↦ ?_
      rw [pmf_bind_apply_toReal_stream, pmf_bind_apply_toReal_stream]
      refine sum_congr rfl fun w _ ↦ ?_
      by_cases hw : w ∈ (simpleWalkDist A v (min r ℓ)).support
      · have hw_deg := simpleWalkDist_support_nonisolated hs.isMultigraph hv (min r ℓ) w hw
        rw [simWalkStep_dist hs hsM hw_deg]
      · rw [PMF.mem_support_iff, not_not] at hw
        simp [hw]
    · have hmin : min (r + 1) ℓ = min r ℓ := by omega
      rw [hmin, ← ih (by omega)]
      congr 1; funext sc
      simp [simWalkPrefix, hrl]

private theorem iid_bind_zip {α β γ : Type*} [Finite α] [Finite β]
    (p : PMF α) (q : PMF β) (g : α → β → γ) (N : ℕ) :
    ((iid p N).bind fun x ↦ (iid q N).map fun y a ↦ g (x a) (y a)) =
      iid (p.bind fun u ↦ q.map fun v ↦ g u v) N := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  refine pmf_ofReal_eq_stream fun z ↦ ?_
  rw [pmf_bind_apply_toReal_stream, iid_apply, ENNReal.toReal_prod]
  have hinner : ∀ x : Fin N → α,
      (((iid q N).map fun y a ↦ g (x a) (y a)) z).toReal =
      ∏ a : Fin N, ((q.map fun v ↦ g (x a) v) (z a)).toReal := by
    intro x
    rw [pmf_map_apply_toReal_stream]
    have hpt : ∀ y : Fin N → β,
        (if z = fun a ↦ g (x a) (y a) then (iid q N y).toReal else 0) =
        ∏ a : Fin N, if z a = g (x a) (y a) then (q (y a)).toReal else 0 := by
      intro y
      by_cases hy : z = fun a ↦ g (x a) (y a)
      · rw [ite_eq_left hy, iid_apply, ENNReal.toReal_prod]
        exact prod_congr rfl fun a _ ↦ (ite_eq_left (congrFun hy a)).symm
      · rw [ite_eq_right hy]
        have hex : ∃ a : Fin N, z a ≠ g (x a) (y a) := by
          by_contra hall; push Not at hall; exact hy (funext hall)
        obtain ⟨a, ha⟩ := hex
        exact (prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)).symm
    simp_rw [hpt]
    rw [← Fintype.prod_sum (fun (a : Fin N) (v : β) ↦
      if z a = g (x a) v then (q v).toReal else 0)]
    exact prod_congr rfl fun a _ ↦ (pmf_map_apply_toReal_stream q (g (x a)) (z a)).symm
  simp_rw [hinner, iid_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (a : Fin N) (u : α) ↦
    (p u).toReal * ((q.map fun v ↦ g u v) (z a)).toReal)]
  exact prod_congr rfl fun a _ ↦ (pmf_bind_apply_toReal_stream p (fun u ↦ q.map fun v ↦ g u v)
    (z a)).symm

/-- **Exact simulation theorem**: on any adversarially ordered edge stream `s` of a multigraph `A`
with `1 ≤ |s| ≤ M`, the output distribution of `bipTestStreaming n hn M t ε'` after `4t + 1`
passes equals `bipTest A hE (4t) ε'`. -/
theorem bipTestStreaming_run_eq {n : ℕ} (hn : 0 < n) {M t : ℕ} {ε' : ℝ}
    {A : Fin n → Fin n → ℕ} {s : List (Fin n × Fin n)}
    (hs : IsEdgeStreamOf A s) (hs1 : 1 ≤ s.length) (hsM : s.length ≤ M)
    (hE : 0 < totalDoubledWeight A) :
    (bipTestStreaming n hn M t ε').map (fun alg ↦ alg.run (4 * t + 1) s) =
      bipTest A hE (4 * t) ε' := by
  classical
  set m := 4 * t
  set L := bipTestNumStarts ε'
  set k := bipTestNumWalks n ε'
  change (bipTestStreamingAux n hn M m L k).map (fun alg ↦ alg.run (m + 1) s) = bipTest A hE m ε'
  unfold bipTestStreamingAux
  rw [PMF.map_bind]
  simp_rw [PMF.map_bind, PMF.map_comp]
  have hrun_eq : ∀ (startCoins : Fin L → ResCoin M × Bool)
      (lengths : Fin L → Fin k → Fin (m + 1)) (stepCoins : Fin L → Fin k → Fin m → ResCoin M),
      (bipTestStreamDet n hn M m L k startCoins lengths stepCoins).run (m + 1) s =
      decide (∀ a : Fin L,
        noParityClashBool (fun i ↦
          (simWalkPrefix s (simStartVertex hn (startCoins a) s)
            (lengths a i).val (stepCoins a i) m le_rfl, lengths a i)) = true) := by
    intro startCoins lengths stepCoins
    rw [MultiPass.run,
      bipTestStreamDet_passes_succ hn M m L k startCoins lengths stepCoins s m le_rfl]
    simp only [bipTestStreamDet]
  simp_rw [Function.comp_def, hrun_eq]
  have houter : ∀ (startCoins : Fin L → ResCoin M × Bool)
      (lengths : Fin L → Fin k → Fin (m + 1)),
      (iid (iid (iid (resCoinPMF M) m) k) L).map (fun stepCoins ↦
        decide (∀ a : Fin L,
          noParityClashBool (fun i ↦
            (simWalkPrefix s (simStartVertex hn (startCoins a) s)
              (lengths a i).val (stepCoins a i) m le_rfl, lengths a i)) = true)) =
      ((iid (iid (iid (resCoinPMF M) m) k) L).map fun stepCoins a ↦
        noParityClashBool (fun i ↦
          (simWalkPrefix s (simStartVertex hn (startCoins a) s)
            (lengths a i).val (stepCoins a i) m le_rfl, lengths a i))).map
        fun res ↦ decide (∀ a : Fin L, res a = true) := by
    intro startCoins lengths
    rw [PMF.map_comp]; rfl
  simp_rw [houter, ← PMF.map_bind]
  have hpair_dist : ((iid (uniformOfFintype (ResCoin M × Bool)) L).bind fun startCoins ↦
      (iid (iid (binomPMF m) k) L).bind fun lengths ↦
        (iid (iid (iid (resCoinPMF M) m) k) L).map fun stepCoins a ↦
          noParityClashBool (fun i ↦
            (simWalkPrefix s (simStartVertex hn (startCoins a) s)
              (lengths a i).val (stepCoins a i) m le_rfl, lengths a i))) =
      iid (bipTestOneRound A hE m k) L := by
    let pairP := (iid (binomPMF m) k).bind fun ls ↦
      (iid (iid (resCoinPMF M) m) k).map fun scs ↦ (ls, scs)
    have hmerge_ls : ∀ f : (Fin L → Fin k → Fin (m + 1)) →
        (Fin L → Fin k → Fin m → ResCoin M) → Fin L → Bool,
        ((iid (iid (binomPMF m) k) L).bind fun lengths ↦
          (iid (iid (iid (resCoinPMF M) m) k) L).map fun stepCoins ↦ f lengths stepCoins) =
        (iid pairP L).map fun z ↦ f (fun a ↦ (z a).1) (fun a ↦ (z a).2) := by
      intro f
      have hzip := iid_bind_zip (iid (binomPMF m) k) (iid (iid (resCoinPMF M) m) k) Prod.mk L
      rw [← hzip, PMF.map_bind]
      simp_rw [PMF.map_comp]
      rfl
    simp_rw [hmerge_ls]
    rw [iid_bind_zip (uniformOfFintype (ResCoin M × Bool)) pairP
      (fun sc0 p ↦ noParityClashBool (fun i ↦
        (simWalkPrefix s (simStartVertex hn sc0 s) (p.1 i).val (p.2 i) m le_rfl, p.1 i))) L]
    congr 1
    have h1 : ((uniformOfFintype (ResCoin M × Bool)).bind fun sc0 ↦
        pairP.map fun p ↦ noParityClashBool (fun i ↦
          (simWalkPrefix s (simStartVertex hn sc0 s) (p.1 i).val (p.2 i) m le_rfl, p.1 i))) =
        ((uniformOfFintype (ResCoin M × Bool)).map fun sc0 ↦ simStartVertex hn sc0 s).bind
          fun v ↦ pairP.map fun p ↦ noParityClashBool (fun i ↦
            (simWalkPrefix s v (p.1 i).val (p.2 i) m le_rfl, p.1 i)) := by
      rw [PMF.bind_map]; rfl
    rw [h1, simStartVertex_dist hn hs hs1 hsM hE]
    refine pmf_ofReal_eq_stream fun b ↦ ?_
    rw [bipTestOneRound_eq_bind, pmf_bind_apply_toReal_stream, pmf_bind_apply_toReal_stream]
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ (stationaryDist A hE).support
    · have hv_deg : 0 < rowDeg A v := (mem_support_stationaryDist_iff hE v).mp hv
      refine congrArg (fun (x : PMF Bool) ↦ ((stationaryDist A hE) v).toReal * (x b).toReal) ?_
      have hpair_map : pairP.map (fun p i ↦
          (simWalkPrefix s v (p.1 i).val (p.2 i) m le_rfl, p.1 i)) =
          iid (lazyWalkWithLength A v m) k := by
        simp only [pairP, PMF.map_bind, PMF.map_comp, Function.comp_def]
        rw [iid_bind_zip (binomPMF m) (iid (resCoinPMF M) m)
          (fun ℓ sc ↦ (simWalkPrefix s v ℓ.val sc m le_rfl, ℓ)) k]
        congr 1
        rw [lazyWalkWithLength_eq_bind]
        refine congrArg (PMF.bind (binomPMF m)) (funext fun ℓ ↦ ?_)
        have hcomp : ((iid (resCoinPMF M) m).map fun sc ↦
            (simWalkPrefix s v ℓ.val sc m le_rfl, ℓ)) =
            ((iid (resCoinPMF M) m).map fun sc ↦
              simWalkPrefix s v ℓ.val sc m le_rfl).map fun u ↦ (u, ℓ) := by
          rw [PMF.map_comp]; rfl
        rw [hcomp, simWalkPrefix_dist hs hsM hv_deg ℓ.val m le_rfl,
          Nat.min_eq_right (Nat.le_of_lt_succ ℓ.isLt)]
      have hcomp2 : pairP.map (fun p ↦ noParityClashBool (fun i ↦
          (simWalkPrefix s v (p.1 i).val (p.2 i) m le_rfl, p.1 i))) =
          (pairP.map (fun p i ↦
            (simWalkPrefix s v (p.1 i).val (p.2 i) m le_rfl, p.1 i))).map
            noParityClashBool := by
        rw [PMF.map_comp]; rfl
      rw [hcomp2, hpair_map, bipTestIter_eq_map]
    · rw [PMF.mem_support_iff, not_not] at hv
      simp [hv]
  rw [hpair_dist, bipTest_eq_map]
  simp only [m, L, k, Fintype.card_fin]

/-- Space bound helper: any `MultiPass.Randomized` over `BipStreamState n M m L k` uses at most `b`
bits of memory whenever `(m + 2) * (n * n * (M + 1) * (m + 1)) ^ (L * k) ≤ 2 ^ b`. -/
theorem bipTestStreamingAux_spaceLE (n : ℕ) (hn : 0 < n) (M m L k p b : ℕ)
    (hcard : (m + 2) * (n * n * (M + 1) * (m + 1)) ^ (L * k) ≤ 2 ^ b) :
    (bipTestStreamingAux n hn M m L k).SpaceLE p M b := by
  intro alg _
  let : Fintype (BipStreamState n M m L k) :=
    Fintype.ofEquiv _ (bipStreamStateEquiv n M m L k).symm
  have htot : (Finset.univ : Finset (BipStreamState n M m L k)).card ≤ 2 ^ b := by
    rw [card_univ]
    simpa only [card_bipStreamState] using hcard
  exact Algorithm.exists_injOn_of_subset_finset (T := Finset.univ)
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) htot

/-- **Theorem 1.6** (`thm:streaming`): for any `ε ∈ (0, 1)` and polynomial edge-count exponent
`c : ℕ`, there exist constants `C_p` (depending only on `ε`) and `C_s` (depending only on `ε, c`)
such that for every `n ≥ 2`, there is a randomized multi-pass streaming algorithm on `n`-vertex
multigraphs with at most `n ^ c` edges using `p ≤ C_p * ⌈log₂ n⌉₊` passes and at most
`b ≤ C_s * ⌈√n * log₂ n⌉₊` bits of memory (`SpaceLE p (n ^ c) b`) that solves
`\mathsf{MaxCut}[1, 1 - ε]` (and accepts every yes-instance with probability `1`). -/
theorem thm_streaming {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (c : ℕ) :
    ∃ (C_p C_s : ℕ), ∀ (n : ℕ), 2 ≤ n →
      ∃ (σ : Type) (μ : MultiPass.Randomized σ (Fin n × Fin n) Bool) (p b : ℕ),
        p ≤ C_p * ⌈Real.logb 2 n⌉₊ ∧
        b ≤ C_s * ⌈Real.sqrt n * Real.logb 2 n⌉₊ ∧
        μ.SpaceLE p (n ^ c) b ∧
        SolvesMaxCutGap μ p (n ^ c) 1 (1 - ε) ∧
        ∀ (A : Fin n → Fin n → ℕ) (es : List (Fin n × Fin n)),
          IsEdgeStreamOf A es → 1 ≤ es.length → es.length ≤ n ^ c →
          1 ≤ maxCutVal A → (μ.map (fun alg ↦ alg.run p es) true).toReal = 1 := by
  let ε₁ : ℝ := ε / 2
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁1 : ε₁ < 1 := by simp only [ε₁]; linarith
  let ε' : ℝ := ε₁ ^ 4 / 9
  have hε'0 : 0 < ε' := by positivity
  let C_p : ℕ := 4 * ⌈(200 : ℝ) * ε₁⁻¹ ^ 8⌉₊ + 5
  let L : ℕ := bipTestNumStarts ε'
  let C_k : ℕ := ⌈(1000 : ℝ) * ε'⁻¹⌉₊ + 1
  let C_s : ℕ := 2 * (C_p + 2) + 2 * (c + C_p + 5) * L * C_k
  refine ⟨C_p, C_s, fun n hn ↦ ?_⟩
  have hn0 : 0 < n := by omega
  let t : ℕ := ⌈(200 : ℝ) * ε₁⁻¹ ^ 8 * Real.logb 2 n⌉₊
  let m : ℕ := 4 * t
  let k : ℕ := bipTestNumWalks n ε'
  let p : ℕ := m + 1
  let b : ℕ := C_s * ⌈Real.sqrt n * Real.logb 2 n⌉₊
  let μ := bipTestStreaming n hn0 (n ^ c) t ε'
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 n := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn2
  have hsqn_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  set lg : ℕ := ⌈Real.logb 2 n⌉₊
  have hlg_ge1 : 1 ≤ lg := by
    have h : (1 : ℝ) ≤ (lg : ℝ) := hlog_ge1.trans (Nat.le_ceil _)
    exact_mod_cast h
  have hlg_le_2log : (lg : ℝ) ≤ 2 * Real.logb 2 n := by
    have hlt := Nat.ceil_lt_add_one (a := Real.logb 2 n) (by linarith)
    linarith
  have ht_le : t ≤ (⌈(200 : ℝ) * ε₁⁻¹ ^ 8⌉₊ + 1) * lg := by
    have h1 : (t : ℝ) < (200 : ℝ) * ε₁⁻¹ ^ 8 * Real.logb 2 n + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (200 : ℝ) * ε₁⁻¹ ^ 8 ≤ (⌈(200 : ℝ) * ε₁⁻¹ ^ 8⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : Real.logb 2 n ≤ (lg : ℝ) := Nat.le_ceil _
    have hreal : (t : ℝ) ≤ ((⌈(200 : ℝ) * ε₁⁻¹ ^ 8⌉₊ + 1 : ℕ) : ℝ) * (lg : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast hreal
  have hp_le : p ≤ C_p * lg := by
    change 4 * t + 1 ≤ (4 * ⌈(200 : ℝ) * ε₁⁻¹ ^ 8⌉₊ + 5) * lg
    nlinarith
  have hk_le : (k : ℝ) ≤ (C_k : ℝ) * Real.sqrt n := by
    have h1 : (k : ℝ) < (1000 : ℝ) * ε'⁻¹ * Real.sqrt n + 1 := by
      simp only [k, bipTestNumWalks_eq]
      exact Nat.ceil_lt_add_one (by positivity)
    have h2 : (1000 : ℝ) * ε'⁻¹ ≤ (⌈(1000 : ℝ) * ε'⁻¹⌉₊ : ℝ) := Nat.le_ceil _
    have hCk : (C_k : ℝ) = (⌈(1000 : ℝ) * ε'⁻¹⌉₊ : ℝ) + 1 := by simp [C_k]
    rw [hCk]
    nlinarith
  have hn_le_pow : n ≤ 2 ^ lg := by
    have hlog : Real.logb 2 n ≤ (lg : ℝ) := Nat.le_ceil _
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ (lg : ℝ) := by
      rw [← Real.rpow_logb (b := 2) (x := (n : ℝ)) (by norm_num) (by norm_num)
        (by exact_mod_cast hn0)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
    rw [Real.rpow_natCast] at hpow
    exact_mod_cast hpow
  have hm2_le : m + 2 ≤ 2 ^ ((C_p + 2) * lg) := by
    have h1 : m + 2 ≤ (C_p + 1) * lg := by
      have : m + 2 = p + 1 := rfl
      nlinarith
    have h2 : C_p + 1 ≤ 2 ^ (C_p + 1) := (Nat.lt_two_pow_self).le
    have h3 : lg ≤ 2 ^ lg := (Nat.lt_two_pow_self).le
    calc m + 2 ≤ (C_p + 1) * lg := h1
      _ ≤ 2 ^ (C_p + 1) * 2 ^ lg := Nat.mul_le_mul h2 h3
      _ = 2 ^ (C_p + 1 + lg) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ ((C_p + 2) * lg) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hnc_le : n ^ c + 1 ≤ 2 ^ ((c + 1) * lg) := by
    have h1 : n ^ c ≤ (2 ^ lg) ^ c := Nat.pow_le_pow_left hn_le_pow c
    rw [← pow_mul] at h1
    have h2 : 1 ≤ 2 ^ (lg * c) := Nat.one_le_two_pow
    calc n ^ c + 1 ≤ 2 ^ (lg * c) + 2 ^ (lg * c) := Nat.add_le_add h1 h2
      _ = 2 ^ (lg * c + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ ((c + 1) * lg) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hbase_le : n * n * (n ^ c + 1) * (m + 1) ≤ 2 ^ ((c + C_p + 5) * lg) := by
    have hm1 : m + 1 ≤ 2 ^ ((C_p + 2) * lg) := le_trans (by omega) hm2_le
    calc n * n * (n ^ c + 1) * (m + 1)
        ≤ 2 ^ lg * 2 ^ lg * 2 ^ ((c + 1) * lg) * 2 ^ ((C_p + 2) * lg) := by
          gcongr
      _ = 2 ^ (lg + lg + (c + 1) * lg + (C_p + 2) * lg) := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ = 2 ^ ((c + C_p + 5) * lg) := by congr 1; ring
  have hexp_le : (C_p + 2) * lg + (c + C_p + 5) * lg * (L * k) ≤ b := by
    have hlg_le_ceil : (lg : ℝ) ≤ 2 * (⌈Real.sqrt n * Real.logb 2 n⌉₊ : ℝ) := by
      have h1 : Real.logb 2 n ≤ Real.sqrt n * Real.logb 2 n := by nlinarith
      have h2 : Real.sqrt n * Real.logb 2 n ≤ (⌈Real.sqrt n * Real.logb 2 n⌉₊ : ℝ) :=
        Nat.le_ceil _
      linarith
    have hklg_le : (k : ℝ) * (lg : ℝ) ≤
        2 * (C_k : ℝ) * (⌈Real.sqrt n * Real.logb 2 n⌉₊ : ℝ) := by
      have h1 : (k : ℝ) * (lg : ℝ) ≤ ((C_k : ℝ) * Real.sqrt n) * (2 * Real.logb 2 n) :=
        mul_le_mul hk_le hlg_le_2log (by positivity) (by positivity)
      have h2 : Real.sqrt n * Real.logb 2 n ≤ (⌈Real.sqrt n * Real.logb 2 n⌉₊ : ℝ) :=
        Nat.le_ceil _
      have hCk_nn : (0 : ℝ) ≤ (C_k : ℝ) := by positivity
      nlinarith
    have hreal : (((C_p + 2) * lg + (c + C_p + 5) * lg * (L * k) : ℕ) : ℝ) ≤ (b : ℝ) := by
      push_cast [b, C_s]
      have hcoef1 : (0 : ℝ) ≤ (C_p + 2 : ℝ) := by positivity
      have hcoef2 : (0 : ℝ) ≤ (c + C_p + 5 : ℝ) * (L : ℝ) := by positivity
      nlinarith
    exact_mod_cast hreal
  have hcard_le : (m + 2) * (n * n * (n ^ c + 1) * (m + 1)) ^ (L * k) ≤ 2 ^ b := by
    calc (m + 2) * (n * n * (n ^ c + 1) * (m + 1)) ^ (L * k)
        ≤ 2 ^ ((C_p + 2) * lg) * (2 ^ ((c + C_p + 5) * lg)) ^ (L * k) := by gcongr
      _ = 2 ^ ((C_p + 2) * lg + (c + C_p + 5) * lg * (L * k)) := by
          rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hexp_le
  have hcorrect : ∀ (A : Fin n → Fin n → ℕ) (es : List (Fin n × Fin n)),
      IsEdgeStreamOf A es → 1 ≤ es.length → es.length ≤ n ^ c →
      (1 ≤ maxCutVal A → (μ.map (fun alg ↦ alg.run p es) true).toReal = 1) ∧
      (maxCutVal A ≤ 1 - ε → (2 / 3 : ℝ) ≤ (μ.map (fun alg ↦ alg.run p es) false).toReal) := by
    intro A es hs hes1 hesM
    have hE : 0 < totalDoubledWeight A := by rw [hs.totalDoubledWeight_eq]; omega
    have hsim := bipTestStreaming_run_eq (t := t) (ε' := ε') hn0 hs hes1 hesM hE
    constructor
    · intro hmc
      have hmc_eq : maxCutVal A = 1 := le_antisymm (maxCutVal_le_one A) hmc
      have hbip : IsBipartiteMultigraph A :=
        (maxCutVal_eq_one_iff_isBipartite hE).mp hmc_eq
      rw [hsim]
      exact bipTest_accept_of_bipartite hs.isMultigraph hE hbip (4 * t) ε'
    · intro hmc
      rw [hsim]
      by_contra hlt
      push Not at hlt
      have hmain := thm_main hs.isMultigraph hE (by simpa using hn) hε₁0 hε₁1
      rw [Fintype.card_fin] at hmain
      have hgt : 1 - ε₁ ≤ maxCutVal A := hmain hlt.le
      simp only [ε₁] at hgt
      linarith
  refine ⟨BipStreamState n (n ^ c) m L k, μ, p, b, hp_le, le_rfl,
    bipTestStreamingAux_spaceLE n hn0 (n ^ c) m L k p b hcard_le, ?_, ?_⟩
  · intro A es hs hes1 hesM
    exact ⟨fun h ↦ by linarith [(hcorrect A es hs hes1 hesM).1 h],
      (hcorrect A es hs hes1 hesM).2⟩
  · intro A es hs hes1 hesM h
    exact (hcorrect A es hs hes1 hesM).1 h

end StreamingAlgorithm

end Papers.arxiv_2606_13583

