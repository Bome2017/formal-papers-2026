module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar, Abhiruk Lahiri, C. Seshadhri,
   "Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs",
   arXiv:2605.23509, https://arxiv.org/abs/2605.23509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2605_23509.Defs
public import Papers.arxiv_2605_23509.LimitedIndependence
public import Papers.arxiv_2605_23509.TruncatedDiffusion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Partitioning Algorithm (`globpart`), `findr`, and Source Counterexamples

This module defines the deterministic mechanics of the global partitioning procedure `globpart` and
threshold selector `findr` from Section 3 of Kumar, Lahiri, and Seshadhri (`arXiv:2605.23509`):

- `IsViable`: Definition `def:viable` (`main.tex:996-998`).
- `findrPhase`: phase-level threshold selection (`main.tex:980-1005`).
- `globpartFree`, `globpartK`, `globpartCluster`, `globpartPart`: full multi-phase global
  partitioning procedure (`main.tex:967-972`, Remark `rem:remainingtasks`).
- Partition consistency (`globpartPart_mem_self`, `globpartPart_consistent`,
  `globpartPart_connected`, `globpartPart_card_le`) and deterministic earliest-removal crossing
  edge bound (`crossingEdgeCount_globpartPart_le`).
- Source counterexamples (`prop_bwise_basic_empty_graph_counterexample` for `prop:bwise:basic`
  at `main.tex:1169-1171`, and `globpart_literal_singleton_counterexample` for literal
  `clusterLiteral` at `main.tex:83, 1227-1236`).
-/

namespace Papers.arxiv_2605_23509

open Finset SimpleGraph

public section

/-! ### 1. Viability (`def:viable`) and `findrPhase` -/

/-- **Definition `def:viable` (`main.tex:996-998`)**: a vertex `v` is `(F, k)`-viable (with
parameters `c_t, c_f, ℓ`) if at least `c_t * ℓ` timesteps `t : Fin ℓ` satisfy
`|cluster(v, t + 1, k) ∩ F| ≥ c_f * k`. -/
@[expose] noncomputable def IsViable {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f : ℝ) (ℓ : ℕ)
    (F : Finset (Fin n)) (k : ℕ) (v : Fin n) : Prop :=
  c_t * (ℓ : ℝ) ≤
    (#((univ : Finset (Fin ℓ)).filter fun t =>
      c_f * (k : ℝ) ≤ (#(cluster G d ρ φ L v (t.1 + 1) k ∩ F) : ℝ)) : ℝ)

/-- Number of sampled vertices in `samples : Fin mSamp → Fin n` that are `(F, k)`-viable. -/
noncomputable def viableSampleCount {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f : ℝ) (ℓ mSamp : ℕ)
    (F : Finset (Fin n)) (k : ℕ) (samples : Fin mSamp → Fin n) : ℕ := by
  classical
  exact #((univ : Finset (Fin mSamp)).filter fun j =>
    IsViable G d ρ φ L c_t c_f ℓ F k (samples j))

/-- Phase threshold selector `findrPhase`: given the current free set `F` and `mSamp` sampled
vertices, returns the smallest power-of-two scale `2 ^ q` (`q : Fin Lk`) for which at least
`(c_v / 2) * mSamp` samples are `(F, 2 ^ q)`-viable, or `0` if none passes. -/
noncomputable def findrPhase {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk mSamp : ℕ)
    (F : Finset (Fin n)) (samples : Fin mSamp → Fin n) : ℕ := by
  classical
  let goodQ : Finset (Fin Lk) := (univ : Finset (Fin Lk)).filter fun q =>
    (c_v / 2) * (mSamp : ℝ) ≤
      (viableSampleCount G d ρ φ L c_t c_f ℓ mSamp F (2 ^ q.1) samples : ℝ)
  exact if hne : goodQ.Nonempty then 2 ^ (goodQ.min' hne).1 else 0

theorem findrPhase_eq_zero_or_pow {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk mSamp : ℕ)
    (F : Finset (Fin n)) (samples : Fin mSamp → Fin n) :
    findrPhase G d ρ φ L c_t c_f c_v ℓ Lk mSamp F samples = 0 ∨
    ∃ q : Fin Lk,
      findrPhase G d ρ φ L c_t c_f c_v ℓ Lk mSamp F samples = 2 ^ q.1 ∧
      (c_v / 2) * (mSamp : ℝ) ≤
        (viableSampleCount G d ρ φ L c_t c_f ℓ mSamp F (2 ^ q.1) samples : ℝ) := by
  classical
  unfold findrPhase
  set goodQ : Finset (Fin Lk) := (univ : Finset (Fin Lk)).filter fun q =>
    (c_v / 2) * (mSamp : ℝ) ≤
      (viableSampleCount G d ρ φ L c_t c_f ℓ mSamp F (2 ^ q.1) samples : ℝ)
  by_cases hne : goodQ.Nonempty
  · right
    simp only [hne, ↓reduceDIte]
    refine ⟨goodQ.min' hne, rfl, (mem_filter.mp (Finset.min'_mem goodQ hne)).2⟩
  · left
    simp only [hne, ↓reduceDIte]

theorem findrPhase_pos_of_exists_good {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk mSamp : ℕ)
    (F : Finset (Fin n)) (samples : Fin mSamp → Fin n) (q : Fin Lk)
    (hq : (c_v / 2) * (mSamp : ℝ) ≤
      (viableSampleCount G d ρ φ L c_t c_f ℓ mSamp F (2 ^ q.1) samples : ℝ)) :
    1 ≤ findrPhase G d ρ φ L c_t c_f c_v ℓ Lk mSamp F samples := by
  classical
  unfold findrPhase
  set goodQ : Finset (Fin Lk) := (univ : Finset (Fin Lk)).filter fun q =>
    (c_v / 2) * (mSamp : ℝ) ≤
      (viableSampleCount G d ρ φ L c_t c_f ℓ mSamp F (2 ^ q.1) samples : ℝ)
  have hne : goodQ.Nonempty := ⟨q, mem_filter.mpr ⟨mem_univ q, hq⟩⟩
  simp only [hne, ↓reduceDIte]
  exact Nat.one_le_pow _ 2 (by omega)

theorem findrPhase_le_pow {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk mSamp : ℕ)
    (F : Finset (Fin n)) (samples : Fin mSamp → Fin n) :
    findrPhase G d ρ φ L c_t c_f c_v ℓ Lk mSamp F samples ≤ 2 ^ Lk := by
  rcases findrPhase_eq_zero_or_pow G d ρ φ L c_t c_f c_v ℓ Lk mSamp F samples with h0 | ⟨q, hq, _⟩
  · rw [h0]; exact Nat.zero_le _
  · rw [hq]; exact Nat.pow_le_pow_right (by omega) (le_of_lt q.2)

/-- Characterization of `viableSampleCount` against any explicit finset `S` of viable vertices. -/
theorem viableSampleCount_eq {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f : ℝ) (ℓ mSamp : ℕ)
    (F : Finset (Fin n)) (k : ℕ) (samples : Fin mSamp → Fin n)
    (S : Finset (Fin n)) (hS : ∀ v : Fin n, v ∈ S ↔ IsViable G d ρ φ L c_t c_f ℓ F k v) :
    viableSampleCount G d ρ φ L c_t c_f ℓ mSamp F k samples =
      #((univ : Finset (Fin mSamp)).filter fun j => samples j ∈ S) := by
  classical
  unfold viableSampleCount
  congr 1; ext j
  simp [hS]

/-- Characterization of `findrPhase` given an equivalent finset `goodQ` of passing scales. -/
theorem findrPhase_eq_of_goodQ {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk mSamp : ℕ)
    (F : Finset (Fin n)) (samples : Fin mSamp → Fin n) (goodQ : Finset (Fin Lk))
    (hQ : ∀ q : Fin Lk, q ∈ goodQ ↔
      (c_v / 2) * (mSamp : ℝ) ≤
        (viableSampleCount G d ρ φ L c_t c_f ℓ mSamp F (2 ^ q.1) samples : ℝ)) :
    findrPhase G d ρ φ L c_t c_f c_v ℓ Lk mSamp F samples =
      if hne : goodQ.Nonempty then 2 ^ (goodQ.min' hne).1 else 0 := by
  classical
  unfold findrPhase
  have heq : ((univ : Finset (Fin Lk)).filter fun q =>
      (c_v / 2) * (mSamp : ℝ) ≤
        (viableSampleCount G d ρ φ L c_t c_f ℓ mSamp F (2 ^ q.1) samples : ℝ)) = goodQ := by
    ext q; simp [hQ]
  rw [heq]

/-! ### 2. Multi-Phase Global Partitioning (`globpart`) -/

/-- Free set `F_h` at the start of phase `h` (`0 ≤ h ≤ hBar`) in `globpart`, computed recursively
using only the first `h` phases of `(H, T, S2)`. -/
noncomputable def globpartFree {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) : ℕ → Finset (Fin n)
  | 0 => univ
  | h + 1 =>
      if hh : h < hBar then
        let Fh := globpartFree G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 h
        let kh := findrPhase G d ρ φ L c_t c_f c_v ℓ Lk mSamp Fh (S2 ⟨h, hh⟩)
        Fh \ univ.biUnion fun v =>
          if H ⟨h, hh⟩ (L v) then
            cluster G d ρ φ L v ((T ⟨h, hh⟩ (L v)).1 + 1) kh
          else ∅
      else globpartFree G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 h

/-- Threshold `k_h` selected by `findrPhase` in phase `h : Fin hBar`. -/
noncomputable def globpartK {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (h : Fin hBar) : ℕ :=
  findrPhase G d ρ φ L c_t c_f c_v ℓ Lk mSamp
    (globpartFree G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 h.1) (S2 h)

/-- Cluster `C_{h, v}` generated by vertex `v` in phase `h` (`∅` if `H h (L v) = false` or
`cluster` fails). -/
noncomputable def globpartCluster {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (h : Fin hBar) (v : Fin n) : Finset (Fin n) :=
  if H h (L v) then
    cluster G d ρ φ L v ((T h (L v)).1 + 1)
      (globpartK G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 h)
  else ∅

theorem globpartFree_zero {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) :
    globpartFree G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 0 = univ := by
  rfl

/-- Unfolding identity for `globpartK`. -/
theorem globpartK_eq {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (h : Fin hBar) :
    globpartK G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 h =
      findrPhase G d ρ φ L c_t c_f c_v ℓ Lk mSamp
        (globpartFree G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 h.1) (S2 h) := by
  rfl

/-- Unfolding identity for `globpartCluster`. -/
theorem globpartCluster_eq {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (h : Fin hBar) (v : Fin n) :
    globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 h v =
      if H h (L v) then
        cluster G d ρ φ L v ((T h (L v)).1 + 1)
          (globpartK G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 h)
      else ∅ := by
  rfl

theorem globpartFree_succ {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (h : Fin hBar) :
    globpartFree G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 (h.1 + 1) =
      globpartFree G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 h.1 \
        univ.biUnion (globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 h) := by
  simp only [globpartFree, h.2, ↓reduceDIte]
  rfl

theorem globpartFree_anti {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    globpartFree G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 h₂ ⊆
      globpartFree G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 h₁ := by
  induction hle with
  | refl => exact Subset.rfl
  | @step m _ ih =>
      refine Subset.trans ?_ ih
      simp only [globpartFree]
      split_ifs
      · exact sdiff_subset
      · exact Subset.rfl

theorem mem_globpartFree_iff {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) :
    ∀ (m : ℕ), m ≤ hBar → ∀ u : Fin n,
      u ∈ globpartFree G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 m ↔
        ∀ (h : Fin hBar), h.1 < m → ∀ v : Fin n,
          u ∉ globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 h v
  | 0, _, u => by simp [globpartFree_zero]
  | m + 1, hm, u => by
      have hm_lt : m < hBar := by omega
      have hsucc := globpartFree_succ G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 ⟨m, hm_lt⟩
      rw [hsucc, mem_sdiff, mem_globpartFree_iff G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 m
        (by omega) u, mem_biUnion]
      constructor
      · rintro ⟨hprev, hnot⟩ h hlt v
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
        · exact hprev h hlt' v
        · intro hmem
          apply hnot
          refine ⟨v, mem_univ v, ?_⟩
          have hfin : h = ⟨m, hm_lt⟩ := Fin.ext heq
          exact hfin ▸ hmem
      · intro hall
        refine ⟨fun h hlt v => hall h (Nat.lt_succ_of_lt hlt) v, ?_⟩
        rintro ⟨v, _, hv⟩
        exact hall ⟨m, hm_lt⟩ (Nat.lt_succ_self m) v hv

/-- `globpartFree G ... m` depends only on the first `m` phases of `(H, T, S2)` (and `globpartK h`
depends only on `(H_{<h}, T_{<h}, S2_{≤h})`). -/
theorem globpartFree_congr_prefix {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    {H₁ H₂ : Fin hBar → Fin N → Bool} {T₁ T₂ : Fin hBar → Fin N → Fin ℓ}
    {S2₁ S2₂ : Fin hBar → Fin mSamp → Fin n} :
    ∀ (m : ℕ),
      (∀ h : Fin hBar, h.1 < m → H₁ h = H₂ h ∧ T₁ h = T₂ h ∧ S2₁ h = S2₂ h) →
      globpartFree G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H₁ T₁ S2₁ m =
        globpartFree G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H₂ T₂ S2₂ m
  | 0, _ => rfl
  | m + 1, hEq => by
      simp only [globpartFree]
      split_ifs with hm
      · have ih := globpartFree_congr_prefix G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp m
          (fun h hlt => hEq h (Nat.lt_succ_of_lt hlt))
        obtain ⟨hH, hT, hS⟩ := hEq ⟨m, hm⟩ (Nat.lt_succ_self m)
        rw [ih, hH, hT, hS]
      · exact globpartFree_congr_prefix G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp m
          (fun h hlt => hEq h (Nat.lt_succ_of_lt hlt))

/-! ### 3. Lexicographic Earliest-Captor Global Partition (`globpartPart`) -/

/-- Linear order index `h.1 * N + (L v).1` for `(h, v) : Fin hBar × Fin n`, using the vertex label
`L v : Fin N` so local `General-Label-Model` query trees compare captors purely from labels. -/
@[expose] def phasePairKey {n N hBar : ℕ} (L : Fin n ↪ Fin N) (p : Fin hBar × Fin n) : ℕ :=
  p.1.1 * N + (L p.2).1

theorem phasePairKey_injective {n N hBar : ℕ} (L : Fin n ↪ Fin N) :
    Function.Injective (phasePairKey (hBar := hBar) L) := by
  rintro ⟨h₁, v₁⟩ ⟨h₂, v₂⟩ heq
  unfold phasePairKey at heq
  dsimp only at heq
  have hv₁ := (L v₁).2
  have hv₂ := (L v₂).2
  have hh : h₁.1 = h₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (h₁.1 + 1) * N ≤ h₂.1 * N := Nat.mul_le_mul_right N hlt
      rw [add_mul, one_mul] at this; omega
    · have : (h₂.1 + 1) * N ≤ h₁.1 * N := Nat.mul_le_mul_right N hgt
      rw [add_mul, one_mul] at this; omega
  have hvL : L v₁ = L v₂ := Fin.ext (by rw [hh] at heq; omega)
  exact Prod.ext (Fin.ext hh) (L.injective hvL)

/-- Set of `(h, v)` label-ordered keys capturing vertex `u` in `globpart`. -/
noncomputable def globpartCaptorKeys {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (u : Fin n) : Finset ℕ := by
  classical
  exact (((univ : Finset (Fin hBar)) ×ˢ (univ : Finset (Fin n))).filter fun p =>
    u ∈ globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2).image
      (phasePairKey L)

theorem mem_globpartCaptorKeys_iff {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (u : Fin n) (k : ℕ) :
    k ∈ globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u ↔
      ∃ p : Fin hBar × Fin n,
        u ∈ globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2 ∧
        phasePairKey L p = k := by
  classical
  unfold globpartCaptorKeys
  simp [mem_image, mem_filter]

/-- Vertices remaining free strictly before step key `k` in `globpart`. -/
noncomputable def globpartFreeBeforeKey {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (k : ℕ) : Finset (Fin n) := by
  classical
  exact univ.filter fun w => ∀ p : Fin hBar × Fin n, phasePairKey L p < k →
    w ∉ globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2

theorem mem_globpartFreeBeforeKey_iff {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (k : ℕ) (w : Fin n) :
    w ∈ globpartFreeBeforeKey G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 k ↔
      ∀ p : Fin hBar × Fin n, phasePairKey L p < k →
        w ∉ globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2 := by
  classical
  unfold globpartFreeBeforeKey
  simp [mem_filter]

theorem globpartFree_eq_globpartFreeBeforeKey {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) {m : ℕ} (hm : m ≤ hBar) :
    globpartFree G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 m =
      globpartFreeBeforeKey G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 (m * N) := by
  classical
  ext u
  rw [mem_globpartFree_iff G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 m hm u]
  unfold globpartFreeBeforeKey
  simp only [mem_filter, mem_univ, true_and, Prod.forall]
  constructor
  · intro hfree h v hlt
    have hh : h.1 < m := by
      unfold phasePairKey at hlt; dsimp only at hlt
      by_contra hge
      have h1 : m * N ≤ h.1 * N := Nat.mul_le_mul_right N (by omega)
      omega
    exact hfree h hh v
  · intro hfree h hlt v
    apply hfree h v
    unfold phasePairKey; dsimp only
    have h1 : (h.1 + 1) * N ≤ m * N := Nat.mul_le_mul_right N hlt
    rw [add_mul, one_mul] at h1
    have hv := (L v).2
    omega

/-- The unique earliest captor pair `(h*, v*)` for `u` when `globpartCaptorKeys ... u` is
nonempty. -/
noncomputable def globpartCaptor {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (u : Fin n)
    (hne : (globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u).Nonempty) :
    Fin hBar × Fin n :=
  ((mem_globpartCaptorKeys_iff G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u _).mp
    (Finset.min'_mem _ hne)).choose

theorem globpartCaptor_spec {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (u : Fin n)
    (hne : (globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u).Nonempty) :
    let p := globpartCaptor G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u hne
    u ∈ globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2 ∧
      phasePairKey L p =
        (globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u).min' hne :=
  ((mem_globpartCaptorKeys_iff G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u _).mp
    (Finset.min'_mem _ hne)).choose_spec

/-- The connected part assigned to `u : Fin n` by `globpart` (`main.tex:967-972`, Remark
`rem:remainingtasks`): if `u` is never captured in phases `0..hBar-1`, returns `{u}`; otherwise
takes the lexicographically first capturing `(h*, v*)` (ordered by `(h*, L v*)`) and returns the
connected component of `u` in `G.induce (C_{h*,v*} ∩ F_{before (h*,v*)})`. -/
noncomputable def globpartPart {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (u : Fin n) : Finset (Fin n) := by
  classical
  let keys := globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u
  exact if hne : keys.Nonempty then
    let k := keys.min' hne
    let p := globpartCaptor G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u hne
    let A := globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2 ∩
      globpartFreeBeforeKey G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 k
    if hu : u ∈ A then
      univ.filter fun w => ∃ hw : w ∈ A, (G.induce (A : Set (Fin n))).Reachable ⟨w, hw⟩ ⟨u, hu⟩
    else {u}
  else {u}

private theorem mem_active_of_min_key {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (u : Fin n)
    (hne : (globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u).Nonempty) :
    let keys := globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u
    let k := keys.min' hne
    let p := globpartCaptor G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u hne
    u ∈ globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2 ∩
      globpartFreeBeforeKey G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 k := by
  classical
  intro keys k p
  have hspec := globpartCaptor_spec G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u hne
  rw [mem_inter]
  refine ⟨hspec.1, ?_⟩
  unfold globpartFreeBeforeKey
  rw [mem_filter]
  refine ⟨mem_univ u, fun q hq hmem => ?_⟩
  have hqk : phasePairKey L q ∈ keys :=
    (mem_globpartCaptorKeys_iff G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u _).mpr ⟨q, hmem, rfl⟩
  have hle := Finset.min'_le keys _ hqk
  omega

theorem globpartPart_eq_singleton_of_empty {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (u : Fin n)
    (hempty : globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u = ∅) :
    globpartPart G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u = {u} := by
  classical
  unfold globpartPart
  have hnot : ¬ (globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u).Nonempty := by
    rw [hempty]; exact Finset.not_nonempty_empty
  simp [hnot]

theorem globpartPart_eq_filter_of_min {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (u : Fin n)
    (hne : (globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u).Nonempty)
    (p : Fin hBar × Fin n)
    (hp : phasePairKey L p =
      (globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u).min' hne) :
    let k := phasePairKey L p
    let A := globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2 ∩
      globpartFreeBeforeKey G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 k
    ∃ hu : u ∈ A, ∀ w : Fin n,
      w ∈ globpartPart G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u ↔
        ∃ hw : w ∈ A, (G.induce (A : Set (Fin n))).Reachable ⟨w, hw⟩ ⟨u, hu⟩ := by
  classical
  intro k A
  have hspec := globpartCaptor_spec G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u hne
  have hpeq : globpartCaptor G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u hne = p :=
    phasePairKey_injective L (hspec.2.trans hp.symm)
  have huA0 := mem_active_of_min_key G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u hne
  have hAeq :
      globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2
          (globpartCaptor G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u hne).1
          (globpartCaptor G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u hne).2 ∩
        globpartFreeBeforeKey G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2
          ((globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u).min' hne) = A := by
    dsimp only [A, k]; rw [hpeq, hp]
  have huA : u ∈ A := hAeq ▸ huA0
  refine ⟨huA, fun w => ?_⟩
  have hPeq : globpartPart G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u =
      univ.filter fun z =>
        ∃ hz : z ∈ A, (G.induce (A : Set (Fin n))).Reachable ⟨z, hz⟩ ⟨u, huA⟩ := by
    unfold globpartPart
    simp only [hne, ↓reduceDIte]
    rw [hpeq, ← hp]
    change (if hu : u ∈ A then
      univ.filter fun z => ∃ hz : z ∈ A, (G.induce (A : Set (Fin n))).Reachable ⟨z, hz⟩ ⟨u, hu⟩
      else {u}) = _
    simp only [huA, ↓reduceDIte]
  rw [hPeq, mem_filter]
  simp only [mem_univ, true_and]

private theorem min_key_eq_of_mem_active {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) {u w : Fin n}
    (hne : (globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u).Nonempty)
    (hw : let keys := globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u
          let k := keys.min' hne
          let p := globpartCaptor G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u hne
          w ∈ globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2 ∩
            globpartFreeBeforeKey G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 k) :
    ∃ hnew : (globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 w).Nonempty,
      (globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 w).min' hnew =
        (globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u).min' hne := by
  classical
  set keys := globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u
  set k := keys.min' hne
  set p := globpartCaptor G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u hne
  have hspec := globpartCaptor_spec G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u hne
  have hwC := (mem_inter.mp hw).1
  have hwF := (mem_filter.mp (mem_inter.mp hw).2).2
  have hk_w : k ∈ globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 w :=
    (mem_globpartCaptorKeys_iff G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 w k).mpr
      ⟨p, hwC, hspec.2⟩
  refine ⟨⟨k, hk_w⟩, le_antisymm (Finset.min'_le _ k hk_w) ?_⟩
  by_contra hlt
  push Not at hlt
  have hmin_mem := Finset.min'_mem _ ⟨k, hk_w⟩
  rcases (mem_globpartCaptorKeys_iff G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 w _).mp
    hmin_mem with ⟨q, hqC, hqeq⟩
  exact hwF q (hqeq ▸ hlt) hqC

/-- Reflexivity of `globpartPart`: every vertex belongs to its own part. -/
theorem globpartPart_mem_self {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (u : Fin n) :
    u ∈ globpartPart G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u := by
  classical
  unfold globpartPart
  dsimp only
  split_ifs with hne hu
  · exact mem_filter.mpr ⟨mem_univ u, hu, SimpleGraph.Reachable.refl _⟩
  · exact mem_singleton_self u
  · exact mem_singleton_self u

private def liftWalkSubset {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {a b : A} (p : (G.induce A).Walk a b) (hp : ∀ z ∈ p.support, z.1 ∈ B) :
    (G.induce B).Walk ⟨a.1, hp a p.start_mem_support⟩ ⟨b.1, hp b p.end_mem_support⟩ :=
  match a, b, p with
  | _, _, .nil => .nil
  | a, _, .cons (v := v) hadj p' =>
      have hadjB : (G.induce B).Adj ⟨a.1, hp a (List.mem_cons_self ..)⟩
          ⟨v.1, hp v (List.mem_cons_of_mem _ p'.start_mem_support)⟩ := hadj
      .cons hadjB (liftWalkSubset p' fun z hz => hp z (List.mem_cons_of_mem _ hz))

/-- Partition consistency of `globpartPart`: if `w ∈ globpartPart u`, then
`globpartPart w = globpartPart u`. -/
theorem globpartPart_consistent {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (u w : Fin n)
    (hw : w ∈ globpartPart G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u) :
    globpartPart G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 w =
      globpartPart G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u := by
  classical
  by_cases hne : (globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u).Nonempty
  · set pU := globpartCaptor G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u hne
    have hsU := (globpartCaptor_spec G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u hne).2
    obtain ⟨huA, hPu_iff⟩ := globpartPart_eq_filter_of_min G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp
      H T S2 u hne pU hsU
    obtain ⟨hwA, hwu⟩ := (hPu_iff w).mp hw
    have hwA0 : w ∈ globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 pU.1 pU.2 ∩
        globpartFreeBeforeKey G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2
          ((globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u).min' hne) :=
      hsU ▸ hwA
    obtain ⟨hnew, hmin_eq⟩ :=
      min_key_eq_of_mem_active G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 hne hwA0
    obtain ⟨hwA', hPw_iff⟩ := globpartPart_eq_filter_of_min G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp
      H T S2 w hnew pU (hsU.trans hmin_eq.symm)
    ext z
    rw [hPw_iff z, hPu_iff z]
    constructor
    · rintro ⟨hzA, hzw⟩
      exact ⟨hzA, hzw.trans hwu⟩
    · rintro ⟨hzA, hzu⟩
      exact ⟨hzA, hzu.trans hwu.symm⟩
  · unfold globpartPart at hw ⊢
    simp only [hne, ↓reduceDIte, mem_singleton] at hw
    subst hw
    simp [hne]

/-- Connectedness of every part produced by `globpartPart`. -/
theorem globpartPart_connected {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (u : Fin n) :
    (G.induce (globpartPart G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u :
      Set (Fin n))).Connected := by
  classical
  have hu_self :=
    globpartPart_mem_self G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u
  have : Nonempty
      (globpartPart G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u : Set (Fin n)) :=
    ⟨⟨u, hu_self⟩⟩
  by_cases hne : (globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u).Nonempty
  · have huA := mem_active_of_min_key G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u hne
    set P := globpartPart G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u
    have hP_eq : P = univ.filter fun w =>
        ∃ hw : w ∈ globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2
            (globpartCaptor G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u hne).1
            (globpartCaptor G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u hne).2 ∩
          globpartFreeBeforeKey G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2
            ((globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u).min' hne),
        (G.induce _).Reachable ⟨w, hw⟩ ⟨u, huA⟩ := by
      dsimp only [P]; unfold globpartPart; simp only [hne, ↓reduceDIte, huA]
    have hreach_u : ∀ x : (P : Set (Fin n)),
        (G.induce (P : Set (Fin n))).Reachable x ⟨u, hu_self⟩ := by
      rintro ⟨w, hwP⟩
      have hw' : w ∈ _ := hP_eq ▸ hwP
      rcases (mem_filter.mp hw').2 with ⟨hwA, hreach⟩
      obtain ⟨q⟩ := hreach
      have hsupp : ∀ z ∈ q.support, z.1 ∈ P := by
        intro z hz
        rw [hP_eq, mem_filter]
        refine ⟨mem_univ _, z.2, ⟨q.dropUntil z hz⟩⟩
      exact ⟨liftWalkSubset q hsupp⟩
    exact ⟨fun a b => (hreach_u a).trans (hreach_u b).symm⟩
  · have hsing : globpartPart G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u = {u} := by
      unfold globpartPart; simp [hne]
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
    rw [hsing] at ha hb
    have ha' : a = u := mem_singleton.mp ha
    have hb' : b = u := mem_singleton.mp hb
    subst ha' hb'; exact SimpleGraph.Reachable.refl _

/-- Size bound on every part produced by `globpartPart`: `#(globpartPart u) ≤ 2 * 2 ^ Lk`. -/
theorem globpartPart_card_le {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) {ρ φ : ℝ} (hρ : 0 ≤ ρ) (hφ : 0 ≤ φ)
    (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (u : Fin n) :
    #(globpartPart G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u) ≤ 2 * 2 ^ Lk := by
  classical
  have h1le : 1 ≤ 2 * 2 ^ Lk := by have := Nat.one_le_pow Lk 2 (by omega); omega
  unfold globpartPart
  dsimp only
  split_ifs with hne hu
  · set p := globpartCaptor G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u hne
    have hsub : (univ.filter fun w => ∃ hw : w ∈
        globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2 ∩
          globpartFreeBeforeKey G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 _,
        (G.induce _).Reachable ⟨w, hw⟩ ⟨u, hu⟩) ⊆
        globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2 := by
      intro w hw; exact (mem_inter.mp (mem_filter.mp hw).2.choose).1
    have hC_le : #(globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2) ≤
        2 * 2 ^ Lk := by
      unfold globpartCluster
      split_ifs
      · have hsp := (cluster_spec G hd hρ hφ L p.2 ((T p.1 (L p.2)).1 + 1)
          (globpartK G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1)).2.1
        have hk_le := findrPhase_le_pow G d ρ φ L c_t c_f c_v ℓ Lk mSamp
          (globpartFree G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1.1) (S2 p.1)
        exact hsp.trans (Nat.mul_le_mul_left 2 hk_le)
      · simp
    exact (Finset.card_le_card hsub).trans hC_le
  · rw [Finset.card_singleton]; exact h1le
  · rw [Finset.card_singleton]; exact h1le

/-! ### 4. Deterministic Earliest-Removal Crossing Edge Bound -/

/-- **Deterministic earliest-removal edge-cut accounting**: every crossing edge of `globpartPart`
either has both endpoints in `F_{hBar}` or crosses the boundary of the lexicographically first
cluster `C_{h,v}` containing one of its endpoints. Hence:
`crossingEdgeCount G (globpartPart ...) ≤ ∑ h, ∑ v, cutEdgeCount G (globpartCluster h v) +`
`#F_{hBar} * d / 2`. -/
theorem crossingEdgeCount_globpartPart_le {n N : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d)
    (ρ φ : ℝ) (L : Fin n ↪ Fin N) (c_t c_f c_v : ℝ) (ℓ Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) :
    (crossingEdgeCount G (globpartPart G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2) : ℝ) ≤
      (∑ h : Fin hBar, ∑ v : Fin n,
        (cutEdgeCount G (globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 h v) : ℝ)) +
      (#(globpartFree G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 hBar) : ℝ) * (d : ℝ) / 2 := by
  classical
  set P := globpartPart G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2
  set Fend := globpartFree G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 hBar
  let crossOrd : Finset (Fin n × Fin n) :=
    univ.filter fun e => G.Adj e.1 e.2 ∧ P e.1 ≠ P e.2
  let freeOrd : Finset (Fin n × Fin n) :=
    univ.filter fun e => G.Adj e.1 e.2 ∧ e.1 ∈ Fend ∧ e.2 ∈ Fend
  let cutOut : Fin hBar × Fin n → Finset (Fin n × Fin n) := fun p =>
    let C := globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2
    univ.filter fun e => G.Adj e.1 e.2 ∧ e.1 ∈ C ∧ e.2 ∉ C
  let cutIn : Fin hBar × Fin n → Finset (Fin n × Fin n) := fun p =>
    let C := globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2
    univ.filter fun e => G.Adj e.1 e.2 ∧ e.2 ∈ C ∧ e.1 ∉ C
  have hcover : crossOrd ⊆
      freeOrd ∪ ((univ : Finset (Fin hBar × Fin n)).biUnion cutOut) ∪
        ((univ : Finset (Fin hBar × Fin n)).biUnion cutIn) := by
    rintro ⟨u, w⟩ he
    simp only [crossOrd, mem_filter, mem_univ, true_and] at he
    obtain ⟨hadj, hneP⟩ := he
    let K_u := globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u
    let K_w := globpartCaptorKeys G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 w
    by_cases hboth : (K_u ∪ K_w).Nonempty
    · let k := (K_u ∪ K_w).min' hboth
      have hk_mem : k ∈ K_u ∪ K_w := Finset.min'_mem _ hboth
      have hex_p : ∃ p : Fin hBar × Fin n, phasePairKey L p = k ∧
          (u ∈ globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2 ∨
           w ∈ globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2) := by
        rcases mem_union.mp hk_mem with hu_k | hw_k
        · rcases (mem_globpartCaptorKeys_iff G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u k).mp
            hu_k with ⟨p, hpC, hpkey⟩
          exact ⟨p, hpkey, Or.inl hpC⟩
        · rcases (mem_globpartCaptorKeys_iff G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 w k).mp
            hw_k with ⟨p, hpC, hpkey⟩
          exact ⟨p, hpkey, Or.inr hpC⟩
      obtain ⟨p, hpkey, hk_capt⟩ := hex_p
      let C := globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2
      have hnot_both : ¬ (u ∈ C ∧ w ∈ C) := by
        rintro ⟨huC, hwC⟩
        have hku_mem : k ∈ K_u :=
          (mem_globpartCaptorKeys_iff G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u k).mpr
            ⟨p, huC, hpkey⟩
        have hku_ne : K_u.Nonempty := ⟨k, hku_mem⟩
        have hmin_u : K_u.min' hku_ne = k :=
          le_antisymm (Finset.min'_le K_u k hku_mem)
            (Finset.min'_le (K_u ∪ K_w) _
              (mem_union_left K_w (Finset.min'_mem K_u hku_ne)))
        have hu_free : u ∈ globpartFreeBeforeKey G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp
            H T S2 k := by
          unfold globpartFreeBeforeKey
          rw [mem_filter]
          refine ⟨mem_univ u, fun q hq hmem => ?_⟩
          have hqk : phasePairKey L q ∈ K_u ∪ K_w :=
            mem_union_left K_w
              ((mem_globpartCaptorKeys_iff G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u _).mpr
                ⟨q, hmem, rfl⟩)
          have := Finset.min'_le (K_u ∪ K_w) _ hqk
          omega
        have hw_free : w ∈ globpartFreeBeforeKey G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp
            H T S2 k := by
          unfold globpartFreeBeforeKey
          rw [mem_filter]
          refine ⟨mem_univ w, fun q hq hmem => ?_⟩
          have hqk : phasePairKey L q ∈ K_u ∪ K_w :=
            mem_union_right K_u
              ((mem_globpartCaptorKeys_iff G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 w _).mpr
                ⟨q, hmem, rfl⟩)
          have := Finset.min'_le (K_u ∪ K_w) _ hqk
          omega
        have hw_in_Pu : w ∈ P u := by
          obtain ⟨huA, hPu_iff⟩ := globpartPart_eq_filter_of_min G d ρ φ L c_t c_f c_v ℓ Lk
            hBar mSamp H T S2 u hku_ne p (hpkey.trans hmin_u.symm)
          rw [show w ∈ P u ↔ _ from hPu_iff w]
          have hwA : w ∈ C ∩ globpartFreeBeforeKey G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp
              H T S2 (phasePairKey L p) := by
            rw [hpkey]; exact mem_inter.mpr ⟨hwC, hw_free⟩
          exact ⟨hwA, SimpleGraph.Adj.reachable hadj.symm⟩
        exact hneP (globpartPart_consistent G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u w
          hw_in_Pu).symm
      rcases hk_capt with huC | hwC
      · have hwNot : w ∉ C := fun hwC => hnot_both ⟨huC, hwC⟩
        exact mem_union_left _ (mem_union_right _
          (mem_biUnion.mpr ⟨p, mem_univ p, mem_filter.mpr ⟨mem_univ _, hadj, huC, hwNot⟩⟩))
      · have huNot : u ∉ C := fun huC => hnot_both ⟨huC, hwC⟩
        exact mem_union_right _
          (mem_biUnion.mpr ⟨p, mem_univ p, mem_filter.mpr ⟨mem_univ _, hadj, hwC, huNot⟩⟩)
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hboth
      have huF : u ∈ Fend := by
        rw [mem_globpartFree_iff G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 hBar le_rfl]
        intro h _ v hmem
        have : phasePairKey L (h, v) ∈ K_u :=
          (mem_globpartCaptorKeys_iff G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 u _).mpr
            ⟨(h, v), hmem, rfl⟩
        rw [hboth.1] at this; exact Finset.notMem_empty _ this
      have hwF : w ∈ Fend := by
        rw [mem_globpartFree_iff G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 hBar le_rfl]
        intro h _ v hmem
        have : phasePairKey L (h, v) ∈ K_w :=
          (mem_globpartCaptorKeys_iff G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 w _).mpr
            ⟨(h, v), hmem, rfl⟩
        rw [hboth.2] at this; exact Finset.notMem_empty _ this
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hadj, huF, hwF⟩))
  -- Count each piece
  have hfree_le : #freeOrd ≤ #Fend * d := by
    have hsub : freeOrd ⊆ Fend.biUnion fun u => (G.neighborFinset u).image fun w => (u, w) := by
      rintro ⟨u, w⟩ he
      simp only [freeOrd, mem_filter, mem_univ, true_and] at he
      exact mem_biUnion.mpr ⟨u, he.2.1,
        mem_image.mpr ⟨w, (SimpleGraph.mem_neighborFinset G u w).mpr he.1, rfl⟩⟩
    calc
      #freeOrd ≤ #(Fend.biUnion fun u => (G.neighborFinset u).image fun w => (u, w)) :=
        Finset.card_le_card hsub
      _ ≤ ∑ u ∈ Fend, #((G.neighborFinset u).image fun w => (u, w)) := Finset.card_biUnion_le
      _ ≤ ∑ u ∈ Fend, #(G.neighborFinset u) := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = ∑ u ∈ Fend, G.degree u := by simp [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ ∑ _u ∈ Fend, d := Finset.sum_le_sum fun u _ => hdeg u
      _ = #Fend * d := by simp
  have hcutOut_eq : ∀ p : Fin hBar × Fin n, #(cutOut p) =
      cutEdgeCount G (globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2) :=
    fun p => (cutEdgeCount_eq_card_filter G _).symm
  have hcutIn_eq : ∀ p : Fin hBar × Fin n, #(cutIn p) =
      cutEdgeCount G (globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2) := by
    intro p
    let C := globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2
    have hbij : cutIn p = (cutOut p).image Prod.swap := by
      ext ⟨u, w⟩
      simp only [cutIn, cutOut, mem_filter, mem_univ, true_and, mem_image, Prod.exists,
        Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨hadj, hwC, huC⟩; exact ⟨w, u, ⟨hadj.symm, hwC, huC⟩, rfl, rfl⟩
      · rintro ⟨_, _, ⟨hadj, hwC, huC⟩, rfl, rfl⟩; exact ⟨hadj.symm, hwC, huC⟩
    rw [hbij, Finset.card_image_of_injective _ Prod.swap_injective]
    exact hcutOut_eq p
  have hnat : 2 * crossingEdgeCount G P ≤
      #Fend * d +
      2 * ∑ h : Fin hBar, ∑ v : Fin n,
        cutEdgeCount G (globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 h v) := by
    rw [two_mul_crossingEdgeCount G P]
    have h1 : #crossOrd ≤ #freeOrd +
        #((univ : Finset (Fin hBar × Fin n)).biUnion cutOut) +
        #((univ : Finset (Fin hBar × Fin n)).biUnion cutIn) :=
      (Finset.card_le_card hcover).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h2 : #((univ : Finset (Fin hBar × Fin n)).biUnion cutOut) ≤
        ∑ p : Fin hBar × Fin n,
          cutEdgeCount G (globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2) :=
      Finset.card_biUnion_le.trans (by simp only [hcutOut_eq]; exact le_rfl)
    have h3 : #((univ : Finset (Fin hBar × Fin n)).biUnion cutIn) ≤
        ∑ p : Fin hBar × Fin n,
          cutEdgeCount G (globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2) :=
      Finset.card_biUnion_le.trans (by simp only [hcutIn_eq]; exact le_rfl)
    have hprod : ∑ p : Fin hBar × Fin n,
          cutEdgeCount G (globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 p.1 p.2) =
        ∑ h : Fin hBar, ∑ v : Fin n,
          cutEdgeCount G (globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 h v) :=
      Fintype.sum_prod_type _
    rw [hprod] at h2 h3
    change #crossOrd ≤ _
    omega
  have hreal : 2 * (crossingEdgeCount G P : ℝ) ≤
      (#Fend : ℝ) * (d : ℝ) +
      2 * ∑ h : Fin hBar, ∑ v : Fin n,
        (cutEdgeCount G
          (globpartCluster G d ρ φ L c_t c_f c_v ℓ Lk hBar mSamp H T S2 h v) : ℝ) := by
    exact_mod_cast hnat
  linarith only [hreal]

/-! ### 5. Source Counterexamples (`prop:bwise:basic` and Literal `clusterLiteral`) -/

/-- **Counterexample to literal `prop:bwise:basic` (`main.tex:1169-1171`)**:
in the literal proposition, `h* = ⌈2 / δ⌉` is claimed to guarantee a cutoff phase `h_c ≤ h*` with
`|F_{h_c}| ≤ β n` with probability `≥ 1 - n^{-b/4}`. However, on the empty graph (where each vertex
in `V_h` removes only itself, so `|F_{h+1}| = |V_{≥ h+1}|`), with `β = 1 / 20`, `δ = 1 / 2`,
`h* = ⌈2 / δ⌉ = 4`, and independent `Ber(1/2)` phase indicators over `Fin n`:
every vertex survives all `4` phases with probability `(1 - δ)^4 = 1 / 16 > 1 / 20 = β`. Hence
`𝔼[|F_4|] = n / 16`, so `Pr[|F_4| > β n] ≥ 1 / 80`, which strictly exceeds `n^{-1}` for all
`n ≥ 100` (and stays bounded away from `0` as `n → ∞`, whereas `n^{-b/4} → 0`). -/
theorem prop_bwise_basic_empty_graph_counterexample (n : ℕ) (hn : 100 ≤ n) :
    let δ : ℝ := 1 / 2
    let β : ℝ := 1 / 20
    let hStar : ℕ := Nat.ceil (2 / δ)
    let survive : (Fin hStar → Fin n → Bool) → Finset (Fin n) := fun H =>
      univ.filter fun v => ∀ h : Fin hStar, H h v = false
    hStar = 4 ∧
    (1 : ℝ) / (n : ℝ) <
      ((#(univ.filter fun H : Fin hStar → Fin n → Bool => β * (n : ℝ) < (#(survive H) : ℝ)) : ℝ) /
        (Fintype.card (Fin hStar → Fin n → Bool) : ℝ)) := by
  classical
  intro δ β hStar survive
  have hhStar : hStar = 4 := by
    dsimp only [hStar, δ]
    have h4 : (2 : ℝ) / (1 / 2) = (4 : ℕ) := by norm_num
    rw [h4, Nat.ceil_natCast]
  refine ⟨hhStar, ?_⟩
  have hcard_tot : (Fintype.card (Fin hStar → Fin n → Bool) : ℝ) = (2 : ℝ) ^ (hStar * n) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, mul_comm]
  -- Exact expectation `∑ H, #(survive H) = n * (2 ^ (hStar * n)) / 16`
  have hsum_surv : ∑ H : Fin hStar → Fin n → Bool, (#(survive H) : ℝ) =
      (n : ℝ) * (Fintype.card (Fin hStar → Fin n → Bool) : ℝ) / 16 := by
    have hnat : ∑ H : Fin hStar → Fin n → Bool, #(survive H) =
        ∑ v : Fin n, #(univ.filter fun H : Fin hStar → Fin n → Bool =>
          ∀ h : Fin hStar, H h v = false) := by
      calc
        ∑ H : Fin hStar → Fin n → Bool, #(survive H)
            = ∑ H : Fin hStar → Fin n → Bool, ∑ v : Fin n,
                if ∀ h : Fin hStar, H h v = false then 1 else 0 := by
              apply Finset.sum_congr rfl; intro H _
              simp [survive]
        _ = ∑ v : Fin n, ∑ H : Fin hStar → Fin n → Bool,
                if ∀ h : Fin hStar, H h v = false then 1 else 0 := Finset.sum_comm
        _ = ∑ v : Fin n, #(univ.filter fun H : Fin hStar → Fin n → Bool =>
                ∀ h : Fin hStar, H h v = false) := by
              apply Finset.sum_congr rfl; intro v _; simp
    have hper_v : ∀ v : Fin n,
        #(univ.filter fun H : Fin hStar → Fin n → Bool => ∀ h : Fin hStar, H h v = false) *
          2 ^ hStar = Fintype.card (Fin hStar → Fin n → Bool) := by
      intro v
      let e : (Fin hStar → Fin n → Bool) ≃
          (Fin hStar → Bool) × (Fin hStar → {u : Fin n // u ≠ v} → Bool) :=
        { toFun := fun H => (fun h => H h v, fun h u => H h u.1)
          invFun := fun p h u => if hu : u = v then p.1 h else p.2 h ⟨u, hu⟩
          left_inv := fun H => by
            funext h u; dsimp only; split_ifs with hu
            · subst hu; rfl
            · rfl
          right_inv := fun ⟨a, b⟩ => by
            apply Prod.ext
            · funext h; simp
            · funext h u; simp [u.2] }
      let B : Finset (Fin hStar → {u : Fin n // u ≠ v} → Bool) := univ
      have hbij : (univ.filter fun H : Fin hStar → Fin n → Bool =>
          ∀ h : Fin hStar, H h v = false).image e = ({fun _ => false} : Finset _) ×ˢ B := by
        ext ⟨a, b⟩
        simp only [mem_image, mem_filter, mem_univ, true_and, mem_product, mem_singleton, B,
          and_true]
        constructor
        · rintro ⟨H, hH, heq⟩
          have ha : (fun h => H h v) = a := congrArg Prod.fst heq
          rw [← ha]; funext h; exact hH h
        · intro ha
          refine ⟨e.symm (a, b), ?_, e.apply_symm_apply (a, b)⟩
          intro h
          simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte, ha]
      have hcard_f : #(univ.filter fun H : Fin hStar → Fin n → Bool =>
          ∀ h : Fin hStar, H h v = false) =
          Fintype.card (Fin hStar → {u : Fin n // u ≠ v} → Bool) := by
        rw [← Finset.card_image_of_injective _ e.injective, hbij, Finset.card_product,
          Finset.card_singleton, one_mul, Finset.card_univ]
      have hcard_b : Fintype.card (Fin hStar → Bool) = 2 ^ hStar := by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      calc
        #(univ.filter fun H : Fin hStar → Fin n → Bool => ∀ h : Fin hStar, H h v = false) *
            2 ^ hStar
            = Fintype.card (Fin hStar → {u : Fin n // u ≠ v} → Bool) *
                Fintype.card (Fin hStar → Bool) := by rw [hcard_f, hcard_b]
        _ = Fintype.card ((Fin hStar → Bool) × (Fin hStar → {u : Fin n // u ≠ v} → Bool)) := by
              rw [Fintype.card_prod, mul_comm]
        _ = Fintype.card (Fin hStar → Fin n → Bool) := (Fintype.card_congr e).symm
    have hnatR : ∑ H : Fin hStar → Fin n → Bool, (#(survive H) : ℝ) =
        ∑ v : Fin n, (#(univ.filter fun H : Fin hStar → Fin n → Bool =>
          ∀ h : Fin hStar, H h v = false) : ℝ) := by exact_mod_cast hnat
    rw [hnatR]
    have hterm : ∀ v : Fin n,
        (#(univ.filter fun H : Fin hStar → Fin n → Bool =>
          ∀ h : Fin hStar, H h v = false) : ℝ) =
        (Fintype.card (Fin hStar → Fin n → Bool) : ℝ) / 16 := by
      intro v
      have h1 : (#(univ.filter fun H : Fin hStar → Fin n → Bool =>
          ∀ h : Fin hStar, H h v = false) : ℝ) * (2 : ℝ) ^ hStar =
          (Fintype.card (Fin hStar → Fin n → Bool) : ℝ) := by exact_mod_cast hper_v v
      have hpow : (2 : ℝ) ^ hStar = 16 := by rw [hhStar]; norm_num
      rw [hpow] at h1
      linarith only [h1]
    rw [Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  -- Reverse Markov: `∑ H, #(survive H) ≤ #bad * n + (#tot - #bad) * (β * n)`
  let bad := univ.filter fun H : Fin hStar → Fin n → Bool => β * (n : ℝ) < (#(survive H) : ℝ)
  have hub : ∑ H : Fin hStar → Fin n → Bool, (#(survive H) : ℝ) ≤
      (#bad : ℝ) * (n : ℝ) + (Fintype.card (Fin hStar → Fin n → Bool) : ℝ) * (β * (n : ℝ)) := by
    have hsplit : ∑ H : Fin hStar → Fin n → Bool, (#(survive H) : ℝ) =
        (∑ H ∈ bad, (#(survive H) : ℝ)) + ∑ H ∈ univ \ bad, (#(survive H) : ℝ) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1; exact (Finset.union_sdiff_of_subset (subset_univ bad)).symm
    have h1 : ∑ H ∈ bad, (#(survive H) : ℝ) ≤ (#bad : ℝ) * (n : ℝ) := by
      calc
        ∑ H ∈ bad, (#(survive H) : ℝ) ≤ ∑ _H ∈ bad, (n : ℝ) := by
          apply Finset.sum_le_sum; intro H _
          have : #(survive H) ≤ Fintype.card (Fin n) := Finset.card_le_univ _
          rw [Fintype.card_fin] at this; exact_mod_cast this
        _ = (#bad : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ H ∈ univ \ bad, (#(survive H) : ℝ) ≤
        (Fintype.card (Fin hStar → Fin n → Bool) : ℝ) * (β * (n : ℝ)) := by
      calc
        ∑ H ∈ univ \ bad, (#(survive H) : ℝ) ≤ ∑ _H ∈ univ \ bad, (β * (n : ℝ)) := by
          apply Finset.sum_le_sum; intro H hH
          have hnot : ¬ (β * (n : ℝ) < (#(survive H) : ℝ)) := fun h =>
            (mem_sdiff.mp hH).2 (mem_filter.mpr ⟨mem_univ H, h⟩)
          linarith only [hnot]
        _ = (#(univ \ bad) : ℝ) * (β * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card (Fin hStar → Fin n → Bool) : ℝ) * (β * (n : ℝ)) := by
          have hle : (#(univ \ bad) : ℝ) ≤ (Fintype.card (Fin hStar → Fin n → Bool) : ℝ) := by
            exact_mod_cast Finset.card_le_univ _
          exact mul_le_mul_of_nonneg_right hle (by positivity)
    linarith only [hsplit, h1, h2]
  have htot_pos : (0 : ℝ) < (Fintype.card (Fin hStar → Fin n → Bool) : ℝ) := by
    rw [hcard_tot]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbad_ge : (1 / 80 : ℝ) * (Fintype.card (Fin hStar → Fin n → Bool) : ℝ) ≤ (#bad : ℝ) := by
    have h1 : (n : ℝ) * (Fintype.card (Fin hStar → Fin n → Bool) : ℝ) / 16 ≤
        (#bad : ℝ) * (n : ℝ) +
        (Fintype.card (Fin hStar → Fin n → Bool) : ℝ) * ((1 / 20 : ℝ) * (n : ℝ)) := by
      simpa only [β] using hsum_surv ▸ hub
    have h2 : (1 / 80 : ℝ) * (Fintype.card (Fin hStar → Fin n → Bool) : ℝ) * (n : ℝ) ≤
        (#bad : ℝ) * (n : ℝ) := by linarith only [h1]
    exact le_of_mul_le_mul_right h2 hn_pos
  have hfrac : (1 / 80 : ℝ) ≤ (#bad : ℝ) / (Fintype.card (Fin hStar → Fin n → Bool) : ℝ) :=
    (le_div_iff₀ htot_pos).mpr hbad_ge
  have hinv_lt : (1 : ℝ) / (n : ℝ) < 1 / 80 := by
    rw [div_lt_div_iff₀ hn_pos (by norm_num)]
    linarith only [hn_ge]
  exact lt_of_lt_of_le hinv_lt hfrac

/-- **Counterexample to literal `clusterLiteral` returning `{v}` on failure
(`main.tex:83, 1227-1236`)**: on any `d`-regular graph (`d ≥ 1`, e.g. `K_2` with `d = 1` or any
cycle `C_n` with `d = 2`), when `k = 0` or `φ < 1 / d` (`cluster` returns `∅`), `clusterLiteral`
returns `{v}`, whose cut size is `cutEdgeCount G {v} = d`, strictly violating the claimed
conductance bound `cutEdgeCount G C ≤ φ * d * |C| = φ * d` (and in `main.tex:1227`,
`2 * φ * k * d + d ≠ 4 * φ * k * d^2` whenever `4 * φ * k * d < 1`!). -/
theorem globpart_literal_singleton_counterexample (n : ℕ) (hn : 3 ≤ n) {φ : ℝ} (hφ : φ < 1 / 2) :
    let G := cycleGraph n
    let L : Fin n ↪ Fin n := Function.Embedding.refl (Fin n)
    let C := clusterLiteral G 2 (1 / 4) φ L ⟨0, by omega⟩ 1 0
    C = {⟨0, by omega⟩} ∧
    φ * (2 : ℝ) * (#C : ℝ) < (cutEdgeCount G C : ℝ) := by
  classical
  intro G L C
  have hC_eq : C = {⟨0, by omega⟩} := clusterLiteral_zero G 2 (1 / 4) φ L ⟨0, by omega⟩ 1
  refine ⟨hC_eq, ?_⟩
  rw [hC_eq, Finset.card_singleton, cutEdgeCount_singleton]
  have hdeg0 : G.degree ⟨0, by omega⟩ = 2 := by
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    let vm : Fin n := ⟨n - 1, by omega⟩
    have hv1_vm : v1 ≠ vm := by intro h; have := congrArg Fin.val h; dsimp [v1, vm] at this; omega
    have hnbr : G.neighborFinset v0 = {v1, vm} := by
      ext b
      simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton, G,
        SimpleGraph.cycleGraph_adj']
      constructor
      · intro h
        have hb := b.2
        rcases h with h1 | h2
        · right
          apply Fin.ext
          change b.1 = n - 1
          rw [Fin.val_sub] at h1
          have h0 : v0.1 = 0 := rfl
          rw [h0, Nat.add_zero] at h1
          by_cases hb0 : b.1 = 0
          · rw [hb0, Nat.sub_zero, Nat.mod_self] at h1; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
        · left
          apply Fin.ext
          change b.1 = 1
          rw [Fin.val_sub] at h2
          have h0 : v0.1 = 0 := rfl
          rw [h0, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt hb] at h2
          exact h2
      · rintro (rfl | rfl)
        · right
          rw [Fin.val_sub]
          have h0 : v0.1 = 0 := rfl
          have h1 : v1.1 = 1 := rfl
          rw [h0, h1, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · left
          rw [Fin.val_sub]
          have h0 : v0.1 = 0 := rfl
          have hm : vm.1 = n - 1 := rfl
          rw [h0, hm, Nat.add_zero]
          have : n - (n - 1) = 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hv1_vm]
  rw [hdeg0]
  push_cast
  linarith only [hφ]

end

end Papers.arxiv_2605_23509
