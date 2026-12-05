module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Andoyo, "(a,b)-Fibonacci-Legendre
   Cordial Graphs and k-Pisano-Legendre Primes", arXiv:2601.10561,
   https://arxiv.org/abs/2601.10561, DOI: https://doi.org/10.62072/acm.2026.09011. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2601_10561.Defs

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# `(a, b)`-Fibonacci-Legendre Cordiality of Path, Star, and Wheel Graphs

This module formalizes the first three results of Section 3 of J. D. Andoyo,
*`(a,b)`-Fibonacci-Legendre Cordial Graphs and `k`-Pisano-Legendre Primes* (`arXiv:2601.10561v1`),
under standard Lean axioms on canonical `Mathlib` and `PaperLib` graph carriers:

- Path graphs `SimpleGraph.pathGraph (q * Int.pisanoHoradam a b p + 1)` are `(a, b)`-FLC graphs
  modulo any `0`-Pisano-Legendre prime `p` relative to `(a, b)` for all `q ≥ 1`.
- Star graphs `SimpleGraph.starGraph (none : Option (Fin (q * Int.pisanoHoradam 0 b p)))` are
  `(0, b)`-FLC graphs modulo any `0`-Pisano-Legendre prime `p` relative to `(0, b)` for all
  `q ≥ 1`.
- Wheel graphs `SimpleGraph.wheelGraph (q * Int.pisanoHoradam 0 b p)` are `(0, b)`-FLC graphs
  modulo any `0`-Pisano-Legendre prime `p` relative to `(0, b)` for all `q ≥ 1`.
- Concrete intended-domain witnesses for Lucas `(2, 1)` at `p = 5` and classical Fibonacci `(0, 1)`
  at `p = 11`.

## Main declarations

- `Papers.arxiv_2601_10561.pathFibLabeling`,
  `Papers.arxiv_2601_10561.edgeLabelCount_pathGraph_one`,
  `Papers.arxiv_2601_10561.edgeLabelCount_pathGraph_zero`,
  `Papers.arxiv_2601_10561.isFibLegendreCordialLabeling_pathGraph`,
  `Papers.arxiv_2601_10561.isFibLegendreCordialGraph_pathGraph`: bijective labeling, exact
  `0`/`1` edge-label counts, and `(a, b)`-FLC cordiality of $P_{q \pi_p(a, b) + 1}$.
- `Papers.arxiv_2601_10561.optionFinLabeling`,
  `Papers.arxiv_2601_10561.edgeLabelCount_starGraph_one`,
  `Papers.arxiv_2601_10561.edgeLabelCount_starGraph_zero`,
  `Papers.arxiv_2601_10561.isFibLegendreCordialLabeling_starGraph`,
  `Papers.arxiv_2601_10561.isFibLegendreCordialGraph_starGraph`: hub-first bijective labeling,
  exact `0`/`1` edge-label counts, and `(0, b)`-FLC cordiality of $S_{q \pi_p(0, b) + 1}$.
- `Papers.arxiv_2601_10561.edgeLabelCount_wheelGraph_one`,
  `Papers.arxiv_2601_10561.edgeLabelCount_wheelGraph_zero`,
  `Papers.arxiv_2601_10561.isFibLegendreCordialLabeling_wheelGraph`,
  `Papers.arxiv_2601_10561.isFibLegendreCordialGraph_wheelGraph`: spoke-and-rim edge-label
  counts and `(0, b)`-FLC cordiality of $W_{q \pi_p(0, b) + 1}$.
- `Papers.arxiv_2601_10561.isFibLegendreCordialGraph_pathGraph_five_lucas`,
  `Papers.arxiv_2601_10561.isFibLegendreCordialGraph_pathGraph_eleven_fib`,
  `Papers.arxiv_2601_10561.isFibLegendreCordialGraph_starGraph_ten_fib`,
  `Papers.arxiv_2601_10561.isFibLegendreCordialGraph_wheelGraph_ten_fib`: concrete witnesses.

## Source correspondence

Source file: `_a,b_-Fibonacci-Legendre_Cordial_Graphs.tex`
(`arXiv:2601.10561v1`).

- Section 3, Theorem 3.1 `\label{thm1}` (L520–559): `pathFibLabeling`,
  `edgeLabelCount_pathGraph_one`, `edgeLabelCount_pathGraph_zero`,
  `isFibLegendreCordialLabeling_pathGraph`, `isFibLegendreCordialGraph_pathGraph`.
- Section 3, Theorem 3.2 `\label{thm2}` (L561–599): `optionFinLabeling`,
  `edgeLabelCount_starGraph_one`, `edgeLabelCount_starGraph_zero`,
  `isFibLegendreCordialLabeling_starGraph`, `isFibLegendreCordialGraph_starGraph`.
- Section 3, Theorem 3.3 `\label{thm3}` (L601–666): `edgeLabelCount_wheelGraph_one`,
  `edgeLabelCount_wheelGraph_zero`, `isFibLegendreCordialLabeling_wheelGraph`,
  `isFibLegendreCordialGraph_wheelGraph`.
-/

public section

namespace Papers.arxiv_2601_10561

/-! ### 1. Path Graphs $P_{q \pi_p(a, b) + 1}$ -/

/-- Canonical identity vertex bijection $v_i \mapsto i$ on `Fin n` used for `(a, b)`-Fibonacci-
Legendre cordial labeling of path graphs. -/
def pathFibLabeling (n : ℕ) : Fin n ≃ Fin (Fintype.card (Fin n)) :=
  finCongr (Fintype.card_fin n).symm

@[simp]
lemma pathFibLabeling_val (n : ℕ) (v : Fin n) : (pathFibLabeling n v).val = v.val := by
  simp [pathFibLabeling]

private def pathEdge (m : ℕ) : Fin m ↪ Sym2 (Fin (m + 1)) where
  toFun k := s(k.castSucc, k.succ)
  inj' k₁ k₂ h := by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.castSucc_inj.mp h1
    · have hv1 : k₁.val = k₂.val + 1 := congrArg Fin.val h1
      have hv2 : k₁.val + 1 = k₂.val := congrArg Fin.val h2
      omega

private lemma edgeFinset_pathGraph_succ (m : ℕ) :
    (SimpleGraph.pathGraph (m + 1)).edgeFinset = Finset.univ.map (pathEdge m) := by
  ext e
  simp only [SimpleGraph.mem_edgeFinset, Finset.mem_map, Finset.mem_univ, true_and]
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]
    refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · rcases h with huv | hvu
      · refine ⟨⟨u.val, by omega⟩, ?_⟩
        have hu : (⟨u.val, by omega⟩ : Fin m).castSucc = u := by ext; rfl
        have hv : (⟨u.val, by omega⟩ : Fin m).succ = v := by ext; exact huv
        change s((⟨u.val, by omega⟩ : Fin m).castSucc, (⟨u.val, by omega⟩ : Fin m).succ) = s(u, v)
        rw [hu, hv]
      · refine ⟨⟨v.val, by omega⟩, ?_⟩
        have hv : (⟨v.val, by omega⟩ : Fin m).castSucc = v := by ext; rfl
        have hu : (⟨v.val, by omega⟩ : Fin m).succ = u := by ext; exact hvu
        change s((⟨v.val, by omega⟩ : Fin m).castSucc, (⟨v.val, by omega⟩ : Fin m).succ) = s(u, v)
        rw [hv, hu]
        exact Sym2.eq_swap
    · rcases Sym2.eq_iff.mp hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rfl
      · right; rfl

/-- Under `pathFibLabeling`, the number of `1`-labeled edges of
`SimpleGraph.pathGraph (q * Int.pisanoHoradam a b p + 1)` modulo an odd prime `p` equals
$q |\Lambda_1^p(a, b)|$. -/
theorem edgeLabelCount_pathGraph_one (a b : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (q : ℕ) :
    edgeLabelCount (SimpleGraph.pathGraph (q * Int.pisanoHoradam a b p + 1)) a b p
      (fun v ↦ (pathFibLabeling (q * Int.pisanoHoradam a b p + 1) v).val) 1 =
    q * (pisanoLegendreSet a b p 1).card := by
  rw [edgeLabelCount_eq_filter_card, edgeFinset_pathGraph_succ, Finset.filter_map,
    Finset.card_map]
  have hpred :
      ((Finset.univ : Finset (Fin (q * Int.pisanoHoradam a b p))).filter
          ((fun e ↦ inducedEdgeLabel a b p
            (fun v ↦ (pathFibLabeling (q * Int.pisanoHoradam a b p + 1) v).val) e = 1) ∘
            pathEdge (q * Int.pisanoHoradam a b p))) =
        (Finset.univ.filter fun k : Fin (q * Int.pisanoHoradam a b p) ↦
          legendreSym p (abFib a b (k.val + 2)) = 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      inducedEdgeLabel_eq_one_iff a b hp2]
    change legendreSym p (edgeWeightSum a b
        (fun v ↦ (pathFibLabeling (q * Int.pisanoHoradam a b p + 1) v).val)
        s(k.castSucc, k.succ)) = 1 ↔ _
    rw [edgeWeightSum_mk, pathFibLabeling_val, pathFibLabeling_val, Fin.val_castSucc,
      Fin.val_succ, ← abFib_add_two]
  rw [hpred]
  exact card_filter_legendreSym_horadam_mul_period a b p q 2 1

/-- Under `pathFibLabeling`, the number of `0`-labeled edges of
`SimpleGraph.pathGraph (q * Int.pisanoHoradam a b p + 1)` modulo an odd prime `p` equals
$q (|\Lambda_{-1}^p(a, b)| + |\Lambda_0^p(a, b)|)$. -/
theorem edgeLabelCount_pathGraph_zero (a b : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (q : ℕ) :
    edgeLabelCount (SimpleGraph.pathGraph (q * Int.pisanoHoradam a b p + 1)) a b p
      (fun v ↦ (pathFibLabeling (q * Int.pisanoHoradam a b p + 1) v).val) 0 =
    q * ((pisanoLegendreSet a b p (-1)).card + (pisanoLegendreSet a b p 0).card) := by
  have hsum := edgeLabelCount_zero_add_one
    (SimpleGraph.pathGraph (q * Int.pisanoHoradam a b p + 1)) a b hp2
    (fun v ↦ (pathFibLabeling (q * Int.pisanoHoradam a b p + 1) v).val)
  have hcard :
      (SimpleGraph.pathGraph (q * Int.pisanoHoradam a b p + 1)).edgeFinset.card =
        q * Int.pisanoHoradam a b p := by
    rw [edgeFinset_pathGraph_succ, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [edgeLabelCount_pathGraph_one a b hp2 q, hcard] at hsum
  have hpart := card_pisanoLegendreSet_sum a b p
  have hmul :
      q * Int.pisanoHoradam a b p =
        q * ((pisanoLegendreSet a b p (-1)).card + (pisanoLegendreSet a b p 0).card) +
          q * (pisanoLegendreSet a b p 1).card := by
    rw [← hpart]
    ring
  omega

/-- For any `0`-Pisano-Legendre prime `p` relative to `(a, b)`, `pathFibLabeling` is an
`(a, b)`-Fibonacci-Legendre cordial labeling of
`SimpleGraph.pathGraph (q * Int.pisanoHoradam a b p + 1)` modulo `p` with equal `0`- and `1`-edge
counts. -/
theorem isFibLegendreCordialLabeling_pathGraph (a b : ℤ) {p : ℕ}
    (hpl : IsPisanoLegendrePrime a b p 0) (q : ℕ) :
    IsFibLegendreCordialLabeling
      (SimpleGraph.pathGraph (q * Int.pisanoHoradam a b p + 1)) a b p
      (pathFibLabeling (q * Int.pisanoHoradam a b p + 1)) := by
  have : Fact p.Prime := ⟨hpl.prime⟩
  rw [isFibLegendreCordialLabeling_iff_of_prime]
  refine ⟨hpl.ne_two, ?_⟩
  rw [edgeLabelCount_pathGraph_zero a b hpl.ne_two q,
    edgeLabelCount_pathGraph_one a b hpl.ne_two q,
    ← (card_pisanoLegendreSet_one_of_zero hpl).1]
  simp

/-- The path graph $P_{q \pi_p(a, b) + 1}$ is an `(a, b)`-Fibonacci-Legendre cordial graph modulo
any `0`-Pisano-Legendre prime `p` relative to `(a, b)` for all `q ≥ 1`. -/
theorem isFibLegendreCordialGraph_pathGraph (a b : ℤ) {p q : ℕ}
    (hpl : IsPisanoLegendrePrime a b p 0) (hq : 1 ≤ q) :
    IsFibLegendreCordialGraph
      (SimpleGraph.pathGraph (q * Int.pisanoHoradam a b p + 1)) a b p := by
  rw [isFibLegendreCordialGraph_iff]
  have hpos : 0 < q * Int.pisanoHoradam a b p :=
    Nat.mul_pos hq (Int.pisanoHoradam_pos a b hpl.prime.pos)
  exact ⟨SimpleGraph.connected_pathGraph.mpr (Nat.ne_of_gt (Nat.lt_succ_of_lt hpos)),
    ⟨pathFibLabeling (q * Int.pisanoHoradam a b p + 1),
      isFibLegendreCordialLabeling_pathGraph a b hpl q⟩⟩

/-! ### 2. Star Graphs $S_{q \pi_p(0, b) + 1}$ -/

/-- Canonical vertex bijection on `Option (Fin m)` sending the central vertex `none` to `0` and
each non-central vertex `some u` (`u : Fin m`) to `u.val + 1`. -/
def optionFinLabeling (m : ℕ) : Option (Fin m) ≃ Fin (Fintype.card (Option (Fin m))) :=
  (finSuccEquiv m).symm.trans (finCongr (by simp))

@[simp]
lemma optionFinLabeling_val_none (m : ℕ) : (optionFinLabeling m none).val = 0 := by
  simp [optionFinLabeling]

@[simp]
lemma optionFinLabeling_val_some (m : ℕ) (u : Fin m) :
    (optionFinLabeling m (some u)).val = u.val + 1 := by
  simp [optionFinLabeling]

private def spokeEdge (m : ℕ) : Fin m ↪ Sym2 (Option (Fin m)) where
  toFun u := s(none, some u)
  inj' u₁ u₂ h := by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Option.some.inj h2
    · cases h1

private lemma edgeFinset_starGraph_none (m : ℕ) :
    (SimpleGraph.starGraph (none : Option (Fin m))).edgeFinset =
      Finset.univ.map (spokeEdge m) := by
  ext e
  simp only [SimpleGraph.mem_edgeFinset, Finset.mem_map, Finset.mem_univ, true_and]
  induction e using Sym2.ind with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.starGraph_adj]
    cases x with
    | none =>
      cases y with
      | none =>
        simp only [ne_eq, not_true_eq_false, false_and, false_iff, not_exists]
        intro u hu
        rcases Sym2.eq_iff.mp hu with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
      | some u =>
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_or, and_self, true_iff]
        exact ⟨u, rfl⟩
    | some u =>
      cases y with
      | none =>
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, or_true, and_self, true_iff]
        exact ⟨u, Sym2.eq_swap⟩
      | some v =>
        simp only [reduceCtorEq, or_self, and_false, false_iff, not_exists]
        intro w hw
        rcases Sym2.eq_iff.mp hw with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1

private lemma card_filter_spokeEdge_one (b : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (q : ℕ) :
    ((Finset.univ.map (spokeEdge (q * Int.pisanoHoradam 0 b p))).filter fun e ↦
        inducedEdgeLabel 0 b p
          (fun x ↦ (optionFinLabeling (q * Int.pisanoHoradam 0 b p) x).val) e = 1).card =
      q * (pisanoLegendreSet 0 b p 1).card := by
  rw [Finset.filter_map, Finset.card_map]
  have hpred :
      ((Finset.univ : Finset (Fin (q * Int.pisanoHoradam 0 b p))).filter
          ((fun e ↦ inducedEdgeLabel 0 b p
            (fun x ↦ (optionFinLabeling (q * Int.pisanoHoradam 0 b p) x).val) e = 1) ∘
            spokeEdge (q * Int.pisanoHoradam 0 b p))) =
        (Finset.univ.filter fun u : Fin (q * Int.pisanoHoradam 0 b p) ↦
          legendreSym p (abFib 0 b (u.val + 1)) = 1) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      inducedEdgeLabel_eq_one_iff 0 b hp2]
    change legendreSym p (edgeWeightSum 0 b
        (fun x ↦ (optionFinLabeling (q * Int.pisanoHoradam 0 b p) x).val) s(none, some u)) = 1 ↔ _
    rw [edgeWeightSum_mk, optionFinLabeling_val_none, optionFinLabeling_val_some, abFib_zero,
      zero_add]
  rw [hpred]
  exact card_filter_legendreSym_horadam_mul_period 0 b p q 1 1

/-- Under `optionFinLabeling`, the number of `1`-labeled spoke edges of
`SimpleGraph.starGraph (none : Option (Fin (q * Int.pisanoHoradam 0 b p)))` modulo an odd prime
`p` equals $q |\Lambda_1^p(0, b)|$. -/
theorem edgeLabelCount_starGraph_one (b : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (q : ℕ) :
    edgeLabelCount
      (SimpleGraph.starGraph (none : Option (Fin (q * Int.pisanoHoradam 0 b p)))) 0 b p
      (fun x ↦ (optionFinLabeling (q * Int.pisanoHoradam 0 b p) x).val) 1 =
    q * (pisanoLegendreSet 0 b p 1).card := by
  rw [edgeLabelCount_eq_filter_card, edgeFinset_starGraph_none]
  exact card_filter_spokeEdge_one b hp2 q

/-- Under `optionFinLabeling`, the number of `0`-labeled spoke edges of
`SimpleGraph.starGraph (none : Option (Fin (q * Int.pisanoHoradam 0 b p)))` modulo an odd prime
`p` equals $q (|\Lambda_{-1}^p(0, b)| + |\Lambda_0^p(0, b)|)$. -/
theorem edgeLabelCount_starGraph_zero (b : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (q : ℕ) :
    edgeLabelCount
      (SimpleGraph.starGraph (none : Option (Fin (q * Int.pisanoHoradam 0 b p)))) 0 b p
      (fun x ↦ (optionFinLabeling (q * Int.pisanoHoradam 0 b p) x).val) 0 =
    q * ((pisanoLegendreSet 0 b p (-1)).card + (pisanoLegendreSet 0 b p 0).card) := by
  have hsum := edgeLabelCount_zero_add_one
    (SimpleGraph.starGraph (none : Option (Fin (q * Int.pisanoHoradam 0 b p)))) 0 b hp2
    (fun x ↦ (optionFinLabeling (q * Int.pisanoHoradam 0 b p) x).val)
  have hcard :
      (SimpleGraph.starGraph
        (none : Option (Fin (q * Int.pisanoHoradam 0 b p)))).edgeFinset.card =
        q * Int.pisanoHoradam 0 b p := by
    rw [edgeFinset_starGraph_none, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [edgeLabelCount_starGraph_one b hp2 q, hcard] at hsum
  have hpart := card_pisanoLegendreSet_sum 0 b p
  have hmul :
      q * Int.pisanoHoradam 0 b p =
        q * ((pisanoLegendreSet 0 b p (-1)).card + (pisanoLegendreSet 0 b p 0).card) +
          q * (pisanoLegendreSet 0 b p 1).card := by
    rw [← hpart]
    ring
  omega

/-- For any `0`-Pisano-Legendre prime `p` relative to `(0, b)`, `optionFinLabeling` is a
`(0, b)`-Fibonacci-Legendre cordial labeling of
`SimpleGraph.starGraph (none : Option (Fin (q * Int.pisanoHoradam 0 b p)))` modulo `p`. -/
theorem isFibLegendreCordialLabeling_starGraph (b : ℤ) {p : ℕ}
    (hpl : IsPisanoLegendrePrime 0 b p 0) (q : ℕ) :
    IsFibLegendreCordialLabeling
      (SimpleGraph.starGraph (none : Option (Fin (q * Int.pisanoHoradam 0 b p)))) 0 b p
      (optionFinLabeling (q * Int.pisanoHoradam 0 b p)) := by
  have : Fact p.Prime := ⟨hpl.prime⟩
  rw [isFibLegendreCordialLabeling_iff_of_prime]
  refine ⟨hpl.ne_two, ?_⟩
  rw [edgeLabelCount_starGraph_zero b hpl.ne_two q,
    edgeLabelCount_starGraph_one b hpl.ne_two q,
    ← (card_pisanoLegendreSet_one_of_zero hpl).1]
  simp

/-- The star graph $S_{q \pi_p(0, b) + 1}$ with central vertex `none` and `q * π_p(0, b)` leaves
is a `(0, b)`-Fibonacci-Legendre cordial graph modulo any `0`-Pisano-Legendre prime `p` relative
to `(0, b)` for all `q ≥ 1`. -/
theorem isFibLegendreCordialGraph_starGraph (b : ℤ) {p q : ℕ}
    (hpl : IsPisanoLegendrePrime 0 b p 0) (hq : 1 ≤ q) :
    IsFibLegendreCordialGraph
      (SimpleGraph.starGraph (none : Option (Fin (q * Int.pisanoHoradam 0 b p)))) 0 b p := by
  rw [isFibLegendreCordialGraph_iff]
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_one.mpr hq
  exact ⟨SimpleGraph.connected_starGraph none,
    ⟨optionFinLabeling ((q' + 1) * Int.pisanoHoradam 0 b p),
      isFibLegendreCordialLabeling_starGraph b hpl (q' + 1)⟩⟩

/-! ### 3. Wheel Graphs $W_{q \pi_p(0, b) + 1}$ -/

private lemma val_add_one_fin {m : ℕ} [NeZero m] (hm : 3 ≤ m) (u : Fin m) :
    (u + 1).val = if u.val + 1 < m then u.val + 1 else 0 := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have heq : u.val + 1 = m := by omega
    simp [heq]

private def rimEdge (m : ℕ) [NeZero m] (hm : 3 ≤ m) : Fin m ↪ Sym2 (Option (Fin m)) where
  toFun u := s(some u, some (u + 1))
  inj' u₁ u₂ h := by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Option.some.inj h1
    · have hv1 : u₁.val = (u₂ + 1).val := congrArg Fin.val (Option.some.inj h1)
      have hv2 : (u₁ + 1).val = u₂.val := congrArg Fin.val (Option.some.inj h2)
      rw [val_add_one_fin hm u₂] at hv1
      rw [val_add_one_fin hm u₁] at hv2
      split_ifs at hv1 hv2 <;> omega

private lemma disjoint_spokeEdge_rimEdge (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    Disjoint (Finset.univ.map (spokeEdge m)) (Finset.univ.map (rimEdge m hm)) := by
  rw [Finset.disjoint_left]
  intro e hs hr
  rw [Finset.mem_map] at hs hr
  rcases hs with ⟨u, _, rfl⟩
  rcases hr with ⟨v, _, hv⟩
  rcases Sym2.eq_iff.mp hv with ⟨h1, _⟩ | ⟨_, h2⟩
  · cases h1
  · cases h2

private lemma eq_add_one_or_eq_add_one_of_cycleGraph_adj {m : ℕ} [NeZero m] {u v : Fin m}
    (h : (SimpleGraph.cycleGraph m).Adj u v) : v = u + 1 ∨ u = v + 1 := by
  rcases m with _ | _ | _ | k
  · exact Fin.elim0 u
  · exact Or.inl (Fin.ext (by have := u.isLt; have := v.isLt; omega))
  · have hne : u ≠ v := (SimpleGraph.cycleGraph 2).ne_of_adj h
    left
    apply Fin.ext
    change v.val = (u.val + (1 : Fin 2).val) % 2
    have h1 : (1 : Fin 2).val = 1 := rfl
    have hu : u.val < 2 := u.isLt
    have hv : v.val < 2 := v.isLt
    have hne' : u.val ≠ v.val := fun h' ↦ hne (Fin.ext h')
    omega
  · change u - v = 1 ∨ v - u = 1 at h
    rcases h with huv | hvu
    · exact Or.inr ((eq_add_of_sub_eq huv).trans (add_comm 1 v))
    · exact Or.inl ((eq_add_of_sub_eq hvu).trans (add_comm 1 u))

private lemma cycleGraph_adj_add_one {m : ℕ} [NeZero m] (hm : 3 ≤ m) (u : Fin m) :
    (SimpleGraph.cycleGraph m).Adj u (u + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  change u - (u + 1) = 1 ∨ (u + 1) - u = 1
  exact Or.inr (add_sub_cancel_left u 1)

private lemma edgeFinset_wheelGraph (m : ℕ) [NeZero m] (hm : 3 ≤ m) :
    (SimpleGraph.wheelGraph m).edgeFinset =
      Finset.univ.map (spokeEdge m) ∪ Finset.univ.map (rimEdge m hm) := by
  ext e
  simp only [SimpleGraph.mem_edgeFinset, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
    true_and]
  induction e using Sym2.ind with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeSet]
    cases x with
    | none =>
      cases y with
      | none =>
        simp only [SimpleGraph.wheelGraph_adj_none_none, false_iff, not_or, not_exists]
        refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
        · rcases Sym2.eq_iff.mp hu with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
        · rcases Sym2.eq_iff.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      | some u =>
        simp only [SimpleGraph.wheelGraph_adj_none_some, true_iff]
        exact Or.inl ⟨u, rfl⟩
    | some u =>
      cases y with
      | none =>
        simp only [SimpleGraph.wheelGraph_adj_some_none, true_iff]
        exact Or.inl ⟨u, Sym2.eq_swap⟩
      | some v =>
        simp only [SimpleGraph.wheelGraph_adj_some_some]
        refine ⟨fun hadj ↦ ?_, fun hmem ↦ ?_⟩
        · rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
          · exact Or.inr ⟨u, rfl⟩
          · exact Or.inr ⟨v, Sym2.eq_swap⟩
        · rcases hmem with ⟨w, hw⟩ | ⟨w, hw⟩
          · rcases Sym2.eq_iff.mp hw with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
          · rcases Sym2.eq_iff.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · obtain rfl := Option.some.inj h1
              obtain rfl := Option.some.inj h2
              exact cycleGraph_adj_add_one hm w
            · obtain rfl := Option.some.inj h1
              obtain rfl := Option.some.inj h2
              exact (cycleGraph_adj_add_one hm w).symm

private lemma legendreSym_edgeWeightSum_rimEdge (b : ℤ) (p : ℕ) [Fact p.Prime] (q : ℕ)
    [NeZero (q * Int.pisanoHoradam 0 b p)] (hm : 3 ≤ q * Int.pisanoHoradam 0 b p)
    (u : Fin (q * Int.pisanoHoradam 0 b p)) :
    legendreSym p (edgeWeightSum 0 b
        (fun x ↦ (optionFinLabeling (q * Int.pisanoHoradam 0 b p) x).val)
        (rimEdge (q * Int.pisanoHoradam 0 b p) hm u)) =
      legendreSym p (abFib 0 b (u.val + 3)) := by
  change legendreSym p (edgeWeightSum 0 b
      (fun x ↦ (optionFinLabeling (q * Int.pisanoHoradam 0 b p) x).val)
      s(some u, some (u + 1))) = _
  rw [edgeWeightSum_mk, optionFinLabeling_val_some, optionFinLabeling_val_some,
    val_add_one_fin hm u]
  split_ifs with hlt
  · have hrec : abFib 0 b (u.val + 1) + abFib 0 b (u.val + 1 + 1) = abFib 0 b (u.val + 3) := by
      simpa [add_assoc] using (abFib_add_two 0 b (u.val + 1)).symm
    rw [hrec]
  · have hu : u.val + 1 = q * Int.pisanoHoradam 0 b p := by omega
    have hmeq :
        abFib 0 b (q * Int.pisanoHoradam 0 b p) ≡ abFib 0 b 0 [ZMOD (p : ℤ)] := by
      have h := Int.horadam_add_mul_pisanoHoradam_modEq 0 b p q 0
      rwa [zero_add] at h
    have hadd :
        abFib 0 b (q * Int.pisanoHoradam 0 b p) + abFib 0 b 1 ≡
          abFib 0 b 2 [ZMOD (p : ℤ)] := by
      rw [abFib_add_two 0 b 0]
      exact hmeq.add_right (abFib 0 b 1)
    have hcong :
        (abFib 0 b (q * Int.pisanoHoradam 0 b p) + abFib 0 b 1) % (p : ℤ) =
          abFib 0 b 2 % (p : ℤ) := hadd
    rw [hu, zero_add,
      legendreSym.mod p (abFib 0 b (q * Int.pisanoHoradam 0 b p) + abFib 0 b 1), hcong,
      ← legendreSym.mod p (abFib 0 b 2),
      ← legendreSym_abFib_add_mul_period 0 b p q 2]
    have hidx : 2 + q * Int.pisanoHoradam 0 b p = u.val + 3 := by omega
    rw [hidx]

private lemma card_filter_rimEdge_one (b : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (q : ℕ)
    [NeZero (q * Int.pisanoHoradam 0 b p)] (hm : 3 ≤ q * Int.pisanoHoradam 0 b p) :
    ((Finset.univ.map (rimEdge (q * Int.pisanoHoradam 0 b p) hm)).filter fun e ↦
        inducedEdgeLabel 0 b p
          (fun x ↦ (optionFinLabeling (q * Int.pisanoHoradam 0 b p) x).val) e = 1).card =
      q * (pisanoLegendreSet 0 b p 1).card := by
  rw [Finset.filter_map, Finset.card_map]
  have hpred :
      ((Finset.univ : Finset (Fin (q * Int.pisanoHoradam 0 b p))).filter
          ((fun e ↦ inducedEdgeLabel 0 b p
            (fun x ↦ (optionFinLabeling (q * Int.pisanoHoradam 0 b p) x).val) e = 1) ∘
            rimEdge (q * Int.pisanoHoradam 0 b p) hm)) =
        (Finset.univ.filter fun u : Fin (q * Int.pisanoHoradam 0 b p) ↦
          legendreSym p (abFib 0 b (u.val + 3)) = 1) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      inducedEdgeLabel_eq_one_iff 0 b hp2, legendreSym_edgeWeightSum_rimEdge b p q hm u]
  rw [hpred]
  exact card_filter_legendreSym_horadam_mul_period 0 b p q 3 1

/-- Under `optionFinLabeling`, when `3 ≤ q * Int.pisanoHoradam 0 b p`, the number of `1`-labeled
edges of `SimpleGraph.wheelGraph (q * Int.pisanoHoradam 0 b p)` modulo an odd prime `p` equals
$2 q |\Lambda_1^p(0, b)|$. -/
theorem edgeLabelCount_wheelGraph_one (b : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (q : ℕ)
    (hm : 3 ≤ q * Int.pisanoHoradam 0 b p) :
    edgeLabelCount (SimpleGraph.wheelGraph (q * Int.pisanoHoradam 0 b p)) 0 b p
      (fun x ↦ (optionFinLabeling (q * Int.pisanoHoradam 0 b p) x).val) 1 =
    2 * q * (pisanoLegendreSet 0 b p 1).card := by
  have : NeZero (q * Int.pisanoHoradam 0 b p) := ⟨by omega⟩
  rw [edgeLabelCount_eq_filter_card, edgeFinset_wheelGraph _ hm, Finset.filter_union]
  have hdisj :
      Disjoint
        ((Finset.univ.map (spokeEdge (q * Int.pisanoHoradam 0 b p))).filter fun e ↦
          inducedEdgeLabel 0 b p
            (fun x ↦ (optionFinLabeling (q * Int.pisanoHoradam 0 b p) x).val) e = 1)
        ((Finset.univ.map (rimEdge (q * Int.pisanoHoradam 0 b p) hm)).filter fun e ↦
          inducedEdgeLabel 0 b p
            (fun x ↦ (optionFinLabeling (q * Int.pisanoHoradam 0 b p) x).val) e = 1) :=
    (disjoint_spokeEdge_rimEdge _ hm).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.card_union_of_disjoint hdisj, card_filter_spokeEdge_one b hp2 q,
    card_filter_rimEdge_one b hp2 q hm]
  ring

/-- Under `optionFinLabeling`, when `3 ≤ q * Int.pisanoHoradam 0 b p`, the number of `0`-labeled
edges of `SimpleGraph.wheelGraph (q * Int.pisanoHoradam 0 b p)` modulo an odd prime `p` equals
$2 q (|\Lambda_{-1}^p(0, b)| + |\Lambda_0^p(0, b)|)$. -/
theorem edgeLabelCount_wheelGraph_zero (b : ℤ) {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (q : ℕ)
    (hm : 3 ≤ q * Int.pisanoHoradam 0 b p) :
    edgeLabelCount (SimpleGraph.wheelGraph (q * Int.pisanoHoradam 0 b p)) 0 b p
      (fun x ↦ (optionFinLabeling (q * Int.pisanoHoradam 0 b p) x).val) 0 =
    2 * q * ((pisanoLegendreSet 0 b p (-1)).card + (pisanoLegendreSet 0 b p 0).card) := by
  have : NeZero (q * Int.pisanoHoradam 0 b p) := ⟨by omega⟩
  have hsum := edgeLabelCount_zero_add_one
    (SimpleGraph.wheelGraph (q * Int.pisanoHoradam 0 b p)) 0 b hp2
    (fun x ↦ (optionFinLabeling (q * Int.pisanoHoradam 0 b p) x).val)
  have hcard :
      (SimpleGraph.wheelGraph (q * Int.pisanoHoradam 0 b p)).edgeFinset.card =
        2 * (q * Int.pisanoHoradam 0 b p) := by
    rw [edgeFinset_wheelGraph _ hm,
      Finset.card_union_of_disjoint (disjoint_spokeEdge_rimEdge _ hm),
      Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    ring
  rw [edgeLabelCount_wheelGraph_one b hp2 q hm, hcard] at hsum
  have hpart := card_pisanoLegendreSet_sum 0 b p
  have hmul :
      2 * (q * Int.pisanoHoradam 0 b p) =
        2 * q * ((pisanoLegendreSet 0 b p (-1)).card + (pisanoLegendreSet 0 b p 0).card) +
          2 * q * (pisanoLegendreSet 0 b p 1).card := by
    rw [← hpart]
    ring
  omega

/-- For any `0`-Pisano-Legendre prime `p` relative to `(0, b)` and `q ≥ 1`, `optionFinLabeling` is
a `(0, b)`-Fibonacci-Legendre cordial labeling of
`SimpleGraph.wheelGraph (q * Int.pisanoHoradam 0 b p)` modulo `p`. -/
theorem isFibLegendreCordialLabeling_wheelGraph (b : ℤ) {p q : ℕ}
    (hpl : IsPisanoLegendrePrime 0 b p 0) (hq : 1 ≤ q) :
    IsFibLegendreCordialLabeling
      (SimpleGraph.wheelGraph (q * Int.pisanoHoradam 0 b p)) 0 b p
      (optionFinLabeling (q * Int.pisanoHoradam 0 b p)) := by
  have : Fact p.Prime := ⟨hpl.prime⟩
  have h4 : 4 ≤ Int.pisanoHoradam 0 b p := (even_and_four_le_pisanoHoradam_of_zero hpl).2
  have hm : 3 ≤ q * Int.pisanoHoradam 0 b p := by nlinarith
  rw [isFibLegendreCordialLabeling_iff_of_prime]
  refine ⟨hpl.ne_two, ?_⟩
  rw [edgeLabelCount_wheelGraph_zero b hpl.ne_two q hm,
    edgeLabelCount_wheelGraph_one b hpl.ne_two q hm,
    ← (card_pisanoLegendreSet_one_of_zero hpl).1]
  simp

/-- The wheel graph $W_{q \pi_p(0, b) + 1}$ is a `(0, b)`-Fibonacci-Legendre cordial graph modulo
any `0`-Pisano-Legendre prime `p` relative to `(0, b)` for all `q ≥ 1`. -/
theorem isFibLegendreCordialGraph_wheelGraph (b : ℤ) {p q : ℕ}
    (hpl : IsPisanoLegendrePrime 0 b p 0) (hq : 1 ≤ q) :
    IsFibLegendreCordialGraph
      (SimpleGraph.wheelGraph (q * Int.pisanoHoradam 0 b p)) 0 b p := by
  rw [isFibLegendreCordialGraph_iff]
  exact ⟨SimpleGraph.connected_wheelGraph (q * Int.pisanoHoradam 0 b p),
    ⟨optionFinLabeling (q * Int.pisanoHoradam 0 b p),
      isFibLegendreCordialLabeling_wheelGraph b hpl hq⟩⟩

/-! ### 4. Concrete Intended-Domain Witnesses -/

/-- Concrete Lucas `(2, 1)` witness at `p = 5` (`π_5(2, 1) = 4`, `q = 1`): `SimpleGraph.pathGraph 5`
is a `(2, 1)`-Fibonacci-Legendre cordial graph modulo `5`. -/
theorem isFibLegendreCordialGraph_pathGraph_five_lucas :
    IsFibLegendreCordialGraph (SimpleGraph.pathGraph 5) 2 1 5 := by
  have h := isFibLegendreCordialGraph_pathGraph 2 1 isPisanoLegendrePrime_two_one_five le_rfl
  rwa [one_mul, pisanoHoradam_two_one_five] at h

/-- Concrete classical Fibonacci `(0, 1)` witness at `p = 11` (`π_11(0, 1) = 10`, `q = 1`):
`SimpleGraph.pathGraph 11` is a `(0, 1)`-Fibonacci-Legendre cordial graph modulo `11`. -/
theorem isFibLegendreCordialGraph_pathGraph_eleven_fib :
    IsFibLegendreCordialGraph (SimpleGraph.pathGraph 11) 0 1 11 := by
  have h := isFibLegendreCordialGraph_pathGraph 0 1 isPisanoLegendrePrime_zero_one_eleven le_rfl
  rwa [one_mul, pisanoHoradam_zero_one_eleven] at h

/-- Concrete classical Fibonacci `(0, 1)` witness at `p = 11` (`π_11(0, 1) = 10`, `q = 1`):
the star graph `SimpleGraph.starGraph (none : Option (Fin 10))` of order `11` is a `(0, 1)`-FLC
graph modulo `11`. -/
theorem isFibLegendreCordialGraph_starGraph_ten_fib :
    IsFibLegendreCordialGraph (SimpleGraph.starGraph (none : Option (Fin 10))) 0 1 11 := by
  have h := isFibLegendreCordialGraph_starGraph 1 isPisanoLegendrePrime_zero_one_eleven le_rfl
  rwa [one_mul, pisanoHoradam_zero_one_eleven] at h

/-- Concrete classical Fibonacci `(0, 1)` witness at `p = 11` (`π_11(0, 1) = 10`, `q = 1`):
the wheel graph `SimpleGraph.wheelGraph 10` of order `11` is a `(0, 1)`-FLC graph modulo `11`. -/
theorem isFibLegendreCordialGraph_wheelGraph_ten_fib :
    IsFibLegendreCordialGraph (SimpleGraph.wheelGraph 10) 0 1 11 := by
  have h := isFibLegendreCordialGraph_wheelGraph 1 isPisanoLegendrePrime_zero_one_eleven le_rfl
  rwa [one_mul, pisanoHoradam_zero_one_eleven] at h

end Papers.arxiv_2601_10561
