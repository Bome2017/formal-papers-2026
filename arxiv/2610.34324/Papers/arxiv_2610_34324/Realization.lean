module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Vishnu Narayanan,
   "Optimal solution ranks in the Max-Cut semidefinite relaxation", arXiv:2610.34324,
   https://arxiv.org/abs/2610.34324. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34324.Kneser
public import Papers.arxiv_2610_34324.Pendant
public import Papers.arxiv_2610_34324.Wheel

/-!
# Realizing Every Admissible Max-Cut SDP Rank and Extremality of `r_BP(n)`

Formalization of Section 5 (`\label{sec:proofs}`, "Realizing every rank") and the main realization
results from Section 1 (`\label{thm:every}` and `\label{cor:extremal}`, lines 108–115 and 348–364)
of Bhardwaj and Narayanan (`arXiv:2610.34324`):

1. **Fin-order transport and pendant-leaf realization (`MaxCut.relabelFinGraph`,
   `MaxCut.realizeFromBase`)**:
   Transporting a `SimpleGraph (Fin m)` along an equality `h : m = n` via `(finCongr h).symm`
   preserves connectedness, `WeightedGraph.ofSimpleGraph` (up to `WeightedGraph.reindex`),
   uniqueness of optimal SDP solutions, matrix rank, and `optRank`. Combining this with
   `SimpleGraph.attachPendantLeaves` extends any base connected simple graph on `n₀` vertices with
   a unique rank-`r` optimum to every order `n ≥ n₀`.
2. **Realizing every admissible rank**:
   `MaxCut.exists_connected_simpleGraph_isUniqueOpt_rank` proves that for every `1 ≤ n` and
   `1 ≤ r ≤ rbp n`, there exists a connected simple graph on `Fin n` whose Max-Cut SDP relaxation
   has a unique optimal solution of rank `r`, dispatching on `K₁` (`r = 1`), `K₃` (`r = 2`), the
   six-vertex wheel (`r = 3`), and the Kneser graph `K(r + 1, 2)` (`4 ≤ r`).
3. **Extremality of the Barvinok–Pataki bound**:
   `MaxCut.max_optRank_connected_simpleGraph_eq_rbp`, `MaxCut.max_optRank_simpleGraph_eq_rbp`,
   `MaxCut.max_optRank_weightedGraph_eq_rbp`, and `MaxCut.extremal_optRank_eq_rbp` establish that
   for every `1 ≤ n`, the maximum optimal rank over connected unweighted graphs, all unweighted
   graphs, and all nonnegative real weighted graphs on `Fin n` all equal `rbp n`.
4. **Non-vacuity sanity witnesses**:
   Concrete realizations and exact evaluations at orders `n = 1` (`rbp 1 = 1`), `n = 6`
   (`rbp 6 = 3`, realized by the six-vertex wheel and also ranks `1, 2, 3`), and `n = 10`
   (`rbp 10 = 4`, realized by the Petersen graph `K(5, 2)` and also ranks `1..4`).

## Main declarations

* `MaxCut.relabelFinGraph`, `MaxCut.relabelFinGraphIso`, `MaxCut.connected_relabelFinGraph_iff`,
  `MaxCut.ofSimpleGraph_relabelFinGraph`, `MaxCut.isUniqueOpt_relabelFinGraph_iff`,
  `MaxCut.optRank_relabelFinGraph`, `MaxCut.realizeFromBase`.
* `MaxCut.exists_connected_simpleGraph_isUniqueOpt_rank`,
  `MaxCut.exists_connected_simpleGraph_isUniqueOpt_rank_classical`: Theorem `\label{thm:every}`.
* `MaxCut.bddAbove_optRank_connected_simpleGraph`, `MaxCut.bddAbove_optRank_simpleGraph`,
  `MaxCut.bddAbove_optRank_weightedGraph`, `MaxCut.max_optRank_connected_simpleGraph_eq_rbp`,
  `MaxCut.max_optRank_simpleGraph_eq_rbp`, `MaxCut.max_optRank_weightedGraph_eq_rbp`,
  `MaxCut.extremal_optRank_eq_rbp`: Corollary `\label{cor:extremal}`.
* `MaxCut.realization_witness_one`, `MaxCut.realization_witness_six`,
  `MaxCut.realization_witness_ten`: concrete non-vacuity and multi-rank witnesses.

## Source correspondence

Corresponds to `kneser.tex`, Section 1 (lines 108–115) and
Section 5 (`\label{sec:proofs}`, lines 348–364): `\label{thm:every}` and `\label{cor:extremal}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace MaxCut

open Matrix

/-! ### 1. Transport along `Fin` equalities and pendant-leaf realization -/

/-- Transport a simple graph on `Fin m` along an equality `h : m = n`. -/
def relabelFinGraph {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m)) : SimpleGraph (Fin n) :=
  G.comap (finCongr h).symm

/-- Definitional equation for `MaxCut.relabelFinGraph`. -/
theorem relabelFinGraph_def {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m)) :
    relabelFinGraph h G = G.comap (finCongr h).symm :=
  rfl

@[simp, grind =]
theorem relabelFinGraph_adj {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m)) (u v : Fin n) :
    (relabelFinGraph h G).Adj u v ↔ G.Adj ((finCongr h).symm u) ((finCongr h).symm v) :=
  Iff.rfl

/-- Graph isomorphism `G ≃g relabelFinGraph h G` induced by `finCongr h`. -/
def relabelFinGraphIso {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m)) :
    G ≃g relabelFinGraph h G where
  toEquiv := finCongr h
  map_rel_iff' {u v} := by simp

/-- Definitional equation for `MaxCut.relabelFinGraphIso`. -/
theorem relabelFinGraphIso_def {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m)) :
    (relabelFinGraphIso h G).toEquiv = finCongr h :=
  rfl

@[simp, grind =]
theorem relabelFinGraphIso_apply {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m)) (u : Fin m) :
    relabelFinGraphIso h G u = finCongr h u :=
  rfl

@[simp, grind =]
theorem relabelFinGraphIso_symm_apply {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m))
    (u : Fin n) :
    (relabelFinGraphIso h G).symm u = (finCongr h).symm u :=
  rfl

/-- Relabeling along `h : m = n` preserves graph connectedness. -/
@[simp]
theorem connected_relabelFinGraph_iff {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m)) :
    (relabelFinGraph h G).Connected ↔ G.Connected :=
  (relabelFinGraphIso h G).connected_iff.symm

/-- `WeightedGraph.ofSimpleGraph` commutes with `relabelFinGraph h` via `WeightedGraph.reindex`
along `finCongr h`. -/
theorem ofSimpleGraph_relabelFinGraph {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel (relabelFinGraph h G).Adj] :
    WeightedGraph.ofSimpleGraph (relabelFinGraph h G) =
      (WeightedGraph.ofSimpleGraph G).reindex (finCongr h) :=
  (WeightedGraph.reindex_ofSimpleGraph_iso (relabelFinGraphIso h G)).symm

/-- Relabeling along `h : m = n` preserves unique optimality via `Matrix.reindex` along
`finCongr h`. -/
theorem isUniqueOpt_relabelFinGraph_iff {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel (relabelFinGraph h G).Adj]
    (X : Matrix (Fin m) (Fin m) ℝ) :
    (WeightedGraph.ofSimpleGraph (relabelFinGraph h G)).IsUniqueOpt
        (X.reindex (finCongr h) (finCongr h)) ↔
      (WeightedGraph.ofSimpleGraph G).IsUniqueOpt X := by
  rw [ofSimpleGraph_relabelFinGraph h G, WeightedGraph.isUniqueOpt_reindex]

/-- Relabeling along `h : m = n` preserves `optRank`. -/
theorem optRank_relabelFinGraph {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel (relabelFinGraph h G).Adj] :
    (WeightedGraph.ofSimpleGraph (relabelFinGraph h G)).optRank =
      (WeightedGraph.ofSimpleGraph G).optRank := by
  rw [ofSimpleGraph_relabelFinGraph h G, WeightedGraph.optRank_reindex]

/-- Extend a connected simple graph `G₀` on `1 ≤ n₀` vertices having a unique optimal Max-Cut SDP
solution `X₀` and optimal rank `r` to any order `n ≥ n₀` by attaching `n - n₀` pendant leaves
and relabeling `Fin (n₀ + (n - n₀))` to `Fin n`. -/
theorem realizeFromBase {n₀ r : ℕ} (hn₀ : 1 ≤ n₀) (G₀ : SimpleGraph (Fin n₀))
    [d₀ : DecidableRel G₀.Adj] (hconn : G₀.Connected) {X₀ : Matrix (Fin n₀) (Fin n₀) ℝ}
    (huniq : (WeightedGraph.ofSimpleGraph G₀).IsUniqueOpt X₀)
    (hrk : (WeightedGraph.ofSimpleGraph G₀).optRank = r) {n : ℕ} (hle : n₀ ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ),
      G.Connected ∧ ∀ [DecidableRel G.Adj],
        (WeightedGraph.ofSimpleGraph G).IsUniqueOpt X ∧
        X.rank = r ∧
        (WeightedGraph.ofSimpleGraph G).optRank = r := by
  let v₀ : Fin n₀ := ⟨0, hn₀⟩
  let k : ℕ := n - n₀
  have hadd : n₀ + k = n := Nat.add_sub_cancel' hle
  let G₁ : SimpleGraph (Fin (n₀ + k)) := G₀.attachPendantLeaves v₀ k
  let d₁ : DecidableRel G₁.Adj := Classical.decRel G₁.Adj
  have huniq₁_ex :
      ∃ X₁, (@WeightedGraph.ofSimpleGraph (Fin (n₀ + k)) G₁ d₁).IsUniqueOpt X₁ :=
    @WeightedGraph.exists_isUniqueOpt_ofSimpleGraph_attachPendantLeaves n₀ G₀ v₀ k d₀ d₁
      ⟨X₀, huniq⟩
  obtain ⟨X₁, huniq₁⟩ := huniq₁_ex
  have hrk₁ : (@WeightedGraph.ofSimpleGraph (Fin (n₀ + k)) G₁ d₁).optRank = r := by
    rw [@WeightedGraph.optRank_ofSimpleGraph_attachPendantLeaves n₀ G₀ v₀ k d₀ d₁, hrk]
  have hX₁_rk : X₁.rank = r :=
    ((@WeightedGraph.ofSimpleGraph (Fin (n₀ + k)) G₁ d₁).optRank_eq_of_isUniqueOpt
      huniq₁).symm.trans hrk₁
  refine ⟨relabelFinGraph hadd G₁, X₁.reindex (finCongr hadd) (finCongr hadd),
    (connected_relabelFinGraph_iff hadd G₁).mpr (hconn.attachPendantLeaves v₀ k), ?_⟩
  intro inst
  have huniq_re :
      (@WeightedGraph.ofSimpleGraph (Fin n) (relabelFinGraph hadd G₁) inst).IsUniqueOpt
        (X₁.reindex (finCongr hadd) (finCongr hadd)) :=
    (@isUniqueOpt_relabelFinGraph_iff (n₀ + k) n hadd G₁ d₁ inst X₁).mpr huniq₁
  have hrk_re :
      (@WeightedGraph.ofSimpleGraph (Fin n) (relabelFinGraph hadd G₁) inst).optRank = r := by
    rw [@optRank_relabelFinGraph (n₀ + k) n hadd G₁ d₁ inst, hrk₁]
  exact ⟨huniq_re, by simpa using hX₁_rk, hrk_re⟩

/-! ### 2. Realizing every admissible rank -/

/-- **Main realization theorem**: for every `1 ≤ n` and every `1 ≤ r ≤ rbp n`,
there is a connected unweighted simple graph `G` on `Fin n` whose Max-Cut semidefinite relaxation
has a unique optimal solution `X` of rank `r` (and hence `optRank = r`), independent of the
`DecidableRel G.Adj` instance. -/
theorem exists_connected_simpleGraph_isUniqueOpt_rank {n r : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hrbp : r ≤ rbp n) :
    ∃ (G : SimpleGraph (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ),
      G.Connected ∧ ∀ [DecidableRel G.Adj],
        (WeightedGraph.ofSimpleGraph G).IsUniqueOpt X ∧
        X.rank = r ∧
        (WeightedGraph.ofSimpleGraph G).optRank = r := by
  have htri : r * (r + 1) / 2 ≤ n := le_rbp_iff.mp hrbp
  rcases Nat.lt_trichotomy r 2 with hr1 | rfl | hr2
  · have hr_eq : r = 1 := by omega
    subst hr_eq
    obtain ⟨huniq, hrk, _, hconn⟩ := isUniqueOpt_completeGraph_one
    exact realizeFromBase (by omega) (⊤ : SimpleGraph (Fin 1)) hconn huniq hrk hn
  · obtain ⟨huniq, _, hrk, _, hconn⟩ := completeGraph_three_spec
    have hle : 3 ≤ n := by
      have h3 : 2 * (2 + 1) / 2 = 3 := by decide
      omega
    exact realizeFromBase (by omega) (⊤ : SimpleGraph (Fin 3)) hconn huniq hrk hle
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr2) with rfl | hr4
    · obtain ⟨huniq, _, hrk, _, hconn⟩ := wheelGraph6_spec
      have hle : 6 ≤ n := by
        have h6 : 3 * (3 + 1) / 2 = 6 := by decide
        omega
      exact realizeFromBase (by omega) SimpleGraph.wheelGraph6 hconn huniq hrk hle
    · have hm : 5 ≤ r + 1 := by omega
      obtain ⟨hconn, huniq, _, hrk, _⟩ := kneser_spec hm
      have hch : (r + 1).choose 2 = r * (r + 1) / 2 := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]
      have hn₀ : 1 ≤ (r + 1).choose 2 := by
        rw [hch]
        exact Nat.div_pos (by nlinarith) (by decide)
      have hle : (r + 1).choose 2 ≤ n := hch ▸ htri
      have hrk' : (WeightedGraph.ofSimpleGraph (kneserGraphFin (r + 1))).optRank = r := by
        simpa using hrk
      exact realizeFromBase hn₀ (kneserGraphFin (r + 1)) hconn huniq hrk' hle

/-- Variant of `MaxCut.exists_connected_simpleGraph_isUniqueOpt_rank` using `Classical.decRel`. -/
theorem exists_connected_simpleGraph_isUniqueOpt_rank_classical {n r : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hrbp : r ≤ rbp n) :
    ∃ (G : SimpleGraph (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ),
      G.Connected ∧
        (@WeightedGraph.ofSimpleGraph (Fin n) G (Classical.decRel G.Adj)).IsUniqueOpt X ∧
        X.rank = r ∧
        (@WeightedGraph.ofSimpleGraph (Fin n) G (Classical.decRel G.Adj)).optRank = r := by
  obtain ⟨G, X, hconn, hspec⟩ := exists_connected_simpleGraph_isUniqueOpt_rank hn hr hrbp
  exact ⟨G, X, hconn, @hspec (Classical.decRel G.Adj)⟩

/-! ### 3. Extremality of `rbp n` across graph classes -/

private lemma sSup_eq_of_mem_of_forall_le {S : Set ℕ} {m : ℕ}
    (hmem : m ∈ S) (hub : ∀ r ∈ S, r ≤ m) :
    sSup S = m ∧ BddAbove S ∧ m ∈ S :=
  ⟨le_antisymm (csSup_le ⟨m, hmem⟩ hub) (le_csSup ⟨m, hub⟩ hmem), ⟨m, hub⟩, hmem⟩

/-- For any simple graph `G` on `Fin n`, `(WeightedGraph.ofSimpleGraph G).optRank = r` holds for
all `DecidableRel G.Adj` instances iff it holds for `Classical.decRel G.Adj`. -/
theorem forall_decidable_optRank_eq_iff_classical {n r : ℕ} (G : SimpleGraph (Fin n)) :
    (∀ [DecidableRel G.Adj], (WeightedGraph.ofSimpleGraph G).optRank = r) ↔
      (@WeightedGraph.ofSimpleGraph (Fin n) G (Classical.decRel G.Adj)).optRank = r := by
  refine ⟨fun h ↦ @h (Classical.decRel G.Adj), fun h inst ↦ ?_⟩
  rw [WeightedGraph.ofSimpleGraph_congr_decidable G inst (Classical.decRel G.Adj)]
  exact h

/-- The set of optimal ranks of weighted graphs on `Fin n` is bounded above by `rbp n`. -/
theorem bddAbove_optRank_weightedGraph (n : ℕ) :
    BddAbove {r : ℕ | ∃ G : WeightedGraph (Fin n), G.optRank = r} :=
  ⟨rbp n, by rintro _ ⟨G, rfl⟩; exact G.optRank_le_rbp⟩

/-- The set of optimal ranks of simple graphs on `Fin n` is bounded above by `rbp n`. -/
theorem bddAbove_optRank_simpleGraph (n : ℕ) :
    BddAbove {r : ℕ | ∃ G : SimpleGraph (Fin n),
      ∀ [DecidableRel G.Adj], (WeightedGraph.ofSimpleGraph G).optRank = r} :=
  ⟨rbp n, by
    rintro r ⟨G, hG⟩
    rw [← (forall_decidable_optRank_eq_iff_classical G).mp hG]
    exact (@WeightedGraph.ofSimpleGraph (Fin n) G (Classical.decRel G.Adj)).optRank_le_rbp⟩

/-- The set of optimal ranks of connected simple graphs on `Fin n` is bounded above by `rbp n`. -/
theorem bddAbove_optRank_connected_simpleGraph (n : ℕ) :
    BddAbove {r : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧
      ∀ [DecidableRel G.Adj], (WeightedGraph.ofSimpleGraph G).optRank = r} :=
  ⟨rbp n, by
    rintro r ⟨G, _, hG⟩
    rw [← (forall_decidable_optRank_eq_iff_classical G).mp hG]
    exact (@WeightedGraph.ofSimpleGraph (Fin n) G (Classical.decRel G.Adj)).optRank_le_rbp⟩

/-- **Extremality over connected unweighted graphs**: for `1 ≤ n`, the
maximum of `optRank` over connected simple graphs on `Fin n` equals `rbp n`, with `BddAbove` and
attainment. -/
theorem max_optRank_connected_simpleGraph_eq_rbp {n : ℕ} (hn : 1 ≤ n) :
    let S : Set ℕ :=
      {r : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧
        ∀ [DecidableRel G.Adj], (WeightedGraph.ofSimpleGraph G).optRank = r}
    sSup S = rbp n ∧ BddAbove S ∧ rbp n ∈ S := by
  obtain ⟨G, _, hconn, hspec⟩ :=
    exists_connected_simpleGraph_isUniqueOpt_rank hn (one_le_rbp hn) le_rfl
  refine sSup_eq_of_mem_of_forall_le ⟨G, hconn, fun {_} ↦ hspec.2.2⟩ ?_
  rintro r ⟨H, _, hH⟩
  rw [← (forall_decidable_optRank_eq_iff_classical H).mp hH]
  exact (@WeightedGraph.ofSimpleGraph (Fin n) H (Classical.decRel H.Adj)).optRank_le_rbp

/-- **Extremality over all unweighted graphs**: for `1 ≤ n`, the
maximum of `optRank` over all simple graphs on `Fin n` equals `rbp n`, with `BddAbove` and
attainment. -/
theorem max_optRank_simpleGraph_eq_rbp {n : ℕ} (hn : 1 ≤ n) :
    let S : Set ℕ :=
      {r : ℕ | ∃ G : SimpleGraph (Fin n),
        ∀ [DecidableRel G.Adj], (WeightedGraph.ofSimpleGraph G).optRank = r}
    sSup S = rbp n ∧ BddAbove S ∧ rbp n ∈ S := by
  obtain ⟨G, _, hG⟩ := (max_optRank_connected_simpleGraph_eq_rbp hn).2.2
  refine sSup_eq_of_mem_of_forall_le ⟨G, hG⟩ ?_
  rintro r ⟨H, hH⟩
  rw [← (forall_decidable_optRank_eq_iff_classical H).mp hH]
  exact (@WeightedGraph.ofSimpleGraph (Fin n) H (Classical.decRel H.Adj)).optRank_le_rbp

/-- **Extremality over all weighted graphs**: for `1 ≤ n`, the maximum
of `optRank` over all nonnegative real weighted graphs on `Fin n` equals `rbp n`, with `BddAbove`
and attainment. -/
theorem max_optRank_weightedGraph_eq_rbp {n : ℕ} (hn : 1 ≤ n) :
    let S : Set ℕ := {r : ℕ | ∃ G : WeightedGraph (Fin n), G.optRank = r}
    sSup S = rbp n ∧ BddAbove S ∧ rbp n ∈ S := by
  obtain ⟨G, hG⟩ := (max_optRank_simpleGraph_eq_rbp hn).2.2
  refine sSup_eq_of_mem_of_forall_le
    ⟨@WeightedGraph.ofSimpleGraph (Fin n) G (Classical.decRel G.Adj),
      (forall_decidable_optRank_eq_iff_classical G).mp hG⟩ ?_
  rintro _ ⟨H, rfl⟩
  exact H.optRank_le_rbp

/-- **Extremal rank corollary**: for every `1 ≤ n`, the supremum of
`optRank` equals `rbp n` (with boundedness above and attainment) across all three graph classes:
connected simple graphs, all simple graphs, and all weighted graphs on `Fin n`. -/
theorem extremal_optRank_eq_rbp {n : ℕ} (hn : 1 ≤ n) :
    let S_conn : Set ℕ :=
      {r : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧
        ∀ [DecidableRel G.Adj], (WeightedGraph.ofSimpleGraph G).optRank = r}
    let S_simple : Set ℕ :=
      {r : ℕ | ∃ G : SimpleGraph (Fin n),
        ∀ [DecidableRel G.Adj], (WeightedGraph.ofSimpleGraph G).optRank = r}
    let S_weighted : Set ℕ := {r : ℕ | ∃ G : WeightedGraph (Fin n), G.optRank = r}
    (sSup S_conn = rbp n ∧ BddAbove S_conn ∧ rbp n ∈ S_conn) ∧
      (sSup S_simple = rbp n ∧ BddAbove S_simple ∧ rbp n ∈ S_simple) ∧
      (sSup S_weighted = rbp n ∧ BddAbove S_weighted ∧ rbp n ∈ S_weighted) :=
  ⟨max_optRank_connected_simpleGraph_eq_rbp hn,
    max_optRank_simpleGraph_eq_rbp hn,
    max_optRank_weightedGraph_eq_rbp hn⟩

/-! ### 4. Concrete non-vacuity and multi-rank witnesses -/

/-- Non-vacuity witness at `n = 1`: `rbp 1 = 1`, `K₁` attains `optRank = 1` with unique optimum `1`,
and the extremal rank over connected simple graphs on `Fin 1` is `1`. -/
theorem realization_witness_one :
    rbp 1 = 1 ∧
      (⊤ : SimpleGraph (Fin 1)).Connected ∧
      (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 1))).IsUniqueOpt 1 ∧
      (WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 1))).optRank = 1 ∧
      sSup {r : ℕ | ∃ G : SimpleGraph (Fin 1), G.Connected ∧
        ∀ [DecidableRel G.Adj], (WeightedGraph.ofSimpleGraph G).optRank = r} = 1 := by
  have hrbp : rbp 1 = 1 := by simpa using rbp_choose_two (by decide : 1 ≤ 2)
  obtain ⟨huniq, hrk, _, hconn⟩ := isUniqueOpt_completeGraph_one
  have hmax := (max_optRank_connected_simpleGraph_eq_rbp (by decide : 1 ≤ 1)).1
  rw [hrbp] at hmax
  exact ⟨hrbp, hconn, huniq, hrk, hmax⟩

/-- Non-vacuity witness at `n = 6`: `rbp 6 = 3`, `SimpleGraph.wheelGraph6` realizes the unique
rank-`3` optimum, every rank `r ∈ {1, 2, 3}` is realized by a connected simple graph on `Fin 6`
with a unique optimum, and the extremal rank on `Fin 6` is `3`. -/
theorem realization_witness_six :
    rbp 6 = 3 ∧
      SimpleGraph.wheelGraph6.Connected ∧
      (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).IsUniqueOpt wheelOpt ∧
      (WeightedGraph.ofSimpleGraph SimpleGraph.wheelGraph6).optRank = 3 ∧
      (∀ r ∈ ({1, 2, 3} : Set ℕ),
        ∃ (G : SimpleGraph (Fin 6)) (X : Matrix (Fin 6) (Fin 6) ℝ),
          G.Connected ∧ ∀ [DecidableRel G.Adj],
            (WeightedGraph.ofSimpleGraph G).IsUniqueOpt X ∧
            X.rank = r ∧
            (WeightedGraph.ofSimpleGraph G).optRank = r) ∧
      sSup {r : ℕ | ∃ G : SimpleGraph (Fin 6), G.Connected ∧
        ∀ [DecidableRel G.Adj], (WeightedGraph.ofSimpleGraph G).optRank = r} = 3 := by
  have hrbp : rbp 6 = 3 := by simpa using rbp_choose_two (by decide : 1 ≤ 4)
  obtain ⟨huniq, _, hrk, _, hconn⟩ := wheelGraph6_spec
  have hmax := (max_optRank_connected_simpleGraph_eq_rbp (by decide : 1 ≤ 6)).1
  rw [hrbp] at hmax
  refine ⟨hrbp, hconn, huniq, hrk, fun r hr ↦ ?_, hmax⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl <;>
    exact exists_connected_simpleGraph_isUniqueOpt_rank (by decide) (by decide) (by omega)

/-- Non-vacuity witness at `n = 10`: `rbp 10 = 4`, the Petersen graph `K(5, 2)` relabeled onto
`Fin 10` realizes the unique rank-`4` optimum, every rank `r ∈ {1, 2, 3, 4}` is realized by a
connected simple graph on `Fin 10` with a unique optimum, and the extremal rank on `Fin 10`
is `4`. -/
theorem realization_witness_ten :
    rbp 10 = 4 ∧
      (∃ (G : SimpleGraph (Fin 10)) (X : Matrix (Fin 10) (Fin 10) ℝ),
        G.Connected ∧ ∀ [DecidableRel G.Adj],
          (WeightedGraph.ofSimpleGraph G).IsUniqueOpt X ∧
          X.rank = 4 ∧
          (WeightedGraph.ofSimpleGraph G).optRank = 4) ∧
      (∀ r ∈ ({1, 2, 3, 4} : Set ℕ),
        ∃ (G : SimpleGraph (Fin 10)) (X : Matrix (Fin 10) (Fin 10) ℝ),
          G.Connected ∧ ∀ [DecidableRel G.Adj],
            (WeightedGraph.ofSimpleGraph G).IsUniqueOpt X ∧
            X.rank = r ∧
            (WeightedGraph.ofSimpleGraph G).optRank = r) ∧
      sSup {r : ℕ | ∃ G : SimpleGraph (Fin 10), G.Connected ∧
        ∀ [DecidableRel G.Adj], (WeightedGraph.ofSimpleGraph G).optRank = r} = 4 := by
  have hrbp : rbp 10 = 4 := by simpa using rbp_choose_two (by decide : 1 ≤ 5)
  have h10 : (5 : ℕ).choose 2 = 10 := by decide
  obtain ⟨hconn5, huniq5, hrk5, _, _⟩ := kneser_spec (by decide : 5 ≤ 5)
  have hmax := (max_optRank_connected_simpleGraph_eq_rbp (by decide : 1 ≤ 10)).1
  rw [hrbp] at hmax
  refine ⟨hrbp, ?_, fun r hr ↦ ?_, hmax⟩
  · refine ⟨relabelFinGraph h10 (kneserGraphFin 5),
      (kneserOptMatrix 5).reindex (finCongr h10) (finCongr h10),
      (connected_relabelFinGraph_iff h10 (kneserGraphFin 5)).mpr hconn5, ?_⟩
    intro inst
    have huniq_re :=
      (@isUniqueOpt_relabelFinGraph_iff (Nat.choose 5 2) 10 h10 (kneserGraphFin 5)
        (instDecidableRelKneserGraphFinAdj 5) inst (kneserOptMatrix 5)).mpr huniq5
    exact ⟨huniq_re, by simpa using hrk5,
      by rw [(WeightedGraph.ofSimpleGraph _).optRank_eq_of_isUniqueOpt huniq_re]; simpa using hrk5⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact exists_connected_simpleGraph_isUniqueOpt_rank (by decide) (by decide) (by omega)

end MaxCut
