module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Szyfelbein, Camille Richer,
   "Polylogarithmic Approximation for Covering and Connecting Multi-Interface Networks",
   arXiv:2605.06899, https://arxiv.org/abs/2605.06899. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06899.Connectivity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutations of Section 4 Connectivity Claims on Steiner-Hub Instances (`arXiv:2605.06899`)

Constructs an explicit family of preprocessed `Connectivity` instances
`steinerConnectivityInstance K hK` (`K ≥ 3`, `n = 2K + 2` vertices, `m = 3K` edges, `p = K + 1`
pairwise disjoint terminal groups, `OPT = 3 - 2/K ≥ 1/2`, unique optimal LP value `M = 1`) on
which **every** optimal LP solution `(x, y, 1)` refutes:

* **Lemma 4.2 (`main.tex:391-393`)**: the sampled subgraph `H` connects all terminal groups with
  probability at most `64 (ln (3K))² / K → 0` (`refute_lemma_sampled_subgraph_connects`).
* **Theorem 4.1 (`alg:3`, `main.tex:386-388`)**: Algorithm `alg:3` (with `T = alg3Rounds m`, or
  indeed any `T = O(log m)`) returns a connecting assignment with probability at most
  `64 T² (ln (3K))² / K → 0` (`refute_theorem_alg3_connectivity`).

Also provides concrete non-degenerate joint-hypothesis witnesses for the positive Section 4
results (`connectivity_nonvacuity_witness`) and for the Steiner-hub family
(`steiner_nonvacuity_witness`). See `ConnectivitySpanningRefutations.lean` for refutations of
Lemma 4.4, Lemma 4.5, and the literal `12 ln m · OPT` constant of Lemma 4.6 on spanning instances
(`p = 1, U₁ = V`).

## Main definitions

* `SteinerVertex`, `SteinerIface`, `steinerGraph`, `steinerConnectivityInstance`.
* `steinerOptX`, `steinerOptY`: canonical optimal LP solution achieving `M = 1`.

## Main results

* `steiner_isPreprocessed`, `steiner_lp_optimal`: standing hypotheses and global LP optimality.
* `steiner_sampledSubgraph_connects_prob_le`, `refute_lemma_sampled_subgraph_connects`:
  quantitative and asymptotic refutations of Lemma 4.2 (`main.tex:391-393`).
* `steiner_alg3_connects_prob_le`, `refute_theorem_alg3_connectivity`: quantitative and asymptotic
  refutations of Theorem 4.1 (`alg:3`, `main.tex:386-388`).
* `connectivity_nonvacuity_witness`, `steiner_nonvacuity_witness`: non-degenerate witnesses.
-/

public section

namespace Papers.arxiv_2605_06899

open MeasureTheory ProbabilityTheory

section SteinerConstruction

/-- Vertices of the Steiner-hub counterexample instance `ℐ_K` (`n = 2K + 2`): endpoints `src`,
`dst`, and `K` parallel mid-leaf gadgets `mid j`, `leaf j`. -/
inductive SteinerVertex (K : ℕ) where
  /-- Source terminal `s` of group `U₀ = {s, t}`. -/
  | src : SteinerVertex K
  /-- Sink terminal `t` of group `U₀ = {s, t}`. -/
  | dst : SteinerVertex K
  /-- Steiner hub `w_j` of path `s - w_j - t`, paired with `u_j` in `U_{j+1}`. -/
  | mid (j : Fin K) : SteinerVertex K
  /-- Pendant terminal `u_j` paired with `w_j` in `U_{j+1}`. -/
  | leaf (j : Fin K) : SteinerVertex K
  deriving DecidableEq

/-- Equivalence between `SteinerVertex K` and `Bool ⊕ Fin K ⊕ Fin K`. -/
def steinerVertexEquiv (K : ℕ) : SteinerVertex K ≃ Bool ⊕ Fin K ⊕ Fin K where
  toFun
    | .src => Sum.inl false
    | .dst => Sum.inl true
    | .mid j => Sum.inr (Sum.inl j)
    | .leaf j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl false => .src
    | Sum.inl true => .dst
    | Sum.inr (Sum.inl j) => .mid j
    | Sum.inr (Sum.inr j) => .leaf j
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with (_ | _) | (j | j) <;> rfl

/-- `Fintype` instance for `SteinerVertex K`. -/
instance instFintypeSteinerVertex (K : ℕ) : Fintype (SteinerVertex K) :=
  Fintype.ofEquiv _ (steinerVertexEquiv K).symm

/-- `SteinerVertex K` has cardinality `2K + 2`. -/
theorem card_steinerVertex (K : ℕ) : Fintype.card (SteinerVertex K) = 2 * K + 2 := by
  rw [Fintype.card_congr (steinerVertexEquiv K)]
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
  omega

/-- Interfaces of the Steiner-hub counterexample `ℐ_K` (`3K` distinct interfaces, one per edge). -/
inductive SteinerIface (K : ℕ) where
  /-- Interface `a_j` on edge `s - w_j`. -/
  | leftIface (j : Fin K) : SteinerIface K
  /-- Interface `b_j` on edge `w_j - t`. -/
  | rightIface (j : Fin K) : SteinerIface K
  /-- Interface `d_j` on edge `w_j - u_j`. -/
  | leafIface (j : Fin K) : SteinerIface K
  deriving DecidableEq

/-- Equivalence between `SteinerIface K` and `Fin K ⊕ Fin K ⊕ Fin K`. -/
def steinerIfaceEquiv (K : ℕ) : SteinerIface K ≃ Fin K ⊕ Fin K ⊕ Fin K where
  toFun
    | .leftIface j => Sum.inl j
    | .rightIface j => Sum.inr (Sum.inl j)
    | .leafIface j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl j => .leftIface j
    | Sum.inr (Sum.inl j) => .rightIface j
    | Sum.inr (Sum.inr j) => .leafIface j
  left_inv i := by cases i <;> rfl
  right_inv x := by rcases x with j | (j | j) <;> rfl

/-- `Fintype` instance for `SteinerIface K`. -/
instance instFintypeSteinerIface (K : ℕ) : Fintype (SteinerIface K) :=
  Fintype.ofEquiv _ (steinerIfaceEquiv K).symm

/-- Underlying undirected graph of `ℐ_K`: edges `src ~ mid j`, `mid j ~ dst`, `mid j ~ leaf j`. -/
def steinerGraph (K : ℕ) : SimpleGraph (SteinerVertex K) where
  Adj u v :=
    match u, v with
    | .src, .mid _ => True
    | .mid _, .src => True
    | .mid _, .dst => True
    | .dst, .mid _ => True
    | .mid j, .leaf j' => j = j'
    | .leaf j, .mid j' => j = j'
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp only at h ⊢
    · exact h.symm
    · exact h.symm⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp at h⟩

/-- `steinerGraph K` is connected whenever `1 ≤ K`. -/
theorem steinerGraph_connected {K : ℕ} (hK : 1 ≤ K) : (steinerGraph K).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.src, fun v ↦ ?_⟩
  cases v with
  | src => exact SimpleGraph.Reachable.refl _
  | dst =>
      let j0 : Fin K := ⟨0, by omega⟩
      have h1 : (steinerGraph K).Adj .src (.mid j0) := trivial
      have h2 : (steinerGraph K).Adj (.mid j0) .dst := trivial
      exact h1.reachable.trans h2.reachable
  | mid j => exact (show (steinerGraph K).Adj .src (.mid j) from trivial).reachable
  | leaf j =>
      have h1 : (steinerGraph K).Adj .src (.mid j) := trivial
      have h2 : (steinerGraph K).Adj (.mid j) (.leaf j) := rfl
      exact h1.reachable.trans h2.reachable

/-- `steinerGraph K` has exactly `3 * K` edges (for any `DecidableRel` instance). -/
theorem steinerGraph_edgeFinset_card (K : ℕ) [DecidableRel (steinerGraph K).Adj] :
    (steinerGraph K).edgeFinset.card = 3 * K := by
  let f : Fin K ⊕ Fin K ⊕ Fin K → Sym2 (SteinerVertex K)
    | Sum.inl j => s(.src, .mid j)
    | Sum.inr (Sum.inl j) => s(.mid j, .dst)
    | Sum.inr (Sum.inr j) => s(.mid j, .leaf j)
  have hbij : (steinerGraph K).edgeFinset = Finset.univ.image f := by
    ext e
    refine Sym2.ind (fun u v ↦ ?_) e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hadj
      cases u <;> cases v <;> simp only [steinerGraph] at hadj
      · exact ⟨Sum.inl _, rfl⟩
      · exact ⟨Sum.inr (Sum.inl _), Sym2.eq_swap⟩
      · exact ⟨Sum.inl _, Sym2.eq_swap⟩
      · exact ⟨Sum.inr (Sum.inl _), rfl⟩
      · subst hadj; exact ⟨Sum.inr (Sum.inr _), rfl⟩
      · subst hadj; exact ⟨Sum.inr (Sum.inr _), Sym2.eq_swap⟩
    · rintro ⟨x, hx⟩
      rcases x with j | (j | j)
      · simp only [f, Sym2.eq_iff] at hx
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> trivial
      · simp only [f, Sym2.eq_iff] at hx
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> trivial
      · simp only [f, Sym2.eq_iff] at hx
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hinj : Function.Injective f := by
    intro x y hxy
    rcases x with j | (j | j) <;> rcases y with k | (k | k) <;>
      simp only [f, Sym2.eq_iff, reduceCtorEq, false_and, or_false, and_false,
        true_and, and_true, SteinerVertex.mid.injEq, SteinerVertex.leaf.injEq] at hxy
    · exact congrArg Sum.inl hxy
    · exact congrArg (Sum.inr ∘ Sum.inl) hxy
    · exact congrArg (Sum.inr ∘ Sum.inr) hxy.1
  rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_fin]
  omega

/-- Structural bottleneck of `steinerGraph K`: any subgraph `H ≤ steinerGraph K` in which `src`
reaches `dst` must contain both edges `src ~ mid j` and `mid j ~ dst` for some common `j`. -/
theorem steinerGraph_subgraph_reachable_src_dst {K : ℕ} {H : SimpleGraph (SteinerVertex K)}
    (hle : H ≤ steinerGraph K) (hreach : H.Reachable .src .dst) :
    ∃ j : Fin K, H.Adj .src (.mid j) ∧ H.Adj (.mid j) .dst := by
  classical
  by_contra hno
  push Not at hno
  let S : Finset (SteinerVertex K) := Finset.univ.filter fun v ↦
    match v with
    | .src => True
    | .dst => False
    | .mid j => H.Adj .src (.mid j)
    | .leaf j => H.Adj .src (.mid j)
  have hsrc : SteinerVertex.src ∈ S := by simp [S]
  have hdst : SteinerVertex.dst ∉ S := by simp [S]
  obtain ⟨p⟩ := hreach
  have hwalk : ∀ {u v : SteinerVertex K}, H.Walk u v → u ∈ S → v ∈ S := by
    intro u v w
    induction w with
    | nil => exact id
    | @cons a b c hab _ ih =>
        intro ha
        refine ih ?_
        have hstep : (steinerGraph K).Adj a b := hle hab
        cases a <;> cases b <;> simp only [steinerGraph] at hstep
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hab
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        · exact hsrc
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          exact absurd hab (hno _ ha)
        · subst hstep
          simpa [S] using ha
        · subst hstep
          simpa [S] using ha
  exact hdst (hwalk p hsrc)

/-- Preprocessed `Connectivity` instance `ℐ_K` (`K ≥ 3`, `n = 2K + 2`, `m = 3K`, `p = K + 1`
disjoint terminal groups `U₀ = {s, t}`, `U_{j+1} = {w_j, u_j}`). -/
noncomputable def steinerConnectivityInstance (K : ℕ) (hK : 3 ≤ K) :
    ConnectivityInstance (SteinerVertex K) (SteinerIface K) (Option (Fin K)) where
  graph := steinerGraph K
  connected := steinerGraph_connected (by omega)
  avail v :=
    match v with
    | .src => Finset.univ.image SteinerIface.leftIface
    | .dst => Finset.univ.image SteinerIface.rightIface
    | .mid j => {.leftIface j, .rightIface j, .leafIface j}
    | .leaf j => {.leafIface j}
  edge_avail := by
    intro u v hadj
    cases u <;> cases v <;> simp only [steinerGraph] at hadj
    · rename_i j; exact ⟨.leftIface j, by simp⟩
    · rename_i j; exact ⟨.rightIface j, by simp⟩
    · rename_i j; exact ⟨.leftIface j, by simp⟩
    · rename_i j; exact ⟨.rightIface j, by simp⟩
    · rename_i j _; subst hadj; exact ⟨.leafIface j, by simp⟩
    · rename_i j _; subst hadj; exact ⟨.leafIface j, by simp⟩
  cost i v :=
    match v, i with
    | .src, .leftIface _ => 1 / (2 * (K : ℝ))
    | .dst, .rightIface _ => 1 / (2 * (K : ℝ))
    | .leaf j, .leafIface j' => if j = j' then (1 : ℝ) / 2 else 0
    | .mid j, .leftIface j' => if j = j' then 1 else 0
    | .mid j, .rightIface j' => if j = j' then 1 else 0
    | .mid j, .leafIface j' => if j = j' then 1 - 2 / (K : ℝ) else 0
    | _, _ => 0
  cost_nonneg i v := by
    have hK_ge3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have h12K_nn : (0 : ℝ) ≤ 1 / (2 * (K : ℝ)) := by positivity
    have hsub_nn : (0 : ℝ) ≤ 1 - 2 / (K : ℝ) := by
      have : 2 / (K : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    cases v <;> cases i <;> dsimp only
    all_goals first
      | exact le_rfl
      | exact h12K_nn
      | (split_ifs <;> linarith)
  terminals r :=
    match r with
    | none => {.src, .dst}
    | some j => {.mid j, .leaf j}
  terminals_disjoint := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    cases r₁ <;> cases r₂ <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
    · exact hne rfl
    · rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> cases h
    · rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> cases h
    · rename_i j₁ j₂
      have hj : j₁ ≠ j₂ := fun h ↦ hne (congrArg some h)
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h
      · exact hj (SteinerVertex.mid.inj h)
      · cases h
      · cases h
      · exact hj (SteinerVertex.leaf.inj h)

/-- `steinerConnectivityInstance K hK` has `3 * K` edges (for any `DecidableRel` instance). -/
theorem steinerConnectivityInstance_edgeFinset_card {K : ℕ} (hK : 3 ≤ K)
    [instDec : DecidableRel (steinerConnectivityInstance K hK).graph.Adj] :
    (steinerConnectivityInstance K hK).graph.edgeFinset.card = 3 * K :=
  @steinerGraph_edgeFinset_card K instDec

/-- Canonical optimal LP interface solution `x*` on `ℐ_K` achieving `M = 1`. -/
noncomputable def steinerOptX (K : ℕ) (i : SteinerIface K) (v : SteinerVertex K) : ℝ :=
  match v, i with
  | .mid _, .leftIface _ => 1 / (K : ℝ)
  | .mid _, .rightIface _ => 1 / (K : ℝ)
  | _, _ => 1

/-- Canonical optimal LP edge solution `y*` on `ℐ_K` achieving `M = 1`. -/
noncomputable def steinerOptY (K : ℕ) (e : Sym2 (SteinerVertex K)) : ℝ :=
  Sym2.lift ⟨fun u v ↦
    match u, v with
    | .src, .mid _ => 1 / (K : ℝ)
    | .mid _, .src => 1 / (K : ℝ)
    | .mid _, .dst => 1 / (K : ℝ)
    | .dst, .mid _ => 1 / (K : ℝ)
    | .mid j, .leaf j' => if j = j' then 1 else 0
    | .leaf j, .mid j' => if j = j' then 1 else 0
    | _, _ => 0,
    fun u v ↦ by cases u <;> cases v <;> simp [eq_comm]⟩ e

/-- Available interface intersection on edge `src ~ mid j` is the singleton `{leftIface j}`. -/
private theorem steiner_avail_inter_src_mid {K : ℕ} (hK : 3 ≤ K) (j : Fin K) :
    (steinerConnectivityInstance K hK).avail .src ∩
      (steinerConnectivityInstance K hK).avail (.mid j) = {.leftIface j} := by
  ext i
  simp only [steinerConnectivityInstance, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨k, rfl⟩, h | h | h⟩
    · exact h
    · cases h
    · cases h
  · rintro rfl
    exact ⟨⟨j, rfl⟩, Or.inl rfl⟩

/-- Available interface intersection on edge `mid j ~ dst` is the singleton `{rightIface j}`. -/
private theorem steiner_avail_inter_mid_dst {K : ℕ} (hK : 3 ≤ K) (j : Fin K) :
    (steinerConnectivityInstance K hK).avail (.mid j) ∩
      (steinerConnectivityInstance K hK).avail .dst = {.rightIface j} := by
  ext i
  simp only [steinerConnectivityInstance, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h | h | h, ⟨k, hk⟩⟩
    · rw [← hk] at h; cases h
    · exact h
    · rw [← hk] at h; cases h
  · rintro rfl
    exact ⟨Or.inr (Or.inl rfl), ⟨j, rfl⟩⟩

/-- Available interface intersection on edge `mid j ~ leaf j` is `{leafIface j}`. -/
private theorem steiner_avail_inter_mid_leaf {K : ℕ} (hK : 3 ≤ K) (j : Fin K) :
    (steinerConnectivityInstance K hK).avail (.mid j) ∩
      (steinerConnectivityInstance K hK).avail (.leaf j) = {.leafIface j} := by
  ext i
  simp only [steinerConnectivityInstance, Finset.mem_inter, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨_, rfl⟩; rfl
  · rintro rfl; exact ⟨Or.inr (Or.inr rfl), rfl⟩

/-- Cheap/expensive classification of vertices in `ℐ_K`. -/
private theorem steiner_vertexAvailCost {K : ℕ} (hK : 3 ≤ K) :
    (steinerConnectivityInstance K hK).vertexAvailCost .src = 1 / 2 ∧
    (steinerConnectivityInstance K hK).vertexAvailCost .dst = 1 / 2 ∧
    (∀ j : Fin K, (steinerConnectivityInstance K hK).vertexAvailCost (.leaf j) = 1 / 2) ∧
    (∀ j : Fin K,
      (steinerConnectivityInstance K hK).vertexAvailCost (.mid j) = 3 - 2 / (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(steinerConnectivityInstance K hK).vertexAvailCost_eq_sum]
    change ∑ i ∈ Finset.univ.image SteinerIface.leftIface, _ = _
    rw [Finset.sum_image (fun _ _ _ _ h ↦ SteinerIface.leftIface.inj h)]
    simp only [steinerConnectivityInstance, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hK_pos.ne']
  · rw [(steinerConnectivityInstance K hK).vertexAvailCost_eq_sum]
    change ∑ i ∈ Finset.univ.image SteinerIface.rightIface, _ = _
    rw [Finset.sum_image (fun _ _ _ _ h ↦ SteinerIface.rightIface.inj h)]
    simp only [steinerConnectivityInstance, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hK_pos.ne']
  · intro j
    rw [(steinerConnectivityInstance K hK).vertexAvailCost_eq_sum]
    simp [steinerConnectivityInstance]
  · intro j
    rw [(steinerConnectivityInstance K hK).vertexAvailCost_eq_sum]
    change ∑ i ∈ ({SteinerIface.leftIface j, SteinerIface.rightIface j,
      SteinerIface.leafIface j} : Finset _), _ = _
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [steinerConnectivityInstance, ↓reduceIte]
    ring

/-- Every connecting assignment on `ℐ_K` has max-cost at least `3 - 2/K ≥ 1/2`, hence `ℐ_K` is
a preprocessed `Connectivity` instance. -/
theorem steiner_isPreprocessed {K : ℕ} (hK : 3 ≤ K) :
    (steinerConnectivityInstance K hK).IsPreprocessedConnectivity ∧
      3 - 2 / (K : ℝ) ≤ (steinerConnectivityInstance K hK).connectivityOpt := by
  let cinst := steinerConnectivityInstance K hK
  have hK_ge3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have hopt_ge : 3 - 2 / (K : ℝ) ≤ cinst.connectivityOpt := by
    obtain ⟨act, hconn, hopt⟩ := cinst.exists_optimal_connectingAssignment
    rw [← hopt]
    have hconn_iff := (cinst.isConnectingAssignment_iff act).mp hconn
    have hreach_st : (cinst.activeGraph act).Reachable .src .dst :=
      (connectsTerminals_iff _ _).mp hconn_iff.2 none .src
        (by simp [cinst, steinerConnectivityInstance])
        .dst (by simp [cinst, steinerConnectivityInstance])
    have hle : cinst.activeGraph act ≤ steinerGraph K := fun u v h ↦
      ((cinst.activeGraph_adj act u v).mp h).1
    obtain ⟨j₀, hsm, hmd⟩ := steinerGraph_subgraph_reachable_src_dst hle hreach_st
    have hleft_mem : SteinerIface.leftIface j₀ ∈ act (.mid j₀) := by
      obtain ⟨i, hi⟩ := ((cinst.activeGraph_adj act _ _).mp hsm).2
      have hiu : i ∈ act .src := (Finset.mem_inter.mp hi).1
      have hiv : i ∈ act (.mid j₀) := (Finset.mem_inter.mp hi).2
      have hi_av : i ∈ cinst.avail .src ∩ cinst.avail (.mid j₀) :=
        Finset.mem_inter.mpr ⟨hconn_iff.1.subset _ hiu, hconn_iff.1.subset _ hiv⟩
      rw [steiner_avail_inter_src_mid hK j₀, Finset.mem_singleton] at hi_av
      exact hi_av ▸ hiv
    have hright_mem : SteinerIface.rightIface j₀ ∈ act (.mid j₀) := by
      obtain ⟨i, hi⟩ := ((cinst.activeGraph_adj act _ _).mp hmd).2
      have hiu : i ∈ act (.mid j₀) := (Finset.mem_inter.mp hi).1
      have hiv : i ∈ act .dst := (Finset.mem_inter.mp hi).2
      have hi_av : i ∈ cinst.avail (.mid j₀) ∩ cinst.avail .dst :=
        Finset.mem_inter.mpr ⟨hconn_iff.1.subset _ hiu, hconn_iff.1.subset _ hiv⟩
      rw [steiner_avail_inter_mid_dst hK j₀, Finset.mem_singleton] at hi_av
      exact hi_av ▸ hiu
    have hleaf_mem : SteinerIface.leafIface j₀ ∈ act (.mid j₀) := by
      have hreach_l : (cinst.activeGraph act).Reachable (.leaf j₀) (.mid j₀) :=
        (connectsTerminals_iff _ _).mp hconn_iff.2 (some j₀) (.leaf j₀)
          (by simp [cinst, steinerConnectivityInstance])
          (.mid j₀) (by simp [cinst, steinerConnectivityInstance])
      obtain ⟨p⟩ := hreach_l
      cases p with
      | @cons _ b _ hab _ =>
          have hab' := (cinst.activeGraph_adj act _ _).mp hab
          have hstep : (steinerGraph K).Adj (.leaf j₀) b := hab'.1
          cases b <;> simp only [steinerGraph] at hstep
          subst hstep
          obtain ⟨i, hi⟩ := hab'.2
          have hiu : i ∈ act (.leaf j₀) := (Finset.mem_inter.mp hi).1
          have hiv : i ∈ act (.mid j₀) := (Finset.mem_inter.mp hi).2
          have hi_av : i ∈ cinst.avail (.mid j₀) ∩ cinst.avail (.leaf j₀) :=
            Finset.mem_inter.mpr ⟨hconn_iff.1.subset _ hiv, hconn_iff.1.subset _ hiu⟩
          rw [steiner_avail_inter_mid_leaf hK j₀, Finset.mem_singleton] at hi_av
          exact hi_av ▸ hiv
    have hsub : ({.leftIface j₀, .rightIface j₀, .leafIface j₀} : Finset (SteinerIface K)) ⊆
        act (.mid j₀) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact hleft_mem
      · exact hright_mem
      · exact hleaf_mem
    have hcost_ge : 3 - 2 / (K : ℝ) ≤ cinst.vertexCost act (.mid j₀) := by
      rw [cinst.vertexCost_eq_sum]
      calc 3 - 2 / (K : ℝ)
          = ∑ i ∈ ({.leftIface j₀, .rightIface j₀, .leafIface j₀} : Finset (SteinerIface K)),
              cinst.cost i (.mid j₀) := by
            rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
            simp only [cinst, steinerConnectivityInstance, ↓reduceIte]
            ring
        _ ≤ ∑ i ∈ act (.mid j₀), cinst.cost i (.mid j₀) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ cinst.cost_nonneg i _
    exact hcost_ge.trans (cinst.vertexCost_le_maxCost act (.mid j₀))
  refine ⟨?_, hopt_ge⟩
  rw [cinst.isPreprocessedConnectivity_iff]
  have h12K : 1 / (2 * (K : ℝ)) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h2K_nn : 0 ≤ 2 / (K : ℝ) := by positivity
  refine ⟨fun v i _ ↦ ?_, ?_⟩
  · cases v <;> cases i <;> dsimp only [cinst, steinerConnectivityInstance]
    all_goals first
      | exact zero_le_one
      | exact h12K
      | (split_ifs <;> linarith)
  · have : 2 / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr (by linarith)
    linarith

/-- `(steinerOptX K, steinerOptY K, 1)` is feasible for the preprocessed `Connectivity` LP on `ℐ_K`,
`1` is the global LP optimum, and **every** optimal LP solution `(x, y, 1)` satisfies
`y s(src, mid j) ≤ x (leftIface j) (mid j) ≤ 2/K` and
`y s(mid j, dst) ≤ x (rightIface j) (mid j) ≤ 2/K` for every `j : Fin K`. -/
theorem steiner_lp_optimal {K : ℕ} (hK : 3 ≤ K)
    [DecidableRel (steinerConnectivityInstance K hK).graph.Adj] :
    let cinst := steinerConnectivityInstance K hK
    ConnectivityLPFeasible cinst (steinerOptX K) (steinerOptY K) 1 ∧
    (∀ x y M, ConnectivityLPFeasible cinst x y M → 1 ≤ M) ∧
    (∀ x y, ConnectivityLPFeasible cinst x y 1 → ∀ j : Fin K,
      y s(.src, .mid j) ≤ x (.leftIface j) (.mid j) ∧
      x (.leftIface j) (.mid j) ≤ 2 / (K : ℝ) ∧
      y s(.mid j, .dst) ≤ x (.rightIface j) (.mid j) ∧
      x (.rightIface j) (.mid j) ≤ 2 / (K : ℝ)) := by
  let cinst := steinerConnectivityInstance K hK
  have hK_ge3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith
  have h1K_le1 : 1 / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr (by linarith)
  have hvc := steiner_vertexAvailCost hK
  have hfeas : ConnectivityLPFeasible cinst (steinerOptX K) (steinerOptY K) 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v i _
      cases v <;> cases i <;> simp only [steinerOptX]
      all_goals first | exact ⟨zero_le_one, le_rfl⟩ | exact ⟨by positivity, h1K_le1⟩
    · intro e _
      refine Sym2.ind (fun u v ↦ ?_) e
      cases u <;> cases v <;> simp only [steinerOptY, Sym2.lift_mk]
      all_goals first
        | exact ⟨le_rfl, zero_le_one⟩
        | exact ⟨by positivity, h1K_le1⟩
        | (split_ifs <;> norm_num)
    · intro v
      cases v with
      | src =>
          have : ∑ i ∈ cinst.avail .src, cinst.cost i .src * steinerOptX K i .src = 1 / 2 := by
            calc ∑ i ∈ cinst.avail .src, cinst.cost i .src * steinerOptX K i .src
                = ∑ i ∈ cinst.avail .src, cinst.cost i .src :=
                  Finset.sum_congr rfl fun i _ ↦ by cases i <;> simp [steinerOptX]
              _ = cinst.vertexAvailCost .src := (cinst.vertexAvailCost_eq_sum .src).symm
              _ = 1 / 2 := hvc.1
          linarith
      | dst =>
          have : ∑ i ∈ cinst.avail .dst, cinst.cost i .dst * steinerOptX K i .dst = 1 / 2 := by
            calc ∑ i ∈ cinst.avail .dst, cinst.cost i .dst * steinerOptX K i .dst
                = ∑ i ∈ cinst.avail .dst, cinst.cost i .dst :=
                  Finset.sum_congr rfl fun i _ ↦ by cases i <;> simp [steinerOptX]
              _ = cinst.vertexAvailCost .dst := (cinst.vertexAvailCost_eq_sum .dst).symm
              _ = 1 / 2 := hvc.2.1
          linarith
      | leaf j =>
          have : ∑ i ∈ cinst.avail (.leaf j), cinst.cost i (.leaf j) * steinerOptX K i (.leaf j) =
              1 / 2 := by
            simp [cinst, steinerConnectivityInstance, steinerOptX]
          linarith
      | mid j =>
          change ∑ i ∈ ({SteinerIface.leftIface j, SteinerIface.rightIface j,
            SteinerIface.leafIface j} : Finset _), _ ≤ 1
          rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
          simp only [cinst, steinerConnectivityInstance, steinerOptX, ↓reduceIte]
          have hsum : (1 : ℝ) * (1 / (K : ℝ)) + (1 * (1 / (K : ℝ)) + (1 - 2 / (K : ℝ)) * 1) = 1 :=
            by ring
          linarith
    · intro u v hadj
      have h1K_inv : ((K : ℝ))⁻¹ ≤ 1 := by simpa [one_div] using h1K_le1
      cases u <;> cases v <;> simp only [cinst, steinerConnectivityInstance, steinerGraph] at hadj
      · rw [steiner_avail_inter_src_mid hK, Finset.sum_singleton]
        simpa [steinerOptX, steinerOptY] using h1K_inv
      · rw [Finset.inter_comm, steiner_avail_inter_mid_dst hK, Finset.sum_singleton]
        simpa [steinerOptX, steinerOptY] using h1K_inv
      · rw [Finset.inter_comm, steiner_avail_inter_src_mid hK, Finset.sum_singleton]
        simpa [steinerOptX, steinerOptY] using h1K_inv
      · rw [steiner_avail_inter_mid_dst hK, Finset.sum_singleton]
        simpa [steinerOptX, steinerOptY] using h1K_inv
      · subst hadj
        rw [steiner_avail_inter_mid_leaf hK, Finset.sum_singleton]
        simp [steinerOptX, steinerOptY]
      · subst hadj
        rw [Finset.inter_comm, steiner_avail_inter_mid_leaf hK, Finset.sum_singleton]
        simp [steinerOptX, steinerOptY]
    · intro v hcheap i _
      cases v with
      | src => cases i <;> rfl
      | dst => cases i <;> rfl
      | leaf j => cases i <;> rfl
      | mid j =>
          have hlt : cinst.vertexAvailCost (.mid j) < 1 := (cinst.isCheap_iff _).mp hcheap
          have heq := hvc.2.2.2 j
          have h2K : 2 / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr (by linarith)
          linarith
    · intro v hexp
      cases v with
      | src =>
          have hge : 1 ≤ cinst.vertexAvailCost .src := (cinst.isExpensive_iff _).mp hexp
          linarith [hvc.1]
      | dst =>
          have hge : 1 ≤ cinst.vertexAvailCost .dst := (cinst.isExpensive_iff _).mp hexp
          linarith [hvc.2.1]
      | leaf j =>
          have hge : 1 ≤ cinst.vertexAvailCost (.leaf j) := (cinst.isExpensive_iff _).mp hexp
          linarith [hvc.2.2.1 j]
      | mid j =>
          change 1 ≤ ∑ i ∈ ({SteinerIface.leftIface j, SteinerIface.rightIface j,
            SteinerIface.leafIface j} : Finset _), _
          rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
          simp only [cinst, steinerConnectivityInstance, steinerOptX, ↓reduceIte]
          have hsum : (1 : ℝ) * (1 / (K : ℝ)) + (1 * (1 / (K : ℝ)) + (1 - 2 / (K : ℝ)) * 1) = 1 :=
            by ring
          linarith
    · intro r S hsep
      rw [isTerminalSeparatingCut_iff] at hsep
      have hy_nn : ∀ e : Sym2 (SteinerVertex K), 0 ≤ steinerOptY K e := fun e ↦
        Sym2.ind (fun u v ↦ by
          cases u <;> cases v <;> simp only [steinerOptY, Sym2.lift_mk]
          all_goals first | exact le_rfl | positivity) e
      cases r with
      | some j =>
          simp only [cinst, steinerConnectivityInstance, Finset.mem_insert,
            Finset.mem_singleton] at hsep
          have hcross : s(SteinerVertex.mid j, SteinerVertex.leaf j) ∈ cutEdges cinst.graph S := by
            rw [mem_cutEdges_mk]
            refine ⟨rfl, ?_⟩
            rcases hsep with ⟨⟨u, rfl | rfl, huS⟩, ⟨v, rfl | rfl, hvS⟩⟩
            · exact absurd huS hvS
            · exact Or.inl ⟨huS, hvS⟩
            · exact Or.inr ⟨huS, hvS⟩
            · exact absurd huS hvS
          calc (1 : ℝ) = steinerOptY K s(.mid j, .leaf j) := by simp [steinerOptY]
            _ ≤ ∑ e ∈ cutEdges cinst.graph S, steinerOptY K e :=
                Finset.single_le_sum (fun e _ ↦ hy_nn e) hcross
      | none =>
          simp only [cinst, steinerConnectivityInstance, Finset.mem_insert,
            Finset.mem_singleton] at hsep
          have hsrc_dst : (SteinerVertex.src ∈ S ∧ SteinerVertex.dst ∉ S) ∨
              (SteinerVertex.dst ∈ S ∧ SteinerVertex.src ∉ S) := by
            rcases hsep with ⟨⟨u, rfl | rfl, huS⟩, ⟨v, rfl | rfl, hvS⟩⟩
            · exact absurd huS hvS
            · exact Or.inl ⟨huS, hvS⟩
            · exact Or.inr ⟨huS, hvS⟩
            · exact absurd huS hvS
          have hbound_of : ∀ T : Finset (SteinerVertex K),
              SteinerVertex.src ∈ T → SteinerVertex.dst ∉ T →
              1 ≤ ∑ e ∈ cutEdges cinst.graph T, steinerOptY K e := by
            intro T hsrcT hdstT
            let f : Fin K → Sym2 (SteinerVertex K) := fun j ↦
              if SteinerVertex.mid j ∈ T then s(.mid j, .dst) else s(.src, .mid j)
            have hf_mem : ∀ j : Fin K, f j ∈ cutEdges cinst.graph T := by
              intro j
              by_cases hj : SteinerVertex.mid j ∈ T
              · simp only [f, hj, ↓reduceIte]
                exact (mem_cutEdges_mk cinst.graph T _ _).mpr ⟨trivial, Or.inl ⟨hj, hdstT⟩⟩
              · simp only [f, hj, ↓reduceIte]
                exact (mem_cutEdges_mk cinst.graph T _ _).mpr ⟨trivial, Or.inl ⟨hsrcT, hj⟩⟩
            have hf_val : ∀ j : Fin K, steinerOptY K (f j) = 1 / (K : ℝ) := by
              intro j
              by_cases hj : SteinerVertex.mid j ∈ T <;> simp [f, hj, steinerOptY]
            have hf_inj : Function.Injective f := by
              intro j₁ j₂ heq
              by_cases h1 : SteinerVertex.mid j₁ ∈ T <;>
                by_cases h2 : SteinerVertex.mid j₂ ∈ T <;>
                simp only [f, h1, h2, ↓reduceIte, Sym2.eq_iff, reduceCtorEq, false_and, or_false,
                  and_false, true_and, and_true, SteinerVertex.mid.injEq] at heq
              · exact heq
              · exact heq
            calc (1 : ℝ) = ∑ _j : Fin K, (1 / (K : ℝ)) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  field_simp [hK_pos.ne']
              _ = ∑ j : Fin K, steinerOptY K (f j) := Finset.sum_congr rfl fun j _ ↦ (hf_val j).symm
              _ = ∑ e ∈ Finset.univ.image f, steinerOptY K e := by
                  rw [Finset.sum_image fun a _ b _ h ↦ hf_inj h]
              _ ≤ ∑ e ∈ cutEdges cinst.graph T, steinerOptY K e :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (fun e he ↦ by
                      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
                      exact hf_mem j)
                    fun e _ _ ↦ hy_nn e
          rcases hsrc_dst with ⟨hs, hd⟩ | ⟨hd, hs⟩
          · exact hbound_of S hs hd
          · rw [← cutEdges_compl cinst.graph S]
            exact hbound_of Sᶜ (Finset.mem_compl.mpr hs) (by simp [hd])
  have hmid_cost_eq : ∀ (x : SteinerIface K → SteinerVertex K → ℝ) (j : Fin K),
      ∑ i ∈ cinst.avail (.mid j), cinst.cost i (.mid j) * x i (.mid j) =
        x (.leftIface j) (.mid j) + x (.rightIface j) (.mid j) +
          (1 - 2 / (K : ℝ)) * x (.leafIface j) (.mid j) := by
    intro x j
    change ∑ i ∈ ({SteinerIface.leftIface j, SteinerIface.rightIface j,
      SteinerIface.leafIface j} : Finset _), _ = _
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [cinst, steinerConnectivityInstance, ↓reduceIte, one_mul]
    ring
  have hleaf_x_eq : ∀ (x : SteinerIface K → SteinerVertex K → ℝ)
      (y : Sym2 (SteinerVertex K) → ℝ) (M : ℝ),
      ConnectivityLPFeasible cinst x y M → ∀ j : Fin K, x (.leafIface j) (.mid j) = 1 := by
    intro x y M hLP j
    have hsep : IsTerminalSeparatingCut cinst.terminals (some j) {.leaf j} := by
      rw [isTerminalSeparatingCut_iff]
      exact ⟨⟨.leaf j, by simp [cinst, steinerConnectivityInstance], by simp⟩,
        ⟨.mid j, by simp [cinst, steinerConnectivityInstance], by simp⟩⟩
    have hcut_eq : cutEdges cinst.graph {.leaf j} = {s(.mid j, .leaf j)} := by
      ext e
      refine Sym2.ind (fun u v ↦ ?_) e
      rw [mem_cutEdges_mk, Finset.mem_singleton]
      simp only [Finset.mem_singleton, Sym2.eq_iff]
      cases u <;> cases v <;>
        simp only [cinst, steinerConnectivityInstance, steinerGraph, reduceCtorEq,
          SteinerVertex.leaf.injEq, SteinerVertex.mid.injEq, false_and, not_false_eq_true,
          and_true, false_or, and_self, or_false, and_false, and_congr_left_iff]
      · intro h; subst h; rfl
      · constructor
        · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    have hy1 : 1 ≤ y s(.mid j, .leaf j) := by
      have h := hLP.cut_ge_one (some j) {.leaf j} hsep
      rwa [hcut_eq, Finset.sum_singleton] at h
    have hcov : y s(.mid j, .leaf j) ≤ x (.leafIface j) (.mid j) := by
      have h := hLP.edge_cov (show cinst.graph.Adj (.mid j) (.leaf j) from rfl)
      rw [steiner_avail_inter_mid_leaf hK j, Finset.sum_singleton] at h
      exact h.trans (min_le_left _ _)
    have hle1 : x (.leafIface j) (.mid j) ≤ 1 :=
      (hLP.x_bounds (.mid j) (.leafIface j) (by simp [cinst, steinerConnectivityInstance])).2
    linarith
  have hxy_edges : ∀ (x : SteinerIface K → SteinerVertex K → ℝ)
      (y : Sym2 (SteinerVertex K) → ℝ) (M : ℝ),
      ConnectivityLPFeasible cinst x y M → ∀ j : Fin K,
        y s(.src, .mid j) ≤ x (.leftIface j) (.mid j) ∧
        y s(.mid j, .dst) ≤ x (.rightIface j) (.mid j) := by
    intro x y M hLP j
    refine ⟨?_, ?_⟩
    · have h := hLP.edge_cov (show cinst.graph.Adj .src (.mid j) from trivial)
      rw [steiner_avail_inter_src_mid hK j, Finset.sum_singleton] at h
      exact h.trans (min_le_right _ _)
    · have h := hLP.edge_cov (show cinst.graph.Adj (.mid j) .dst from trivial)
      rw [steiner_avail_inter_mid_dst hK j, Finset.sum_singleton] at h
      exact h.trans (min_le_left _ _)
  have hopt_lb : ∀ x y M, ConnectivityLPFeasible cinst x y M → 1 ≤ M := by
    intro x y M hLP
    have hsep_s : IsTerminalSeparatingCut cinst.terminals none {.src} := by
      rw [isTerminalSeparatingCut_iff]
      exact ⟨⟨.src, by simp [cinst, steinerConnectivityInstance], by simp⟩,
        ⟨.dst, by simp [cinst, steinerConnectivityInstance], by simp⟩⟩
    have hsep_t : IsTerminalSeparatingCut cinst.terminals none {.dst} := by
      rw [isTerminalSeparatingCut_iff]
      exact ⟨⟨.dst, by simp [cinst, steinerConnectivityInstance], by simp⟩,
        ⟨.src, by simp [cinst, steinerConnectivityInstance], by simp⟩⟩
    have hcut_s : cutEdges cinst.graph {.src} =
        Finset.univ.image fun j : Fin K ↦ s(SteinerVertex.src, .mid j) := by
      ext e
      refine Sym2.ind (fun u v ↦ ?_) e
      rw [mem_cutEdges_mk]
      simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff]
      cases u <;> cases v <;> simp [cinst, steinerConnectivityInstance, steinerGraph]
    have hcut_t : cutEdges cinst.graph {.dst} =
        Finset.univ.image fun j : Fin K ↦ s(SteinerVertex.mid j, .dst) := by
      ext e
      refine Sym2.ind (fun u v ↦ ?_) e
      rw [mem_cutEdges_mk]
      simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff]
      cases u <;> cases v <;> simp [cinst, steinerConnectivityInstance, steinerGraph]
    have hsum_left : 1 ≤ ∑ j : Fin K, x (.leftIface j) (.mid j) := by
      have h := hLP.cut_ge_one none {.src} hsep_s
      rw [hcut_s, Finset.sum_image (fun a _ b _ hab ↦ by
        simp only [Sym2.eq_iff, reduceCtorEq, false_and, or_false, true_and,
          SteinerVertex.mid.injEq] at hab
        exact hab)] at h
      exact h.trans (Finset.sum_le_sum fun j _ ↦ (hxy_edges x y M hLP j).1)
    have hsum_right : 1 ≤ ∑ j : Fin K, x (.rightIface j) (.mid j) := by
      have h := hLP.cut_ge_one none {.dst} hsep_t
      rw [hcut_t, Finset.sum_image (fun a _ b _ hab ↦ by
        simp only [Sym2.eq_iff, reduceCtorEq, false_and, or_false, and_true,
          SteinerVertex.mid.injEq] at hab
        exact hab)] at h
      exact h.trans (Finset.sum_le_sum fun j _ ↦ (hxy_edges x y M hLP j).2)
    have hsum_M : (K : ℝ) ≤ (K : ℝ) * M := by
      calc (K : ℝ)
          = 1 + 1 + (K : ℝ) * (1 - 2 / (K : ℝ)) := by field_simp [hK_pos.ne']; ring
        _ ≤ (∑ j : Fin K, x (.leftIface j) (.mid j)) +
              (∑ j : Fin K, x (.rightIface j) (.mid j)) +
              ∑ _j : Fin K, (1 - 2 / (K : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            linarith
        _ = ∑ j : Fin K, (x (.leftIface j) (.mid j) + x (.rightIface j) (.mid j) +
              (1 - 2 / (K : ℝ)) * x (.leafIface j) (.mid j)) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hleaf_x_eq x y M hLP j, mul_one]
        _ = ∑ j : Fin K, ∑ i ∈ cinst.avail (.mid j), cinst.cost i (.mid j) * x i (.mid j) :=
            Finset.sum_congr rfl fun j _ ↦ (hmid_cost_eq x j).symm
        _ ≤ ∑ _j : Fin K, M := Finset.sum_le_sum fun j _ ↦ hLP.cost_le (.mid j)
        _ = (K : ℝ) * M := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  refine ⟨hfeas, hopt_lb, ?_⟩
  intro x y hLP j
  have hxy := hxy_edges x y 1 hLP j
  have hcost := hLP.cost_le (.mid j)
  rw [hmid_cost_eq x j, hleaf_x_eq x y 1 hLP j, mul_one] at hcost
  have hxL_nn : 0 ≤ x (.leftIface j) (.mid j) :=
    (hLP.x_bounds (.mid j) (.leftIface j) (by simp [steinerConnectivityInstance])).1
  have hxR_nn : 0 ≤ x (.rightIface j) (.mid j) :=
    (hLP.x_bounds (.mid j) (.rightIface j) (by simp [steinerConnectivityInstance])).1
  exact ⟨hxy.1, by linarith, hxy.2, by linarith⟩

end SteinerConstruction

section SteinerRefutations

/-- Elementary logarithm growth bound: for every `x > 0` and `c > 0`, `Real.log x ≤ x ^ c / c`. -/
private theorem log_le_rpow_div {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ x ^ c / c := by
  have h1 : Real.log (x ^ c) ≤ x ^ c - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx c)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hc]
  linarith

/-- **Quantitative refutation of Lemma 4.2 (`main.tex:391-393`)**: on `ℐ_K` (`K ≥ 3`, `m = 3K`),
for **every** optimal LP solution `(x, y, 1)`, the sampled subgraph `H` connects all terminal
groups with probability at most `64 (ln (3K))² / K`. -/
theorem steiner_sampledSubgraph_connects_prob_le {K : ℕ} (hK : 3 ≤ K)
    [DecidableRel (steinerConnectivityInstance K hK).graph.Adj]
    {x : SteinerIface K → SteinerVertex K → ℝ} {y : Sym2 (SteinerVertex K) → ℝ}
    (hLP : ConnectivityLPFeasible (steinerConnectivityInstance K hK) x y 1) :
    (thresholdMeasure (Sym2 (SteinerVertex K))).real
      {ω : Sym2 (SteinerVertex K) → ℝ |
        ConnectsTerminals
          (sampledSubgraph (steinerConnectivityInstance K hK).graph y ω)
          (steinerConnectivityInstance K hK).terminals} ≤
      64 * (Real.log ((3 * K : ℕ) : ℝ)) ^ 2 / (K : ℝ) := by
  let cinst := steinerConnectivityInstance K hK
  have hm_eq : cinst.graph.edgeFinset.card = 3 * K :=
    steinerConnectivityInstance_edgeFinset_card hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlog_nn : 0 ≤ Real.log ((3 * K : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ 3 * K)
  have hopt_bounds := (steiner_lp_optimal hK).2.2 x y hLP
  let pathEvent (j : Fin K) : Set (Sym2 (SteinerVertex K) → ℝ) :=
    {ω | ∀ e ∈ ({s(.src, .mid j), s(.mid j, .dst)} : Finset (Sym2 (SteinerVertex K))),
      ω e ≤ edgeSampleProb cinst.graph.edgeFinset.card y e}
  have hsub : {ω : Sym2 (SteinerVertex K) → ℝ |
        ConnectsTerminals (sampledSubgraph cinst.graph y ω) cinst.terminals} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin K)), pathEvent j := by
    intro ω hω
    have hreach : (sampledSubgraph cinst.graph y ω).Reachable .src .dst :=
      (connectsTerminals_iff _ _).mp hω none .src (by simp [cinst, steinerConnectivityInstance])
        .dst (by simp [cinst, steinerConnectivityInstance])
    obtain ⟨j, hsm, hmd⟩ := steinerGraph_subgraph_reachable_src_dst
      (sampledSubgraph_le cinst.graph y ω) hreach
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    refine ⟨j, fun e he ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact ((sampledSubgraph_adj cinst.graph y ω _ _).mp hsm).2
    · exact ((sampledSubgraph_adj cinst.graph y ω _ _).mp hmd).2
  have hpath_prob : ∀ j : Fin K,
      (thresholdMeasure (Sym2 (SteinerVertex K))).real (pathEvent j) ≤
        (8 * Real.log ((3 * K : ℕ) : ℝ) / (K : ℝ)) ^ 2 := by
    intro j
    have he_ne : s(SteinerVertex.src, .mid j) ≠ s(SteinerVertex.mid j, .dst) := by
      simp
    have ha_nn : ∀ e ∈ ({s(SteinerVertex.src, .mid j), s(.mid j, .dst)} : Finset _),
        0 ≤ edgeSampleProb cinst.graph.edgeFinset.card y e := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · have hy0 := (hLP.y_bounds s(.src, .mid j) (SimpleGraph.mem_edgeFinset.mpr trivial)).1
        rw [edgeSampleProb_eq, hm_eq]
        exact le_min zero_le_one (mul_nonneg (by positivity) hy0)
      · have hy0 := (hLP.y_bounds s(.mid j, .dst) (SimpleGraph.mem_edgeFinset.mpr trivial)).1
        rw [edgeSampleProb_eq, hm_eq]
        exact le_min zero_le_one (mul_nonneg (by positivity) hy0)
    rw [thresholdMeasure_real_forall_le _ ha_nn, Finset.prod_pair he_ne]
    have h1 : min 1 (edgeSampleProb cinst.graph.edgeFinset.card y s(.src, .mid j)) ≤
        8 * Real.log ((3 * K : ℕ) : ℝ) / (K : ℝ) := by
      have hy_le : y s(.src, .mid j) ≤ 2 / (K : ℝ) :=
        (hopt_bounds j).1.trans (hopt_bounds j).2.1
      calc min 1 (edgeSampleProb cinst.graph.edgeFinset.card y s(.src, .mid j))
          ≤ edgeSampleProb cinst.graph.edgeFinset.card y s(.src, .mid j) := min_le_right _ _
        _ ≤ 4 * Real.log ((3 * K : ℕ) : ℝ) * y s(.src, .mid j) := by
            rw [edgeSampleProb_eq, hm_eq]; exact min_le_right _ _
        _ ≤ 4 * Real.log ((3 * K : ℕ) : ℝ) * (2 / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left hy_le (by positivity)
        _ = 8 * Real.log ((3 * K : ℕ) : ℝ) / (K : ℝ) := by ring
    have h2 : min 1 (edgeSampleProb cinst.graph.edgeFinset.card y s(.mid j, .dst)) ≤
        8 * Real.log ((3 * K : ℕ) : ℝ) / (K : ℝ) := by
      have hy_le : y s(.mid j, .dst) ≤ 2 / (K : ℝ) :=
        (hopt_bounds j).2.2.1.trans (hopt_bounds j).2.2.2
      calc min 1 (edgeSampleProb cinst.graph.edgeFinset.card y s(.mid j, .dst))
          ≤ edgeSampleProb cinst.graph.edgeFinset.card y s(.mid j, .dst) := min_le_right _ _
        _ ≤ 4 * Real.log ((3 * K : ℕ) : ℝ) * y s(.mid j, .dst) := by
            rw [edgeSampleProb_eq, hm_eq]; exact min_le_right _ _
        _ ≤ 4 * Real.log ((3 * K : ℕ) : ℝ) * (2 / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left hy_le (by positivity)
        _ = 8 * Real.log ((3 * K : ℕ) : ℝ) / (K : ℝ) := by ring
    have h1_nn : 0 ≤ min 1 (edgeSampleProb cinst.graph.edgeFinset.card y s(.src, .mid j)) :=
      le_min zero_le_one (ha_nn _ (Finset.mem_insert_self _ _))
    have h2_nn : 0 ≤ min 1 (edgeSampleProb cinst.graph.edgeFinset.card y s(.mid j, .dst)) :=
      le_min zero_le_one (ha_nn _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    calc min 1 (edgeSampleProb cinst.graph.edgeFinset.card y s(.src, .mid j)) *
          min 1 (edgeSampleProb cinst.graph.edgeFinset.card y s(.mid j, .dst))
        ≤ (8 * Real.log ((3 * K : ℕ) : ℝ) / (K : ℝ)) *
            (8 * Real.log ((3 * K : ℕ) : ℝ) / (K : ℝ)) :=
          mul_le_mul h1 h2 h2_nn (by positivity)
      _ = (8 * Real.log ((3 * K : ℕ) : ℝ) / (K : ℝ)) ^ 2 := by ring
  calc (thresholdMeasure (Sym2 (SteinerVertex K))).real
        {ω | ConnectsTerminals (sampledSubgraph cinst.graph y ω) cinst.terminals}
      ≤ (thresholdMeasure (Sym2 (SteinerVertex K))).real
          (⋃ j ∈ (Finset.univ : Finset (Fin K)), pathEvent j) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin K)),
          (thresholdMeasure (Sym2 (SteinerVertex K))).real (pathEvent j) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin K)),
          (8 * Real.log ((3 * K : ℕ) : ℝ) / (K : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hpath_prob j
    _ = (K : ℝ) * (8 * Real.log ((3 * K : ℕ) : ℝ) / (K : ℝ)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 64 * (Real.log ((3 * K : ℕ) : ℝ)) ^ 2 / (K : ℝ) := by
        field_simp [hK_pos.ne']
        ring

/-- **Quantitative refutation of Theorem 4.1 (`alg:3`, `main.tex:386-388`)**: on `ℐ_K` (`K ≥ 3`,
`m = 3K`), for **every** optimal LP solution `(x, y, 1)` and **any** number of rounds `T : ℕ`,
Algorithm `alg:3` returns a connecting assignment with probability at most
`64 T² (ln (3K))² / K`. -/
theorem steiner_alg3_connects_prob_le {K : ℕ} (hK : 3 ≤ K)
    [DecidableRel (steinerConnectivityInstance K hK).graph.Adj]
    {x : SteinerIface K → SteinerVertex K → ℝ} {y : Sym2 (SteinerVertex K) → ℝ}
    (hLP : ConnectivityLPFeasible (steinerConnectivityInstance K hK) x y 1) (T : ℕ) :
    (multiRoundMeasure T (SteinerIface K)).real
      {ts : Fin T → SteinerIface K → ℝ |
        (steinerConnectivityInstance K hK).IsConnectingAssignment
          (alg3Assignment (steinerConnectivityInstance K hK).toNetworkInstance x ts)} ≤
      64 * (T : ℝ) ^ 2 * (Real.log ((3 * K : ℕ) : ℝ)) ^ 2 / (K : ℝ) := by
  let cinst := steinerConnectivityInstance K hK
  have hm_eq : cinst.graph.edgeFinset.card = 3 * K :=
    steinerConnectivityInstance_edgeFinset_card hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlog_nn : 0 ≤ Real.log ((3 * K : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ 3 * K)
  have hopt_bounds := (steiner_lp_optimal hK).2.2 x y hLP
  set B : ℝ := 8 * Real.log ((3 * K : ℕ) : ℝ) / (K : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  let tripleEvent (p : Fin K × Fin T × Fin T) : Set (Fin T → SteinerIface K → ℝ) :=
    {ts | ts p.2.1 (.leftIface p.1) ≤ B ∧ ts p.2.2 (.rightIface p.1) ≤ B}
  have hsub : {ts : Fin T → SteinerIface K → ℝ |
        cinst.IsConnectingAssignment (alg3Assignment cinst.toNetworkInstance x ts)} ⊆
      ⋃ p ∈ (Finset.univ : Finset (Fin K × Fin T × Fin T)), tripleEvent p := by
    intro ts hts
    have hconn := (cinst.isConnectingAssignment_iff _).mp hts
    have hreach : (cinst.activeGraph (alg3Assignment cinst.toNetworkInstance x ts)).Reachable
        .src .dst :=
      (connectsTerminals_iff _ _).mp hconn.2 none .src
        (by simp [cinst, steinerConnectivityInstance])
        .dst (by simp [cinst, steinerConnectivityInstance])
    have hle : cinst.activeGraph (alg3Assignment cinst.toNetworkInstance x ts) ≤ steinerGraph K :=
      fun u v h ↦ ((cinst.activeGraph_adj _ u v).mp h).1
    obtain ⟨j, hsm, hmd⟩ := steinerGraph_subgraph_reachable_src_dst hle hreach
    have hleft_mem : SteinerIface.leftIface j ∈
        alg3Assignment cinst.toNetworkInstance x ts (.mid j) := by
      obtain ⟨i, hi⟩ := ((cinst.activeGraph_adj _ _ _).mp hsm).2
      have hiu := (Finset.mem_inter.mp hi).1
      have hiv := (Finset.mem_inter.mp hi).2
      have hi_av : i ∈ cinst.avail .src ∩ cinst.avail (.mid j) :=
        Finset.mem_inter.mpr ⟨hconn.1.subset _ hiu, hconn.1.subset _ hiv⟩
      rw [steiner_avail_inter_src_mid hK j, Finset.mem_singleton] at hi_av
      exact hi_av ▸ hiv
    have hright_mem : SteinerIface.rightIface j ∈
        alg3Assignment cinst.toNetworkInstance x ts (.mid j) := by
      obtain ⟨i, hi⟩ := ((cinst.activeGraph_adj _ _ _).mp hmd).2
      have hiu := (Finset.mem_inter.mp hi).1
      have hiv := (Finset.mem_inter.mp hi).2
      have hi_av : i ∈ cinst.avail (.mid j) ∩ cinst.avail .dst :=
        Finset.mem_inter.mpr ⟨hconn.1.subset _ hiu, hconn.1.subset _ hiv⟩
      rw [steiner_avail_inter_mid_dst hK j, Finset.mem_singleton] at hi_av
      exact hi_av ▸ hiu
    obtain ⟨r₁, hr₁⟩ := (mem_alg3Assignment cinst.toNetworkInstance x ts (.mid j) _).mp hleft_mem
    obtain ⟨r₂, hr₂⟩ := (mem_alg3Assignment cinst.toNetworkInstance x ts (.mid j) _).mp hright_mem
    have ht1 : ts r₁ (.leftIface j) ≤ B := by
      have h1 := ((mem_alg3RoundAssignment cinst.toNetworkInstance x (ts r₁) (.mid j) _).mp hr₁).2
      rw [hm_eq] at h1
      have hxle := (hopt_bounds j).2.1
      calc ts r₁ (.leftIface j) ≤ 4 * Real.log ((3 * K : ℕ) : ℝ) * x (.leftIface j) (.mid j) := h1
        _ ≤ 4 * Real.log ((3 * K : ℕ) : ℝ) * (2 / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left hxle (by positivity)
        _ = B := by simp only [B]; ring
    have ht2 : ts r₂ (.rightIface j) ≤ B := by
      have h2 := ((mem_alg3RoundAssignment cinst.toNetworkInstance x (ts r₂) (.mid j) _).mp hr₂).2
      rw [hm_eq] at h2
      have hxle := (hopt_bounds j).2.2.2
      calc ts r₂ (.rightIface j) ≤ 4 * Real.log ((3 * K : ℕ) : ℝ) * x (.rightIface j) (.mid j) := h2
        _ ≤ 4 * Real.log ((3 * K : ℕ) : ℝ) * (2 / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left hxle (by positivity)
        _ = B := by simp only [B]; ring
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    exact ⟨(j, r₁, r₂), ht1, ht2⟩
  have htriple_prob : ∀ p : Fin K × Fin T × Fin T,
      (multiRoundMeasure T (SteinerIface K)).real (tripleEvent p) ≤ B ^ 2 := by
    rintro ⟨j, r₁, r₂⟩
    by_cases heq : r₁ = r₂
    · subst heq
      have hpre_eq : tripleEvent (j, r₁, r₁) = (fun ts : Fin T → SteinerIface K → ℝ ↦ ts r₁) ⁻¹'
          {t : SteinerIface K → ℝ |
            ∀ i ∈ ({SteinerIface.leftIface j, .rightIface j} : Finset _), t i ≤ B} := by
        ext ts
        simp [tripleEvent]
      have hmeas_base : MeasurableSet
          {t : SteinerIface K → ℝ |
            ∀ i ∈ ({SteinerIface.leftIface j, .rightIface j} : Finset _), t i ≤ B} := by
        have h : {t : SteinerIface K → ℝ |
            ∀ i ∈ ({SteinerIface.leftIface j, .rightIface j} : Finset _), t i ≤ B} =
            {t | t (.leftIface j) ≤ B} ∩ {t | t (.rightIface j) ≤ B} := by
          ext t; simp
        rw [h]
        exact (measurableSet_Iic.preimage (measurable_pi_apply _)).inter
          (measurableSet_Iic.preimage (measurable_pi_apply _))
      have hmp : MeasurePreserving (fun ts : Fin T → SteinerIface K → ℝ ↦ ts r₁)
          (multiRoundMeasure T (SteinerIface K)) (thresholdMeasure (SteinerIface K)) := by
        rw [multiRoundMeasure_eq_pi]
        exact measurePreserving_eval (fun _ : Fin T ↦ thresholdMeasure (SteinerIface K)) r₁
      rw [hpre_eq, measureReal_def, hmp.measure_preimage hmeas_base.nullMeasurableSet,
        ← measureReal_def, thresholdMeasure_real_forall_le _ (fun _ _ ↦ hB_nn),
        Finset.prod_pair (by simp)]
      calc min 1 B * min 1 B ≤ B * B :=
            mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min zero_le_one hB_nn) hB_nn
        _ = B ^ 2 := by ring
    · have hpi_eq : tripleEvent (j, r₁, r₂) =
          (({r₁, r₂} : Finset (Fin T)) : Set (Fin T)).pi fun r ↦
            if r = r₁ then {t : SteinerIface K → ℝ | t (.leftIface j) ≤ B}
            else {t : SteinerIface K → ℝ | t (.rightIface j) ≤ B} := by
        ext ts
        simp only [tripleEvent, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩ r (rfl | rfl)
          · simp [h1]
          · simp [Ne.symm heq, h2]
        · intro hall
          refine ⟨?_, ?_⟩
          · simpa using hall r₁ (Or.inl rfl)
          · simpa [Ne.symm heq] using hall r₂ (Or.inr rfl)
      rw [hpi_eq, measureReal_def, multiRoundMeasure_eq_pi, Measure.pi_pi_finset,
        ENNReal.toReal_prod, Finset.prod_pair heq]
      simp only [↓reduceIte, Ne.symm heq]
      have hsingle : ∀ i : SteinerIface K,
          ((thresholdMeasure (SteinerIface K)) {t : SteinerIface K → ℝ | t i ≤ B}).toReal =
            min 1 B := by
        intro i
        have h1 : {t : SteinerIface K → ℝ | t i ≤ B} =
            {t : SteinerIface K → ℝ | ∀ a ∈ ({i} : Finset (SteinerIface K)), t a ≤ B} := by
          ext t; simp
        rw [← measureReal_def, h1, thresholdMeasure_real_forall_le _ (fun _ _ ↦ hB_nn),
          Finset.prod_singleton]
      rw [hsingle (.leftIface j), hsingle (.rightIface j)]
      calc min 1 B * min 1 B ≤ B * B :=
            mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min zero_le_one hB_nn) hB_nn
        _ = B ^ 2 := by ring
  calc (multiRoundMeasure T (SteinerIface K)).real
        {ts | cinst.IsConnectingAssignment (alg3Assignment cinst.toNetworkInstance x ts)}
      ≤ (multiRoundMeasure T (SteinerIface K)).real
          (⋃ p ∈ (Finset.univ : Finset (Fin K × Fin T × Fin T)), tripleEvent p) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin K × Fin T × Fin T)),
          (multiRoundMeasure T (SteinerIface K)).real (tripleEvent p) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin K × Fin T × Fin T)), B ^ 2 :=
        Finset.sum_le_sum fun p _ ↦ htriple_prob p
    _ = ((Fintype.card (Fin K × Fin T × Fin T) : ℕ) : ℝ) * B ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 64 * (T : ℝ) ^ 2 * (Real.log ((3 * K : ℕ) : ℝ)) ^ 2 / (K : ℝ) := by
        simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, B]
        field_simp [hK_pos.ne']
        ring

/-- **Asymptotic refutation of Lemma 4.2 (`main.tex:391-393`)**: for every `ε > 0` and minimum
edge count `m₀`, there exists a preprocessed `Connectivity` instance with `m ≥ m₀` edges and an
optimal LP value `M = 1` (attained by `(steinerOptX K, steinerOptY K)`) such that for **every**
optimal LP solution `(x, y, 1)`, the sampled subgraph `H` connects all terminal groups with
probability at most `ε`. -/
theorem refute_lemma_sampled_subgraph_connects (ε : ℝ) (hε : 0 < ε) (m₀ : ℕ) :
    ∃ (K : ℕ) (hK : 3 ≤ K),
      let cinst := steinerConnectivityInstance K hK
      cinst.IsPreprocessedConnectivity ∧
      (∀ [DecidableRel cinst.graph.Adj],
        m₀ ≤ cinst.graph.edgeFinset.card ∧
        ConnectivityLPFeasible cinst (steinerOptX K) (steinerOptY K) 1 ∧
        (∀ x' y' M', ConnectivityLPFeasible cinst x' y' M' → 1 ≤ M') ∧
        ∀ x y, ConnectivityLPFeasible cinst x y 1 →
          (thresholdMeasure (Sym2 (SteinerVertex K))).real
            {ω | ConnectsTerminals (sampledSubgraph cinst.graph y ω) cinst.terminals} ≤ ε) := by
  let C : ℝ := 12288
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (max (max (m₀ : ℝ) 3) ((C / ε) ^ (2 : ℕ)))
  have hK3 : 3 ≤ K := by
    have : (3 : ℝ) < (K : ℝ) :=
      lt_of_le_of_lt ((le_max_right (m₀ : ℝ) 3).trans (le_max_left _ _)) hK_gt
    exact_mod_cast this.le
  have hKm0 : m₀ ≤ K := by
    have : (m₀ : ℝ) < (K : ℝ) :=
      lt_of_le_of_lt ((le_max_left (m₀ : ℝ) 3).trans (le_max_left _ _)) hK_gt
    exact_mod_cast this.le
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have h3K_pos : (0 : ℝ) < ((3 * K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * K)
  have hlog_le : Real.log ((3 * K : ℕ) : ℝ) ≤ 4 * ((3 * K : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
    have h := log_le_rpow_div h3K_pos (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have hlog_nn : 0 ≤ Real.log ((3 * K : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ 3 * K)
  have hsq : (Real.log ((3 * K : ℕ) : ℝ)) ^ 2 ≤ 16 * ((3 * K : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : (Real.log ((3 * K : ℕ) : ℝ)) ^ 2 ≤ (4 * ((3 * K : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_le 2
    have hpow : (((3 * K : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) =
        ((3 * K : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h3K_pos.le]
      norm_num
    calc (Real.log ((3 * K : ℕ) : ℝ)) ^ 2
        ≤ (4 * ((3 * K : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := h1
      _ = 16 * (((3 * K : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
      _ = 16 * ((3 * K : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by rw [hpow]
  have h3K_sqrt : ((3 * K : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * (K : ℝ) ^ ((1 : ℝ) / 2) := by
    have hcast : ((3 * K : ℕ) : ℝ) = 3 * (K : ℝ) := by push_cast; ring
    rw [hcast, Real.mul_rpow (by norm_num) hK_pos.le]
    have h3 : (3 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
      calc (3 : ℝ) ^ ((1 : ℝ) / 2) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) := by norm_num
        _ = 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hK_pos.le _)
  have hbound_le : 64 * (Real.log ((3 * K : ℕ) : ℝ)) ^ 2 / (K : ℝ) ≤ ε := by
    have hK_split : (K : ℝ) = (K : ℝ) ^ ((1 : ℝ) / 2) * (K : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hK_pos]; norm_num
    have hsqrt_pos : 0 < (K : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hK_pos _
    have hsqrt_gt : C / ε ≤ (K : ℝ) ^ ((1 : ℝ) / 2) := by
      have hgt : (C / ε) ^ (2 : ℕ) ≤ (K : ℝ) :=
        ((le_max_right _ _).trans_lt hK_gt).le
      have h1 := Real.rpow_le_rpow (by positivity) hgt (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      simpa using h1
    have hdiv_le : 2048 / (K : ℝ) ^ ((1 : ℝ) / 2) ≤ ε := by
      rw [div_le_iff₀ hsqrt_pos]
      have hC : C ≤ ε * (K : ℝ) ^ ((1 : ℝ) / 2) := by
        have := (div_le_iff₀ hε).mp hsqrt_gt
        linarith
      linarith
    calc 64 * (Real.log ((3 * K : ℕ) : ℝ)) ^ 2 / (K : ℝ)
        ≤ 64 * (16 * (2 * (K : ℝ) ^ ((1 : ℝ) / 2))) / (K : ℝ) := by gcongr; linarith
      _ = 2048 * (K : ℝ) ^ ((1 : ℝ) / 2) / ((K : ℝ) ^ ((1 : ℝ) / 2) * (K : ℝ) ^ ((1 : ℝ) / 2)) := by
          rw [← hK_split]; ring
      _ = 2048 / (K : ℝ) ^ ((1 : ℝ) / 2) := by field_simp [hsqrt_pos.ne']
      _ ≤ ε := hdiv_le
  refine ⟨K, hK3, (steiner_isPreprocessed hK3).1, ?_⟩
  intro _
  have hopt := steiner_lp_optimal hK3
  have hm_eq : (steinerConnectivityInstance K hK3).graph.edgeFinset.card = 3 * K :=
    steinerConnectivityInstance_edgeFinset_card hK3
  refine ⟨by rw [hm_eq]; omega, hopt.1, hopt.2.1, fun x y hLP ↦ ?_⟩
  exact (steiner_sampledSubgraph_connects_prob_le hK3 hLP).trans hbound_le

/-- **Asymptotic refutation of Theorem 4.1 (`alg:3`, `main.tex:386-388`)**: for every `ε > 0` and
minimum edge count `m₀`, there exists a preprocessed `Connectivity` instance with `m ≥ m₀` edges
and optimal LP value `M = 1` such that for **every** optimal LP solution `(x, y, 1)` and
`T = alg3Rounds m` (`⌈2 ln m / (1 - 1/e)⌉`), Algorithm `alg:3` returns a connecting assignment with
probability at most `ε`. -/
theorem refute_theorem_alg3_connectivity (ε : ℝ) (hε : 0 < ε) (m₀ : ℕ) :
    ∃ (K : ℕ) (hK : 3 ≤ K),
      let cinst := steinerConnectivityInstance K hK
      cinst.IsPreprocessedConnectivity ∧
      (∀ [DecidableRel cinst.graph.Adj],
        let T := alg3Rounds cinst.graph.edgeFinset.card
        m₀ ≤ cinst.graph.edgeFinset.card ∧
        ConnectivityLPFeasible cinst (steinerOptX K) (steinerOptY K) 1 ∧
        (∀ x' y' M', ConnectivityLPFeasible cinst x' y' M' → 1 ≤ M') ∧
        ∀ x y, ConnectivityLPFeasible cinst x y 1 →
          (multiRoundMeasure T (SteinerIface K)).real
            {ts | cinst.IsConnectingAssignment (alg3Assignment cinst.toNetworkInstance x ts)} ≤
            ε) := by
  let C : ℝ := 14000000
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (max (max (m₀ : ℝ) 3) ((C / ε) ^ (2 : ℕ)))
  have hK3 : 3 ≤ K := by
    have : (3 : ℝ) < (K : ℝ) :=
      lt_of_le_of_lt ((le_max_right (m₀ : ℝ) 3).trans (le_max_left _ _)) hK_gt
    exact_mod_cast this.le
  have hKm0 : m₀ ≤ K := by
    have : (m₀ : ℝ) < (K : ℝ) :=
      lt_of_le_of_lt ((le_max_left (m₀ : ℝ) 3).trans (le_max_left _ _)) hK_gt
    exact_mod_cast this.le
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have h3K_pos : (0 : ℝ) < ((3 * K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * K)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((3 * K : ℕ) : ℝ) := by
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h9 : (9 : ℝ) ≤ ((3 * K : ℕ) : ℝ) := by exact_mod_cast (by omega : 9 ≤ 3 * K)
    rw [Real.le_log_iff_exp_le h3K_pos]
    linarith
  have hT_le : (alg3Rounds (3 * K) : ℝ) ≤ 5 * Real.log ((3 * K : ℕ) : ℝ) := by
    rw [alg3Rounds_eq]
    have hden_gt : (1 : ℝ) / 2 < 1 - Real.exp (-1) := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hinv : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith
      linarith
    have hfrac_le : 2 * Real.log ((3 * K : ℕ) : ℝ) / (1 - Real.exp (-1)) ≤
        4 * Real.log ((3 * K : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hceil_lt := Nat.ceil_lt_add_one (a := 2 * Real.log ((3 * K : ℕ) : ℝ) / (1 - Real.exp (-1)))
      (div_nonneg (by linarith) (by linarith))
    linarith
  have hlog_le : Real.log ((3 * K : ℕ) : ℝ) ≤ 8 * ((3 * K : ℕ) : ℝ) ^ ((1 : ℝ) / 8) := by
    have h := log_le_rpow_div h3K_pos (by norm_num : (0 : ℝ) < 1 / 8)
    linarith
  have hpow4 : (Real.log ((3 * K : ℕ) : ℝ)) ^ 4 ≤ 4096 * ((3 * K : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : (Real.log ((3 * K : ℕ) : ℝ)) ^ 4 ≤ (8 * ((3 * K : ℕ) : ℝ) ^ ((1 : ℝ) / 8)) ^ 4 :=
      pow_le_pow_left₀ (by linarith) hlog_le 4
    have hpow : (((3 * K : ℕ) : ℝ) ^ ((1 : ℝ) / 8)) ^ (4 : ℕ) =
        ((3 * K : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h3K_pos.le]
      norm_num
    calc (Real.log ((3 * K : ℕ) : ℝ)) ^ 4
        ≤ (8 * ((3 * K : ℕ) : ℝ) ^ ((1 : ℝ) / 8)) ^ 4 := h1
      _ = 4096 * (((3 * K : ℕ) : ℝ) ^ ((1 : ℝ) / 8)) ^ 4 := by ring
      _ = 4096 * ((3 * K : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by rw [hpow]
  have h3K_sqrt : ((3 * K : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * (K : ℝ) ^ ((1 : ℝ) / 2) := by
    have hcast : ((3 * K : ℕ) : ℝ) = 3 * (K : ℝ) := by push_cast; ring
    rw [hcast, Real.mul_rpow (by norm_num) hK_pos.le]
    have h3 : (3 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
      calc (3 : ℝ) ^ ((1 : ℝ) / 2) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) := by norm_num
        _ = 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hK_pos.le _)
  have hbound_le :
      64 * (alg3Rounds (3 * K) : ℝ) ^ 2 * (Real.log ((3 * K : ℕ) : ℝ)) ^ 2 / (K : ℝ) ≤ ε := by
    have hK_split : (K : ℝ) = (K : ℝ) ^ ((1 : ℝ) / 2) * (K : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hK_pos]; norm_num
    have hsqrt_pos : 0 < (K : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hK_pos _
    have hsqrt_gt : C / ε ≤ (K : ℝ) ^ ((1 : ℝ) / 2) := by
      have hgt : (C / ε) ^ (2 : ℕ) ≤ (K : ℝ) :=
        ((le_max_right _ _).trans_lt hK_gt).le
      have h1 := Real.rpow_le_rpow (by positivity) hgt (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      simpa using h1
    have hT2 : (alg3Rounds (3 * K) : ℝ) ^ 2 ≤ 25 * (Real.log ((3 * K : ℕ) : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hT_le 2
      linarith
    have hnum : 64 * (alg3Rounds (3 * K) : ℝ) ^ 2 * (Real.log ((3 * K : ℕ) : ℝ)) ^ 2 ≤
        C * (K : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : 64 * (alg3Rounds (3 * K) : ℝ) ^ 2 * (Real.log ((3 * K : ℕ) : ℝ)) ^ 2 ≤
          1600 * (Real.log ((3 * K : ℕ) : ℝ)) ^ 4 := by
        have hsq_nn : 0 ≤ (Real.log ((3 * K : ℕ) : ℝ)) ^ 2 := sq_nonneg _
        nlinarith
      have h2 : 1600 * (Real.log ((3 * K : ℕ) : ℝ)) ^ 4 ≤
          1600 * (4096 * (2 * (K : ℝ) ^ ((1 : ℝ) / 2))) := by
        nlinarith [hpow4, h3K_sqrt]
      have h3 : (1600 : ℝ) * (4096 * 2) ≤ C := by norm_num [C]
      nlinarith [hsqrt_pos]
    calc 64 * (alg3Rounds (3 * K) : ℝ) ^ 2 * (Real.log ((3 * K : ℕ) : ℝ)) ^ 2 / (K : ℝ)
        ≤ (C * (K : ℝ) ^ ((1 : ℝ) / 2)) / (K : ℝ) :=
          div_le_div_of_nonneg_right hnum hK_pos.le
      _ = (C * (K : ℝ) ^ ((1 : ℝ) / 2)) / ((K : ℝ) ^ ((1 : ℝ) / 2) * (K : ℝ) ^ ((1 : ℝ) / 2)) := by
          rw [← hK_split]
      _ = C / (K : ℝ) ^ ((1 : ℝ) / 2) := by field_simp [hsqrt_pos.ne']
      _ ≤ ε := by
          rw [div_le_iff₀ hsqrt_pos]
          have := (div_le_iff₀ hε).mp hsqrt_gt
          linarith
  refine ⟨K, hK3, (steiner_isPreprocessed hK3).1, ?_⟩
  intro _
  have hopt := steiner_lp_optimal hK3
  have hm_eq : (steinerConnectivityInstance K hK3).graph.edgeFinset.card = 3 * K :=
    steinerConnectivityInstance_edgeFinset_card hK3
  refine ⟨by rw [hm_eq]; omega, hopt.1, hopt.2.1, fun x y hLP ↦ ?_⟩
  rw [hm_eq]
  exact (steiner_alg3_connects_prob_le hK3 hLP (alg3Rounds (3 * K))).trans hbound_le

/-- **Direct disproof of Lemma 4.2 (`main.tex:391-393`)**: there is no positive lower bound
`c > 0` holding for all sufficiently large preprocessed `Connectivity` instances and globally
optimal LP solutions `(x, y, M)` on the probability that `H` connects all terminal groups. -/
theorem not_lemma_sampled_subgraph_connects :
    ¬ (∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ,
      ∀ (V ι τ : Type) [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
        (cinst : ConnectivityInstance V ι τ) [DecidableRel cinst.graph.Adj],
        cinst.IsPreprocessedConnectivity →
        m₀ ≤ cinst.graph.edgeFinset.card →
        ∀ x y M, ConnectivityLPFeasible cinst x y M →
          (∀ x' y' M', ConnectivityLPFeasible cinst x' y' M' → M ≤ M') →
          c ≤ (thresholdMeasure (Sym2 V)).real
            {ω | ConnectsTerminals (sampledSubgraph cinst.graph y ω) cinst.terminals}) := by
  classical
  rintro ⟨c, hc, m₀, hall⟩
  obtain ⟨K, hK, hpre, hspec⟩ := refute_lemma_sampled_subgraph_connects (c / 2) (by linarith) m₀
  obtain ⟨hm0, hLP, hopt, hprob⟩ := hspec
  have hge := hall (SteinerVertex K) (SteinerIface K) (Option (Fin K))
    (steinerConnectivityInstance K hK) hpre hm0 (steinerOptX K) (steinerOptY K) 1 hLP hopt
  have hle := hprob (steinerOptX K) (steinerOptY K) hLP
  linarith

/-- **Direct disproof of Theorem 4.1 (`alg:3`, `main.tex:386-388`)**: there is no positive lower
bound `c > 0` holding for all sufficiently large preprocessed `Connectivity` instances and
globally optimal LP solutions `(x, y, M)` on the probability that Algorithm `alg:3` returns a
connecting assignment. -/
theorem not_theorem_alg3_connectivity :
    ¬ (∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ,
      ∀ (V ι τ : Type) [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
        (cinst : ConnectivityInstance V ι τ) [DecidableRel cinst.graph.Adj],
        cinst.IsPreprocessedConnectivity →
        m₀ ≤ cinst.graph.edgeFinset.card →
        ∀ x y M, ConnectivityLPFeasible cinst x y M →
          (∀ x' y' M', ConnectivityLPFeasible cinst x' y' M' → M ≤ M') →
          c ≤ (multiRoundMeasure (alg3Rounds cinst.graph.edgeFinset.card) ι).real
            {ts | cinst.IsConnectingAssignment
              (alg3Assignment cinst.toNetworkInstance x ts)}) := by
  classical
  rintro ⟨c, hc, m₀, hall⟩
  obtain ⟨K, hK, hpre, hspec⟩ := refute_theorem_alg3_connectivity (c / 2) (by linarith) m₀
  obtain ⟨hm0, hLP, hopt, hprob⟩ := hspec
  have hge := hall (SteinerVertex K) (SteinerIface K) (Option (Fin K))
    (steinerConnectivityInstance K hK) hpre hm0 (steinerOptX K) (steinerOptY K) 1 hLP hopt
  have hle := hprob (steinerOptX K) (steinerOptY K) hLP
  linarith

end SteinerRefutations

section NonVacuityWitnesses

/-- Concrete non-degenerate joint-hypothesis witness for the Steiner-hub family at `K = 3`
(`8` vertices, `9` edges, `4` disjoint terminal groups, `OPT ≥ 7/3 ≥ 1/2`, optimal LP `M = 1`). -/
theorem steiner_nonvacuity_witness :
    let cinst := steinerConnectivityInstance 3 (le_refl 3)
    Fintype.card (SteinerVertex 3) = 8 ∧
    cinst.IsPreprocessedConnectivity ∧
    ∀ [DecidableRel cinst.graph.Adj],
      cinst.graph.edgeFinset.card = 9 ∧
      ConnectivityLPFeasible cinst (steinerOptX 3) (steinerOptY 3) 1 := by
  refine ⟨by rw [card_steinerVertex], (steiner_isPreprocessed (le_refl 3)).1, ?_⟩
  intro _
  exact ⟨steinerConnectivityInstance_edgeFinset_card (le_refl 3),
    (steiner_lp_optimal (le_refl 3)).1⟩

/-- Concrete non-degenerate spanning-connectivity instance on `K₃` (`3` vertices, `3` edges,
`p = 1`, `U₁ = V`) jointly satisfying all hypotheses of `connectivity_alg3_round_cost_prob`,
`connectivity_alg3_total_cost_prob`, and `connectivity_sampledSubgraph_spanning_prob`. -/
def k3ConnectivityInstance : ConnectivityInstance (Fin 3) (Fin 1) Unit where
  graph := ⊤
  connected := SimpleGraph.connected_top
  avail _ := {0}
  edge_avail _ _ _ := ⟨0, by simp⟩
  cost _ _ := 1
  cost_nonneg _ _ := zero_le_one
  terminals _ := Finset.univ
  terminals_disjoint a b h := absurd (Subsingleton.elim a b) h

/-- Joint non-vacuity witness on `K₃` for the positive Section 4 theorems (`Lemma 4.6`, total
`O(log² m)` cost bound, and the spanning special case of `Lemma 4.2`). -/
theorem connectivity_nonvacuity_witness :
    let cinst := k3ConnectivityInstance
    Fintype.card (Fin 3) = 3 ∧
    cinst.IsPreprocessedConnectivity ∧
    (∃ r₀ : Unit, cinst.terminals r₀ = Finset.univ) ∧
    (1 : ℝ) ≤ 2 * cinst.connectivityOpt ∧
    ∀ [DecidableRel cinst.graph.Adj],
      2 ≤ cinst.graph.edgeFinset.card ∧
      ConnectivityLPFeasible cinst (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) 1 := by
  let cinst := k3ConnectivityInstance
  have hopt_ge1 : (1 : ℝ) ≤ cinst.connectivityOpt := by
    obtain ⟨act, hconn, hopt⟩ := cinst.exists_optimal_connectingAssignment
    rw [← hopt]
    have hconn_iff := (cinst.isConnectingAssignment_iff act).mp hconn
    have hreach : (cinst.activeGraph act).Reachable 0 1 :=
      (connectsTerminals_iff _ _).mp hconn_iff.2 () 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
    obtain ⟨p⟩ := hreach
    cases p with
    | @cons _ b _ hab _ =>
        obtain ⟨i, hi⟩ := ((cinst.activeGraph_adj act _ _).mp hab).2
        have hi0 : i ∈ act 0 := (Finset.mem_inter.mp hi).1
        have hcost : cinst.cost i 0 ≤ cinst.vertexCost act 0 := cinst.cost_le_vertexCost act hi0
        have hle := cinst.vertexCost_le_maxCost act 0
        have h1 : cinst.cost i 0 = 1 := rfl
        linarith
  have hpre : cinst.IsPreprocessedConnectivity := by
    rw [cinst.isPreprocessedConnectivity_iff]
    exact ⟨fun _ _ _ ↦ le_rfl, by linarith⟩
  refine ⟨Fintype.card_fin 3, hpre, ⟨(), rfl⟩, by linarith, ?_⟩
  intro _
  have hLP : ConnectivityLPFeasible cinst (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) 1 := by
    refine ⟨fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩,
      fun v ↦ by simp [cinst, k3ConnectivityInstance],
      fun u v _ ↦ by simp [cinst, k3ConnectivityInstance],
      fun _ _ _ _ ↦ rfl,
      fun v _ ↦ by simp [cinst, k3ConnectivityInstance], ?_⟩
    intro r S hsep
    have hcut_ne : (cutEdges cinst.graph S).Nonempty :=
      (connectsTerminals_iff_forall_cutEdges_nonempty cinst.graph cinst.terminals).mp
        (ConnectsTerminals.of_connected cinst.connected cinst.terminals) r S hsep
    obtain ⟨e, he⟩ := hcut_ne
    exact Finset.single_le_sum (fun _ _ ↦ zero_le_one) he
  have hm_ge2 : 2 ≤ cinst.graph.edgeFinset.card := by
    have hsub : ({s((0 : Fin 3), 1), s((1 : Fin 3), 2)} : Finset (Sym2 (Fin 3))) ⊆
        cinst.graph.edgeFinset := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact SimpleGraph.mem_edgeFinset.mpr (show (0 : Fin 3) ≠ 1 by decide)
      · exact SimpleGraph.mem_edgeFinset.mpr (show (1 : Fin 3) ≠ 2 by decide)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (by decide)] at hcard
    exact hcard
  exact ⟨hm_ge2, hLP⟩

end NonVacuityWitnesses

end Papers.arxiv_2605_06899
