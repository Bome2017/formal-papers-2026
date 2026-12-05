module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leni Aniva, Iori Oikawa, David Dill, Clark
   Barrett, "Nazrin: An Atomic Neural Proof Automation Tactic in Lean 4", arXiv:2602.18767v1,
   https://arxiv.org/abs/2602.18767v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2602_18767.Expr
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Basic

/-!
# Neural Probabilistic Automaton (NPA) and New-Constant Embedding Generation

This module formalizes Section 5.2, Figure 8, and Listing 2 of `arXiv:2602.18767`
(`main.tex`, lines 1101–1226):

- The Neural Probabilistic Automaton state machine (`Mora`, `Mora.adj`, Figure 8,
  `main.tex:1129–1168`), proving DAG acyclicity (`mora_acyclic`) and bounded termination depth
  `≤ 4` (`mora_path_len_le_four`).
- Exact `PMF`-based factored autoregressive tactic distribution (`NPAModel.tacticDist`, reusing
  `Mathlib.Probability.ProbabilityMassFunction.Monad` and `Cslib.Probability.PMF`), with
  normalization (`npa_tacticDist_tsum_one`), branch probability factorization
  (`npa_tacticDist_apply`, `npa_tacticDist_induction`, `npa_tacticDist_rewrite`), and exact
  finite action-space cardinality (`card_npaAction`).
- Soundness of Listing 2's `generate_embeddings` (`main.tex:1182–1190`) using upstream
  `CslibFrontier.Algorithms.Lean.DFS.TopologicalSort`: on any acyclic new-constant type
  dependency graph, every constant is assigned an embedding and every dependency of `c` is
  already embedded strictly before `c` is processed (`generateEmbeddings_deps_ready`).
-/

public section

namespace Papers.arxiv_2602_18767

open Cslib.Algorithms.Lean.DFS

/-! ### Neural Probabilistic Automaton State DAG (Figure 8, `main.tex:1129–1168`) -/

/-- States (morae) of the Neural Probabilistic Automaton in Figure 8 (`main.tex:1129–1168`). -/
inductive Mora : Type
  /-- Initial state selecting the tactic kind (or parameterless tactic / abandon). -/
  | kind
  /-- Premise-selection state for `apply`. -/
  | applyPremise
  /-- Premise-selection state for `induction`. -/
  | inductionPremise
  /-- Free-variable major-premise selection state for `induction`. -/
  | inductionMajor
  /-- Premise-selection state for `rewrite`. -/
  | rewritePremise
  /-- Subexpression locus-selection state for `rewrite`. -/
  | rewriteLocus
  /-- Rewrite direction-selection state (`→` / `←`) for `rewrite`. -/
  | rewriteDir
  /-- Terminal state emitting the generated atomic tactic. -/
  | exit
  deriving DecidableEq, Repr

/-- Directed transition relation of Figure 8's NPA (`main.tex:1142–1159`). -/
@[expose] def Mora.adj : Mora → Mora → Prop
  | .kind, .exit => True
  | .kind, .applyPremise => True
  | .applyPremise, .exit => True
  | .kind, .inductionPremise => True
  | .inductionPremise, .inductionMajor => True
  | .inductionMajor, .exit => True
  | .kind, .rewritePremise => True
  | .rewritePremise, .rewriteLocus => True
  | .rewriteLocus, .rewriteDir => True
  | .rewriteDir, .exit => True
  | _, _ => False

/-- Strictly decreasing topological rank of each NPA state. -/
@[expose] def Mora.rank : Mora → ℕ
  | .kind => 4
  | .rewritePremise => 3
  | .inductionPremise => 2
  | .rewriteLocus => 2
  | .applyPremise => 1
  | .inductionMajor => 1
  | .rewriteDir => 1
  | .exit => 0

/-- Every valid NPA transition strictly decreases `Mora.rank`. -/
theorem mora_adj_rank_lt {u v : Mora} (h : Mora.adj u v) : v.rank < u.rank := by
  cases u <;> cases v <;> simp_all [Mora.adj, Mora.rank]

/-- Transitive reachability in the NPA strictly decreases `Mora.rank`. -/
theorem mora_transGen_rank_lt {u v : Mora} (h : Relation.TransGen Mora.adj u v) :
    v.rank < u.rank := by
  induction h with
  | single hstep => exact mora_adj_rank_lt hstep
  | tail _ hstep ih => exact lt_trans (mora_adj_rank_lt hstep) ih

/-- Figure 8's NPA state transition graph is acyclic. -/
theorem mora_acyclic (m : Mora) : ¬ Relation.TransGen Mora.adj m m :=
  fun h => Nat.lt_irrefl m.rank (mora_transGen_rank_lt h)

/-- Inductive judgment for an `n`-step path in Figure 8's NPA. -/
inductive MoraPath : ℕ → Mora → Mora → Prop
  /-- Zero-step empty path. -/
  | refl (u : Mora) : MoraPath 0 u u
  /-- Single transition prepended to an `n`-step path. -/
  | cons {n : ℕ} {u v w : Mora} (h : Mora.adj u v) (p : MoraPath n v w) :
      MoraPath (n + 1) u w

/-- Every `n`-step path in Figure 8's NPA decreases `Mora.rank` by at least `n`. -/
theorem moraPath_rank_add_le {n : ℕ} {u v : Mora} (p : MoraPath n u v) :
    v.rank + n ≤ u.rank := by
  induction p with
  | refl _ => exact le_rfl
  | cons h _ ih =>
    have hlt := mora_adj_rank_lt h
    omega

/-- Bounded generation depth (`main.tex:1116–1118`): every valid NPA path has length at most `4`. -/
theorem mora_path_len_le_four {n : ℕ} {u v : Mora} (p : MoraPath n u v) : n ≤ 4 := by
  have hle := moraPath_rank_add_le p
  have hmax : u.rank ≤ 4 := by cases u <;> simp [Mora.rank]
  omega

/-! ### Factored `PMF` Tactic Distribution (`main.tex:1110–1168, 1335–1339`) -/

/-- First-stage discrete choice emitted at the NPA `Kind` state (Figure 8). -/
inductive NPAKind : Type
  /-- Parameterless `reduceBeta` tactic. -/
  | reduceBeta
  /-- Special `abandon` action (`main.tex:1144, 1220–1225`). -/
  | abandon
  /-- Parameterized `apply` branch. -/
  | apply
  /-- Parameterized `induction` branch. -/
  | induction
  /-- Parameterized `rewrite` branch. -/
  | rewrite
  deriving DecidableEq, Repr

/-- Output actions produced at the `Exit` state of Figure 8's NPA over finite premise set `P`,
free-variable set `F`, and subexpression locus set `L`. -/
inductive NPAAction (P F L : Type*) : Type _
  /-- Parameterless `reduceBeta`. -/
  | reduceBeta
  /-- Special `abandon` signal. -/
  | abandon
  /-- `apply(p)` for premise `p : P`. -/
  | apply (p : P)
  /-- `induction(p, f)` for premise `p : P` and major free variable `f : F`. -/
  | induction (p : P) (f : F)
  /-- `rewritePos(p, l, dir)` for premise `p : P`, locus `l : L`, direction `dir : Bool`. -/
  | rewrite (p : P) (l : L) (dir : Bool)
  deriving DecidableEq, Repr

/-- Equivalence decomposing `NPAAction P F L` into a finite sum of product spaces. -/
@[expose] def npaActionEquiv (P F L : Type*) :
    NPAAction P F L ≃ Bool ⊕ P ⊕ (P × F) ⊕ (P × L × Bool) where
  toFun
    | .reduceBeta => Sum.inl false
    | .abandon => Sum.inl true
    | .apply p => Sum.inr (Sum.inl p)
    | .induction p f => Sum.inr (Sum.inr (Sum.inl (p, f)))
    | .rewrite p l d => Sum.inr (Sum.inr (Sum.inr (p, l, d)))
  invFun
    | Sum.inl false => .reduceBeta
    | Sum.inl true => .abandon
    | Sum.inr (Sum.inl p) => .apply p
    | Sum.inr (Sum.inr (Sum.inl (p, f))) => .induction p f
    | Sum.inr (Sum.inr (Sum.inr (p, l, d))) => .rewrite p l d
  left_inv a := by cases a <;> rfl
  right_inv x := by
    rcases x with b | p | ⟨p, f⟩ | ⟨p, l, d⟩
    · cases b <;> rfl
    · rfl
    · rfl
    · rfl

instance instFintypeNPAAction {P F L : Type*} [Fintype P] [Fintype F] [Fintype L] :
    Fintype (NPAAction P F L) :=
  Fintype.ofEquiv _ (npaActionEquiv P F L).symm

/-- Exact finite cardinality of Figure 8's NPA output action space (`main.tex:1103–1104`). -/
theorem card_npaAction (P F L : Type*) [Fintype P] [Fintype F] [Fintype L] :
    Fintype.card (NPAAction P F L) =
      2 + Fintype.card P + Fintype.card P * Fintype.card F +
        Fintype.card P * Fintype.card L * 2 := by
  rw [Fintype.card_congr (npaActionEquiv P F L)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, mul_assoc]
  omega

/-- Parameterized Neural Probabilistic Automaton heads (Figure 8, `main.tex:1115–1168, 1335–1339`),
where each non-terminal state defines a categorical `PMF` over its next choice. -/
structure NPAModel (P F L : Type*) : Type _ where
  /-- Distribution at the initial `Kind` state. -/
  kindDist : PMF NPAKind
  /-- Premise distribution at the `Apply` state. -/
  applyPremiseDist : PMF P
  /-- Premise distribution at the `Induction` state. -/
  indPremiseDist : PMF P
  /-- Major free-variable distribution at the `Major` state. -/
  indMajorDist : PMF F
  /-- Premise distribution at the `Rewrite` state. -/
  rwPremiseDist : PMF P
  /-- Subexpression locus distribution at the `Locus` state. -/
  rwLocusDist : PMF L
  /-- Direction distribution at the `Direction` state. -/
  rwDirDist : PMF Bool

/-- Autoregressive probability distribution over finite-length atomic tactics induced by running
`NPAModel` from `Kind` to `Exit` (`main.tex:1115–1127`). -/
noncomputable def NPAModel.tacticDist {P F L : Type*} (m : NPAModel P F L) :
    PMF (NPAAction P F L) :=
  m.kindDist.bind fun
    | .reduceBeta => PMF.pure .reduceBeta
    | .abandon => PMF.pure .abandon
    | .apply => m.applyPremiseDist.bind fun p => PMF.pure (.apply p)
    | .induction =>
      m.indPremiseDist.bind fun p =>
        m.indMajorDist.bind fun f => PMF.pure (.induction p f)
    | .rewrite =>
      m.rwPremiseDist.bind fun p =>
        m.rwLocusDist.bind fun l =>
          m.rwDirDist.bind fun d => PMF.pure (.rewrite p l d)

/-- The NPA output distribution has total probability mass `1`. -/
theorem npa_tacticDist_tsum_one {P F L : Type*} (m : NPAModel P F L) :
    ∑' a : NPAAction P F L, m.tacticDist a = 1 :=
  m.tacticDist.tsum_coe

/-- Finite-sum normalization of the NPA output distribution over finite action spaces. -/
theorem npa_tacticDist_sum_one {P F L : Type*} [Fintype P] [Fintype F] [Fintype L]
    (m : NPAModel P F L) :
    ∑ a : NPAAction P F L, m.tacticDist a = 1 := by
  rw [← tsum_fintype (L := SummationFilter.unconditional _)]
  exact m.tacticDist.tsum_coe

private lemma tsum_npaKind (f : NPAKind → ENNReal) :
    ∑' k : NPAKind, f k =
      f .reduceBeta + f .abandon + f .apply + f .induction + f .rewrite := by
  let inst : Fintype NPAKind :=
    ⟨{.reduceBeta, .abandon, .apply, .induction, .rewrite},
      fun k => by cases k <;> simp⟩
  rw [tsum_fintype (L := SummationFilter.unconditional _)]
  have huniv : @Finset.univ NPAKind inst =
      {.reduceBeta, .abandon, .apply, .induction, .rewrite} := rfl
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ac_rfl

private lemma tsum_ite_eq_mul_left {α : Type*} (a : α) (f : α → ENNReal)
    [∀ x, Decidable (a = x)] :
    (∑' x : α, if a = x then f x else 0) = f a := by
  rw [tsum_eq_single a]
  · simp
  · intro x hx
    simp [Ne.symm hx]

/-- Exact probability of emitting `reduceBeta` under `NPAModel`. -/
theorem npa_tacticDist_reduceBeta {P F L : Type*} (m : NPAModel P F L) :
    m.tacticDist .reduceBeta = m.kindDist .reduceBeta := by
  unfold NPAModel.tacticDist
  rw [PMF.bind_apply, tsum_npaKind]
  simp [PMF.bind_apply, PMF.pure_apply]

/-- Exact probability of emitting `abandon` under `NPAModel`. -/
theorem npa_tacticDist_abandon {P F L : Type*} (m : NPAModel P F L) :
    m.tacticDist .abandon = m.kindDist .abandon := by
  unfold NPAModel.tacticDist
  rw [PMF.bind_apply, tsum_npaKind]
  simp [PMF.bind_apply, PMF.pure_apply]

/-- Factored probability of emitting `apply(p)` under `NPAModel` (`main.tex:1123–1127`). -/
theorem npa_tacticDist_apply {P F L : Type*} (m : NPAModel P F L) (p : P) :
    m.tacticDist (.apply p) = m.kindDist .apply * m.applyPremiseDist p := by
  classical
  unfold NPAModel.tacticDist
  rw [PMF.bind_apply, tsum_npaKind]
  simp only [PMF.bind_apply, PMF.pure_apply, NPAAction.apply.injEq, reduceCtorEq, ↓reduceIte,
    mul_zero, mul_ite, mul_one, tsum_zero, add_zero, zero_add]
  congr 1
  exact tsum_ite_eq_mul_left p m.applyPremiseDist

/-- Factored probability of emitting `induction(p, f)` under `NPAModel` (Figure 8). -/
theorem npa_tacticDist_induction {P F L : Type*} (m : NPAModel P F L) (p : P) (f : F) :
    m.tacticDist (.induction p f) =
      m.kindDist .induction * (m.indPremiseDist p * m.indMajorDist f) := by
  classical
  unfold NPAModel.tacticDist
  rw [PMF.bind_apply, tsum_npaKind]
  simp only [PMF.bind_apply, PMF.pure_apply, NPAAction.induction.injEq, reduceCtorEq, ↓reduceIte,
    mul_zero, mul_ite, mul_one, tsum_zero, add_zero, zero_add]
  have hinner : ∀ a : P, (∑' b : F, if p = a ∧ f = b then m.indMajorDist b else 0) =
      if p = a then m.indMajorDist f else 0 := by
    intro a
    by_cases hpa : p = a
    · subst hpa
      simp only [true_and, ↓reduceIte]
      exact tsum_ite_eq_mul_left f m.indMajorDist
    · simp only [hpa, false_and, ↓reduceIte, tsum_zero]
  simp_rw [hinner, mul_ite, mul_zero]
  congr 1
  exact tsum_ite_eq_mul_left p (fun a => m.indPremiseDist a * m.indMajorDist f)

/-- Factored probability of emitting `rewrite(p, l, d)` under `NPAModel` (Figure 8). -/
theorem npa_tacticDist_rewrite {P F L : Type*} (m : NPAModel P F L) (p : P) (l : L) (d : Bool) :
    m.tacticDist (.rewrite p l d) =
      m.kindDist .rewrite * (m.rwPremiseDist p * (m.rwLocusDist l * m.rwDirDist d)) := by
  classical
  unfold NPAModel.tacticDist
  rw [PMF.bind_apply, tsum_npaKind]
  simp only [PMF.bind_apply, PMF.pure_apply, NPAAction.rewrite.injEq, reduceCtorEq, ↓reduceIte,
    mul_zero, mul_ite, mul_one, tsum_zero, add_zero, zero_add]
  have h1 : ∀ (a : P) (b : L),
      (∑' c : Bool, if p = a ∧ l = b ∧ d = c then m.rwDirDist c else 0) =
        if p = a ∧ l = b then m.rwDirDist d else 0 := by
    intro a b
    by_cases hab : p = a ∧ l = b
    · rcases hab with ⟨rfl, rfl⟩
      simp only [true_and, ↓reduceIte]
      exact tsum_ite_eq_mul_left d m.rwDirDist
    · simp only [hab, ↓reduceIte]
      have hz : ∀ c : Bool, (if p = a ∧ l = b ∧ d = c then m.rwDirDist c else 0) = 0 := by
        intro c
        exact ite_eq_right_iff.mpr (fun ⟨hp, hl, _⟩ => False.elim (hab ⟨hp, hl⟩))
      simp only [hz, tsum_zero]
  have h2 : ∀ a : P,
      (∑' b : L, if p = a ∧ l = b then m.rwLocusDist b * m.rwDirDist d else 0) =
        if p = a then m.rwLocusDist l * m.rwDirDist d else 0 := by
    intro a
    by_cases hpa : p = a
    · subst hpa
      simp only [true_and, ↓reduceIte]
      exact tsum_ite_eq_mul_left l (fun b => m.rwLocusDist b * m.rwDirDist d)
    · simp only [hpa, false_and, ↓reduceIte, tsum_zero]
  simp_rw [h1, mul_ite, mul_zero, h2, mul_ite, mul_zero]
  congr 1
  exact tsum_ite_eq_mul_left p (fun a => m.rwPremiseDist a * (m.rwLocusDist l * m.rwDirDist d))

/-! ### `generate_embeddings` Topological Sort Soundness (Listing 2, `main.tex:1182–1190`) -/

/-- Run Listing 2's embedding-generation loop over a given list `order` of new constants
(`main.tex:1182–1190`): each constant `c` computes its embedding from the current table
`emb` via `computeEmb emb c` (`model.fixed_point(model.core(ExprGraph(type_of(c))))`). -/
@[expose] def runGenerateEmbeddings {V Emb : Type*} [DecidableEq V]
    (emb₀ : V → Option Emb) (computeEmb : (V → Option Emb) → V → Emb) :
    List V → (V → Option Emb)
  | [] => emb₀
  | c :: cs =>
    let emb' := Function.update emb₀ c (some (computeEmb emb₀ c))
    runGenerateEmbeddings emb' computeEmb cs

private lemma runGenerateEmbeddings_append {V Emb : Type*} [DecidableEq V]
    (emb₀ : V → Option Emb) (computeEmb : (V → Option Emb) → V → Emb) (l₁ l₂ : List V) :
    runGenerateEmbeddings emb₀ computeEmb (l₁ ++ l₂) =
      runGenerateEmbeddings (runGenerateEmbeddings emb₀ computeEmb l₁) computeEmb l₂ := by
  induction l₁ generalizing emb₀ with
  | nil => rfl
  | cons c cs ih => exact ih _

private lemma runGenerateEmbeddings_isSome_of_init {V Emb : Type*} [DecidableEq V]
    {emb₀ : V → Option Emb} {computeEmb : (V → Option Emb) → V → Emb} {l : List V} {v : V}
    (h : (emb₀ v).isSome = true) :
    (runGenerateEmbeddings emb₀ computeEmb l v).isSome = true := by
  induction l generalizing emb₀ with
  | nil => exact h
  | cons c cs ih =>
    apply ih
    by_cases hvc : v = c
    · subst hvc; simp [Function.update_self]
    · simp [Function.update_of_ne hvc, h]

private lemma runGenerateEmbeddings_isSome_of_mem {V Emb : Type*} [DecidableEq V]
    (emb₀ : V → Option Emb) (computeEmb : (V → Option Emb) → V → Emb) {l : List V} {v : V}
    (hv : v ∈ l) :
    (runGenerateEmbeddings emb₀ computeEmb l v).isSome = true := by
  induction l generalizing emb₀ with
  | nil => cases hv
  | cons c cs ih =>
    rcases List.mem_cons.mp hv with rfl | hrest
    · simp only [runGenerateEmbeddings]
      apply runGenerateEmbeddings_isSome_of_init
      rw [Function.update_self]; rfl
    · exact ih _ hrest

/-- Full Listing 2 procedure (`main.tex:1182–1190`): topologically sort all new constants
`V` according to dependency adjacency `usedBy` (where `Edge usedBy d c` means `c`'s type
depends on `d`) using `Cslib.Algorithms.Lean.DFS.topologicalSort`, then generate embeddings
in topological order. -/
noncomputable def generateEmbeddingsOrder {V : Type*} [Fintype V] [DecidableEq V]
    (usedBy : V → List V) : List V :=
  topologicalSort usedBy Finset.univ.toList

/-- **Listing 2 Soundness Theorem (`main.tex:1182–1190`)**: when the new-constant type
dependency graph `usedBy` is acyclic:
1. `generateEmbeddingsOrder usedBy` is a valid topological order (`IsTopologicalOrder`);
2. every new constant `v : V` receives a computed embedding;
3. whenever `generateEmbeddingsOrder usedBy = pref ++ c :: suf`, every dependency `d` with
   `Edge usedBy d c` already has a defined embedding in `runGenerateEmbeddings emb₀ computeEmb pref`
   before `c` is processed. -/
theorem generateEmbeddings_deps_ready {V Emb : Type*} [Fintype V] [DecidableEq V]
    (usedBy : V → List V) (hacyc : Relation.Acyclic (Edge usedBy))
    (emb₀ : V → Option Emb) (computeEmb : (V → Option Emb) → V → Emb) :
    IsTopologicalOrder usedBy (generateEmbeddingsOrder usedBy) ∧
      (∀ v : V, (runGenerateEmbeddings emb₀ computeEmb
        (generateEmbeddingsOrder usedBy) v).isSome = true) ∧
      (∀ (pref suf : List V) (c d : V),
        generateEmbeddingsOrder usedBy = pref ++ c :: suf →
        Edge usedBy d c →
        (runGenerateEmbeddings emb₀ computeEmb pref d).isSome = true) := by
  have hvs : ∀ v : V, v ∈ Finset.univ.toList := fun v => Finset.mem_toList.mpr (Finset.mem_univ v)
  have htopo : IsTopologicalOrder usedBy (generateEmbeddingsOrder usedBy) :=
    (isTopologicalOrder_topologicalSort_iff hvs).mpr hacyc
  refine ⟨htopo, ?_, ?_⟩
  · intro v
    exact runGenerateEmbeddings_isSome_of_mem emb₀ computeEmb (htopo.mem v)
  · intro pref suf c d hsplit hedge
    have hsub : List.Sublist [d, c] (pref ++ c :: suf) := hsplit ▸ htopo.sublist d c hedge
    have hnodup : (pref ++ c :: suf).Nodup := hsplit ▸ htopo.nodup
    have hd_mem : d ∈ pref := by
      have hne : d ≠ c := fun heq => by
        subst heq; exact hacyc.irrefl d (Relation.TransGen.single hedge)
      have hnot_suf : c ∉ suf := by
        have hnd := (List.nodup_append.mp hnodup).2.1
        exact (List.nodup_cons.mp hnd).1
      rcases List.sublist_append_iff.mp hsub with ⟨l₁, l₂, happ, h1, h2⟩
      cases l₁ with
      | nil =>
        simp only [List.nil_append] at happ
        rw [← happ] at h2
        cases h2 with
        | cons _ hrest =>
          have hc_suf : c ∈ suf := hrest.subset (by simp)
          exact absurd hc_suf hnot_suf
        | cons_cons _ _ =>
          exact absurd rfl hne
      | cons a l₁' =>
        cases l₁' with
        | nil =>
          simp only [List.singleton_append] at happ
          have hda : d = a := (List.cons.inj happ).1
          subst hda
          exact h1.subset List.mem_cons_self
        | cons b l₁'' =>
          have hda : d = a := (List.cons.inj happ).1
          subst hda
          exact h1.subset List.mem_cons_self
    exact runGenerateEmbeddings_isSome_of_mem emb₀ computeEmb hd_mem

/-! ### Unconditional Non-Degenerate Witnesses -/

/-- Concrete non-degenerate NPA instance over `Fin 3` premises, `Fin 2` free variables, and
`Fin 4` loci using `Cslib.Probability.PMF.uniformOfFintype`. -/
noncomputable def witnessNPAModel : NPAModel (Fin 3) (Fin 2) (Fin 4) where
  kindDist := PMF.pure .rewrite
  applyPremiseDist := Cslib.Probability.PMF.uniformOfFintype (Fin 3)
  indPremiseDist := Cslib.Probability.PMF.uniformOfFintype (Fin 3)
  indMajorDist := Cslib.Probability.PMF.uniformOfFintype (Fin 2)
  rwPremiseDist := Cslib.Probability.PMF.uniformOfFintype (Fin 3)
  rwLocusDist := Cslib.Probability.PMF.uniformOfFintype (Fin 4)
  rwDirDist := Cslib.Probability.PMF.uniformOfFintype Bool

/-- Non-vacuity witness for `NPAModel`: action space has exact cardinality `35` and
`witnessNPAModel.tacticDist` sums to `1` with exact probability `1 / 24` on `rewrite`. -/
theorem witness_npa_nonvacuity :
    Fintype.card (NPAAction (Fin 3) (Fin 2) (Fin 4)) = 35 ∧
      (∑ a : NPAAction (Fin 3) (Fin 2) (Fin 4), witnessNPAModel.tacticDist a) = 1 ∧
      witnessNPAModel.tacticDist
        (.rewrite ⟨0, by omega⟩ ⟨0, by omega⟩ false) = (24 : ENNReal)⁻¹ := by
  refine ⟨?_, npa_tacticDist_sum_one witnessNPAModel, ?_⟩
  · rw [card_npaAction]; simp
  · rw [npa_tacticDist_rewrite]
    simp only [witnessNPAModel, PMF.pure_apply_self, one_mul,
      Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_ofNat]
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num

/-- Concrete 4-constant diamond dependency DAG (`0 → 1, 0 → 2, 1 → 3, 2 → 3`) witnessing
Listing 2 (`generate_embeddings`). -/
@[expose] def diamondDeps : Fin 4 → List (Fin 4)
  | ⟨0, _⟩ => [⟨1, by omega⟩, ⟨2, by omega⟩]
  | ⟨1, _⟩ => [⟨3, by omega⟩]
  | ⟨2, _⟩ => [⟨3, by omega⟩]
  | ⟨3, _⟩ => []

/-- Unconditional non-vacuity witness for `generateEmbeddings_deps_ready` on a 4-constant DAG. -/
theorem witness_generateEmbeddings_diamond :
    Relation.Acyclic (Edge diamondDeps) ∧
      IsTopologicalOrder diamondDeps (generateEmbeddingsOrder diamondDeps) := by
  have hlt : ∀ u v : Fin 4, Edge diamondDeps u v → u.val < v.val := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [Edge, diamondDeps]
  have htrans : ∀ u v : Fin 4, Relation.TransGen (Edge diamondDeps) u v → u.val < v.val := by
    intro u v h
    induction h with
    | single e => exact hlt _ _ e
    | tail _ e ih => exact lt_trans ih (hlt _ _ e)
  have hacyc : Relation.Acyclic (Edge diamondDeps) :=
    ⟨fun u hu => Nat.lt_irrefl u.val (htrans u u hu)⟩
  exact ⟨hacyc, (generateEmbeddings_deps_ready diamondDeps hacyc
    (fun _ => none) (fun _ v => v.val)).1⟩

end Papers.arxiv_2602_18767
