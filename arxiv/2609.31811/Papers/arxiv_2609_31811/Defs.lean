module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Fairfax-Ball, "The stacking number of
   a tree", arXiv:2609.31811 (v2), https://arxiv.org/abs/2609.31811. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphPebbling.Defs
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic

/-!
# Configurations, the Estimator, and Branch Messages

This module formalizes Section 1 (Introduction), Section 2 (Configurations and the estimator),
and the core recursive definitions of Section 3 (Branch messages and rooted stackability) of
John Fairfax-Ball, *"The stacking number of a tree"* (`arXiv:2609.31811v2`).

All definitions are built on canonical upstream `SimpleGraph` and `GraphPebbling` carriers:
- `SimpleGraph V` and `SimpleGraph.IsTree` from `Mathlib.Combinatorics.SimpleGraph.Acyclic`;
- `SimpleGraph.dist` from `Mathlib.Combinatorics.SimpleGraph.Metric`;
- `SimpleGraph.edgeSide` ($B_{v \mid p}$ / $T_{u \mid v}$) from
  `TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide`;
- `SimpleGraph.pebblingSize`, `SimpleGraph.pebblingSingleStack`, `SimpleGraph.pebblingMove`,
  `SimpleGraph.PebblingStep`, and `SimpleGraph.PebblingSteps` from
  `PaperLib.Combinatorics.GraphPebbling.Defs`.
-/

public section

namespace Papers.arxiv_2609_31811

open SimpleGraph Finset

variable {V : Type*}

/-! ## Section 1 & 2: Configurations, legal moves, and stacking -/

/-- The support $\mathrm{supp}(C) = \{v \in V : C(v) > 0\}$ of a pebbling configuration
$C : V \to \mathbb{N}$ as a finite set (`main.tex:110`). -/
noncomputable def configSupp [Fintype V] (C : V → ℕ) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ 0 < C v

lemma configSupp_def [Fintype V] (C : V → ℕ) :
    configSupp C = by classical exact Finset.univ.filter fun v ↦ 0 < C v := by rfl

@[simp]
theorem mem_configSupp [Fintype V] {C : V → ℕ} {v : V} :
    v ∈ configSupp C ↔ 0 < C v := by
  classical simp [configSupp]

/-- A configuration $C$ is *stacked at $r$* when $\mathrm{supp}(C) = \{r\}$ (`main.tex:117–118`). -/
def IsStackedAt (C : V → ℕ) (r : V) : Prop :=
  0 < C r ∧ ∀ v : V, v ≠ r → C v = 0

lemma isStackedAt_def (C : V → ℕ) (r : V) :
    IsStackedAt C r = (0 < C r ∧ ∀ v : V, v ≠ r → C v = 0) := by rfl

theorem isStackedAt_iff {C : V → ℕ} {r : V} :
    IsStackedAt C r ↔ 0 < C r ∧ ∀ v : V, v ≠ r → C v = 0 := by rfl

theorem isStackedAt_iff_configSupp_eq_singleton [Fintype V] {C : V → ℕ} {r : V} :
    IsStackedAt C r ↔ configSupp C = {r} := by
  classical
  rw [isStackedAt_iff, Finset.ext_iff]
  constructor
  · rintro ⟨hr, hne⟩ v
    rw [mem_configSupp, Finset.mem_singleton]
    constructor
    · intro hv
      by_contra hvr
      have h0 := hne v hvr
      omega
    · rintro rfl
      exact hr
  · intro h
    refine ⟨mem_configSupp.mp ((h r).mpr (Finset.mem_singleton_self r)), fun v hvr ↦ ?_⟩
    by_contra hv0
    have hpos : 0 < C v := Nat.pos_of_ne_zero hv0
    exact hvr (Finset.mem_singleton.mp ((h v).mp (mem_configSupp.mpr hpos)))

theorem isStackedAt_iff_exists_pebblingSingleStack {C : V → ℕ} {r : V} :
    IsStackedAt C r ↔ ∃ q : ℕ, 0 < q ∧ C = pebblingSingleStack r q := by
  classical
  constructor
  · rintro ⟨hr, hne⟩
    refine ⟨C r, hr, funext fun v ↦ ?_⟩
    by_cases hvr : v = r
    · subst hvr; simp
    · simp [pebblingSingleStack_apply, hvr, hne v hvr]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨by simpa using hq, fun v hvr ↦ by simp [pebblingSingleStack_apply, hvr]⟩

/-- The zero configuration is not stacked at any vertex (`main.tex:121`). -/
@[simp]
theorem not_isStackedAt_zero (r : V) : ¬ IsStackedAt (0 : V → ℕ) r := by
  simp [IsStackedAt]

/-- A configuration $C$ is *stackable at $r$* ($\mathrm{StackableAt}(T, C, r)$) if a configuration
stacked at $r$ is reachable from $C$ via legal pebbling moves (`main.tex:118–119`). -/
def StackableAt (G : SimpleGraph V) (C : V → ℕ) (r : V) : Prop :=
  ∃ C' : V → ℕ, G.PebblingSteps C C' ∧ IsStackedAt C' r

lemma stackableAt_def (G : SimpleGraph V) (C : V → ℕ) (r : V) :
    StackableAt G C r = (∃ C' : V → ℕ, G.PebblingSteps C C' ∧ IsStackedAt C' r) := by rfl

theorem stackableAt_iff {G : SimpleGraph V} {C : V → ℕ} {r : V} :
    StackableAt G C r ↔ ∃ C' : V → ℕ, G.PebblingSteps C C' ∧ IsStackedAt C' r := by rfl

/-- A configuration $C$ is *stackable* if it is stackable at some vertex $r$
(`main.tex:119–120`). -/
def IsStackable (G : SimpleGraph V) (C : V → ℕ) : Prop :=
  ∃ r : V, StackableAt G C r

lemma isStackable_def (G : SimpleGraph V) (C : V → ℕ) :
    IsStackable G C = (∃ r : V, StackableAt G C r) := by rfl

theorem isStackable_iff {G : SimpleGraph V} {C : V → ℕ} :
    IsStackable G C ↔ ∃ r : V, StackableAt G C r := by rfl

/-- The zero configuration is not stackable (`main.tex:121`). -/
@[simp]
theorem not_isStackable_zero (G : SimpleGraph V) : ¬ IsStackable G (0 : V → ℕ) := by
  rintro ⟨r, C', hsteps, hstack⟩
  have hzero : C' = 0 := hsteps.eq_of_forall_lt_two (by simp)
  subst hzero
  exact not_isStackedAt_zero r hstack

/-- An integer $t \ge 2$ is an admissible exact-size stacking threshold for $G$ if every
configuration of mass *exactly* $t$ is stackable (`main.tex:122–123`). -/
def IsStackingThreshold [Fintype V] (G : SimpleGraph V) (t : ℕ) : Prop :=
  2 ≤ t ∧ ∀ C : V → ℕ, pebblingSize C = t → IsStackable G C

lemma isStackingThreshold_def [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    IsStackingThreshold G t = (2 ≤ t ∧ ∀ C : V → ℕ, pebblingSize C = t → IsStackable G C) := by
  rfl

theorem isStackingThreshold_iff [Fintype V] {G : SimpleGraph V} {t : ℕ} :
    IsStackingThreshold G t ↔ 2 ≤ t ∧ ∀ C : V → ℕ, pebblingSize C = t → IsStackable G C := by
  rfl

/-- The *stacking number* $\mathrm{stack}(G)$ of a finite graph $G$: the least integer $t \ge 2$
for which every configuration of mass $t$ is stackable (`main.tex:36–38, 122–123`). -/
noncomputable def stackingNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {t : ℕ | IsStackingThreshold G t}

lemma stackingNumber_def [Fintype V] (G : SimpleGraph V) :
    stackingNumber G = sInf {t : ℕ | IsStackingThreshold G t} := by rfl

/-! ## Explicit move sequences and move counts -/

/-- Apply an explicit sequence of directed pebbling moves `ms : List (V × V)` to a configuration
$C : V \to \mathbb{N}$ (`main.tex:112–115`). -/
def applyMoves [DecidableEq V] (C : V → ℕ) : List (V × V) → (V → ℕ)
  | [] => C
  | (u, v) :: ms => applyMoves (pebblingMove C u v) ms

@[simp]
theorem applyMoves_nil [DecidableEq V] (C : V → ℕ) : applyMoves C [] = C := by rfl

@[simp]
theorem applyMoves_cons [DecidableEq V] (C : V → ℕ) (u v : V) (ms : List (V × V)) :
    applyMoves C ((u, v) :: ms) = applyMoves (pebblingMove C u v) ms := by rfl

@[simp]
theorem applyMoves_append [DecidableEq V] (C : V → ℕ) (ms₁ ms₂ : List (V × V)) :
    applyMoves C (ms₁ ++ ms₂) = applyMoves (applyMoves C ms₁) ms₂ := by
  induction ms₁ generalizing C with
  | nil => rfl
  | cons m ms₁ ih =>
    rcases m with ⟨u, v⟩
    simp [ih]

/-- Predicate asserting that an explicit move list `ms : List (V × V)` is a legal sequence of
pebbling moves starting from configuration $C$ on $G$ (`main.tex:112–115`). -/
def IsLegalMoveSeq [DecidableEq V] (G : SimpleGraph V) : (V → ℕ) → List (V × V) → Prop
  | _, [] => True
  | C, (u, v) :: ms => G.Adj u v ∧ 2 ≤ C u ∧ IsLegalMoveSeq G (pebblingMove C u v) ms

@[simp]
theorem isLegalMoveSeq_nil [DecidableEq V] (G : SimpleGraph V) (C : V → ℕ) :
    IsLegalMoveSeq G C [] := trivial

@[simp]
theorem isLegalMoveSeq_cons [DecidableEq V] (G : SimpleGraph V) (C : V → ℕ) (u v : V)
    (ms : List (V × V)) :
    IsLegalMoveSeq G C ((u, v) :: ms) ↔
      G.Adj u v ∧ 2 ≤ C u ∧ IsLegalMoveSeq G (pebblingMove C u v) ms := by rfl

theorem isLegalMoveSeq_append [DecidableEq V] (G : SimpleGraph V) (C : V → ℕ)
    (ms₁ ms₂ : List (V × V)) :
    IsLegalMoveSeq G C (ms₁ ++ ms₂) ↔
      IsLegalMoveSeq G C ms₁ ∧ IsLegalMoveSeq G (applyMoves C ms₁) ms₂ := by
  induction ms₁ generalizing C with
  | nil => simp
  | cons m ms₁ ih =>
    rcases m with ⟨u, v⟩
    simp [ih, and_assoc]

/-- Canonical `G.PebblingSteps C C'` coincides with reachability via a finite `IsLegalMoveSeq`. -/
theorem pebblingSteps_iff_exists_isLegalMoveSeq [DecidableEq V] {G : SimpleGraph V}
    {C C' : V → ℕ} :
    G.PebblingSteps C C' ↔
      ∃ ms : List (V × V), IsLegalMoveSeq G C ms ∧ applyMoves C ms = C' := by
  constructor
  · intro h
    induction h using PebblingSteps.head_induction_on with
    | refl => exact ⟨[], trivial, rfl⟩
    | @head D₁ D₂ hstep _ ih =>
      rcases pebblingStep_iff_exists_pebblingMove.mp hstep with ⟨u, v, hadj, h2, rfl⟩
      rcases ih with ⟨ms, hms, happly⟩
      exact ⟨(u, v) :: ms, ⟨hadj, h2, hms⟩, by simpa using happly⟩
  · rintro ⟨ms, hms, rfl⟩
    induction ms generalizing C with
    | nil => exact PebblingSteps.refl C
    | cons m ms ih =>
      rcases m with ⟨u, v⟩
      rcases hms with ⟨hadj, h2, hms⟩
      exact PebblingSteps.head (pebblingStep_pebblingMove hadj h2) (ih hms)

/-- A legal move sequence whose moves all stay within a vertex subset $S$ (i.e., moves on the
induced subgraph $G[S]$, `sections/messages.tex:36`). -/
def IsSubtreeMoveSeq [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (C : V → ℕ)
    (ms : List (V × V)) : Prop :=
  IsLegalMoveSeq G C ms ∧ ∀ m ∈ ms, m.1 ∈ S ∧ m.2 ∈ S

lemma isSubtreeMoveSeq_def [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (C : V → ℕ)
    (ms : List (V × V)) :
    IsSubtreeMoveSeq G S C ms = (IsLegalMoveSeq G C ms ∧ ∀ m ∈ ms, m.1 ∈ S ∧ m.2 ∈ S) := by
  rfl

@[simp]
theorem isSubtreeMoveSeq_nil [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (C : V → ℕ) :
    IsSubtreeMoveSeq G S C [] := ⟨trivial, by simp⟩

@[simp]
theorem isSubtreeMoveSeq_cons [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (C : V → ℕ)
    (u v : V) (ms : List (V × V)) :
    IsSubtreeMoveSeq G S C ((u, v) :: ms) ↔
      G.Adj u v ∧ u ∈ S ∧ v ∈ S ∧ 2 ≤ C u ∧
        IsSubtreeMoveSeq G S (pebblingMove C u v) ms := by
  simp only [IsSubtreeMoveSeq, isLegalMoveSeq_cons, List.mem_cons, forall_eq_or_imp]
  tauto

theorem isSubtreeMoveSeq_append [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (C : V → ℕ)
    (ms₁ ms₂ : List (V × V)) :
    IsSubtreeMoveSeq G S C (ms₁ ++ ms₂) ↔
      IsSubtreeMoveSeq G S C ms₁ ∧ IsSubtreeMoveSeq G S (applyMoves C ms₁) ms₂ := by
  simp only [IsSubtreeMoveSeq, isLegalMoveSeq_append, List.mem_append, or_imp, forall_and]
  tauto

theorem IsSubtreeMoveSeq.mono [DecidableEq V] {G : SimpleGraph V} {S₁ S₂ : Finset V} {C : V → ℕ}
    {ms : List (V × V)} (h : IsSubtreeMoveSeq G S₁ C ms) (hsub : S₁ ⊆ S₂) :
    IsSubtreeMoveSeq G S₂ C ms :=
  ⟨h.1, fun m hm ↦ ⟨hsub (h.2 m hm).1, hsub (h.2 m hm).2⟩⟩

theorem IsSubtreeMoveSeq.applyMoves_eq_of_notMem [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {C : V → ℕ} {ms : List (V × V)} (h : IsSubtreeMoveSeq G S C ms)
    {w : V} (hw : w ∉ S) :
    applyMoves C ms w = C w := by
  induction ms generalizing C with
  | nil => rfl
  | cons m ms ih =>
    rcases m with ⟨u, v⟩
    rw [isSubtreeMoveSeq_cons] at h
    rcases h with ⟨-, hu, hv, -, hms⟩
    have hwu : w ≠ u := fun h ↦ hw (h ▸ hu)
    have hwv : w ≠ v := fun h ↦ hw (h ▸ hv)
    rw [applyMoves_cons, ih hms, pebblingMove_apply_of_ne C hwu hwv]

/-- The move count $m_{a b}$ of directed moves from $a$ to $b$ in a sequence `ms`
(`sections/messages.tex:45–46`). -/
def moveCount [DecidableEq V] (ms : List (V × V)) (a b : V) : ℕ :=
  ms.count (a, b)

lemma moveCount_def [DecidableEq V] (ms : List (V × V)) (a b : V) :
    moveCount ms a b = ms.count (a, b) := by rfl

@[simp]
theorem moveCount_nil [DecidableEq V] (a b : V) :
    moveCount ([] : List (V × V)) a b = 0 := by rfl

@[simp]
theorem moveCount_cons [DecidableEq V] (u v : V) (ms : List (V × V)) (a b : V) :
    moveCount ((u, v) :: ms) a b =
      moveCount ms a b + if a = u ∧ b = v then 1 else 0 := by
  rw [moveCount_def, moveCount_def, List.count_cons]
  congr 1
  by_cases ha : a = u
  · subst ha
    by_cases hb : b = v
    · subst hb; simp
    · have hne : ((a, v) == (a, b)) = false := beq_false_of_ne (fun h ↦ hb (Prod.mk.inj h).2.symm)
      simp [hb, hne]
  · have hne : ((u, v) == (a, b)) = false := beq_false_of_ne (fun h ↦ ha (Prod.mk.inj h).1.symm)
    simp [ha, hne]

/-! ## Section 1 & 2: The estimator and its basic identities -/

/-- Number of non-root leaves $\ell_T(r) = |\{v \ne r : \deg_T(v) = 1\}|$
(`main.tex:59`, Eq. (1)). -/
noncomputable def leafCountOutside [Fintype V] (G : SimpleGraph V) (r : V) : ℕ := by
  classical exact #{v : V | v ≠ r ∧ G.degree v = 1}

lemma leafCountOutside_def [Fintype V] (G : SimpleGraph V) (r : V) :
    leafCountOutside G r = by classical exact #{v : V | v ≠ r ∧ G.degree v = 1} := by rfl

/-- Total number of degree-one vertices $L = |\{v \in V(T) : \deg_T(v) = 1\}|$
(`main.tex:126`, `sections/upper.tex:284`). -/
noncomputable def totalLeafCount [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact #{v : V | G.degree v = 1}

lemma totalLeafCount_def [Fintype V] (G : SimpleGraph V) :
    totalLeafCount G = by classical exact #{v : V | G.degree v = 1} := by rfl

/-- The rooted distance-and-degree term
$\sigma_T(r) = 1 + \sum_{v = r \lor \deg_T(v) > 1} \deg_T(v) 2^{\mathrm{d}_T(r, v)}$
(`main.tex:60–61`, Eq. (2)). -/
noncomputable def sigmaEstimator [Fintype V] (G : SimpleGraph V) (r : V) : ℕ := by
  classical
  exact 1 + ∑ v : V with v = r ∨ 1 < G.degree v, G.degree v * 2 ^ G.dist r v

lemma sigmaEstimator_def [Fintype V] (G : SimpleGraph V) (r : V) :
    sigmaEstimator G r = by
      classical
      exact 1 + ∑ v : V with v = r ∨ 1 < G.degree v, G.degree v * 2 ^ G.dist r v := by rfl

@[simp]
theorem one_le_sigmaEstimator [Fintype V] (G : SimpleGraph V) (r : V) :
    1 ≤ sigmaEstimator G r := by
  classical
  simp [sigmaEstimator]

/-- The rooted estimator $E_T(r) = \sigma_T(r) + \ell_T(r)$ (`main.tex:62`, Eq. (3)). -/
noncomputable def rootedEstimator [Fintype V] (G : SimpleGraph V) (r : V) : ℕ :=
  sigmaEstimator G r + leafCountOutside G r

lemma rootedEstimator_def [Fintype V] (G : SimpleGraph V) (r : V) :
    rootedEstimator G r = sigmaEstimator G r + leafCountOutside G r := by rfl

/-- The tree-stacking estimator $\mathrm{estim}(T) = \max_{r \in V(T)} E_T(r)$
(`main.tex:63`, Eq. (3)). -/
noncomputable def estim [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (rootedEstimator G)

lemma estim_def [Fintype V] (G : SimpleGraph V) :
    estim G = Finset.univ.sup (rootedEstimator G) := by rfl

theorem rootedEstimator_le_estim [Fintype V] (G : SimpleGraph V) (r : V) :
    rootedEstimator G r ≤ estim G :=
  Finset.le_sup (Finset.mem_univ r)

theorem exists_rootedEstimator_eq_estim [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ r : V, rootedEstimator G r = estim G := by
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (rootedEstimator G)
  exact ⟨r, hr.symm⟩

/-- In a connected graph on at least two vertices, every vertex has positive degree. -/
theorem one_le_degree_of_connected [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (v : V) : 1 ≤ G.degree v := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact (hw rfl).elim
  | @cons _ u _ hadj _ =>
    rw [← Finset.card_singleton u]
    refine Finset.card_le_card ?_
    simp [hadj]

/-- Uniform form of the rooted estimator (`main.tex:128–130`, Equation (4)):
$$E_T(r) - 1 = L + \sum_{\deg(v) > 1} \deg(v) 2^{\mathrm{d}(r, v)}.$$ -/
theorem rootedEstimator_sub_one_eq [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (r : V) :
    rootedEstimator G r - 1 =
      totalLeafCount G +
        by classical exact ∑ v : V with 1 < G.degree v, G.degree v * 2 ^ G.dist r v := by
  classical
  have hdeg_r : 1 ≤ G.degree r := one_le_degree_of_connected hconn r
  rw [rootedEstimator_def, sigmaEstimator_def, leafCountOutside_def, totalLeafCount_def]
  have hadd :
      (1 + ∑ v : V with v = r ∨ 1 < G.degree v, G.degree v * 2 ^ G.dist r v) +
        #{v : V | v ≠ r ∧ G.degree v = 1} - 1 =
      (∑ v : V with v = r ∨ 1 < G.degree v, G.degree v * 2 ^ G.dist r v) +
        #{v : V | v ≠ r ∧ G.degree v = 1} := by omega
  rw [hadd]
  rcases lt_or_eq_of_le hdeg_r with hr_gt | hr_eq
  · have hfilter_sigma :
        Finset.univ.filter (fun v : V ↦ v = r ∨ 1 < G.degree v) =
          Finset.univ.filter (fun v : V ↦ 1 < G.degree v) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rintro (rfl | h); exacts [hr_gt, h], Or.inr⟩
    have hfilter_leaf :
        Finset.univ.filter (fun v : V ↦ v ≠ r ∧ G.degree v = 1) =
          Finset.univ.filter (fun v : V ↦ G.degree v = 1) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun h ↦ ⟨by rintro rfl; omega, h⟩⟩
    rw [Finset.sum_congr hfilter_sigma fun _ _ ↦ rfl, congr_arg Finset.card hfilter_leaf, add_comm]
  · have hr_not_gt : ¬ (1 < G.degree r) := by omega
    have hfilter_sigma :
        Finset.univ.filter (fun v : V ↦ v = r ∨ 1 < G.degree v) =
          insert r (Finset.univ.filter (fun v : V ↦ 1 < G.degree v)) := by
      ext v; simp
    have hr_notMem_sigma : r ∉ Finset.univ.filter (fun v : V ↦ 1 < G.degree v) := by
      simp [hr_not_gt]
    rw [Finset.sum_congr hfilter_sigma fun _ _ ↦ rfl, Finset.sum_insert hr_notMem_sigma,
      G.dist_self, pow_zero, mul_one, ← hr_eq]
    have hfilter_leaf :
        Finset.univ.filter (fun v : V ↦ G.degree v = 1) =
          insert r (Finset.univ.filter (fun v : V ↦ v ≠ r ∧ G.degree v = 1)) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      refine ⟨fun h ↦ ?_, ?_⟩
      · by_cases hvr : v = r
        · exact Or.inl hvr
        · exact Or.inr ⟨hvr, h⟩
      · rintro (rfl | ⟨-, h⟩)
        · exact hr_eq.symm
        · exact h
    have hr_notMem_leaf : r ∉ Finset.univ.filter (fun v : V ↦ v ≠ r ∧ G.degree v = 1) := by
      simp
    have hcard_leaf := congr_arg Finset.card hfilter_leaf
    rw [Finset.card_insert_of_notMem hr_notMem_leaf] at hcard_leaf
    omega

/-- Estimator lower bound (`main.tex:134–140`, Equation (5)):
for a connected graph on at least two vertices, $E_T(r) \ge |V(T)| + 1$. -/
theorem card_add_one_le_rootedEstimator [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (r : V) :
    Fintype.card V + 1 ≤ rootedEstimator G r := by
  classical
  have h1 : 1 ≤ rootedEstimator G r := by
    rw [rootedEstimator_def]
    exact le_add_right (one_le_sigmaEstimator G r)
  suffices hsub : Fintype.card V ≤ rootedEstimator G r - 1 by omega
  rw [rootedEstimator_sub_one_eq hconn r, totalLeafCount_def]
  have hpart :
      Fintype.card V =
        #{v : V | G.degree v = 1} + #{v : V | 1 < G.degree v} := by
    rw [← Finset.card_union_of_disjoint]
    · rw [← Finset.card_univ]
      congr 1
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
      have hv : 1 ≤ G.degree v := one_le_degree_of_connected hconn v
      exact ⟨fun _ ↦ by omega, fun _ ↦ trivial⟩
    · rw [Finset.disjoint_filter]
      intro v _ h1 h2; omega
  rw [hpart]
  gcongr
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  have hpow : 1 ≤ 2 ^ G.dist r v := Nat.one_le_two_pow
  nlinarith

theorem card_add_one_le_estim [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    Fintype.card V + 1 ≤ estim G := by
  obtain ⟨r⟩ := (inferInstance : Nonempty V)
  exact (card_add_one_le_rootedEstimator hconn r).trans (rootedEstimator_le_estim G r)

theorem three_le_estim [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    3 ≤ estim G := by
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have h := card_add_one_le_estim hconn
  omega

/-! ## Section 3: Branch occupancy, transfer function, messages, and rooted score -/

/-- A branch $B_{v \mid p} = \mathrm{edgeSide}(G, v, p)$ is *occupied* under configuration $C$
when its restriction of $C$ is nonzero (`sections/messages.tex:5–6`). -/
def IsBranchOccupied [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (v p : V) : Prop :=
  ∃ w ∈ G.edgeSide v p, 0 < C w

lemma isBranchOccupied_def [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (v p : V) :
    IsBranchOccupied G C v p = (∃ w ∈ G.edgeSide v p, 0 < C w) := by rfl

theorem isBranchOccupied_iff [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {v p : V} :
    IsBranchOccupied G C v p ↔ ∃ w ∈ G.edgeSide v p, 0 < C w := by rfl

theorem isBranchOccupied_iff_sum_pos [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {v p : V} :
    IsBranchOccupied G C v p ↔ 0 < ∑ w ∈ G.edgeSide v p, C w := by
  rw [isBranchOccupied_iff, Finset.sum_pos_iff]

theorem not_isBranchOccupied_iff [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {v p : V} :
    ¬ IsBranchOccupied G C v p ↔ ∀ w ∈ G.edgeSide v p, C w = 0 := by
  simp [IsBranchOccupied]

/-- The integer transfer function $F : \mathbb{Z} \to \mathbb{Z}$
(`sections/messages.tex:9–15`, Equation (6)):
$$F(x) = \begin{cases}
  2x - 3, & x \le 1, \\
  x / 2, & x \ge 2 \text{ even}, \\
  (x - 3) / 2, & x \ge 3 \text{ odd}.
\end{cases}$$ -/
def transfer (x : ℤ) : ℤ :=
  if x ≤ 1 then 2 * x - 3
  else if x % 2 = 0 then x / 2
  else (x - 3) / 2

lemma transfer_def (x : ℤ) :
    transfer x =
      if x ≤ 1 then 2 * x - 3
      else if x % 2 = 0 then x / 2
      else (x - 3) / 2 := by rfl

theorem transfer_of_le_one {x : ℤ} (hx : x ≤ 1) : transfer x = 2 * x - 3 := by
  simp [transfer, hx]

theorem transfer_of_even {x : ℤ} (hx : 2 ≤ x) (he : x % 2 = 0) : transfer x = x / 2 := by
  have hnot : ¬ (x ≤ 1) := by omega
  simp [transfer, hnot, he]

theorem transfer_of_odd {x : ℤ} (hx : 3 ≤ x) (ho : x % 2 ≠ 0) : transfer x = (x - 3) / 2 := by
  have hnot : ¬ (x ≤ 1) := by omega
  simp [transfer, hnot, ho]

@[simp] theorem transfer_zero : transfer 0 = -3 := by decide
@[simp] theorem transfer_one : transfer 1 = -1 := by decide
@[simp] theorem transfer_two : transfer 2 = 1 := by decide
@[simp] theorem transfer_three : transfer 3 = 0 := by decide

/-- Monotonicity under losing a multiple of three (`sections/messages.tex:98`, Equation (11)):
$F(z - 3) \le F(z)$. -/
theorem transfer_sub_three_le (z : ℤ) : transfer (z - 3) ≤ transfer z := by
  simp only [transfer]
  split_ifs <;> omega

/-- Iterated three-loss inequality: $F(z - 3K) \le F(z)$ for all $K \in \mathbb{N}$
(`sections/messages.tex:103`). -/
theorem transfer_sub_three_mul_le (z : ℤ) (K : ℕ) : transfer (z - 3 * (K : ℤ)) ≤ transfer z := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hrewrite : z - 3 * ((K + 1 : ℕ) : ℤ) = (z - 3 * (K : ℤ)) - 3 := by push_cast; ring
    rw [hrewrite]
    exact (transfer_sub_three_le _).trans ih

/-- Congruence modulo $3$ (`sections/messages.tex:98`, Equation (11)):
$F(z) \equiv 2z \pmod 3$. -/
theorem transfer_modEq_three (z : ℤ) : transfer z ≡ 2 * z [ZMOD 3] := by
  rw [Int.ModEq]
  simp only [transfer]
  split_ifs <;> omega

theorem transfer_sub_three_mul_modEq_three (z : ℤ) (K : ℕ) :
    transfer (z - 3 * (K : ℤ)) ≡ transfer z [ZMOD 3] := by
  refine (transfer_modEq_three _).trans ?_
  refine (?_ : 2 * (z - 3 * (K : ℤ)) ≡ 2 * z [ZMOD 3]).trans (transfer_modEq_three z).symm
  rw [Int.ModEq]
  omega

/-- Preimages of negative values of $F$ (`sections/upper.tex:103`):
$F(z) < 0 \iff z \le 1$. -/
theorem transfer_lt_zero_iff {z : ℤ} : transfer z < 0 ↔ z ≤ 1 := by
  simp only [transfer]
  split_ifs <;> omega

theorem transfer_nonneg_iff {z : ℤ} : 0 ≤ transfer z ↔ 2 ≤ z := by
  simp only [transfer]
  split_ifs <;> omega

/-- Preimages of odd negative values of $F$ (`sections/upper.tex:104`):
for $r \ge 0$, $F(z) = -(2r + 1) \iff z = 1 - r$. -/
theorem transfer_eq_neg_two_mul_add_one_iff {z r : ℤ} (hr : 0 ≤ r) :
    transfer z = -(2 * r + 1) ↔ z = 1 - r := by
  simp only [transfer]
  split_ifs <;> omega

/-- Preimages of nonnegative values of $F$ (`sections/upper.tex:105–107`):
for $k \ge 0$, $F(z) = k \iff (k > 0 \land z = 2k) \lor z = 2k + 3$. -/
theorem transfer_eq_nonneg_iff {z k : ℤ} (hk : 0 ≤ k) :
    transfer z = k ↔ (0 < k ∧ z = 2 * k) ∨ z = 2 * k + 3 := by
  simp only [transfer]
  split_ifs <;> omega

/-! ### Child branch strict inclusion in acyclic graphs -/

/-- When `v ∉ G.edgeSide u v` (i.e. `s(u, v)` is a bridge) and `G.Adj v u` with `u ≠ p`,
the child branch `G.edgeSide u v` is strictly contained in `G.edgeSide v p`. -/
theorem edgeSide_ssubset_of_adj_of_ne [Fintype V] {G : SimpleGraph V} {v p u : V}
    (hbr : G.IsBridge s(u, v)) (hadj : G.Adj v u) (hup : u ≠ p) :
    G.edgeSide u v ⊂ G.edgeSide v p := by
  classical
  have hne_edge : s(v, u) ≠ s(v, p) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨-, hup'⟩ | ⟨-, huv⟩
    · exact hup hup'
    · exact hadj.ne huv.symm
  have hu_mem : u ∈ G.edgeSide v p :=
    (hadj.mem_edgeSide_iff hne_edge).mp (G.self_mem_edgeSide v p)
  have hsub' : G.edgeSide u v ⊆ G.edgeSide u v ∩ G.edgeSide v p := by
    refine G.edgeSide_subset (Finset.mem_inter.mpr ⟨G.self_mem_edgeSide u v, hu_mem⟩)
      fun y z hyz hne_yz hy ↦ ?_
    rcases Finset.mem_inter.mp hy with ⟨hy_uv, hy_vp⟩
    have hz_uv : z ∈ G.edgeSide u v := (hyz.mem_edgeSide_iff hne_yz).mp hy_uv
    have hy_ne_v : y ≠ v := fun h ↦ hbr.notMem_edgeSide (h ▸ hy_uv)
    have hz_ne_v : z ≠ v := fun h ↦ hbr.notMem_edgeSide (h ▸ hz_uv)
    have hne_vp : s(y, z) ≠ s(v, p) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · exact hy_ne_v rfl
      · exact hz_ne_v rfl
    exact Finset.mem_inter.mpr ⟨hz_uv, (hyz.mem_edgeSide_iff hne_vp).mp hy_vp⟩
  refine (Finset.ssubset_iff_of_subset (hsub'.trans Finset.inter_subset_right)).mpr ?_
  exact ⟨v, G.self_mem_edgeSide v p, hbr.notMem_edgeSide⟩

theorem edgeSide_ssubset_of_isAcyclic [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {v p u : V} (hadj : G.Adj v u) (hup : u ≠ p) :
    G.edgeSide u v ⊂ G.edgeSide v p :=
  edgeSide_ssubset_of_adj_of_ne
    (isAcyclic_iff_forall_adj_isBridge.mp hG hadj.symm) hadj hup

theorem card_edgeSide_lt_of_isAcyclic [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {v p u : V} (hadj : G.Adj v u) (hup : u ≠ p) :
    #(G.edgeSide u v) < #(G.edgeSide v p) :=
  Finset.card_lt_card (edgeSide_ssubset_of_isAcyclic hG hadj hup)

/-- The recursive integer message $d_{v \to p} \in \mathbb{Z}$ sent by an occupied branch
$B_{v \mid p}$ across the oriented edge $v \to p$ (`sections/messages.tex:19–24`, Equation (7)).
Terminates because each child branch $B_{u \mid v}$ has strictly fewer vertices. -/
noncomputable def branchMessageInt [Fintype V] (G : SimpleGraph V) (C : V → ℕ)
    (v p : V) : ℤ := by
  classical
  exact transfer ((C v : ℤ) +
    ∑ u ∈ (Finset.univ.filter fun u : V ↦
        G.Adj v u ∧ u ≠ p ∧ IsBranchOccupied G C u v ∧
          #(G.edgeSide u v) < #(G.edgeSide v p)).attach,
      have : #(G.edgeSide u.1 v) < #(G.edgeSide v p) := (Finset.mem_filter.mp u.2).2.2.2.2
      branchMessageInt G C u.1 v)
termination_by #(G.edgeSide v p)

/-- In an acyclic graph (in particular, any tree), `branchMessageInt` satisfies the exact recursion
of Equation (7) (`sections/messages.tex:19–23`):
$$d_{v \to p} = F\left(C(v) + \sum_{\substack{u \sim v,\ u \ne p \\ B_{u \mid v} \text{ occupied}}}
  d_{u \to v}\right).$$ -/
theorem branchMessageInt_eq_of_isAcyclic [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic)
    (C : V → ℕ) (v p : V) :
    branchMessageInt G C v p =
      by
        classical
        exact transfer ((C v : ℤ) +
          ∑ u ∈ Finset.univ.filter (fun u : V ↦ G.Adj v u ∧ u ≠ p ∧ IsBranchOccupied G C u v),
            branchMessageInt G C u v) := by
  classical
  rw [branchMessageInt]
  congr 2
  rw [Finset.sum_attach _ (fun u ↦ branchMessageInt G C u v)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, card_edgeSide_lt_of_isAcyclic hG h1 h2⟩⟩

/-- The full branch message $m_{v \to p} \in \{\mathsf{EMPTY}\} \sqcup \mathbb{Z}$, represented as
`Option ℤ` where `none` is $\mathsf{EMPTY}$ and `some d` is the integer message $d_{v \to p}$
(`sections/messages.tex:17–23`). -/
noncomputable def branchMessage [Fintype V] (G : SimpleGraph V) (C : V → ℕ)
    (v p : V) : Option ℤ := by
  classical
  exact if IsBranchOccupied G C v p then some (branchMessageInt G C v p) else none

lemma branchMessage_def [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (v p : V) :
    branchMessage G C v p = by
      classical
      exact if IsBranchOccupied G C v p then some (branchMessageInt G C v p) else none := by rfl

@[simp]
theorem branchMessage_of_occupied [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {v p : V}
    (h : IsBranchOccupied G C v p) :
    branchMessage G C v p = some (branchMessageInt G C v p) := by
  classical
  simp only [branchMessage_def, h, ↓reduceIte]

@[simp]
theorem branchMessage_of_empty [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {v p : V}
    (h : ¬ IsBranchOccupied G C v p) :
    branchMessage G C v p = none := by
  classical
  simp only [branchMessage_def, h, ↓reduceIte]

/-- The numerical contribution $\bar d_{u \to v}$ of a branch message in a score sum:
equal to $d_{u \to v}$ on occupied branches and $0$ on empty branches
(`sections/messages.tex:25–28`, `sections/upper.tex:25–30`). -/
noncomputable def branchMessageContrib [Fintype V] (G : SimpleGraph V) (C : V → ℕ)
    (u v : V) : ℤ := by
  classical
  exact if IsBranchOccupied G C u v then branchMessageInt G C u v else 0

lemma branchMessageContrib_def [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (u v : V) :
    branchMessageContrib G C u v = by
      classical
      exact if IsBranchOccupied G C u v then branchMessageInt G C u v else 0 := by rfl

@[simp]
theorem branchMessageContrib_of_occupied [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {u v : V}
    (h : IsBranchOccupied G C u v) :
    branchMessageContrib G C u v = branchMessageInt G C u v := by
  classical
  simp only [branchMessageContrib_def, h, ↓reduceIte]

@[simp]
theorem branchMessageContrib_of_empty [Fintype V] {G : SimpleGraph V} {C : V → ℕ} {u v : V}
    (h : ¬ IsBranchOccupied G C u v) :
    branchMessageContrib G C u v = 0 := by
  classical
  simp only [branchMessageContrib_def, h, ↓reduceIte]

/-- In an acyclic graph, `branchMessageInt` can also be written using `branchMessageContrib` summed
over all neighbors $u \sim v$ with $u \ne p$. -/
theorem branchMessageInt_eq_sum_contrib_of_isAcyclic [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (C : V → ℕ) (v p : V) :
    branchMessageInt G C v p =
      by
        classical
        exact transfer ((C v : ℤ) +
          ∑ u ∈ Finset.univ.filter (fun u : V ↦ G.Adj v u ∧ u ≠ p),
            branchMessageContrib G C u v) := by
  classical
  rw [branchMessageInt_eq_of_isAcyclic hG]
  congr 2
  simp only [branchMessageContrib_def]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp [and_assoc]

/-- The rooted score $S_r(C) = C(r) + \sum_{u \sim r} \bar d_{u \to r}$
(`sections/messages.tex:30–32`, Equation (8)). -/
noncomputable def rootScore [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (r : V) : ℤ := by
  classical
  exact (C r : ℤ) + ∑ u ∈ Finset.univ.filter (fun u : V ↦ G.Adj r u),
    branchMessageContrib G C u r

lemma rootScore_def [Fintype V] (G : SimpleGraph V) (C : V → ℕ) (r : V) :
    rootScore G C r = by
      classical
      exact (C r : ℤ) + ∑ u ∈ Finset.univ.filter (fun u : V ↦ G.Adj r u),
        branchMessageContrib G C u r := by rfl

/-- Removing one incident branch message $\bar d_{p \to v}$ from the score $S_v(C)$ gives the
effective branch input at $v$ towards $p$, so $d_{v \to p} = F(S_v(C) - \bar d_{p \to v})$
whenever $v \sim p$ (`sections/obstruction.tex:56–58`, `sections/upper.tex:72–76`). -/
theorem branchMessageInt_eq_transfer_rootScore_sub_of_isAcyclic [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (C : V → ℕ) {v p : V} (hadj : G.Adj v p) :
    branchMessageInt G C v p =
      transfer (rootScore G C v - branchMessageContrib G C p v) := by
  classical
  rw [branchMessageInt_eq_sum_contrib_of_isAcyclic hG, rootScore_def]
  congr 1
  have hp_mem : p ∈ Finset.univ.filter (fun u : V ↦ G.Adj v u) := by
    simp [hadj]
  have hfilter :
      Finset.univ.filter (fun u : V ↦ G.Adj v u ∧ u ≠ p) =
        (Finset.univ.filter (fun u : V ↦ G.Adj v u)).erase p := by
    ext u; simp [and_comm]
  rw [hfilter, Finset.sum_erase_eq_sub hp_mem]
  ring

end Papers.arxiv_2609_31811
