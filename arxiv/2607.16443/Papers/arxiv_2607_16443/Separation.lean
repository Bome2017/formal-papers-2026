module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, Steffen Staab,
   "Causality and Minimal Supports in Recursive Datalog", arXiv:2607.16443,
   https://arxiv.org/abs/2607.16443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2607_16443.Reachability
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange

/-!
# Separation of Fixed UCQs and Recursive Datalog by Minimal Supports

Formalizes Section 3 (Theorem `thm:separation`) of *Causality and Minimal Supports in Recursive
Datalog* (`arXiv:2607.16443`, `main.tex:240-316`).

## Main definitions

* `Papers.arxiv_2607_16443.CQ`, `UCQ`: conjunctive queries and unions of conjunctive queries
  over an extensional signature `Σ_E`, with their evaluation semantics and `UCQ.maxBodySize`
  (`m(q)`).
* `Papers.arxiv_2607_16443.IsUcqSupport`, `IsMinimalUcqSupport`, `ucqMinimalSupports`:
  endogenous supports and minimal support family `S_{q, D, ā}` for a UCQ answer.
* `Papers.arxiv_2607_16443.layeredLayer`, `layeredDb`, `layeredInstance`, `layeredSupport`:
  the layered directed-graph family `(∅, D_r, Path(s, t))` (`r ≥ 1`) with `|D_r| = 4r`.

## Main results

* `Papers.arxiv_2607_16443.ucq_minimalSupport_card_le` and
  `Papers.arxiv_2607_16443.ucq_minimalSupports_card_le`: Theorem `thm:separation`, part 1
  (`|S| ≤ m(q)` and `|S_{q, D, ā}| ≤ ∑_{i=0}^{m(q)} C(|D^n|, i)`).
* `Papers.arxiv_2607_16443.layered_minimalSupports_exact` and
  `Papers.arxiv_2607_16443.thm_separation`: Theorem `thm:separation` (`main.tex:251-266`),
  including exact formulas `|D_r| = 4r`, `max |S| = r + 1`, `|S_{Π_tc, D_r, A_r}| = 2^r`, and the
  asymptotic bounds `Θ(|D_r|)` and `2^{Ω(|D_r|)}`.
-/

public section

namespace Papers.arxiv_2607_16443

universe u v w t

section UCQ

variable {Sig : Signature.{u, v}} {Var : Type w} {Const : Type t}

/-- A conjunctive query `q(x̄) = ∃ ȳ, ∧_{i=1}^m R_i(z̄_i)` of arity `k` over `Σ_E`
(`main.tex:241-243`). -/
structure CQ (Sig : Signature.{u, v}) (Var : Type w) (Const : Type t) (k : ℕ) where
  /-- Free variable tuple `x̄`. -/
  freeVars : Fin k → Var
  /-- Conjunction of extensional body atoms. -/
  body : List (EdbTermAtom Sig Var Const)

/-- Evaluation semantics `D ⊨ q(ā)` for a conjunctive query `q` (`main.tex:242`). -/
def CQ.Entails (D : Database Sig Const) {k : ℕ} (q : CQ Sig Var Const k)
    (a : Fin k → Const) : Prop :=
  ∃ h : Var → Const, (∀ i, h (q.freeVars i) = a i) ∧ ∀ atm ∈ q.body, atm.eval h ∈ D

/-- A union of conjunctive queries (UCQ) of arity `k`: a finite disjunction of CQs sharing the
same free variables (`main.tex:242-243`). -/
structure UCQ (Sig : Signature.{u, v}) (Var : Type w) (Const : Type t) (k : ℕ) where
  /-- Common free variable tuple `x̄`. -/
  freeVars : Fin k → Var
  /-- Finite list of conjunctive-query bodies (disjuncts). -/
  disjuncts : List (List (EdbTermAtom Sig Var Const))

/-- Evaluation semantics `D ⊨ q(ā)` for a UCQ `q` (`main.tex:242-243`). -/
def UCQ.Entails (D : Database Sig Const) {k : ℕ} (q : UCQ Sig Var Const k)
    (a : Fin k → Const) : Prop :=
  ∃ body ∈ q.disjuncts, CQ.Entails D ⟨q.freeVars, body⟩ a

/-- Maximum number `m(q)` of body atoms in a disjunct of a UCQ `q` (`main.tex:248`). -/
def UCQ.maxBodySize {k : ℕ} (q : UCQ Sig Var Const k) : ℕ :=
  q.disjuncts.foldr (fun body acc => max body.length acc) 0

private theorem length_le_foldr_max (ls : List (List (EdbTermAtom Sig Var Const)))
    {body : List (EdbTermAtom Sig Var Const)} (hb : body ∈ ls) :
    body.length ≤ ls.foldr (fun l acc => max l.length acc) 0 := by
  induction ls with
  | nil => cases hb
  | cons l ls ih =>
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact le_max_left _ _
    · exact (ih hb').trans (le_max_right _ _)

theorem UCQ.length_le_maxBodySize {k : ℕ} {q : UCQ Sig Var Const k}
    {body : List (EdbTermAtom Sig Var Const)} (hb : body ∈ q.disjuncts) :
    body.length ≤ q.maxBodySize :=
  length_le_foldr_max q.disjuncts hb

/-- Endogenous support `S ⊆ D^n` for a UCQ answer `q(ā)` over `(D^x, D^n)`
(`main.tex:246-247`). -/
def IsUcqSupport [DecidableEq Const] {k : ℕ}
    (q : UCQ Sig Var Const k) (Dx Dn : Database Sig Const) (a : Fin k → Const)
    (S : Database Sig Const) : Prop :=
  S ⊆ Dn ∧ q.Entails (Dx ∪ S) a

/-- Inclusion-minimal endogenous support for a UCQ answer `q(ā)` (`main.tex:248`). -/
def IsMinimalUcqSupport [DecidableEq Const] {k : ℕ}
    (q : UCQ Sig Var Const k) (Dx Dn : Database Sig Const) (a : Fin k → Const)
    (S : Database Sig Const) : Prop :=
  IsUcqSupport q Dx Dn a S ∧ ∀ S' ⊂ S, ¬ q.Entails (Dx ∪ S') a

/-- The finite family `S_{q, D, ā}` of all minimal endogenous supports for a UCQ answer `q(ā)`
(`main.tex:248-249`). -/
noncomputable def ucqMinimalSupports [DecidableEq Const] {k : ℕ}
    (q : UCQ Sig Var Const k) (Dx Dn : Database Sig Const) (a : Fin k → Const) :
    Finset (Database Sig Const) := by
  classical
  exact Dn.powerset.filter (IsMinimalUcqSupport q Dx Dn a)

theorem mem_ucqMinimalSupports_iff [DecidableEq Const] {k : ℕ}
    {q : UCQ Sig Var Const k} {Dx Dn : Database Sig Const} {a : Fin k → Const}
    {S : Database Sig Const} :
    S ∈ ucqMinimalSupports q Dx Dn a ↔ IsMinimalUcqSupport q Dx Dn a S := by
  classical
  simp only [ucqMinimalSupports, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

/-- Theorem `thm:separation`, part 1a (`main.tex:255`):
every minimal endogenous support of a UCQ answer `q(ā)` has cardinality at most `m(q)`. -/
theorem ucq_minimalSupport_card_le [DecidableEq Const] {k : ℕ}
    (q : UCQ Sig Var Const k) (Dx Dn : Database Sig Const) (a : Fin k → Const)
    {S : Database Sig Const} (hS : S ∈ ucqMinimalSupports q Dx Dn a) :
    S.card ≤ q.maxBodySize := by
  obtain ⟨⟨_, body, hbody, h, hfree, hsat⟩, hmin⟩ := mem_ucqMinimalSupports_iff.mp hS
  let W : Database Sig Const := (body.map (Atom.eval h)).toFinset ∩ S
  have hWsub : W ⊆ S := Finset.inter_subset_right
  have hWent : q.Entails (Dx ∪ W) a := by
    refine ⟨body, hbody, h, hfree, fun atm hatm => ?_⟩
    rcases Finset.mem_union.mp (hsat atm hatm) with hx | hs
    · exact Finset.mem_union_left _ hx
    · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, hs⟩)
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hatm)
  have hWeq : W = S := by
    by_contra hne
    exact hmin W (Finset.ssubset_iff_subset_ne.mpr ⟨hWsub, hne⟩) hWent
  calc S.card = W.card := by rw [hWeq]
    _ ≤ (body.map (Atom.eval h)).toFinset.card := Finset.card_le_card Finset.inter_subset_left
    _ ≤ (body.map (Atom.eval h)).length := List.toFinset_card_le _
    _ = body.length := List.length_map _
    _ ≤ q.maxBodySize := q.length_le_maxBodySize hbody

/-- Theorem `thm:separation`, part 1b (`main.tex:255-256`):
`|S_{q, D, ā}| ≤ ∑_{i=0}^{m(q)} C(|D^n|, i)`. -/
theorem ucq_minimalSupports_card_le [DecidableEq Const] {k : ℕ}
    (q : UCQ Sig Var Const k) (Dx Dn : Database Sig Const) (a : Fin k → Const) :
    (ucqMinimalSupports q Dx Dn a).card ≤
      ∑ i ∈ Finset.range (q.maxBodySize + 1), Dn.card.choose i := by
  have hsub : ucqMinimalSupports q Dx Dn a ⊆
      (Finset.range (q.maxBodySize + 1)).biUnion fun i => Dn.powersetCard i := by
    intro S hS
    have hcard : S.card ≤ q.maxBodySize := ucq_minimalSupport_card_le q Dx Dn a hS
    have hSDn : S ⊆ Dn := (mem_ucqMinimalSupports_iff.mp hS).1.1
    refine Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hcard), ?_⟩
    exact Finset.mem_powersetCard.mpr ⟨hSDn, rfl⟩
  calc (ucqMinimalSupports q Dx Dn a).card
      ≤ ((Finset.range (q.maxBodySize + 1)).biUnion fun i => Dn.powersetCard i).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range (q.maxBodySize + 1), (Dn.powersetCard i).card :=
        Finset.card_biUnion_le
    _ = ∑ i ∈ Finset.range (q.maxBodySize + 1), Dn.card.choose i := by
        refine Finset.sum_congr rfl fun i _ => Finset.card_powersetCard i Dn

end UCQ

section LayeredGraphs

/-- Layer index of vertex `v` in the layered graph `G_r`:
`0 ↦ 0` (`s`), `2j + 1, 2j + 2 ↦ j + 1` (`L_{j+1}`), `2r + 1 ↦ r + 1` (`t`). -/
def layeredLayer (v : ℕ) : ℕ := (v + 1) / 2

/-- Vertex chosen in intermediate layer `j + 1` (`0 ≤ j < r`) for Boolean choice `b`. -/
def layeredVertex (j : ℕ) (b : Bool) : ℕ :=
  2 * j + 1 + if b then 1 else 0

theorem layeredLayer_eq (v : ℕ) : layeredLayer v = (v + 1) / 2 := by rfl

theorem layeredVertex_eq (j : ℕ) (b : Bool) :
    layeredVertex j b = 2 * j + 1 + if b then 1 else 0 := by rfl

theorem layeredLayer_zero : layeredLayer 0 = 0 := by rfl

theorem layeredLayer_target (r : ℕ) : layeredLayer (2 * r + 1) = r + 1 := by
  simp only [layeredLayer]
  omega

theorem layeredLayer_vertex (j : ℕ) (b : Bool) : layeredLayer (layeredVertex j b) = j + 1 := by
  simp only [layeredLayer, layeredVertex]
  cases b <;> simp <;> omega

theorem layeredVertex_lt {r j : ℕ} (hj : j < r) (b : Bool) :
    layeredVertex j b < 2 * r + 2 := by
  simp only [layeredVertex]
  cases b <;> simp <;> omega

theorem layeredVertex_inj {j : ℕ} {b₁ b₂ : Bool}
    (h : layeredVertex j b₁ = layeredVertex j b₂) : b₁ = b₂ := by
  simp only [layeredVertex] at h
  cases b₁ <;> cases b₂ <;> simp_all

/-- The layered directed graph `G_r` on vertex set `Fin (2 * r + 2)` (`main.tex:289-293`):
edges connect every vertex in layer `i` to every vertex in layer `i + 1`. -/
def layeredDigraph (r : ℕ) : Digraph (Fin (2 * r + 2)) where
  Adj u v := layeredLayer v.1 = layeredLayer u.1 + 1

instance instDecidableRelLayeredDigraph (r : ℕ) : DecidableRel (layeredDigraph r).Adj :=
  fun u v => inferInstanceAs (Decidable (layeredLayer v.1 = layeredLayer u.1 + 1))

/-- The all-endogenous `Edge`-database `D_r` over `Const = ℕ` corresponding to `G_r`
(`main.tex:294`). -/
def layeredDb (r : ℕ) : Database tcSig ℕ :=
  ((Finset.range (2 * r + 2) ×ˢ Finset.range (2 * r + 2)).filter
    fun e => layeredLayer e.2 = layeredLayer e.1 + 1).image fun e => edgeAtom e.1 e.2

theorem mem_layeredDb_iff {r u v : ℕ} :
    edgeAtom u v ∈ layeredDb r ↔
      u < 2 * r + 2 ∧ v < 2 * r + 2 ∧ layeredLayer v = layeredLayer u + 1 := by
  simp only [layeredDb, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hlay⟩, hEq⟩
    obtain ⟨rfl, rfl⟩ := edgeAtom_eq_iff.mp hEq
    exact ⟨ha, hb, hlay⟩
  · rintro ⟨hu, hv, hlay⟩
    exact ⟨(u, v), ⟨⟨hu, hv⟩, hlay⟩, rfl⟩

/-- The partitioned instance `(∅, D_r, Path(0, 2r + 1))` for `Π_tc` (`main.tex:294-295`). -/
def layeredInstance (r : ℕ) : PartitionedInstance tcSig ℕ where
  exog := ∅
  endog := layeredDb r
  goal := .inr (pathAtom 0 (2 * r + 1))
  disjoint := Finset.disjoint_empty_left _

theorem layeredInstance_endog (r : ℕ) : (layeredInstance r).endog = layeredDb r := by rfl

/-- Exact database cardinality `|D_r| = 4 * r` for `r ≥ 1` (`main.tex:310, 785`). -/
theorem layeredDb_card {r : ℕ} (hr : 1 ≤ r) : (layeredDb r).card = 4 * r := by
  have hInj : Function.Injective (fun e : ℕ × ℕ => edgeAtom e.1 e.2) := by
    intro e₁ e₂ h
    obtain ⟨h1, h2⟩ := edgeAtom_eq_iff.mp h
    exact Prod.ext h1 h2
  rw [layeredDb, Finset.card_image_of_injective _ hInj]
  let E : Finset (ℕ × ℕ) := (Finset.range (2 * r + 2) ×ˢ Finset.range (2 * r + 2)).filter
    fun e => layeredLayer e.2 = layeredLayer e.1 + 1
  change E.card = 4 * r
  let layerSet (i : ℕ) : Finset ℕ :=
    (Finset.range (2 * r + 2)).filter fun v => layeredLayer v = i
  have hEeq : E = (Finset.range (r + 1)).biUnion fun i => layerSet i ×ˢ layerSet (i + 1) := by
    ext ⟨u, v⟩
    simp only [E, layerSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨hu, hv⟩, hlay⟩
      refine ⟨layeredLayer u, ?_, ⟨hu, rfl⟩, ⟨hv, hlay⟩⟩
      simp only [layeredLayer] at hlay ⊢
      omega
    · rintro ⟨i, _, ⟨hu, rfl⟩, ⟨hv, hlay⟩⟩
      exact ⟨⟨hu, hv⟩, hlay⟩
  have hDisj : Set.PairwiseDisjoint (Finset.range (r + 1) : Set ℕ)
      (fun i => layerSet i ×ˢ layerSet (i + 1)) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun ⟨u, _⟩ hu hv => ?_
    simp only [layerSet, Finset.mem_product, Finset.mem_filter] at hu hv
    exact hij (hu.1.2.symm.trans hv.1.2)
  rw [hEeq, Finset.card_biUnion hDisj]
  have hL0 : layerSet 0 = {0} := by
    ext v
    dsimp only [layerSet]
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    simp only [layeredLayer]
    constructor <;> omega
  have hLr1 : layerSet (r + 1) = {2 * r + 1} := by
    ext v
    dsimp only [layerSet]
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    simp only [layeredLayer]
    constructor <;> omega
  have hLmid : ∀ i, 1 ≤ i → i ≤ r → layerSet i = {2 * i - 1, 2 * i} := by
    intro i hi1 hir
    ext v
    dsimp only [layerSet]
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    simp only [layeredLayer]
    constructor <;> omega
  have hcard0 : (layerSet 0).card = 1 := by rw [hL0]; simp
  have hcardr1 : (layerSet (r + 1)).card = 1 := by rw [hLr1]; simp
  have hcardmid : ∀ i, 1 ≤ i → i ≤ r → (layerSet i).card = 2 := by
    intro i hi1 hir
    rw [hLmid i hi1 hir, Finset.card_pair]
    omega
  have hmidSum :
      ∑ k ∈ Finset.range (r - 1), (layerSet (k + 1)).card * (layerSet (k + 1 + 1)).card =
        4 * (r - 1) := by
    have hcongr : ∀ k ∈ Finset.range (r - 1),
        (layerSet (k + 1)).card * (layerSet (k + 1 + 1)).card = 4 := by
      intro k hk
      have hkr : k < r - 1 := Finset.mem_range.mp hk
      rw [hcardmid (k + 1) (by omega) (by omega), hcardmid (k + 1 + 1) (by omega) (by omega)]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  have hr1 : r = (r - 1) + 1 := by omega
  have hsplit :
      ∑ x ∈ Finset.range r, (layerSet (x + 1)).card * (layerSet (x + 1 + 1)).card =
        (∑ k ∈ Finset.range (r - 1), (layerSet (k + 1)).card * (layerSet (k + 1 + 1)).card) +
          (layerSet r).card * (layerSet (r + 1)).card := by
    conv_lhs => rw [hr1]
    rw [Finset.sum_range_succ]
    congr 1
    have hsub : r - 1 + 1 = r := by omega
    rw [hsub]
  simp only [Finset.card_product]
  rw [Finset.sum_range_succ', hcard0, hcardmid 1 (le_refl 1) hr, hsplit, hmidSum,
    hcardmid r hr (le_refl r), hcardr1]
  omega

/-- Vertex sequence of the simple `s`–`t` path in `G_r` determined by `c : Fin r → Bool`. -/
def layeredPath (r : ℕ) (c : Fin r → Bool) : List ℕ :=
  0 :: ((List.finRange r).map fun j => layeredVertex j.1 (c j)) ++ [2 * r + 1]

/-- Edge-fact set `F(P_c)` of the simple path `layeredPath r c`. -/
def layeredSupport (r : ℕ) (c : Fin r → Bool) : Database tcSig ℕ :=
  pathEdgeFacts (layeredPath r c)

/-- For `r ≥ 1`, the first edge `Edge(0, layeredVertex 0 (c 0))` lies in `layeredSupport r c`. -/
theorem layeredSupport_first_mem {r : ℕ} (hr : 1 ≤ r) (c : Fin r → Bool) :
    edgeAtom 0 (layeredVertex 0 (c ⟨0, hr⟩)) ∈ layeredSupport r c := by
  rw [layeredSupport, mem_pathEdgeFacts_iff]
  have h0 : (layeredPath r c)[0]'(by simp [layeredPath]) = 0 := rfl
  have h1 : (layeredPath r c)[1]'(by simp [layeredPath]) =
      layeredVertex 0 (c ⟨0, hr⟩) := by
    simp only [layeredPath, List.cons_append, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp; omega)]
    simp
  have hlen : 0 < ((layeredPath r c).zip (layeredPath r c).tail).length := by
    rw [List.length_zip, List.length_tail]
    simp [layeredPath]
  have hpair : ((layeredPath r c).zip (layeredPath r c).tail)[0]'hlen =
      (0, layeredVertex 0 (c ⟨0, hr⟩)) := by
    rw [List.getElem_zip, List.getElem_tail, h0, h1]
  exact hpair ▸ List.getElem_mem hlen

/-- For `r ≥ 1`, the all-`false` and all-`true` layered supports are edge-disjoint. -/
theorem layeredSupport_disjoint_const {r : ℕ} (hr : 1 ≤ r) :
    Disjoint (layeredSupport r (fun _ => false)) (layeredSupport r (fun _ => true)) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  rw [edbAtom_eq_edgeAtom a] at ha hb
  rw [layeredSupport, mem_pathEdgeFacts_iff] at ha hb
  have hpar (b : Bool) {u v : ℕ}
      (he : (u, v) ∈ (layeredPath r (fun _ => b)).zip (layeredPath r (fun _ => b)).tail) :
      (u ≠ 0 → u % 2 = if b then 0 else 1) ∧
      (v ≠ 2 * r + 1 → v % 2 = if b then 0 else 1) ∧
      layeredLayer v = layeredLayer u + 1 := by
    obtain ⟨k, hk, hpair⟩ := List.getElem_of_mem he
    rw [List.length_zip, List.length_tail] at hk
    have hlenLP : (layeredPath r (fun _ => b)).length = r + 2 := by simp [layeredPath]
    have hk' : k < r + 1 := by omega
    rw [List.getElem_zip, List.getElem_tail] at hpair
    have hu : (layeredPath r (fun _ => b))[k]'(by simp [layeredPath]; omega) = u :=
      congrArg Prod.fst hpair
    have hv : (layeredPath r (fun _ => b))[k + 1]'(by simp [layeredPath]; omega) = v :=
      congrArg Prod.snd hpair
    have hmemV (w : ℕ) (hw : w ∈ layeredPath r (fun _ => b)) :
        w = 0 ∨ w = 2 * r + 1 ∨ w % 2 = if b then 0 else 1 := by
      simp only [layeredPath, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_finRange, true_and, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | ⟨j, rfl⟩ | rfl
      · exact Or.inl rfl
      · right; right; cases b <;> simp [layeredVertex]; omega
      · exact Or.inr (Or.inl rfl)
    have hlayer (m : ℕ) (hm : m < r + 2) :
        layeredLayer ((layeredPath r (fun _ => b))[m]'(by simp [layeredPath]; omega)) = m := by
      by_cases hm0 : m = 0
      · subst hm0; exact layeredLayer_zero
      · by_cases hmr : m = r + 1
        · subst hmr
          have : (layeredPath r (fun _ => b))[r + 1]'(by simp [layeredPath]) = 2 * r + 1 := by
            simp only [layeredPath, List.cons_append, List.getElem_cons_succ]
            rw [List.getElem_append_right (by simp)]
            simp
          rw [this, layeredLayer_target]
        · cases m with
          | zero => exact False.elim (hm0 rfl)
          | succ j =>
            have : (layeredPath r (fun _ => b))[j + 1]'(by simp [layeredPath]; omega) =
                layeredVertex j b := by
              simp only [layeredPath, List.cons_append, List.getElem_cons_succ]
              rw [List.getElem_append_left (by simp; omega)]
              simp
            rw [this, layeredLayer_vertex]
    have hlay : layeredLayer v = layeredLayer u + 1 := by
      rw [← hu, ← hv, hlayer (k + 1) (by omega), hlayer k (by omega)]
    refine ⟨fun hne0 => ?_, fun hne1 => ?_, hlay⟩
    · rcases hmemV u (hu ▸ List.getElem_mem _) with h0 | h1 | hmod
      · exact False.elim (hne0 h0)
      · have hlu : layeredLayer u = r + 1 := by rw [h1, layeredLayer_target]
        have hlv : layeredLayer v = k + 1 := by rw [← hv, hlayer (k + 1) (by omega)]
        omega
      · exact hmod
    · rcases hmemV v (hv ▸ List.getElem_mem _) with h0 | h1 | hmod
      · rw [h0, layeredLayer_zero] at hlay; omega
      · exact False.elim (hne1 h1)
      · exact hmod
  have hf := hpar false ha
  have ht := hpar true hb
  by_cases h0 : a.args 0 = 0
  · have hne1 : a.args 1 ≠ 2 * r + 1 := by
      intro h1
      have hlay := hf.2.2
      rw [h0, h1, layeredLayer_zero, layeredLayer_target] at hlay
      omega
    have h1 := hf.2.1 hne1
    have h2 := ht.2.1 hne1
    simp at h1 h2
    omega
  · have h1 := hf.1 h0
    have h2 := ht.1 h0
    simp at h1 h2
    omega

/-- Vertex at position `k ≤ r + 1` along `layeredPath r c`. -/
private def layeredPathVert (r : ℕ) (c : Fin r → Bool) (k : ℕ) : ℕ :=
  if k = 0 then 0
  else if h : k - 1 < r then layeredVertex (k - 1) (c ⟨k - 1, h⟩)
  else 2 * r + 1

private theorem layeredPath_length (r : ℕ) (c : Fin r → Bool) :
    (layeredPath r c).length = r + 2 := by
  simp [layeredPath]

private theorem layeredPath_getElem (r : ℕ) (c : Fin r → Bool) {k : ℕ}
    (hk : k < (layeredPath r c).length) :
    (layeredPath r c)[k] = layeredPathVert r c k := by
  have hk' : k < r + 2 := by simpa only [layeredPath_length] using hk
  cases k with
  | zero => simp [layeredPath, layeredPathVert]
  | succ m =>
    have hcons : layeredPath r c =
        0 :: (((List.finRange r).map fun j => layeredVertex j.1 (c j)) ++ [2 * r + 1]) := rfl
    simp only [hcons, List.getElem_cons_succ, layeredPathVert, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hm : m < r
    · rw [dite_eq_left_of_eq_true (eq_true hm), List.getElem_append_left (by simp [hm]),
        List.getElem_map, List.getElem_finRange]
      rfl
    · have hmr : m = r := by omega
      subst hmr
      rw [dite_eq_right_of_eq_false (eq_false (lt_irrefl m)), List.getElem_append_right (by simp)]
      simp

private theorem layeredLayer_layeredPathVert (r : ℕ) (c : Fin r → Bool) {k : ℕ}
    (hk : k ≤ r + 1) :
    layeredLayer (layeredPathVert r c k) = k := by
  unfold layeredPathVert
  split_ifs with h0 h1
  · subst h0; exact layeredLayer_zero
  · rw [layeredLayer_vertex]; omega
  · have hkr : k = r + 1 := by omega
    subst hkr
    exact layeredLayer_target r

private theorem layeredPathVert_lt (r : ℕ) (c : Fin r → Bool) (k : ℕ) :
    layeredPathVert r c k < 2 * r + 2 := by
  unfold layeredPathVert
  split_ifs with h0 h1
  · omega
  · exact layeredVertex_lt h1 _
  · omega

private theorem mem_layeredSupport_iff {r : ℕ} {c : Fin r → Bool} {u v : ℕ} :
    edgeAtom u v ∈ layeredSupport r c ↔
      ∃ k : ℕ, k ≤ r ∧ u = layeredPathVert r c k ∧ v = layeredPathVert r c (k + 1) := by
  rw [layeredSupport, mem_pathEdgeFacts_iff]
  constructor
  · intro hmem
    obtain ⟨k, hk, hpair⟩ := List.getElem_of_mem hmem
    have hlen : (layeredPath r c).length = r + 2 := layeredPath_length r c
    have hk_lt : k < r + 1 := by
      have := List.length_zip (l₁ := layeredPath r c) (l₂ := (layeredPath r c).tail)
      simp only [List.length_tail, hlen] at this
      omega
    have hk_p : k < (layeredPath r c).length := by omega
    have hk1_p : k + 1 < (layeredPath r c).length := by omega
    have hk_tail : k < (layeredPath r c).tail.length := by simp [hlen]; omega
    have hzip : ((layeredPath r c).zip (layeredPath r c).tail)[k] =
        ((layeredPath r c)[k], (layeredPath r c).tail[k]) := List.getElem_zip
    rw [hzip, List.getElem_tail] at hpair
    obtain ⟨hu, hv⟩ := Prod.mk.inj hpair
    refine ⟨k, Nat.le_of_lt_succ hk_lt, ?_, ?_⟩
    · rw [← hu, layeredPath_getElem r c hk_p]
    · rw [← hv, layeredPath_getElem r c hk1_p]
  · rintro ⟨k, hkr, rfl, rfl⟩
    have hlen : (layeredPath r c).length = r + 2 := layeredPath_length r c
    have hk_p : k < (layeredPath r c).length := by omega
    have hk1_p : k + 1 < (layeredPath r c).length := by omega
    have hk_tail : k < (layeredPath r c).tail.length := by simp [hlen]; omega
    have hk_zip : k < ((layeredPath r c).zip (layeredPath r c).tail).length := by
      rw [List.length_zip, List.length_tail, hlen]; omega
    have hpair : ((layeredPath r c).zip (layeredPath r c).tail)[k]'hk_zip =
        (layeredPathVert r c k, layeredPathVert r c (k + 1)) := by
      rw [List.getElem_zip, List.getElem_tail, layeredPath_getElem r c hk_p,
        layeredPath_getElem r c hk1_p]
    rw [← hpair]
    exact List.getElem_mem hk_zip

theorem layeredSupport_subset_layeredDb (r : ℕ) (c : Fin r → Bool) :
    layeredSupport r c ⊆ layeredDb r := by
  intro e he
  rw [edbAtom_eq_edgeAtom e] at he ⊢
  obtain ⟨k, hkr, hu, hv⟩ := mem_layeredSupport_iff.mp he
  refine mem_layeredDb_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [hu]; exact layeredPathVert_lt r c k
  · rw [hv]; exact layeredPathVert_lt r c (k + 1)
  · rw [hu, hv, layeredLayer_layeredPathVert r c (by omega),
      layeredLayer_layeredPathVert r c (by omega)]

theorem layeredSupport_card (r : ℕ) (c : Fin r → Bool) :
    (layeredSupport r c).card = r + 1 := by
  have hEq : layeredSupport r c =
      (Finset.range (r + 1)).image fun k =>
        edgeAtom (layeredPathVert r c k) (layeredPathVert r c (k + 1)) := by
    ext e
    rw [edbAtom_eq_edgeAtom e, mem_layeredSupport_iff, Finset.mem_image]
    constructor
    · rintro ⟨k, hkr, hu, hv⟩
      exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkr), by rw [hu, hv]⟩
    · rintro ⟨k, hk, hEq⟩
      obtain ⟨hu, hv⟩ := edgeAtom_eq_iff.mp hEq
      exact ⟨k, Nat.le_of_lt_succ (Finset.mem_range.mp hk), hu.symm, hv.symm⟩
  rw [hEq, Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ h
  have h1 := (edgeAtom_eq_iff.mp h).1
  have hl1 := layeredLayer_layeredPathVert r c (k := k₁) (by have := Finset.mem_range.mp hk₁; omega)
  have hl2 := layeredLayer_layeredPathVert r c (k := k₂) (by have := Finset.mem_range.mp hk₂; omega)
  rw [h1] at hl1
  exact hl1.symm.trans hl2

theorem layeredSupport_injective (r : ℕ) : Function.Injective (layeredSupport r) := by
  intro c₁ c₂ hEq
  funext j
  have hmem : edgeAtom (layeredPathVert r c₁ j.1) (layeredPathVert r c₁ (j.1 + 1)) ∈
      layeredSupport r c₂ := by
    rw [← hEq]
    exact mem_layeredSupport_iff.mpr ⟨j.1, Nat.le_of_lt j.2, rfl, rfl⟩
  obtain ⟨k, hkr, hu, hv⟩ := mem_layeredSupport_iff.mp hmem
  have hjk : j.1 = k := by
    have hl1 := layeredLayer_layeredPathVert r c₁ (k := j.1) (by omega)
    have hl2 := layeredLayer_layeredPathVert r c₂ (k := k) (by omega)
    rw [hu] at hl1
    exact hl1.symm.trans hl2
  subst hjk
  have hv' : layeredVertex j.1 (c₁ j) = layeredVertex j.1 (c₂ j) := by
    simpa only [layeredPathVert, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, j.2, ↓reduceDIte] using hv
  exact layeredVertex_inj hv'

private theorem layeredSupport_entails (r : ℕ) (c : Fin r → Bool) :
    Entails (tcProg ℕ) (layeredSupport r c) (.inr (pathAtom 0 (2 * r + 1))) := by
  rw [tcProg_entails_path_iff]
  have hreach : ∀ k ≤ r + 1, 1 ≤ k →
      Relation.TransGen (dbDigraph (layeredSupport r c)).Adj 0 (layeredPathVert r c k) := by
    intro k hk hk1
    induction k with
    | zero => omega
    | succ m ih =>
      have hedge : (dbDigraph (layeredSupport r c)).Adj (layeredPathVert r c m)
          (layeredPathVert r c (m + 1)) := by
        rw [dbDigraph_adj_iff, mem_layeredSupport_iff]
        exact ⟨m, by omega, rfl, rfl⟩
      rcases eq_or_ne m 0 with rfl | hm0
      · exact Relation.TransGen.single (by simpa [layeredPathVert] using hedge)
      · exact Relation.TransGen.tail (ih (by omega) (by omega)) hedge
  have hlast : layeredPathVert r c (r + 1) = 2 * r + 1 := by
    simp [layeredPathVert]
  rw [← hlast]
  exact hreach (r + 1) (le_refl _) (Nat.succ_pos r)

private theorem layeredSupport_minimal (r : ℕ) (c : Fin r → Bool) :
    layeredSupport r c ∈ minimalSupports (tcProg ℕ) (layeredInstance r) := by
  rw [mem_minimalSupports_iff (P := tcProg ℕ), isMinimalSupport_iff (P := tcProg ℕ)]
  refine ⟨⟨layeredSupport_subset_layeredDb r c, ?_⟩, ?_⟩
  · simpa only [layeredInstance, Finset.empty_union] using layeredSupport_entails r c
  · intro S' hS' hEnt'
    simp only [layeredInstance, Finset.empty_union] at hEnt'
    have hWalk := (tcProg_entails_path_iff S' 0 (2 * r + 1)).mp hEnt'
    obtain ⟨e, heF, heNotS'⟩ := Finset.exists_of_ssubset hS'
    rw [edbAtom_eq_edgeAtom e] at heF heNotS'
    obtain ⟨k, hkr, hu, hv⟩ := mem_layeredSupport_iff.mp heF
    -- No edge in `S'` can cross from layer `≤ k` to layer `> k`.
    have hclosed : ∀ u v, (dbDigraph S').Adj u v → layeredLayer u ≤ k → layeredLayer v ≤ k := by
      intro u v huv hlu
      have huvF : edgeAtom u v ∈ layeredSupport r c := hS'.subset (dbDigraph_adj_iff.mp huv)
      obtain ⟨m, hmr, hmu, hmv⟩ := mem_layeredSupport_iff.mp huvF
      have hmlu : layeredLayer u = m := by
        rw [hmu]; exact layeredLayer_layeredPathVert r c (by omega)
      have hmlv : layeredLayer v = m + 1 := by
        rw [hmv]; exact layeredLayer_layeredPathVert r c (by omega)
      have hmk : m ≠ k := by
        intro hEq
        subst hEq
        have heEq : edgeAtom u v = edgeAtom (e.args 0) (e.args 1) := by
          rw [hmu, hmv, hu, hv]
        exact heNotS' (heEq ▸ dbDigraph_adj_iff.mp huv)
      omega
    have hwalk_le : ∀ v, Relation.TransGen (dbDigraph S').Adj 0 v → layeredLayer v ≤ k := by
      intro v hv
      have h0 : layeredLayer 0 ≤ k := by rw [layeredLayer_zero]; exact Nat.zero_le k
      induction hv with
      | single h => exact hclosed _ _ h h0
      | tail _ h ih => exact hclosed _ _ h ih
    have hfin : layeredLayer (2 * r + 1) ≤ k := hwalk_le (2 * r + 1) hWalk
    rw [layeredLayer_target] at hfin
    omega

/-- Extract a layered choice `c : Fin r → Bool` whose path edge set is contained in any database
`S ⊆ layeredDb r` admitting a walk from `0` to `2r + 1`. -/
private theorem exists_layeredSupport_subset_of_walk {r : ℕ} {S : Database tcSig ℕ}
    (hS : S ⊆ layeredDb r) (hWalk : Relation.TransGen (dbDigraph S).Adj 0 (2 * r + 1)) :
    ∃ c : Fin r → Bool, layeredSupport r c ⊆ S := by
  -- Convert the walk to a chain `p` starting at `0` and ending at `2 * r + 1`.
  obtain ⟨p, _, hs, ht, hchain⟩ :=
    (transGen_adj_iff_exists_isDipath (G := dbDigraph S) (by omega : (0 : ℕ) ≠ 2 * r + 1)).mp hWalk
  have hAdj : ∀ e ∈ p.zip p.tail, edgeAtom e.1 e.2 ∈ S := fun e he =>
    dbDigraph_adj_iff.mp ((Digraph.isChain_iff_forall_mem_zip_tail.mp hchain) e he)
  have hStep : ∀ k, (hk : k + 1 < p.length) →
      edgeAtom p[k] p[k + 1] ∈ S ∧
        layeredLayer p[k + 1] = layeredLayer p[k] + 1 ∧
        p[k] < 2 * r + 2 ∧ p[k + 1] < 2 * r + 2 := by
    intro k hk
    have hk_zip : k < (p.zip p.tail).length := by
      rw [List.length_zip, List.length_tail]; omega
    have hpair : (p.zip p.tail)[k]'hk_zip = (p[k], p[k + 1]) := by
      rw [List.getElem_zip, List.getElem_tail]
    have hmem : edgeAtom p[k] p[k + 1] ∈ S := hAdj _ (hpair ▸ List.getElem_mem hk_zip)
    have hdb := mem_layeredDb_iff.mp (hS hmem)
    exact ⟨hmem, hdb.2.2, hdb.1, hdb.2.1⟩
  have hne : p ≠ [] := by
    intro hnil
    rw [hnil] at hs
    simp at hs
  have hp0 : p[0]'(List.length_pos_of_ne_nil hne) = 0 := by
    rw [List.head?_eq_some_head hne, Option.some.injEq] at hs
    rw [← List.head_eq_getElem_zero hne, hs]
  have hplast : p[p.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) =
      2 * r + 1 := by
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at ht
    rw [← List.getLast_eq_getElem hne, ht]
  have hlayer_get : ∀ k, (hk : k < p.length) → layeredLayer p[k] = k := by
    intro k hk
    induction k with
    | zero => rw [hp0]; exact layeredLayer_zero
    | succ m ih =>
      have hst := hStep m hk
      rw [hst.2.1, ih (Nat.lt_of_succ_lt hk)]
  have hlen : p.length = r + 2 := by
    have hl := hlayer_get (p.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)
    rw [hplast, layeredLayer_target] at hl
    have hpos := List.length_pos_of_ne_nil hne
    omega
  let c : Fin r → Bool := fun j => decide (p[j.1 + 1]'(by omega) = 2 * j.1 + 2)
  have hp_eq : ∀ k, (hk : k ≤ r + 1) → p[k]'(by omega) = layeredPathVert r c k := by
    intro k hk
    unfold layeredPathVert
    split_ifs with h0 h1
    · subst h0; exact hp0
    · have hl : layeredLayer (p[k]'(by omega)) = k := hlayer_get k (by omega)
      simp only [layeredLayer] at hl
      have hcases : p[k]'(by omega) = 2 * (k - 1) + 1 ∨ p[k]'(by omega) = 2 * (k - 1) + 2 := by
        omega
      have hk1 : k - 1 + 1 = k := by omega
      rcases hcases with hodd | heven
      · have hcf : c ⟨k - 1, h1⟩ = false := by
          simp only [c, decide_eq_false_iff_not]
          have : p[k - 1 + 1]'(by omega) = p[k]'(by omega) := by congr 1
          rw [this, hodd]
          omega
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, layeredVertex]
        omega
      · have hct : c ⟨k - 1, h1⟩ = true := by
          simp only [c, decide_eq_true_eq]
          have : p[k - 1 + 1]'(by omega) = p[k]'(by omega) := by congr 1
          rw [this, heven]
        simp only [hct, ↓reduceIte, layeredVertex]
        omega
    · have hkr : k = r + 1 := by omega
      subst hkr
      have : p[r + 1]'(by omega) = p[p.length - 1]'(by omega) := by congr 1; omega
      rw [this, hplast]
  refine ⟨c, fun e he => ?_⟩
  rw [edbAtom_eq_edgeAtom e] at he ⊢
  obtain ⟨k, hkr, hu, hv⟩ := mem_layeredSupport_iff.mp he
  have hst := (hStep k (by omega)).1
  rw [hp_eq k (by omega), hp_eq (k + 1) (by omega)] at hst
  rwa [hu, hv]

/-- Exact characterization of the minimal supports of `(∅, D_r, Path(0, 2r + 1))`:
they are precisely the `2^r` path-edge sets `layeredSupport r c` (`c : Fin r → Bool`), each of
cardinality `r + 1` (`main.tex:308-311, 810-818`). -/
theorem layered_minimalSupports_eq_image (r : ℕ) :
    minimalSupports (tcProg ℕ) (layeredInstance r) =
      Finset.univ.image (layeredSupport r) := by
  ext S
  rw [Finset.mem_image]
  constructor
  · intro hS
    have hSmin := (isMinimalSupport_iff (P := tcProg ℕ)).mp
      ((mem_minimalSupports_iff (P := tcProg ℕ)).mp hS)
    have hSsub : S ⊆ layeredDb r := hSmin.1.1
    have hSent : Entails (tcProg ℕ) S (.inr (pathAtom 0 (2 * r + 1))) := by
      simpa only [layeredInstance, Finset.empty_union] using hSmin.1.2
    obtain ⟨c, hcSub⟩ := exists_layeredSupport_subset_of_walk hSsub
      ((tcProg_entails_path_iff S 0 (2 * r + 1)).mp hSent)
    refine ⟨c, Finset.mem_univ c, ?_⟩
    by_contra hne
    have hssub : layeredSupport r c ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hcSub, hne⟩
    have hEntC : Entails (tcProg ℕ) ((layeredInstance r).exog ∪ layeredSupport r c)
        (layeredInstance r).goal := by
      simp only [layeredInstance, Finset.empty_union]
      exact layeredSupport_entails r c
    exact hSmin.2 (layeredSupport r c) hssub hEntC
  · rintro ⟨c, _, rfl⟩
    exact layeredSupport_minimal r c

/-- Exact counts for the layered family (`main.tex:310, 813-818`):
for `r ≥ 1`, `|D_r| = 4r`, `|S_{Π_tc, D_r, A_r}| = 2^r`, every minimal support has cardinality
`r + 1`, and `S_{Π_tc, D_r, A_r}` is nonempty. -/
theorem layered_minimalSupports_exact {r : ℕ} (hr : 1 ≤ r) :
    (layeredInstance r).endog.card = 4 * r ∧
      (minimalSupports (tcProg ℕ) (layeredInstance r)).card = 2 ^ r ∧
      (minimalSupports (tcProg ℕ) (layeredInstance r)).Nonempty ∧
      (∀ S ∈ minimalSupports (tcProg ℕ) (layeredInstance r), S.card = r + 1) := by
  have himg := layered_minimalSupports_eq_image r
  refine ⟨layeredDb_card hr, ?_, ?_, ?_⟩
  · rw [himg, Finset.card_image_of_injective _ (layeredSupport_injective r),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · rw [himg]
    exact ⟨layeredSupport r (fun _ => false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · intro S hS
    rw [himg, Finset.mem_image] at hS
    obtain ⟨c, _, rfl⟩ := hS
    exact layeredSupport_card r c

/-- Maximum support size of a finite support family (defined via `Finset.sup`). -/
noncomputable def maxSupportCard {Sig : Signature.{u, v}} {Var : Type w} {Const : Type t}
    [DecidableEq Const]
    (P : Program Sig Var Const) (I : PartitionedInstance Sig Const) : ℕ :=
  (minimalSupports P I).sup Finset.card

theorem maxSupportCard_layered {r : ℕ} (hr : 1 ≤ r) :
    maxSupportCard (tcProg ℕ) (layeredInstance r) = r + 1 := by
  obtain ⟨_, _, ⟨S₀, hS₀⟩, hall⟩ := layered_minimalSupports_exact hr
  apply le_antisymm
  · exact Finset.sup_le fun S hS => le_of_eq (hall S hS)
  · calc r + 1 = S₀.card := (hall S₀ hS₀).symm
      _ ≤ (minimalSupports (tcProg ℕ) (layeredInstance r)).sup Finset.card :=
        Finset.le_sup (f := Finset.card) hS₀

/-- **Theorem `thm:separation`** (`main.tex:251-266`):
1. For every fixed UCQ `q`, disjoint partition `D = D^x ∪ D^n`, and answer `ā`, every minimal
   support `S ∈ S_{q, D, ā}` satisfies `|S| ≤ m(q)` and
   `|S_{q, D, ā}| ≤ ∑_{i=0}^{m(q)} C(|D^n|, i)`.
2. For the fixed positive-length transitive-closure program `Π_tc`, the all-endogenous family
   `(∅, D_r, A_r)_{r ≥ 1}` satisfies `|D_r| = 4r`, `max_{S ∈ S} |S| = r + 1` (hence
   `Θ(|D_r|)`), and `|S| = 2^r = 2^{|D_r|/4}` (hence `2^{Ω(|D_r|)}`). -/
theorem thm_separation :
    (∀ {Sig : Signature.{u, v}} {Var : Type w} {Const : Type t}
        [DecidableEq Const] {k : ℕ}
        (q : UCQ Sig Var Const k) (Dx Dn : Database Sig Const) (a : Fin k → Const),
        (∀ S ∈ ucqMinimalSupports q Dx Dn a, S.card ≤ q.maxBodySize) ∧
          (ucqMinimalSupports q Dx Dn a).card ≤
            ∑ i ∈ Finset.range (q.maxBodySize + 1), Dn.card.choose i) ∧
      (Asymptotics.IsTheta Filter.atTop
          (fun r : ℕ => (maxSupportCard (tcProg ℕ) (layeredInstance r) : ℝ))
          (fun r : ℕ => ((layeredInstance r).endog.card : ℝ)) ∧
        ∀ r : ℕ, 1 ≤ r →
          (layeredInstance r).endog.card = 4 * r ∧
          maxSupportCard (tcProg ℕ) (layeredInstance r) = r + 1 ∧
          (minimalSupports (tcProg ℕ) (layeredInstance r)).card = 2 ^ r ∧
          (2 : ℕ) ^ ((layeredInstance r).endog.card / 4) ≤
            (minimalSupports (tcProg ℕ) (layeredInstance r)).card) := by
  refine ⟨fun q Dx Dn a =>
      ⟨fun _ hS => ucq_minimalSupport_card_le q Dx Dn a hS,
        ucq_minimalSupports_card_le q Dx Dn a⟩,
    ?_, ?_⟩
  · constructor
    · rw [Asymptotics.isBigO_iff]
      refine ⟨(1 : ℝ) / 2, Filter.eventually_atTop.mpr ⟨1, fun r hr => ?_⟩⟩
      rw [maxSupportCard_layered hr, (layered_minimalSupports_exact hr).1,
        Real.norm_natCast, Real.norm_natCast]
      have hr' : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      push_cast
      linarith
    · rw [Asymptotics.isBigO_iff]
      refine ⟨(4 : ℝ), Filter.eventually_atTop.mpr ⟨1, fun r hr => ?_⟩⟩
      rw [maxSupportCard_layered hr, (layered_minimalSupports_exact hr).1,
        Real.norm_natCast, Real.norm_natCast]
      push_cast
      linarith
  · intro r hr
    obtain ⟨hD, hS, _, _⟩ := layered_minimalSupports_exact hr
    refine ⟨hD, maxSupportCard_layered hr, hS, ?_⟩
    rw [hD, hS, Nat.mul_div_cancel_left r (by omega : 0 < 4)]

end LayeredGraphs

end Papers.arxiv_2607_16443
