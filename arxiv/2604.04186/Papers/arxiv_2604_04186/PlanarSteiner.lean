module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Hsien-Chih Chang, Jonathan
   Conroy, Arnold Filtser, Eunjin Oh, Nicole Wein, Da Wei Zheng, "DAG Covers for Structured
   Graphs: The Steiner Point Effect", arXiv:2604.04186, https://arxiv.org/abs/2604.04186.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04186.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2604_04186.NonSteinerLB
import Papers.arxiv_2604_04186.PlanarPathCover
import Papers.arxiv_2604_04186.VertexGadget

/-!
# Steiner DAG Cover for Planar Digraphs (Theorem 4)

Formalizes Section 5, Theorem 4 (`thm:planar`, `main.tex` lines
808–929) of Bhore–Chang–Conroy–Filtser–Oh–Wein–Zheng, *"DAG Covers for Structured Graphs: The
Steiner Point Effect"* (`arXiv:2604.04186`):

Given an `n`-vertex positively weighted planar digraph `G = (V, E, w)` with aspect ratio `Φ` and
any `ε ∈ (0, 1)`, `G` admits a `(1 + ε, 2, O(n · ε⁻¹ · log² n · log Φ))`-Steiner DAG cover.

Construction:
1. Build a planar path cover `(path, assoc, coverSet)` via Lemma 2 (`exists_planar_path_cover`).
2. Recursively split each simple dipath `P` at its midpoint centroid (`centroidsOf`), associating
   every `y ∈ P` with `≤ Nat.log 2 |P| + 1` centroid vertices `Q(y, P)`.
3. Set `X_v = ⋃_{i ∈ assoc v} ⋃_{y ∈ coverSet v i} Q(y, path i)` and `A_x = {v | x ∈ X_v}`.
4. Fix an arbitrary total order `σ : V ≃ Fin n` and its reversal `σ_rev`, and stack the
   subset-restricted vertex Steiner gadgets (`VertexGadget.gadgetUnion`) for `(A_x, x)` under `σ`
   and `σ_rev` into two DAGs `D_σ` and `D_{σ⁻¹}`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_04186

open scoped ENNReal

universe u

section PathCentroidHierarchy

/-- Centroid indices encountered while descending the binary centroid decomposition of the
discrete interval `[lo, hi]` toward index `idx` (Section 5, `Q(y, P)`). -/
private def centroidsOf (lo hi idx : ℕ) : Finset ℕ :=
  if _h : lo ≤ hi then
    let mid := (lo + hi) / 2
    if idx = mid then {mid}
    else if idx < mid then
      if lo < mid then insert mid (centroidsOf lo (mid - 1) idx) else {mid}
    else
      if mid < hi then insert mid (centroidsOf (mid + 1) hi idx) else {mid}
  else ∅
termination_by hi - lo
decreasing_by
  · omega
  · omega

private lemma mid_mem_centroidsOf {lo hi idx : ℕ} (h : lo ≤ hi) :
    (lo + hi) / 2 ∈ centroidsOf lo hi idx := by
  rw [centroidsOf]
  simp only [h, ↓reduceDIte]
  split_ifs <;> simp

private lemma mem_centroidsOf_bounds {lo hi idx m : ℕ} (hm : m ∈ centroidsOf lo hi idx) :
    lo ≤ m ∧ m ≤ hi := by
  suffices ∀ d : ℕ, ∀ lo hi : ℕ, hi - lo = d → m ∈ centroidsOf lo hi idx → lo ≤ m ∧ m ≤ hi from
    this (hi - lo) lo hi rfl hm
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro lo hi hd hmem
    rw [centroidsOf] at hmem
    by_cases hle : lo ≤ hi
    · simp only [hle, ↓reduceDIte] at hmem
      set mid := (lo + hi) / 2
      have hmid_lo : lo ≤ mid := by omega
      have hmid_hi : mid ≤ hi := by omega
      split_ifs at hmem with h1 h2 h3 h4
      · rw [Finset.mem_singleton.mp hmem]; exact ⟨hmid_lo, hmid_hi⟩
      · rcases Finset.mem_insert.mp hmem with rfl | hrec
        · exact ⟨hmid_lo, hmid_hi⟩
        · have hsub := ih (mid - 1 - lo) (by omega) lo (mid - 1) rfl hrec
          omega
      · rw [Finset.mem_singleton.mp hmem]; exact ⟨hmid_lo, hmid_hi⟩
      · rcases Finset.mem_insert.mp hmem with rfl | hrec
        · exact ⟨hmid_lo, hmid_hi⟩
        · have hsub := ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl hrec
          omega
      · rw [Finset.mem_singleton.mp hmem]; exact ⟨hmid_lo, hmid_hi⟩
    · simp only [hle, ↓reduceDIte] at hmem
      exact (Finset.notMem_empty _ hmem).elim

private lemma centroidsOf_card_le {lo hi idx : ℕ} (hle : lo ≤ hi) :
    (centroidsOf lo hi idx).card ≤ Nat.log 2 (hi - lo + 1) + 1 := by
  suffices ∀ n : ℕ, ∀ lo hi : ℕ, lo ≤ hi → hi - lo + 1 = n →
      (centroidsOf lo hi idx).card ≤ Nat.log 2 n + 1 from
    this (hi - lo + 1) lo hi hle rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro lo hi hle hn
    rw [centroidsOf]
    simp only [hle, ↓reduceDIte]
    set mid := (lo + hi) / 2
    split_ifs with h1 h2 h3 h4
    · simp
    · have hsub_len : (mid - 1) - lo + 1 ≤ n / 2 := by omega
      have hn2 : 2 ≤ n := by omega
      have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by norm_num) hn2
      have hrec := ih ((mid - 1) - lo + 1) (by omega) lo (mid - 1) (by omega) rfl
      have hmono : Nat.log 2 ((mid - 1) - lo + 1) ≤ Nat.log 2 (n / 2) :=
        Nat.log_mono_right hsub_len
      have hins := Finset.card_insert_le mid (centroidsOf lo (mid - 1) idx)
      omega
    · simp
    · have hsub_len : hi - (mid + 1) + 1 ≤ n / 2 := by omega
      have hn2 : 2 ≤ n := by omega
      have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 :=
        Nat.log_of_one_lt_of_le (by norm_num) hn2
      have hrec := ih (hi - (mid + 1) + 1) (by omega) (mid + 1) hi (by omega) rfl
      have hmono : Nat.log 2 (hi - (mid + 1) + 1) ≤ Nat.log 2 (n / 2) :=
        Nat.log_mono_right hsub_len
      have hins := Finset.card_insert_le mid (centroidsOf (mid + 1) hi idx)
      omega
    · simp

private lemma exists_mem_centroidsOf_inter {lo hi i j : ℕ}
    (hlo : lo ≤ i) (hij : i ≤ j) (hhi : j ≤ hi) :
    ∃ m : ℕ, m ∈ centroidsOf lo hi i ∧ m ∈ centroidsOf lo hi j ∧ i ≤ m ∧ m ≤ j := by
  suffices ∀ d : ℕ, ∀ lo hi : ℕ, hi - lo = d → lo ≤ i → i ≤ j → j ≤ hi →
      ∃ m : ℕ, m ∈ centroidsOf lo hi i ∧ m ∈ centroidsOf lo hi j ∧ i ≤ m ∧ m ≤ j from
    this (hi - lo) lo hi rfl hlo hij hhi
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro lo hi hd hlo hij hhi
    have hle : lo ≤ hi := le_trans (le_trans hlo hij) hhi
    set mid := (lo + hi) / 2
    by_cases hmid : i ≤ mid ∧ mid ≤ j
    · exact ⟨mid, mid_mem_centroidsOf hle, mid_mem_centroidsOf hle, hmid.1, hmid.2⟩
    · by_cases hjlt : j < mid
      · have hilt : i < mid := lt_of_le_of_lt hij hjlt
        have hlo_lt : lo < mid := lt_of_le_of_lt hlo hilt
        obtain ⟨m, hmi, hmj, him, hmj'⟩ :=
          ih (mid - 1 - lo) (by omega) lo (mid - 1) rfl hlo hij (by omega)
        have hmi' : m ∈ centroidsOf lo hi i := by
          rw [centroidsOf]
          simp only [hle, ↓reduceDIte]
          split_ifs <;> first | exact Finset.mem_insert_of_mem hmi | omega
        have hmj'' : m ∈ centroidsOf lo hi j := by
          rw [centroidsOf]
          simp only [hle, ↓reduceDIte]
          split_ifs <;> first | exact Finset.mem_insert_of_mem hmj | omega
        exact ⟨m, hmi', hmj'', him, hmj'⟩
      · have hgt : mid < i := by omega
        have hjgt : mid < j := lt_of_lt_of_le hgt hij
        have hmid_lt : mid < hi := lt_of_lt_of_le hjgt hhi
        obtain ⟨m, hmi, hmj, him, hmj'⟩ :=
          ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl (by omega) hij hhi
        have hmi' : m ∈ centroidsOf lo hi i := by
          rw [centroidsOf]
          simp only [hle, ↓reduceDIte]
          split_ifs <;> first | exact Finset.mem_insert_of_mem hmi | omega
        have hmj'' : m ∈ centroidsOf lo hi j := by
          rw [centroidsOf]
          simp only [hle, ↓reduceDIte]
          split_ifs <;> first | exact Finset.mem_insert_of_mem hmj | omega
        exact ⟨m, hmi', hmj'', him, hmj'⟩

end PathCentroidHierarchy

section SteinerPairEmbedding

variable {V S₁ S₂ : Type*}

/-- Embed a Steiner digraph `D` on `V ⊕ S₁` into `V ⊕ (S₁ ⊕ S₂)` leaving `S₂` isolated. -/
private def embedLeft (D : WeightedDigraph (V ⊕ S₁)) (S₂ : Type*) :
    WeightedDigraph (V ⊕ (S₁ ⊕ S₂)) where
  Adj
    | .inl u, .inl v => D.Adj (.inl u) (.inl v)
    | .inl u, .inr (.inl s) => D.Adj (.inl u) (.inr s)
    | .inr (.inl s), .inl v => D.Adj (.inr s) (.inl v)
    | .inr (.inl s), .inr (.inl t) => D.Adj (.inr s) (.inr t)
    | _, _ => False
  loopless
    | .inl u, h => D.loopless (.inl u) h
    | .inr (.inl s), h => D.loopless (.inr s) h
    | .inr (.inr _), h => h
  weight
    | .inl u, .inl v => D.weight (.inl u) (.inl v)
    | .inl u, .inr (.inl s) => D.weight (.inl u) (.inr s)
    | .inr (.inl s), .inl v => D.weight (.inr s) (.inl v)
    | .inr (.inl s), .inr (.inl t) => D.weight (.inr s) (.inr t)
    | _, _ => 0
  weight_nonneg {x y} h := by
    cases x with
    | inl u => cases y with
      | inl v => exact D.weight_nonneg h
      | inr t => cases t with
        | inl s => exact D.weight_nonneg h
        | inr _ => exact False.elim h
    | inr t => cases t with
      | inl s => cases y with
        | inl v => exact D.weight_nonneg h
        | inr t' => cases t' with
          | inl s' => exact D.weight_nonneg h
          | inr _ => exact False.elim h
      | inr _ => exact False.elim h

private def pullbackEquiv {W U : Type*} (e : W ≃ U) (D : WeightedDigraph U) :
    WeightedDigraph W where
  Adj u v := D.Adj (e u) (e v)
  loopless u h := D.loopless (e u) h
  weight u v := D.weight (e u) (e v)
  weight_nonneg h := D.weight_nonneg h

private def embedRight (S₁ : Type*) (D : WeightedDigraph (V ⊕ S₂)) :
    WeightedDigraph (V ⊕ (S₁ ⊕ S₂)) :=
  pullbackEquiv (Equiv.sumCongr (Equiv.refl V) (Equiv.sumComm S₁ S₂)) (embedLeft D S₁)

private def liftLeft : V ⊕ S₁ → V ⊕ (S₁ ⊕ S₂)
  | .inl v => .inl v
  | .inr s => .inr (.inl s)

private lemma liftLeft_injective :
    Function.Injective (liftLeft (V := V) (S₁ := S₁) (S₂ := S₂)) := by
  intro a b h
  cases a with
  | inl u => cases b with
    | inl v => exact congrArg Sum.inl (Sum.inl.inj h)
    | inr _ => cases h
  | inr s => cases b with
    | inl _ => cases h
    | inr t => exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))

private lemma embedLeft_adj_lift {D : WeightedDigraph (V ⊕ S₁)} {a b : V ⊕ S₁} :
    (embedLeft D S₂).Adj (liftLeft a) (liftLeft b) ↔ D.Adj a b := by
  cases a <;> cases b <;> rfl

private lemma embedLeft_weight_lift {D : WeightedDigraph (V ⊕ S₁)} {a b : V ⊕ S₁} :
    (embedLeft D S₂).weight (liftLeft a) (liftLeft b) = D.weight a b := by
  cases a <;> cases b <;> rfl

private lemma embedLeft_not_adj_right_in {D : WeightedDigraph (V ⊕ S₁)}
    (x : V ⊕ (S₁ ⊕ S₂)) (s : S₂) : ¬ (embedLeft D S₂).Adj x (.inr (.inr s)) := by
  cases x with
  | inl _ => intro h; exact h
  | inr t => cases t <;> (intro h; exact h)

private lemma embedLeft_not_adj_right_out {D : WeightedDigraph (V ⊕ S₁)}
    (s : S₂) (y : V ⊕ (S₁ ⊕ S₂)) : ¬ (embedLeft D S₂).Adj (.inr (.inr s)) y := by
  intro h; exact h

private lemma embedLeft_isDAG [Finite V] [Finite S₁] {D : WeightedDigraph (V ⊕ S₁)}
    (hD : D.IsDAG) : (embedLeft D S₂).IsDAG := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype S₁ := Fintype.ofFinite S₁
  obtain ⟨ord, hord⟩ := hD.exists_topologicalOrder
  rw [WeightedDigraph.isTopologicalOrder_iff] at hord
  let rk : V ⊕ (S₁ ⊕ S₂) → ℕ
    | .inl u => (ord (.inl u)).1
    | .inr (.inl s) => (ord (.inr s)).1
    | .inr (.inr _) => 0
  refine WeightedDigraph.isDAG_of_rank rk fun x y hxy ↦ ?_
  cases x with
  | inl u => cases y with
    | inl v => exact hord hxy
    | inr t => cases t with
      | inl s => exact hord hxy
      | inr s => exact (embedLeft_not_adj_right_in _ s hxy).elim
  | inr t => cases t with
    | inl s => cases y with
      | inl v => exact hord hxy
      | inr t' => cases t' with
        | inl s' => exact hord hxy
        | inr s' => exact (embedLeft_not_adj_right_in _ s' hxy).elim
    | inr s => exact (embedLeft_not_adj_right_out s _ hxy).elim

private lemma embedLeft_dist_inl (D : WeightedDigraph (V ⊕ S₁)) (u v : V) :
    (embedLeft D S₂).dist (.inl u) (.inl v) = D.dist (.inl u) (.inl v) := by
  apply le_antisymm
  · rw [WeightedDigraph.le_dist_iff]
    intro p
    have hmap : ∀ {a b : V ⊕ S₁} (w : D.DWalk a b),
        ∃ w' : (embedLeft D S₂).DWalk (liftLeft a) (liftLeft b),
          w'.walkWeight = w.walkWeight := by
      intro a b w
      induction w with
      | nil => exact ⟨.nil, by simp⟩
      | @cons a b c hab q ih =>
        obtain ⟨q', hq'⟩ := ih
        refine ⟨.cons (embedLeft_adj_lift.mpr hab) q', ?_⟩
        rw [WeightedDigraph.DWalk.walkWeight_cons, WeightedDigraph.DWalk.walkWeight_cons,
          embedLeft_weight_lift, hq']
    obtain ⟨p', hp'⟩ := hmap p
    exact hp' ▸ (embedLeft D S₂).dist_le_walkWeight p'
  · rw [WeightedDigraph.le_dist_iff]
    intro p
    have hpull : ∀ {a b : V ⊕ S₁}
        (w : (embedLeft D S₂).DWalk (liftLeft a) (liftLeft b)),
        ∃ w' : D.DWalk a b, w'.walkWeight = w.walkWeight := by
      intro a b w
      generalize ha : liftLeft (S₂ := S₂) a = x₁ at w
      generalize hb : liftLeft (S₂ := S₂) b = x₂ at w
      induction w generalizing a b with
      | nil =>
        have hab : a = b := liftLeft_injective (ha.trans hb.symm)
        subst hab
        exact ⟨.nil, by simp⟩
      | @cons x₁ x₂ x₃ h₁₂ q ih =>
        subst ha
        cases x₂ with
        | inl z =>
          obtain ⟨q', hq'⟩ := ih (a := .inl z) rfl hb
          refine ⟨.cons (embedLeft_adj_lift.mp h₁₂) q', ?_⟩
          rw [WeightedDigraph.DWalk.walkWeight_cons, WeightedDigraph.DWalk.walkWeight_cons,
            ← embedLeft_weight_lift (a := a) (b := .inl z), hq']
          rfl
        | inr t₂ =>
          cases t₂ with
          | inl s₂ =>
            obtain ⟨q', hq'⟩ := ih (a := .inr s₂) rfl hb
            refine ⟨.cons (embedLeft_adj_lift.mp h₁₂) q', ?_⟩
            rw [WeightedDigraph.DWalk.walkWeight_cons, WeightedDigraph.DWalk.walkWeight_cons,
              ← embedLeft_weight_lift (a := a) (b := .inr s₂), hq']
            rfl
          | inr s₂ => exact (embedLeft_not_adj_right_in _ s₂ h₁₂).elim
    obtain ⟨p', hp'⟩ := hpull (a := .inl u) (b := .inl v) p
    exact hp' ▸ D.dist_le_walkWeight p'

private lemma embedLeft_edgeCount (D : WeightedDigraph (V ⊕ S₁)) :
    ({e : (V ⊕ (S₁ ⊕ S₂)) × (V ⊕ (S₁ ⊕ S₂)) | (embedLeft D S₂).Adj e.1 e.2}).ncard =
      ({e : (V ⊕ S₁) × (V ⊕ S₁) | D.Adj e.1 e.2}).ncard := by
  have heq : {e : (V ⊕ (S₁ ⊕ S₂)) × (V ⊕ (S₁ ⊕ S₂)) | (embedLeft D S₂).Adj e.1 e.2} =
      (fun p : (V ⊕ S₁) × (V ⊕ S₁) ↦ (liftLeft p.1, liftLeft p.2)) ''
        {e : (V ⊕ S₁) × (V ⊕ S₁) | D.Adj e.1 e.2} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
    constructor
    · intro hadj
      cases x with
      | inl u => cases y with
        | inl v => exact ⟨.inl u, .inl v, hadj, rfl⟩
        | inr t => cases t with
          | inl s => exact ⟨.inl u, .inr s, hadj, rfl⟩
          | inr s => exact (embedLeft_not_adj_right_in _ s hadj).elim
      | inr t => cases t with
        | inl s => cases y with
          | inl v => exact ⟨.inr s, .inl v, hadj, rfl⟩
          | inr t' => cases t' with
            | inl s' => exact ⟨.inr s, .inr s', hadj, rfl⟩
            | inr s' => exact (embedLeft_not_adj_right_in _ s' hadj).elim
        | inr s => exact (embedLeft_not_adj_right_out s _ hadj).elim
    · rintro ⟨a, b, hab, hpair⟩
      have hx : liftLeft (S₂ := S₂) a = x := congrArg Prod.fst hpair
      have hy : liftLeft (S₂ := S₂) b = y := congrArg Prod.snd hpair
      rw [← hx, ← hy]
      exact embedLeft_adj_lift.mpr hab
  rw [heq]
  exact Set.ncard_image_of_injective _ (fun p q h ↦
    Prod.ext (liftLeft_injective (congrArg Prod.fst h))
      (liftLeft_injective (congrArg Prod.snd h)))

private lemma pullbackEquiv_isDAG {W U : Type*} [Finite U] (e : W ≃ U) {D : WeightedDigraph U}
    (hD : D.IsDAG) : (pullbackEquiv e D).IsDAG := by
  have : Fintype U := Fintype.ofFinite U
  obtain ⟨ord, hord⟩ := hD.exists_topologicalOrder
  rw [WeightedDigraph.isTopologicalOrder_iff] at hord
  exact WeightedDigraph.isDAG_of_rank (fun w ↦ (ord (e w)).1) (fun _ _ h ↦ hord h)

private lemma pullbackEquiv_dist {W U : Type*} (e : W ≃ U) (D : WeightedDigraph U) (u v : W) :
    (pullbackEquiv e D).dist u v = D.dist (e u) (e v) := by
  apply le_antisymm
  · rw [WeightedDigraph.le_dist_iff]
    intro p
    have hpull : ∀ {x y : U} (w : D.DWalk x y) (a b : W),
        e a = x → e b = y → ∃ w' : (pullbackEquiv e D).DWalk a b, w'.walkWeight = w.walkWeight := by
      intro x y w
      induction w with
      | nil =>
        intro a b ha hb
        have hab : a = b := e.injective (ha.trans hb.symm)
        subst hab
        exact ⟨.nil, by simp⟩
      | @cons x₁ x₂ x₃ h₁₂ q ih =>
        intro a b ha hb
        obtain ⟨q', hq'⟩ := ih (e.symm x₂) b (e.apply_symm_apply x₂) hb
        have hstep : (pullbackEquiv e D).Adj a (e.symm x₂) := by
          change D.Adj (e a) (e (e.symm x₂))
          rw [ha, e.apply_symm_apply]; exact h₁₂
        refine ⟨.cons hstep q', ?_⟩
        rw [WeightedDigraph.DWalk.walkWeight_cons, WeightedDigraph.DWalk.walkWeight_cons, hq']
        change ENNReal.ofReal (D.weight (e a) (e (e.symm x₂))) + _ = _
        rw [ha, e.apply_symm_apply]
    obtain ⟨p', hp'⟩ := hpull p u v rfl rfl
    exact hp' ▸ (pullbackEquiv e D).dist_le_walkWeight p'
  · rw [WeightedDigraph.le_dist_iff]
    intro p
    have hmap : ∀ {a b : W} (w : (pullbackEquiv e D).DWalk a b),
        ∃ w' : D.DWalk (e a) (e b), w'.walkWeight = w.walkWeight := by
      intro a b w
      induction w with
      | nil => exact ⟨.nil, by simp⟩
      | @cons a b c h q ih =>
        obtain ⟨q', hq'⟩ := ih
        have h' : D.Adj (e a) (e b) := h
        refine ⟨.cons h' q', ?_⟩
        rw [WeightedDigraph.DWalk.walkWeight_cons, WeightedDigraph.DWalk.walkWeight_cons, hq']
        rfl
    obtain ⟨p', hp'⟩ := hmap p
    exact hp' ▸ D.dist_le_walkWeight p'

private lemma pullbackEquiv_edgeCount {W U : Type*} (e : W ≃ U) (D : WeightedDigraph U) :
    ({p : W × W | (pullbackEquiv e D).Adj p.1 p.2}).ncard =
      ({p : U × U | D.Adj p.1 p.2}).ncard := by
  have heq : {p : U × U | D.Adj p.1 p.2} =
      (fun p : W × W ↦ (e p.1, e p.2)) '' {p : W × W | (pullbackEquiv e D).Adj p.1 p.2} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
    constructor
    · intro h
      refine ⟨e.symm x, e.symm y, ?_, by simp⟩
      change D.Adj (e (e.symm x)) (e (e.symm y))
      simpa using h
    · rintro ⟨a, b, hab, hpair⟩
      have hx : e a = x := congrArg Prod.fst hpair
      have hy : e b = y := congrArg Prod.snd hpair
      rw [← hx, ← hy]
      exact hab
  rw [heq]
  exact (Set.ncard_image_of_injective _ (fun p q h ↦
    Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h)))).symm

end SteinerPairEmbedding

section PlanarSteinerMain

/-- **Theorem 4 (`thm:planar`)** (Section 5, `main.tex`,
lines 808–929):

Every `n`-vertex positively weighted planar digraph `G = (V, E, w)` with aspect ratio `Φ` and
every `ε ∈ (0, 1)` admits a `(1 + ε, 2, μ)`-Steiner DAG cover with
`μ ≤ 28296 · n · ε⁻¹ · ⌊log₂ n⌋² · ⌊log₂ ⌊Φ⌋⌋ = O(n · ε⁻¹ · log² n · log Φ)`.
(Note `Nat.log 2 n ≤ Real.logb 2 n` and `Nat.log 2 (Nat.floor Φ) ≤ Real.logb 2 Φ`.) -/
theorem steiner_planar_upper_bound {V : Type u} [Fintype V] (G : WeightedDigraph V)
    (hpos : G.IsPosWeighted) (hP : G.IsPlanar) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (S : Type u) (_ : Fintype S) (μ : ℕ) (D : Fin 2 → WeightedDigraph (V ⊕ S)),
      G.IsSteinerDAGCover (1 + ε) 2 μ D ∧
      (μ : ℝ) ≤ 28296 * (Fintype.card V : ℝ) * ε⁻¹ *
        ((Nat.log 2 (Fintype.card V) : ℝ) ^ 2) * (Nat.log 2 (Nat.floor G.aspectRatio) : ℝ) := by
  classical
  let n := Fintype.card V
  by_cases hn1 : n ≤ 1
  · -- Trivial case `n ≤ 1`: `G` has no edges, so two empty DAGs give `μ = 0`.
    have hno_edge : ∀ u v : V, ¬ G.Adj u v := by
      intro u v huv
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1
      exact G.loopless u (Subsingleton.elim v u ▸ huv)
    let D0 : WeightedDigraph (V ⊕ PEmpty.{u + 1}) := WeightedDigraph.empty (V ⊕ PEmpty.{u + 1})
    refine ⟨PEmpty.{u + 1}, inferInstance, 0, fun _ ↦ D0, ?_, by push_cast; positivity⟩
    rw [WeightedDigraph.isSteinerDAGCover_iff]
    refine ⟨fun _ ↦ WeightedDigraph.isDAG_empty _, ?_, ?_, Set.toFinite _, ?_⟩
    · intro _ u v
      by_cases huv : u = v
      · subst huv; simp
      · have hnot : ¬ D0.Reachable (.inl u) (.inl v) := by
          rw [WeightedDigraph.reachable_iff_reflTransGen]
          intro h
          cases h with
          | refl => exact huv rfl
          | tail _ hstep => exact (WeightedDigraph.empty_adj _ _).mp hstep
        rw [WeightedDigraph.dist_eq_top_iff.mpr hnot]
        exact le_top
    · intro u v hreach
      rw [WeightedDigraph.reachable_iff_reflTransGen] at hreach
      cases hreach with
      | refl => exact ⟨0, by simp⟩
      | tail _ hstep => exact (hno_edge _ _ hstep).elim
    · have hempty : G.extraEdgeSet (fun _ : Fin 2 ↦ D0) = ∅ := by
        ext ⟨x, y⟩
        simp only [WeightedDigraph.mem_extraEdgeSet_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hi⟩, _⟩
        exact (WeightedDigraph.empty_adj _ _).mp hi
      rw [hempty, Set.ncard_empty]
  · push Not at hn1
    by_cases hΦ : G.aspectRatio < 2
    · -- Aspect ratio `Φ < 2`: every shortest path between distinct vertices is a single edge of
      -- `G`, so splitting `G`'s own edges into forward/backward DAGs yields `μ = 0`.
      let σ : V ≃ Fin n := Fintype.equivFin V
      let Dfwd : WeightedDigraph V :=
        { Adj := fun u v ↦ G.Adj u v ∧ σ u < σ v
          loopless := fun u h ↦ G.loopless u h.1
          weight := G.weight
          weight_nonneg := fun h ↦ G.weight_nonneg h.1 }
      let Drev : WeightedDigraph V :=
        { Adj := fun u v ↦ G.Adj u v ∧ σ v < σ u
          loopless := fun u h ↦ G.loopless u h.1
          weight := G.weight
          weight_nonneg := fun h ↦ G.weight_nonneg h.1 }
      let D0 : Fin 2 → WeightedDigraph V
        | ⟨0, _⟩ => Dfwd
        | ⟨1, _⟩ => Drev
      have hdom_sub : ∀ (H : WeightedDigraph V),
          (∀ u v, H.Adj u v → G.Adj u v) → (∀ u v, H.weight u v = G.weight u v) →
          ∀ u v, G.dist u v ≤ H.dist u v := by
        intro H hadj hwt u v
        rw [WeightedDigraph.le_dist_iff]
        intro p
        have h1 := G.dist_le_walkWeight (p.map id fun _ _ h ↦ hadj _ _ h)
        rwa [p.walkWeight_map_eq id (fun _ _ h ↦ hadj _ _ h) (fun a b _ ↦ (hwt a b).symm)] at h1
      have hcov_ns : G.IsNonSteinerDAGCover (1 + ε) 2 0 D0 := by
        rw [WeightedDigraph.isNonSteinerDAGCover_iff]
        refine ⟨?_, ?_, ?_, Set.toFinite _, ?_⟩
        · intro i
          fin_cases i
          · exact WeightedDigraph.isDAG_of_rank σ fun _ _ h ↦ h.2
          · exact WeightedDigraph.isDAG_of_rank (fun v ↦ (σ v).rev) fun _ _ h ↦
              Fin.rev_lt_rev.mpr h.2
        · intro i u v
          fin_cases i
          · exact hdom_sub Dfwd (fun _ _ h ↦ h.1) (fun _ _ ↦ rfl) u v
          · exact hdom_sub Drev (fun _ _ h ↦ h.1) (fun _ _ ↦ rfl) u v
        · intro u v hreach
          have hone_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + ε) := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by linarith)
          have hmul_ge : G.dist u v ≤ ENNReal.ofReal (1 + ε) * G.dist u v := by
            calc G.dist u v = 1 * G.dist u v := (one_mul _).symm
              _ ≤ ENNReal.ofReal (1 + ε) * G.dist u v :=
                mul_le_mul_of_nonneg_right hone_le (bot_le)
          by_cases huv : u = v
          · subst huv; exact ⟨0, by simp⟩
          · obtain ⟨hadj_uv, hwt_uv⟩ := G.aspectRatio_lt_two_imp_adj hpos hΦ huv hreach
            have hne : σ u ≠ σ v := fun h ↦ huv (σ.injective h)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · refine ⟨0, ?_⟩
              have hstep : Dfwd.Adj u v := ⟨hadj_uv, hlt⟩
              have hle : Dfwd.dist u v ≤ ENNReal.ofReal (G.weight u v) := Dfwd.dist_le_edge hstep
              exact (hle.trans (le_of_eq hwt_uv)).trans hmul_ge
            · refine ⟨1, ?_⟩
              have hstep : Drev.Adj u v := ⟨hadj_uv, hgt⟩
              have hle : Drev.dist u v ≤ ENNReal.ofReal (G.weight u v) := Drev.dist_le_edge hstep
              exact (hle.trans (le_of_eq hwt_uv)).trans hmul_ge
        · have hempty : G.nonSteinerExtraEdgeSet D0 = ∅ := by
            ext ⟨u, v⟩
            simp only [WeightedDigraph.mem_nonSteinerExtraEdgeSet_iff, Set.mem_empty_iff_false,
              iff_false, not_and, not_not]
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hi.1
            · exact hi.1
          rw [hempty, Set.ncard_empty]
      refine ⟨PEmpty.{u + 1}, inferInstance, 0, fun i ↦ (D0 i).liftPEmpty,
        (G.isNonSteinerDAGCover_iff_isSteinerDAGCover_pempty (1 + ε) 2 0 D0).mp hcov_ns,
        by push_cast; positivity⟩
    · -- Main case: `2 ≤ n` and `2 ≤ G.aspectRatio`.
      push Not at hΦ
      let L : ℕ := Nat.log 2 n
      let F : ℕ := Nat.log 2 (Nat.floor G.aspectRatio)
      have hL_pos : 1 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by omega)
      have hfloor_ge2 : 2 ≤ Nat.floor G.aspectRatio := Nat.le_floor (by exact_mod_cast hΦ)
      have hF_pos : 1 ≤ F := Nat.le_log_of_pow_le (by norm_num) hfloor_ge2
      -- Step 1: Planar path cover via Lemma 2.
      obtain ⟨ι, _, path, assoc, coverSet, hassoc_card, hcov_spec, happrox⟩ :=
        exists_planar_path_cover hpos hP hε0
      -- Step 2: Path centroid hierarchy `Q(y, P)` for every `P : G.SimpleDipath` and `y ∈ P.verts`.
      let pathVertCentroids (P : G.SimpleDipath) (y : V) : Finset V :=
        if _hy : y ∈ P.verts then
          (centroidsOf 0 (P.verts.length - 1) (P.verts.idxOf y)).attach.image fun m ↦
            if hm : m.1 < P.verts.length then P.verts[m.1]'hm else y
        else ∅
      have hP_len_le : ∀ P : G.SimpleDipath, P.verts.length ≤ n := fun P ↦ by
        have h1 : P.verts.toFinset.card = P.verts.length := List.toFinset_card_of_nodup P.nodup
        have h2 : P.verts.toFinset.card ≤ Fintype.card V := by
          rw [← Finset.card_univ]
          exact Finset.card_le_card (Finset.subset_univ _)
        dsimp only [n]
        omega
      have hcent_card : ∀ (P : G.SimpleDipath) (y : V),
          (pathVertCentroids P y).card ≤ L + 1 := by
        intro P y
        dsimp only [pathVertCentroids]
        split_ifs with hy
        · have hpos_len : 1 ≤ P.verts.length := List.length_pos_of_ne_nil P.nonempty
          have h1 : ((centroidsOf 0 (P.verts.length - 1) (P.verts.idxOf y)).attach.image
                fun m ↦ if hm : m.1 < P.verts.length then P.verts[m.1]'hm else y).card ≤
              (centroidsOf 0 (P.verts.length - 1) (P.verts.idxOf y)).card :=
            Finset.card_image_le.trans (by simp)
          have h2 : (centroidsOf 0 (P.verts.length - 1) (P.verts.idxOf y)).card ≤
              Nat.log 2 (P.verts.length - 1 - 0 + 1) + 1 :=
            centroidsOf_card_le (Nat.zero_le _)
          have h3 : P.verts.length - 1 - 0 + 1 = P.verts.length := by omega
          rw [h3] at h2
          have h4 : Nat.log 2 P.verts.length ≤ L := Nat.log_mono_right (hP_len_le P)
          omega
        · simp
      -- Step 3: Center sets `X v` and inverse sets `A x = {v | x ∈ X v}`.
      let X (v : V) : Finset V :=
        (assoc v).biUnion fun i ↦ (coverSet v i).biUnion fun y ↦ pathVertCentroids (path i) y
      let A (x : V) : Finset V := Finset.univ.filter fun v : V ↦ x ∈ X v
      have hX_card : ∀ v : V,
          (X v).card ≤ ((32 * L + 33) * (F + 1) + 1) * (2 * (Nat.floor (8 / ε) + 1)) * (L + 1) := by
        intro v
        calc (X v).card
            ≤ ∑ i ∈ assoc v,
                ((coverSet v i).biUnion fun y ↦ pathVertCentroids (path i) y).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ i ∈ assoc v, (2 * (Nat.floor (8 / ε) + 1)) * (L + 1) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              calc ((coverSet v i).biUnion fun y ↦ pathVertCentroids (path i) y).card
                  ≤ ∑ y ∈ coverSet v i, (pathVertCentroids (path i) y).card :=
                    Finset.card_biUnion_le
                _ ≤ ∑ _y ∈ coverSet v i, (L + 1) :=
                    Finset.sum_le_sum fun y _ ↦ hcent_card (path i) y
                _ = (coverSet v i).card * (L + 1) := by rw [Finset.sum_const, smul_eq_mul]
                _ ≤ (2 * (Nat.floor (8 / ε) + 1)) * (L + 1) :=
                    Nat.mul_le_mul_right _ (hcov_spec v i hi).2
          _ = (assoc v).card * ((2 * (Nat.floor (8 / ε) + 1)) * (L + 1)) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ((32 * L + 33) * (F + 1) + 1) * ((2 * (Nat.floor (8 / ε) + 1)) * (L + 1)) :=
              Nat.mul_le_mul_right _ (hassoc_card v)
          _ = ((32 * L + 33) * (F + 1) + 1) * (2 * (Nat.floor (8 / ε) + 1)) * (L + 1) := by
              ring
      have hsum_eq : ∑ x : V, (A x).card = ∑ v : V, (X v).card := by
        calc ∑ x : V, (A x).card
            = ∑ x : V, ∑ v : V, if x ∈ X v then 1 else 0 := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              simp [A]
          _ = ∑ v : V, ∑ x : V, if x ∈ X v then 1 else 0 := Finset.sum_comm
          _ = ∑ v : V, (X v).card := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              simp
      -- Step 4: Stack vertex gadgets along `σ` and `σ_rev`.
      let σ : V ≃ Fin n := Fintype.equivFin V
      let σ_rev : V ≃ Fin n := σ.trans Fin.revPerm
      let D₁ := gadgetUnion G A σ id
      let D₂ := gadgetUnion G A σ_rev id
      let S₁ := Σ x : V, Fin (sortedSubset (A x) σ).length
      let S₂ := Σ x : V, Fin (sortedSubset (A x) σ_rev).length
      let D : Fin 2 → WeightedDigraph (V ⊕ (S₁ ⊕ S₂))
        | ⟨0, _⟩ => embedLeft D₁ S₂
        | ⟨1, _⟩ => embedRight S₁ D₂
      let μ := 6 * ∑ v : V, (X v).card
      -- Step 5: Bound `(μ : ℝ)` in terms of `n`, `ε⁻¹`, `L²`, `F`.
      have hμ_real : (μ : ℝ) ≤ 28296 * (n : ℝ) * ε⁻¹ * ((L : ℝ) ^ 2) * (F : ℝ) := by
        have hM_nat : (32 * L + 33) * (F + 1) + 1 ≤ 131 * L * F := by
          have h1 : 32 * L + 33 ≤ 65 * L := by omega
          have h2 : F + 1 ≤ 2 * F := by omega
          have h3 : 1 ≤ L * F := Nat.mul_pos hL_pos hF_pos
          calc (32 * L + 33) * (F + 1) + 1
              ≤ (65 * L) * (2 * F) + L * F := Nat.add_le_add (Nat.mul_le_mul h1 h2) h3
            _ = 131 * L * F := by ring
        have hL1 : L + 1 ≤ 2 * L := by omega
        have hsum_nat : ∑ v : V, (X v).card ≤
            n * ((131 * L * F) * (2 * (Nat.floor (8 / ε) + 1)) * (2 * L)) := by
          calc ∑ v : V, (X v).card
              ≤ ∑ _v : V, (((32 * L + 33) * (F + 1) + 1) *
                  (2 * (Nat.floor (8 / ε) + 1)) * (L + 1)) :=
                Finset.sum_le_sum fun v _ ↦ hX_card v
            _ = n * (((32 * L + 33) * (F + 1) + 1) *
                  (2 * (Nat.floor (8 / ε) + 1)) * (L + 1)) := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
            _ ≤ n * ((131 * L * F) * (2 * (Nat.floor (8 / ε) + 1)) * (2 * L)) := by
                refine Nat.mul_le_mul_left n ?_
                exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hM_nat) hL1
        have hμ_nat : μ ≤ 6 * (n * ((131 * L * F) * (2 * (Nat.floor (8 / ε) + 1)) * (2 * L))) :=
          Nat.mul_le_mul_left 6 hsum_nat
        have hfl_real : (Nat.floor (8 / ε) : ℝ) + 1 ≤ 9 * ε⁻¹ := by
          have h1 : (Nat.floor (8 / ε) : ℝ) ≤ 8 / ε := Nat.floor_le (by positivity)
          have h2 : (1 : ℝ) ≤ ε⁻¹ := by
            rw [one_le_inv₀ hε0]
            exact le_of_lt hε1
          have h3 : 8 / ε = 8 * ε⁻¹ := div_eq_mul_inv 8 ε
          linarith
        have hcast : (μ : ℝ) ≤
            6 * ((n : ℝ) * ((131 * (L : ℝ) * (F : ℝ)) *
              (2 * ((Nat.floor (8 / ε) : ℝ) + 1)) * (2 * (L : ℝ)))) := by
          exact_mod_cast hμ_nat
        have hstep : 6 * ((n : ℝ) * ((131 * (L : ℝ) * (F : ℝ)) *
              (2 * ((Nat.floor (8 / ε) : ℝ) + 1)) * (2 * (L : ℝ)))) ≤
            6 * ((n : ℝ) * ((131 * (L : ℝ) * (F : ℝ)) * (2 * (9 * ε⁻¹)) * (2 * (L : ℝ)))) := by
          gcongr
        have halg : 6 * ((n : ℝ) * ((131 * (L : ℝ) * (F : ℝ)) * (2 * (9 * ε⁻¹)) * (2 * (L : ℝ)))) =
            28296 * (n : ℝ) * ε⁻¹ * ((L : ℝ) ^ 2) * (F : ℝ) := by ring
        linarith
      refine ⟨S₁ ⊕ S₂, inferInstance, μ, D, ?_, hμ_real⟩
      -- Step 6: Verify all 5 clauses of `IsSteinerDAGCover (1 + ε) 2 μ D`.
      rw [WeightedDigraph.isSteinerDAGCover_iff]
      refine ⟨?_, ?_, ?_, Set.toFinite _, ?_⟩
      · -- Both DAGs are acyclic.
        intro i
        fin_cases i
        · exact embedLeft_isDAG (gadgetUnion_isDAG G A σ id)
        · exact pullbackEquiv_isDAG _ (embedLeft_isDAG (gadgetUnion_isDAG G A σ_rev id))
      · -- Both DAGs dominate `G`.
        intro i u v
        fin_cases i
        · dsimp [D]
          rw [embedLeft_dist_inl]
          exact gadgetUnion_dominating G A σ id u v
        · dsimp [D, embedRight]
          rw [pullbackEquiv_dist]
          change G.dist u v ≤ (embedLeft D₂ S₁).dist (.inl u) (.inl v)
          rw [embedLeft_dist_inl]
          exact gadgetUnion_dominating G A σ_rev id u v
      · -- `(1 + ε)`-stretch for every reachable pair `(u, v)`.
        intro u v hreach
        by_cases huv : u = v
        · subst huv; exact ⟨0, by simp⟩
        · obtain ⟨k, hku, hkv, u', hu'_cov, v', hv'_cov, htri⟩ := happrox u v hreach
          have hnt_uv : G.dist u v ≠ ⊤ := WeightedDigraph.dist_ne_top_iff.mpr hreach
          have hnt_rhs : ENNReal.ofReal (1 + ε) * G.dist u v ≠ ⊤ :=
            ENNReal.mul_ne_top ENNReal.ofReal_ne_top hnt_uv
          have hnt_lhs : G.dist u u' + (path k).pathDist u' v' + G.dist v' v ≠ ⊤ :=
            ne_top_of_le_ne_top hnt_rhs htri
          have hnt_path : (path k).pathDist u' v' ≠ ⊤ := fun htop ↦
            hnt_lhs (by rw [htop, add_top, top_add])
          obtain ⟨i₀, j₀, hij₀, hu'_eq, hv'_eq⟩ :=
            (path k).exists_indices_of_pathDist_ne_top hnt_path
          obtain ⟨m, hmi, hmj, him, hmj'⟩ := exists_mem_centroidsOf_inter (Nat.zero_le i₀.1) hij₀
            (by omega : j₀.1 ≤ (path k).verts.length - 1)
          have hm_lt : m < (path k).verts.length := by omega
          let x : V := (path k).verts[m]'hm_lt
          have hx_cent_u' : x ∈ pathVertCentroids (path k) u' := by
            have hu'_mem : u' ∈ (path k).verts := hu'_eq ▸ List.getElem_mem i₀.2
            have hu'_idx : (path k).verts.idxOf u' = i₀.1 := by
              rw [← hu'_eq]; exact (path k).nodup.idxOf_getElem i₀.1 i₀.2
            have hmi' : m ∈ centroidsOf 0 ((path k).verts.length - 1) ((path k).verts.idxOf u') :=
              by rwa [hu'_idx]
            dsimp only [pathVertCentroids]
            simp only [hu'_mem, ↓reduceDIte]
            refine Finset.mem_image.mpr ⟨⟨m, hmi'⟩, Finset.mem_attach _ _, ?_⟩
            simp only [hm_lt, ↓reduceDIte, x]
          have hx_cent_v' : x ∈ pathVertCentroids (path k) v' := by
            have hv'_mem : v' ∈ (path k).verts := hv'_eq ▸ List.getElem_mem j₀.2
            have hv'_idx : (path k).verts.idxOf v' = j₀.1 := by
              rw [← hv'_eq]; exact (path k).nodup.idxOf_getElem j₀.1 j₀.2
            have hmj_mem :
                m ∈ centroidsOf 0 ((path k).verts.length - 1) ((path k).verts.idxOf v') := by
              rwa [hv'_idx]
            dsimp only [pathVertCentroids]
            simp only [hv'_mem, ↓reduceDIte]
            refine Finset.mem_image.mpr ⟨⟨m, hmj_mem⟩, Finset.mem_attach _ _, ?_⟩
            simp only [hm_lt, ↓reduceDIte, x]
          have hu_A : u ∈ A x := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, X]
            exact Finset.mem_biUnion.mpr ⟨k, hku, Finset.mem_biUnion.mpr ⟨u', hu'_cov, hx_cent_u'⟩⟩
          have hv_A : v ∈ A x := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, X]
            exact Finset.mem_biUnion.mpr ⟨k, hkv, Finset.mem_biUnion.mpr ⟨v', hv'_cov, hx_cent_v'⟩⟩
          have hpath_split : (path k).pathDist u' x + (path k).pathDist x v' =
              (path k).pathDist u' v' := by
            have h := (path k).pathDist_add_eq (i := i₀) (m := ⟨m, hm_lt⟩) (j := j₀) him hmj'
            simpa [hu'_eq, hv'_eq, x] using h
          have hdist_via_x : G.dist u x + G.dist x v ≤ ENNReal.ofReal (1 + ε) * G.dist u v := by
            calc G.dist u x + G.dist x v
                ≤ (G.dist u u' + G.dist u' x) + (G.dist x v' + G.dist v' v) :=
                  add_le_add (G.dist_triangle u u' x) (G.dist_triangle x v' v)
              _ = G.dist u u' + (G.dist u' x + G.dist x v') + G.dist v' v := by ac_rfl
              _ ≤ G.dist u u' + ((path k).pathDist u' x + (path k).pathDist x v') +
                    G.dist v' v := by
                  gcongr
                  · exact (path k).dist_le_pathDist u' x
                  · exact (path k).dist_le_pathDist x v'
              _ = G.dist u u' + (path k).pathDist u' v' + G.dist v' v := by rw [hpath_split]
              _ ≤ ENNReal.ofReal (1 + ε) * G.dist u v := htri
          have hne_σ : σ u ≠ σ v := fun h ↦ huv (σ.injective h)
          rcases lt_or_gt_of_ne hne_σ with hlt | hgt
          · refine ⟨0, ?_⟩
            dsimp [D]
            rw [embedLeft_dist_inl]
            exact (gadgetUnion_dist_le G A σ id x hu_A hv_A hlt).trans hdist_via_x
          · refine ⟨1, ?_⟩
            dsimp [D, embedRight]
            rw [pullbackEquiv_dist]
            change (embedLeft D₂ S₁).dist (.inl u) (.inl v) ≤ ENNReal.ofReal (1 + ε) * G.dist u v
            rw [embedLeft_dist_inl]
            have hlt_rev : σ_rev u < σ_rev v := by
              change (σ u).rev < (σ v).rev
              exact Fin.rev_lt_rev.mpr hgt
            exact (gadgetUnion_dist_le G A σ_rev id x hu_A hv_A hlt_rev).trans hdist_via_x
      · -- Sparsity: total extra edges across `D 0` and `D 1` is at most `6 * ∑ v, |X v| = μ`.
        let E₀ : Set ((V ⊕ (S₁ ⊕ S₂)) × (V ⊕ (S₁ ⊕ S₂))) := {e | (D 0).Adj e.1 e.2}
        let E₁ : Set ((V ⊕ (S₁ ⊕ S₂)) × (V ⊕ (S₁ ⊕ S₂))) := {e | (D 1).Adj e.1 e.2}
        have hsub : G.extraEdgeSet D ⊆ E₀ ∪ E₁ := by
          rintro ⟨a, b⟩ hab
          rw [WeightedDigraph.mem_extraEdgeSet_iff] at hab
          obtain ⟨⟨i, hi⟩, _⟩ := hab
          fin_cases i
          · exact Or.inl hi
          · exact Or.inr hi
        have he0 : E₀.ncard ≤ 3 * ∑ x : V, (A x).card := by
          change ({e : (V ⊕ (S₁ ⊕ S₂)) × (V ⊕ (S₁ ⊕ S₂)) |
            (embedLeft D₁ S₂).Adj e.1 e.2}).ncard ≤ _
          rw [embedLeft_edgeCount]
          exact gadgetUnion_edge_ncard_le G A σ id
        have he1 : E₁.ncard ≤ 3 * ∑ x : V, (A x).card := by
          change ({e : (V ⊕ (S₁ ⊕ S₂)) × (V ⊕ (S₁ ⊕ S₂)) |
            (embedRight S₁ D₂).Adj e.1 e.2}).ncard ≤ _
          dsimp [embedRight]
          rw [pullbackEquiv_edgeCount, embedLeft_edgeCount]
          exact gadgetUnion_edge_ncard_le G A σ_rev id
        calc (G.extraEdgeSet D).ncard
            ≤ (E₀ ∪ E₁).ncard :=
              Set.ncard_le_ncard hsub ((Set.toFinite _).union (Set.toFinite _))
          _ ≤ E₀.ncard + E₁.ncard := Set.ncard_union_le _ _
          _ ≤ 3 * (∑ x : V, (A x).card) + 3 * (∑ x : V, (A x).card) := add_le_add he0 he1
          _ = 6 * ∑ x : V, (A x).card := by ring
          _ = μ := by rw [hsum_eq]

/-- Concrete intended-domain joint non-vacuity witness: the `4`-vertex bidirected star `S_4` on
`Fin 4` is positively weighted, planar (`IsWagnerPlanar`), has treewidth `1`, and has aspect ratio
at least `2`, jointly inhabiting all standing hypotheses of Theorems 1, 2, 3, 4 and Lemmas 1, 2
on a non-degenerate graph (`|V| = 4`, distinct distances `1` and `2`). -/
theorem intended_domain_joint_nonvacuity :
    ∃ G : WeightedDigraph (Fin 4),
      G.IsPosWeighted ∧ G.IsPlanar ∧ G.treewidth = 1 ∧ 2 ≤ G.aspectRatio := by
  let G := bidirectedStar 4
  have hpos : G.IsPosWeighted := bidirectedStar_isPosWeighted 4
  have hP : G.IsPlanar := by
    rw [WeightedDigraph.isPlanar_iff]
    exact SimpleGraph.isWagnerPlanar_of_card_le_four G.underlyingGraph (by simp)
  have htw : G.treewidth = 1 := bidirectedStar_treewidth (by omega)
  have hΦ : 2 ≤ G.aspectRatio := by
    have hmin_pos : 0 < G.minPosDist := G.minPosDist_pos hpos
    have h01 : (G.dist (0 : Fin 4) (1 : Fin 4)).toReal = 1 := by
      have hd : G.dist (0 : Fin 4) (1 : Fin 4) = 1 :=
        bidirectedStar_dist_root_leaf rfl (by decide)
      rw [hd]; simp
    have hmin_le : G.minPosDist ≤ 1 := by
      rw [← h01]
      exact G.minPosDist_le_dist (by decide) (bidirectedStar_reachable 0 1)
    have h12 : (G.dist (1 : Fin 4) (2 : Fin 4)).toReal = 2 := by
      have hd : G.dist (1 : Fin 4) (2 : Fin 4) = 2 :=
        bidirectedStar_dist_leaf_leaf (by decide) (by decide) (by decide)
      rw [hd]; simp
    have hmax_ge : 2 ≤ G.maxFinDist := by
      rw [← h12]
      exact G.dist_le_maxFinDist (by decide) (bidirectedStar_reachable 1 2)
    rw [G.aspectRatio_eq, le_div_iff₀ hmin_pos]
    linarith
  exact ⟨G, hpos, hP, htw, hΦ⟩

end PlanarSteinerMain

end Papers.arxiv_2604_04186
