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
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2604_04186.PlanarLayerTree
import Papers.arxiv_2604_04186.PlanarSeparator

/-!
# Path Cover for Planar Digraphs (Lemma 2, `lem:distancelabel`)

Proves Lemma 2 (`lem:distancelabel`, Thorup [Tho04] Lemmas 3.2, 3.4, and 3.5) unconditionally
under standard Lean axioms: for every finite positively weighted planar digraph `G` with aspect
ratio `Φ` and every `ε > 0`, there is a family of simple dipaths `path : ι → G.SimpleDipath` such
that:
1. Every vertex `v` is associated with a subset `assoc v : Finset ι` of size
   `O(log n · (log Φ + 1))`.
2. Every pair `(v, i)` with `i ∈ assoc v` is associated with an `ε`-covering set
   `coverSet v i ⊆ (path i).verts` of size `O(ε⁻¹)`.
3. For every reachable pair `u ⇝_G v`, there exist `i ∈ assoc u ∩ assoc v`,
   `u' ∈ coverSet u i`, and `v' ∈ coverSet v i` such that
   `d_G(u, u') + d_{path i}(u', v') + d_G(v', v) ≤ (1 + ε) · d_G(u, v)`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_04186

open scoped ENNReal

universe u

section TreeSeparatorRecursion

/-- Walk whose steps strictly decrease a natural-number measure `f`. -/
private def IsNatDescWalk {α : Type*} {G : SimpleGraph α} (f : α → ℕ) :
    ∀ {a b : α}, G.Walk a b → Prop
  | _, _, .nil => True
  | a, _, .cons (v := b) _ q => f b < f a ∧ IsNatDescWalk f q

private lemma isNatDescWalk_all_lt {α : Type*} {G : SimpleGraph α} {f : α → ℕ}
    {a b : α} (q : G.Walk a b) (hq : IsNatDescWalk f q) :
    ∀ z ∈ q.support.tail, f z < f a := by
  induction q with
  | nil => intro z hz; simp at hz
  | @cons x y c hxy q' ih =>
    intro z hz
    simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hz
    cases hs : q'.support with
    | nil => exact (SimpleGraph.Walk.support_ne_nil q' hs).elim
    | cons hd tl =>
      have hhd : hd = y := by
        have h := SimpleGraph.Walk.head_support q'
        simp only [hs, List.head_cons] at h
        exact h
      rw [hs] at hz
      rcases List.mem_cons.mp hz with rfl | htl
      · exact hhd ▸ hq.1
      · have hz_tl : z ∈ q'.support.tail := by rw [hs]; exact htl
        exact lt_trans (ih hq.2 z hz_tl) hq.1

private lemma isNatDescWalk_isPath {α : Type*} {G : SimpleGraph α} {f : α → ℕ}
    {a b : α} (q : G.Walk a b) (hq : IsNatDescWalk f q) : q.IsPath := by
  induction q with
  | nil => exact SimpleGraph.Walk.IsPath.nil
  | @cons x y c hxy q' ih =>
    refine SimpleGraph.Walk.IsPath.cons (ih hq.2) ?_
    intro hxmem
    have hx_tl : x ∈ (SimpleGraph.Walk.cons hxy q').support.tail := by simpa using hxmem
    exact lt_irrefl (f x) (isNatDescWalk_all_lt (.cons hxy q') hq x hx_tl)

/-- Pure `ℕ` depth bound for `2/3`-balanced recursion: `2^(2·log₂ n + 2) * n < 3^(2·log₂ n + 2)`. -/
private lemma two_pow_mul_lt_three_pow (n : ℕ) :
    2 ^ (2 * Nat.log 2 n + 2) * n < 3 ^ (2 * Nat.log 2 n + 2) := by
  by_cases hn : n = 0
  · subst hn; norm_num
  · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hpow : ∀ k : ℕ, 2 ^ (3 * (k + 1)) < 3 ^ (2 * (k + 1)) := by
      intro k
      have h1 : 2 ^ (3 * (k + 1)) = 8 ^ (k + 1) := by rw [pow_mul]; norm_num
      have h2 : 3 ^ (2 * (k + 1)) = 9 ^ (k + 1) := by rw [pow_mul]; norm_num
      rw [h1, h2]
      exact Nat.pow_lt_pow_left (by norm_num) (Nat.succ_ne_zero k)
    have hmul : 2 ^ (2 * Nat.log 2 n + 2) * n <
        2 ^ (2 * Nat.log 2 n + 2) * 2 ^ (Nat.log 2 n + 1) :=
      Nat.mul_lt_mul_of_pos_left hlt (by positivity)
    have hcombine : 2 ^ (2 * Nat.log 2 n + 2) * 2 ^ (Nat.log 2 n + 1) =
        2 ^ (3 * (Nat.log 2 n + 1)) := by
      rw [← pow_add]; congr 1; omega
    have hexp : 2 * Nat.log 2 n + 2 = 2 * (Nat.log 2 n + 1) := by omega
    calc 2 ^ (2 * Nat.log 2 n + 2) * n
        < 2 ^ (2 * Nat.log 2 n + 2) * 2 ^ (Nat.log 2 n + 1) := hmul
      _ = 2 ^ (3 * (Nat.log 2 n + 1)) := hcombine
      _ < 3 ^ (2 * (Nat.log 2 n + 1)) := hpow (Nat.log 2 n)
      _ = 3 ^ (2 * Nat.log 2 n + 2) := by rw [hexp]

/-- Recursive fundamental-cycle separator decomposition of a rooted planar graph `(Q, T, none)`
whose root-to-vertex tree paths are each covered by at most `4` dipaths of weight `≤ α`. -/
private lemma decompose_rooted_planar_tree {W : Type*} {H : WeightedDigraph W} {α : ℝ} :
    ∀ (d : ℕ) {U : Type _} [Fintype U] (val : U → W)
      (Q T : SimpleGraph (Option U)),
      2 ^ d * Fintype.card U < 3 ^ d →
      Q.IsWagnerPlanar → T ≤ Q → T.IsTree →
      ∀ (cover : Option U → Finset H.SimpleDipath),
        (∀ x : Option U, (cover x).card ≤ 4) →
        (∀ x : Option U, ∀ P ∈ cover x, P.totalWeight ≤ ENNReal.ofReal α) →
        (∀ (x : Option U) (p : T.Walk none x), p.IsPath →
          ∀ z : U, some z ∈ p.support → ∃ P ∈ cover x, val z ∈ P.verts) →
      ∃ assign : U → Finset H.SimpleDipath,
        (∀ u : U, (assign u).card ≤ 8 * d) ∧
        (∀ u : U, ∀ P ∈ assign u, P.totalWeight ≤ ENNReal.ofReal α) ∧
        (∀ {u v : U} (w : Q.Walk (some u) (some v)), none ∉ w.support →
          ∃ P, P ∈ assign u ∧ P ∈ assign v ∧ ∃ z : U, some z ∈ w.support ∧ val z ∈ P.verts) := by
  intro d
  induction d with
  | zero =>
    intro U _ val Q T hbound _ _ _ _ _ _ _
    have hcard0 : Fintype.card U = 0 := by simp at hbound; omega
    have : IsEmpty U := Fintype.card_eq_zero_iff.mp hcard0
    exact ⟨fun _ ↦ ∅, fun u ↦ (IsEmpty.false u).elim, fun u ↦ (IsEmpty.false u).elim,
      fun {u} _ _ _ ↦ (IsEmpty.false u).elim⟩
  | succ d ih =>
    intro U _ val Q T hbound hP hTle hT cover hcard hwt hcov
    classical
    by_cases hU0 : Fintype.card U = 0
    · have : IsEmpty U := Fintype.card_eq_zero_iff.mp hU0
      exact ⟨fun _ ↦ ∅, fun u ↦ (IsEmpty.false u).elim, fun u ↦ (IsEmpty.false u).elim,
        fun {u} _ _ _ ↦ (IsEmpty.false u).elim⟩
    -- Unit weights on `some _` and `0` on `none`.
    let wt : Option U → ℕ
      | none => 0
      | some _ => 1
    have hwt_sum : ∑ a : Option U, wt a = Fintype.card U := by
      simp [Fintype.sum_option, wt]
    obtain ⟨x, y, pxy, hpxy_path, hsep⟩ := exists_tree_path_separator hP hTle hT wt
    let px : T.Walk none x := (hT.existsUnique_path none x).choose
    have hpx_path : px.IsPath := (hT.existsUnique_path none x).choose_spec.1
    let py : T.Walk none y := (hT.existsUnique_path none y).choose
    have hpy_path : py.IsPath := (hT.existsUnique_path none y).choose_spec.1
    let S' : Set (Option U) := {a : Option U | a ∈ px.support ∨ a ∈ py.support}
    let S'c : Set (Option U) := S'ᶜ
    have hnone_S' : none ∈ S' := Or.inl px.start_mem_support
    have hpxy_sub_S' : ∀ a ∈ pxy.support, a ∈ S' := by
      intro a ha
      let q := (px.reverse.append py).toPath
      have hq_eq : q.1 = pxy := (hT.existsUnique_path x y).unique q.2 hpxy_path
      have ha_q : a ∈ (px.reverse.append py).support :=
        SimpleGraph.Walk.support_toPath_subset_support _ (hq_eq.symm ▸ ha)
      rw [SimpleGraph.Walk.support_append, List.mem_append] at ha_q
      rcases ha_q with h1 | h2
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
        exact Or.inl h1
      · exact Or.inr (List.mem_of_mem_tail h2)
    -- `Q.induce S'` is connected via `T.induce S'`.
    have hS'_conn : (Q.induce S').Connected := by
      have : Nonempty S' := ⟨⟨none, hnone_S'⟩⟩
      have hto_none : ∀ a : S', (Q.induce S').Reachable ⟨none, hnone_S'⟩ a := by
        intro a
        rcases a.2 with ha | ha
        · let w := (px.takeUntil a.1 ha).map (SimpleGraph.Hom.ofLE hTle)
          have hw_sub : ∀ z ∈ w.support, z ∈ S' := by
            intro z hz
            dsimp only [w] at hz
            rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
            rcases hz with ⟨z', hz', rfl⟩
            exact Or.inl (SimpleGraph.Walk.support_takeUntil_subset_support px ha hz')
          exact ⟨w.induce S' hw_sub⟩
        · let w := (py.takeUntil a.1 ha).map (SimpleGraph.Hom.ofLE hTle)
          have hw_sub : ∀ z ∈ w.support, z ∈ S' := by
            intro z hz
            dsimp only [w] at hz
            rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
            rcases hz with ⟨z', hz', rfl⟩
            exact Or.inr (SimpleGraph.Walk.support_takeUntil_subset_support py ha hz')
          exact ⟨w.induce S' hw_sub⟩
      exact ⟨fun a b ↦ (hto_none a).symm.trans (hto_none b)⟩
    let sepPaths : Finset H.SimpleDipath := cover x ∪ cover y
    have hsep_card : sepPaths.card ≤ 8 :=
      (Finset.card_union_le _ _).trans (by have := hcard x; have := hcard y; omega)
    have hsep_wt : ∀ P ∈ sepPaths, P.totalWeight ≤ ENNReal.ofReal α := by
      intro P hP'
      rcases Finset.mem_union.mp hP' with h1 | h2
      · exact hwt x P h1
      · exact hwt y P h2
    have hsep_cov : ∀ z : U, some z ∈ S' → ∃ P ∈ sepPaths, val z ∈ P.verts := by
      intro z hz
      rcases hz with hz1 | hz2
      · obtain ⟨P, hP', hzP⟩ := hcov x px hpx_path z hz1
        exact ⟨P, Finset.mem_union_left _ hP', hzP⟩
      · obtain ⟨P, hP', hzP⟩ := hcov y py hpy_path z hz2
        exact ⟨P, Finset.mem_union_right _ hP', hzP⟩
    -- Depth function in `T` rooted at `none`.
    let depthT (a : Option U) : ℕ := (hT.existsUnique_path none a).choose.length
    -- Recurse on each connected component `K` of `Q.induce S'c`.
    have hcomp_rec : ∀ K : (Q.induce S'c).ConnectedComponent,
        ∃ assignK : K.supp → Finset H.SimpleDipath,
          (∀ k : K.supp, (assignK k).card ≤ 8 * d) ∧
          (∀ k : K.supp, ∀ P ∈ assignK k, P.totalWeight ≤ ENNReal.ofReal α) ∧
          (∀ {k₁ k₂ : K.supp} (w : (Q.induce S'c).Walk k₁.1 k₂.1),
            ∃ P, P ∈ assignK k₁ ∧ P ∈ assignK k₂ ∧
              ∃ z : U, (∃ hz : some z ∈ S'c, (⟨some z, hz⟩ : S'c) ∈ w.support) ∧
                val z ∈ P.verts) := by
      intro K
      let UK : Set (Option U) := (Subtype.val : S'c → Option U) '' K.supp
      have hdisj_UK : Disjoint S' UK := by
        rw [Set.disjoint_left]
        rintro a ha ⟨⟨b, hb⟩, _, rfl⟩
        exact hb ha
      have hUK_ne_none : ∀ k : UK, k.1 ≠ none := fun k h ↦
        Set.disjoint_left.mp hdisj_UK hnone_S' (h ▸ k.2)
      -- Unwrap `Option` on `UK`.
      have hex_unopt : ∀ k : UK, ∃ u : U, some u = k.1 := fun k ↦ by
        cases hk : k.1 with
        | none => exact (hUK_ne_none k hk).elim
        | some u => exact ⟨u, rfl⟩
      choose unopt hunopt using hex_unopt
      let valK : UK → W := fun k ↦ val (unopt k)
      -- Cardinality bound: `3 * |UK| ≤ 2 * |U|`, hence `2^d * |UK| < 3^d`.
      have hUK_card_bound : 2 ^ d * Fintype.card UK < 3 ^ d := by
        have h3le : 3 * Fintype.card UK ≤ 2 * Fintype.card U := by
          by_cases hKne : K.supp.Nonempty
          · obtain ⟨⟨a₀, ha₀_not⟩, ha₀K⟩ := hKne
            have ha₀_notp : a₀ ∉ pxy.support := fun h ↦ ha₀_not (hpxy_sub_S' a₀ h)
            let C := (Q.induce {z : Option U | z ∉ pxy.support}).connectedComponentMk
              ⟨a₀, ha₀_notp⟩
            have hsubC : UK ⊆ (Subtype.val : {z : Option U // z ∉ pxy.support} → Option U) ''
                C.supp := by
              rintro a ⟨⟨a', ha'_not⟩, ha'K, rfl⟩
              have hreach_S' : (Q.induce S'c).Reachable ⟨a', ha'_not⟩ ⟨a₀, ha₀_not⟩ :=
                SimpleGraph.ConnectedComponent.eq.mp
                  (((SimpleGraph.ConnectedComponent.mem_supp_iff K _).mp ha'K).trans
                    ((SimpleGraph.ConnectedComponent.mem_supp_iff K _).mp ha₀K).symm)
              have hle_set : S'c ⊆ {z : Option U | z ∉ pxy.support} := fun z hz hp ↦
                hz (hpxy_sub_S' z hp)
              have hreach_p := hreach_S'.map (Q.induceHomOfLE hle_set).toHom
              exact ⟨⟨a', hle_set ha'_not⟩,
                (SimpleGraph.ConnectedComponent.mem_supp_iff C _).mpr
                  (SimpleGraph.ConnectedComponent.eq.mpr hreach_p), rfl⟩
            have hwt_UK : setWeight wt UK = Fintype.card UK := by
              have h1 : setWeight wt UK = (UK.toFinset).card := by
                have hset := setWeight_eq_sum_finset wt UK.toFinset
                rw [Set.coe_toFinset] at hset
                rw [hset]
                calc ∑ a ∈ UK.toFinset, wt a
                      = ∑ _a ∈ UK.toFinset, 1 := by
                          refine Finset.sum_congr rfl fun a ha ↦ ?_
                          have hne : a ≠ none := hUK_ne_none ⟨a, Set.mem_toFinset.mp ha⟩
                          cases a with
                          | none => exact (hne rfl).elim
                          | some _ => rfl
                    _ = UK.toFinset.card := by simp
              rw [h1, Set.toFinset_card]
            have hsepC := hsep C
            rw [hwt_sum] at hsepC
            have hmono := setWeight_mono wt hsubC
            rw [hwt_UK] at hmono
            omega
          · have : IsEmpty UK := ⟨fun k ↦ by rcases k.2 with ⟨x, hx, _⟩; exact hKne ⟨x, hx⟩⟩
            have : Fintype.card UK = 0 := Fintype.card_eq_zero
            omega
        have hstep : 2 ^ d * Fintype.card UK * 3 < 3 ^ d * 3 := by
          calc 2 ^ d * Fintype.card UK * 3
              = 2 ^ d * (3 * Fintype.card UK) := by ring
            _ ≤ 2 ^ d * (2 * Fintype.card U) := Nat.mul_le_mul_left _ h3le
            _ = 2 ^ (d + 1) * Fintype.card U := by rw [pow_succ]; ring
            _ < 3 ^ (d + 1) := hbound
            _ = 3 ^ d * 3 := by rw [pow_succ]
        omega
      -- Contract `S'` into `none : Option UK`.
      let QK : SimpleGraph (Option UK) := contractGraph Q S' UK
      have hQK_planar : QK.IsWagnerPlanar :=
        contractGraph_isWagnerPlanar hP ⟨none, hnone_S'⟩ hS'_conn hdisj_UK
      -- Build parent tree `TK ≤ QK` from `T`-parents toward `none`.
      have hparK_ex : ∀ k : UK, ∃ par : Option UK,
          QK.Adj (some k) par ∧
          (match par with
            | none => True
            | some a => depthT a.1 < depthT k.1 ∧
                ∀ z ∈ (hT.existsUnique_path none a.1).choose.support,
                  z ∈ (hT.existsUnique_path none k.1).choose.support) := by
        intro k
        let pk := (hT.existsUnique_path none k.1).choose
        have hpk : pk.IsPath := (hT.existsUnique_path none k.1).choose_spec.1
        have hcons_ex : ∀ {x y : Option U} (w : T.Walk x y), x ≠ y →
            ∃ (a : Option U) (hxa : T.Adj x a) (q : T.Walk a y), w = .cons hxa q := by
          rintro x _ (_ | ⟨h, q⟩) hne
          · exact (hne rfl).elim
          · exact ⟨_, h, q, rfl⟩
        obtain ⟨a, hka, q, hrev⟩ := hcons_ex pk.reverse (hUK_ne_none k)
        have hq_path : q.IsPath := by
          have hrev_path : pk.reverse.IsPath := hpk.reverse
          rw [hrev] at hrev_path
          exact (SimpleGraph.Walk.cons_isPath_iff hka q).mp hrev_path |>.1
        have ha_path_eq : (hT.existsUnique_path none a).choose = q.reverse :=
          (hT.existsUnique_path none a).unique
            (hT.existsUnique_path none a).choose_spec.1 hq_path.reverse
        have hdep_lt : depthT a < depthT k.1 := by
          dsimp only [depthT]
          rw [ha_path_eq, SimpleGraph.Walk.length_reverse]
          have hlen : pk.reverse.length = q.length + 1 := by rw [hrev]; simp
          rw [SimpleGraph.Walk.length_reverse] at hlen
          change q.length < pk.length
          omega
        have hsup_sub : ∀ z ∈ (hT.existsUnique_path none a).choose.support,
            z ∈ pk.support := by
          intro z hz
          rw [ha_path_eq, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
          have hz_rev : z ∈ pk.reverse.support := by
            rw [hrev, SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hz
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz_rev
        by_cases haS' : a ∈ S'
        · exact ⟨none, (contractGraph_adj_some_none k).mpr ⟨a, haS', hTle hka⟩, trivial⟩
        · have haUK : a ∈ UK := by
            rcases k.2 with ⟨⟨k', hk'⟩, hk'K, hk'eq⟩
            have hadj_del : (Q.induce S'c).Adj ⟨k', hk'⟩ ⟨a, haS'⟩ := by
              change Q.Adj k' a
              dsimp only at hk'eq
              rw [hk'eq]
              exact hTle hka
            have haK : (⟨a, haS'⟩ : S'c) ∈ K.supp := by
              rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hk'K ⊢
              exact (SimpleGraph.ConnectedComponent.eq.mpr hadj_del.reachable.symm).trans hk'K
            exact ⟨⟨a, haS'⟩, haK, rfl⟩
          exact ⟨some ⟨a, haUK⟩, (contractGraph_adj_some_some k ⟨a, haUK⟩).mpr (hTle hka),
            hdep_lt, hsup_sub⟩
      choose parK hparK_adj hparK_spec using hparK_ex
      let depK : Option UK → ℕ
        | none => 0
        | some k => depthT k.1 + 1
      have hparK_lt : ∀ k : UK, depK (parK k) < depK (some k) := by
        intro k
        have hspec := hparK_spec k
        cases hp : parK k with
        | none => simp [depK]
        | some a =>
          rw [hp] at hspec
          simp only [depK]
          omega
      let TK : SimpleGraph (Option UK) :=
        { Adj := fun a b ↦
            (∃ k : UK, a = some k ∧ parK k = b) ∨ (∃ k : UK, b = some k ∧ parK k = a)
          symm := ⟨fun _ _ h ↦ h.symm⟩
          loopless := ⟨fun a h ↦ by
            rcases h with ⟨k, rfl, hp⟩ | ⟨k, rfl, hp⟩
            · exact lt_irrefl (depK (some k)) (hp ▸ hparK_lt k)
            · exact lt_irrefl (depK (some k)) (hp ▸ hparK_lt k)⟩ }
      have hTK_le : TK ≤ QK := by
        intro a b h
        rcases h with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
        · exact hparK_adj k
        · exact (hparK_adj k).symm
      have hparK_Tadj : ∀ k : UK, TK.Adj (some k) (parK k) := fun k ↦ Or.inl ⟨k, rfl, rfl⟩
      -- Descending parent walk from every `x : Option UK` to `none` inside `pk.support`.
      have hdesc_walk : ∀ (m : ℕ) (x : Option UK), depK x ≤ m →
          ∃ q : TK.Walk x none, IsNatDescWalk depK q ∧
            ∀ (k : UK), x = some k → ∀ z : UK, some z ∈ q.support →
              z.1 ∈ (hT.existsUnique_path none k.1).choose.support := by
        intro m
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro x hx
          cases x with
          | none =>
            exact ⟨.nil, trivial, fun _ h ↦ by cases h⟩
          | some k =>
            have hlt : depK (parK k) < m := lt_of_lt_of_le (hparK_lt k) hx
            obtain ⟨q', hdesc', hsup'⟩ := ih (depK (parK k)) hlt (parK k) le_rfl
            refine ⟨.cons (hparK_Tadj k) q', ⟨hparK_lt k, hdesc'⟩, fun k' hk' z hz ↦ ?_⟩
            cases hk'
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with h1 | h2
            · cases h1; exact (hT.existsUnique_path none k.1).choose.end_mem_support
            · have hspec := hparK_spec k
              cases hp : parK k with
              | none =>
                have hno_some : ∀ {x : Option UK} (q : TK.Walk x none), x = none →
                    IsNatDescWalk depK q → ∀ z : UK, some z ∉ q.support := by
                  intro x q
                  cases q with
                  | nil => intro _ _ z hz; simp at hz
                  | cons _ _ => intro hx hdesc _ _; subst hx; exact absurd hdesc.1 (by simp [depK])
                exact (hno_some q' hp hdesc' z h2).elim
              | some a =>
                rw [hp] at hspec
                exact hspec.2 z.1 (hsup' a hp z h2)
      have hTK_conn : TK.Connected := by
        have : Nonempty (Option UK) := ⟨none⟩
        refine ⟨fun a b ↦ ?_⟩
        obtain ⟨qa, _, _⟩ := hdesc_walk (depK a) a le_rfl
        obtain ⟨qb, _, _⟩ := hdesc_walk (depK b) b le_rfl
        exact ⟨qa.append qb.reverse⟩
      have hTK_edges : TK.edgeFinset.card = Fintype.card UK := by
        have hbij : (Finset.univ : Finset UK).card = TK.edgeFinset.card := by
          refine Finset.card_bij (fun k _ ↦ s(some k, parK k)) ?_ ?_ ?_
          · intro k _; rw [SimpleGraph.mem_edgeFinset]; exact hparK_Tadj k
          · intro k₁ _ k₂ _ heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact Option.some.inj h1
            · exfalso
              have hlt1 := hparK_lt k₁
              have hlt2 := hparK_lt k₂
              rw [h2] at hlt1; rw [← h1] at hlt2
              omega
          · intro e he
            rw [SimpleGraph.mem_edgeFinset] at he
            induction e using Sym2.ind with
            | _ a b =>
              rcases he with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
              · exact ⟨k, Finset.mem_univ k, rfl⟩
              · exact ⟨k, Finset.mem_univ k, Sym2.eq_swap⟩
        simpa using hbij.symm
      have hTK_tree : TK.IsTree := by
        rw [SimpleGraph.isTree_iff_connected_and_card]
        refine ⟨hTK_conn, ?_⟩
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hce : Fintype.card TK.edgeSet = TK.edgeFinset.card :=
          (Set.toFinset_card TK.edgeSet).symm
        rw [hce, hTK_edges, Fintype.card_option]
      let coverK : Option UK → Finset H.SimpleDipath
        | none => ∅
        | some k => cover k.1
      have hcovK_card : ∀ a : Option UK, (coverK a).card ≤ 4 := fun a ↦ by
        cases a with
        | none => simp [coverK]
        | some k => exact hcard k.1
      have hcovK_wt : ∀ a : Option UK, ∀ P ∈ coverK a, P.totalWeight ≤ ENNReal.ofReal α := by
        intro a P hP'
        cases a with
        | none => exact (Finset.notMem_empty _ hP').elim
        | some k => exact hwt k.1 P hP'
      have hcovK_mem : ∀ (a : Option UK) (p : TK.Walk none a), p.IsPath →
          ∀ z : UK, some z ∈ p.support → ∃ P ∈ coverK a, valK z ∈ P.verts := by
        intro a p hp z hz
        obtain ⟨q, hdesc, hsup⟩ := hdesc_walk (depK a) a le_rfl
        have hp_eq : p = q.reverse :=
          (hTK_tree.existsUnique_path none a).unique hp (isNatDescWalk_isPath q hdesc).reverse
        rw [hp_eq, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
        cases a with
        | none =>
          cases q with
          | nil =>
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            cases hz
          | cons _ _ =>
            have hlt0 : depK _ < depK none := hdesc.1
            simp [depK] at hlt0
        | some k =>
          have hz_pk : z.1 ∈ (hT.existsUnique_path none k.1).choose.support := hsup k rfl z hz
          have hz_eq : some (unopt z) = z.1 := hunopt z
          rw [← hz_eq] at hz_pk
          exact hcov k.1 (hT.existsUnique_path none k.1).choose
            (hT.existsUnique_path none k.1).choose_spec.1 (unopt z) hz_pk
      obtain ⟨assignUK, hcardUK, hwtUK, hwalkUK⟩ :=
        ih valK QK TK hUK_card_bound hQK_planar hTK_le hTK_tree coverK
          hcovK_card hcovK_wt hcovK_mem
      -- Transport `assignUK` from `UK` to `K.supp`.
      let toUK (k : K.supp) : UK := ⟨k.1.1, ⟨k.1, k.2, rfl⟩⟩
      refine ⟨fun k ↦ assignUK (toUK k), fun k ↦ hcardUK (toUK k), fun k ↦ hwtUK (toUK k), ?_⟩
      intro k₁ k₂ w
      have hw_K : ∀ x ∈ w.support, x ∈ K.supp := by
        intro x hx
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
        have hk1K := (SimpleGraph.ConnectedComponent.mem_supp_iff K k₁.1).mp k₁.2
        exact (SimpleGraph.ConnectedComponent.eq.mpr (w.takeUntil x hx).reachable.symm).trans hk1K
      -- Lift `w` into `QK` avoiding `none`.
      let liftWalk : ∀ {a b : S'c} (q : (Q.induce S'c).Walk a b)
          (hsup : ∀ x ∈ q.support, x ∈ K.supp),
          ∃ q' : QK.Walk (some ⟨a.1, ⟨a, hsup a q.start_mem_support, rfl⟩⟩)
            (some ⟨b.1, ⟨b, hsup b q.end_mem_support, rfl⟩⟩),
            none ∉ q'.support ∧
            ∀ z : UK, some z ∈ q'.support → ∃ x ∈ q.support, x.1 = z.1 := by
        intro a b q
        induction q with
        | nil =>
          intro hsup
          refine ⟨.nil, by simp, fun z hz ↦ ?_⟩
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          cases hz
          exact ⟨_, SimpleGraph.Walk.start_mem_support _, rfl⟩
        | @cons x y c hxy q' ihq =>
          intro hsup
          have hsub' : ∀ w' ∈ q'.support, w' ∈ K.supp := fun w' hw' ↦
            hsup w' (List.mem_cons_of_mem _ hw')
          obtain ⟨r', hno', hcov'⟩ := ihq hsub'
          have hadj_QK : QK.Adj (some ⟨x.1, ⟨x, hsup x (by simp), rfl⟩⟩)
              (some ⟨y.1, ⟨y, hsub' y q'.start_mem_support, rfl⟩⟩) :=
            (contractGraph_adj_some_some _ _).mpr hxy
          refine ⟨.cons hadj_QK r', ?_, ?_⟩
          · simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
            exact ⟨by simp, hno'⟩
          · intro z hz
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with h1 | h2
            · cases h1; exact ⟨x, by simp, rfl⟩
            · obtain ⟨x', hx', heq⟩ := hcov' z h2
              exact ⟨x', List.mem_cons_of_mem _ hx', heq⟩
      obtain ⟨w', hno_none, hw'_sup⟩ := liftWalk w hw_K
      obtain ⟨P, hPu', hPv', z, hz_sup, hzP⟩ := hwalkUK w' hno_none
      obtain ⟨⟨x', hx'_not⟩, hx'_mem, hx'_eq⟩ := hw'_sup z hz_sup
      have hx'_some : x' = some (unopt z) := hx'_eq.trans (hunopt z).symm
      refine ⟨P, hPu', hPv', unopt z, ⟨hx'_some ▸ hx'_not, ?_⟩, hzP⟩
      convert hx'_mem using 1
      exact Subtype.ext hx'_some.symm
    choose assignK hcardK hwtK hwalkK using hcomp_rec
    -- Define `assign u` for all `u : U`.
    let assign (u : U) : Finset H.SimpleDipath :=
      if hu : some u ∈ S' then sepPaths
      else
        let Ku := (Q.induce S'c).connectedComponentMk ⟨some u, hu⟩
        sepPaths ∪ assignK Ku ⟨⟨some u, hu⟩,
          (SimpleGraph.ConnectedComponent.mem_supp_iff Ku _).mpr rfl⟩
    refine ⟨assign, ?_, ?_, ?_⟩
    · intro u
      dsimp only [assign]
      split_ifs with hu
      · omega
      · exact (Finset.card_union_le _ _).trans (by
          have := hcardK ((Q.induce S'c).connectedComponentMk ⟨some u, hu⟩)
            ⟨⟨some u, hu⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩
          omega)
    · intro u P hP'
      dsimp only [assign] at hP'
      split_ifs at hP' with hu
      · exact hsep_wt P hP'
      · rcases Finset.mem_union.mp hP' with h1 | h2
        · exact hsep_wt P h1
        · exact hwtK _ _ P h2
    · intro u v w hno_none
      by_cases hhit : ∃ a ∈ w.support, a ∈ S'
      · obtain ⟨a, ha_sup, ha_S'⟩ := hhit
        cases ha : a with
        | none => exact (hno_none (ha ▸ ha_sup)).elim
        | some z =>
          rw [ha] at ha_sup ha_S'
          obtain ⟨P, hP_sep, hzP⟩ := hsep_cov z ha_S'
          have hPu : P ∈ assign u := by
            dsimp only [assign]; split_ifs with hu
            · exact hP_sep
            · exact Finset.mem_union_left _ hP_sep
          have hPv : P ∈ assign v := by
            dsimp only [assign]; split_ifs with hv
            · exact hP_sep
            · exact Finset.mem_union_left _ hP_sep
          exact ⟨P, hPu, hPv, z, ha_sup, hzP⟩
      · push Not at hhit
        have hu_not : some u ∉ S' := hhit (some u) w.start_mem_support
        have hv_not : some v ∉ S' := hhit (some v) w.end_mem_support
        let wDel : (Q.induce S'c).Walk ⟨some u, hu_not⟩ ⟨some v, hv_not⟩ := w.induce S'c hhit
        let Ku := (Q.induce S'c).connectedComponentMk ⟨some u, hu_not⟩
        let Kv := (Q.induce S'c).connectedComponentMk ⟨some v, hv_not⟩
        have hKeq : Ku = Kv := SimpleGraph.ConnectedComponent.eq.mpr wDel.reachable
        have huK : (⟨some u, hu_not⟩ : S'c) ∈ Ku.supp :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff Ku _).mpr rfl
        have hvK : (⟨some v, hv_not⟩ : S'c) ∈ Ku.supp :=
          (SimpleGraph.ConnectedComponent.mem_supp_iff Ku _).mpr hKeq.symm
        obtain ⟨P, hPuK, hPvK, z, ⟨hz_not, hz_sup⟩, hzP⟩ :=
          hwalkK Ku (k₁ := ⟨⟨some u, hu_not⟩, huK⟩) (k₂ := ⟨⟨some v, hv_not⟩, hvK⟩) wDel
        have hPu : P ∈ assign u := by
          dsimp only [assign]
          simp only [hu_not, ↓reduceDIte]
          exact Finset.mem_union_right _ hPuK
        have hcastK : ∀ {K₁ K₂ : (Q.induce S'c).ConnectedComponent}, K₁ = K₂ →
            ∀ (x : S'c) (h₁ : x ∈ K₁.supp) (h₂ : x ∈ K₂.supp),
              assignK K₁ ⟨x, h₁⟩ = assignK K₂ ⟨x, h₂⟩ := by
          rintro K₁ _ rfl x _ _; rfl
        have hPv : P ∈ assign v := by
          dsimp only [assign]
          simp only [hv_not, ↓reduceDIte]
          rw [hcastK hKeq.symm ⟨some v, hv_not⟩ _ hvK]
          exact Finset.mem_union_right _ hPvK
        have hmem_ind : ∀ {a b : Option U} (q : Q.Walk a b) (hq : ∀ x ∈ q.support, x ∈ S'c)
            (x : S'c), x ∈ (q.induce S'c hq).support → x.1 ∈ q.support := by
          intro a b q
          induction q with
          | nil =>
            intro _ x hx
            simp only [SimpleGraph.Walk.induce, SimpleGraph.Walk.support_nil,
              List.mem_singleton] at hx
            rw [hx]; exact SimpleGraph.Walk.start_mem_support _
          | @cons a₁ a₂ a₃ h12 q' ihq =>
            intro hq x hx
            simp only [SimpleGraph.Walk.induce, SimpleGraph.Walk.support_cons,
              List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact SimpleGraph.Walk.start_mem_support _
            · exact List.mem_cons_of_mem _ (ihq _ x hx')
        exact ⟨P, hPu, hPv, z, hmem_ind w hhit ⟨some z, hz_not⟩ hz_sup, hzP⟩

end TreeSeparatorRecursion

section SingleScaleCover

variable {V : Type*}

/-- Single-scale planar path cover at scale `α > 0`: assigns every vertex `v : V` at most
`32 * Nat.log 2 |V| + 33` simple dipaths of total weight `≤ α`, such that every pair `(u, v)` at
distance `≤ α` has a shared dipath intersecting a shortest `u ⇝ v` path. -/
private theorem exists_scale_path_cover [Fintype V] {G : WeightedDigraph V}
    (hpos : G.IsPosWeighted) (hP : G.IsPlanar) {α : ℝ} (hα : 0 < α) :
    ∃ assign : V → Finset G.SimpleDipath,
      (∀ v : V, (assign v).card ≤ 32 * Nat.log 2 (Fintype.card V) + 33) ∧
      (∀ v : V, ∀ P ∈ assign v, P.totalWeight ≤ ENNReal.ofReal α) ∧
      (∀ u v : V, G.dist u v ≤ ENNReal.ofReal α →
        ∃ P, P ∈ assign u ∧ P ∈ assign v ∧ ∃ z ∈ P.verts,
          G.dist u z + G.dist z v = G.dist u v) := by
  classical
  let Gα := G.truncate α
  have hGα_pos : Gα.IsPosWeighted := G.truncate_isPosWeighted hpos α
  have hGα_planar : Gα.IsPlanar := G.truncate_isPlanar hP α
  have hGα_wt : ∀ ⦃u v : V⦄, Gα.Adj u v → Gα.weight u v ≤ α := fun u v h ↦ by
    dsimp only [Gα] at h ⊢
    rw [WeightedDigraph.truncate_weight]
    exact ((G.truncate_adj_iff α u v).mp h).2
  let d := 2 * Nat.log 2 (Fintype.card V) + 2
  -- Build component-level assignments for every connected component `C` of `Gα.underlyingGraph`.
  have hcomp_cover : ∀ C : Gα.underlyingGraph.ConnectedComponent,
      ∃ assignC : C.supp → Finset G.SimpleDipath,
        (∀ v : C.supp, (assignC v).card ≤ 16 * d + 1) ∧
        (∀ v : C.supp, ∀ P ∈ assignC v, P.totalWeight ≤ ENNReal.ofReal α) ∧
        (∀ u v : C.supp, (Gα.induce C.supp).dist u v ≤ ENNReal.ofReal α →
          ∃ P, P ∈ assignC u ∧ P ∈ assignC v ∧ ∃ z ∈ P.verts,
            G.dist u.1 z + G.dist z v.1 ≤ (Gα.induce C.supp).dist u v) := by
    intro C
    let HC := Gα.induce C.supp
    have hHC_pos : HC.IsPosWeighted := WeightedDigraph.isPosWeighted_iff.mpr fun x y h ↦ by
      dsimp only [HC] at h ⊢
      rw [WeightedDigraph.induce_weight]
      exact WeightedDigraph.isPosWeighted_iff.mp hGα_pos (WeightedDigraph.induce_adj.mp h)
    have hHC_planar : HC.IsPlanar := by
      rw [WeightedDigraph.isPlanar_iff] at hGα_planar ⊢
      rw [WeightedDigraph.induce_underlyingGraph]
      exact hGα_planar.of_isMinor
        (SimpleGraph.IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ h ↦ h)
    have hHC_wt : ∀ ⦃x y : C.supp⦄, HC.Adj x y → HC.weight x y ≤ α := fun x y h ↦ by
      dsimp only [HC] at h ⊢
      rw [WeightedDigraph.induce_weight]
      exact hGα_wt (WeightedDigraph.induce_adj.mp h)
    have hHC_conn : HC.underlyingGraph.Connected := by
      rw [WeightedDigraph.induce_underlyingGraph]
      obtain ⟨x₀, hx₀⟩ := C.exists_rep
      have : Nonempty C.supp := ⟨⟨x₀, (SimpleGraph.ConnectedComponent.mem_supp_iff C x₀).mpr hx₀⟩⟩
      refine ⟨fun a b ↦ ?_⟩
      have ha := (SimpleGraph.ConnectedComponent.mem_supp_iff C a.1).mp a.2
      have hb := (SimpleGraph.ConnectedComponent.mem_supp_iff C b.1).mp b.2
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp (ha.trans hb.symm)
      refine ⟨w.induce C.supp fun z hz ↦ ?_⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact (SimpleGraph.ConnectedComponent.eq.mpr (w.takeUntil z hz).reachable.symm).trans ha
    obtain ⟨r₀_val, hr₀_eq⟩ := C.exists_rep
    let r₀ : C.supp := ⟨r₀_val, (SimpleGraph.ConnectedComponent.mem_supp_iff C r₀_val).mpr hr₀_eq⟩
    obtain ⟨U, Q, T, cover, hQ_planar, hTle, hTtree, hQ_adj, hcov_card, hcov_wt, hcov_mem,
        hU_deg, hwalk_conf⟩ :=
      exists_layer_decomposition (r₀ := r₀) hHC_pos hHC_planar hHC_wt hHC_conn
    -- Push a dipath from `HC` to `G`.
    let pushPath (P : HC.SimpleDipath) : G.SimpleDipath :=
      P.mapEmb Subtype.val Subtype.val_injective
        fun _ _ h ↦ ((G.truncate_adj_iff α _ _).mp (WeightedDigraph.induce_adj.mp h)).1
    have hpush_wt : ∀ P : HC.SimpleDipath, (pushPath P).totalWeight = P.totalWeight := fun P ↦
      P.totalWeight_mapEmb Subtype.val Subtype.val_injective
        (fun _ _ h ↦ ((G.truncate_adj_iff α _ _).mp (WeightedDigraph.induce_adj.mp h)).1)
        (fun _ _ _ ↦ by
          dsimp only [HC, Gα]
          rw [WeightedDigraph.induce_weight, WeightedDigraph.truncate_weight])
    have hlayer_rec : ∀ m : Fin (Fintype.card C.supp),
        ∃ assignM : U m → Finset HC.SimpleDipath,
          (∀ x : U m, (assignM x).card ≤ 8 * d) ∧
          (∀ x : U m, ∀ P ∈ assignM x, P.totalWeight ≤ ENNReal.ofReal α) ∧
          (∀ {x y : U m} (w : (Q m).Walk (some x) (some y)), none ∉ w.support →
            ∃ P, P ∈ assignM x ∧ P ∈ assignM y ∧
              ∃ z : U m, some z ∈ w.support ∧ z.1 ∈ P.verts) := by
      intro m
      have hcard_le : Fintype.card (U m) ≤ Fintype.card V := by
        calc Fintype.card (U m) ≤ Fintype.card C.supp := Fintype.card_subtype_le _
          _ ≤ Fintype.card V := Fintype.card_subtype_le _
      have hbound : 2 ^ d * Fintype.card (U m) < 3 ^ d :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hcard_le) (two_pow_mul_lt_three_pow (Fintype.card V))
      exact decompose_rooted_planar_tree d Subtype.val (Q m) (T m) hbound (hQ_planar m)
        (hTle m) (hTtree m) (cover m) (hcov_card m) (hcov_wt m) (hcov_mem m)
    choose assignM hcardM hwtM hwalkM using hlayer_rec
    let rootPath : G.SimpleDipath := WeightedDigraph.SimpleDipath.singleton G r₀.1
    have hroot_wt : rootPath.totalWeight ≤ ENNReal.ofReal α := by
      rw [WeightedDigraph.SimpleDipath.totalWeight_eq, WeightedDigraph.SimpleDipath.singleton_verts,
        WeightedDigraph.listWeight_singleton]
      exact bot_le
    let layersOf (v : C.supp) : Finset (Fin (Fintype.card C.supp)) :=
      Finset.univ.filter fun m ↦ v ∈ U m
    have hlayers_card : ∀ v : C.supp, (layersOf v).card ≤ 2 := by
      intro v
      have h := hU_deg v
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at h
      have heq : (Set.toFinite {m : Fin (Fintype.card C.supp) | v ∈ U m}).toFinset =
          layersOf v := by
        ext m; simp [layersOf]
      rwa [heq] at h
    let assignC (v : C.supp) : Finset G.SimpleDipath :=
      insert rootPath ((layersOf v).biUnion fun m ↦
        if hv : v ∈ U m then (assignM m ⟨v, hv⟩).image pushPath else ∅)
    refine ⟨assignC, ?_, ?_, ?_⟩
    · intro v
      have hbi : ((layersOf v).biUnion fun m ↦
            if hv : v ∈ U m then (assignM m ⟨v, hv⟩).image pushPath else ∅).card ≤ 16 * d := by
        calc ((layersOf v).biUnion fun m ↦
                if hv : v ∈ U m then (assignM m ⟨v, hv⟩).image pushPath else ∅).card
            ≤ ∑ m ∈ layersOf v,
                (if hv : v ∈ U m then (assignM m ⟨v, hv⟩).image pushPath else ∅).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _m ∈ layersOf v, 8 * d := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              split_ifs with hv
              · exact Finset.card_image_le.trans (hcardM m ⟨v, hv⟩)
              · simp
          _ = (layersOf v).card * (8 * d) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 2 * (8 * d) := Nat.mul_le_mul_right _ (hlayers_card v)
          _ = 16 * d := by ring
      exact (Finset.card_insert_le _ _).trans (by omega)
    · intro v P hP'
      rcases Finset.mem_insert.mp hP' with rfl | hmem
      · exact hroot_wt
      · rcases Finset.mem_biUnion.mp hmem with ⟨m, _, hPm⟩
        split_ifs at hPm with hv
        · rcases Finset.mem_image.mp hPm with ⟨P', hP'm, rfl⟩
          rw [hpush_wt]
          exact hwtM m ⟨v, hv⟩ P' hP'm
        · exact (Finset.notMem_empty _ hPm).elim
    · intro u v hdist
      have hreach : HC.Reachable u v :=
        WeightedDigraph.dist_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist)
      obtain ⟨p, _, hp_wt⟩ := WeightedDigraph.exists_isPath_walkWeight_eq_dist hreach
      have hp_le : p.walkWeight ≤ ENNReal.ofReal α := hp_wt.le.trans hdist
      have htri_of_mem : ∀ z ∈ p.support, G.dist u.1 z.1 + G.dist z.1 v.1 ≤ HC.dist u v := by
        intro z hz
        have hadd := WeightedDigraph.dist_add_dist_eq_of_mem_shortest p hp_wt hz
        have hle1 : G.dist u.1 z.1 ≤ HC.dist u z :=
          (G.dist_le_truncate_dist α u.1 z.1).trans (Gα.dist_induce_ge C.supp u z)
        have hle2 : G.dist z.1 v.1 ≤ HC.dist z v :=
          (G.dist_le_truncate_dist α z.1 v.1).trans (Gα.dist_induce_ge C.supp z v)
        exact (add_le_add hle1 hle2).trans (le_of_eq hadd)
      rcases hwalk_conf p hp_le with hr0_mem | ⟨m, hm_sub⟩
      · refine ⟨rootPath, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _, r₀.1,
          by dsimp only [rootPath]; rw [WeightedDigraph.SimpleDipath.singleton_verts]; simp,
          htri_of_mem r₀ hr0_mem⟩
      · -- Lift `p` into `(Q m).Walk (some ⟨u, _⟩) (some ⟨v, _⟩)` avoiding `none`.
        have liftP : ∀ {a b : C.supp} (q : HC.DWalk a b)
            (hsup : ∀ z ∈ q.support, z ∈ U m),
            ∃ w : (Q m).Walk (some ⟨a, hsup a q.start_mem_support⟩)
              (some ⟨b, hsup b q.end_mem_support⟩),
              none ∉ w.support ∧
              ∀ z : U m, some z ∈ w.support → z.1 ∈ q.support := by
          intro a b q
          induction q with
          | nil =>
            intro hsup
            refine ⟨.nil, by simp, fun z hz ↦ ?_⟩
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            cases hz
            exact WeightedDigraph.DWalk.start_mem_support _
          | @cons a₁ a₂ a₃ h12 q' ihq =>
            intro hsup
            have hsub' : ∀ z ∈ q'.support, z ∈ U m := fun z hz ↦
              hsup z (by rw [WeightedDigraph.DWalk.support_cons]; exact List.mem_cons_of_mem _ hz)
            obtain ⟨w', hno', hcov'⟩ := ihq hsub'
            have hadj : (Q m).Adj (some ⟨a₁, hsup a₁ (by simp)⟩)
                (some ⟨a₂, hsub' a₂ q'.start_mem_support⟩) :=
              hQ_adj m _ _ (WeightedDigraph.underlyingGraph_adj.mpr (Or.inl h12))
            refine ⟨.cons hadj w', ?_, ?_⟩
            · simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
              exact ⟨by simp, hno'⟩
            · intro z hz
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
              rcases hz with h1 | h2
              · cases h1; exact WeightedDigraph.DWalk.start_mem_support _
              · rw [WeightedDigraph.DWalk.support_cons]
                exact List.mem_cons_of_mem _ (hcov' z h2)
        obtain ⟨w, hno_none, hw_sup⟩ := liftP p hm_sub
        obtain ⟨P, hPuM, hPvM, z, hz_sup, hzP⟩ := hwalkM m w hno_none
        have huU : u ∈ U m := hm_sub u p.start_mem_support
        have hvU : v ∈ U m := hm_sub v p.end_mem_support
        have hPu : pushPath P ∈ assignC u := by
          apply Finset.mem_insert_of_mem
          refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huU⟩, ?_⟩
          simp only [huU, ↓reduceDIte]
          exact Finset.mem_image_of_mem pushPath hPuM
        have hPv : pushPath P ∈ assignC v := by
          apply Finset.mem_insert_of_mem
          refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU⟩, ?_⟩
          simp only [hvU, ↓reduceDIte]
          exact Finset.mem_image_of_mem pushPath hPvM
        refine ⟨pushPath P, hPu, hPv, z.1.1,
          (P.mem_mapEmb_iff _ _ _ _).mpr ⟨z.1, hzP, rfl⟩,
          htri_of_mem z.1 (hw_sup z hz_sup)⟩
  choose assignC hcardC hwtC hhitC using hcomp_cover
  let assign (v : V) : Finset G.SimpleDipath :=
    assignC (Gα.underlyingGraph.connectedComponentMk v)
      ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩
  refine ⟨assign, ?_, ?_, ?_⟩
  · intro v
    have h := hcardC (Gα.underlyingGraph.connectedComponentMk v)
      ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩
    dsimp only [assign, d] at h ⊢
    omega
  · intro v P hP'
    exact hwtC _ _ P hP'
  · intro u v hdist
    have hreach : G.Reachable u v :=
      WeightedDigraph.dist_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist)
    obtain ⟨p, _, hp_wt⟩ := WeightedDigraph.exists_isPath_walkWeight_eq_dist hreach
    obtain ⟨q, hq_sup, hq_wt⟩ := p.liftTruncate (le_of_lt hα) (hp_wt.le.trans hdist)
    let C := Gα.underlyingGraph.connectedComponentMk u
    have hq_C : ∀ z ∈ q.support, z ∈ C.supp := by
      intro z hz
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      obtain ⟨q₁, _, _, _, hsub₁, _⟩ := q.exists_split_of_mem_support hz
      have hreach_u : Gα.underlyingGraph.Reachable u z := ⟨q₁.toUnderlyingWalk⟩
      exact SimpleGraph.ConnectedComponent.eq.mpr hreach_u.symm
    have huC : u ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C u).mpr rfl
    have hvC : v ∈ C.supp := hq_C v q.end_mem_support
    have hCeq : Gα.underlyingGraph.connectedComponentMk v = C :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C v).mp hvC
    have hdistC_eq : (Gα.induce C.supp).dist ⟨u, huC⟩ ⟨v, hvC⟩ = G.dist u v := by
      refine le_antisymm ?_
        ((G.dist_le_truncate_dist α u v).trans (Gα.dist_induce_ge C.supp ⟨u, huC⟩ ⟨v, hvC⟩))
      have h1 := (Gα.induce C.supp).dist_le_walkWeight (q.restrict hq_C)
      rw [WeightedDigraph.DWalk.walkWeight_restrict, hq_wt, hp_wt] at h1
      exact h1
    obtain ⟨P, hPuC, hPvC, z, hzP, htri⟩ := hhitC C ⟨u, huC⟩ ⟨v, hvC⟩ (hdistC_eq.symm ▸ hdist)
    rw [hdistC_eq] at htri
    have hcastC : ∀ {C₁ C₂ : Gα.underlyingGraph.ConnectedComponent}, C₁ = C₂ →
        ∀ (x : V) (h₁ : x ∈ C₁.supp) (h₂ : x ∈ C₂.supp),
          assignC C₁ ⟨x, h₁⟩ = assignC C₂ ⟨x, h₂⟩ := by
      rintro C₁ _ rfl x _ _; rfl
    have hPv : P ∈ assign v := by
      dsimp only [assign]
      rw [hcastC hCeq v _ hvC]
      exact hPvC
    exact ⟨P, hPuC, hPv, z, hzP, le_antisymm htri (G.dist_triangle u z v)⟩

end SingleScaleCover

section BucketingCoveringSet

variable {V : Type*}

private noncomputable def toBucketSet (G : WeightedDigraph V) (α ε : ℝ) (v : V)
    (P : G.SimpleDipath) (b : Fin (Nat.floor (8 / ε) + 1)) : Finset (Fin P.verts.length) := by
  classical
  exact Finset.univ.filter fun i : Fin P.verts.length ↦
    G.Reachable v P.verts[i.1] ∧ (G.dist v P.verts[i.1]).toReal ≤ α ∧
    (b.1 : ℝ) * (ε * α / 4) ≤
      (G.dist v P.verts[i.1]).toReal - (P.prefixWeight i.1).toReal + α ∧
    (G.dist v P.verts[i.1]).toReal - (P.prefixWeight i.1).toReal + α <
      ((b.1 : ℝ) + 1) * (ε * α / 4)

private noncomputable def fromBucketSet (G : WeightedDigraph V) (α ε : ℝ) (v : V)
    (P : G.SimpleDipath) (b : Fin (Nat.floor (8 / ε) + 1)) : Finset (Fin P.verts.length) := by
  classical
  exact Finset.univ.filter fun j : Fin P.verts.length ↦
    G.Reachable P.verts[j.1] v ∧ (G.dist P.verts[j.1] v).toReal ≤ α ∧
    (b.1 : ℝ) * (ε * α / 4) ≤
      (G.dist P.verts[j.1] v).toReal + (P.prefixWeight j.1).toReal ∧
    (G.dist P.verts[j.1] v).toReal + (P.prefixWeight j.1).toReal <
      ((b.1 : ℝ) + 1) * (ε * α / 4)

/-- Bucketing `ε`-covering set `C(v, P) ⊆ P` for a vertex `v` and dipath `P` of weight `≤ α`. -/
private noncomputable def epsCoverBucket (G : WeightedDigraph V) (α ε : ℝ)
    (v : V) (P : G.SimpleDipath) : Finset V := by
  classical
  let M : ℕ := Nat.floor (8 / ε) + 1
  let Cto : Finset V := (Finset.univ : Finset (Fin M)).biUnion fun b ↦
    if h : (toBucketSet G α ε v P b).Nonempty then
      {P.verts[((toBucketSet G α ε v P b).min' h).1]}
    else ∅
  let Cfrom : Finset V := (Finset.univ : Finset (Fin M)).biUnion fun b ↦
    if h : (fromBucketSet G α ε v P b).Nonempty then
      {P.verts[((fromBucketSet G α ε v P b).max' h).1]}
    else ∅
  exact Cto ∪ Cfrom

private lemma epsCoverBucket_subset (G : WeightedDigraph V) (α ε : ℝ)
    (v : V) (P : G.SimpleDipath) :
    ∀ x ∈ epsCoverBucket G α ε v P, x ∈ P.verts := by
  classical
  intro x hx
  unfold epsCoverBucket at hx
  rcases Finset.mem_union.mp hx with h1 | h2
  · rcases Finset.mem_biUnion.mp h1 with ⟨b, _, hxb⟩
    split_ifs at hxb with hne
    · rw [Finset.mem_singleton.mp hxb]; exact List.getElem_mem _
    · exact (Finset.notMem_empty _ hxb).elim
  · rcases Finset.mem_biUnion.mp h2 with ⟨b, _, hxb⟩
    split_ifs at hxb with hne
    · rw [Finset.mem_singleton.mp hxb]; exact List.getElem_mem _
    · exact (Finset.notMem_empty _ hxb).elim

private lemma epsCoverBucket_card_le (G : WeightedDigraph V) (α ε : ℝ)
    (v : V) (P : G.SimpleDipath) :
    (epsCoverBucket G α ε v P).card ≤ 2 * (Nat.floor (8 / ε) + 1) := by
  classical
  unfold epsCoverBucket
  dsimp only
  let M := Nat.floor (8 / ε) + 1
  have hbi : ∀ (f : Fin M → Finset V), (∀ b, (f b).card ≤ 1) →
      ((Finset.univ : Finset (Fin M)).biUnion f).card ≤ M := by
    intro f hf
    calc ((Finset.univ : Finset (Fin M)).biUnion f).card
        ≤ ∑ b : Fin M, (f b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b : Fin M, 1 := Finset.sum_le_sum fun b _ ↦ hf b
      _ = M := by simp
  refine (Finset.card_union_le _ _).trans ?_
  have h2M : M + M = 2 * M := (two_mul M).symm
  rw [← h2M]
  refine add_le_add (hbi _ fun b ↦ ?_) (hbi _ fun b ↦ ?_)
  · by_cases h : (toBucketSet G α ε v P b).Nonempty
    · simp [h]
    · simp [h]
  · by_cases h : (fromBucketSet G α ε v P b).Nonempty
    · simp [h]
    · simp [h]

private lemma epsCoverBucket_approx {G : WeightedDigraph V} {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {P : G.SimpleDipath} (hP_wt : P.totalWeight ≤ ENNReal.ofReal α)
    {u v z : V} (hzP : z ∈ P.verts)
    (hdist_lo : α / 2 ≤ (G.dist u v).toReal)
    (hdist_hi : G.dist u v ≤ ENNReal.ofReal α)
    (htri : G.dist u z + G.dist z v = G.dist u v) :
    ∃ u' ∈ epsCoverBucket G α ε u P, ∃ v' ∈ epsCoverBucket G α ε v P,
      G.dist u u' + P.pathDist u' v' + G.dist v' v ≤ ENNReal.ofReal (1 + ε) * G.dist u v := by
  classical
  let δ : ℝ := ε * α / 4
  have hδ_pos : 0 < δ := by positivity
  let M : ℕ := Nat.floor (8 / ε) + 1
  have h2α_lt : 2 * α < (M : ℝ) * δ := by
    have h1 : 8 / ε < (M : ℝ) := by
      dsimp only [M]; push_cast; exact Nat.lt_floor_add_one (8 / ε)
    have h2 : (8 / ε) * δ = 2 * α := by
      dsimp only [δ]
      field_simp
      ring
    nlinarith
  obtain ⟨k_nat, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hzP
  let k : Fin P.verts.length := ⟨k_nat, hk_lt⟩
  have hnt_uv : G.dist u v ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist_hi
  have hnt_uz : G.dist u P.verts[k.1] ≠ ⊤ :=
    ne_top_of_le_ne_top hnt_uv (le_self_add.trans (le_of_eq htri))
  have hnt_zv : G.dist P.verts[k.1] v ≠ ⊤ :=
    ne_top_of_le_ne_top hnt_uv (le_add_self.trans (le_of_eq htri))
  have hreach_uz : G.Reachable u P.verts[k.1] := WeightedDigraph.dist_ne_top_iff.mp hnt_uz
  have hreach_zv : G.Reachable P.verts[k.1] v := WeightedDigraph.dist_ne_top_iff.mp hnt_zv
  have hpref_le : (P.prefixWeight k.1).toReal ≤ α := by
    have h1 : P.prefixWeight k.1 ≤ P.totalWeight := by
      rw [← P.prefixWeight_last]
      exact P.prefixWeight_mono (by omega)
        (by have := List.length_pos_of_ne_nil P.nonempty; omega)
    have h2 : P.prefixWeight k.1 ≤ ENNReal.ofReal α := h1.trans hP_wt
    exact ENNReal.toReal_le_of_le_ofReal (le_of_lt hα) h2
  have huz_le : (G.dist u P.verts[k.1]).toReal ≤ α :=
    ENNReal.toReal_le_of_le_ofReal (le_of_lt hα)
      ((le_self_add.trans (le_of_eq htri)).trans hdist_hi)
  have hzv_le : (G.dist P.verts[k.1] v).toReal ≤ α :=
    ENNReal.toReal_le_of_le_ofReal (le_of_lt hα)
      ((le_add_self.trans (le_of_eq htri)).trans hdist_hi)
  -- Forward bucket for `u` → `P.verts[k]`.
  let val_to : ℝ := (G.dist u P.verts[k.1]).toReal - (P.prefixWeight k.1).toReal + α
  have hval_to_nn : 0 ≤ val_to := by
    have := ENNReal.toReal_nonneg (a := G.dist u P.verts[k.1])
    linarith only [this, hpref_le]
  have hval_to_le : val_to ≤ 2 * α := by
    have := ENNReal.toReal_nonneg (a := P.prefixWeight k.1)
    linarith only [this, huz_le]
  let b1_nat : ℕ := Nat.floor (val_to / δ)
  have hb1_lt : b1_nat < M := by
    have h1 : (b1_nat : ℝ) ≤ val_to / δ := Nat.floor_le (div_nonneg hval_to_nn (le_of_lt hδ_pos))
    have h2 : (b1_nat : ℝ) * δ ≤ val_to := (le_div_iff₀ hδ_pos).mp h1
    have h3 : (b1_nat : ℝ) * δ < (M : ℝ) * δ := lt_of_le_of_lt (h2.trans hval_to_le) h2α_lt
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right h3 (le_of_lt hδ_pos))
  let b1 : Fin M := ⟨b1_nat, hb1_lt⟩
  have hk_to : k ∈ toBucketSet G α ε u P b1 := by
    unfold toBucketSet
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hreach_uz, huz_le, ?_, ?_⟩
    · exact (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg hval_to_nn (le_of_lt hδ_pos)))
    · exact (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one (val_to / δ))
  have hto_ne : (toBucketSet G α ε u P b1).Nonempty := ⟨k, hk_to⟩
  let i : Fin P.verts.length := (toBucketSet G α ε u P b1).min' hto_ne
  have hi_le_k : i ≤ k := Finset.min'_le _ k hk_to
  have hi_mem : i ∈ toBucketSet G α ε u P b1 := Finset.min'_mem _ hto_ne
  have hi_spec : G.Reachable u P.verts[i.1] ∧ (G.dist u P.verts[i.1]).toReal ≤ α ∧
      (b1.1 : ℝ) * δ ≤ (G.dist u P.verts[i.1]).toReal - (P.prefixWeight i.1).toReal + α ∧
      (G.dist u P.verts[i.1]).toReal - (P.prefixWeight i.1).toReal + α <
        ((b1.1 : ℝ) + 1) * δ := by
    unfold toBucketSet at hi_mem
    exact (Finset.mem_filter.mp hi_mem).2
  have hu'_mem : P.verts[i.1] ∈ epsCoverBucket G α ε u P := by
    unfold epsCoverBucket
    apply Finset.mem_union_left
    refine Finset.mem_biUnion.mpr ⟨b1, Finset.mem_univ _, ?_⟩
    simp only [hto_ne, ↓reduceDIte]
    exact Finset.mem_singleton_self _
  -- Backward bucket for `P.verts[k]` → `v`.
  let val_from : ℝ := (G.dist P.verts[k.1] v).toReal + (P.prefixWeight k.1).toReal
  have hval_from_nn : 0 ≤ val_from := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hval_from_le : val_from ≤ 2 * α := by linarith only [hzv_le, hpref_le]
  let b2_nat : ℕ := Nat.floor (val_from / δ)
  have hb2_lt : b2_nat < M := by
    have h1 : (b2_nat : ℝ) ≤ val_from / δ :=
      Nat.floor_le (div_nonneg hval_from_nn (le_of_lt hδ_pos))
    have h2 : (b2_nat : ℝ) * δ ≤ val_from := (le_div_iff₀ hδ_pos).mp h1
    have h3 : (b2_nat : ℝ) * δ < (M : ℝ) * δ := lt_of_le_of_lt (h2.trans hval_from_le) h2α_lt
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right h3 (le_of_lt hδ_pos))
  let b2 : Fin M := ⟨b2_nat, hb2_lt⟩
  have hk_from : k ∈ fromBucketSet G α ε v P b2 := by
    unfold fromBucketSet
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hreach_zv, hzv_le, ?_, ?_⟩
    · exact (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg hval_from_nn (le_of_lt hδ_pos)))
    · exact (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one (val_from / δ))
  have hfrom_ne : (fromBucketSet G α ε v P b2).Nonempty := ⟨k, hk_from⟩
  let j : Fin P.verts.length := (fromBucketSet G α ε v P b2).max' hfrom_ne
  have hk_le_j : k ≤ j := Finset.le_max' _ k hk_from
  have hj_mem : j ∈ fromBucketSet G α ε v P b2 := Finset.max'_mem _ hfrom_ne
  have hj_spec : G.Reachable P.verts[j.1] v ∧ (G.dist P.verts[j.1] v).toReal ≤ α ∧
      (b2.1 : ℝ) * δ ≤ (G.dist P.verts[j.1] v).toReal + (P.prefixWeight j.1).toReal ∧
      (G.dist P.verts[j.1] v).toReal + (P.prefixWeight j.1).toReal < ((b2.1 : ℝ) + 1) * δ := by
    unfold fromBucketSet at hj_mem
    exact (Finset.mem_filter.mp hj_mem).2
  have hv'_mem : P.verts[j.1] ∈ epsCoverBucket G α ε v P := by
    unfold epsCoverBucket
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨b2, Finset.mem_univ _, ?_⟩
    simp only [hfrom_ne, ↓reduceDIte]
    exact Finset.mem_singleton_self _
  refine ⟨P.verts[i.1], hu'_mem, P.verts[j.1], hv'_mem, ?_⟩
  -- Compare finite real values and convert back to `ℝ≥0∞`.
  have hnt_ui : G.dist u P.verts[i.1] ≠ ⊤ := WeightedDigraph.dist_ne_top_iff.mpr hi_spec.1
  have hnt_jv : G.dist P.verts[j.1] v ≠ ⊤ := WeightedDigraph.dist_ne_top_iff.mpr hj_spec.1
  have hnt_pij : P.pathDist P.verts[i.1] P.verts[j.1] ≠ ⊤ := by
    rw [P.pathDist_getElem (hi_le_k.trans hk_le_j)]
    exact ENNReal.sub_ne_top (P.prefixWeight_ne_top j.1)
  have hpij_real : (P.pathDist P.verts[i.1] P.verts[j.1]).toReal =
      (P.prefixWeight j.1).toReal - (P.prefixWeight i.1).toReal := by
    rw [P.pathDist_getElem (hi_le_k.trans hk_le_j),
      ENNReal.toReal_sub_of_le (P.prefixWeight_mono (hi_le_k.trans hk_le_j) j.2)
        (P.prefixWeight_ne_top j.1)]
  have hsum_real : (G.dist u P.verts[i.1] + P.pathDist P.verts[i.1] P.verts[j.1] +
      G.dist P.verts[j.1] v).toReal ≤ (1 + ε) * (G.dist u v).toReal := by
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hnt_ui, hnt_pij⟩) hnt_jv,
      ENNReal.toReal_add hnt_ui hnt_pij, hpij_real]
    have htriR : (G.dist u P.verts[k.1]).toReal + (G.dist P.verts[k.1] v).toReal =
        (G.dist u v).toReal := by
      rw [← ENNReal.toReal_add hnt_uz hnt_zv, htri]
    have hto_ineq : (G.dist u P.verts[i.1]).toReal - (P.prefixWeight i.1).toReal + α <
        ((b1.1 : ℝ) + 1) * δ := hi_spec.2.2.2
    have hto_lo : (b1.1 : ℝ) * δ ≤ (G.dist u P.verts[k.1]).toReal -
        (P.prefixWeight k.1).toReal + α :=
      (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg hval_to_nn (le_of_lt hδ_pos)))
    have hfrom_ineq : (G.dist P.verts[j.1] v).toReal + (P.prefixWeight j.1).toReal <
        ((b2.1 : ℝ) + 1) * δ := hj_spec.2.2.2
    have hfrom_lo : (b2.1 : ℝ) * δ ≤ (G.dist P.verts[k.1] v).toReal +
        (P.prefixWeight k.1).toReal :=
      (le_div_iff₀ hδ_pos).mp (Nat.floor_le (div_nonneg hval_from_nn (le_of_lt hδ_pos)))
    have h2δ : 2 * δ ≤ ε * (G.dist u v).toReal := by
      have hmul : ε * (α / 2) ≤ ε * (G.dist u v).toReal :=
        mul_le_mul_of_nonneg_left hdist_lo (le_of_lt hε)
      have heq : 2 * δ = ε * (α / 2) := by dsimp only [δ]; ring
      linarith only [hmul, heq]
    have h1 : (G.dist u P.verts[i.1]).toReal - (P.prefixWeight i.1).toReal <
        (G.dist u P.verts[k.1]).toReal - (P.prefixWeight k.1).toReal + δ := by
      linarith only [hto_ineq, hto_lo]
    have h2 : (G.dist P.verts[j.1] v).toReal + (P.prefixWeight j.1).toReal <
        (G.dist P.verts[k.1] v).toReal + (P.prefixWeight k.1).toReal + δ := by
      linarith only [hfrom_ineq, hfrom_lo]
    have hexp : (1 + ε) * (G.dist u v).toReal = (G.dist u v).toReal + ε * (G.dist u v).toReal := by
      ring
    linarith only [h1, h2, htriR, h2δ, hexp]
  have hnt_lhs : G.dist u P.verts[i.1] + P.pathDist P.verts[i.1] P.verts[j.1] +
      G.dist P.verts[j.1] v ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hnt_ui, hnt_pij⟩, hnt_jv⟩
  have hnt_rhs : ENNReal.ofReal (1 + ε) * G.dist u v ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hnt_uv
  rw [← ENNReal.toReal_le_toReal hnt_lhs hnt_rhs, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith only [hε])]
  exact hsum_real

end BucketingCoveringSet

section PlanarPathCoverMain

variable {V : Type u}

/-- **Lemma 2 (`lem:distancelabel`, Path Cover for Planar Digraphs, Thorup [Tho04] Lemmas 3.2,
3.4, 3.5)**:
For every finite positively weighted planar digraph `G` on `n` vertices with aspect ratio `Φ` and
every `ε > 0`, there is an indexed family of simple dipaths `path : ι → G.SimpleDipath`, per-vertex
associated subsets `assoc v : Finset ι` of size at most
`(32 · ⌊log₂ n⌋ + 33) · (⌊log₂ ⌊Φ⌋⌋ + 1) + 1 = O(log n · (log Φ + 1))`, and `ε`-covering sets
`coverSet v i ⊆ (path i).verts` of size at most `2 · (⌊8 / ε⌋ + 1) = O(ε⁻¹)`, such that for every
reachable pair `u ⇝_G v`, there exist `i ∈ assoc u ∩ assoc v`, `u' ∈ coverSet u i`, and
`v' ∈ coverSet v i` with
`d_G(u, u') + d_{path i}(u', v') + d_G(v', v) ≤ (1 + ε) · d_G(u, v)`. -/
theorem exists_planar_path_cover [Fintype V] {G : WeightedDigraph V}
    (hpos : G.IsPosWeighted) (hP : G.IsPlanar) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type u) (_ : Fintype ι) (path : ι → G.SimpleDipath)
      (assoc : V → Finset ι) (coverSet : V → ι → Finset V),
      (∀ v : V, (assoc v).card ≤
        (32 * Nat.log 2 (Fintype.card V) + 33) *
          (Nat.log 2 (Nat.floor G.aspectRatio) + 1) + 1) ∧
      (∀ v : V, ∀ i ∈ assoc v,
        (∀ x ∈ coverSet v i, x ∈ (path i).verts) ∧
        (coverSet v i).card ≤ 2 * (Nat.floor (8 / ε) + 1)) ∧
      (∀ u v : V, G.Reachable u v →
        ∃ i, i ∈ assoc u ∧ i ∈ assoc v ∧ ∃ u' ∈ coverSet u i, ∃ v' ∈ coverSet v i,
          G.dist u u' + (path i).pathDist u' v' + G.dist v' v ≤
            ENNReal.ofReal (1 + ε) * G.dist u v) := by
  classical
  let numScales : ℕ := Nat.log 2 (Nat.floor G.aspectRatio) + 1
  let scaleVal (s : Fin numScales) : ℝ := (2 : ℝ) ^ (s.1 + 1) * G.minPosDist
  have hmin_pos : 0 < G.minPosDist := G.minPosDist_pos hpos
  have hscale_pos : ∀ s : Fin numScales, 0 < scaleVal s := fun s ↦ by
    dsimp only [scaleVal]; positivity
  have hscale_ex : ∀ s : Fin numScales,
      ∃ assignS : V → Finset G.SimpleDipath,
        (∀ v : V, (assignS v).card ≤ 32 * Nat.log 2 (Fintype.card V) + 33) ∧
        (∀ v : V, ∀ P ∈ assignS v, P.totalWeight ≤ ENNReal.ofReal (scaleVal s)) ∧
        (∀ u v : V, G.dist u v ≤ ENNReal.ofReal (scaleVal s) →
          ∃ P, P ∈ assignS u ∧ P ∈ assignS v ∧ ∃ z ∈ P.verts,
            G.dist u z + G.dist z v = G.dist u v) := fun s ↦
    exists_scale_path_cover hpos hP (hscale_pos s)
  choose assignS hcardS hwtS hhitS using hscale_ex
  -- Collect all paths appearing at scale `s` into a finite index type `ι`.
  let poolS (s : Fin numScales) : Finset G.SimpleDipath :=
    Finset.univ.biUnion fun v : V ↦ assignS s v
  let ι := V ⊕ Σ s : Fin numScales, {P : G.SimpleDipath // P ∈ poolS s}
  have : Fintype ι := inferInstance
  let path : ι → G.SimpleDipath
    | .inl v => WeightedDigraph.SimpleDipath.singleton G v
    | .inr ⟨_, P⟩ => P.1
  let assoc (v : V) : Finset ι :=
    insert (.inl v) ((Finset.univ : Finset (Fin numScales)).biUnion fun s ↦
      (assignS s v).attach.image fun P ↦
        .inr ⟨s, ⟨P.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, P.2⟩⟩⟩)
  let coverSet (v : V) : ι → Finset V
    | .inl w => {w}
    | .inr ⟨s, P⟩ => epsCoverBucket G (scaleVal s) ε v P.1
  refine ⟨ι, inferInstance, path, assoc, coverSet, ?_, ?_, ?_⟩
  · intro v
    have hbi : ((Finset.univ : Finset (Fin numScales)).biUnion fun s ↦
          (assignS s v).attach.image fun P ↦
            (.inr ⟨s, ⟨P.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, P.2⟩⟩⟩ : ι)).card ≤
        (32 * Nat.log 2 (Fintype.card V) + 33) * numScales := by
      calc ((Finset.univ : Finset (Fin numScales)).biUnion fun s ↦ _).card
          ≤ ∑ s : Fin numScales, ((assignS s v).attach.image fun P ↦ _).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ s : Fin numScales, (assignS s v).card := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            exact Finset.card_image_le.trans (by simp)
        _ ≤ ∑ _s : Fin numScales, (32 * Nat.log 2 (Fintype.card V) + 33) :=
            Finset.sum_le_sum fun s _ ↦ hcardS s v
        _ = numScales * (32 * Nat.log 2 (Fintype.card V) + 33) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ = (32 * Nat.log 2 (Fintype.card V) + 33) * numScales := mul_comm _ _
    dsimp only [assoc, numScales] at hbi ⊢
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hbi)
  · intro v i _
    cases i with
    | inl w =>
      refine ⟨fun x hx ↦ ?_, by simp [coverSet]; omega⟩
      rw [Finset.mem_singleton.mp hx]
      dsimp only [path]
      rw [WeightedDigraph.SimpleDipath.singleton_verts]
      simp
    | inr sP =>
      rcases sP with ⟨s, P⟩
      exact ⟨epsCoverBucket_subset G (scaleVal s) ε v P.1,
        epsCoverBucket_card_le G (scaleVal s) ε v P.1⟩
  · intro u v hreach
    by_cases huv : u = v
    · subst huv
      refine ⟨.inl u, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _,
        u, Finset.mem_singleton_self u, u, Finset.mem_singleton_self u, ?_⟩
      have hself : (path (.inl u)).pathDist u u = 0 :=
        (path (.inl u)).pathDist_self_of_mem
          (by dsimp only [path]; rw [WeightedDigraph.SimpleDipath.singleton_verts]; simp)
      simp [hself]
    · have hlo : G.minPosDist ≤ (G.dist u v).toReal := G.minPosDist_le_dist huv hreach
      have hhi : (G.dist u v).toReal ≤ G.maxFinDist := G.dist_le_maxFinDist huv hreach
      let q : ℝ := (G.dist u v).toReal / G.minPosDist
      have hq_ge1 : 1 ≤ q := (one_le_div hmin_pos).mpr hlo
      have hq_leΦ : q ≤ G.aspectRatio := by
        dsimp only [q]; rw [G.aspectRatio_eq]
        exact div_le_div_of_nonneg_right hhi (le_of_lt hmin_pos)
      have hfloor_pos : 1 ≤ Nat.floor q := Nat.le_floor (by exact_mod_cast hq_ge1)
      have hfloor_le : Nat.floor q ≤ Nat.floor G.aspectRatio := Nat.floor_mono hq_leΦ
      let s_nat : ℕ := Nat.log 2 (Nat.floor q)
      have hs_lt : s_nat < numScales := by
        have hmono : Nat.log 2 (Nat.floor q) ≤ Nat.log 2 (Nat.floor G.aspectRatio) :=
          Nat.log_mono_right hfloor_le
        dsimp only [s_nat, numScales]
        omega
      let s : Fin numScales := ⟨s_nat, hs_lt⟩
      have h2s_le : (2 : ℝ) ^ s.1 ≤ q := by
        have h1 : 2 ^ s.1 ≤ Nat.floor q := Nat.pow_log_le_self 2 (by omega)
        have h2 : ((2 ^ s.1 : ℕ) : ℝ) ≤ (Nat.floor q : ℝ) := Nat.cast_le.mpr h1
        have h3 : (Nat.floor q : ℝ) ≤ q := Nat.floor_le (by linarith only [hq_ge1])
        simpa using h2.trans h3
      have hq_lt : q < (2 : ℝ) ^ (s.1 + 1) := by
        have h1 : Nat.floor q < 2 ^ (s.1 + 1) :=
          Nat.lt_pow_succ_log_self (by norm_num) (Nat.floor q)
        have h2 : (Nat.floor q : ℝ) + 1 ≤ ((2 ^ (s.1 + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt h1
        have h3 : q < (Nat.floor q : ℝ) + 1 := Nat.lt_floor_add_one q
        simpa using lt_of_lt_of_le h3 h2
      have hdist_lo : scaleVal s / 2 ≤ (G.dist u v).toReal := by
        have h1 : (2 : ℝ) ^ s.1 * G.minPosDist ≤ (G.dist u v).toReal :=
          (le_div_iff₀ hmin_pos).mp h2s_le
        have heq : scaleVal s / 2 = (2 : ℝ) ^ s.1 * G.minPosDist := by
          dsimp only [scaleVal]; rw [pow_succ]; ring
        rwa [heq]
      have hdist_hi_real : (G.dist u v).toReal ≤ scaleVal s :=
        le_of_lt ((div_lt_iff₀ hmin_pos).mp hq_lt)
      have hdist_hi : G.dist u v ≤ ENNReal.ofReal (scaleVal s) := by
        rw [← ENNReal.ofReal_toReal (WeightedDigraph.dist_ne_top_iff.mpr hreach)]
        exact ENNReal.ofReal_le_ofReal hdist_hi_real
      obtain ⟨P, hPuS, hPvS, z, hzP, htri⟩ := hhitS s u v hdist_hi
      have hP_pool : P ∈ poolS s := Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hPuS⟩
      have hP_wt : P.totalWeight ≤ ENNReal.ofReal (scaleVal s) := hwtS s u P hPuS
      let idx : ι := .inr ⟨s, ⟨P, hP_pool⟩⟩
      have hidx_u : idx ∈ assoc u := by
        apply Finset.mem_insert_of_mem
        refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩
        exact Finset.mem_image.mpr ⟨⟨P, hPuS⟩, Finset.mem_attach _ _, rfl⟩
      have hidx_v : idx ∈ assoc v := by
        apply Finset.mem_insert_of_mem
        refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩
        exact Finset.mem_image.mpr ⟨⟨P, hPvS⟩, Finset.mem_attach _ _, rfl⟩
      obtain ⟨u', hu', v', hv', happrox⟩ :=
        epsCoverBucket_approx (hscale_pos s) hε hP_wt hzP hdist_lo hdist_hi htri
      exact ⟨idx, hidx_u, hidx_v, u', hu', v', hv', happrox⟩

end PlanarPathCoverMain

end Papers.arxiv_2604_04186
