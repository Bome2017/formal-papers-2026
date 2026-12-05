module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Wu, Quan D. Bui, Kai Niu, Van Khu Vu,
   Shuche Wang, "Order-Optimal Systematic Permutation Codes for Correcting t Deletions",
   arXiv:2609.37578 (v1), https://arxiv.org/abs/2609.37578. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Unranking
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2609_37578.OuterChannel
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Outer Code Partition, Unranking, and Optimal Exponent

Formalizes the second half of the algebraic outer code construction (`subsec:pid-outer`) of
*Order-Optimal Systematic Permutation Codes for Correcting $t$ Deletions* (`arXiv:2609.37578v1`):
the projected outer output bound $A_{r,t}$ (`lem:outer-output-count`), canonical lexicographic
greedy coloring of the residual outer graph $\mathcal{G}_h(n,r,t)$, complete outer syndrome
$\Omega_{n,r,t}$, largest syndrome class $\mathcal{A}_{n,r,t}$ with ranking/unranking and
dictionary lookup (`thm:pid-outer-partition`), and the optimal outer exponent bound
(`prop:optimal-outer-exponent`).
Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2609_37578

/-! ### 4. Output Bound (`lem:outer-output-count`) and Outer Partition -/

/-- Constant upper bound $A_{r,t} = \sum_{d=0}^t \sum_{\delta=0}^d
\binom{r}{d-\delta} \binom{\delta+r}{r}$ on $|\mathcal{T}_{\le t}(z)|$ (`eq:Art`). -/
def outerOutputBound (r t : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (t + 1), ∑ δ ∈ Finset.range (d + 1),
    r.choose (d - δ) * (δ + r).choose r

private def delBins {α : Type*} [DecidableEq α] (f : α → OuterSym) (I : Finset α) :
    List α → Multiset ℕ
  | [] => 0
  | a :: l =>
    (if f a = none ∧ a ∈ I then {(l.filter fun x ↦ (f x).isSome).length} else 0) + delBins f I l

private lemma card_delBins {α : Type*} [DecidableEq α] (f : α → OuterSym) (I : Finset α) :
    ∀ l : List α, (delBins f I l).card =
      (l.filter fun x ↦ decide (f x = none ∧ x ∈ I)).length
  | [] => rfl
  | a :: l => by
    simp only [delBins, Multiset.card_add, List.filter_cons]
    by_cases h : f a = none ∧ a ∈ I
    · simp [h, card_delBins f I l, Nat.add_comm]
    · simp [h, card_delBins f I l]

private lemma le_of_mem_delBins {α : Type*} [DecidableEq α] (f : α → OuterSym) (I : Finset α) :
    ∀ (l : List α) {b : ℕ}, b ∈ delBins f I l → b ≤ (l.filter fun x ↦ (f x).isSome).length
  | [], _, h => absurd h (Multiset.notMem_zero _)
  | a :: l, b, h => by
    simp only [delBins, Multiset.mem_add] at h
    have hstep : (l.filter fun x ↦ (f x).isSome).length ≤
        ((a :: l).filter fun x ↦ (f x).isSome).length := by
      simp only [List.filter_cons]; split_ifs <;> simp
    rcases h with h1 | h2
    · split_ifs at h1
      · exact (Multiset.mem_singleton.mp h1).le.trans hstep
      · exact absurd h1 (Multiset.notMem_zero _)
    · exact (le_of_mem_delBins f I l h2).trans hstep

private lemma delBins_append_none {α : Type*} [DecidableEq α] (f : α → OuterSym) (I : Finset α)
    {u rest : List α} (hu : ∀ x ∈ u, f x = none) :
    delBins f I (u ++ rest) =
      Multiset.replicate (u.filter fun x ↦ decide (x ∈ I)).length
        (rest.filter fun x ↦ (f x).isSome).length + delBins f I rest := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have ha : f a = none := hu a (by simp)
    have hu' : ∀ x ∈ u, f x = none := fun x hx ↦ hu x (by simp [hx])
    have hfilt : ((u ++ rest).filter fun x ↦ (f x).isSome) =
        rest.filter fun x ↦ (f x).isSome := by
      rw [List.filter_append, List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [hu' x hx],
        List.nil_append]
    simp only [List.cons_append, delBins, ha, true_and, hfilt, ih hu', List.filter_cons,
      decide_eq_true_eq]
    by_cases haI : a ∈ I
    · simp only [haI, ↓reduceIte, List.length_cons, Multiset.replicate_succ,
        Multiset.singleton_add, Multiset.cons_add]
    · simp [haI]

private def splitNoneRun {α : Type*} (f : α → OuterSym) : List α → List α × List α
  | [] => ([], [])
  | a :: l => if f a = none then let p := splitNoneRun f l; (a :: p.1, p.2) else ([], a :: l)

private lemma splitNoneRun_spec {α : Type*} (f : α → OuterSym) : ∀ l : List α,
    let p := splitNoneRun f l
    p.1 ++ p.2 = l ∧ (∀ x ∈ p.1, f x = none) ∧ ∀ b r', p.2 = b :: r' → f b ≠ none
  | [] => ⟨rfl, fun _ h ↦ absurd h (List.not_mem_nil), fun _ _ h ↦ nomatch h⟩
  | a :: l => by
    dsimp only [splitNoneRun]; split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := splitNoneRun_spec f l
      exact ⟨by simp [h1], fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'; exacts [h, h2 x hx'], h3⟩
    · exact ⟨rfl, fun _ hx ↦ absurd hx (List.not_mem_nil), fun _ _ h' ↦ (List.cons.inj h').1 ▸ h⟩

private lemma filter_map_eq_of_delBins_eq {α : Type*} [DecidableEq α] (f : α → OuterSym)
    {I₁ I₂ : Finset α} : ∀ (n : ℕ) (l : List α), l.length ≤ n →
      (∀ x ∈ l, (f x).isSome → (x ∈ I₁ ↔ x ∈ I₂)) → delBins f I₁ l = delBins f I₂ l →
      (l.filter fun x ↦ decide (x ∉ I₁)).map f = (l.filter fun x ↦ decide (x ∉ I₂)).map f
  | 0, l, hl, _, _ => by
    rcases List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl) with rfl; rfl
  | n + 1, l, hl, hmk, hdb => by
    obtain ⟨hsplit, hu, hrest_ne⟩ := splitNoneRun_spec f l
    set u := (splitNoneRun f l).1; set rest := (splitNoneRun f l).2
    have hmap_u : ∀ I : Finset α, (u.filter fun x ↦ decide (x ∉ I)).map f =
        List.replicate (u.length - (u.filter fun x ↦ decide (x ∈ I)).length) none := fun I ↦ by
      have hlen : (u.filter fun x ↦ decide (x ∉ I)).length +
          (u.filter fun x ↦ decide (x ∈ I)).length = u.length := by
        have hsp := List.length_eq_countP_add_countP (l := u) (p := fun x ↦ decide (x ∈ I))
        rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at hsp
        have hnot : (u.filter fun x ↦ decide (x ∉ I)) =
            u.filter fun x ↦ decide (¬ decide (x ∈ I) = true) :=
          List.filter_congr fun x _ ↦ by simp
        rw [hnot]; omega
      exact List.eq_replicate_iff.mpr ⟨by rw [List.length_map]; omega, fun y hy ↦ by
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hu x (List.mem_of_mem_filter hx)⟩
    rw [← hsplit, delBins_append_none f I₁ hu, delBins_append_none f I₂ hu] at hdb
    rw [← hsplit, List.filter_append, List.filter_append, List.map_append, List.map_append,
      hmap_u I₁, hmap_u I₂]
    cases hrest : rest with
    | nil =>
      have hcnt := congrArg (Multiset.count 0) hdb
      simp [hrest, delBins] at hcnt; simp [hcnt]
    | cons b rest' =>
      have hfb : f b ≠ none := hrest_ne b rest' hrest
      have hb_some : (f b).isSome = true := Option.isSome_iff_ne_none.mpr hfb
      have hdb_b : ∀ I : Finset α, delBins f I (b :: rest') = delBins f I rest' := fun I ↦ by
        simp [delBins, hfb]
      set c := ((b :: rest').filter fun x ↦ (f x).isSome).length with hc_def
      have hnot_c : ∀ I : Finset α, c ∉ delBins f I rest' := fun I hc ↦ by
        have hle := le_of_mem_delBins f I rest' hc
        have : c = (rest'.filter fun x ↦ (f x).isSome).length + 1 := by simp [c, hb_some]
        omega
      rw [hrest, hdb_b I₁, hdb_b I₂] at hdb
      have hcnt : (u.filter fun x ↦ decide (x ∈ I₁)).length =
          (u.filter fun x ↦ decide (x ∈ I₂)).length := by
        have h := congrArg (Multiset.count c) hdb
        rw [← hc_def] at h
        simp only [Multiset.count_add, Multiset.count_replicate_self,
          Multiset.count_eq_zero.mpr (hnot_c I₁), Multiset.count_eq_zero.mpr (hnot_c I₂),
          add_zero] at h
        exact h
      rw [hcnt] at hdb
      have hdb' := add_left_cancel hdb
      have hlen' : rest'.length ≤ n := by
        have := congrArg List.length hsplit
        rw [hrest, List.length_append, List.length_cons] at this
        omega
      have hb_iff : (b ∈ I₁ ↔ b ∈ I₂) :=
        hmk b (hsplit ▸ List.mem_append_right u (by simp [hrest])) hb_some
      have hih := filter_map_eq_of_delBins_eq f n rest' hlen'
        (fun x hx hs ↦ hmk x (hsplit ▸ List.mem_append_right u (by simp [hrest, hx])) hs) hdb'
      by_cases hb : b ∈ I₁
      · rw [hcnt, List.filter_cons_of_neg (by simp [hb]),
          List.filter_cons_of_neg (by simp [hb_iff.mp hb]), hih]
      · rw [hcnt, List.filter_cons_of_pos (by simp [hb]),
          List.filter_cons_of_pos (by simp [mt hb_iff.mpr hb]), List.map_cons, List.map_cons, hih]

/-- **Output Bound** (`lem:outer-output-count`): every $z \in \{0, \dots, n\}^r$ satisfies
$|\mathcal{T}_{\le t}(z)| \le A_{r,t}$. -/
theorem card_projectedOuterSet_le {n r t : ℕ} (z : Fin r → Fin (n + 1)) :
    (projectedOuterSet n r t z).card ≤ outerOutputBound r t := by
  have hmrk_len : ((List.finRange (n + r)).filter fun p ↦ (gapWordFn z p).isSome).length = r := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (n + r)).filter _),
      show ((List.finRange (n + r)).filter fun p ↦ (gapWordFn z p).isSome).toFinset =
        Finset.univ.filter fun p ↦ (gapWordFn z p).isSome by ext p; simp,
      ← card_deletedMarkers_eq z Finset.univ,
      show deletedMarkers z Finset.univ = Finset.univ by
        ext j; simp [mem_deletedMarkers_iff], Finset.card_univ, Fintype.card_fin]
  let T (d : ℕ) (E : Finset (Fin r)) : Finset (Finset (Fin (n + r))) :=
    Finset.univ.filter fun I ↦ I.card = d ∧ deletedMarkers z I = E
  have hS_card : ∀ d δ : ℕ, ∀ E : Finset (Fin r), E.card = d - δ → δ ≤ d →
      ((T d E).image (delSIDList · (gapWordFn z))).card ≤ (δ + r).choose r := by
    intro d δ E hEc hδd
    have hsym : Fintype.card (Sym (Fin (r + 1)) δ) = (δ + r).choose r := by
      rw [Sym.card_sym_eq_choose, Fintype.card_fin, show r + 1 + δ - 1 = δ + r by omega,
        Nat.choose_symm_add]
    rw [← hsym, ← Finset.card_univ]
    let toSym (I : Finset (Fin (n + r))) : Sym (Fin (r + 1)) δ :=
      if h : (delBins (gapWordFn z) I (List.finRange (n + r))).card = δ then
        ⟨(delBins (gapWordFn z) I (List.finRange (n + r))).pmap Fin.mk fun b hb ↦ by
            have := le_of_mem_delBins (gapWordFn z) I (List.finRange (n + r)) hb; omega,
          by rw [Multiset.card_pmap, h]⟩
      else Sym.replicate δ 0
    have hcard_db : ∀ I ∈ T d E, (delBins (gapWordFn z) I (List.finRange (n + r))).card = δ := by
      intro I hI; rcases Finset.mem_filter.mp hI with ⟨_, hId, hIE⟩
      rw [card_delBins, ← List.toFinset_card_of_nodup ((List.nodup_finRange (n + r)).filter _),
        show ((List.finRange (n + r)).filter fun p ↦
          decide (gapWordFn z p = none ∧ p ∈ I)).toFinset =
          I.filter fun p ↦ gapWordFn z p = none by ext p; simp [and_comm],
        card_deletedData_eq, hId, hIE, hEc, Nat.sub_sub_self hδd]
    have hsame : ∀ I₁ ∈ T d E, ∀ I₂ ∈ T d E, toSym I₁ = toSym I₂ →
        delSIDList I₁ (gapWordFn z) = delSIDList I₂ (gapWordFn z) := by
      intro I₁ h1 I₂ h2 heq
      simp only [toSym, hcard_db I₁ h1, hcard_db I₂ h2, ↓reduceDIte] at heq
      have hdb : delBins (gapWordFn z) I₁ (List.finRange (n + r)) =
          delBins (gapWordFn z) I₂ (List.finRange (n + r)) := by
        have hm := congrArg (fun x : Sym (Fin (r + 1)) δ ↦ x.1.map Fin.val) heq
        simpa [Multiset.map_pmap, Multiset.pmap_eq_map] using hm
      rw [delSIDList_eq_filter, delSIDList_eq_filter]
      refine filter_map_eq_of_delBins_eq (gapWordFn z) (n + r) (List.finRange (n + r)) (by simp)
        (fun p _ hs ↦ ?_) hdb
      cases hg : gapWordFn z p with
      | none => simp [hg] at hs
      | some m =>
        have hm := gapWordFn_some_lt z hg; have hp := (gapWordFn_eq_some_iff z p ⟨m, hm⟩).mp hg
        rw [hp, ← mem_deletedMarkers_iff, ← mem_deletedMarkers_iff,
          (Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]
    classical
    refine Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Sym (Fin (r + 1)) δ)))
      (fun s ↦ if h : ∃ I ∈ T d E, delSIDList I (gapWordFn z) = s then toSym h.choose
        else Sym.replicate δ 0) (fun _ _ ↦ Finset.mem_univ _) fun s₁ h₁ s₂ h₂ heq ↦ ?_
    have e₁ := Finset.mem_image.mp h₁; have e₂ := Finset.mem_image.mp h₂
    simp only [e₁, e₂, ↓reduceDIte] at heq
    exact e₁.choose_spec.2.symm.trans ((hsame _ e₁.choose_spec.1 _ e₂.choose_spec.1 heq).trans
      e₂.choose_spec.2)
  have hcover : projectedOuterSet n r t z ⊆
      (Finset.range (t + 1)).biUnion fun d ↦ (Finset.range (d + 1)).biUnion fun δ ↦
        (Finset.powersetCard (d - δ) (Finset.univ : Finset (Fin r))).biUnion fun E ↦
          ((T d E).image (delSIDList · (gapWordFn z))).image (maskAndRelabel δ E) := by
    intro w hw; rcases mem_projectedOuterSet_iff.mp hw with ⟨I, hI, rfl⟩
    set d := I.card; set E := deletedMarkers z I
    have hEd : E.card ≤ d := by rw [card_deletedMarkers_eq]; exact Finset.card_filter_le _ _
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨d - E.card, Finset.mem_range.mpr (by omega),
        Finset.mem_biUnion.mpr ⟨E, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ E, by omega⟩,
          Finset.mem_image.mpr ⟨delSIDList I (gapWordFn z),
            Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, rfl⟩,
            rfl⟩⟩⟩⟩
  refine ((Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le)))).trans ?_
  exact Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun δ hδ ↦
    (Finset.sum_le_sum fun E hE ↦ Finset.card_image_le.trans
      (hS_card d δ E (Finset.mem_powersetCard.mp hE).2
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hδ)))).trans_eq
      (by rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul])

/-- Residual outer graph $\mathcal{G}_h(n, r, t)$ on $\mathcal{Z}_h(n, r, t)$. -/
def outerResidualGraph (n r t : ℕ) (h : Fin t → ℕ) :
    SimpleGraph { z : Fin r → Fin (n + 1) // z ∈ momentClass n r t h } where
  Adj u v := u ≠ v ∧ ¬ Disjoint (projectedOuterSet n r t u.1) (projectedOuterSet n r t v.1)
  symm := ⟨fun _ _ hab ↦ ⟨hab.1.symm, fun hd ↦ hab.2 hd.symm⟩⟩
  loopless := ⟨fun _ ha ↦ ha.1 rfl⟩

/-- Decidability of adjacency in `outerResidualGraph`. -/
instance instDecidableRelOuterResidual (n r t : ℕ) (h : Fin t → ℕ) :
    DecidableRel (outerResidualGraph n r t h).Adj := fun _ _ ↦ by
  unfold outerResidualGraph; infer_instance

/-- Residual color-palette size $B_{r,t} = A_{r,t}(P_{r,t} - 1) + 1$. -/
def outerColorCount (r t : ℕ) : ℕ := outerOutputBound r t * (outerParentBound r t - 1) + 1

/-- Definitional unfolding lemma for `outerColorCount`. -/
lemma outerColorCount_def (r t : ℕ) :
    outerColorCount r t = outerOutputBound r t * (outerParentBound r t - 1) + 1 := rfl

/-- The residual color palette is nonempty. -/
lemma outerColorCount_pos (r t : ℕ) : 0 < outerColorCount r t := Nat.succ_pos _

/-- Maximum degree bound (`eq:outer-degree`): for $r \ge 2t$, every vertex in
$\mathcal{G}_h(n, r, t)$ has degree at most $A_{r,t}(P_{r,t} - 1)$. -/
theorem outerResidualGraph_degree_le {n r t : ℕ} (hr : 2 * t ≤ r) (h : Fin t → ℕ)
    (u : { z : Fin r → Fin (n + 1) // z ∈ momentClass n r t h }) :
    (outerResidualGraph n r t h).degree u ≤ outerOutputBound r t * (outerParentBound r t - 1) := by
  have hsub : ((outerResidualGraph n r t h).neighborFinset u).map
      ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      (projectedOuterSet n r t u.1).biUnion fun w ↦
        ((momentClass n r t h).filter fun z ↦ w ∈ projectedOuterSet n r t z).erase u.1 := by
    intro _ hz; rcases Finset.mem_map.mp hz with ⟨v, hv, rfl⟩
    have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
    rcases Finset.not_disjoint_iff.mp hadj.2 with ⟨w, hwu, hwv⟩
    exact Finset.mem_biUnion.mpr ⟨w, hwu, Finset.mem_erase.mpr
      ⟨fun heq ↦ hadj.1 (Subtype.ext heq.symm), Finset.mem_filter.mpr ⟨v.2, hwv⟩⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  refine ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
    ((Finset.sum_le_sum (g := fun _ ↦ outerParentBound r t - 1) fun w hw ↦ ?_).trans ?_)
  · rcases mem_projectedOuterSet_iff.mp hw with ⟨I, hI, rfl⟩
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨u.2, hw⟩)]
    exact Nat.sub_le_sub_right
      (card_momentClass_parents_le hr hI h _ (length_projectedOuterWord u.1 I)) 1
  · rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_projectedOuterSet_le u.1)

/-- Canonical greedy coloring prefix builder on `Fin m` with palette `Fin B`. -/
def greedyColorPrefix {m B : ℕ} (adj : Fin m → Fin m → Bool) (hB : 0 < B) :
    (k : ℕ) → k ≤ m → Fin k → Fin B
  | 0, _, i => i.elim0
  | k + 1, hk, i =>
    let prev := greedyColorPrefix adj hB k (by omega)
    if hi : i.val < k then prev ⟨i.val, hi⟩
    else
      let used := (Finset.univ.filter fun j : Fin k ↦
        adj ⟨j.val, by omega⟩ ⟨k, hk⟩ = true).image prev
      let avail : Finset (Fin B) := Finset.univ.filter (· ∉ used)
      if hne : avail.Nonempty then avail.min' hne else ⟨0, hB⟩

private lemma greedyColorPrefix_prefix {m B : ℕ} (adj : Fin m → Fin m → Bool) (hB : 0 < B)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ m) (i : Fin k₁) :
    greedyColorPrefix adj hB k₂ hk₂ ⟨i.val, by omega⟩ =
      greedyColorPrefix adj hB k₁ (by omega) i := by
  induction k₂ with
  | zero => rcases Nat.eq_zero_of_le_zero hk₁ with rfl; exact i.elim0
  | succ k₂ ih =>
    rcases Nat.le_succ_iff.mp hk₁ with hle | rfl
    · simp only [greedyColorPrefix, show i.val < k₂ by omega, ↓reduceDIte]; exact ih hle (by omega)
    · rfl

private lemma greedyColorPrefix_proper {m B : ℕ} (adj : Fin m → Fin m → Bool) (hB : 0 < B)
    (hsym : ∀ a b : Fin m, adj a b = adj b a)
    (hdeg : ∀ a : Fin m, (Finset.univ.filter fun b : Fin m ↦ adj b a = true).card < B)
    {a b : Fin m} (hab : adj a b = true) (hne : a ≠ b) :
    greedyColorPrefix adj hB m le_rfl a ≠ greedyColorPrefix adj hB m le_rfl b := by
  suffices hlt : ∀ x y : Fin m, x < y → adj x y = true →
      greedyColorPrefix adj hB m le_rfl x ≠ greedyColorPrefix adj hB m le_rfl y by
    rcases lt_trichotomy a b with h | h | h
    · exact hlt a b h hab
    · exact absurd h hne
    · exact (hlt b a h (hsym a b ▸ hab)).symm
  intro x y hxy hxy_adj
  rw [greedyColorPrefix_prefix adj hB (show y.val ≤ m by omega) le_rfl ⟨x.val, hxy⟩,
    greedyColorPrefix_prefix adj hB y.isLt le_rfl ⟨y.val, Nat.lt_succ_self _⟩]
  dsimp only [greedyColorPrefix]; simp only [lt_irrefl, ↓reduceDIte]
  set prev := greedyColorPrefix adj hB y.val (by omega)
  set used := (Finset.univ.filter fun j : Fin y.val ↦ adj ⟨j.val, by omega⟩ y = true).image prev
  set avail : Finset (Fin B) := Finset.univ.filter (· ∉ used)
  have hused_lt : used.card < B := Finset.card_image_le.trans_lt ((Finset.card_le_card_of_injOn
    (fun j : Fin y.val ↦ (⟨j.val, by omega⟩ : Fin m))
    (fun _ hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))).trans_lt (hdeg y))
  have havail : avail.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hle := Finset.card_le_card (s := (Finset.univ : Finset (Fin B))) (t := used) fun c _ ↦ by
      by_contra hn
      exact Finset.notMem_empty c (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ c, hn⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hle; omega
  simp only [havail, ↓reduceDIte]
  exact fun heq ↦ (Finset.mem_filter.mp (avail.min'_mem havail)).2
    (heq ▸ Finset.mem_image.mpr ⟨⟨x.val, hxy⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy_adj⟩, rfl⟩)

/-- Canonical lexicographic greedy coloring $\chi_h$ of $\mathcal{G}_h(n, r, t)$. -/
noncomputable def outerGreedyColor (n r t : ℕ) (h : Fin t → ℕ)
    (u : { z : Fin r → Fin (n + 1) // z ∈ momentClass n r t h }) : Fin (outerColorCount r t) :=
  let L := (momentClass n r t h).map toLex.toEmbedding
  let emb := L.orderEmbOfFin rfl
  let adj : Fin L.card → Fin L.card → Bool := fun i j ↦
    decide (ofLex (emb i) ≠ ofLex (emb j) ∧
      ¬ Disjoint (projectedOuterSet n r t (ofLex (emb i)))
        (projectedOuterSet n r t (ofLex (emb j))))
  greedyColorPrefix adj (outerColorCount_pos r t) L.card le_rfl
    ((L.orderIsoOfFin rfl).symm ⟨toLex u.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩)

/-- Properness of the canonical lexicographic greedy coloring $\chi_h$ for $r \ge 2t$. -/
theorem outerGreedyColor_proper {n r t : ℕ} (hr : 2 * t ≤ r) (h : Fin t → ℕ)
    {u v : { z : Fin r → Fin (n + 1) // z ∈ momentClass n r t h }}
    (hadj : (outerResidualGraph n r t h).Adj u v) :
    outerGreedyColor n r t h u ≠ outerGreedyColor n r t h v := by
  dsimp only [outerGreedyColor]
  set L := (momentClass n r t h).map toLex.toEmbedding; set emb := L.orderEmbOfFin rfl
  have hmemM : ∀ i : Fin L.card, ofLex (emb i) ∈ momentClass n r t h := fun i ↦ by
    rcases Finset.mem_map.mp (Finset.orderEmbOfFin_mem L rfl i) with ⟨z, hz, hzeq⟩
    exact (show ofLex (emb i) = z by rw [← hzeq]; rfl) ▸ hz
  have hiu : ofLex (emb ((L.orderIsoOfFin rfl).symm
      ⟨toLex u.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩)) = u.1 :=
    congrArg (ofLex ∘ Subtype.val) ((L.orderIsoOfFin rfl).apply_symm_apply _)
  have hiv : ofLex (emb ((L.orderIsoOfFin rfl).symm
      ⟨toLex v.1, Finset.mem_map.mpr ⟨v.1, v.2, rfl⟩⟩)) = v.1 :=
    congrArg (ofLex ∘ Subtype.val) ((L.orderIsoOfFin rfl).apply_symm_apply _)
  refine greedyColorPrefix_proper _ (outerColorCount_pos r t)
    (fun _ _ ↦ by simp only [decide_eq_decide]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun d ↦ h2 d.symm⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1.symm, fun d ↦ h2 d.symm⟩⟩)
    (fun a ↦ by
      let ua : { z // z ∈ momentClass n r t h } := ⟨ofLex (emb a), hmemM a⟩
      refine lt_of_le_of_lt (le_trans ?_ (outerResidualGraph_degree_le hr h ua))
        (Nat.lt_succ_self _)
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card_of_injOn (fun b ↦ ⟨ofLex (emb b), hmemM b⟩)
        (fun _ hb ↦ (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ⟨fun heq ↦ (of_decide_eq_true (Finset.mem_filter.mp hb).2).1
            (congrArg Subtype.val heq).symm,
           fun hd ↦ (of_decide_eq_true (Finset.mem_filter.mp hb).2).2 hd.symm⟩)
        (fun _ _ _ _ heq ↦ emb.injective (ofLex.injective (Subtype.mk.inj heq))))
    (decide_eq_true ⟨by rw [hiu, hiv]; exact fun heq ↦ hadj.1 (Subtype.ext heq),
      by rw [hiu, hiv]; exact hadj.2⟩)
    (fun heq ↦ hadj.1 (Subtype.ext (by
      have := congrArg (fun i ↦ ofLex (emb i)) heq; rwa [hiu, hiv] at this)))

/-- Complete algebraic outer syndrome $\Omega_{n,r,t}(z)$ (`eq:outer-index`). -/
noncomputable def outerSyndrome (n r t : ℕ) (z : Fin r → Fin (n + 1)) :
    (Fin t → ℕ) × Fin (outerColorCount r t) :=
  (momentVec t z, outerGreedyColor n r t (momentVec t z) ⟨z, mem_momentClass_iff.mpr rfl⟩)

/-- Definitional unfolding lemma for `outerSyndrome`. -/
lemma outerSyndrome_def (n r t : ℕ) (z : Fin r → Fin (n + 1)) :
    outerSyndrome n r t z =
      (momentVec t z, outerGreedyColor n r t (momentVec t z) ⟨z, mem_momentClass_iff.mpr rfl⟩) :=
  rfl

/-- **Outer Syndrome Disjointness** (`thm:pid-outer-partition`, Part 1): for $r \ge 2t$, distinct
vectors with equal $\Omega_{n,r,t}$ have disjoint projected outer balls. -/
theorem outerSyndrome_fiber_disjoint {n r t : ℕ} (hr : 2 * t ≤ r) {z z' : Fin r → Fin (n + 1)}
    (hne : z ≠ z') (hs : outerSyndrome n r t z = outerSyndrome n r t z') :
    Disjoint (projectedOuterSet n r t z) (projectedOuterSet n r t z') := by
  have hm : momentVec t z = momentVec t z' := congrArg Prod.fst hs
  set h := momentVec t z
  have hz : z ∈ momentClass n r t h := mem_momentClass_iff.mpr rfl
  have hz' : z' ∈ momentClass n r t h := mem_momentClass_iff.mpr hm.symm
  have hc : outerGreedyColor n r t h ⟨z, hz⟩ = outerGreedyColor n r t h ⟨z', hz'⟩ := by
    have hcast : ∀ (h₁ h₂ : Fin t → ℕ) (_ : h₁ = h₂) (a : Fin r → Fin (n + 1))
        (ha₁ : a ∈ momentClass n r t h₁) (ha₂ : a ∈ momentClass n r t h₂),
        outerGreedyColor n r t h₁ ⟨a, ha₁⟩ = outerGreedyColor n r t h₂ ⟨a, ha₂⟩ := by
      rintro _ _ rfl _ _ _; rfl
    exact (congrArg Prod.snd hs).trans
      (hcast (momentVec t z') h hm.symm z' (mem_momentClass_iff.mpr rfl) hz')
  by_contra hnd
  exact outerGreedyColor_proper hr h (u := ⟨z, hz⟩) (v := ⟨z', hz'⟩)
    ⟨fun heq ↦ hne (congrArg Subtype.val heq), hnd⟩ hc

/-- Power sum $S_\ell(r) = \sum_{j=1}^r j^\ell$. -/
def momentPowerSum (r ℓ : ℕ) : ℕ := ∑ j ∈ Finset.range r, (j + 1) ^ ℓ

/-- Moment range constant $Q_{r,t} = \prod_{\ell=0}^{t-1} (S_\ell(r) + 1)$. -/
def outerMomentConst (r t : ℕ) : ℕ := ∏ ℓ ∈ Finset.range t, (momentPowerSum r ℓ + 1)

/-- Definitional unfolding lemma for `outerMomentConst`. -/
lemma outerMomentConst_def (r t : ℕ) :
    outerMomentConst r t = ∏ ℓ ∈ Finset.range t, (momentPowerSum r ℓ + 1) := rfl

/-- The moment range constant $Q_{r,t}$ is positive. -/
lemma outerMomentConst_pos (r t : ℕ) : 0 < outerMomentConst r t :=
  Finset.prod_pos fun _ _ ↦ Nat.succ_pos _

/-- **Outer Syndrome Image Bound** (`thm:pid-outer-partition`, Part 2):
$|\mathrm{im}\,\Omega_{n,r,t}| \le B_{r,t} Q_{r,t} (n + 1)^t$. -/
theorem card_image_outerSyndrome_le (n r t : ℕ) :
    ((Finset.univ : Finset (Fin r → Fin (n + 1))).image (outerSyndrome n r t)).card ≤
      outerColorCount r t * outerMomentConst r t * (n + 1) ^ t := by
  have hmom_sub : (Finset.univ : Finset (Fin r → Fin (n + 1))).image (momentVec t) ⊆
      Fintype.piFinset fun ℓ : Fin t ↦ Finset.range (n * momentPowerSum r ℓ.val + 1) := by
    intro _ hh; rcases Finset.mem_image.mp hh with ⟨z, _, rfl⟩
    refine Fintype.mem_piFinset.mpr fun ℓ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    calc momentCoord ℓ.val z ≤ ∑ j : Fin r, (j.val + 1) ^ ℓ.val * n := by
          rw [momentCoord_def]
          exact Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp (z j).isLt)
      _ = n * momentPowerSum r ℓ.val := by
          rw [← Finset.sum_mul, mul_comm, momentPowerSum,
            Fin.sum_univ_eq_sum_range (fun j ↦ (j + 1) ^ ℓ.val) r]
  have hmom_card : ((Finset.univ : Finset (Fin r → Fin (n + 1))).image (momentVec t)).card ≤
      outerMomentConst r t * (n + 1) ^ t := by
    calc ((Finset.univ : Finset (Fin r → Fin (n + 1))).image (momentVec t)).card
        ≤ ∏ ℓ ∈ Finset.range t, (n * momentPowerSum r ℓ + 1) := by
          refine (Finset.card_le_card hmom_sub).trans_eq ?_
          rw [Fintype.card_piFinset]; simp only [Finset.card_range]
          exact Fin.prod_univ_eq_prod_range (fun ℓ ↦ n * momentPowerSum r ℓ + 1) t
      _ ≤ ∏ ℓ ∈ Finset.range t, ((momentPowerSum r ℓ + 1) * (n + 1)) :=
          Finset.prod_le_prod fun _ _ ↦ by nlinarith
      _ = outerMomentConst r t * (n + 1) ^ t := by
          rw [Finset.prod_mul_distrib, outerMomentConst, Finset.prod_const, Finset.card_range]
  have hsub : (Finset.univ : Finset (Fin r → Fin (n + 1))).image (outerSyndrome n r t) ⊆
      ((Finset.univ : Finset (Fin r → Fin (n + 1))).image (momentVec t)) ×ˢ
        (Finset.univ : Finset (Fin (outerColorCount r t))) := fun _ hs ↦ by
    rcases Finset.mem_image.mp hs with ⟨z, _, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ z), Finset.mem_univ _⟩
  have h1 := Finset.card_le_card hsub; simp only [Finset.card_product, Finset.card_univ,
    Fintype.card_fin] at h1
  nlinarith [Nat.mul_le_mul_right (outerColorCount r t) hmom_card]

/-- Lexicographic embedding of outer syndromes for canonical largest-class selection. -/
def syndromeToLex {r t : ℕ} :
    ((Fin t → ℕ) × Fin (outerColorCount r t)) ↪
      Lex (Lex (Fin t → ℕ) × Fin (outerColorCount r t)) :=
  ⟨fun s ↦ toLex (toLex s.1, s.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    have h' := toLex.injective h
    exact Prod.ext (toLex.injective (congrArg Prod.fst h')) (congrArg Prod.snd h')⟩

/-- Canonical lexicographically first largest syndrome value of $\Omega_{n,r,t}$. -/
noncomputable def bestOuterSyndrome (n r t : ℕ) : (Fin t → ℕ) × Fin (outerColorCount r t) :=
  let img := (Finset.univ : Finset (Fin r → Fin (n + 1))).image (outerSyndrome n r t)
  let fiberSize (s : (Fin t → ℕ) × Fin (outerColorCount r t)) : ℕ :=
    (Finset.univ.filter fun z : Fin r → Fin (n + 1) ↦ outerSyndrome n r t z = s).card
  let bestLexSet := (img.filter fun s ↦ fiberSize s = img.sup fiberSize).map syndromeToLex
  have hne : bestLexSet.Nonempty := by
    obtain ⟨s, hs, hsm⟩ := Finset.exists_mem_eq_sup img
      ⟨outerSyndrome n r t (fun _ ↦ 0), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ fiberSize
    exact ⟨syndromeToLex s, Finset.mem_map.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hsm.symm⟩, rfl⟩⟩
  let b := ofLex (bestLexSet.min' hne); (ofLex b.1, b.2)

/-- Canonical lexicographically first largest syndrome class $\mathcal{A}_{n,r,t}$. -/
noncomputable def outerCodeClass (n r t : ℕ) : Finset (Fin r → Fin (n + 1)) :=
  Finset.univ.filter fun z ↦ outerSyndrome n r t z = bestOuterSyndrome n r t

/-- Definitional unfolding lemma for `outerCodeClass`. -/
lemma outerCodeClass_def (n r t : ℕ) :
    outerCodeClass n r t =
      Finset.univ.filter fun z ↦ outerSyndrome n r t z = bestOuterSyndrome n r t := rfl

/-- Membership characterization for `outerCodeClass`. -/
@[simp] lemma mem_outerCodeClass_iff {n r t : ℕ} {z : Fin r → Fin (n + 1)} :
    z ∈ outerCodeClass n r t ↔ outerSyndrome n r t z = bestOuterSyndrome n r t := by
  simp [outerCodeClass]

/-- Distinct vectors in $\mathcal{A}_{n,r,t}$ have disjoint projected outer balls ($r \ge 2t$). -/
theorem outerCodeClass_disjoint {n r t : ℕ} (hr : 2 * t ≤ r) :
    (outerCodeClass n r t : Set (Fin r → Fin (n + 1))).Pairwise fun z z' ↦
      Disjoint (projectedOuterSet n r t z) (projectedOuterSet n r t z') := fun _ hz _ hz' hne ↦
  outerSyndrome_fiber_disjoint hr hne
    ((Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm)

/-- Multiplicative pigeonhole size bound for $\mathcal{A}_{n,r,t}$. -/
theorem card_outerCodeClass_mul_ge (n r t : ℕ) :
    (n + 1) ^ r ≤
      outerColorCount r t * outerMomentConst r t * (n + 1) ^ t * (outerCodeClass n r t).card := by
  let img := (Finset.univ : Finset (Fin r → Fin (n + 1))).image (outerSyndrome n r t)
  let fiber (s : (Fin t → ℕ) × Fin (outerColorCount r t)) : Finset (Fin r → Fin (n + 1)) :=
    Finset.univ.filter fun z ↦ outerSyndrome n r t z = s
  have hbest : (outerCodeClass n r t).card = img.sup fun s'' ↦ (fiber s'').card := by
    change (fiber (bestOuterSyndrome n r t)).card = _; unfold bestOuterSyndrome
    set bestSet := (img.filter fun s' ↦ (fiber s').card = img.sup fun s'' ↦ (fiber s'').card).map
      syndromeToLex
    have hne : bestSet.Nonempty := by
      obtain ⟨s₀, hs₀, hsm⟩ := Finset.exists_mem_eq_sup img
        ⟨outerSyndrome n r t (fun _ ↦ 0), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        (fun s'' ↦ (fiber s'').card)
      exact ⟨syndromeToLex s₀, Finset.mem_map.mpr ⟨s₀, Finset.mem_filter.mpr ⟨hs₀, hsm.symm⟩, rfl⟩⟩
    rcases Finset.mem_map.mp (bestSet.min'_mem hne) with ⟨s₁, hs₁, hs₁eq⟩
    exact (show (ofLex (ofLex (bestSet.min' hne)).1, (ofLex (bestSet.min' hne)).2) = s₁ by
      rw [← hs₁eq]; rfl) ▸ (Finset.mem_filter.mp hs₁).2
  have hsum : ∑ s ∈ img, (fiber s).card = (n + 1) ^ r := by
    rw [← Finset.card_biUnion fun s₁ _ s₂ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2),
      show img.biUnion fiber = Finset.univ by
        ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, fiber, Finset.mem_filter,
          true_and]
        exact ⟨outerSyndrome n r t z, Finset.mem_image_of_mem _ (Finset.mem_univ z), rfl⟩,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  calc (n + 1) ^ r = ∑ s ∈ img, (fiber s).card := hsum.symm
    _ ≤ img.card * (outerCodeClass n r t).card := by
        rw [← smul_eq_mul, ← Finset.sum_const, hbest]
        exact Finset.sum_le_sum fun s hs ↦ Finset.le_sup (f := fun s'' ↦ (fiber s'').card) hs
    _ ≤ outerColorCount r t * outerMomentConst r t * (n + 1) ^ t * (outerCodeClass n r t).card :=
        Nat.mul_le_mul_right _ (card_image_outerSyndrome_le n r t)

/-- Natural-number size lower bound (`thm:pid-outer-partition`): for $t \le r$,
$(n + 1)^{r - t} \le B_{r,t} Q_{r,t} |\mathcal{A}_{n,r,t}|$. -/
theorem card_outerCodeClass_ge_nat {n r t : ℕ} (ht : t ≤ r) :
    (n + 1) ^ (r - t) ≤
      outerColorCount r t * outerMomentConst r t * (outerCodeClass n r t).card := by
  have h := card_outerCodeClass_mul_ge n r t
  rw [show (n + 1) ^ r = (n + 1) ^ (r - t) * (n + 1) ^ t by rw [← pow_add, Nat.sub_add_cancel ht],
    show outerColorCount r t * outerMomentConst r t * (n + 1) ^ t * (outerCodeClass n r t).card =
      (outerColorCount r t * outerMomentConst r t * (outerCodeClass n r t).card) * (n + 1) ^ t
      by ring] at h
  exact Nat.le_of_mul_le_mul_right h (pow_pos (Nat.succ_pos n) t)

/-- Real size lower bound (`eq:outer-syndrome class-size`): for $t \le r$,
$|\mathcal{A}_{n,r,t}| \ge (n + 1)^{r - t} / (B_{r,t} Q_{r,t})$. -/
theorem card_outerCodeClass_ge {n r t : ℕ} (ht : t ≤ r) :
    ((n + 1 : ℝ) ^ (r - t)) / ((outerColorCount r t * outerMomentConst r t : ℕ) : ℝ) ≤
      ((outerCodeClass n r t).card : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos (outerColorCount_pos r t)
    (outerMomentConst_pos r t)))]
  have hcast : (((n + 1) ^ (r - t) : ℕ) : ℝ) ≤
      ((outerColorCount r t * outerMomentConst r t * (outerCodeClass n r t).card : ℕ) : ℝ) :=
    Nat.cast_le.mpr (card_outerCodeClass_ge_nat ht)
  push_cast at hcast ⊢; linarith

/-! ### 5. Lexicographic Ranking, Unranking, and Outer Dictionary Lookup -/

/-- 0-based lexicographic rank of `z` within `A` via `Finset.rankElem`. -/
noncomputable def rankOuterVec {n r : ℕ} (A : Finset (Fin r → Fin (n + 1)))
    (z : Fin r → Fin (n + 1)) : ℕ := (A.map toLex.toEmbedding).rankElem (toLex z) - 1

/-- 0-based lexicographic unranking within `A` via `Finset.unrankElem`. -/
noncomputable def unrankOuterVec {n r : ℕ} (A : Finset (Fin r → Fin (n + 1))) (q : ℕ)
    (hq : q < A.card) : Fin r → Fin (n + 1) :=
  ofLex ((A.map toLex.toEmbedding).unrankElem (q + 1) (Nat.succ_pos q)
    (by rw [Finset.card_map]; omega))

/-- Every member of `A` has rank strictly less than `A.card`. -/
theorem rankOuterVec_lt {n r : ℕ} {A : Finset (Fin r → Fin (n + 1))} {z : Fin r → Fin (n + 1)}
    (hz : z ∈ A) : rankOuterVec A z < A.card := by
  have hmem : toLex z ∈ A.map toLex.toEmbedding := Finset.mem_map.mpr ⟨z, hz, rfl⟩
  have hle := Finset.rankElem_le_card hmem
  have hpos := Finset.one_le_rankElem (A.map toLex.toEmbedding) (toLex z)
  rw [Finset.card_map] at hle; rw [rankOuterVec]; omega

/-- Every unranked vector belongs to `A`. -/
@[simp] theorem unrankOuterVec_mem {n r : ℕ} (A : Finset (Fin r → Fin (n + 1))) (q : ℕ)
    (hq : q < A.card) : unrankOuterVec A q hq ∈ A := by
  rcases Finset.mem_map.mp (Finset.unrankElem_mem (A.map toLex.toEmbedding) (q + 1)
    (Nat.succ_pos q) (by rw [Finset.card_map]; omega)) with ⟨z, hz, hzeq⟩
  exact (show unrankOuterVec A q hq = z by rw [unrankOuterVec, ← hzeq]; rfl) ▸ hz

/-- Left-inverse identity: `rankOuterVec A (unrankOuterVec A q hq) = q`. -/
@[simp] theorem rankOuterVec_unrankOuterVec {n r : ℕ} (A : Finset (Fin r → Fin (n + 1))) (q : ℕ)
    (hq : q < A.card) : rankOuterVec A (unrankOuterVec A q hq) = q := by
  change (A.map toLex.toEmbedding).rankElem ((A.map toLex.toEmbedding).unrankElem (q + 1)
    (Nat.succ_pos q) (by rw [Finset.card_map]; omega)) - 1 = q
  rw [Finset.rankElem_unrankElem]; exact Nat.add_sub_cancel q 1

/-- Right-inverse identity: `unrankOuterVec A (rankOuterVec A z) ... = z` for `z ∈ A`. -/
@[simp] theorem unrankOuterVec_rankOuterVec {n r : ℕ} {A : Finset (Fin r → Fin (n + 1))}
    {z : Fin r → Fin (n + 1)} (hz : z ∈ A) :
    unrankOuterVec A (rankOuterVec A z) (rankOuterVec_lt hz) = z := by
  have hmem : toLex z ∈ A.map toLex.toEmbedding := Finset.mem_map.mpr ⟨z, hz, rfl⟩
  have hpos := Finset.one_le_rankElem (A.map toLex.toEmbedding) (toLex z)
  have hadd : rankOuterVec A z + 1 = (A.map toLex.toEmbedding).rankElem (toLex z) := by
    rw [rankOuterVec]; omega
  unfold unrankOuterVec
  rw [show (A.map toLex.toEmbedding).unrankElem (rankOuterVec A z + 1) (Nat.succ_pos _)
      (by rw [Finset.card_map]; have := rankOuterVec_lt hz; omega) =
      (A.map toLex.toEmbedding).unrankElem ((A.map toLex.toEmbedding).rankElem (toLex z))
        (Finset.one_le_rankElem _ _) (Finset.rankElem_le_card hmem) by congr 1,
    Finset.unrankElem_rankElem hmem]; rfl

/-- Injectivity of `rankOuterVec` on members of `A`. -/
theorem rankOuterVec_injOn {n r : ℕ} {A : Finset (Fin r → Fin (n + 1))}
    {z₁ z₂ : Fin r → Fin (n + 1)} (hz₁ : z₁ ∈ A) (hz₂ : z₂ ∈ A)
    (heq : rankOuterVec A z₁ = rankOuterVec A z₂) : z₁ = z₂ := by
  rw [← unrankOuterVec_rankOuterVec hz₁, ← unrankOuterVec_rankOuterVec hz₂]; congr 1

/-- Injectivity of `unrankOuterVec` on valid 0-based indices. -/
theorem unrankOuterVec_inj {n r : ℕ} {A : Finset (Fin r → Fin (n + 1))} {q₁ q₂ : ℕ}
    (hq₁ : q₁ < A.card) (hq₂ : q₂ < A.card)
    (heq : unrankOuterVec A q₁ hq₁ = unrankOuterVec A q₂ hq₂) : q₁ = q₂ := by
  have h := congrArg (rankOuterVec A) heq
  rwa [rankOuterVec_unrankOuterVec, rankOuterVec_unrankOuterVec] at h

/-- Outer dictionary lookup retrieving the unique `z ∈ A` with `w ∈ projectedOuterSet n r t z`. -/
noncomputable def outerDictLookup {n r : ℕ} (t : ℕ) (A : Finset (Fin r → Fin (n + 1)))
    (w : List OuterSym) : Option (Fin r → Fin (n + 1)) :=
  let cands := (A.filter fun z ↦ w ∈ projectedOuterSet n r t z).map toLex.toEmbedding
  if h : cands.Nonempty then some (ofLex (cands.min' h)) else none

/-- Unique outer dictionary recovery on any pairwise-disjoint outer code `A`. -/
theorem outerDictLookup_eq_some {n r t : ℕ} {A : Finset (Fin r → Fin (n + 1))}
    (hA : (A : Set (Fin r → Fin (n + 1))).Pairwise fun z z' ↦
      Disjoint (projectedOuterSet n r t z) (projectedOuterSet n r t z'))
    {z : Fin r → Fin (n + 1)} (hz : z ∈ A) {w : List OuterSym}
    (hw : w ∈ projectedOuterSet n r t z) : outerDictLookup t A w = some z := by
  have hfilt : A.filter (fun z' ↦ w ∈ projectedOuterSet n r t z') = {z} := by
    ext z'; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hz'A, hzw'⟩ ↦ by
      by_contra hne; exact Finset.disjoint_left.mp (hA hz'A hz hne) hzw' hw,
      fun h ↦ h ▸ ⟨hz, hw⟩⟩
  simp only [outerDictLookup, hfilt, Finset.map_singleton, Finset.singleton_nonempty, ↓reduceDIte,
    Finset.min'_singleton]; rfl

/-- Unique outer dictionary recovery specialized to $\mathcal{A}_{n,r,t}$. -/
theorem outerDictLookup_outerCodeClass_eq_some {n r t : ℕ} (hr : 2 * t ≤ r)
    {z : Fin r → Fin (n + 1)} (hz : z ∈ outerCodeClass n r t) {w : List OuterSym}
    (hw : w ∈ projectedOuterSet n r t z) :
    outerDictLookup t (outerCodeClass n r t) w = some z :=
  outerDictLookup_eq_some (outerCodeClass_disjoint hr) hz hw

/-! ### 6. Optimal Outer Exponent (`prop:optimal-outer-exponent`) -/

/-- **Optimal Outer Exponent** (`prop:optimal-outer-exponent`): for $t \le r$, any outer code
$\mathcal{A} \subseteq \{0, \dots, n\}^r$ with pairwise disjoint $\mathcal{T}_{\le t}$ balls
satisfies $|\mathcal{A}| \cdot n! \le (n + r - t)!$. -/
theorem card_outerCode_le_optimal {n r t : ℕ} (ht : t ≤ r) {A : Finset (Fin r → Fin (n + 1))}
    (hA : (A : Set (Fin r → Fin (n + 1))).Pairwise fun z z' ↦
      Disjoint (projectedOuterSet n r t z) (projectedOuterSet n r t z')) :
    A.card * n.factorial ≤ (n + r - t).factorial := by
  let I (z : Fin r → Fin (n + 1)) : Finset (Fin (n + r)) :=
    (Finset.univ.filter fun j : Fin r ↦ j.val < t).image (markerPos z)
  have hIcard : ∀ z, (I z).card = t := fun z ↦ by
    rw [Finset.card_image_of_injective _ (markerPos_injective z), card_fin_filter_lt ht]
  have hnotI : ∀ z p, gapWordFn z p = none → p ∉ I z := fun z p hp hmem ↦ by
    rcases Finset.mem_image.mp hmem with ⟨_, _, rfl⟩; simp [gapWordFn_markerPos] at hp
  let Φ : (Fin r → Fin (n + 1)) × Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + r - t)) :=
    fun p ↦ (finCongr (by rw [hIcard p.1])).permCongr (delPID (I p.1) (interleavePerm p.1 p.2))
  rw [show A.card * n.factorial = (A ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n)))).card by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin],
    show (n + r - t).factorial = (Finset.univ : Finset (Equiv.Perm (Fin (n + r - t)))).card by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]]
  refine Finset.card_le_card_of_injOn Φ (fun _ _ ↦ Finset.mem_univ _)
    fun ⟨z₁, μ₁⟩ hp₁ ⟨z₂, μ₂⟩ hp₂ heq ↦ ?_
  have hproj := congrArg (thetaProj n) heq
  simp only [Φ, thetaProj_permCongr, thetaProj_delPID_interleavePerm] at hproj
  have hz : z₁ = z₂ := by
    by_contra hne
    exact Finset.disjoint_left.mp
      (hA (Finset.mem_product.mp hp₁).1 (Finset.mem_product.mp hp₂).1 hne)
      (mem_projectedOuterSet_iff.mpr ⟨I z₁, (hIcard z₁).le, rfl⟩)
      (hproj ▸ mem_projectedOuterSet_iff.mpr ⟨I z₂, (hIcard z₂).le, rfl⟩)
  subst hz
  have hdel : delPID (I z₁) (interleavePerm z₁ μ₁) = delPID (I z₁) (interleavePerm z₁ μ₂) :=
    (finCongr _).permCongr.injective heq
  have hIc : (I z₁)ᶜ.card = n + r - (I z₁).card := by rw [Finset.card_compl, Fintype.card_fin]
  have hval : ∀ (μ : Equiv.Perm (Fin n)) (p : Fin (n + r)) (hp : gapWordFn z₁ p = none),
      (delPID (I z₁) (interleavePerm z₁ μ)
        (((I z₁)ᶜ.orderIsoOfFin hIc).symm ⟨p, Finset.mem_compl.mpr (hnotI z₁ p hp)⟩)).val =
        (interleavePerm z₁ μ p).val := fun μ p hp ↦ by
    set k := ((I z₁)ᶜ.orderIsoOfFin hIc).symm ⟨p, Finset.mem_compl.mpr (hnotI z₁ p hp)⟩
    have hk : (I z₁)ᶜ.orderEmbOfFin hIc k = p :=
      congrArg Subtype.val (((I z₁)ᶜ.orderIsoOfFin hIc).apply_symm_apply _)
    rw [delPID_def, std_val_eq_card_lt (delSID_injective _ (interleavePerm z₁ μ).injective)]
    simp_rw [delSID_apply, hk]
    rw [card_filter_orderEmbOfFin (I z₁)ᶜ hIc
        (fun q ↦ interleavePerm z₁ μ q < interleavePerm z₁ μ p),
      show ((I z₁)ᶜ.filter fun q ↦ interleavePerm z₁ μ q < interleavePerm z₁ μ p) =
        Finset.univ.filter fun q ↦ interleavePerm z₁ μ q < interleavePerm z₁ μ p by
        ext q; simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun hlt ↦ ⟨hnotI z₁ q ((interleavePerm_lt_iff z₁ μ q).mp
          (lt_trans hlt ((interleavePerm_lt_iff z₁ μ p).mpr hp))), hlt⟩⟩,
      ← Finset.card_image_of_injective _ (interleavePerm z₁ μ).injective,
      show (Finset.univ.filter fun q ↦ interleavePerm z₁ μ q < interleavePerm z₁ μ p).image
          (interleavePerm z₁ μ) =
        Finset.univ.filter fun y : Fin (n + r) ↦ y.val < (interleavePerm z₁ μ p).val by
        ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨q, hlt, hy⟩ ↦ hy ▸ hlt,
          fun hlt ↦ ⟨(interleavePerm z₁ μ).symm y, by simpa using hlt, by simp⟩⟩,
      card_fin_filter_lt (interleavePerm z₁ μ p).isLt.le]
  set S := Finset.univ.filter fun q : Fin (n + r) ↦ gapWordFn z₁ q = none
  have hScard : S.card = n := by rw [← count_ofFn_outer, ofFn_gapWordFn, count_none_gapWord]
  refine Prod.ext rfl (Equiv.ext fun i ↦ Fin.ext ?_)
  set p := S.orderEmbOfFin rfl ⟨i.val, hScard.symm ▸ i.isLt⟩
  have hpS : p ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨i.val, hScard.symm ▸ i.isLt⟩
  have hp : gapWordFn z₁ p = none := (Finset.mem_filter.mp hpS).2
  have hcnt : (⟨((gapWord n r z₁).take p.val).count none,
      count_none_take_lt_of_eq_none z₁ hp⟩ : Fin n) = i := by
    refine Fin.ext ?_; dsimp only
    rw [count_none_take_gapWord, card_filter_lt_eq_rank S hpS]
    exact congrArg Fin.val ((S.orderIsoOfFin rfl).symm_apply_apply ⟨i.val, hScard.symm ▸ i.isLt⟩)
  have hμeq : (interleavePerm z₁ μ₁ p).val = (interleavePerm z₁ μ₂ p).val := by
    rw [← hval μ₁ p hp, ← hval μ₂ p hp, hdel]
  rw [interleavePerm_apply, interleavePerm_apply, interleaveFun_of_none z₁ μ₁ hp,
    interleaveFun_of_none z₁ μ₂ hp, hcnt] at hμeq
  simpa using hμeq

/-- Division form of `prop:optimal-outer-exponent`: $|\mathcal{A}| \le (n + r - t)! / n!$. -/
theorem card_outerCode_le_optimal_div {n r t : ℕ} (ht : t ≤ r) {A : Finset (Fin r → Fin (n + 1))}
    (hA : (A : Set (Fin r → Fin (n + 1))).Pairwise fun z z' ↦
      Disjoint (projectedOuterSet n r t z) (projectedOuterSet n r t z')) :
    A.card ≤ (n + r - t).factorial / n.factorial :=
  (Nat.le_div_iff_mul_le (Nat.factorial_pos n)).mpr (card_outerCode_le_optimal ht hA)

end Papers.arxiv_2609_37578
