module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11898.ShallowLocatorSweep
public import Papers.arxiv_2603_11898.FractionalCascading

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Space Logarithmic-Time 3D Dominance Point Location

Builds `ShallowLocator`: given a list `Ξ` of `m` 3D open dominance corners
`γ : Fin 3 → WithTop β`, constructs an `O(m)`-space data structure answering 3D point-location
queries ("return some `idx : Fin Ξ.length` with `inOpenCorner Ξ[idx] q`, if one exists") in
`O(log (m + 1))` steps (`main.tex:827-831`, `840-842`).

Uses the `≤ 2 * m + 1` time-stamped upper-envelope segments from `ShallowLocatorSweep`, assigns
each segment to the unique highest node of a balanced binary tree on `[0, m)` whose midpoint lies
in `[birth, death)`, applies Chazelle–Guibas `CascadedTree` (`FractionalCascading`), and answers
each query by one root BST lookup plus a single `O(1)`-per-level root-to-leaf walk tracking
`(bestL, bestR)` ancestor segments.

## Main definitions

* `ShallowLocator`, `ShallowLocator.build`, `ShallowLocator.size`, `ShallowLocator.query`.

## Main results

* `ShallowLocator.build_spec`: `O(|Ξ|)` space, `O(log (|Ξ| + 1))` query time, exact soundness and
  completeness.
-/

public section

namespace Papers.arxiv_2603_11898

/-- Deduplicate a list of `EnvSeg` sorted non-decreasingly by `yLo`, keeping one entry per
distinct `yLo` key. -/
private def dedupSegs {β : Type*} [LinearOrder β] :
    List (EnvSeg β) → List (YKey β × EnvSeg β)
  | [] => []
  | [e] => [(e.yLo, e)]
  | e₁ :: e₂ :: rest =>
    if e₁.yLo = e₂.yLo then dedupSegs (e₂ :: rest)
    else (e₁.yLo, e₁) :: dedupSegs (e₂ :: rest)

private lemma dedupSegs_spec {β : Type*} [LinearOrder β] :
    ∀ (l : List (EnvSeg β)), l.Pairwise (fun a b ↦ a.yLo ≤ b.yLo) →
      (dedupSegs l).length ≤ l.length ∧
      (dedupSegs l).Pairwise (fun a b ↦ a.1 < b.1) ∧
      (∀ p ∈ dedupSegs l, p.2 ∈ l ∧ p.1 = p.2.yLo) ∧
      (∀ e ∈ l, ∃ p ∈ dedupSegs l, p.1 = e.yLo) := by
  intro l
  induction l with
  | nil => intro _; simp [dedupSegs]
  | cons a tl ih =>
    intro hpw
    cases tl with
    | nil =>
      refine ⟨by simp [dedupSegs], by simp [dedupSegs], ?_, ?_⟩
      · intro p hp; simp only [dedupSegs, List.mem_singleton] at hp; subst hp
        exact ⟨List.mem_singleton_self _, rfl⟩
      · intro e he; rw [List.mem_singleton.mp he]
        exact ⟨(a.yLo, a), List.mem_singleton_self _, rfl⟩
    | cons b rest =>
      rw [List.pairwise_cons] at hpw
      obtain ⟨hlen, hpw', hsub, hcov⟩ := ih hpw.2
      have hab : a.yLo ≤ b.yLo := hpw.1 b List.mem_cons_self
      by_cases heq : a.yLo = b.yLo
      · simp only [dedupSegs, heq, ↓reduceIte]
        refine ⟨by simp only [List.length_cons] at hlen ⊢; omega, hpw', ?_, ?_⟩
        · intro p hp
          obtain ⟨h1, h2⟩ := hsub p hp
          exact ⟨List.mem_cons_of_mem a h1, h2⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | htl
          · obtain ⟨p, hp, hpe⟩ := hcov b List.mem_cons_self
            exact ⟨p, hp, hpe.trans heq.symm⟩
          · exact hcov e htl
      · have hlt : a.yLo < b.yLo := lt_of_le_of_ne hab heq
        simp only [dedupSegs, heq, ↓reduceIte]
        refine ⟨by simp only [List.length_cons] at hlen ⊢; omega, ?_, ?_, ?_⟩
        · refine List.pairwise_cons.mpr ⟨fun p hp ↦ ?_, hpw'⟩
          obtain ⟨hmem, hp1⟩ := hsub p hp
          rw [hp1]
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact hlt
          · exact lt_of_lt_of_le hlt ((List.pairwise_cons.mp hpw.2).1 p.2 hrest)
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | htl
          · exact ⟨List.mem_cons_self, rfl⟩
          · obtain ⟨h1, h2⟩ := hsub p htl
            exact ⟨List.mem_cons_of_mem a h1, h2⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | htl
          · exact ⟨(e.yLo, e), List.mem_cons_self, rfl⟩
          · obtain ⟨p, hp, hpe⟩ := hcov e htl
            exact ⟨p, List.mem_cons_of_mem _ hp, hpe⟩

/-- Balanced binary catalog tree assigning each segment in `pool` to the unique highest node
on `[lo, hi)` whose midpoint `mid = lo + (hi - lo) / 2` satisfies `e.birth ≤ mid < e.death`. -/
private def segCatalogTree {β : Type*} [LinearOrder β] (lo hi : ℕ)
    (pool : List (EnvSeg β)) : CatalogTree (YKey β) (EnvSeg β) :=
  if _h : lo < hi then
    let mid := lo + (hi - lo) / 2
    let here := pool.filter fun e ↦ decide (e.birth ≤ mid ∧ mid < e.death)
    let leftPool := pool.filter fun e ↦ decide (e.death ≤ mid)
    let rightPool := pool.filter fun e ↦ decide (mid < e.birth)
    let cat := dedupSegs (mergeSortTimed (fun e : EnvSeg β ↦ e.yLo) here).val
    .node cat (segCatalogTree lo mid leftPool) (segCatalogTree (mid + 1) hi rightPool)
  else
    .leaf []
termination_by hi - lo
decreasing_by
  all_goals simp_wf; omega

private lemma filter_three_disjoint_length {α : Type*} (l : List α)
    (p₁ p₂ p₃ : α → Bool)
    (hdisj : ∀ x ∈ l,
      (p₁ x = true → p₂ x = false ∧ p₃ x = false) ∧
      (p₂ x = true → p₃ x = false)) :
    (l.filter p₁).length + (l.filter p₂).length + (l.filter p₃).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have htl := ih fun x hx ↦ hdisj x (List.mem_cons_of_mem a hx)
    have ha := hdisj a List.mem_cons_self
    simp only [List.filter_cons]
    cases h1 : p₁ a <;> cases h2 : p₂ a <;> cases h3 : p₃ a <;> simp_all <;> omega

private lemma segCatalogTree_spec {β : Type*} [LinearOrder β] :
    ∀ (d : ℕ) (lo hi : ℕ) (pool : List (EnvSeg β)),
      hi - lo = d → (∀ e ∈ pool, e.birth < e.death) →
      let T := segCatalogTree lo hi pool
      T.totalOrigSize ≤ pool.length ∧ T.AllSorted := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro lo hi pool hd hbd
    unfold segCatalogTree
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      let mid := lo + (hi - lo) / 2
      let here := pool.filter fun e ↦ decide (e.birth ≤ mid ∧ mid < e.death)
      let leftPool := pool.filter fun e ↦ decide (e.death ≤ mid)
      let rightPool := pool.filter fun e ↦ decide (mid < e.birth)
      have hsort := mergeSortTimed_spec (fun e : EnvSeg β ↦ e.yLo) here
      obtain ⟨hded_len, hded_pw, _, _⟩ := dedupSegs_spec _ hsort.2.1
      have hcat_len : (dedupSegs (mergeSortTimed (fun e : EnvSeg β ↦ e.yLo) here).val).length ≤
          here.length := le_trans hded_len hsort.1.length_eq.le
      obtain ⟨hL_sz, hL_sort⟩ := ih (mid - lo) (by omega) lo mid leftPool rfl
        fun e he ↦ hbd e (List.mem_filter.mp he).1
      obtain ⟨hR_sz, hR_sort⟩ := ih (hi - (mid + 1)) (by omega) (mid + 1) hi rightPool rfl
        fun e he ↦ hbd e (List.mem_filter.mp he).1
      have h3len : here.length + leftPool.length + rightPool.length ≤ pool.length := by
        apply filter_three_disjoint_length
        intro e he
        have hlt_bd := hbd e he
        constructor
        · intro h1
          have ⟨ha, hb⟩ := of_decide_eq_true h1
          exact ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩
        · intro h2
          have ha := of_decide_eq_true h2
          exact decide_eq_false (by omega)
      refine ⟨?_, CatalogTree.AllSorted.node hded_pw hL_sort hR_sort⟩
      simp only [CatalogTree.totalOrigSize_node]
      change (dedupSegs (mergeSortTimed (fun e : EnvSeg β ↦ e.yLo) here).val).length +
        (segCatalogTree lo mid leftPool).totalOrigSize +
        (segCatalogTree (mid + 1) hi rightPool).totalOrigSize ≤ pool.length
      omega
    · simp only [hlt, ↓reduceDIte, CatalogTree.totalOrigSize_leaf, List.length_nil]
      exact ⟨Nat.zero_le _, CatalogTree.AllSorted.leaf List.Pairwise.nil⟩

/-- Keep the ancestor segment extending furthest right (largest `death`). -/
private def updateBestL {β : Type*} :
    Option (EnvSeg β) → Option (EnvSeg β) → Option (EnvSeg β)
  | none, c => c
  | some a, none => some a
  | some a, some b => if a.death ≤ b.death then some b else some a

/-- Keep the ancestor segment starting furthest left (smallest `birth`). -/
private def updateBestR {β : Type*} :
    Option (EnvSeg β) → Option (EnvSeg β) → Option (EnvSeg β)
  | none, c => c
  | some a, none => some a
  | some a, some b => if b.birth ≤ a.birth then some b else some a

private def optCandHere {β : Type*} [LinearOrder β] (qy : β) :
    Option (YKey β × EnvSeg β) → Option (EnvSeg β)
  | some (_, e) => if liftY qy < e.yHi then some e else none
  | none => none

private def optFilterDeath {β : Type*} (mid : ℕ) : Option (EnvSeg β) → Option (EnvSeg β)
  | some e => if mid < e.death then some e else none
  | none => none

private def optFilterBirth {β : Type*} (mid : ℕ) : Option (EnvSeg β) → Option (EnvSeg β)
  | some e => if e.birth ≤ mid then some e else none
  | none => none

private def optPickX {β : Type*} :
    Option (EnvSeg β) → Option (EnvSeg β) → Option (EnvSeg β) → YKey β
  | some e, _, _ => e.xVal
  | none, some e, _ => e.xVal
  | none, none, some e => e.xVal
  | none, none, none => ⊥

private def checkZCorner {β : Type*} [LinearOrder β] {m : ℕ}
    (sorted : Array (OpenCorner β × Fin m)) (q2 : β) (idx : ℕ) : Option (Fin m) :=
  match sorted[idx]? with
  | none => none
  | some p => if (q2 : WithTop β) < p.1 2 then some p.2 else none

/-- Root-to-leaf binary search on `[lo, hi)` using the fractional-cascaded catalog tree `cn` to
locate the minimal index `j ∈ [lo, hi]` with `liftY qx < xEnv0 sorted (j + 1) qy` (or `hi` if
none exists in `[lo, hi)`). Performs `O(1)` work per level. -/
private def queryWalk {β : Type*} [LinearOrder β] (lo hi : ℕ)
    (cn : CascadedNode (YKey β) (EnvSeg β)) (pos : Option ℕ)
    (qx qy : β) (bestL bestR : Option (EnvSeg β)) : Timed ℕ :=
  if _h : lo < hi then
    match cn with
    | .leaf _ => ⟨lo, 1⟩
    | .node es cnL cnR =>
      let mid := lo + (hi - lo) / 2
      let candHere := optCandHere qy (cn.origPredAt pos)
      let candL := optFilterDeath mid bestL
      let candR := optFilterBirth mid bestR
      let xMid := optPickX candHere candL candR
      if liftY qx < xMid then
        let stL := CascadedNode.stepLeft es cnL.entries pos (liftY qy)
        let r := queryWalk lo mid cnL stL.val qx qy bestL (updateBestR bestR candHere)
        ⟨r.val, r.steps + stL.steps + 1⟩
      else
        let stR := CascadedNode.stepRight es cnR.entries pos (liftY qy)
        let r := queryWalk (mid + 1) hi cnR stR.val qx qy (updateBestL bestL candHere) bestR
        ⟨r.val, r.steps + stR.steps + 1⟩
  else
    ⟨lo, 1⟩
termination_by hi - lo
decreasing_by
  all_goals simp_wf; omega

/-- Helper: predecessor query on `dedupSegs (mergeSortTimed (·.yLo) here)` returns the unique
segment covering `liftY qy` whenever one exists in `here`. -/
private lemma cat_pred_eq_of_mem {β : Type*} [LinearOrder β]
    {here : List (EnvSeg β)} {qy : β}
    (huniq_disj : ∀ e₁ ∈ here, ∀ e₂ ∈ here,
      (e₁.yLo = e₂.yLo → e₁ = e₂) ∧ (e₁.yLo < e₂.yLo → e₁.yHi ≤ e₂.yLo))
    {e : EnvSeg β} (he : e ∈ here) (hlo : e.yLo ≤ liftY qy) (hhi : liftY qy < e.yHi) :
    let cat := dedupSegs (mergeSortTimed (fun s : EnvSeg β ↦ s.yLo) here).val
    (cat.filter fun p ↦ decide (p.1 ≤ liftY qy)).getLast? = some (e.yLo, e) := by
  have hsort := mergeSortTimed_spec (fun s : EnvSeg β ↦ s.yLo) here
  obtain ⟨_, hpw, hsub, hcov⟩ := dedupSegs_spec _ hsort.2.1
  set cat := dedupSegs (mergeSortTimed (fun s : EnvSeg β ↦ s.yLo) here).val
  have he_sort : e ∈ (mergeSortTimed (fun s : EnvSeg β ↦ s.yLo) here).val := hsort.1.mem_iff.mpr he
  obtain ⟨p₀, hp₀_cat, hp₀_key⟩ := hcov e he_sort
  have hp₀_in : p₀.2 ∈ here := hsort.1.mem_iff.mp (hsub p₀ hp₀_cat).1
  have hp₀_eq_e : p₀.2 = e :=
    (huniq_disj p₀.2 hp₀_in e he).1 ((hsub p₀ hp₀_cat).2.symm.trans hp₀_key)
  have hp₀_pair : p₀ = (e.yLo, e) := Prod.ext hp₀_key hp₀_eq_e
  have he_cat : (e.yLo, e) ∈ cat := hp₀_pair ▸ hp₀_cat
  have he_filt : (e.yLo, e) ∈ cat.filter fun p ↦ decide (p.1 ≤ liftY qy) :=
    List.mem_filter.mpr ⟨he_cat, decide_eq_true hlo⟩
  -- Every `p ∈ cat` with `p.1 ≤ liftY qy` satisfies `p.1 ≤ e.yLo` (else `e.yHi ≤ p.1 ≤ liftY qy`).
  have hle_all : ∀ p ∈ cat.filter fun p ↦ decide (p.1 ≤ liftY qy), p.1 ≤ e.yLo := by
    intro p hp
    obtain ⟨hp_cat, hp_le⟩ := List.mem_filter.mp hp
    have hp_le' : p.1 ≤ liftY qy := of_decide_eq_true hp_le
    have hp_in : p.2 ∈ here := hsort.1.mem_iff.mp (hsub p hp_cat).1
    have hp_key : p.1 = p.2.yLo := (hsub p hp_cat).2
    by_contra hgt; push Not at hgt
    have hdisj := (huniq_disj e he p.2 hp_in).2 (hp_key ▸ hgt)
    exact not_lt_of_ge (le_trans hdisj (hp_key ▸ hp_le')) hhi
  have hpw_f : (cat.filter fun p ↦ decide (p.1 ≤ liftY qy)).Pairwise (fun a b ↦ a.1 < b.1) :=
    hpw.filter _
  -- In a strictly increasing list, any member whose key is `≥` every member's key is `getLast?`!
  have hlast_aux : ∀ (l : List (YKey β × EnvSeg β)),
      l.Pairwise (fun a b ↦ a.1 < b.1) →
      (e.yLo, e) ∈ l → (∀ p ∈ l, p.1 ≤ e.yLo) →
      l.getLast? = some (e.yLo, e) := by
    intro l
    induction l with
    | nil => intro _ hm _; cases hm
    | cons a tl ihtl =>
      intro hpwl hm hmax
      cases tl with
      | nil =>
        simp only [List.mem_singleton] at hm
        simp [hm]
      | cons b rest =>
        rw [List.getLast?_cons_cons]
        rw [List.pairwise_cons] at hpwl
        rcases List.mem_cons.mp hm with rfl | htl
        · exact absurd (hpwl.1 b List.mem_cons_self)
            (not_lt_of_ge (hmax b (List.mem_cons_of_mem _ List.mem_cons_self)))
        · exact ihtl hpwl.2 htl fun p hp ↦ hmax p (List.mem_cons_of_mem a hp)
  exact hlast_aux _ hpw_f he_filt hle_all

/-- Helper: `2 * (Nat.clog 2 (d / 2 + 1) + 1) + 2 ≤ 2 * (Nat.clog 2 (d + 1) + 1)` for `d ≥ 1`. -/
private lemma clog_half_step {d : ℕ} (hd : 1 ≤ d) :
    Nat.clog 2 (d / 2 + 1) + 1 ≤ Nat.clog 2 (d + 1) := by
  have h1 : 1 ≤ Nat.clog 2 (d + 1) := by
    have h2 := Nat.clog_mono_right 2 (show 2 ≤ d + 1 by omega)
    have h2eq : Nat.clog 2 2 = 1 := by decide
    omega
  have hpow : d + 1 ≤ 2 ^ Nat.clog 2 (d + 1) := Nat.le_pow_clog (by decide) (d + 1)
  have hpow' : 2 ^ Nat.clog 2 (d + 1) = 2 * 2 ^ (Nat.clog 2 (d + 1) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ']
  have hhalf : d / 2 + 1 ≤ 2 ^ (Nat.clog 2 (d + 1) - 1) := by omega
  have hc := (Nat.clog_le_iff_le_pow (by decide)).mpr hhalf
  omega

/-- Full correctness and `O(log (hi - lo + 1))` step bound of `queryWalk`. -/
private lemma queryWalk_spec {β : Type*} [LinearOrder β] {m : ℕ}
    (sorted : Array (OpenCorner β × Fin m)) (qx qy : β) :
    ∀ (d lo hi : ℕ) (pool : List (EnvSeg β))
      (cn : CascadedNode (YKey β) (EnvSeg β)) (pos : Option ℕ)
      (bestL bestR : Option (EnvSeg β)),
      hi - lo = d → lo ≤ hi → hi ≤ sorted.size →
      (∀ e ∈ pool, e ∈ buildAllSegs sorted) →
      CascadedNode.Valid (segCatalogTree lo hi pool) cn →
      IsExactPredPos cn.entries (liftY qy) pos →
      (∀ e, bestL = some e →
        e ∈ buildAllSegs sorted ∧ e.birth < lo ∧ e.yLo ≤ liftY qy ∧ liftY qy < e.yHi) →
      (∀ e, bestR = some e →
        e ∈ buildAllSegs sorted ∧ hi < e.death ∧ e.yLo ≤ liftY qy ∧ liftY qy < e.yHi) →
      (∀ j, lo ≤ j → j < hi → ∀ e ∈ buildAllSegs sorted,
        e.birth ≤ j → j < e.death → e.yLo ≤ liftY qy → liftY qy < e.yHi →
        e ∈ pool ∨
          (∃ bL, bestL = some bL ∧ e.death ≤ bL.death) ∨
          (∃ bR, bestR = some bR ∧ bR.birth ≤ e.birth)) →
      (∀ j < lo, ¬(liftY qx < xEnv0 sorted (j + 1) qy)) →
      (hi < sorted.size → liftY qx < xEnv0 sorted (hi + 1) qy) →
      let r := queryWalk lo hi cn pos qx qy bestL bestR
      lo ≤ r.val ∧ r.val ≤ hi ∧
        (∀ j < r.val, ¬(liftY qx < xEnv0 sorted (j + 1) qy)) ∧
        (r.val < sorted.size → liftY qx < xEnv0 sorted (r.val + 1) qy) ∧
        r.steps ≤ 2 * Nat.clog 2 (d + 1) + 1 := by
  intro d
  obtain ⟨_, hsegs_bd, hsegs_val, hsegs_cov, hsegs_ud⟩ := buildAllSegs_spec sorted
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro lo hi pool cn pos bestL bestR hd hlo_hi hhi_sz hpool_sub hv hpos
      hbL_ok hbR_ok hcov_inv hlo_neg hhi_pos
    unfold queryWalk
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceDIte]
      have hd_pos : 1 ≤ d := by omega
      let mid := lo + (hi - lo) / 2
      have hmid_lo : lo ≤ mid := by omega
      have hmid_hi : mid < hi := by omega
      have hmid_sz : mid < sorted.size := lt_of_lt_of_le hmid_hi hhi_sz
      let here := pool.filter fun e ↦ decide (e.birth ≤ mid ∧ mid < e.death)
      let leftPool := pool.filter fun e ↦ decide (e.death ≤ mid)
      let rightPool := pool.filter fun e ↦ decide (mid < e.birth)
      let cat := dedupSegs (mergeSortTimed (fun e : EnvSeg β ↦ e.yLo) here).val
      have hT_eq : segCatalogTree lo hi pool =
          .node cat (segCatalogTree lo mid leftPool) (segCatalogTree (mid + 1) hi rightPool) := by
        conv_lhs => unfold segCatalogTree
        simp only [hlt, ↓reduceDIte]
        rfl
      rw [hT_eq] at hv
      obtain ⟨es, cnL, cnR, rfl, hvL, hvR, horig, hstepL_pos, hstepR_pos⟩ :=
        CascadedNode.Valid.elim_node hv
      have hpos' : IsExactPredPos es (liftY qy) pos := hpos
      have hstepL_st : (CascadedNode.stepLeft es cnL.entries pos (liftY qy)).steps = 1 :=
        (CascadedNode.stepLeft_spec hv hpos').2
      have hstepR_st : (CascadedNode.stepRight es cnR.entries pos (liftY qy)).steps = 1 :=
        (CascadedNode.stepRight_spec hv hpos').2
      have horig_eq : (CascadedNode.node es cnL cnR).origPredAt pos =
          (cat.filter fun p ↦ decide (p.1 ≤ liftY qy)).getLast? := horig (liftY qy) pos hpos'
      -- Establish `candHere` soundness and completeness.
      let candHere := optCandHere qy ((CascadedNode.node es cnL cnR).origPredAt pos)
      let candL := optFilterDeath mid bestL
      let candR := optFilterBirth mid bestR
      have hcandHere_ok : ∀ e, candHere = some e →
          e ∈ buildAllSegs sorted ∧ e.birth ≤ mid ∧ mid < e.death ∧
          e.yLo ≤ liftY qy ∧ liftY qy < e.yHi := by
        intro e he
        dsimp only [candHere] at he
        rw [horig_eq] at he
        rcases Option.eq_none_or_eq_some ((cat.filter fun p ↦ decide (p.1 ≤ liftY qy)).getLast?)
          with hlast | ⟨⟨k, e'⟩, hlast⟩
        · rw [hlast] at he; cases he
        · rw [hlast] at he
          dsimp only [optCandHere] at he
          split_ifs at he with hhi
          injection he with hee; subst e'
          have hmem_f := List.mem_filter.mp (List.mem_of_getLast? hlast)
          have hsort := mergeSortTimed_spec (fun s : EnvSeg β ↦ s.yLo) here
          obtain ⟨_, _, hsub_ded, _⟩ := dedupSegs_spec _ hsort.2.1
          have ⟨he_sort, hk_eq⟩ := hsub_ded (k, e) hmem_f.1
          have he_here := hsort.1.mem_iff.mp he_sort
          obtain ⟨he_pool, he_alive⟩ := List.mem_filter.mp he_here
          have ⟨hb, hde⟩ := of_decide_eq_true he_alive
          exact ⟨hpool_sub e he_pool, hb, hde, hk_eq ▸ of_decide_eq_true hmem_f.2, hhi⟩
      have hcandHere_of_here : ∀ e ∈ here, e.yLo ≤ liftY qy → liftY qy < e.yHi →
          candHere = some e := by
        intro e he hlo hhi
        have hud_here : ∀ e₁ ∈ here, ∀ e₂ ∈ here,
            (e₁.yLo = e₂.yLo → e₁ = e₂) ∧ (e₁.yLo < e₂.yLo → e₁.yHi ≤ e₂.yLo) := by
          intro e₁ h1 e₂ h2
          obtain ⟨hp1, ha1⟩ := List.mem_filter.mp h1
          obtain ⟨hp2, ha2⟩ := List.mem_filter.mp h2
          have ⟨hb1, hd1⟩ := of_decide_eq_true ha1
          have ⟨hb2, hd2⟩ := of_decide_eq_true ha2
          exact hsegs_ud mid hmid_sz e₁ (hpool_sub e₁ hp1) e₂ (hpool_sub e₂ hp2) hb1 hd1 hb2 hd2
        have hpred := cat_pred_eq_of_mem hud_here he hlo hhi
        dsimp only [candHere]
        rw [horig_eq, hpred]
        simp only [optCandHere, hhi, ↓reduceIte]
      have hcandL_ok : ∀ e, candL = some e →
          e ∈ buildAllSegs sorted ∧ e.birth ≤ mid ∧ mid < e.death ∧
          e.yLo ≤ liftY qy ∧ liftY qy < e.yHi := by
        intro e he
        dsimp only [candL] at he
        rcases Option.eq_none_or_eq_some bestL with hb | ⟨bL, hb⟩
        · rw [hb] at he; cases he
        · rw [hb] at he; dsimp only [optFilterDeath] at he
          split_ifs at he with hmd
          injection he with hee; subst bL
          obtain ⟨hs, hbl, hylo, hyhi⟩ := hbL_ok e hb
          exact ⟨hs, by omega, hmd, hylo, hyhi⟩
      have hcandR_ok : ∀ e, candR = some e →
          e ∈ buildAllSegs sorted ∧ e.birth ≤ mid ∧ mid < e.death ∧
          e.yLo ≤ liftY qy ∧ liftY qy < e.yHi := by
        intro e he
        dsimp only [candR] at he
        rcases Option.eq_none_or_eq_some bestR with hb | ⟨bR, hb⟩
        · rw [hb] at he; cases he
        · rw [hb] at he; dsimp only [optFilterBirth] at he
          split_ifs at he with hbm
          injection he with hee; subst bR
          obtain ⟨hs, hde, hylo, hyhi⟩ := hbR_ok e hb
          exact ⟨hs, hbm, by omega, hylo, hyhi⟩
      -- Show `xMid = xEnv0 sorted (mid + 1) qy`!
      let xMid : YKey β := optPickX candHere candL candR
      have hxMid_eq : xMid = xEnv0 sorted (mid + 1) qy := by
        dsimp only [xMid]
        rcases Option.eq_none_or_eq_some candHere with hch | ⟨e, hch⟩
        · rw [hch]
          rcases Option.eq_none_or_eq_some candL with hcl | ⟨e, hcl⟩
          · rw [hcl]
            rcases Option.eq_none_or_eq_some candR with hcr | ⟨e, hcr⟩
            · -- Impossible: some `e_mid ∈ buildAllSegs sorted` covers `(mid, qy)`!
              exfalso
              obtain ⟨em, hem_s, hbm, hdm, hylo, hyhi⟩ := hsegs_cov mid hmid_sz qy
              rcases hcov_inv mid hmid_lo hmid_hi em hem_s hbm hdm hylo hyhi with
                hpool_m | ⟨bL, hbL_eq, hde_le⟩ | ⟨bR, hbR_eq, hbi_le⟩
              · have hm_here : em ∈ here :=
                  List.mem_filter.mpr ⟨hpool_m, decide_eq_true ⟨hbm, hdm⟩⟩
                have := hcandHere_of_here em hm_here hylo hyhi
                rw [hch] at this; cases this
              · dsimp only [candL] at hcl
                rw [hbL_eq] at hcl
                have hmd : mid < bL.death := lt_of_lt_of_le hdm hde_le
                simp only [optFilterDeath, hmd, ↓reduceIte] at hcl; cases hcl
              · dsimp only [candR] at hcr
                rw [hbR_eq] at hcr
                have hbm' : bR.birth ≤ mid := le_trans hbi_le hbm
                simp only [optFilterBirth, hbm', ↓reduceIte] at hcr; cases hcr
            · rw [hcr]; dsimp only [optPickX]
              obtain ⟨hs, hb, hde, hylo, hyhi⟩ := hcandR_ok e hcr
              exact hsegs_val e hs mid hb hde qy hylo hyhi
          · rw [hcl]; dsimp only [optPickX]
            obtain ⟨hs, hb, hde, hylo, hyhi⟩ := hcandL_ok e hcl
            exact hsegs_val e hs mid hb hde qy hylo hyhi
        · rw [hch]; dsimp only [optPickX]
          obtain ⟨hs, hb, hde, hylo, hyhi⟩ := hcandHere_ok e hch
          exact hsegs_val e hs mid hb hde qy hylo hyhi
      dsimp only
      split_ifs with hqx
      · -- Branch LEFT: `[lo, mid)` with updated `bestR' = updateBestR bestR candHere`.
        have hmid_pos : liftY qx < xEnv0 sorted (mid + 1) qy := by
          change liftY qx < xMid at hqx
          rwa [hxMid_eq] at hqx
        have hbR'_ok : ∀ e, updateBestR bestR candHere = some e →
            e ∈ buildAllSegs sorted ∧ mid < e.death ∧ e.yLo ≤ liftY qy ∧ liftY qy < e.yHi := by
          intro e he
          rcases Option.eq_none_or_eq_some bestR with hb | ⟨bR, hb⟩
          · rw [hb] at he; dsimp only [updateBestR] at he
            obtain ⟨hs, _, hde, hylo, hyhi⟩ := hcandHere_ok e he
            exact ⟨hs, hde, hylo, hyhi⟩
          · rcases Option.eq_none_or_eq_some candHere with hc | ⟨c, hc⟩
            · rw [hb, hc] at he; dsimp only [updateBestR] at he
              injection he with hee; subst bR
              obtain ⟨hs, hde, hylo, hyhi⟩ := hbR_ok e hb
              exact ⟨hs, by omega, hylo, hyhi⟩
            · rw [hb, hc] at he; dsimp only [updateBestR] at he
              split_ifs at he with hle
              · injection he with hee; subst c
                obtain ⟨hs, _, hde, hylo, hyhi⟩ := hcandHere_ok e hc
                exact ⟨hs, hde, hylo, hyhi⟩
              · injection he with hee; subst bR
                obtain ⟨hs, hde, hylo, hyhi⟩ := hbR_ok e hb
                exact ⟨hs, by omega, hylo, hyhi⟩
        have hbR'_le : ∀ (bR : EnvSeg β), bestR = some bR →
            ∃ bR', updateBestR bestR candHere = some bR' ∧ bR'.birth ≤ bR.birth := by
          intro bR hb
          rcases Option.eq_none_or_eq_some candHere with hc | ⟨c, hc⟩
          · exact ⟨bR, by rw [hb, hc]; rfl, le_rfl⟩
          · rw [hb, hc]; dsimp only [updateBestR]
            split_ifs with hle
            · exact ⟨c, rfl, hle⟩
            · exact ⟨bR, rfl, le_rfl⟩
        have hbR'_cand : ∀ (c : EnvSeg β), candHere = some c →
            ∃ bR', updateBestR bestR candHere = some bR' ∧ bR'.birth ≤ c.birth := by
          intro c hc
          rcases Option.eq_none_or_eq_some bestR with hb | ⟨bR, hb⟩
          · exact ⟨c, by rw [hb, hc]; rfl, le_rfl⟩
          · rw [hb, hc]; dsimp only [updateBestR]
            split_ifs with hle
            · exact ⟨c, rfl, le_rfl⟩
            · exact ⟨bR, rfl, le_of_not_ge hle⟩
        have hcov_L : ∀ j, lo ≤ j → j < mid → ∀ e ∈ buildAllSegs sorted,
            e.birth ≤ j → j < e.death → e.yLo ≤ liftY qy → liftY qy < e.yHi →
            e ∈ leftPool ∨
              (∃ bL, bestL = some bL ∧ e.death ≤ bL.death) ∨
              (∃ bR', updateBestR bestR candHere = some bR' ∧ bR'.birth ≤ e.birth) := by
          intro j hjlo hjmid e hes hbe hde hylo hyhi
          rcases hcov_inv j hjlo (lt_trans hjmid hmid_hi) e hes hbe hde hylo hyhi with
            hpool_e | hL | ⟨bR, hbR_eq, hbi_le⟩
          · by_cases hdem : e.death ≤ mid
            · exact Or.inl (List.mem_filter.mpr ⟨hpool_e, decide_eq_true hdem⟩)
            · have he_here : e ∈ here :=
                List.mem_filter.mpr ⟨hpool_e, decide_eq_true ⟨by omega, by omega⟩⟩
              obtain ⟨bR', hbR'_eq, hbR'_b⟩ := hbR'_cand e (hcandHere_of_here e he_here hylo hyhi)
              exact Or.inr (Or.inr ⟨bR', hbR'_eq, hbR'_b⟩)
          · exact Or.inr (Or.inl hL)
          · obtain ⟨bR', hbR'_eq, hbR'_b⟩ := hbR'_le bR hbR_eq
            exact Or.inr (Or.inr ⟨bR', hbR'_eq, le_trans hbR'_b hbi_le⟩)
        obtain ⟨hr_lo, hr_hi, hr_neg, hr_pos, hr_st⟩ :=
          ih (mid - lo) (by omega) lo mid leftPool cnL
            (CascadedNode.stepLeft es cnL.entries pos (liftY qy)).val bestL
            (updateBestR bestR candHere) rfl hmid_lo (le_of_lt hmid_sz)
            (fun e he ↦ hpool_sub e (List.mem_filter.mp he).1)
            hvL (hstepL_pos (liftY qy) pos hpos') hbL_ok hbR'_ok hcov_L hlo_neg
            (fun _ ↦ hmid_pos)
        have hclog_sub : Nat.clog 2 (mid - lo + 1) + 1 ≤ Nat.clog 2 (d + 1) := by
          have : mid - lo = d / 2 := by omega
          rw [this]; exact clog_half_step hd_pos
        refine ⟨hr_lo, le_trans hr_hi (le_of_lt hmid_hi), hr_neg, hr_pos, ?_⟩
        rw [hstepL_st]
        have hstep := Nat.add_le_add_right (Nat.add_le_add_right hr_st 1) 1
        exact le_trans hstep (by omega)
      · -- Branch RIGHT: `[mid + 1, hi)` with updated `bestL' = updateBestL bestL candHere`.
        have hmid_neg : ∀ j < mid + 1, ¬(liftY qx < xEnv0 sorted (j + 1) qy) := by
          intro j hj hlt_j
          have hmono := xEnv0_mono sorted (show j + 1 ≤ mid + 1 by omega) qy
          change ¬(liftY qx < xMid) at hqx
          exact hqx (hxMid_eq.symm ▸ lt_of_lt_of_le hlt_j hmono)
        have hbL'_ok : ∀ e, updateBestL bestL candHere = some e →
            e ∈ buildAllSegs sorted ∧ e.birth < mid + 1 ∧ e.yLo ≤ liftY qy ∧ liftY qy < e.yHi := by
          intro e he
          rcases Option.eq_none_or_eq_some bestL with hb | ⟨bL, hb⟩
          · rw [hb] at he; dsimp only [updateBestL] at he
            obtain ⟨hs, hbi, _, hylo, hyhi⟩ := hcandHere_ok e he
            exact ⟨hs, by omega, hylo, hyhi⟩
          · rcases Option.eq_none_or_eq_some candHere with hc | ⟨c, hc⟩
            · rw [hb, hc] at he; dsimp only [updateBestL] at he
              injection he with hee; subst bL
              obtain ⟨hs, hbi, hylo, hyhi⟩ := hbL_ok e hb
              exact ⟨hs, by omega, hylo, hyhi⟩
            · rw [hb, hc] at he; dsimp only [updateBestL] at he
              split_ifs at he with hle
              · injection he with hee; subst c
                obtain ⟨hs, hbi, _, hylo, hyhi⟩ := hcandHere_ok e hc
                exact ⟨hs, by omega, hylo, hyhi⟩
              · injection he with hee; subst bL
                obtain ⟨hs, hbi, hylo, hyhi⟩ := hbL_ok e hb
                exact ⟨hs, by omega, hylo, hyhi⟩
        have hbL'_ge : ∀ (bL : EnvSeg β), bestL = some bL →
            ∃ bL', updateBestL bestL candHere = some bL' ∧ bL.death ≤ bL'.death := by
          intro bL hb
          rcases Option.eq_none_or_eq_some candHere with hc | ⟨c, hc⟩
          · exact ⟨bL, by rw [hb, hc]; rfl, le_rfl⟩
          · rw [hb, hc]; dsimp only [updateBestL]
            split_ifs with hle
            · exact ⟨c, rfl, hle⟩
            · exact ⟨bL, rfl, le_rfl⟩
        have hbL'_cand : ∀ (c : EnvSeg β), candHere = some c →
            ∃ bL', updateBestL bestL candHere = some bL' ∧ c.death ≤ bL'.death := by
          intro c hc
          rcases Option.eq_none_or_eq_some bestL with hb | ⟨bL, hb⟩
          · exact ⟨c, by rw [hb, hc]; rfl, le_rfl⟩
          · rw [hb, hc]; dsimp only [updateBestL]
            split_ifs with hle
            · exact ⟨c, rfl, le_rfl⟩
            · exact ⟨bL, rfl, le_of_not_ge hle⟩
        have hcov_R : ∀ j, mid + 1 ≤ j → j < hi → ∀ e ∈ buildAllSegs sorted,
            e.birth ≤ j → j < e.death → e.yLo ≤ liftY qy → liftY qy < e.yHi →
            e ∈ rightPool ∨
              (∃ bL', updateBestL bestL candHere = some bL' ∧ e.death ≤ bL'.death) ∨
              (∃ bR, bestR = some bR ∧ bR.birth ≤ e.birth) := by
          intro j hjmid hjhi e hes hbe hde hylo hyhi
          rcases hcov_inv j (by omega) hjhi e hes hbe hde hylo hyhi with
            hpool_e | ⟨bL, hbL_eq, hde_le⟩ | hR
          · by_cases hbm : mid < e.birth
            · exact Or.inl (List.mem_filter.mpr ⟨hpool_e, decide_eq_true hbm⟩)
            · have he_here : e ∈ here :=
                List.mem_filter.mpr ⟨hpool_e, decide_eq_true ⟨by omega, by omega⟩⟩
              obtain ⟨bL', hbL'_eq, hbL'_d⟩ := hbL'_cand e (hcandHere_of_here e he_here hylo hyhi)
              exact Or.inr (Or.inl ⟨bL', hbL'_eq, hbL'_d⟩)
          · obtain ⟨bL', hbL'_eq, hbL'_d⟩ := hbL'_ge bL hbL_eq
            exact Or.inr (Or.inl ⟨bL', hbL'_eq, le_trans hde_le hbL'_d⟩)
          · exact Or.inr (Or.inr hR)
        obtain ⟨hr_lo, hr_hi, hr_neg, hr_pos, hr_st⟩ :=
          ih (hi - (mid + 1)) (by omega) (mid + 1) hi rightPool cnR
            (CascadedNode.stepRight es cnR.entries pos (liftY qy)).val
            (updateBestL bestL candHere) bestR rfl (by omega) hhi_sz
            (fun e he ↦ hpool_sub e (List.mem_filter.mp he).1)
            hvR (hstepR_pos (liftY qy) pos hpos') hbL'_ok hbR_ok hcov_R hmid_neg hhi_pos
        have hclog_sub : Nat.clog 2 (hi - (mid + 1) + 1) + 1 ≤ Nat.clog 2 (d + 1) := by
          have hle : hi - (mid + 1) ≤ d / 2 := by omega
          exact le_trans (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1)
            (clog_half_step hd_pos)
        refine ⟨le_trans (show lo ≤ mid + 1 by omega) hr_lo, hr_hi, hr_neg, hr_pos, ?_⟩
        rw [hstepR_st]
        have hstep := Nat.add_le_add_right (Nat.add_le_add_right hr_st 1) 1
        exact le_trans hstep (by omega)
    · simp only [hlt, ↓reduceDIte]
      have hEq : lo = hi := by omega
      subst hEq
      exact ⟨le_rfl, le_rfl, hlo_neg, hhi_pos, by omega⟩

/-- Linear-space, logarithmic-query-time 3D dominance point-location structure for a list `Ξ` of
`m` open dominance corners (`main.tex:827-831`, `840-842`). -/
public structure ShallowLocator (β : Type*) (m : ℕ) where
  /-- Corners paired with their original `Fin m` indices, sorted by decreasing `z`-coordinate. -/
  sorted : Array (OpenCorner β × Fin m)
  /-- Fractional-cascaded binary segment tree over `[0, sorted.size)`. -/
  casc : CascadedTree (YKey β) (EnvSeg β)

/-- Space usage of a `ShallowLocator` (array entries plus cascaded tree). -/
@[expose] public def ShallowLocator.size {β : Type*} {m : ℕ} (L : ShallowLocator β m) : ℕ :=
  L.sorted.size + L.casc.size

/-- Build a `ShallowLocator` from a list `Ξ` of 3D open dominance corners. -/
public def ShallowLocator.build {β : Type*} [LinearOrder β] (Ξ : List (OpenCorner β)) :
    ShallowLocator β Ξ.length :=
  let indexed : List (OpenCorner β × Fin Ξ.length) :=
    (List.finRange Ξ.length).map fun i ↦ (Ξ[i], i)
  let sortedList :=
    (mergeSortTimed (fun p : OpenCorner β × Fin Ξ.length ↦ OrderDual.toDual (p.1 2)) indexed).val
  let sorted := sortedList.toArray
  let segs := buildAllSegs sorted
  let tree := segCatalogTree 0 sorted.size segs
  let casc := (CascadedTree.buildTimed tree).val
  ⟨sorted, casc⟩

/-- Query a `ShallowLocator` at `q : Fin 3 → β`, returning `some idx` with `inOpenCorner Ξ[idx] q`
if one exists (else `none`) in `O(log (|Ξ| + 1))` steps. -/
public def ShallowLocator.query {β : Type*} [LinearOrder β] {m : ℕ}
    (L : ShallowLocator β m) (q : Fin 3 → β) : Timed (Option (Fin m)) :=
  let loc := L.casc.locateRoot (liftY (q 1))
  let walk := queryWalk 0 L.sorted.size L.casc.root loc.val (q 0) (q 1) none none
  ⟨checkZCorner L.sorted (q 2) walk.val, loc.steps + walk.steps + 1⟩

/-- **Full specification of `ShallowLocator`**:
1. **Linear space**: `L.size ≤ 9 * Ξ.length + 6`,
2. **Logarithmic query time**: `(L.query q).steps ≤ 3 * Nat.clog 2 (Ξ.length + 1) + 5`,
3. **Soundness**: if `(L.query q).val = some idx`, then `inOpenCorner Ξ[idx] q`,
4. **Completeness**: if `∃ idx, inOpenCorner Ξ[idx] q`, then `(L.query q).val` is `some _`. -/
public theorem ShallowLocator.build_spec {β : Type*} [LinearOrder β]
    (Ξ : List (OpenCorner β)) :
    let L := ShallowLocator.build Ξ
    L.size ≤ 9 * Ξ.length + 6 ∧
      ∀ q : Fin 3 → β,
        let r := L.query q
        r.steps ≤ 3 * Nat.clog 2 (Ξ.length + 1) + 5 ∧
        (∀ idx : Fin Ξ.length, r.val = some idx → inOpenCorner Ξ[idx] q) ∧
        ((∃ idx : Fin Ξ.length, inOpenCorner Ξ[idx] q) → r.val.isSome) := by
  let indexed : List (OpenCorner β × Fin Ξ.length) :=
    (List.finRange Ξ.length).map fun i ↦ (Ξ[i], i)
  have hsort :=
    mergeSortTimed_spec (fun p : OpenCorner β × Fin Ξ.length ↦ OrderDual.toDual (p.1 2)) indexed
  let sortedList :=
    (mergeSortTimed (fun p : OpenCorner β × Fin Ξ.length ↦ OrderDual.toDual (p.1 2)) indexed).val
  let sorted := sortedList.toArray
  have hsorted_sz : sorted.size = Ξ.length := by
    change sortedList.length = Ξ.length
    rw [hsort.1.length_eq]
    simp [indexed]
  have hsorted_mem : ∀ (i : Fin sorted.size), sorted[i].1 = Ξ[sorted[i].2] := by
    intro i
    have hmem : sorted[i] ∈ sortedList := by
      simp [sorted]
    have him := hsort.1.mem_iff.mp hmem
    obtain ⟨j, _, hj⟩ := List.mem_map.mp him
    have h1 : sorted[i].1 = Ξ[j] := congrArg Prod.fst hj.symm
    have h2 : sorted[i].2 = j := congrArg Prod.snd hj.symm
    exact h1.trans (congrArg (fun k : Fin Ξ.length ↦ Ξ[k]) h2.symm)
  have hsorted_cov : ∀ idx : Fin Ξ.length, ∃ i : Fin sorted.size, sorted[i].2 = idx := by
    intro idx
    have him : (Ξ[idx], idx) ∈ indexed := List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩
    have hm := hsort.1.mem_iff.mpr him
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hm
    refine ⟨⟨k, by simpa [sorted] using hk⟩, ?_⟩
    have : sorted[k]'(by simpa [sorted] using hk) = (Ξ[idx], idx) := by simpa [sorted] using hget
    exact congrArg Prod.snd this
  have hsorted_z : ∀ (i j : Fin sorted.size), i.val ≤ j.val → sorted[j].1 2 ≤ sorted[i].1 2 := by
    intro i j hij
    rcases eq_or_lt_of_le hij with heq | hlt
    · have : i = j := Fin.ext heq; subst this; exact le_rfl
    · have hpw := List.pairwise_iff_getElem.mp hsort.2.1
      have hle := hpw i.val j.val (by simpa [sorted] using i.isLt)
        (by simpa [sorted] using j.isLt) hlt
      exact OrderDual.toDual_le_toDual.mp (by simpa [sorted] using hle)
  let segs := buildAllSegs sorted
  obtain ⟨hsegs_len, hsegs_bd, _, _, _⟩ := buildAllSegs_spec sorted
  have hsegs_len' : segs.length ≤ 2 * sorted.size + 1 := hsegs_len
  let tree := segCatalogTree 0 sorted.size segs
  obtain ⟨hT_sz, hT_sort⟩ := segCatalogTree_spec sorted.size 0 sorted.size segs (Nat.sub_zero _)
    fun e he ↦ (hsegs_bd e he).1
  have hT_sz' : tree.totalOrigSize ≤ segs.length := hT_sz
  obtain ⟨hc_sz, _, _, hc_val, hc_loc⟩ := CascadedTree.buildTimed_spec tree hT_sort
  have hT_bound : tree.totalOrigSize ≤ 2 * Ξ.length + 1 := by omega
  refine ⟨?_, ?_⟩
  · dsimp only [ShallowLocator.build, ShallowLocator.size]
    change sorted.size + (CascadedTree.buildTimed tree).val.size ≤ 9 * Ξ.length + 6
    omega
  · intro q
    obtain ⟨hloc_pos, hloc_st⟩ := hc_loc (liftY (q 1))
    obtain ⟨hw_lo, hw_hi, hw_neg, hw_pos, hw_st⟩ :=
      queryWalk_spec sorted (q 0) (q 1) sorted.size 0 sorted.size segs
        (CascadedTree.buildTimed tree).val.root
        ((CascadedTree.buildTimed tree).val.locateRoot (liftY (q 1))).val
        none none (Nat.sub_zero _) (Nat.zero_le _) le_rfl (fun _ h ↦ h) hc_val hloc_pos
        (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
        (fun _ _ _ _ he _ _ _ _ ↦ Or.inl he) (fun _ hj ↦ by omega) (fun h ↦ by omega)
    let loc := (CascadedTree.buildTimed tree).val.locateRoot (liftY (q 1))
    let walk := queryWalk 0 sorted.size (CascadedTree.buildTimed tree).val.root loc.val
      (q 0) (q 1) none none
    refine ⟨?_, ?_, ?_⟩
    · -- Step count bound: `loc.steps + walk.steps + 1 ≤ 3 * Nat.clog 2 (Ξ.length + 1) + 5`.
      have hclog_tree : Nat.clog 2 (tree.totalOrigSize + 1) ≤ Nat.clog 2 (Ξ.length + 1) + 2 := by
        have h1 : tree.totalOrigSize + 1 ≤ 4 * (Ξ.length + 1) := by omega
        have h2 := Nat.clog_mono_right 2 h1
        have hpow : 4 * (Ξ.length + 1) ≤ 2 ^ (Nat.clog 2 (Ξ.length + 1) + 2) := by
          have hp := Nat.le_pow_clog (b := 2) (by decide) (Ξ.length + 1)
          rw [pow_add]; norm_num; omega
        have h3 := (Nat.clog_le_iff_le_pow (by decide)).mpr hpow
        omega
      have hloc_st' : loc.steps ≤ Nat.clog 2 (tree.totalOrigSize + 1) + 1 := hloc_st
      have hw_st' : walk.steps ≤ 2 * Nat.clog 2 (sorted.size + 1) + 1 := hw_st
      rw [hsorted_sz] at hw_st'
      change loc.steps + walk.steps + 1 ≤ 3 * Nat.clog 2 (Ξ.length + 1) + 5
      omega
    · -- Soundness: if `query q = some idx`, then `inOpenCorner Ξ[idx] q`.
      intro idx hEq
      change checkZCorner sorted (q 2) walk.val = some idx at hEq
      dsimp only [checkZCorner] at hEq
      cases hget : sorted[walk.val]? with
      | none => rw [hget] at hEq; cases hEq
      | some p =>
        rw [hget] at hEq
        dsimp only at hEq
        split_ifs at hEq with hq2
        injection hEq with hp2
        have hw_lt : walk.val < sorted.size := by
          by_contra hge
          rw [Array.getElem?_eq_none (not_lt.mp hge)] at hget; cases hget
        have hp_eq : p = sorted[walk.val] := by
          rw [Array.getElem?_eq_getElem hw_lt] at hget; injection hget with h; exact h.symm
        have hxy := (liftY_lt_xEnv0_iff sorted (walk.val + 1) (q 0) (q 1)).mp (hw_pos hw_lt)
        obtain ⟨i, hi_lt, hq0, hq1⟩ := hxy
        have hi_eq : i.val = walk.val := by
          by_contra hne
          have hi_lt' : i.val < walk.val := by omega
          have hlt_env : liftY (q 0) < xEnv0 sorted (i.val + 1) (q 1) :=
            (liftY_lt_xEnv0_iff sorted (i.val + 1) (q 0) (q 1)).mpr
              ⟨i, Nat.lt_succ_self i.val, hq0, hq1⟩
          exact hw_neg i.val hi_lt' hlt_env
        let jw : Fin sorted.size := ⟨walk.val, hw_lt⟩
        have hi_fin : i = jw := Fin.ext hi_eq
        have hp_is : p.1 = Ξ[idx] := by
          have h1 : p.1 = Ξ[sorted[jw].2] :=
            (congrArg Prod.fst hp_eq).trans (hsorted_mem jw)
          have h2 : sorted[jw].2 = idx :=
            (congrArg Prod.snd hp_eq).symm.trans hp2
          exact h1.trans (congrArg (fun k : Fin Ξ.length ↦ Ξ[k]) h2)
        have hpi : p = sorted[i] :=
          hp_eq.trans (congrArg (fun k : Fin sorted.size ↦ sorted[k]) hi_fin.symm)
        rw [← hp_is]
        intro ax
        rcases (show ax = 0 ∨ ax = 1 ∨ ax = 2 by fin_cases ax <;> decide) with
          rfl | rfl | rfl
        · exact hpi.symm ▸ hq0
        · exact hpi.symm ▸ hq1
        · exact hq2
    · -- Completeness: if `∃ idx, inOpenCorner Ξ[idx] q`, then `walk.val < sorted.size` and
      -- `q 2 < sorted[walk.val].1 2`!
      rintro ⟨idx, hidx⟩
      obtain ⟨i, hi_idx⟩ := hsorted_cov idx
      have hi_in : inOpenCorner sorted[i].1 q := by
        have hEq : sorted[i].1 = Ξ[idx] :=
          (hsorted_mem i).trans (congrArg (fun k : Fin Ξ.length ↦ Ξ[k]) hi_idx)
        exact hEq.symm ▸ hidx
      have hlt_i : liftY (q 0) < xEnv0 sorted (i.val + 1) (q 1) :=
        (liftY_lt_xEnv0_iff sorted (i.val + 1) (q 0) (q 1)).mpr
          ⟨i, Nat.lt_succ_self i.val, hi_in 0, hi_in 1⟩
      have hw_le_i : walk.val ≤ i.val := by
        by_contra hgt; push Not at hgt
        exact hw_neg i.val hgt hlt_i
      have hw_lt : walk.val < sorted.size := lt_of_le_of_lt hw_le_i i.isLt
      have hz_ge : sorted[i].1 2 ≤ sorted[walk.val].1 2 :=
        hsorted_z ⟨walk.val, hw_lt⟩ i hw_le_i
      have hq2 : (q 2 : WithTop β) < sorted[walk.val].1 2 := lt_of_lt_of_le (hi_in 2) hz_ge
      change (checkZCorner sorted (q 2) walk.val).isSome
      dsimp only [checkZCorner]
      rw [Array.getElem?_eq_getElem hw_lt]
      simp only [hq2, ↓reduceIte, Option.isSome_some]

end Papers.arxiv_2603_11898
