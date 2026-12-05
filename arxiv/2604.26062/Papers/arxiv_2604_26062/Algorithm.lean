module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Deng, Samuel McCauley, Aidin
   Niaparast, Helia Niaparast, Bennett Ptak, Shirel Quintanilla, Shikha Singh, Nathan Vosburg,
   "Incremental Strongly Connected Components with Predictions", arXiv:2604.26062,
   https://arxiv.org/abs/2604.26062. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2604_26062.NodeLabel
public import Papers.arxiv_2604_26062.OfflineTree
public import Papers.arxiv_2604_26062.Predictions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Learned Incremental SCC Algorithm and Correctness Proofs

This module formalizes the Learned IncSCC data structure from Section 3.1 and its
correctness proofs from Section 5 of *Incremental Strongly Connected Components with
Predictions* (`arXiv:2604.26062`):

- `LearnedIncSCCState`: maintains the current step `step`, updated prediction `pred`,
  root-to-leaf path `path : List (SubproblemNode V m)`, Node Label Data Structure `labels`,
  and exact cumulative work counter `totalWork`.
- `LearnedIncSCC.init`, `LearnedIncSCC.insertEdge`, `LearnedIncSCC.run`,
  `LearnedIncSCC.query`: executable incremental operations implementing the walk-back
  rebuild procedure, child-edge inheritance, leaf SCC merging, and $O(1)$ label queries.
- `correct_rebuild_necessary` (Lemma 5.2, `lem:correct_rebuild_necessary`): for any
  un-rebuilt subproblem on the maintained path at time $t$, combining-time membership is
  preserved from $\hat{\sigma}_{t-1}$ to $\hat{\sigma}_t$ (and the stored `SubproblemNode`
  itself remains identical).
- `run_path_eq_offlineNode`: full path-equivalence invariant linking the online algorithm's
  lazily maintained path to `offlineNode` on $\hat{\sigma}_t$.
- `union_find_correct` (Lemma 5.3, `lem:union-find-correct`): at every time $t \in
  \{0, \dots, m\}$ (including $t = m$), $L[u] = L[v]$ iff $u$ and $v$ lie in the same SCC
  of $G_t$.
-/

public section

namespace Papers.arxiv_2604_26062

/-! ### Path building and walk-back helpers -/

/-- Recursively build a root-to-leaf suffix of `SubproblemNode`s starting from `cur` toward
time `target`, inheriting `leftEdges`/`rightEdges` and `rep`/`rightRep` from each parent
without recomputation (Section 3.1). -/
def buildPathFrom {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) : ℕ → SubproblemNode V m → ℕ → List (SubproblemNode V m)
  | 0, cur, _ => [cur]
  | fuel + 1, cur, target =>
    if 2 ≤ cur.interval.width then
      let next := if target ≤ cur.interval.mid then buildLeftChild σ π cur
                  else buildRightChild σ π cur
      cur :: buildPathFrom σ π fuel next target
    else [cur]

private theorem buildPathFrom_map_interval {V : Type*} {m : ℕ} [DecidableEq V]
    (σ : Fin m → V × V) (π : Equiv.Perm (Fin m)) :
    ∀ (fuel : ℕ) (cur : SubproblemNode V m) (target : ℕ),
      (buildPathFrom σ π fuel cur target).map SubproblemNode.interval =
        descendPathAux fuel cur.interval target
  | 0, cur, target => by simp [buildPathFrom]
  | fuel + 1, cur, target => by
    rw [descendPathAux_succ]
    by_cases hw : 2 ≤ cur.interval.width
    · by_cases ht : target ≤ cur.interval.mid
      · simp only [buildPathFrom, hw, ht, ↓reduceIte, List.map_cons]
        congr 1
        simpa [buildLeftChild_interval] using
          buildPathFrom_map_interval σ π fuel (buildLeftChild σ π cur) target
      · simp only [buildPathFrom, hw, ht, ↓reduceIte, List.map_cons]
        congr 1
        simpa [buildRightChild_interval] using
          buildPathFrom_map_interval σ π fuel (buildRightChild σ π cur) target
    · simp [buildPathFrom, hw]

/-- Length of `buildPathFrom` equals length of `descendPathAux`. -/
theorem buildPathFrom_length {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) (fuel : ℕ) (cur : SubproblemNode V m) (target : ℕ) :
    (buildPathFrom σ π fuel cur target).length =
      (descendPathAux fuel cur.interval target).length := by
  rw [← List.length_map (f := SubproblemNode.interval), buildPathFrom_map_interval]

/-- Element `k` of `buildPathFrom` equals `descendNode σ π k cur target`. -/
theorem buildPathFrom_getElem {V : Type*} {m : ℕ} [DecidableEq V] (σ : Fin m → V × V)
    (π : Equiv.Perm (Fin m)) :
    ∀ (fuel : ℕ) (cur : SubproblemNode V m) (target k : ℕ)
      (hk : k < (buildPathFrom σ π fuel cur target).length),
      (buildPathFrom σ π fuel cur target)[k] = descendNode σ π k cur target
  | 0, cur, _, k, hk => by
    simp only [buildPathFrom, List.length_singleton] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [buildPathFrom]
  | fuel + 1, cur, target, k, hk => by
    by_cases hw : 2 ≤ cur.interval.width
    · by_cases ht : target ≤ cur.interval.mid
      · have heq : buildPathFrom σ π (fuel + 1) cur target =
            cur :: buildPathFrom σ π fuel (buildLeftChild σ π cur) target := by
          simp [buildPathFrom, hw, ht]
        simp only [heq] at hk ⊢
        cases k with
        | zero => simp
        | succ k' =>
          simp only [List.length_cons] at hk
          simp only [List.getElem_cons_succ, descendNode_succ, ht, ↓reduceIte]
          exact buildPathFrom_getElem σ π fuel (buildLeftChild σ π cur) target k' (by omega)
      · have heq : buildPathFrom σ π (fuel + 1) cur target =
            cur :: buildPathFrom σ π fuel (buildRightChild σ π cur) target := by
          simp [buildPathFrom, hw, ht]
        simp only [heq] at hk ⊢
        cases k with
        | zero => simp
        | succ k' =>
          simp only [List.length_cons] at hk
          simp only [List.getElem_cons_succ, descendNode_succ, ht, ↓reduceIte]
          exact buildPathFrom_getElem σ π fuel (buildRightChild σ π cur) target k' (by omega)
    · have heq : buildPathFrom σ π (fuel + 1) cur target = [cur] := by
        simp [buildPathFrom, hw]
      simp only [heq, List.length_singleton] at hk ⊢
      have hk0 : k = 0 := by omega
      subst hk0
      simp

/-- Walk backwards from the end of `path` to find the deepest index `d` whose subproblem
interval contains `tHat` (Section 3.1). -/
def walkBackDepthAux {V : Type*} {m : ℕ} (path : List (SubproblemNode V m)) (tHat : ℕ) :
    ℕ → ℕ
  | 0 => 0
  | d + 1 =>
    if h : d + 1 < path.length then
      if (path[d + 1]'h).interval.inInterval tHat then d + 1
      else walkBackDepthAux path tHat d
    else walkBackDepthAux path tHat d

/-- Walk backwards along `path` to find the deepest index `d` containing `tHat`. -/
def walkBackDepth {V : Type*} {m : ℕ} (path : List (SubproblemNode V m)) (tHat : ℕ) : ℕ :=
  walkBackDepthAux path tHat (path.length - 1)

private theorem walkBackDepthAux_eq {V : Type*} {m : ℕ} (path : List (SubproblemNode V m))
    (tHat d_star : ℕ) (hd_lt : d_star < path.length)
    (h_in : (path[d_star]'hd_lt).interval.inInterval tHat)
    (h_not : ∀ j, d_star < j → ∀ (hj : j < path.length), ¬ (path[j]'hj).interval.inInterval tHat) :
    ∀ k, d_star ≤ k → walkBackDepthAux path tHat k = d_star
  | 0, hk => by
    have h0 : d_star = 0 := by omega
    subst h0
    rfl
  | k + 1, hk => by
    unfold walkBackDepthAux
    by_cases hkl : k + 1 < path.length
    · simp only [hkl, ↓reduceDIte]
      by_cases heq : k + 1 = d_star
      · subst heq
        simp only [h_in, ↓reduceIte]
      · have hgt : d_star < k + 1 := by omega
        have hno : ¬ (path[k + 1]'hkl).interval.inInterval tHat := h_not (k + 1) hgt hkl
        simp only [hno, ↓reduceIte]
        exact walkBackDepthAux_eq path tHat d_star hd_lt h_in h_not k (by omega)
    · simp only [hkl, ↓reduceDIte]
      exact walkBackDepthAux_eq path tHat d_star hd_lt h_in h_not k (by omega)

/-- On any path whose intervals equal `pathTo m t₁`, `walkBackDepth path t₂` computes
exactly `lcaDepth m t₁ t₂`. -/
theorem walkBackDepth_eq_lcaDepth {V : Type*} {m : ℕ} (path : List (SubproblemNode V m))
    {t₁ t₂ : ℕ} (h1p : 1 ≤ t₁) (h₁ : t₁ ≤ m) (h2p : 1 ≤ t₂) (h₂ : t₂ ≤ m)
    (hlen : path.length = (pathTo m t₁).length)
    (hint : ∀ j (hj : j < path.length), (path[j]'hj).interval = (pathTo m t₁)[j]'(hlen ▸ hj)) :
    walkBackDepth path t₂ = lcaDepth m t₁ t₂ := by
  obtain ⟨hd1, _, _, _, hpre, _, hbelow⟩ := lca_spec h1p h₁ h2p h₂
  obtain ⟨_, _, _, _, hin⟩ := hpre (lcaDepth m t₁ t₂) le_rfl
  have hd_lt : lcaDepth m t₁ t₂ < path.length := hlen ▸ hd1
  apply walkBackDepthAux_eq path t₂ (lcaDepth m t₁ t₂) hd_lt
  · rw [hint _ hd_lt]; exact hin
  · intro j hj hjl
    rw [hint j hjl]
    exact hbelow j hj (hlen ▸ hjl)
  · omega

/-- Determine the exact rebuild start depth from the currently maintained `path`,
step `t : Fin m`, and current predicted arrival time `tHat`. -/
def computeStartDepth {V : Type*} {m : ℕ} (path : List (SubproblemNode V m)) (t : Fin m)
    (tHat : ℕ) : ℕ :=
  if t.val = 0 then
    if tHat = 1 then path.length
    else walkBackDepth path tHat
  else
    let d := walkBackDepth path tHat
    if h : d < path.length then
      if (path[d]'h).interval.mid = t.val then d + 1 else d
    else d

private theorem path_congr {V : Type*} {m a b : ℕ} (path : List (SubproblemNode V m))
    (hab : a = b) (hlen : path.length = (pathTo m a).length)
    (hint : ∀ j (hj : j < path.length),
      (path[j]'hj).interval = (pathTo m a)[j]'(hlen ▸ hj)) :
    ∃ hlen' : path.length = (pathTo m b).length,
      ∀ j (hj : j < path.length),
        (path[j]'hj).interval = (pathTo m b)[j]'(hlen' ▸ hj) := by
  subst hab
  exact ⟨hlen, hint⟩

/-- Exact equivalence between the walk-back `computeStartDepth` executed on `st.path` and
the analytical `buildStartDepth π₀ t`. -/
theorem computeStartDepth_eq_buildStartDepth {V : Type*} {m : ℕ}
    (path : List (SubproblemNode V m)) (π₀ : Equiv.Perm (Fin m)) (t : Fin m)
    (hlen : path.length = (pathTo m (max t.val 1)).length)
    (hint : ∀ j (hj : j < path.length),
      (path[j]'hj).interval = (pathTo m (max t.val 1))[j]'(hlen ▸ hj)) :
    computeStartDepth path t (predictedArrival π₀ t) = buildStartDepth π₀ t := by
  unfold computeStartDepth
  dsimp only
  have ht_ge : truePos t ≤ predictedArrival π₀ t := truePos_le_predictedArrival π₀ t
  have ht_pos : 1 ≤ predictedArrival π₀ t := le_trans (truePos_pos t) ht_ge
  have ht_le : predictedArrival π₀ t ≤ m := predictedArrival_le π₀ t
  by_cases ht0 : t.val = 0
  · simp only [ht0, ↓reduceIte]
    obtain ⟨hlen1, hint1⟩ := path_congr path (by omega : max t.val 1 = 1) hlen hint
    by_cases h1 : predictedArrival π₀ t = 1
    · rw [buildStartDepth_zero_exact π₀ ht0 h1]
      simp only [h1, ↓reduceIte]; exact hlen1
    · rw [buildStartDepth_zero_ne π₀ ht0 h1]
      simp only [h1, ↓reduceIte]
      exact walkBackDepth_eq_lcaDepth path le_rfl (by omega) ht_pos ht_le hlen1 hint1
  · simp only [ht0, ↓reduceIte]
    obtain ⟨hlen1, hint1⟩ := path_congr path (by omega : max t.val 1 = t.val) hlen hint
    have hs_eq : truePos t - 1 = t.val := by rw [truePos_eq_val_add_one]; omega
    have h1p : 1 ≤ t.val := by omega
    have htm : t.val ≤ m := by omega
    have hsm : truePos t ≤ m := truePos_le t
    have hwb : walkBackDepth path (predictedArrival π₀ t) =
        lcaDepth m t.val (predictedArrival π₀ t) :=
      walkBackDepth_eq_lcaDepth path h1p htm ht_pos ht_le hlen1 hint1
    rw [hwb]
    obtain ⟨hd_q, _, heqQ, _, hpreQ, _, hbelowQ⟩ :=
      lca_spec (m := m) (t₁ := t.val) (t₂ := predictedArrival π₀ t) h1p htm (by omega) ht_le
    obtain ⟨hd_p, _, heqP1, _, hpreP, _, _⟩ :=
      lca_spec (m := m) (t₁ := t.val) (t₂ := truePos t) h1p htm (by omega) hsm
    have hPmid : (lca m t.val (truePos t)).mid = t.val := by
      have := lca_pred_mid (m := m) (t := truePos t) (by rw [truePos_eq_val_add_one]; omega) hsm
      simpa [hs_eq] using this
    have hd_lt : lcaDepth m t.val (predictedArrival π₀ t) < path.length := hlen1 ▸ hd_q
    simp only [hd_lt, ↓reduceDIte, hint1 _ hd_lt, heqQ]
    by_cases hle_r : predictedArrival π₀ t ≤ (lca m t.val (truePos t)).r
    · rw [buildStartDepth_pos_le π₀ ht0 hle_r]
      have hP_in_tHat : (lca m t.val (truePos t)).inInterval (predictedArrival π₀ t) := by
        obtain ⟨_, _, _, hin1, _⟩ := hpreP (lcaDepth m t.val (truePos t)) le_rfl
        rw [heqP1] at hin1
        rw [Subproblem.inInterval_iff_of_pos (by omega)] at hin1 ⊢
        exact ⟨by omega, hle_r⟩
      have hd_eq : lcaDepth m t.val (predictedArrival π₀ t) = lcaDepth m t.val (truePos t) := by
        apply le_antisymm
        · by_contra hgt
          push Not at hgt
          have hr_le :=
            pathTo_r_le_lca_mid h1p htm hsm (by rw [truePos_eq_val_add_one]; omega) hgt hd_q
          obtain ⟨_, _, _, _, hinQ⟩ := hpreQ (lcaDepth m t.val (predictedArrival π₀ t)) le_rfl
          have hcl := Subproblem.inInterval_imp_closed hinQ
          rw [truePos_eq_val_add_one] at ht_ge
          omega
        · by_contra hlt
          push Not at hlt
          exact hbelowQ (lcaDepth m t.val (truePos t)) hlt hd_p (heqP1 ▸ hP_in_tHat)
      have hQ_eq_P : lca m t.val (predictedArrival π₀ t) = lca m t.val (truePos t) := by
        rw [← heqQ, ← heqP1]
        congr 1
      rw [hQ_eq_P, hPmid, hd_eq]
      simp
    · rw [buildStartDepth_pos_gt π₀ ht0 hle_r]
      have hlt_d :
          lcaDepth m (truePos t) (predictedArrival π₀ t) < lcaDepth m t.val (truePos t) := by
        have := lcaDepth_lt_of_gt_r (m := m) (s := truePos t) (tHat := predictedArrival π₀ t)
          (by rw [truePos_eq_val_add_one]; omega) hsm ht_le
          (by simpa [hs_eq] using Nat.lt_of_not_ge hle_r)
        simpa [hs_eq] using this
      obtain ⟨_, _, heqA, _, hpreA, hsplitA, hbelowA⟩ :=
        lca_spec (m := m) (t₁ := truePos t) (t₂ := predictedArrival π₀ t)
          (by omega) hsm (by omega) ht_le
      have hA_eq : (pathTo m t.val)[lcaDepth m (truePos t) (predictedArrival π₀ t)]'(by omega) =
          lca m (truePos t) (predictedArrival π₀ t) := by
        obtain ⟨_, _, hsame, _, _⟩ :=
          hpreP (lcaDepth m (truePos t) (predictedArrival π₀ t)) (by omega)
        rw [hsame, heqA]
      have hd_eq : lcaDepth m t.val (predictedArrival π₀ t) =
          lcaDepth m (truePos t) (predictedArrival π₀ t) := by
        apply le_antisymm
        · by_contra hgt
          push Not at hgt
          by_cases hle_p : lcaDepth m t.val (predictedArrival π₀ t) ≤ lcaDepth m t.val (truePos t)
          · obtain ⟨_, _, hsame, _, _⟩ := hpreP (lcaDepth m t.val (predictedArrival π₀ t)) hle_p
            obtain ⟨_, _, _, _, hinQ⟩ := hpreQ (lcaDepth m t.val (predictedArrival π₀ t)) le_rfl
            rw [hsame] at hinQ
            exact hbelowA (lcaDepth m t.val (predictedArrival π₀ t)) hgt (by omega) hinQ
          · have hr_le :=
              pathTo_r_le_lca_mid h1p htm hsm (by rw [truePos_eq_val_add_one]; omega)
                (by omega) hd_q
            obtain ⟨_, _, _, _, hinQ⟩ := hpreQ (lcaDepth m t.val (predictedArrival π₀ t)) le_rfl
            have hcl := Subproblem.inInterval_imp_closed hinQ
            rw [truePos_eq_val_add_one] at ht_ge
            omega
        · by_contra hlt
          push Not at hlt
          obtain ⟨_, _, _, _, hinA⟩ := hpreA (lcaDepth m (truePos t) (predictedArrival π₀ t)) le_rfl
          rw [heqA, ← hA_eq] at hinA
          exact hbelowQ (lcaDepth m (truePos t) (predictedArrival π₀ t)) hlt (by omega) hinA
      have hQ_eq_A : lca m t.val (predictedArrival π₀ t) =
          lca m (truePos t) (predictedArrival π₀ t) := by
        rw [← heqQ, ← hA_eq]
        congr 1
      have hQmid_ne : (lca m (truePos t) (predictedArrival π₀ t)).mid ≠ t.val := by
        have hlt_st : truePos t < predictedArrival π₀ t := by
          obtain ⟨_, _, _, _, hinP2⟩ := hpreP (lcaDepth m t.val (truePos t)) le_rfl
          rw [heqP1] at hinP2
          have := (Subproblem.inInterval_imp_closed hinP2).2
          omega
        have hmid := (hsplitA hlt_st).2.1
        rw [truePos_eq_val_add_one] at hmid
        omega
      rw [hQ_eq_A, hd_eq]
      simp [hQmid_ne]

/-! ### Learned IncSCC Data Structure (Section 3.1) -/

/-- State of the Learned IncSCC data structure (Section 3.1). -/
structure LearnedIncSCCState {V : Type*} {m : ℕ} (σ : Fin m → V × V) where
  /-- Number of edges inserted so far ($0 \le \mathrm{step} \le m$). -/
  step : ℕ
  /-- Current updated prediction $\hat{\sigma}_{\mathrm{step}}$. -/
  pred : Equiv.Perm (Fin m)
  /-- Lazily maintained root-to-leaf path of subproblems for time `max step 1`. -/
  path : List (SubproblemNode V m)
  /-- Node Label Data Structure answering SCC queries in $O(1)$ time. -/
  labels : NodeLabelState V
  /-- Exact cumulative work across initialization, prediction shifts, walk-backs,
  subproblem builds, and node label merges. -/
  totalWork : ℕ

namespace LearnedIncSCC

/-- Initialize Learned IncSCC before any edges arrive ($t = 0$, Section 3.1). -/
def init {V : Type*} {m : ℕ} [Fintype V] [DecidableEq V] (σ : Fin m → V × V)
    (π₀ : Equiv.Perm (Fin m)) : LearnedIncSCCState σ :=
  if m = 0 then
    { step := 0
      pred := π₀
      path := []
      labels := NodeLabelState.init V
      totalWork := Fintype.card V }
  else
    let initPath := buildPathFrom σ π₀ m (buildRoot σ π₀) 1
    let initBuildWork := (initPath.map SubproblemNode.buildWork).sum
    { step := 0
      pred := π₀
      path := initPath
      labels := NodeLabelState.init V
      totalWork := Fintype.card V + initBuildWork }

/-- Insert edge `t : Fin m` (1-indexed time $s = t + 1$) into Learned IncSCC (Section 3.1). -/
def insertEdge {V : Type*} {m : ℕ} [DecidableEq V] {σ : Fin m → V × V}
    (st : LearnedIncSCCState σ) (t : Fin m) : LearnedIncSCCState σ :=
  let s := truePos t
  let tHat := predPos st.pred t
  let pred' := updateStep st.pred t
  let predWork := tHat - s + 1
  let walkWork := Nat.clog 2 m + 1
  let dStart := computeStartDepth st.path t tHat
  let newSuffix : List (SubproblemNode V m) :=
    if dStart = 0 then
      buildPathFrom σ pred' m (buildRoot σ pred') s
    else if h : dStart - 1 < st.path.length then
      if dStart < (pathTo m s).length then
        let parent := st.path[dStart - 1]'h
        let startNode :=
          if s ≤ parent.interval.mid then buildLeftChild σ pred' parent
          else buildRightChild σ pred' parent
        buildPathFrom σ pred' m startNode s
      else []
    else []
  let newPath :=
    if dStart = 0 then newSuffix
    else if dStart < (pathTo m s).length then st.path.take dStart ++ newSuffix
    else st.path
  let buildWork := (newSuffix.map SubproblemNode.buildWork).sum
  let leafComps : List (List V) :=
    match newPath.getLast? with
    | some leaf => leaf.sccList
    | none => []
  let (labels', mergeWork) := st.labels.mergeSCCs leafComps
  { step := st.step + 1
    pred := pred'
    path := newPath
    labels := labels'
    totalWork := st.totalWork + predWork + walkWork + buildWork + mergeWork }

/-- Execute Learned IncSCC from initialization through the first `k` edge insertions. -/
def run {V : Type*} {m : ℕ} [Fintype V] [DecidableEq V] (σ : Fin m → V × V)
    (π₀ : Equiv.Perm (Fin m)) : ℕ → LearnedIncSCCState σ
  | 0 => init σ π₀
  | k + 1 =>
    if h : k < m then insertEdge (run σ π₀ k) ⟨k, h⟩
    else run σ π₀ k

/-- Constant-time ($O(1)$) SCC query on Learned IncSCC (exact cost `1`). -/
def query {V : Type*} {m : ℕ} [DecidableEq V] {σ : Fin m → V × V}
    (st : LearnedIncSCCState σ) (u v : V) : Bool :=
  st.labels.query u v

/-- Exact operation cost of `query` is `1` ($O(1)$). -/
def queryCost : ℕ := 1

/-- `queryCost` equals `1`. -/
@[simp] theorem queryCost_eq : queryCost = 1 := by
  unfold queryCost; rfl

/-- Initial label state equals `NodeLabelState.init V`. -/
@[simp] theorem init_labels {V : Type*} {m : ℕ} [Fintype V] [DecidableEq V]
    (σ : Fin m → V × V) (π₀ : Equiv.Perm (Fin m)) :
    (init σ π₀).labels = NodeLabelState.init V := by
  unfold init
  split_ifs <;> rfl

/-- `query` returns `true` iff `st.labels.label u = st.labels.label v`. -/
@[simp] theorem query_eq_true {V : Type*} {m : ℕ} [DecidableEq V] {σ : Fin m → V × V}
    (st : LearnedIncSCCState σ) (u v : V) :
    query st u v = true ↔ st.labels.label u = st.labels.label v :=
  NodeLabelState.query_eq_true st.labels u v

/-- Base case: `run σ π₀ 0 = init σ π₀`. -/
@[simp] theorem run_zero {V : Type*} {m : ℕ} [Fintype V] [DecidableEq V]
    (σ : Fin m → V × V) (π₀ : Equiv.Perm (Fin m)) :
    run σ π₀ 0 = init σ π₀ := by
  unfold run; rfl

/-- Step equation for `run` when `k < m`. -/
theorem run_succ_of_lt {V : Type*} {m : ℕ} [Fintype V] [DecidableEq V]
    (σ : Fin m → V × V) (π₀ : Equiv.Perm (Fin m)) {k : ℕ} (hk : k < m) :
    run σ π₀ (k + 1) = insertEdge (run σ π₀ k) ⟨k, hk⟩ := by
  simp [run, hk]

/-- The prediction stored in `run σ π₀ k` is always `updatedPred π₀ k`. -/
theorem run_pred {V : Type*} {m : ℕ} [Fintype V] [DecidableEq V]
    (σ : Fin m → V × V) (π₀ : Equiv.Perm (Fin m)) :
    ∀ k : ℕ, (run σ π₀ k).pred = updatedPred π₀ k
  | 0 => by
    rw [run_zero, updatedPred_zero]
    unfold init
    split_ifs <;> rfl
  | k + 1 => by
    by_cases hkm : k < m
    · rw [run_succ_of_lt σ π₀ hkm, updatedPred_succ_of_lt π₀ hkm]
      unfold insertEdge
      dsimp only
      rw [run_pred σ π₀ k]
    · simp only [run, hkm, ↓reduceDIte]
      rw [updatedPred_succ_of_ge π₀ hkm]
      exact run_pred σ π₀ k

/-- The Node Label state in `run σ π₀ k` always satisfies `NodeLabelState.IsValid`. -/
theorem run_labels_isValid {V : Type*} {m : ℕ} [Fintype V] [DecidableEq V]
    (σ : Fin m → V × V) (π₀ : Equiv.Perm (Fin m)) :
    ∀ k : ℕ, (run σ π₀ k).labels.IsValid
  | 0 => by
    rw [run_zero]
    unfold init
    split_ifs <;> exact NodeLabelState.isValid_init V
  | k + 1 => by
    by_cases hkm : k < m
    · rw [run_succ_of_lt σ π₀ hkm]
      unfold insertEdge
      dsimp only
      exact NodeLabelState.isValid_mergeSCCs _ _ (run_labels_isValid σ π₀ k)
    · simp only [run, hkm, ↓reduceDIte]
      exact run_labels_isValid σ π₀ k

/-! ### Lemma 5.2 (`lem:correct_rebuild_necessary`) and Path Equivalence Invariant -/

/-- Structural preservation lemma underlying Lemma 5.2: for every depth `j < buildStartDepth π₀ t`
on `pathTo m (truePos t)` when `predictedArrival π₀ t ≠ truePos t`, the endpoints and
threshold of the un-rebuilt subproblem `I_j` lie outside `{truePos t, ..., tHat}`. -/
theorem unbuilt_node_bounds {m : ℕ} (π₀ : Equiv.Perm (Fin m)) (t : Fin m) {j : ℕ}
    (hj_lt : j < buildStartDepth π₀ t) (hj_len : j < (pathTo m (truePos t)).length)
    (hneq : predictedArrival π₀ t ≠ truePos t) :
    let s := truePos t
    let tHat := predictedArrival π₀ t
    let I := (pathTo m s)[j]'hj_len
    I.l ≤ t.val ∧ tHat ≤ I.r ∧
      (I.threshold ≤ t.val ∨ tHat ≤ I.threshold) ∧
      ∃ (hj_prev : j < (pathTo m (max t.val 1)).length),
        (pathTo m (max t.val 1))[j]'hj_prev = I := by
  dsimp only
  set s := truePos t
  set tHat := predictedArrival π₀ t
  have hs_def : truePos t = s := rfl
  have htHat_def : predictedArrival π₀ t = tHat := rfl
  have hsm : s ≤ m := truePos_le t
  have ht_ge : s ≤ tHat := truePos_le_predictedArrival π₀ t
  have ht_le : tHat ≤ m := predictedArrival_le π₀ t
  by_cases ht0 : t.val = 0
  · have hs1 : s = 1 := by rw [← hs_def, truePos_eq_val_add_one, ht0]
    have hne1 : tHat ≠ 1 := by omega
    rw [buildStartDepth_zero_ne π₀ ht0 hne1, htHat_def] at hj_lt
    have hmax : max t.val 1 = 1 := by omega
    have hlen_prev : j < (pathTo m (max t.val 1)).length := by simpa [hmax, hs1] using hj_len
    obtain ⟨hd1, _, _, _, hpre, _, _⟩ :=
      lca_spec (m := m) (t₁ := 1) (t₂ := tHat) le_rfl (by omega) (by omega) ht_le
    obtain ⟨_, _, _, hin1, hin2⟩ := hpre j (by omega)
    have hI_eq : (pathTo m s)[j]'hj_len = (pathTo m 1)[j]'(by omega) := by simp [hs1]
    rw [hI_eq]
    have hl0 : ((pathTo m 1)[j]'(by omega)).l = 0 := by
      rw [Subproblem.inInterval_iff_of_pos (by omega)] at hin1
      omega
    have hr_ge : tHat ≤ ((pathTo m 1)[j]'(by omega)).r :=
      (Subproblem.inInterval_imp_closed hin2).2
    have hhw : 2 ≤ ((pathTo m 1)[j]'(by omega)).width :=
      (pathTo_step (m := m) (t := 1) (k := j) (by omega)).1
    have hthresh : ((pathTo m 1)[j]'(by omega)).threshold = ((pathTo m 1)[j]'(by omega)).mid :=
      Subproblem.threshold_of_two_le hhw
    have hout := pathTo_mid_outside_of_lt_lcaDepth (m := m) (t₁ := 1) (t₂ := tHat)
      le_rfl (by omega) (by omega) ht_le hj_lt (by omega)
    refine ⟨by omega, hr_ge, ?_, hlen_prev, by simp [hmax]⟩
    rw [hthresh]
    rcases hout with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr h2
    · exact Or.inl (by omega)
  · have hmax : max t.val 1 = t.val := by omega
    have hs_val : s = t.val + 1 := rfl
    have hs_pred : s - 1 = t.val := by omega
    have h1p : 1 ≤ t.val := by omega
    have htm : t.val ≤ m := by omega
    obtain ⟨_, hd2_p, _, heqP2, hpreP, hsplitP, _⟩ :=
      lca_spec (m := m) (t₁ := t.val) (t₂ := s) h1p htm (by omega) hsm
    have hPmid : (lca m t.val s).mid = t.val := by
      have := lca_pred_mid (m := m) (t := s) (by omega) hsm
      simpa [hs_pred] using this
    by_cases hle_r : tHat ≤ (lca m t.val s).r
    · rw [buildStartDepth_pos_le π₀ ht0 hle_r, hs_def] at hj_lt
      have hj_le_p : j ≤ lcaDepth m t.val s := by omega
      obtain ⟨hj_prev, _, hsame, hin_prev, _⟩ := hpreP j hj_le_p
      have hl_le : ((pathTo m s)[j]'hj_len).l ≤ t.val := by
        rw [← hsame]
        exact (Subproblem.inInterval_imp_closed hin_prev).1
      rcases Nat.eq_or_lt_of_le hj_le_p with rfl | hj_lt_p
      · have hI_P : (pathTo m s)[lcaDepth m t.val s]'hj_len = lca m t.val s := heqP2
        have hwP : 2 ≤ (lca m t.val s).width := (hsplitP (by omega)).1
        have hthP : (lca m t.val s).threshold = t.val := by
          rw [Subproblem.threshold_of_two_le hwP, hPmid]
        refine ⟨hl_le, hI_P ▸ hle_r, Or.inl (by rw [hI_P, hthP]), ?_, ?_⟩
        · simpa [hmax] using hj_prev
        · simpa [hmax] using hsame
      · have hw_j : 2 ≤ ((pathTo m s)[j]'hj_len).width :=
          (pathTo_step (m := m) (t := s) (k := j) (by omega)).1
        have hth_j : ((pathTo m s)[j]'hj_len).threshold = ((pathTo m s)[j]'hj_len).mid :=
          Subproblem.threshold_of_two_le hw_j
        have hP_sub : ∀ k (_ : j + 1 ≤ k) (_ : k ≤ lcaDepth m t.val s),
            ((pathTo m s)[k]'(by omega)).r ≤ ((pathTo m s)[j + 1]'(by omega)).r := by
          intro k hlo hhi
          induction k with
          | zero => omega
          | succ k' ih =>
            rcases Nat.eq_or_lt_of_le hlo with heq | hlt
            · have hkj : k' = j := by omega
              subst hkj
              exact le_rfl
            · have hr' := ih (by omega) (by omega)
              obtain ⟨hwk, hdir⟩ := pathTo_step (m := m) (t := s) (k := k') (by omega)
              rcases hdir with ⟨_, hc⟩ | ⟨_, hc⟩
              · rw [hc]
                exact le_trans (le_of_lt (Subproblem.mid_lt_r hwk)) hr'
              · rw [hc]
                exact hr'
        have hPr_le := hP_sub (lcaDepth m t.val s) (by omega) le_rfl
        rw [heqP2] at hPr_le
        obtain ⟨_, hstep_j⟩ := pathTo_step (m := m) (t := s) (k := j) (by omega)
        rcases hstep_j with ⟨_, hc⟩ | ⟨hm_lt_s, hc⟩
        · rw [hc] at hPr_le
          have hr_ge : tHat ≤ ((pathTo m s)[j]'hj_len).r :=
            le_trans hle_r (le_trans hPr_le (le_of_lt (Subproblem.mid_lt_r hw_j)))
          refine ⟨hl_le, hr_ge, Or.inr (by rw [hth_j]; exact le_trans hle_r hPr_le), ?_, ?_⟩
          · simpa [hmax] using hj_prev
          · simpa [hmax] using hsame
        · rw [hc] at hPr_le
          have hr_ge : tHat ≤ ((pathTo m s)[j]'hj_len).r := le_trans hle_r hPr_le
          refine ⟨hl_le, hr_ge, Or.inl (by rw [hth_j]; omega), ?_, ?_⟩
          · simpa [hmax] using hj_prev
          · simpa [hmax] using hsame
    · rw [buildStartDepth_pos_gt π₀ ht0 hle_r, hs_def, htHat_def] at hj_lt
      have hlt_p : lcaDepth m s tHat < lcaDepth m t.val s := by
        have := lcaDepth_lt_of_gt_r (m := m) (s := s) (tHat := tHat)
          (by omega) hsm ht_le (by simpa [hs_pred] using Nat.lt_of_not_ge hle_r)
        simpa [hs_pred] using this
      obtain ⟨hj_prev, _, hsame, hin_prev, _⟩ := hpreP j (by omega)
      obtain ⟨hd1_a, _, _, _, hpreA, _, _⟩ :=
        lca_spec (m := m) (t₁ := s) (t₂ := tHat) (by omega) hsm (by omega) ht_le
      obtain ⟨_, _, _, _, hin_tHat⟩ := hpreA j (by omega)
      have hl_le : ((pathTo m s)[j]'hj_len).l ≤ t.val := by
        rw [← hsame]
        exact (Subproblem.inInterval_imp_closed hin_prev).1
      have hr_ge : tHat ≤ ((pathTo m s)[j]'hj_len).r :=
        (Subproblem.inInterval_imp_closed hin_tHat).2
      have hw_j : 2 ≤ ((pathTo m s)[j]'hj_len).width :=
        (pathTo_step (m := m) (t := s) (k := j) (by omega)).1
      have hth_j : ((pathTo m s)[j]'hj_len).threshold = ((pathTo m s)[j]'hj_len).mid :=
        Subproblem.threshold_of_two_le hw_j
      have hout := pathTo_mid_outside_of_lt_lcaDepth (m := m) (t₁ := s) (t₂ := tHat)
        (by omega) hsm (by omega) ht_le hj_lt hj_len
      refine ⟨hl_le, hr_ge, ?_, by simpa [hmax] using hj_prev, by simpa [hmax] using hsame⟩
      rw [hth_j]
      rcases hout with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Or.inr h2
      · exact Or.inl (by omega)

/-- **Lemma 5.2** (`lem:correct_rebuild_necessary`):
for any subproblem `I = (pathTo m (truePos t))[j]` on the path maintained by the algorithm
that is **not** built at step `t` (`j < buildStartDepth π₀ t`), and any vertices `u, v`
with `combiningTime σ (updatedPred π₀ t.val) u v = some c₁` and
`combiningTime σ (updatedPred π₀ (t.val + 1)) u v = some c₂`, both the closed-interval
membership `I.l ≤ c ≤ I.r` and the sharp half-open membership `I.inInterval c` agree
between $\hat{\sigma}_{t-1}$ and $\hat{\sigma}_t$. -/
theorem correct_rebuild_necessary {V : Type*} {m : ℕ} (σ : Fin m → V × V)
    (π₀ : Equiv.Perm (Fin m)) (t : Fin m) {j : ℕ}
    (hj_lt : j < buildStartDepth π₀ t) (hj_len : j < (pathTo m (truePos t)).length)
    (u v : V) {c₁ c₂ : ℕ}
    (hc₁ : combiningTime σ (updatedPred π₀ t.val) u v = some c₁)
    (hc₂ : combiningTime σ (updatedPred π₀ (t.val + 1)) u v = some c₂) :
    let I := (pathTo m (truePos t))[j]'hj_len
    ((I.l ≤ c₁ ∧ c₁ ≤ I.r) ↔ (I.l ≤ c₂ ∧ c₂ ≤ I.r)) ∧
      (I.inInterval c₁ ↔ I.inInterval c₂) := by
  dsimp only
  by_cases hex : predictedArrival π₀ t = truePos t
  · have heq : updatedPred π₀ (t.val + 1) = updatedPred π₀ t.val :=
      updatedPred_succ_of_exact π₀ t.isLt hex
    rw [heq, hc₁] at hc₂
    have : c₁ = c₂ := Option.some.inj hc₂
    subst this
    exact ⟨Iff.rfl, Iff.rfl⟩
  · obtain ⟨hl_le, hr_ge, _, _, _⟩ := unbuilt_node_bounds π₀ t hj_lt hj_len hex
    set I := (pathTo m (truePos t))[j]'hj_len
    have hle_iff : ∀ k, k ≤ t.val ∨ predictedArrival π₀ t ≤ k → (c₁ ≤ k ↔ c₂ ≤ k) := by
      intro k hk
      have hG := prefixDigraph_updatedPred_succ_eq σ π₀ t.isLt hk
      have hs1 := sameSCC_prefixDigraph_iff σ (updatedPred π₀ t.val) k u v
      have hs2 := sameSCC_prefixDigraph_iff σ (updatedPred π₀ (t.val + 1)) k u v
      rw [hG] at hs2
      have heqv := hs1.symm.trans hs2
      constructor
      · intro h
        obtain ⟨c', hc', hle⟩ := heqv.1 ⟨c₁, hc₁, h⟩
        rw [hc₂] at hc'
        have : c' = c₂ := Option.some.inj hc'.symm
        omega
      · intro h
        obtain ⟨c', hc', hle⟩ := heqv.2 ⟨c₂, hc₂, h⟩
        rw [hc₁] at hc'
        have : c' = c₁ := Option.some.inj hc'.symm
        omega
    have hr_iff : c₁ ≤ I.r ↔ c₂ ≤ I.r := hle_iff I.r (Or.inr hr_ge)
    have hl_iff : c₁ ≤ I.l ↔ c₂ ≤ I.l := hle_iff I.l (Or.inl hl_le)
    constructor
    · by_cases hl0 : I.l = 0
      · simp [hl0, hr_iff]
      · have hlm1 : c₁ ≤ I.l - 1 ↔ c₂ ≤ I.l - 1 := hle_iff (I.l - 1) (Or.inl (by omega))
        have hlt_iff : I.l ≤ c₁ ↔ I.l ≤ c₂ := by
          have : ¬ c₁ ≤ I.l - 1 ↔ ¬ c₂ ≤ I.l - 1 := not_congr hlm1
          omega
        exact and_congr hlt_iff hr_iff
    · rw [Subproblem.inInterval_iff, Subproblem.inInterval_iff]
      split_ifs with hl0
      · exact hr_iff
      · exact and_congr (by omega : I.l < c₁ ↔ I.l < c₂) hr_iff

/-- Structural node preservation: for every depth `j < buildStartDepth π₀ t`, the offline
node at depth `j` along `pathTo m (max t.val 1)` under $\hat{\sigma}_{t.val}$ is **equal**
to the offline node at depth `j` along `pathTo m (truePos t)` under $\hat{\sigma}_{t.val + 1}$. -/
theorem offlineNode_preserved_of_lt_buildStartDepth {V : Type*} {m : ℕ} [DecidableEq V]
    (σ : Fin m → V × V) (π₀ : Equiv.Perm (Fin m)) (t : Fin m) :
    ∀ j, j < buildStartDepth π₀ t → j < (pathTo m (truePos t)).length →
      offlineNode σ (updatedPred π₀ t.val) j (max t.val 1) =
        offlineNode σ (updatedPred π₀ (t.val + 1)) j (truePos t) := by
  intro j
  induction j with
  | zero =>
    intro hj_lt hj_len
    rw [offlineNode_zero, offlineNode_zero]
    by_cases hex : predictedArrival π₀ t = truePos t
    · rw [updatedPred_succ_of_exact π₀ t.isLt hex]
    · obtain ⟨_, _, hth, _, _⟩ := unbuilt_node_bounds π₀ t hj_lt hj_len hex
      have hI0 : (pathTo m (truePos t))[0]'hj_len = ⟨0, m⟩ := by
        simpa [List.head_eq_getElem_zero] using pathTo_head m (truePos t)
      rw [hI0] at hth
      exact (buildRoot_eq_of_predPos_le_iff σ
        (fun e ↦ predPos_updatedPred_succ_le_iff π₀ t.isLt hth e)).symm
  | succ j' ih =>
    intro hj_lt hj_len
    have hprev := ih (by omega) (by omega)
    by_cases hex : predictedArrival π₀ t = truePos t
    · have hpred_eq := updatedPred_succ_of_exact π₀ t.isLt hex
      rw [hpred_eq]
      by_cases ht0 : t.val = 0
      · have h1 : max t.val 1 = 1 := by omega
        have h2 : truePos t = 1 := by rw [truePos_eq_val_add_one, ht0]
        rw [h1, h2]
      · have hmax : max t.val 1 = t.val := by omega
        have hsm : truePos t ≤ m := truePos_le t
        have hle_r : predictedArrival π₀ t ≤ (lca m t.val (truePos t)).r := by
          obtain ⟨_, _, _, heq, hpre, _, _⟩ :=
            lca_spec (m := m) (t₁ := t.val) (t₂ := truePos t)
              (by omega) (by omega) (truePos_pos t) hsm
          obtain ⟨_, _, hsame, _, hin⟩ := hpre (lcaDepth m t.val (truePos t)) le_rfl
          rw [hsame, heq] at hin
          rw [hex]
          exact (Subproblem.inInterval_imp_closed hin).2
        rw [buildStartDepth_pos_le π₀ ht0 hle_r] at hj_lt
        have hlt_p : j' + 1 ≤ lcaDepth m t.val (truePos t) := by omega
        obtain ⟨_, _, _, _, hpreP, _, _⟩ :=
          lca_spec (m := m) (t₁ := t.val) (t₂ := truePos t)
            (by omega) (by omega) (truePos_pos t) hsm
        obtain ⟨_, hj_s, hsame, hin1, hin2⟩ := hpreP (j' + 1) hlt_p
        have htr : InTree m (j' + 1) ((pathTo m (truePos t))[j' + 1]'hj_s) :=
          pathTo_getElem_inTree (by have := t.isLt; omega) hj_s
        obtain ⟨_, _, _, hCon⟩ := offlineNode_valid σ (updatedPred π₀ t.val) htr
        rw [hmax, hCon t.val (by omega) (hsame ▸ hin1),
          hCon (truePos t) (truePos_pos t) (hsame ▸ hin2)]
    · obtain ⟨_, _, hth, hj_prev, hsame_cur⟩ := unbuilt_node_bounds π₀ t hj_lt hj_len hex
      have hm : 0 < m := by have := t.isLt; omega
      have htr_p : InTree m j' ((pathTo m (truePos t))[j']'(by omega)) :=
        pathTo_getElem_inTree hm (by omega)
      obtain ⟨hInt_p, _, _, hCon_p⟩ := offlineNode_valid σ (updatedPred π₀ (t.val + 1)) htr_p
      have hin_p_s : ((pathTo m (truePos t))[j']'(by omega)).inInterval (truePos t) :=
        pathTo_mem_inInterval (truePos_le t) (List.getElem_mem _)
      have hp_int : (offlineNode σ (updatedPred π₀ (t.val + 1)) j' (truePos t)).interval =
          (pathTo m (truePos t))[j']'(by omega) := by
        rw [hCon_p (truePos t) (truePos_pos t) hin_p_s, hInt_p]
      obtain ⟨_, _, _, _, hsame_prev⟩ :=
        unbuilt_node_bounds π₀ t (j := j') (by omega) (by omega) hex
      obtain ⟨hw_p, hdir_s⟩ := pathTo_step (m := m) (t := truePos t) (k := j') hj_len
      obtain ⟨_, hdir_prev⟩ := pathTo_step (m := m) (t := max t.val 1) (k := j') hj_prev
      rw [hsame_prev, hsame_cur] at hdir_prev
      have hsame_branch : (max t.val 1 ≤ ((pathTo m (truePos t))[j']'(by omega)).mid) ↔
          (truePos t ≤ ((pathTo m (truePos t))[j']'(by omega)).mid) := by
        rcases hdir_s with ⟨hs1, hc1⟩ | ⟨hs2, hc1⟩ <;> rcases hdir_prev with ⟨hp1, hc2⟩ | ⟨hp2, hc2⟩
        · exact ⟨fun _ ↦ hs1, fun _ ↦ hp1⟩
        · exfalso
          have hne : ((pathTo m (truePos t))[j']'(by omega)).leftChild ≠
              ((pathTo m (truePos t))[j']'(by omega)).rightChild := by
            intro h
            have h1 := congrArg Subproblem.l h
            have h2 := Subproblem.l_lt_mid hw_p
            rw [Subproblem.leftChild_l, Subproblem.rightChild_l] at h1
            omega
          exact hne (hc1.symm.trans hc2)
        · exfalso
          have hne : ((pathTo m (truePos t))[j']'(by omega)).rightChild ≠
              ((pathTo m (truePos t))[j']'(by omega)).leftChild := by
            intro h
            have h1 := congrArg Subproblem.l h
            have h2 := Subproblem.l_lt_mid hw_p
            rw [Subproblem.rightChild_l, Subproblem.leftChild_l] at h1
            omega
          exact hne (hc1.symm.trans hc2)
        · exact ⟨fun h ↦ absurd h (not_le_of_gt hp2), fun h ↦ absurd h (not_le_of_gt hs2)⟩
      rw [offlineNode_succ, offlineNode_succ, hprev, hp_int]
      by_cases hbr : truePos t ≤ ((pathTo m (truePos t))[j']'(by omega)).mid
      · have hbr' : max t.val 1 ≤ ((pathTo m (truePos t))[j']'(by omega)).mid := hsame_branch.2 hbr
        simp only [hbr, hbr', ↓reduceIte]
        have hchild_eq : ((pathTo m (truePos t))[j']'(by omega)).leftChild =
            (pathTo m (truePos t))[j' + 1]'hj_len := by
          rcases hdir_s with ⟨_, hc⟩ | ⟨hgt, _⟩
          · exact hc.symm
          · omega
        apply (buildLeftChild_eq_of_predPos_le_iff σ _ _).symm
        intro e
        rw [hp_int, hchild_eq]
        exact predPos_updatedPred_succ_le_iff π₀ t.isLt hth e
      · have hbr' : ¬ max t.val 1 ≤ ((pathTo m (truePos t))[j']'(by omega)).mid :=
          fun h ↦ hbr (hsame_branch.1 h)
        simp only [hbr, hbr', ↓reduceIte]
        have hchild_eq : ((pathTo m (truePos t))[j']'(by omega)).rightChild =
            (pathTo m (truePos t))[j' + 1]'hj_len := by
          rcases hdir_s with ⟨hle, _⟩ | ⟨_, hc⟩
          · omega
          · exact hc.symm
        apply (buildRightChild_eq_of_predPos_le_iff σ _ _).symm
        intro e
        rw [hp_int, hchild_eq]
        exact predPos_updatedPred_succ_le_iff π₀ t.isLt hth e

private theorem buildStartDepth_sub_one_lt_prev {m : ℕ} (π₀ : Equiv.Perm (Fin m)) (t : Fin m)
    (hd0 : buildStartDepth π₀ t ≠ 0)
    (hd_lt : buildStartDepth π₀ t < (pathTo m (truePos t)).length) :
    buildStartDepth π₀ t - 1 < (pathTo m (max t.val 1)).length := by
  by_cases hex : predictedArrival π₀ t = truePos t
  · by_cases hk0 : t.val = 0
    · exfalso
      have hs1 : truePos t = 1 := by rw [truePos_eq_val_add_one, hk0]
      have h1 : predictedArrival π₀ t = 1 := by rw [hex, hs1]
      have := buildStartDepth_zero_exact π₀ hk0 h1
      rw [hs1] at hd_lt
      omega
    · have hmax_k : max t.val 1 = t.val := by omega
      rw [hmax_k]
      have hsm : truePos t ≤ m := truePos_le t
      have hP_in : predictedArrival π₀ t ≤ (lca m t.val (truePos t)).r := by
        obtain ⟨_, _, _, heq, hpre, _, _⟩ :=
          lca_spec (m := m) (t₁ := t.val) (t₂ := truePos t)
            (by omega) (by omega) (truePos_pos t) hsm
        obtain ⟨_, _, hsame, _, hin⟩ := hpre (lcaDepth m t.val (truePos t)) le_rfl
        rw [hsame, heq] at hin
        rw [hex]
        exact (Subproblem.inInterval_imp_closed hin).2
      rw [buildStartDepth_pos_le π₀ hk0 hP_in]
      obtain ⟨hd_p1, _, _, _, _, _, _⟩ :=
        lca_spec (m := m) (t₁ := t.val) (t₂ := truePos t)
          (by omega) (by omega) (truePos_pos t) hsm
      omega
  · obtain ⟨_, _, _, hj_prev, _⟩ :=
      unbuilt_node_bounds π₀ t (j := buildStartDepth π₀ t - 1) (by omega) (by omega) hex
    exact hj_prev

/-- Path-equivalence invariant of `LearnedIncSCC.run`: for every `0 < m` and `k ≤ m`,
`(run σ π₀ k).path` has length `(pathTo m (max k 1)).length`, and its depth-`d` entry is
**equal** to `offlineNode σ (updatedPred π₀ k) d (max k 1)`. -/
theorem run_path_eq_offlineNode {V : Type*} {m : ℕ} [Fintype V] [DecidableEq V]
    (hm : 0 < m) (σ : Fin m → V × V) (π₀ : Equiv.Perm (Fin m)) :
    ∀ k ≤ m,
      ∃ _ : (run σ π₀ k).path.length = (pathTo m (max k 1)).length,
        ∀ d (hd : d < (run σ π₀ k).path.length),
          (run σ π₀ k).path[d]'hd = offlineNode σ (updatedPred π₀ k) d (max k 1)
  | 0, _ => by
    rw [run_zero, updatedPred_zero]
    have hm0 : m ≠ 0 := by omega
    have hpath : (init σ π₀).path = buildPathFrom σ π₀ m (buildRoot σ π₀) 1 := by
      simp [init, hm0]
    rw [hpath]
    have hlen : (buildPathFrom σ π₀ m (buildRoot σ π₀) 1).length =
        (pathTo m (max 0 1)).length := by
      rw [buildPathFrom_length, buildRoot_interval, ← pathTo_eq_descendPathAux]
      rfl
    refine ⟨hlen, fun d hd ↦ ?_⟩
    rw [offlineNode_eq_descendNode]
    exact buildPathFrom_getElem σ π₀ m (buildRoot σ π₀) 1 d hd
  | k + 1, hk => by
    have hkm : k < m := by omega
    obtain ⟨hlen_prev, hget_prev⟩ := run_path_eq_offlineNode hm σ π₀ k (by omega)
    rw [run_succ_of_lt σ π₀ hkm]
    set st := run σ π₀ k
    set t : Fin m := ⟨k, hkm⟩
    have hpred_st : st.pred = updatedPred π₀ k := run_pred σ π₀ k
    have htHat_eq : predPos st.pred t = predictedArrival π₀ t := by
      rw [hpred_st, predictedArrival_eq]
    have hint_prev : ∀ j (hj : j < st.path.length),
        (st.path[j]'hj).interval = (pathTo m (max k 1))[j]'(hlen_prev ▸ hj) := by
      intro j hj
      rw [hget_prev j hj]
      have htr : InTree m j ((pathTo m (max k 1))[j]'(hlen_prev ▸ hj)) :=
        pathTo_getElem_inTree hm (hlen_prev ▸ hj)
      obtain ⟨hInt, _, _, hCon⟩ := offlineNode_valid σ (updatedPred π₀ k) htr
      have hin := pathTo_mem_inInterval (by omega : max k 1 ≤ m)
        (List.getElem_mem (hlen_prev ▸ hj))
      rw [hCon (max k 1) (by omega) hin, hInt]
    have hdStart_eq : computeStartDepth st.path t (predPos st.pred t) = buildStartDepth π₀ t := by
      rw [htHat_eq]
      exact computeStartDepth_eq_buildStartDepth st.path π₀ t hlen_prev hint_prev
    have hpred_new : updateStep st.pred t = updatedPred π₀ (k + 1) := by
      rw [hpred_st, updatedPred_succ_of_lt π₀ hkm]
    have hs_eq : truePos t = k + 1 := rfl
    have hmax_new : max (k + 1) 1 = k + 1 := by omega
    rw [hmax_new]
    unfold insertEdge
    dsimp only
    rw [hdStart_eq, hpred_new, hs_eq]
    set dStart := buildStartDepth π₀ t
    by_cases hd0 : dStart = 0
    · simp only [hd0, ↓reduceIte]
      have hlen : (buildPathFrom σ (updatedPred π₀ (k + 1)) m
          (buildRoot σ (updatedPred π₀ (k + 1))) (k + 1)).length = (pathTo m (k + 1)).length := by
        rw [buildPathFrom_length, buildRoot_interval, ← pathTo_eq_descendPathAux]
      refine ⟨hlen, fun d hd ↦ ?_⟩
      rw [offlineNode_eq_descendNode]
      exact buildPathFrom_getElem σ (updatedPred π₀ (k + 1)) m
        (buildRoot σ (updatedPred π₀ (k + 1))) (k + 1) d hd
    · by_cases hd_lt : dStart < (pathTo m (k + 1)).length
      · have hdm1_lt_prev : dStart - 1 < st.path.length :=
          hlen_prev ▸ buildStartDepth_sub_one_lt_prev π₀ t hd0 hd_lt
        simp only [hd0, hd_lt, hdm1_lt_prev, ↓reduceIte, ↓reduceDIte]
        set parent := st.path[dStart - 1]'hdm1_lt_prev
        have hparent_eq : parent = offlineNode σ (updatedPred π₀ (k + 1)) (dStart - 1) (k + 1) := by
          change st.path[dStart - 1]'hdm1_lt_prev = _
          rw [hget_prev (dStart - 1) hdm1_lt_prev]
          exact offlineNode_preserved_of_lt_buildStartDepth σ π₀ t (dStart - 1) (by omega)
            (by rw [hs_eq]; omega)
        set startNode := if k + 1 ≤ parent.interval.mid then
          buildLeftChild σ (updatedPred π₀ (k + 1)) parent
          else buildRightChild σ (updatedPred π₀ (k + 1)) parent
        have hstart_eq : startNode = offlineNode σ (updatedPred π₀ (k + 1)) dStart (k + 1) := by
          have hd_succ : dStart = (dStart - 1) + 1 := by omega
          conv_rhs => rw [hd_succ]
          rw [offlineNode_succ, ← hparent_eq]
        have hstart_int : startNode.interval = (pathTo m (k + 1))[dStart]'hd_lt := by
          rw [hstart_eq]
          have htr := pathTo_getElem_inTree hm hd_lt
          obtain ⟨hInt, _, _, hCon⟩ := offlineNode_valid σ (updatedPred π₀ (k + 1)) htr
          have hin := pathTo_mem_inInterval hk (List.getElem_mem hd_lt)
          rw [hCon (k + 1) (by omega) hin, hInt]
        have hsuf_len : (buildPathFrom σ (updatedPred π₀ (k + 1)) m startNode (k + 1)).length =
            (pathTo m (k + 1)).length - dStart := by
          rw [buildPathFrom_length, hstart_int]
          have h1 := descendPathAux_suffix_length m (k + 1) m ⟨0, m⟩ dStart
            (by rw [Subproblem.width_eq]; dsimp only; omega)
            (by rw [Subproblem.width_eq]; dsimp only; omega)
            (by rw [Subproblem.width_eq]; dsimp only; omega)
            (by rwa [← pathTo_eq_descendPathAux])
          simpa only [← pathTo_eq_descendPathAux] using h1
        have htake_len : (st.path.take dStart).length = dStart := by
          rw [List.length_take]
          omega
        have hnew_len : (st.path.take dStart ++
            buildPathFrom σ (updatedPred π₀ (k + 1)) m startNode (k + 1)).length =
            (pathTo m (k + 1)).length := by
          rw [List.length_append, htake_len, hsuf_len]
          omega
        refine ⟨hnew_len, fun d hd ↦ ?_⟩
        have hd' : d < (pathTo m (k + 1)).length := hnew_len ▸ hd
        by_cases hds : d < dStart
        · have hd_take : d < (st.path.take dStart).length := by omega
          rw [List.getElem_append_left hd_take, List.getElem_take]
          rw [hget_prev d (by omega)]
          exact offlineNode_preserved_of_lt_buildStartDepth σ π₀ t d hds (by rw [hs_eq]; omega)
        · have hd_ge : (st.path.take dStart).length ≤ d := by omega
          rw [List.getElem_append_right hd_ge]
          simp only [htake_len]
          rw [buildPathFrom_getElem σ (updatedPred π₀ (k + 1)) m startNode (k + 1) (d - dStart)
            (by omega)]
          rw [hstart_eq, offlineNode_eq_descendNode, offlineNode_eq_descendNode, descendNode_add]
          have : dStart + (d - dStart) = d := by omega
          rw [this]
      · simp only [hd0, hd_lt, ↓reduceIte]
        have hk0 : k = 0 ∧ predictedArrival π₀ t = 1 := by
          by_contra hnot
          have htHat_pos : 1 ≤ predictedArrival π₀ t :=
            le_trans (truePos_pos t) (truePos_le_predictedArrival π₀ t)
          by_cases hkz : k = 0
          · have hne1 : predictedArrival π₀ t ≠ 1 := fun h ↦ hnot ⟨hkz, h⟩
            have hd_eq : dStart = lcaDepth m 1 (predictedArrival π₀ t) :=
              buildStartDepth_zero_ne π₀ hkz hne1
            obtain ⟨hd1, _, _, _, _, _, _⟩ :=
              lca_spec (m := m) (t₁ := 1) (t₂ := predictedArrival π₀ t) le_rfl (by omega)
                htHat_pos (predictedArrival_le π₀ t)
            rw [hkz, Nat.zero_add] at hd_lt
            omega
          · have h1p : 1 ≤ k := by omega
            have hsm : k + 1 ≤ m := hk
            have hP_lt : lcaDepth m k (k + 1) + 1 < (pathTo m (k + 1)).length := by
              obtain ⟨_, hd2, _, heqP, _, hsplit, _⟩ :=
                lca_spec (m := m) (t₁ := k) (t₂ := k + 1) h1p (by omega) (by omega) hsm
              have hwP : 2 ≤ (lca m k (k + 1)).width := (hsplit (by omega)).1
              have hlast := pathTo_getLast (m := m) (t := k + 1) (by omega) hsm
              by_contra hge
              have heq_last : lcaDepth m k (k + 1) = (pathTo m (k + 1)).length - 1 := by omega
              have hPlast : (pathTo m (k + 1))[lcaDepth m k (k + 1)]'hd2 =
                  (pathTo m (k + 1)).getLast (pathTo_ne_nil m (k + 1)) := by
                rw [List.getLast_eq_getElem]
                congr 1
              rw [heqP, hlast] at hPlast
              have : (lca m k (k + 1)).width = 1 := by
                rw [hPlast, Subproblem.width_eq]; dsimp only; omega
              omega
            by_cases hle_r : predictedArrival π₀ t ≤ (lca m k (k + 1)).r
            · have hd_eq : dStart = lcaDepth m k (k + 1) + 1 :=
                buildStartDepth_pos_le π₀ hkz hle_r
              omega
            · have hd_eq : dStart = lcaDepth m (k + 1) (predictedArrival π₀ t) :=
                buildStartDepth_pos_gt π₀ hkz hle_r
              obtain ⟨hd1, _, _, _, _, _, _⟩ :=
                lca_spec (m := m) (t₁ := k + 1) (t₂ := predictedArrival π₀ t) (by omega) hsm
                  (by omega) (predictedArrival_le π₀ t)
              omega
        rcases hk0 with ⟨rfl, h1⟩
        have hpred_same : updatedPred π₀ 1 = updatedPred π₀ 0 :=
          updatedPred_succ_of_exact π₀ hkm h1
        rw [hpred_same]
        exact ⟨hlen_prev, hget_prev⟩

/-- The last element of `(run σ π₀ (k + 1)).path` (for `k < m`) is the leaf `offlineNode`
for interval `⟨k, k + 1⟩` at depth `(pathTo m (k + 1)).length - 1`. -/
theorem run_path_getLast? {V : Type*} {m : ℕ} [Fintype V] [DecidableEq V]
    (σ : Fin m → V × V) (π₀ : Equiv.Perm (Fin m)) {k : ℕ} (hk : k < m) :
    (run σ π₀ (k + 1)).path.getLast? =
      some (offlineNode σ (updatedPred π₀ (k + 1)) ((pathTo m (k + 1)).length - 1) (k + 1)) := by
  have hm : 0 < m := by omega
  obtain ⟨hlen, hget⟩ := run_path_eq_offlineNode hm σ π₀ (k + 1) (by omega)
  have hmax : max (k + 1) 1 = k + 1 := by omega
  rw [hmax] at hlen hget
  have hpos : 0 < (run σ π₀ (k + 1)).path.length := by
    rw [hlen]
    exact List.length_pos_iff.2 (pathTo_ne_nil m (k + 1))
  have hne : (run σ π₀ (k + 1)).path ≠ [] := List.length_pos_iff.1 hpos
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
  congr 1
  have hidx : (run σ π₀ (k + 1)).path.length - 1 = (pathTo m (k + 1)).length - 1 := by omega
  simpa [hidx] using hget ((run σ π₀ (k + 1)).path.length - 1) (by omega)

/-! ### Lemma 5.3 (`lem:union-find-correct`): Correctness of Learned IncSCC -/

/-- **Lemma 5.3** (`lem:union-find-correct`):
at every time step $t \in \{0, \dots, m\}$ (including $t = 0$ and $t = m$), for any two
vertices $u, v \in V$, $L[u] = L[v]$ in the Node Label Data Structure if and only if
$u$ and $v$ lie in the same strongly connected component of $G_t$. -/
theorem union_find_correct {V : Type*} {m : ℕ} [Fintype V] [DecidableEq V]
    (σ : Fin m → V × V) (π₀ : Equiv.Perm (Fin m)) :
    ∀ t ≤ m, ∀ u v : V,
      (run σ π₀ t).labels.label u = (run σ π₀ t).labels.label v ↔
        SameSCC (prefixDigraph σ 1 t) u v
  | 0, _, u, v => by
    rw [run_zero, prefixDigraph_zero, sameSCC_bot_iff]
    unfold init
    split_ifs <;> simp [NodeLabelState.label_init]
  | k + 1, hk, u, v => by
    have hkm : k < m := by omega
    have hm : 0 < m := by omega
    have ih := union_find_correct σ π₀ k (by omega)
    set dLeaf := (pathTo m (k + 1)).length - 1
    have hdLeaf_lt : dLeaf < (pathTo m (k + 1)).length := by
      have := List.length_pos_iff.2 (pathTo_ne_nil m (k + 1))
      omega
    have hI_leaf : (pathTo m (k + 1))[dLeaf]'hdLeaf_lt = ⟨k, k + 1⟩ := by
      have hlast := pathTo_getLast (m := m) (t := k + 1) (by omega) hk
      rw [List.getLast_eq_getElem] at hlast
      simpa [dLeaf] using hlast
    have htr_leaf : InTree m dLeaf ⟨k, k + 1⟩ :=
      hI_leaf ▸ pathTo_getElem_inTree hm hdLeaf_lt
    set π := updatedPred π₀ (k + 1)
    set leaf := offlineNode σ π dLeaf (k + 1)
    obtain ⟨_, hEqBuild, hVal, _⟩ := offlineNode_valid σ π htr_leaf
    have hspec := buildNode_spec hVal
    have hthresh : (⟨k, k + 1⟩ : Subproblem).threshold = k + 1 :=
      Subproblem.threshold_of_lt_two (by rw [Subproblem.width_eq]; dsimp only; omega)
    have hGk : prefixDigraph σ π k = prefixDigraph σ 1 k := by
      have h1 : prefixDigraph σ π k = prefixDigraph σ (updatedPred π₀ k) k :=
        prefixDigraph_updatedPred_succ_eq σ π₀ hkm (Or.inl le_rfl)
      rw [h1]
      exact prefixDigraph_updatedPred_eq_true σ π₀ k
    have hGk1 : prefixDigraph σ π (k + 1) = prefixDigraph σ 1 (k + 1) :=
      prefixDigraph_updatedPred_eq_true σ π₀ (k + 1)
    have hlabels_eq : (run σ π₀ (k + 1)).labels =
        ((run σ π₀ k).labels.mergeSCCs leaf.sccList).1 := by
      have hgl := run_path_getLast? σ π₀ hkm
      rw [run_succ_of_lt σ π₀ hkm] at hgl ⊢
      unfold insertEdge at hgl ⊢
      dsimp only at hgl ⊢
      rw [hgl]
    rw [hlabels_eq]
    constructor
    · intro hlab
      apply NodeLabelState.mergeSCCs_sound (SameSCC (prefixDigraph σ 1 (k + 1)))
        (fun h ↦ sameSCC_symm h) (fun h1 h2 ↦ sameSCC_trans h1 h2)
        leaf.sccList (run σ π₀ k).labels
      · intro a b hab
        exact sameSCC_mono (prefixDigraph_mono σ 1 (Nat.le_succ k)) ((ih a b).1 hab)
      · intro c hc a ha b hb
        have hEqBuild' : leaf = buildNode σ π ⟨k, k + 1⟩ leaf.rep leaf.edges := hEqBuild
        rw [hEqBuild'] at hc
        have hsc := hspec.1 c hc a ha b hb
        rwa [hthresh, hGk1] at hsc
      · exact hlab
    · intro hscc
      by_cases hprev : SameSCC (prefixDigraph σ 1 k) u v
      · exact NodeLabelState.mergeSCCs_label_eq_of_eq leaf.sccList (run σ π₀ k).labels
          ((ih u v).2 hprev)
      · have hscc' : SameSCC (prefixDigraph σ π (⟨k, k + 1⟩ : Subproblem).threshold) u v := by
          rwa [hthresh, hGk1]
        have hnotl : ¬ SameSCC (prefixDigraph σ π (⟨k, k + 1⟩ : Subproblem).l) u v := by
          simpa [hGk] using hprev
        obtain ⟨c, hc, hu_c, hv_c⟩ := hspec.2.1 u v hscc' hnotl
        have hEqBuild' : leaf = buildNode σ π ⟨k, k + 1⟩ leaf.rep leaf.edges := hEqBuild
        rw [← hEqBuild'] at hc
        have hrep_u : (run σ π₀ k).labels.label u = (run σ π₀ k).labels.label (leaf.rep u) := by
          rw [ih u (leaf.rep u), ← hGk]
          exact hVal.rep_sameSCC u
        have hrep_v : (run σ π₀ k).labels.label v = (run σ π₀ k).labels.label (leaf.rep v) := by
          rw [ih v (leaf.rep v), ← hGk]
          exact hVal.rep_sameSCC v
        have h1 := NodeLabelState.mergeSCCs_label_eq_of_eq leaf.sccList (run σ π₀ k).labels hrep_u
        have h2 := NodeLabelState.mergeSCCs_label_eq_of_eq leaf.sccList (run σ π₀ k).labels hrep_v
        have h3 := NodeLabelState.mergeSCCs_label_eq_of_mem leaf.sccList (run σ π₀ k).labels
          hc hu_c hv_c
        exact h1.trans (h3.trans h2.symm)

/-- Query correctness corollary of Lemma 5.3: at every time $t \le m$, `query` answers
`true` iff $u$ and $v$ lie in the same SCC of $G_t$. -/
theorem query_eq_true_iff_sameSCC {V : Type*} {m : ℕ} [Fintype V] [DecidableEq V]
    (σ : Fin m → V × V) (π₀ : Equiv.Perm (Fin m)) {t : ℕ} (ht : t ≤ m) (u v : V) :
    query (run σ π₀ t) u v = true ↔ SameSCC (prefixDigraph σ 1 t) u v := by
  rw [query_eq_true]
  exact union_find_correct σ π₀ t ht u v

/-! ### Exact per-step work accounting bridge (for `Runtime.lean`) -/

private theorem list_sum_map_eq_sum_range {α : Type*} (l : List α) (f : α → ℕ) (g : ℕ → ℕ)
    (h : ∀ i (hi : i < l.length), f (l[i]'hi) = g i) :
    (l.map f).sum = ∑ i ∈ Finset.range l.length, g i := by
  rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [List.length_ofFn]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_ofFn]
    exact h i (by simpa using hi1)

private theorem sum_Ico_eq_sum_range_add (a b : ℕ) (f : ℕ → ℕ) :
    ∑ d ∈ Finset.Ico a b, f d = ∑ i ∈ Finset.range (b - a), f (a + i) := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases h : a ≤ b
    · have hsub : b + 1 - a = (b - a) + 1 := by omega
      have hins : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnot : b ∉ Finset.Ico a b := by simp
      rw [hins, Finset.sum_insert hnot, ih, hsub, Finset.sum_range_succ]
      have : a + (b - a) = b := by omega
      rw [this, Nat.add_comm]
    · have hemp : Finset.Ico a (b + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      have hsub : b + 1 - a = 0 := by omega
      rw [hemp, hsub, Finset.sum_empty, Finset.range_zero, Finset.sum_empty]

/-- Exact total work at initialization (`t = 0`, for `0 < m`). -/
theorem init_totalWork {V : Type*} {m : ℕ} [Fintype V] [DecidableEq V] (hm : 0 < m)
    (σ : Fin m → V × V) (π₀ : Equiv.Perm (Fin m)) :
    (run σ π₀ 0).totalWork =
      Fintype.card V +
        ∑ d ∈ Finset.range (pathTo m 1).length, (offlineNode σ π₀ d 1).buildWork := by
  rw [run_zero]
  have hm0 : m ≠ 0 := by omega
  unfold init
  simp only [hm0, ↓reduceIte]
  congr 1
  set p := buildPathFrom σ π₀ m (buildRoot σ π₀) 1
  have hlen : p.length = (pathTo m 1).length := by
    rw [buildPathFrom_length, buildRoot_interval, ← pathTo_eq_descendPathAux]
  rw [← hlen]
  apply list_sum_map_eq_sum_range p SubproblemNode.buildWork
    (fun d ↦ (offlineNode σ π₀ d 1).buildWork)
  intro i hi
  rw [offlineNode_eq_descendNode]
  exact congrArg SubproblemNode.buildWork (buildPathFrom_getElem σ π₀ m (buildRoot σ π₀) 1 i hi)

/-- Exact single-step work decomposition at step `k < m` (`t = ⟨k, hk⟩`), linking
`insertEdge`'s accumulated `totalWork` to `predictedArrival`, `buildStartDepth`,
`offlineNode`, and `NodeLabelState.potential`. -/
theorem run_totalWork_step_le {V : Type*} {m : ℕ} [Fintype V] [DecidableEq V]
    (σ : Fin m → V × V) (π₀ : Equiv.Perm (Fin m)) {k : ℕ} (hk : k < m) :
    let t : Fin m := ⟨k, hk⟩
    let dLeaf := (pathTo m (k + 1)).length - 1
    let leaf := offlineNode σ (updatedPred π₀ (k + 1)) dLeaf (k + 1)
    (run σ π₀ (k + 1)).totalWork + (run σ π₀ k).labels.potential ≤
      (run σ π₀ k).totalWork + (run σ π₀ (k + 1)).labels.potential +
        (predictedArrival π₀ t - (k + 1) + 1) +
        (Nat.clog 2 m + 1) +
        (∑ d ∈ Finset.Ico (buildStartDepth π₀ t) (pathTo m (k + 1)).length,
          (offlineNode σ (updatedPred π₀ (k + 1)) d (k + 1)).buildWork) +
        2 * leaf.edges.length := by
  dsimp only
  have hm : 0 < m := by omega
  set t : Fin m := ⟨k, hk⟩
  set st := run σ π₀ k
  obtain ⟨hlen_prev, hget_prev⟩ := run_path_eq_offlineNode hm σ π₀ k (by omega)
  have hpred_st : st.pred = updatedPred π₀ k := run_pred σ π₀ k
  have htHat_eq : predPos st.pred t = predictedArrival π₀ t := by
    rw [hpred_st, predictedArrival_eq]
  have hint_prev : ∀ j (hj : j < st.path.length),
      (st.path[j]'hj).interval = (pathTo m (max k 1))[j]'(hlen_prev ▸ hj) := by
    intro j hj
    rw [hget_prev j hj]
    have htr := pathTo_getElem_inTree hm (hlen_prev ▸ hj)
    obtain ⟨hInt, _, _, hCon⟩ := offlineNode_valid σ (updatedPred π₀ k) htr
    have hin := pathTo_mem_inInterval (by omega : max k 1 ≤ m)
      (List.getElem_mem (hlen_prev ▸ hj))
    rw [hCon (max k 1) (by omega) hin, hInt]
  have hdStart_eq : computeStartDepth st.path t (predPos st.pred t) = buildStartDepth π₀ t := by
    rw [htHat_eq]
    exact computeStartDepth_eq_buildStartDepth st.path π₀ t hlen_prev hint_prev
  have hpred_new : updateStep st.pred t = updatedPred π₀ (k + 1) := by
    rw [hpred_st, updatedPred_succ_of_lt π₀ hk]
  have hgl := run_path_getLast? σ π₀ hk
  rw [run_succ_of_lt σ π₀ hk] at hgl ⊢
  unfold insertEdge at hgl ⊢
  dsimp only at hgl ⊢
  set dLeaf := (pathTo m (k + 1)).length - 1
  set leaf := offlineNode σ (updatedPred π₀ (k + 1)) dLeaf (k + 1)
  have hmerge_pot := NodeLabelState.mergeSCCs_cost_add_potential_le leaf.sccList st.labels
    (run_labels_isValid σ π₀ k)
  have hleaf_flat : leaf.sccList.flatten.length ≤ 2 * leaf.edges.length := by
    have hdLeaf_lt : dLeaf < (pathTo m (k + 1)).length := by
      have := List.length_pos_iff.2 (pathTo_ne_nil m (k + 1))
      omega
    have hI_leaf : (pathTo m (k + 1))[dLeaf]'hdLeaf_lt = ⟨k, k + 1⟩ := by
      have hlast := pathTo_getLast (m := m) (t := k + 1) (by omega) (by omega)
      rw [List.getLast_eq_getElem] at hlast
      simpa [dLeaf] using hlast
    have htr_leaf : InTree m dLeaf ⟨k, k + 1⟩ := hI_leaf ▸ pathTo_getElem_inTree hm hdLeaf_lt
    obtain ⟨_, hEqBuild, _, _⟩ := offlineNode_valid σ (updatedPred π₀ (k + 1)) htr_leaf
    have hleaf_eq : leaf = buildNode σ (updatedPred π₀ (k + 1)) ⟨k, k + 1⟩ leaf.rep leaf.edges :=
      hEqBuild
    conv_lhs => rw [hleaf_eq]
    rw [buildNode_sccList_flatten_length]
    exact buildNode_activeVerts_length_le _ _ _ _ _
  rw [hgl]
  dsimp only
  set dStart := buildStartDepth π₀ t
  have hsuf_eq :
      ((if dStart = 0 then
          buildPathFrom σ (updatedPred π₀ (k + 1)) m
            (buildRoot σ (updatedPred π₀ (k + 1))) (k + 1)
        else if h : dStart - 1 < st.path.length then
          if dStart < (pathTo m (k + 1)).length then
            let parent := st.path[dStart - 1]'h
            let startNode :=
              if k + 1 ≤ parent.interval.mid then buildLeftChild σ (updatedPred π₀ (k + 1)) parent
              else buildRightChild σ (updatedPred π₀ (k + 1)) parent
            buildPathFrom σ (updatedPred π₀ (k + 1)) m startNode (k + 1)
          else []
        else []).map SubproblemNode.buildWork).sum =
      ∑ d ∈ Finset.Ico dStart (pathTo m (k + 1)).length,
        (offlineNode σ (updatedPred π₀ (k + 1)) d (k + 1)).buildWork := by
    by_cases hd0 : dStart = 0
    · simp only [hd0, ↓reduceIte, Nat.Ico_zero_eq_range]
      set p := buildPathFrom σ (updatedPred π₀ (k + 1)) m
        (buildRoot σ (updatedPred π₀ (k + 1))) (k + 1)
      have hlen : p.length = (pathTo m (k + 1)).length := by
        rw [buildPathFrom_length, buildRoot_interval, ← pathTo_eq_descendPathAux]
      rw [← hlen]
      apply list_sum_map_eq_sum_range p SubproblemNode.buildWork
        (fun d ↦ (offlineNode σ (updatedPred π₀ (k + 1)) d (k + 1)).buildWork)
      intro i hi
      rw [offlineNode_eq_descendNode]
      exact congrArg SubproblemNode.buildWork
        (buildPathFrom_getElem σ (updatedPred π₀ (k + 1)) m
          (buildRoot σ (updatedPred π₀ (k + 1))) (k + 1) i hi)
    · by_cases hd_lt : dStart < (pathTo m (k + 1)).length
      · have hdm1_lt_prev : dStart - 1 < st.path.length :=
          hlen_prev ▸ buildStartDepth_sub_one_lt_prev π₀ t hd0 hd_lt
        simp only [hd0, hdm1_lt_prev, hd_lt, ↓reduceIte, ↓reduceDIte]
        set parent := st.path[dStart - 1]'hdm1_lt_prev
        have hparent_eq : parent = offlineNode σ (updatedPred π₀ (k + 1)) (dStart - 1) (k + 1) := by
          change st.path[dStart - 1]'hdm1_lt_prev = _
          rw [hget_prev (dStart - 1) hdm1_lt_prev]
          exact offlineNode_preserved_of_lt_buildStartDepth σ π₀ t (dStart - 1) (by omega)
            (by rw [show truePos t = k + 1 from rfl]; omega)
        set startNode := if k + 1 ≤ parent.interval.mid then
          buildLeftChild σ (updatedPred π₀ (k + 1)) parent
          else buildRightChild σ (updatedPred π₀ (k + 1)) parent
        have hstart_eq : startNode = offlineNode σ (updatedPred π₀ (k + 1)) dStart (k + 1) := by
          have hd_succ : dStart = (dStart - 1) + 1 := by omega
          conv_rhs => rw [hd_succ]
          rw [offlineNode_succ, ← hparent_eq]
        have hstart_int : startNode.interval = (pathTo m (k + 1))[dStart]'hd_lt := by
          rw [hstart_eq]
          have htr := pathTo_getElem_inTree hm hd_lt
          obtain ⟨hInt, _, _, hCon⟩ := offlineNode_valid σ (updatedPred π₀ (k + 1)) htr
          have hin := pathTo_mem_inInterval (by omega) (List.getElem_mem hd_lt)
          rw [hCon (k + 1) (by omega) hin, hInt]
        set p := buildPathFrom σ (updatedPred π₀ (k + 1)) m startNode (k + 1)
        have hsuf_len : p.length = (pathTo m (k + 1)).length - dStart := by
          rw [buildPathFrom_length, hstart_int]
          have h1 := descendPathAux_suffix_length m (k + 1) m ⟨0, m⟩ dStart
            (by rw [Subproblem.width_eq]; dsimp only; omega)
            (by rw [Subproblem.width_eq]; dsimp only; omega)
            (by rw [Subproblem.width_eq]; dsimp only; omega)
            (by rwa [← pathTo_eq_descendPathAux])
          simpa only [← pathTo_eq_descendPathAux] using h1
        rw [sum_Ico_eq_sum_range_add, ← hsuf_len]
        apply list_sum_map_eq_sum_range p SubproblemNode.buildWork
          (fun i ↦ (offlineNode σ (updatedPred π₀ (k + 1)) (dStart + i) (k + 1)).buildWork)
        intro i hi
        have hget := buildPathFrom_getElem σ (updatedPred π₀ (k + 1)) m startNode (k + 1) i hi
        rw [hget, hstart_eq, offlineNode_eq_descendNode, offlineNode_eq_descendNode,
          descendNode_add]
      · simp only [hd0, hd_lt, ↓reduceIte]
        have hemp : Finset.Ico dStart (pathTo m (k + 1)).length = ∅ :=
          Finset.Ico_eq_empty_of_le (by omega)
        rw [hemp, Finset.sum_empty]
        split_ifs <;> simp
  rw [hdStart_eq, hpred_new, htHat_eq]
  have hs_eq : truePos ⟨k, hk⟩ = k + 1 := rfl
  simp only [hs_eq]
  change st.totalWork + (predictedArrival π₀ t - (k + 1) + 1) + (Nat.clog 2 m + 1) +
    ((if dStart = 0 then
        buildPathFrom σ (updatedPred π₀ (k + 1)) m
          (buildRoot σ (updatedPred π₀ (k + 1))) (k + 1)
      else if h : dStart - 1 < st.path.length then
        if dStart < (pathTo m (k + 1)).length then
          let parent := st.path[dStart - 1]'h
          let startNode :=
            if k + 1 ≤ parent.interval.mid then buildLeftChild σ (updatedPred π₀ (k + 1)) parent
            else buildRightChild σ (updatedPred π₀ (k + 1)) parent
          buildPathFrom σ (updatedPred π₀ (k + 1)) m startNode (k + 1)
        else []
      else []).map SubproblemNode.buildWork).sum +
    (st.labels.mergeSCCs leaf.sccList).2 + st.labels.potential ≤
    st.totalWork + (st.labels.mergeSCCs leaf.sccList).1.potential +
      (predictedArrival π₀ t - (k + 1) + 1) + (Nat.clog 2 m + 1) +
      (∑ d ∈ Finset.Ico dStart (pathTo m (k + 1)).length,
        (offlineNode σ (updatedPred π₀ (k + 1)) d (k + 1)).buildWork) +
      2 * leaf.edges.length
  rw [hsuf_eq]
  omega

end LearnedIncSCC

end Papers.arxiv_2604_26062
