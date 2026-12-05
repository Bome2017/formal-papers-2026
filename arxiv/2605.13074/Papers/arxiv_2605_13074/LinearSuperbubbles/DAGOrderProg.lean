module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.DAGSpec
public import Papers.arxiv_2605_13074.LinearSuperbubbles.DFSProg
import CslibFrontier.Tactic.Realize

/-!
# Engine 1 (Word-RAM) Passes 1–3: In-Degree, Source-Rooted DFS, and Order/Position Arrays

Implements Passes 1–3 of Engine 1 (`incInDegStep`, `dagDfsStep`, `buildOrdPosStep`) and certifies
each pass over `Basis.exact` with zero absorbed local work.

## Main definitions

* `incInDegStep`, `dagDfsStep`, `buildOrdPosStep`: Word-RAM step programs for Passes 1–3.

## Main results

* `csrOffset_succ_fin`: step equation for CSR offsets at a finite vertex index.
* `incInDeg_spec`, `dagDfs_spec`, `buildOrdPos_spec`: exact functional and `O(n + m)` cost specs.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Auxiliary pure lemmas connecting CSR edges, `dagSources`, `dagOutMax`, and `dagInMin` -/

theorem csrOffset_succ_fin {n : ℕ} (adj : Fin n → List (Fin n)) (u : Fin n) :
    csrOffset adj (u.val + 1) = csrOffset adj u.val + (adj u).length := by
  simpa [Fin.eta] using csrOffset_succ adj u.isLt

private theorem exists_csr_edge_iff {n : ℕ} {adj : Fin n → List (Fin n)} {offB edgeB : ℕ}
    {mem : ℕ → ℕ} (hcsr : CSRAt adj offB edgeB mem) (v : Fin n) :
    (∃ j < csrOffset adj n, mem (edgeB + j) = v.val) ↔ ∃ u : Fin n, v ∈ adj u := by
  constructor
  · rintro ⟨j, hj, hmem⟩
    have hfind : ∀ k ≤ n, j < csrOffset adj k →
        ∃ u : Fin n, u.val < k ∧ csrOffset adj u.val ≤ j ∧ j < csrOffset adj (u.val + 1) := by
      intro k
      induction k with
      | zero => intro _ hlt; simp [csrOffset] at hlt
      | succ k ih =>
        intro hk hlt
        by_cases hlt' : j < csrOffset adj k
        · obtain ⟨u, huk, h1, h2⟩ := ih (by omega) hlt'
          exact ⟨u, by omega, h1, h2⟩
        · exact ⟨⟨k, by omega⟩, by simp, by simp; omega, by simp; omega⟩
    obtain ⟨u, _, h1, h2⟩ := hfind n le_rfl hj
    have hoff := csrOffset_succ_fin adj u
    set idx := j - csrOffset adj u.val
    have hidx : idx < (adj u).length := by omega
    have hget := hcsr.2 u idx hidx
    have heq : edgeB + csrOffset adj u.val + idx = edgeB + j := by omega
    rw [heq, hmem] at hget
    exact ⟨u, by rw [Fin.ext hget]; exact List.getElem_mem hidx⟩
  · rintro ⟨u, hu⟩
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hu
    refine ⟨csrOffset adj u.val + idx, ?_, ?_⟩
    · have h1 := csrOffset_succ_fin adj u
      have h2 := csrOffset_mono adj (by omega : u.val + 1 ≤ n)
      omega
    · rw [← Nat.add_assoc, hcsr.2 u idx hidx]
      exact congrArg Fin.val hget

private theorem csr_edge_lt_n {n : ℕ} {adj : Fin n → List (Fin n)} {offB edgeB : ℕ}
    {mem : ℕ → ℕ} (hcsr : CSRAt adj offB edgeB mem) {j : ℕ} (hj : j < csrOffset adj n) :
    mem (edgeB + j) < n := by
  have hfind : ∀ k ≤ n, j < csrOffset adj k →
      ∃ u : Fin n, u.val < k ∧ csrOffset adj u.val ≤ j ∧ j < csrOffset adj (u.val + 1) := by
    intro k
    induction k with
    | zero => intro _ hlt; simp [csrOffset] at hlt
    | succ k ih =>
      intro hk hlt
      by_cases hlt' : j < csrOffset adj k
      · obtain ⟨u, huk, h1, h2⟩ := ih (by omega) hlt'
        exact ⟨u, by omega, h1, h2⟩
      · exact ⟨⟨k, by omega⟩, by simp, by simp; omega, by simp; omega⟩
  obtain ⟨u, _, h1, h2⟩ := hfind n le_rfl hj
  have hoff := csrOffset_succ_fin adj u
  set idx := j - csrOffset adj u.val
  have hidx : idx < (adj u).length := by omega
  have hget := hcsr.2 u idx hidx
  have heq : edgeB + csrOffset adj u.val + idx = edgeB + j := by omega
  rw [heq] at hget
  rw [hget]
  exact ((adj u)[idx]'hidx).isLt

theorem dfs_card_visited_eq_length_finished {V : Type*} [DecidableEq V] (adj : V → List V)
    (k : ℕ) : ∀ (rs : List V),
      (dfs adj k rs).finished.Nodup ∧
      (∀ x, x ∈ (dfs adj k rs).visited ↔ x ∈ (dfs adj k rs).finished) ∧
      (dfs adj k rs).visited.card = (dfs adj k rs).finished.length := by
  suffices hgo : ∀ (rs : List V) (st : Cslib.Algorithms.Lean.DFS.State V),
      st.finished.Nodup → (∀ x, x ∈ st.visited ↔ x ∈ st.finished) →
      let t := rs.foldl (fun acc r => visit adj k r acc) st
      t.finished.Nodup ∧ (∀ x, x ∈ t.visited ↔ x ∈ t.finished) ∧
      t.visited.card = t.finished.length by
    intro rs
    exact hgo rs ⟨∅, []⟩ List.nodup_nil (by simp)
  intro rs
  induction rs with
  | nil =>
    intro st hnd heq
    dsimp only [List.foldl_nil]
    refine ⟨hnd, heq, ?_⟩
    have hset : st.visited = st.finished.toFinset := by
      ext x; simp [heq]
    rw [hset, List.toFinset_card_of_nodup hnd]
  | cons r rs ih =>
    intro st hnd heq
    rw [List.foldl_cons]
    have hstep : visit adj k r st =
        ⟨(visit adj k r ⟨st.visited, []⟩).visited,
          (visit adj k r ⟨st.visited, []⟩).finished ++ st.finished⟩ := by
      cases st; exact visit_eq_of_nil k r _ _
    obtain ⟨hnd1, hdis1, hvis1⟩ := visit_nil_struct adj k r st.visited
    rw [hstep]
    refine ih _ ?_ ?_
    · rw [List.nodup_append]
      exact ⟨hnd1, hnd, fun x hx1 y hy hxy => by subst hxy; exact hdis1 x hx1 ((heq x).mpr hy)⟩
    · intro x
      rw [hvis1 x, heq x, List.mem_append]; tauto

private theorem filter_dagSources_succ (G : Graph) {r : ℕ} (hr : r < G.n) :
    (dagSources G).filter (fun v => decide (v.val < r + 1)) =
      if (⟨r, hr⟩ : Fin G.n) ∈ dagSources G then
        (dagSources G).filter (fun v => decide (v.val < r)) ++ [⟨r, hr⟩]
      else
        (dagSources G).filter (fun v => decide (v.val < r)) := by
  have hgen : ∀ (l : List (Fin G.n)), l.Pairwise (·.val < ·.val) →
      l.filter (fun v => decide (v.val < r + 1)) =
        if (⟨r, hr⟩ : Fin G.n) ∈ l then
          l.filter (fun v => decide (v.val < r)) ++ [⟨r, hr⟩]
        else
          l.filter (fun v => decide (v.val < r)) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hpw
      obtain ⟨hall, hpw'⟩ := List.pairwise_cons.mp hpw
      by_cases har : a.val < r
      · have hne : (⟨r, hr⟩ : Fin G.n) ≠ a := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp only [List.filter_cons, har, decide_true, show a.val < r + 1 by omega,
          List.mem_cons, hne, false_or]
        rw [ih hpw']
        split_ifs <;> simp
      · by_cases haeq : a.val = r
        · have ha_fin : a = ⟨r, hr⟩ := Fin.ext haeq
          subst ha_fin
          have hfil1 : l.filter (fun v => decide (v.val < r + 1)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx; have := hall x hx; dsimp only at this; simp; omega
          have hfil2 : l.filter (fun v => decide (v.val < r)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx; have := hall x hx; dsimp only at this; simp; omega
          simp only [List.filter_cons, Nat.lt_succ_self, decide_true, Nat.lt_irrefl, decide_false,
            Bool.false_eq_true, List.mem_cons, true_or, ↓reduceIte, hfil1, hfil2, List.nil_append]
        · have hgt : r < a.val := by omega
          have hne : (⟨r, hr⟩ : Fin G.n) ≠ a := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hnot_l : (⟨r, hr⟩ : Fin G.n) ∉ l := fun hm => by
            have := hall _ hm; dsimp only at this; omega
          have hfil1 : l.filter (fun v => decide (v.val < r + 1)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx; have := hall x hx; simp; omega
          have hfil2 : l.filter (fun v => decide (v.val < r)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx; have := hall x hx; simp; omega
          simp only [List.filter_cons, show ¬(a.val < r + 1) by omega, show ¬(a.val < r) by omega,
            decide_false, List.mem_cons, hne, hnot_l, or_self, ↓reduceIte, hfil1, hfil2]
  refine hgen (dagSources G) (dagSources_pairwise_lt G)

/-! ### Pass 1: In-degree array (`incInDegStep`) -/

/-- Single edge step incrementing target in-degrees in the DAG CSR edge array. -/
def incInDegStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((edgeB, inDegB), k) => do
    let v ← Memory.read (edgeB + k)
    let c ← Memory.read (inDegB + v)
    Memory.write (inDegB + v) (c + 1)
    pure (k + 1)

/-- Realization precondition for `incInDegStep`. -/
def incInDegSafe (w : ℕ) (d : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((edgeB, inDegB), k) := d
  let v := s.mem (edgeB + k)
  Fits w (edgeB + k) ∧ Fits w (inDegB + v) ∧ Fits w (s.mem (inDegB + v) + 1) ∧ Fits w (k + 1)

theorem incInDegStep_realizes :
    Realizes .exact incInDegStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) incInDegSafe (fun _ _ => 0) := by
  unfold incInDegStep
  realize
  all_goals (
    rcases d with ⟨⟨edgeB, inDegB⟩, k⟩
    dsimp only [incInDegSafe] at *
    first | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2)

theorem memoryCost_incInDegStep (x : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (incInDegStep x) s = 3 := by
  rcases x with ⟨⟨eB, iB⟩, k⟩
  unfold incInDegStep
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_write, memoryCost_pure]

theorem incInDeg_spec {n w : ℕ} {adj : Fin n → List (Fin n)} {offB edgeB inDegB : ℕ}
    (hdisj : edgeB + csrOffset adj n ≤ inDegB) (hfit : Fits w (inDegB + n + csrOffset adj n + 1))
    {s : Memory.State}
    (hfr_e : edgeB + csrOffset adj n ≤ s.frontier) (hfr_i : inDegB + n ≤ s.frontier)
    (hcsr : CSRAt adj offB edgeB s.mem)
    (hzero : ∀ v : Fin n, s.mem (inDegB + v.val) = 0) :
    let m := csrOffset adj n
    let prog := iterate incInDegStep (edgeB, inDegB) m 0
    let t := (Memory.spec 0).clientState s prog
    iterationSafe incInDegStep incInDegSafe w (edgeB, inDegB) m 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 3 * m ∧
    t.frontier = s.frontier ∧
    (∀ v : Fin n, t.mem (inDegB + v.val) = 0 ↔ ∀ u : Fin n, v ∉ adj u) ∧
    (∀ a, a < inDegB ∨ inDegB + n ≤ a → t.mem a = s.mem a) := by
  set m := csrOffset adj n
  have hgo : ∀ (rem k : ℕ) (t : Memory.State),
      k + rem = m → t.frontier = s.frontier →
      (∀ v : Fin n, t.mem (inDegB + v.val) ≤ k) →
      (∀ v : Fin n, t.mem (inDegB + v.val) = 0 ↔ ∀ j < k, s.mem (edgeB + j) ≠ v.val) →
      (∀ a, a < inDegB ∨ inDegB + n ≤ a → t.mem a = s.mem a) →
      let p := iterate incInDegStep (edgeB, inDegB) rem k
      let t' := (Memory.spec 0).clientState t p
      iterationSafe incInDegStep incInDegSafe w (edgeB, inDegB) rem k t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t p) ∧
      memoryCost p t ≤ 3 * rem ∧
      t'.frontier = s.frontier ∧
      (∀ v : Fin n, t'.mem (inDegB + v.val) = 0 ↔ ∀ j < m, s.mem (edgeB + j) ≠ v.val) ∧
      (∀ a, a < inDegB ∨ inDegB + n ≤ a → t'.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro k t hsum hfr _ hiff hout
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientState_pure]; exact hfr,
        fun v => by unfold iterate; rw [clientState_pure]; simpa [show k = m by omega] using hiff v,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro k t hsum hfr hle hiff hout
      have hk : k < m := by omega
      have he_eq : t.mem (edgeB + k) = s.mem (edgeB + k) := hout _ (Or.inl (by omega))
      have hv_lt : s.mem (edgeB + k) < n := csr_edge_lt_n hcsr hk
      set vF : Fin n := ⟨s.mem (edgeB + k), hv_lt⟩
      have hv_le : t.mem (inDegB + vF.val) ≤ k := hle vF
      have hstep_safe : incInDegSafe w ((edgeB, inDegB), k) t := by
        dsimp only [incInDegSafe]
        rw [he_eq]
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by dsimp only [vF] at hv_le; omega), hfit.of_le (by omega)⟩
      have hstep_vh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (incInDegStep ((edgeB, inDegB), k))) := by
        unfold incInDegStep
        refine validHistory_read_bind (by omega) ?_
        rw [he_eq]
        exact validHistory_read_bind (by omega)
          (validHistory_write_bind (by omega) (hfit.of_le (by dsimp only [vF] at hv_le; omega))
            (validHistory_pure _ _ _))
      have hstep_res : (Memory.spec 0).clientResult t (incInDegStep ((edgeB, inDegB), k)) =
          k + 1 := by
        unfold incInDegStep
        rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_write,
          clientResult_pure]
      have hstep_st : (Memory.spec 0).clientState t (incInDegStep ((edgeB, inDegB), k)) =
          ⟨Function.update t.mem (inDegB + vF.val) (t.mem (inDegB + vF.val) + 1),
            t.frontier⟩ := by
        unfold incInDegStep
        rw [clientState_bind_read, he_eq, clientState_bind_read, clientState_bind_write,
          clientState_pure]
      set t₁ : Memory.State :=
        ⟨Function.update t.mem (inDegB + vF.val) (t.mem (inDegB + vF.val) + 1), t.frontier⟩
      have hrec := ih (k + 1) t₁ (by omega) hfr
        (fun u => by
          dsimp only [t₁]
          by_cases hu : u = vF
          · subst hu; rw [Function.update_self]; omega
          · rw [Function.update_of_ne (fun h => hu (Fin.ext (by omega)))]; have := hle u; omega)
        (fun u => by
          dsimp only [t₁]
          by_cases hu : u = vF
          · subst hu
            rw [Function.update_self]
            exact ⟨fun h => by omega, fun h => absurd rfl (h k (by omega))⟩
          · rw [Function.update_of_ne (fun h => hu (Fin.ext (by omega))), hiff u]
            constructor
            · intro h j hj
              by_cases hjk : j < k
              · exact h j hjk
              · rw [show j = k by omega]; exact fun he => hu (Fin.ext he.symm)
            · exact fun h j hj => h j (by omega))
        (fun a ha => by
          dsimp only [t₁]; rw [Function.update_of_ne (by omega)]; exact hout a ha)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold iterationSafe
        rw [hstep_res, hstep_st]; exact ⟨hstep_safe, hrec.1⟩
      · change (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
          (incInDegStep ((edgeB, inDegB), k) >>= fun a' =>
            iterate incInDegStep (edgeB, inDegB) rem a'))
        exact validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hrec.2.1)
      · change memoryCost (incInDegStep ((edgeB, inDegB), k) >>= fun a' =>
          iterate incInDegStep (edgeB, inDegB) rem a') t ≤ 3 * (rem + 1)
        rw [memoryCost_bind', memoryCost_incInDegStep, hstep_res, hstep_st]
        have := hrec.2.2.1; omega
      · change ((Memory.spec 0).clientState t (incInDegStep ((edgeB, inDegB), k) >>= fun a' =>
          iterate incInDegStep (edgeB, inDegB) rem a')).frontier = s.frontier
        rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.1
      · intro v
        change ((Memory.spec 0).clientState t (incInDegStep ((edgeB, inDegB), k) >>= fun a' =>
          iterate incInDegStep (edgeB, inDegB) rem a')).mem (inDegB + v.val) = 0 ↔ _
        rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.1 v
      · intro a ha
        change ((Memory.spec 0).clientState t (incInDegStep ((edgeB, inDegB), k) >>= fun a' =>
          iterate incInDegStep (edgeB, inDegB) rem a')).mem a = s.mem a
        rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.2 a ha
  have hres := hgo m 0 s (Nat.zero_add _) rfl (fun v => by rw [hzero v])
    (fun v => ⟨fun _ j hj => absurd hj (Nat.not_lt_zero _), fun _ => hzero v⟩) (fun _ _ => rfl)
  refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun v => ?_, hres.2.2.2.2.2⟩
  rw [hres.2.2.2.2.1 v]
  constructor
  · intro h u huv
    obtain ⟨j, hj, he⟩ := (exists_csr_edge_iff hcsr v).mpr ⟨u, huv⟩
    exact h j hj he
  · intro h j hj he
    obtain ⟨u, huv⟩ := (exists_csr_edge_iff hcsr v).mp ⟨j, hj, he⟩
    exact h u huv

/-! ### Pass 2: Source-rooted DFS (`dagDfsStep`) -/

/-- Single vertex step running DFS from zero-in-degree DAG sources. -/
def dagDfsStep :
    (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((((offB, edgeB), (visB, finB, stkB)), (inDegB, n, m)), (r, fc))) => do
    let deg ← Memory.read (inDegB + r)
    if deg = 0 then
      let fc' ← dfsVisitProg (((offB, edgeB), (visB, finB, stkB)), ((n, m), (r, fc)))
      pure (r + 1, fc')
    else
      pure (r + 1, fc)

/-- Realization precondition for `dagDfsStep`. -/
def dagDfsSafe (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((((offB, edgeB), (visB, finB, stkB)), (inDegB, n, m)), (r, fc)) := d
  DFSLayout offB edgeB visB finB stkB n m ∧
  r < n ∧ Fits w 1 ∧ Fits w (inDegB + n) ∧
  Fits w (offB + n + 1) ∧ Fits w (edgeB + m) ∧ Fits w (stkB + 3 * n + m + 4) ∧
  offB + n + 1 ≤ s.frontier ∧ edgeB + m ≤ s.frontier ∧ stkB + 3 * n ≤ s.frontier ∧
  ∃ (adj : Fin n → List (Fin n)) (vis : Finset (Fin n)),
    csrOffset adj n ≤ m ∧ fc + (n - vis.card) ≤ n ∧
    CSRAt adj offB edgeB s.mem ∧ VisAt vis visB s.mem

theorem dagDfsStep_realizes :
    Realizes .exact dagDfsStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) dagDfsSafe (fun _ _ => 0) := by
  unfold dagDfsStep
  realize [dfsVisitProg_realizes]
  all_goals (
    rcases d with ⟨⟨⟨⟨oB, eB⟩, ⟨vB, fB, sB⟩⟩, ⟨iB, n, m⟩⟩, ⟨r, fc⟩⟩
    dsimp only [dagDfsSafe] at h
    try dsimp only
    obtain ⟨hlay, hrn, hf1, hfi, hfo, hfe, hfs, hfro, hfre, hfrs, adj, vis, hmc, hcons,
      hcsr, hvis⟩ := h
    first
    | exact hfi.of_le (by omega)
    | exact hfs.of_le (by omega)
    | exact hlay
    | exact hrn
    | exact hfo
    | exact hfe
    | exact hfro
    | exact hfre
    | exact hfrs
    | exact ⟨adj, vis, hmc, hcons, hcsr, hvis⟩)

theorem memoryCost_dagDfsStep_pos
    (x : (((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (dagDfsStep x) s := by
  rcases x with ⟨⟨⟨⟨oB, eB⟩, ⟨vB, fB, sB⟩⟩, ⟨iB, n, m⟩⟩, ⟨r, fc⟩⟩
  unfold dagDfsStep
  rw [memoryCost_bind', memoryCost_read]
  omega

theorem dagDfs_spec (G : Graph) (hacyc : IsDigraphAcyclic (toDigraph G)) {w : ℕ}
    {offB edgeB inDegB visB finB stkB : ℕ}
    (hlo : offB + G.n + 1 ≤ inDegB) (hle : edgeB + csrOffset G.adj G.n ≤ inDegB)
    (hli : inDegB + G.n ≤ visB) (hlv : visB + G.n ≤ finB) (hlf : finB + G.n ≤ stkB)
    (hfit : Fits w (stkB + 3 * G.n + csrOffset G.adj G.n + 4))
    {s : Memory.State} (hfrs : stkB + 3 * G.n ≤ s.frontier)
    (hcsr : CSRAt G.adj offB edgeB s.mem)
    (hind : ∀ v : Fin G.n, s.mem (inDegB + v.val) = 0 ↔ ∀ u : Fin G.n, v ∉ G.adj u)
    (hvis0 : ∀ v : Fin G.n, s.mem (visB + v.val) = 0) :
    let m := csrOffset G.adj G.n
    let env := (((offB, edgeB), (visB, finB, stkB)), (inDegB, G.n, m))
    let prog := iterate dagDfsStep env G.n (0, 0)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe dagDfsStep dagDfsSafe w env G.n (0, 0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 29 * G.n + 12 * m ∧
    t.frontier = s.frontier ∧
    CSRAt G.adj offB edgeB t.mem ∧
    FinAt (dagOrder G).reverse finB t.mem ∧
    (∀ a, a < visB ∨ stkB + 3 * G.n ≤ a → t.mem a = s.mem a) := by
  set m := csrOffset G.adj G.n
  set env := (((offB, edgeB), (visB, finB, stkB)), (inDegB, G.n, m))
  have hlay : DFSLayout offB edgeB visB finB stkB G.n m :=
    ⟨Or.inl (by omega), Or.inl (by omega), hlv, hlf⟩
  have hgo : ∀ (rem r : ℕ) (t : Memory.State),
      r + rem = G.n → t.frontier = s.frontier →
      CSRAt G.adj offB edgeB t.mem →
      VisAt (dfs G.adj G.n ((dagSources G).filter fun v => decide (v.val < r))).visited visB t.mem →
      FinAt (dfs G.adj G.n ((dagSources G).filter fun v => decide (v.val < r))).finished.reverse
        finB t.mem →
      (∀ a, a < visB ∨ stkB + 3 * G.n ≤ a → t.mem a = s.mem a) →
      let st_r := dfs G.adj G.n ((dagSources G).filter fun v => decide (v.val < r))
      let p := iterate dagDfsStep env rem (r, st_r.finished.length)
      let t' := (Memory.spec 0).clientState t p
      let st_end := dfs G.adj G.n (dagSources G)
      iterationSafe dagDfsStep dagDfsSafe w env rem (r, st_r.finished.length) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t p) ∧
      memoryCost p t + 12 * st_r.finished.length + 12 * outDegreeSum G.adj st_r.finished ≤
        17 * rem + 12 * st_end.finished.length + 12 * outDegreeSum G.adj st_end.finished ∧
      t'.frontier = s.frontier ∧
      CSRAt G.adj offB edgeB t'.mem ∧
      FinAt st_end.finished.reverse finB t'.mem ∧
      (∀ a, a < visB ∨ stkB + 3 * G.n ≤ a → t'.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro r t hsum hfr hcsr_t hvis_t hfin_t hout_t
      have hr_eq : r = G.n := by omega
      have hfil_eq : (dagSources G).filter (fun v => decide (v.val < r)) = dagSources G := by
        rw [List.filter_eq_self]
        intro v _; simp [hr_eq, v.isLt]
      dsimp only
      rw [hfil_eq] at hvis_t hfin_t ⊢
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientState_pure]; exact hfr,
        by unfold iterate; rw [clientState_pure]; exact hcsr_t,
        by unfold iterate; rw [clientState_pure]; exact hfin_t,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout_t a ha⟩
    | succ rem ih =>
      intro r t hsum hfr hcsr_t hvis_t hfin_t hout_t
      have hr : r < G.n := by omega
      set rF : Fin G.n := ⟨r, hr⟩
      set st_r := dfs G.adj G.n ((dagSources G).filter fun v => decide (v.val < r))
      set st_next := dfs G.adj G.n ((dagSources G).filter fun v => decide (v.val < r + 1))
      have hcard_r := (dfs_card_visited_eq_length_finished G.adj G.n
        ((dagSources G).filter fun v => decide (v.val < r))).2.2
      have hcard_eq : st_r.visited.card = st_r.finished.length := hcard_r
      have hvis_le : st_r.visited.card ≤ G.n := by simpa using Finset.card_le_univ st_r.visited
      have hcons_r : st_r.finished.length + (G.n - st_r.visited.card) ≤ G.n := by omega
      have hstep_safe : dagDfsSafe w (env, (r, st_r.finished.length)) t :=
        ⟨hlay, hr, hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit, by omega, by omega, by omega,
          G.adj, st_r.visited, le_rfl, hcons_r, hcsr_t, hvis_t⟩
      have hind_t : t.mem (inDegB + r) = s.mem (inDegB + r) := hout_t _ (Or.inl (by omega))
      by_cases hsrc : rF ∈ dagSources G
      · have hdeg0 : t.mem (inDegB + r) = 0 :=
          hind_t.trans ((hind rF).mpr ((mem_dagSources_iff G rF).mp hsrc))
        have hst_next : st_next = visit G.adj G.n rF st_r := by
          dsimp only [st_next, st_r, dfs]
          rw [filter_dagSources_succ G hr, ite_eq_left hsrc, List.foldl_append, List.foldl_cons,
            List.foldl_nil]
        have hvisit_spec := dfsVisitProg_spec G.adj offB edgeB visB finB stkB hlay le_rfl
          (hfit.of_le (by omega)) (hfit.of_le (by omega)) hfit (hfit.of_le (by omega))
          rF st_r.finished.length st_r.visited hcons_r (by omega) (by omega) (by omega)
          hcsr_t hvis_t
        set res_r := visit G.adj G.n rF ⟨st_r.visited, []⟩
        have hst_split : st_next = ⟨res_r.visited, res_r.finished ++ st_r.finished⟩ := by
          rw [hst_next]
          have hst_eta : st_r = ⟨st_r.visited, st_r.finished⟩ := rfl
          rw [hst_eta]
          exact visit_eq_of_nil G.n rF st_r.visited st_r.finished
        have hres_len_le : res_r.finished.length + st_r.finished.length ≤ G.n := by
          have hnd_next := (dfs_card_visited_eq_length_finished G.adj G.n
            ((dagSources G).filter fun v => decide (v.val < r + 1))).2.2
          have hcard_le : st_next.visited.card ≤ G.n := by
            simpa using Finset.card_le_univ st_next.visited
          have : st_next.finished.length ≤ G.n := by
            change (dfs G.adj G.n _).visited.card = (dfs G.adj G.n _).finished.length at hnd_next
            dsimp only [st_next] at hcard_le ⊢; omega
          rw [hst_split, List.length_append] at this; exact this
        have hstep_res : (Memory.spec 0).clientResult t
            (dagDfsStep (env, (r, st_r.finished.length))) = (r + 1, st_next.finished.length) := by
          unfold dagDfsStep
          rw [clientResult_bind_read, hdeg0, ite_eq_left rfl, clientResult_bind,
            hvisit_spec.2.2.1, clientResult_pure, hst_split]
          simp only [List.length_append]; congr 1; omega
        have hstep_st : (Memory.spec 0).clientState t
            (dagDfsStep (env, (r, st_r.finished.length))) =
            (Memory.spec 0).clientState t
              (dfsVisitProg (((offB, edgeB), (visB, finB, stkB)),
                ((G.n, m), (r, st_r.finished.length)))) := by
          unfold dagDfsStep
          rw [clientState_bind_read, hdeg0, ite_eq_left rfl, clientState_bind, clientState_pure]
        have hstep_vh : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (dagDfsStep (env, (r, st_r.finished.length)))) := by
          unfold dagDfsStep
          refine validHistory_read_bind (by omega) ?_
          rw [hdeg0, ite_eq_left rfl]
          exact validHistory_bind_step hvisit_spec.1 (validHistory_pure _ _ _)
        have hstep_mc : memoryCost (dagDfsStep (env, (r, st_r.finished.length))) t ≤
            17 + 12 * res_r.finished.length + 12 * outDegreeSum G.adj res_r.finished := by
          unfold dagDfsStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            hdeg0, ite_eq_left rfl, memoryCost_bind', memoryCost_pure]
          have hvmc : memoryCost (dfsVisitProg (((offB, edgeB), (visB, finB, stkB)),
              ((G.n, m), (r, st_r.finished.length)))) t ≤
              12 * res_r.finished.length + 12 * outDegreeSum G.adj res_r.finished + 16 :=
            hvisit_spec.2.1
          omega
        set t₁ := (Memory.spec 0).clientState t
          (dfsVisitProg (((offB, edgeB), (visB, finB, stkB)),
            ((G.n, m), (r, st_r.finished.length))))
        have hfin_t₁ : FinAt st_next.finished.reverse finB t₁.mem := by
          rw [hst_split, List.reverse_append]
          refine finAt_append ?_ ?_
          · intro q hq
            have hq' : q < st_r.finished.length := by simpa using hq
            have heq := hvisit_spec.2.2.2.2.2.2.2 (finB + q) (by omega)
            rw [heq]; exact hfin_t q hq
          · rw [List.length_reverse]; exact hvisit_spec.2.2.2.2.2.2.1
        have hout_t₁ : ∀ a, a < visB ∨ stkB + 3 * G.n ≤ a → t₁.mem a = s.mem a := fun a ha =>
          (hvisit_spec.2.2.2.2.2.2.2 a (by omega)).trans (hout_t a ha)
        have hvis_t₁ : VisAt st_next.visited visB t₁.mem := by
          rw [hst_split]; exact hvisit_spec.2.2.2.2.2.1
        have hrec := ih (r + 1) t₁ (by omega) (hvisit_spec.2.2.2.1.trans hfr)
          hvisit_spec.2.2.2.2.1 hvis_t₁ hfin_t₁ hout_t₁
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold iterationSafe; rw [hstep_res, hstep_st]; exact ⟨hstep_safe, hrec.1⟩
        · change (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
            (dagDfsStep (env, (r, st_r.finished.length)) >>= fun a' =>
              iterate dagDfsStep env rem a'))
          exact validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hrec.2.1)
        · conv_lhs => unfold iterate
          rw [memoryCost_bind', hstep_res, hstep_st]
          have hrmc := hrec.2.2.1
          have hst_len :
              st_next.finished.length = res_r.finished.length + st_r.finished.length := by
            rw [hst_split, List.length_append]
          have hst_out : outDegreeSum G.adj st_next.finished =
              outDegreeSum G.adj res_r.finished + outDegreeSum G.adj st_r.finished := by
            rw [hst_split, outDegreeSum_append]
          dsimp only [st_r, st_next, t₁] at hrmc hstep_mc hst_len hst_out ⊢
          omega
        · change ((Memory.spec 0).clientState t (dagDfsStep (env, (r, st_r.finished.length)) >>=
            fun a' => iterate dagDfsStep env rem a')).frontier = s.frontier
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.1
        · change CSRAt G.adj offB edgeB ((Memory.spec 0).clientState t
            (dagDfsStep (env, (r, st_r.finished.length)) >>=
              fun a' => iterate dagDfsStep env rem a')).mem
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.1
        · change FinAt (dfs G.adj G.n (dagSources G)).finished.reverse finB
            ((Memory.spec 0).clientState t (dagDfsStep (env, (r, st_r.finished.length)) >>=
              fun a' => iterate dagDfsStep env rem a')).mem
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.2.1
        · intro a ha
          change ((Memory.spec 0).clientState t (dagDfsStep (env, (r, st_r.finished.length)) >>=
            fun a' => iterate dagDfsStep env rem a')).mem a = s.mem a
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.2.2 a ha
      · have hdeg_ne : t.mem (inDegB + r) ≠ 0 := fun h =>
          hsrc ((mem_dagSources_iff G rF).mpr ((hind rF).mp (hind_t.symm.trans h)))
        have hst_next : st_next = st_r := by
          dsimp only [st_next, st_r, dfs]
          rw [filter_dagSources_succ G hr, ite_eq_right hsrc]
        have hstep_res : (Memory.spec 0).clientResult t
            (dagDfsStep (env, (r, st_r.finished.length))) = (r + 1, st_next.finished.length) := by
          unfold dagDfsStep
          rw [clientResult_bind_read, ite_eq_right hdeg_ne, clientResult_pure, hst_next]
        have hstep_st : (Memory.spec 0).clientState t
            (dagDfsStep (env, (r, st_r.finished.length))) = t := by
          unfold dagDfsStep
          rw [clientState_bind_read, ite_eq_right hdeg_ne, clientState_pure]
        have hstep_vh : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (dagDfsStep (env, (r, st_r.finished.length)))) := by
          unfold dagDfsStep
          refine validHistory_read_bind (by omega) ?_
          rw [ite_eq_right hdeg_ne]; exact validHistory_pure _ _ _
        have hstep_mc : memoryCost (dagDfsStep (env, (r, st_r.finished.length))) t = 1 := by
          unfold dagDfsStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            ite_eq_right hdeg_ne, memoryCost_pure]
        have hvis_t' : VisAt st_next.visited visB t.mem := by rw [hst_next]; exact hvis_t
        have hfin_t' : FinAt st_next.finished.reverse finB t.mem := by rw [hst_next]; exact hfin_t
        have hrec := ih (r + 1) t (by omega) hfr hcsr_t hvis_t' hfin_t' hout_t
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold iterationSafe; rw [hstep_res, hstep_st]; exact ⟨hstep_safe, hrec.1⟩
        · change (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
            (dagDfsStep (env, (r, st_r.finished.length)) >>= fun a' =>
              iterate dagDfsStep env rem a'))
          exact validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hrec.2.1)
        · conv_lhs => unfold iterate
          rw [memoryCost_bind', hstep_mc, hstep_res, hstep_st]
          have hrmc := hrec.2.2.1
          have hst_len : st_next.finished.length = st_r.finished.length :=
            congrArg (·.finished.length) hst_next
          have hst_out : outDegreeSum G.adj st_next.finished = outDegreeSum G.adj st_r.finished :=
            congrArg (fun x => outDegreeSum G.adj x.finished) hst_next
          dsimp only [st_r, st_next] at hrmc hst_len hst_out ⊢
          omega
        · change ((Memory.spec 0).clientState t (dagDfsStep (env, (r, st_r.finished.length)) >>=
            fun a' => iterate dagDfsStep env rem a')).frontier = s.frontier
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.1
        · change CSRAt G.adj offB edgeB ((Memory.spec 0).clientState t
            (dagDfsStep (env, (r, st_r.finished.length)) >>=
              fun a' => iterate dagDfsStep env rem a')).mem
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.1
        · change FinAt (dfs G.adj G.n (dagSources G)).finished.reverse finB
            ((Memory.spec 0).clientState t (dagDfsStep (env, (r, st_r.finished.length)) >>=
              fun a' => iterate dagDfsStep env rem a')).mem
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.2.1
        · intro a ha
          change ((Memory.spec 0).clientState t (dagDfsStep (env, (r, st_r.finished.length)) >>=
            fun a' => iterate dagDfsStep env rem a')).mem a = s.mem a
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.2.2 a ha
  have hfil0 : (dagSources G).filter (fun v => decide (v.val < 0)) = [] := by
    rw [List.filter_eq_nil_iff]; intro v _; simp
  have hres := hgo G.n 0 s (Nat.zero_add _) rfl hcsr
    (by
      rw [hfil0]; intro v
      simp only [dfs, List.foldl_nil, Finset.notMem_empty]
      exact hvis0 v)
    (by
      rw [hfil0]; intro q hq
      simp only [dfs, List.foldl_nil, List.reverse_nil, List.length_nil] at hq
      omega)
    (fun _ _ => rfl)
  simp only [hfil0, dfs, List.foldl_nil, List.length_nil, outDegreeSum, List.map_nil,
    List.sum_nil, Nat.mul_zero, Nat.add_zero] at hres
  have hlen_ord : (dagOrder G).length = G.n := length_dagOrder hacyc
  have hnd_ord : (dagOrder G).Nodup := (isTopologicalOrder_dagOrder hacyc).nodup
  have hout_le : outDegreeSum G.adj (dagOrder G) ≤ m := outDegreeSum_le_csrOffset G.adj hnd_ord
  refine ⟨hres.1, hres.2.1, ?_, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2.1, hres.2.2.2.2.2.2⟩
  have hmc : memoryCost (iterate dagDfsStep env G.n (0, 0)) s ≤
      17 * G.n + 12 * (dagOrder G).length + 12 * outDegreeSum G.adj (dagOrder G) := hres.2.2.1
  dsimp only [env, m] at hmc ⊢
  omega

/-! ### Pass 3: Build `ordB` and `posB` from `finB` (`buildOrdPosStep`) -/

/-- Single step inverting finishing order into topological order and position arrays. -/
def buildOrdPosStep : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((((finB, ordB), posB), n), i) => do
    let u ← Memory.read (finB + (n - 1 - i))
    Memory.write (ordB + i) u
    Memory.write (posB + u) i
    pure (i + 1)

/-- Realization precondition for `buildOrdPosStep`. -/
def buildOrdPosSafe (w : ℕ) (d : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((((finB, ordB), posB), n), i) := d
  let u := s.mem (finB + (n - 1 - i))
  1 ≤ n ∧ i < n ∧ Fits w (finB + n) ∧ Fits w (ordB + n) ∧ Fits w (posB + u) ∧ Fits w (i + 1)

theorem buildOrdPosStep_realizes :
    Realizes .exact buildOrdPosStep (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) buildOrdPosSafe (fun _ _ => 0) := by
  unfold buildOrdPosStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨⟨fB, oB⟩, pB⟩, n⟩, i⟩
    dsimp only [buildOrdPosSafe] at *
    first
    | exact h.1
    | exact Nat.le_sub_of_add_le (by omega)
    | exact h.2.2.1.of_le (by omega)
    | exact h.2.2.2.1.of_le (by omega)
    | exact h.2.2.2.2.1)

theorem memoryCost_buildOrdPosStep (x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (buildOrdPosStep x) s = 3 := by
  rcases x with ⟨⟨⟨⟨fB, oB⟩, pB⟩, n⟩, i⟩
  unfold buildOrdPosStep
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_write, clientState_write,
    memoryCost_bind', memoryCost_write, memoryCost_pure]

theorem buildOrdPos_spec (G : Graph) (hacyc : IsDigraphAcyclic (toDigraph G)) {w : ℕ}
    {finB ordB posB : ℕ} (hfo : finB + G.n ≤ ordB) (hop : ordB + G.n ≤ posB)
    (hfit : Fits w (posB + G.n + 1)) {s : Memory.State} (hfrp : posB + G.n ≤ s.frontier)
    (hfin : FinAt (dagOrder G).reverse finB s.mem) :
    let prog := iterate buildOrdPosStep (((finB, ordB), posB), G.n) G.n 0
    let t := (Memory.spec 0).clientState s prog
    iterationSafe buildOrdPosStep buildOrdPosSafe w (((finB, ordB), posB), G.n) G.n 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 3 * G.n ∧
    t.frontier = s.frontier ∧
    (∀ i (hi : i < G.n),
      t.mem (ordB + i) = ((dagOrder G)[i]'(by rw [length_dagOrder hacyc]; exact hi)).val) ∧
    (∀ u : Fin G.n, t.mem (posB + u.val) = dagPos G u) ∧
    (∀ a, a < ordB ∨ posB + G.n ≤ a → t.mem a = s.mem a) := by
  have hlen := length_dagOrder hacyc
  have hgo : ∀ (rem i : ℕ) (t : Memory.State),
      (hsum : i + rem = G.n) → t.frontier = s.frontier →
      (∀ j (hj : j < i),
        t.mem (ordB + j) = ((dagOrder G)[j]'(by omega)).val) →
      (∀ u : Fin G.n, dagPos G u < i → t.mem (posB + u.val) = dagPos G u) →
      (∀ a, a < ordB ∨ posB + G.n ≤ a → t.mem a = s.mem a) →
      let p := iterate buildOrdPosStep (((finB, ordB), posB), G.n) rem i
      let t' := (Memory.spec 0).clientState t p
      iterationSafe buildOrdPosStep buildOrdPosSafe w (((finB, ordB), posB), G.n) rem i t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t p) ∧
      memoryCost p t ≤ 3 * rem ∧
      t'.frontier = s.frontier ∧
      (∀ j (hj : j < G.n), t'.mem (ordB + j) = ((dagOrder G)[j]'(by omega)).val) ∧
      (∀ u : Fin G.n, t'.mem (posB + u.val) = dagPos G u) ∧
      (∀ a, a < ordB ∨ posB + G.n ≤ a → t'.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro i t hsum hfr hord hpos hout
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientState_pure]; exact hfr,
        fun j hj => by unfold iterate; rw [clientState_pure]; exact hord j (by omega),
        fun u => by
          unfold iterate; rw [clientState_pure]; exact hpos u (by have := dagPos_lt hacyc u; omega),
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro i t hsum hfr hord hpos hout
      have hi : i < G.n := by omega
      set u := (dagOrder G)[i]'(by omega)
      have hpu : dagPos G u = i := dagPos_getElem_dagOrder hacyc hi
      have hfin_i : t.mem (finB + (G.n - 1 - i)) = u.val := by
        rw [hout _ (Or.inl (by omega))]
        have hrev := hfin (G.n - 1 - i) (by simp [hlen]; omega)
        rw [hrev, List.getElem_reverse]
        congr 1; congr 1; omega
      have hstep_safe : buildOrdPosSafe w ((((finB, ordB), posB), G.n), i) t := by
        dsimp only [buildOrdPosSafe]
        rw [hfin_i]
        exact ⟨by omega, hi, hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by have := u.isLt; omega), hfit.of_le (by omega)⟩
      have hstep_vh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (buildOrdPosStep ((((finB, ordB), posB), G.n), i))) := by
        unfold buildOrdPosStep
        refine validHistory_read_bind (by omega) ?_
        rw [hfin_i]
        exact validHistory_write_bind (by omega) (hfit.of_le (by have := u.isLt; omega))
          (validHistory_write_bind (by dsimp only; have := u.isLt; omega) (hfit.of_le (by omega))
            (validHistory_pure _ _ _))
      have hstep_res : (Memory.spec 0).clientResult t
          (buildOrdPosStep ((((finB, ordB), posB), G.n), i)) = i + 1 := by
        unfold buildOrdPosStep
        rw [clientResult_bind_read, clientResult_bind_write, clientResult_bind_write,
          clientResult_pure]
      set t₁ : Memory.State :=
        ⟨Function.update (Function.update t.mem (ordB + i) u.val) (posB + u.val) i, t.frontier⟩
      have hstep_st : (Memory.spec 0).clientState t
          (buildOrdPosStep ((((finB, ordB), posB), G.n), i)) = t₁ := by
        unfold buildOrdPosStep
        rw [clientState_bind_read, hfin_i, clientState_bind_write, clientState_bind_write,
          clientState_pure]
      have hrec := ih (i + 1) t₁ (by omega) hfr
        (fun j hj => by
          dsimp only [t₁]
          rw [Function.update_of_ne (by omega)]
          by_cases hji : j = i
          · subst hji; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hord j (by omega))
        (fun x hx => by
          dsimp only [t₁]
          by_cases hxu : x = u
          · subst hxu; rw [Function.update_self, hpu]
          · rw [Function.update_of_ne (fun h => hxu (Fin.ext (by omega))),
              Function.update_of_ne (by have := x.isLt; omega)]
            have hne : dagPos G x ≠ i := fun h => hxu (dagPos_injective hacyc (h.trans hpu.symm))
            exact hpos x (by omega))
        (fun a ha => by
          dsimp only [t₁]
          rw [Function.update_of_ne (by have := u.isLt; omega),
            Function.update_of_ne (by omega)]
          exact hout a ha)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold iterationSafe; rw [hstep_res, hstep_st]; exact ⟨hstep_safe, hrec.1⟩
      · change (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
          (buildOrdPosStep ((((finB, ordB), posB), G.n), i) >>= fun a' =>
            iterate buildOrdPosStep (((finB, ordB), posB), G.n) rem a'))
        exact validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hrec.2.1)
      · change memoryCost (buildOrdPosStep ((((finB, ordB), posB), G.n), i) >>= fun a' =>
          iterate buildOrdPosStep (((finB, ordB), posB), G.n) rem a') t ≤ 3 * (rem + 1)
        rw [memoryCost_bind', memoryCost_buildOrdPosStep, hstep_res, hstep_st]
        have := hrec.2.2.1; omega
      · change ((Memory.spec 0).clientState t (buildOrdPosStep ((((finB, ordB), posB), G.n), i) >>=
          fun a' => iterate buildOrdPosStep (((finB, ordB), posB), G.n) rem a')).frontier =
          s.frontier
        rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.1
      · intro j hj
        change ((Memory.spec 0).clientState t (buildOrdPosStep ((((finB, ordB), posB), G.n), i) >>=
          fun a' => iterate buildOrdPosStep (((finB, ordB), posB), G.n) rem a')).mem (ordB + j) = _
        rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.1 j hj
      · intro x
        change ((Memory.spec 0).clientState t (buildOrdPosStep ((((finB, ordB), posB), G.n), i) >>=
          fun a' => iterate buildOrdPosStep (((finB, ordB), posB), G.n) rem a')).mem
            (posB + x.val) = _
        rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.2.1 x
      · intro a ha
        change ((Memory.spec 0).clientState t (buildOrdPosStep ((((finB, ordB), posB), G.n), i) >>=
          fun a' => iterate buildOrdPosStep (((finB, ordB), posB), G.n) rem a')).mem a = s.mem a
        rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.2.2 a ha
  exact hgo G.n 0 s (Nat.zero_add _) rfl (fun _ hj => absurd hj (Nat.not_lt_zero _))
    (fun _ hj => absurd hj (Nat.not_lt_zero _)) (fun _ _ => rfl)

/-! ### Standalone pass wrappers for flat `realize` composition -/

/-- Iterated Word-RAM pass computing vertex in-degrees from the CSR edge array. -/
@[expose] def incInDegProg : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | env => iterate incInDegStep env.1 env.2 0

theorem incInDegProg_realizes :
    Realizes .exact incInDegProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe incInDegStep incInDegSafe w d.1 d.2 0 s)
      (fun _ _ => 0) := by
  unfold incInDegProg
  have hq : ∀ x s, 1 ≤ memoryCost (incInDegStep x) s := fun x s => by
    rw [memoryCost_incInDegStep]; omega
  realize [incInDegStep_realizes, hq]
  have hconv : ∀ (rem i : ℕ) (s : Memory.State),
      iterationSafe incInDegStep incInDegSafe w d.1 rem i s →
      iterationSafe (fun x => incInDegStep (x.1.1, x.2))
        (fun w x s => incInDegSafe w (x.1.1, x.2) s) w d rem i s := by
    intro rem; induction rem with
    | zero => intro _ _ _; trivial
    | succ r ih => intro i s ⟨h1, h2⟩; exact ⟨h1, ih _ _ h2⟩
  exact hconv d.2 0 s h

/-- Iterated Word-RAM pass visiting all zero-in-degree sources to produce finishing order. -/
@[expose] def dagDfsProg : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | env => iterate dagDfsStep env env.2.2.1 (0, 0)

theorem dagDfsProg_realizes :
    Realizes .exact dagDfsProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe dagDfsStep dagDfsSafe w d d.2.2.1 (0, 0) s)
      (fun _ _ => 0) := by
  unfold dagDfsProg
  have hq : ∀ x s, 1 ≤ memoryCost (dagDfsStep x) s := memoryCost_dagDfsStep_pos
  realize [dagDfsStep_realizes, hq]
  exact h

/-- Iterated Word-RAM pass building topological order and inverse position arrays. -/
@[expose] def buildOrdPosProg : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | env => iterate buildOrdPosStep env env.2 0

theorem buildOrdPosProg_realizes :
    Realizes .exact buildOrdPosProg (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe buildOrdPosStep buildOrdPosSafe w d d.2 0 s)
      (fun _ _ => 0) := by
  unfold buildOrdPosProg
  have hq : ∀ x s, 1 ≤ memoryCost (buildOrdPosStep x) s := fun x s => by
    rw [memoryCost_buildOrdPosStep]; omega
  realize [buildOrdPosStep_realizes, hq]
  exact h

theorem incInDegProg_eq_iterate (env : (ℕ × ℕ) × ℕ) :
    incInDegProg env = iterate incInDegStep env.1 env.2 0 := rfl

theorem dagDfsProg_eq_iterate (env : ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) :
    dagDfsProg env = iterate dagDfsStep env env.2.2.1 (0, 0) := rfl

theorem buildOrdPosProg_eq_iterate (env : ((ℕ × ℕ) × ℕ) × ℕ) :
    buildOrdPosProg env = iterate buildOrdPosStep env env.2 0 := rfl

end Papers.arxiv_2605_13074
