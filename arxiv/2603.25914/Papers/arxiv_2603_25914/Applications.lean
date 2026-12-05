module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Kun Ko, "An $Ω((\log n/\log\log
   n)^2)$ Cell-Probe Lower Bound for Dynamic Boolean Data Structures", arXiv:2603.25914,
   https://arxiv.org/abs/2603.25914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25914.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Applications: Pătraşcu's Reductions (Section 1.2 of arXiv:2603.25914)

Formalizes the three dynamic data structure reductions from the Multiphase Problem with Inner
Product over `𝔽₂` (`main.tex` lines 306–336, Corollary 1.6, following Pătraşcu [STOC 2010]):

* **Problem 1.3 (`prob:multiplication`)**: Dynamic Matrix-Vector Multiplication over `𝔽₂`
  (identity reduction).
* **Problem 1.4 (`prob:path`)**: Dynamic `k`-Path Parity on a directed graph (`k ≥ 2`).
* **Problem 1.5 (`prob:erickson`)**: Erickson's Problem (Counting Version), using two sentinel
  columns so the maximum entry after incrementing row `q` by `2` is always `4`.
-/

public section

namespace Papers.arxiv_2603_25914

open Cslib Cslib.CellProbe Cslib.BitString
open scoped BigOperators

/-! ### Helper: `ZMod 2` dot-product equivalence with `Cslib.BitString` dot product -/

/-- The `𝔽₂` inner product `(s ⬝ᵥ x : Bool)` equals
`decide ((∑ j, bit s j * bit x j : ZMod 2) = 1)`. -/
theorem dotProduct_bool_eq_decide_zmod2 {n : ℕ} (s x : BitString n) :
    (s ⬝ᵥ x) = decide ((∑ j : Fin n,
      (if s j then (1 : ZMod 2) else 0) * (if x j then 1 else 0)) = 1) := by
  -- Both sides are `Bool` equal to the parity of `#{j | s j = true ∧ x j = true}`.
  have hdot : s ⬝ᵥ x =
      decide (Odd (Finset.univ.filter fun j : Fin n => s j = true ∧ x j = true).card) := by
    change (∑ j : Fin n, s j * x j) = _
    have hsum : ∀ (S : Finset (Fin n)),
        (∑ j ∈ S, (s j && x j)) =
          decide (Odd (S.filter fun j => s j = true ∧ x j = true).card) := by
      intro S
      classical
      induction S using Finset.induction with
      | empty => simp [Bool.zero_eq_false]
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.filter_insert]
        by_cases hsa : s a = true ∧ x a = true
        · have hcard : (insert a (S.filter fun j => s j = true ∧ x j = true)).card =
              (S.filter fun j => s j = true ∧ x j = true).card + 1 :=
            Finset.card_insert_of_notMem (by simp [ha])
          simp only [hsa, and_self, ↓reduceIte, hcard, Bool.and_self, ih]
          cases hodd : decide (Odd (S.filter fun j => s j = true ∧ x j = true).card)
          · have hne : ¬Odd (S.filter fun j => s j = true ∧ x j = true).card := by
              simpa using hodd
            have hodd' : Odd ((S.filter fun j => s j = true ∧ x j = true).card + 1) :=
              (Nat.not_odd_iff_even.mp hne).add_one
            rw [decide_eq_true hodd']
            rfl
          · have ho : Odd (S.filter fun j => s j = true ∧ x j = true).card := by
              simpa using hodd
            have hne' : ¬Odd ((S.filter fun j => s j = true ∧ x j = true).card + 1) :=
              Nat.not_odd_iff_even.mpr (ho.add_odd odd_one)
            rw [decide_eq_false hne']
            rfl
        · simp only [hsa, ↓reduceIte]
          have hfalse : (s a && x a) = false := by
            cases h1 : s a <;> cases h2 : x a <;> simp_all
          rw [hfalse, ih, Bool.add_eq_xor, Bool.false_xor]
    have hmul : (fun j : Fin n => s j * x j) = (fun j : Fin n => s j && x j) := by
      funext j; rfl
    rw [hmul, hsum Finset.univ]
  have hzmod : (∑ j : Fin n, (if s j then (1 : ZMod 2) else 0) * (if x j then 1 else 0)) =
      ((Finset.univ.filter fun j : Fin n => s j = true ∧ x j = true).card : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases s j <;> cases x j <;> simp
  rw [hdot, hzmod]
  -- `decide (Odd c) = decide ((c : ZMod 2) = 1)` for all `c : ℕ`:
  have hparity (c : ℕ) : decide (Odd c) = decide ((c : ZMod 2) = 1) := by
    have hiff : Odd c ↔ (c : ZMod 2) = 1 := by
      rw [Nat.odd_iff]
      constructor
      · intro h
        have h1 : (c : ZMod 2).val = (1 : ZMod 2).val := by
          rw [ZMod.val_natCast, h]; rfl
        exact ZMod.val_injective 2 h1
      · intro h
        have h1 := congrArg ZMod.val h
        simpa [ZMod.val_natCast, ZMod.val_one] using h1
    exact decide_eq_decide.mpr hiff
  exact hparity _

/-! ### Reduction 1: Dynamic Matrix-Vector Multiplication over `𝔽₂` (Problem 1.3) -/

/-- Any data structure for Dynamic Matrix-Vector Multiplication over `𝔽₂` (`prob:multiplication`)
is directly a data structure for the Multiphase Problem with Inner Product over `𝔽₂`. -/
def dynamicMatVecF2_to_multiphase {m n cells w t_u t_tot : ℕ}
    (ds : DynamicMatVecF2 m n cells w t_u t_tot) :
    MultiphaseDataStructure (m := m) (n := n) innerProductBool cells w t_u t_tot :=
  ds

/-! ### Reduction 2: Dynamic `k`-Path Parity (Problem 1.4) -/

/-- Reduction from the Multiphase Problem with Inner Product over `𝔽₂` to Dynamic `k`-Path
Parity (`prob:path`) for any `k ≥ 2` on a `(m + n + (k - 1))`-vertex directed DAG. -/
def dynamicKPathParity_to_multiphase {m n k cells w t_u t_tot : ℕ} (hk : 2 ≤ k)
    (ds : DynamicKPathParityDataStructure (m + n + (k - 1)) k cells w t_u t_tot) :
    MultiphaseDataStructure (m := m) (n := n) innerProductBool cells w t_u t_tot :=
  let V := m + n + (k - 1)
  let uIdx (q : Fin m) : Fin V := ⟨q.1, by omega⟩
  let vIdx (j : Fin n) : Fin V := ⟨m + j.1, by omega⟩
  let tIdx (r : Fin (k - 1)) : Fin V := ⟨m + n + r.1, by omega⟩
  let initGraph (vecS : Fin m → BitString n) : Fin V → Fin V → Bool := fun a b =>
    if ha : a.1 < m then
      if hb : m ≤ b.1 ∧ b.1 < m + n then vecS ⟨a.1, ha⟩ ⟨b.1 - m, by omega⟩
      else false
    else if ha2 : m + n ≤ a.1 ∧ a.1 < m + n + (k - 1) then
      decide (b.1 = a.1 + 1 ∧ b.1 < V)
    else false
  { preprocess := fun vecS => ds.preprocess (initGraph vecS)
    updateStep := fun t op => ds.updateEdge t (vIdx op.1, tIdx ⟨0, by omega⟩, op.2)
    queryTree := fun q => ds.queryPair (uIdx q, tIdx ⟨k - 2, by omega⟩)
    update_depth_le := fun t op => ds.update_depth_le t _
    query_depth_le := fun q => ds.query_depth_le _
    correct := fun vecS X q => by
      dsimp only
      set ops : List (MultiphaseUpdateOp n) := List.ofFn fun i : Fin n => (i, X i)
      set eops : List (Fin V × Fin V × Bool) :=
        ops.map fun op => (vIdx op.1, tIdx ⟨0, by omega⟩, op.2)
      -- Relate `(⟨preprocess, updateStep⟩.runSeq ops).2` to
      -- `(⟨preprocess, updateEdge⟩.runSeq eops).2`.
      have hrun : ∀ (t₀ : ℕ) (mem : Mem cells w) (l : List (MultiphaseUpdateOp n)),
          ((IndexedScheme.mk (ds.preprocess (initGraph vecS))
            (fun t op => ds.updateEdge t (vIdx op.1, tIdx ⟨0, by omega⟩, op.2))).runInterval
              t₀ mem l).2 =
          ((IndexedScheme.mk (ds.preprocess (initGraph vecS)) ds.updateEdge).runInterval
            t₀ mem (l.map fun op => (vIdx op.1, tIdx ⟨0, by omega⟩, op.2))).2 := by
        intro t₀ mem l
        induction l generalizing t₀ mem with
        | nil => rfl
        | cons op rest ih =>
          simp only [List.map_cons, IndexedScheme.runInterval_cons]
          exact ih (t₀ + 1) _
      have hcorr := ds.correct (initGraph vecS) eops (uIdx q) (tIdx ⟨k - 2, by omega⟩)
      dsimp only [IndexedScheme.runSeq] at hcorr ⊢
      rw [hrun 0 _ ops, hcorr]
      -- Compute the final graph `Gfinal` after `eops`:
      set Gfinal := eops.foldl
        (fun G op => fun a b => if a = op.1 ∧ b = op.2.1 then op.2.2 else G a b) (initGraph vecS)
      have hGfinal : ∀ a b : Fin V,
          Gfinal a b =
            if ha : a.1 < m then
              if hb : m ≤ b.1 ∧ b.1 < m + n then vecS ⟨a.1, ha⟩ ⟨b.1 - m, by omega⟩ else false
            else if ha1 : m ≤ a.1 ∧ a.1 < m + n then
              if b.1 = m + n then X ⟨a.1 - m, by omega⟩ else false
            else
              decide (b.1 = a.1 + 1 ∧ b.1 < V) := by
        -- Prove by induction on the suffix of `Fin n` updates in `eops`.
        have hfold : ∀ (l : List (MultiphaseUpdateOp n)) (G : Fin V → Fin V → Bool),
            (∀ a b : Fin V, (l.map fun op => (vIdx op.1, tIdx ⟨0, by omega⟩, op.2)).foldl
              (fun G op => fun a b => if a = op.1 ∧ b = op.2.1 then op.2.2 else G a b) G a b =
              match l.reverse.find? (fun op => decide (a = vIdx op.1 ∧ b = tIdx ⟨0, by omega⟩)) with
              | some op => op.2
              | none => G a b) := by
          intro l
          induction l with
          | nil => intro G a b; rfl
          | cons op rest ih =>
            intro G a b
            simp only [List.map_cons, List.foldl_cons, ih, List.reverse_cons, List.find?_append]
            cases hfind : rest.reverse.find?
                (fun op' => decide (a = vIdx op'.1 ∧ b = tIdx ⟨0, by omega⟩)) with
            | some op' => simp
            | none =>
              simp only [List.find?_singleton]
              by_cases h : a = vIdx op.1 ∧ b = tIdx ⟨0, by omega⟩
              · simp [h]
              · simp [h]
        intro a b
        change (eops.foldl
          (fun G op => fun a b => if a = op.1 ∧ b = op.2.1 then op.2.2 else G a b)
          (initGraph vecS) a b) = _
        dsimp only [eops]
        rw [hfold ops (initGraph vecS) a b]
        by_cases ha : a.1 < m
        · have hnone : ops.reverse.find?
              (fun op => decide (a = vIdx op.1 ∧ b = tIdx ⟨0, by omega⟩)) = none := by
            rw [List.find?_eq_none]
            intro op _
            simp only [decide_eq_true_eq, not_and]
            intro heq
            have := congrArg Fin.val heq
            dsimp [vIdx] at this; omega
          rw [hnone]
          simp [initGraph, ha]
        · by_cases ha1 : m ≤ a.1 ∧ a.1 < m + n
          · by_cases hb0 : b.1 = m + n
            · have hb_eq : b = tIdx ⟨0, by omega⟩ := Fin.ext (by dsimp [tIdx]; omega)
              have ha_eq : a = vIdx ⟨a.1 - m, by omega⟩ := Fin.ext (by dsimp [vIdx]; omega)
              have hmem : (⟨a.1 - m, by omega⟩, X ⟨a.1 - m, by omega⟩) ∈ ops.reverse := by
                rw [List.mem_reverse, List.mem_ofFn]
                exact ⟨⟨a.1 - m, by omega⟩, rfl⟩
              have hex : ∃ op ∈ ops.reverse,
                  decide (a = vIdx op.1 ∧ b = tIdx ⟨0, by omega⟩) = true :=
                ⟨_, hmem, decide_eq_true ⟨ha_eq, hb_eq⟩⟩
              obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
              have hop_mem : op ∈ ops := List.mem_reverse.mp (List.mem_of_find?_eq_some hop)
              have hop_cond : a = vIdx op.1 ∧ b = tIdx ⟨0, by omega⟩ :=
                of_decide_eq_true (List.find?_some (p := fun op : MultiphaseUpdateOp n =>
                  decide (a = vIdx op.1 ∧ b = tIdx ⟨0, by omega⟩)) hop)
              rw [List.mem_ofFn] at hop_mem
              obtain ⟨j, rfl⟩ := hop_mem
              have hj : j = ⟨a.1 - m, by omega⟩ := by
                have hv : a.1 = m + j.1 := by simpa [vIdx] using congrArg Fin.val hop_cond.1
                exact Fin.ext (show j.1 = a.1 - m by omega)
              rw [hop]
              simp [hj, ha, ha1, hb0]
            · have hnone : ops.reverse.find?
                  (fun op => decide (a = vIdx op.1 ∧ b = tIdx ⟨0, by omega⟩)) = none := by
                rw [List.find?_eq_none]
                intro op _
                simp only [decide_eq_true_eq, not_and]
                intro _ heq
                have := congrArg Fin.val heq
                dsimp [tIdx] at this; omega
              rw [hnone]
              simp [initGraph, ha, ha1, hb0, show ¬(m + n ≤ a.1) by omega]
          · have hnone : ops.reverse.find?
                (fun op => decide (a = vIdx op.1 ∧ b = tIdx ⟨0, by omega⟩)) = none := by
              rw [List.find?_eq_none]
              intro op _
              simp only [decide_eq_true_eq, not_and]
              intro heq
              have := congrArg Fin.val heq
              dsimp [vIdx] at this; omega
            have ha2 : m + n ≤ a.1 ∧ a.1 < m + n + (k - 1) := ⟨by omega, by omega⟩
            rw [hnone]
            simp [initGraph, ha, ha1, ha2]
      -- Compute `(mat ^ k) (uIdx q) (tIdx ⟨k - 2, _⟩)` over `ZMod 2`.
      set mat : Matrix (Fin V) (Fin V) (ZMod 2) :=
        Matrix.of fun a b => if Gfinal a b then 1 else 0
      -- Step A: For all `r < k - 1` and `j : Fin n`, `(mat ^ (r + 1)) (vIdx j) (tIdx r)` equals
      -- `if X j then 1 else 0`, since for `r ≥ 1`, `mat a (tIdx r) = 1` iff `a = tIdx (r - 1)`.
      have hchain : ∀ (r : ℕ) (hr : r < k - 1) (j : Fin n),
          (mat ^ (r + 1)) (vIdx j) (tIdx ⟨r, hr⟩) = (if X j then 1 else 0) := by
        intro r
        induction r with
        | zero =>
          intro hr j
          simp only [mat, hGfinal]
          have h1 : ¬((vIdx j).1 < m) := by dsimp [vIdx]; omega
          have h2 : m ≤ (vIdx j).1 ∧ (vIdx j).1 < m + n := by dsimp [vIdx]; omega
          have h3 : (tIdx ⟨0, hr⟩).1 = m + n := rfl
          have h4 : (⟨(vIdx j).1 - m, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [vIdx]; omega)
          simp [h1, h2, h3, h4]
        | succ r ih =>
          intro hr j
          rw [pow_succ, Matrix.mul_apply]
          have hcol : ∀ c : Fin V, mat c (tIdx ⟨r + 1, hr⟩) =
              if c = tIdx ⟨r, by omega⟩ then 1 else 0 := by
            intro c
            simp only [mat, Matrix.of_apply, hGfinal]
            by_cases hc0 : c.1 < m
            · have hne : c ≠ tIdx ⟨r, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp [tIdx] at this; omega
              have hnb : ¬(m ≤ (tIdx ⟨r + 1, hr⟩).1 ∧ (tIdx ⟨r + 1, hr⟩).1 < m + n) := by
                dsimp [tIdx]; omega
              simp [hc0, hnb, hne]
            · by_cases hc1 : m ≤ c.1 ∧ c.1 < m + n
              · have hne : c ≠ tIdx ⟨r, by omega⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp [tIdx] at this; omega
                have hnb : (tIdx ⟨r + 1, hr⟩).1 ≠ m + n := by dsimp [tIdx]; omega
                simp [hc0, hc1, hnb, hne]
              · have hiff : (tIdx ⟨r + 1, hr⟩).1 = c.1 + 1 ↔ c = tIdx ⟨r, by omega⟩ := by
                  constructor
                  · intro h; exact Fin.ext (by dsimp [tIdx] at h ⊢; omega)
                  · intro h; rw [h]; dsimp [tIdx]; omega
                have hlt : (tIdx ⟨r + 1, hr⟩).1 < V := (tIdx ⟨r + 1, hr⟩).2
                simp [hc0, hc1, hlt, hiff]
          simp_rw [hcol]
          simp [ih (by omega) j]
      -- Step B: For `r < k - 1`, `mat (uIdx q) c` is nonzero only when `c = vIdx j`!
      have hrow_u : ∀ c : Fin V, mat (uIdx q) c =
          if hc : m ≤ c.1 ∧ c.1 < m + n then
            (if vecS q ⟨c.1 - m, by omega⟩ then 1 else 0)
          else 0 := by
        intro c
        simp only [mat, Matrix.of_apply, hGfinal]
        have hu : (uIdx q).1 < m := q.2
        have hu_eq : (⟨(uIdx q).1, hu⟩ : Fin m) = q := Fin.ext rfl
        by_cases hc : m ≤ c.1 ∧ c.1 < m + n
        · simp [hu, hc, hu_eq]
        · simp [hu, hc]
      -- Step C: `mat ^ k = mat * mat ^ (k - 1)`.
      have hk_eq : k = 1 + ((k - 2) + 1) := by omega
      have hpow_mul : (mat ^ k) (uIdx q) (tIdx ⟨k - 2, by omega⟩) =
          ∑ c : Fin V, mat (uIdx q) c * (mat ^ ((k - 2) + 1)) c (tIdx ⟨k - 2, by omega⟩) := by
        have hmat : mat ^ k = mat * mat ^ ((k - 2) + 1) := by
          conv_lhs => rw [hk_eq, pow_add, pow_one]
        rw [hmat, Matrix.mul_apply]
      rw [hpow_mul]
      have hsum_v : ∑ c : Fin V, mat (uIdx q) c *
            (mat ^ ((k - 2) + 1)) c (tIdx ⟨k - 2, by omega⟩) =
          ∑ j : Fin n, (if vecS q j then (1 : ZMod 2) else 0) * (if X j then 1 else 0) := by
        have hfilter : ∑ c : Fin V, mat (uIdx q) c *
              (mat ^ ((k - 2) + 1)) c (tIdx ⟨k - 2, by omega⟩) =
            ∑ c ∈ Finset.univ.filter (fun c : Fin V => m ≤ c.1 ∧ c.1 < m + n),
              mat (uIdx q) c * (mat ^ ((k - 2) + 1)) c (tIdx ⟨k - 2, by omega⟩) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          simp only [hrow_u c, hc, ↓reduceDIte, zero_mul]
        rw [hfilter]
        refine Finset.sum_bij (fun c hc => ⟨c.1 - m, by
            have := (Finset.mem_filter.mp hc).2; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro c₁ hc₁ c₂ hc₂ heq
          have h1 := (Finset.mem_filter.mp hc₁).2
          have h2 := (Finset.mem_filter.mp hc₂).2
          have hv := congrArg Fin.val heq
          dsimp at hv
          exact Fin.ext (by omega)
        · intro j _
          refine ⟨vIdx j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [vIdx]; omega⟩, ?_⟩
          exact Fin.ext (by dsimp [vIdx]; omega)
        · intro c hc
          have h := (Finset.mem_filter.mp hc).2
          have hc_eq : c = vIdx ⟨c.1 - m, by omega⟩ := Fin.ext (by dsimp [vIdx]; omega)
          simp only [hrow_u c, h.1, h.2, and_self, ↓reduceDIte]
          conv_lhs => arg 2; rw [hc_eq]
          rw [hchain (k - 2) (by omega) ⟨c.1 - m, by omega⟩]
      rw [hsum_v, ← dotProduct_bool_eq_decide_zmod2] }

/-! ### Reduction 3: Erickson's Problem, Counting Version (Problem 1.5) -/

/-- Reduction from the Multiphase Problem with Inner Product over `𝔽₂` to Erickson's Problem
(Counting Version, `prob:erickson`). Uses two sentinel columns initialized to `2` so that after
incrementing row `q` twice, the matrix maximum is always `4` and the parity of the number of
maxima equals `⟨S_q, X⟩ (mod 2)`. -/
def erickson_to_multiphase {m n cells w t_u t_tot : ℕ} [NeZero m]
    (ds : EricksonDataStructure m (n + 2) cells w t_u t_tot) :
    MultiphaseDataStructure (m := m) (n := n) innerProductBool cells w t_u (2 * t_u + t_tot) :=
  let initMat (vecS : Fin m → BitString n) : Fin m → Fin (n + 2) → ℤ := fun r j =>
    if hj : j.1 < n then (if vecS r ⟨j.1, hj⟩ then 1 else 0) else 2
  { preprocess := fun vecS => ds.preprocess (initMat vecS)
    updateStep := fun _ op =>
      if op.2 then ds.updateStep (.incCol ⟨op.1.1, by omega⟩)
      else pure PUnit.unit
    queryTree := fun q =>
      ds.updateStep (.incRow q) >>= fun _ =>
        ds.updateStep (.incRow q) >>= fun _ =>
          ds.queryMaxParity
    update_depth_le := fun _ op => by
      split_ifs
      · exact ds.update_depth_le _
      · simp
    query_depth_le := fun q => by
      refine (ProbeTree.depth_bind_le _ _ (fun _ =>
        (ProbeTree.depth_bind_le _ _ (fun _ => ds.query_depth_le)).trans
          (Nat.add_le_add_right (ds.update_depth_le _) t_tot))).trans ?_
      have h1 := ds.update_depth_le (EricksonOp.incRow (c := n + 2) q)
      omega
    correct := fun vecS X q => by
      dsimp only
      set ops : List (MultiphaseUpdateOp n) := List.ofFn fun i : Fin n => (i, X i)
      let eopOf (op : MultiphaseUpdateOp n) : List (EricksonOp m (n + 2)) :=
        if op.2 then [.incCol ⟨op.1.1, by omega⟩] else []
      set eops : List (EricksonOp m (n + 2)) :=
        ops.flatMap eopOf ++ [.incRow q, .incRow q]
      let schemeE : Scheme (EricksonOp m (n + 2)) (fun _ => PUnit) cells w :=
        ⟨ds.preprocess (initMat vecS), ds.updateStep⟩
      -- Show executing `ops` then two `incRow q` matches `schemeE.runSeq eops`.
      have hrun_flat : ∀ (mem : Mem cells w) (l : List (MultiphaseUpdateOp n)),
          ((IndexedScheme.mk (ds.preprocess (initMat vecS))
            (fun _ op => if op.2 then ds.updateStep (.incCol ⟨op.1.1, by omega⟩)
              else pure PUnit.unit)).runInterval 0 mem l).2 =
          (schemeE.runFrom mem (l.flatMap eopOf)).2 := by
        intro mem l
        have hgen : ∀ (t₀ : ℕ) (mem : Mem cells w),
            ((IndexedScheme.mk (ds.preprocess (initMat vecS))
              (fun _ op => if op.2 then ds.updateStep (.incCol ⟨op.1.1, by omega⟩)
                else pure PUnit.unit)).runInterval t₀ mem l).2 =
            (schemeE.runFrom mem (l.flatMap eopOf)).2 := by
          induction l with
          | nil => intro _ _; rfl
          | cons op rest ih =>
            intro t₀ mem
            simp only [IndexedScheme.runInterval_cons, List.flatMap_cons, eopOf]
            split_ifs with h
            · simp only [List.singleton_append, Scheme.runFrom_cons]
              exact ih (t₀ + 1) _
            · simp only [List.nil_append, ProbeTree.run_pure]
              exact ih (t₀ + 1) mem
        exact hgen 0 mem
      have hrun_all :
          (ds.updateStep (.incRow q) >>= fun _ =>
            ds.updateStep (.incRow q) >>= fun _ => ds.queryMaxParity).eval
              ((IndexedScheme.mk (ds.preprocess (initMat vecS))
                (fun _ op => if op.2 then ds.updateStep (.incCol ⟨op.1.1, by omega⟩)
                  else pure PUnit.unit)).runSeq ops).2 =
          ds.queryMaxParity.eval (schemeE.runSeq eops).2 := by
        simp only [IndexedScheme.runSeq, hrun_flat, ProbeTree.eval_bind, ProbeTree.nextMem]
        change ds.queryMaxParity.eval _ = ds.queryMaxParity.eval
          (schemeE.toIndexed.runInterval 0 (ds.preprocess (initMat vecS))
            (ops.flatMap eopOf ++ [.incRow q, .incRow q])).2
        rw [IndexedScheme.runInterval_append, Scheme.toIndexed_runInterval_eq,
          Scheme.toIndexed_runInterval_eq]
        simp only [Scheme.runFrom_cons, Scheme.runFrom_nil]
        rfl
      rw [hrun_all, ds.correct (initMat vecS) eops]
      -- Compute the final matrix `Mfinal`:
      set Mfinal := eops.foldl
        (fun M op => match op with
          | .incRow i => fun a b => if a = i then M a b + 1 else M a b
          | .incCol j => fun a b => if b = j then M a b + 1 else M a b) (initMat vecS)
      have hMfinal : ∀ (a : Fin m) (b : Fin (n + 2)),
          Mfinal a b =
            (if hb : b.1 < n then
              (if vecS a ⟨b.1, hb⟩ then 1 else 0) + (if X ⟨b.1, hb⟩ then 1 else 0)
            else 2) + (if a = q then 2 else 0) := by
        -- Compute effect of `ops.flatMap eopOf` on `initMat vecS`.
        have hstep_col : ∀ (l : List (MultiphaseUpdateOp n)) (M : Fin m → Fin (n + 2) → ℤ)
            (a : Fin m) (b : Fin (n + 2)),
            (l.flatMap eopOf).foldl
              (fun M op => match op with
                | .incRow i => fun a b => if a = i then M a b + 1 else M a b
                | .incCol j => fun a b => if b = j then M a b + 1 else M a b) M a b =
            M a b + ((l.filter fun op => decide (op.2 = true ∧ b.1 = op.1.1)).length : ℤ) := by
          intro l
          induction l with
          | nil => intro M a b; simp
          | cons op rest ih =>
            intro M a b
            simp only [List.flatMap_cons, eopOf, List.filter_cons]
            by_cases hop : op.2 = true
            · simp only [hop, ↓reduceIte, List.singleton_append, List.foldl_cons]
              rw [ih]
              by_cases hb : b = ⟨op.1.1, by omega⟩
              · have hbv : b.1 = op.1.1 := congrArg Fin.val hb
                simp only [hb, ↓reduceIte, and_self, decide_true, List.length_cons,
                  Nat.cast_add, Nat.cast_one]
                ring
              · have hbv : b.1 ≠ op.1.1 := fun h => hb (Fin.ext h)
                simp [hb, hbv]
            · simp only [hop, ↓reduceIte, List.nil_append, false_and, decide_false,
                Bool.false_eq_true]
              exact ih M a b
        intro a b
        have hflat_append : Mfinal a b =
            ((ops.flatMap eopOf).foldl
              (fun M op => match op with
                | .incRow i => fun a b => if a = i then M a b + 1 else M a b
                | .incCol j => fun a b => if b = j then M a b + 1 else M a b)
              (initMat vecS) a b) + (if a = q then 2 else 0) := by
          simp only [Mfinal, eops, List.foldl_append, List.foldl_cons, List.foldl_nil]
          split_ifs <;> ring
        rw [hflat_append, hstep_col]
        by_cases hb : b.1 < n
        · have hlen : (ops.filter fun op => decide (op.2 = true ∧ b.1 = op.1.1)).length =
              if X ⟨b.1, hb⟩ then 1 else 0 := by
            have hbi : ops = (List.finRange n).map (fun i => (i, X i)) := by
              simp [ops, List.ofFn_eq_map]
            rw [hbi, List.filter_map, List.length_map]
            have hnodup : ((List.finRange n).filter
                (fun i => decide (X i = true ∧ b.1 = i.1))).Nodup :=
              (List.nodup_finRange n).filter _
            change ((List.finRange n).filter
              (fun i => decide (X i = true ∧ b.1 = i.1))).length = _
            rw [← List.toFinset_card_of_nodup hnodup]
            have hset : ((List.finRange n).filter
                (fun i => decide (X i = true ∧ b.1 = i.1))).toFinset =
                if X ⟨b.1, hb⟩ then {⟨b.1, hb⟩} else ∅ := by
              ext i
              simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                decide_eq_true_eq]
              split_ifs with hX
              · simp only [Finset.mem_singleton]
                constructor
                · intro h; exact Fin.ext h.2.symm
                · rintro rfl; exact ⟨hX, rfl⟩
              · simp only [Finset.notMem_empty, iff_false, not_and]
                intro hXi heq
                have hi : i = ⟨b.1, hb⟩ := Fin.ext heq.symm
                exact hX (hi ▸ hXi)
            rw [hset]
            split_ifs <;> simp
          rw [hlen]
          simp [initMat, hb]
        · have hlen : (ops.filter fun op => decide (op.2 = true ∧ b.1 = op.1.1)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro op _
            simp only [decide_eq_true_eq, not_and]
            intro _ heq
            exact hb (heq ▸ op.1.2)
          rw [hlen]
          simp [initMat, hb]
      -- Compute `ericksonMaxParity Mfinal`:
      -- Max entry is `4`, at `(q, n)`, `(q, n+1)`, and `(q, j)` with `vecS q j ∧ X j`.
      have hmx :
          Finset.univ.sup' Finset.univ_nonempty (fun p : Fin m × Fin (n + 2) => Mfinal p.1 p.2) =
            4 := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun ⟨a, b⟩ _ => ?_
          rw [hMfinal]
          by_cases hb : b.1 < n <;> by_cases ha : a = q <;> simp [hb, ha]
          · cases vecS q ⟨b.1, hb⟩ <;> cases X ⟨b.1, hb⟩ <;> norm_num
          · cases vecS a ⟨b.1, hb⟩ <;> cases X ⟨b.1, hb⟩ <;> norm_num
        · have hsent : Mfinal q ⟨n, by omega⟩ = 4 := by
            rw [hMfinal]; simp
          rw [← hsent]
          exact Finset.le_sup' (fun p : Fin m × Fin (n + 2) => Mfinal p.1 p.2)
            (Finset.mem_univ (q, ⟨n, by omega⟩))
      suffices hsuff : ericksonMaxParity Mfinal = innerProductBool (vecS q) X by
        rw [← hsuff]
        congr 1
        dsimp only [Mfinal]
        congr 2
        funext M op
        cases op <;> rfl
      rw [ericksonMaxParity_eq_decide_of_sup'_eq Mfinal 4 hmx]
      -- Count positions attaining `4`:
      let S_pos : Finset (Fin m × Fin (n + 2)) :=
        (Finset.univ.filter fun j : Fin n => vecS q j = true ∧ X j = true).map
          ⟨fun j => (q, ⟨j.1, by omega⟩), fun j₁ j₂ h => Fin.ext (by
            have := congrArg (fun p : Fin m × Fin (n + 2) => p.2.1) h; exact this)⟩
      let S_sent : Finset (Fin m × Fin (n + 2)) := {(q, ⟨n, by omega⟩), (q, ⟨n + 1, by omega⟩)}
      have hdisj : Disjoint S_pos S_sent := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [S_pos, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
        obtain ⟨j, _, rfl⟩ := hp1
        simp only [S_sent, Finset.mem_insert, Finset.mem_singleton] at hp2
        have hj := j.2
        rcases hp2 with h | h
        · have hv : j.1 = n := congrArg (fun p : Fin m × Fin (n + 2) => p.2.1) h
          omega
        · have hv : j.1 = n + 1 := congrArg (fun p : Fin m × Fin (n + 2) => p.2.1) h
          omega
      have hfilt_eq : Finset.univ.filter (fun p : Fin m × Fin (n + 2) => Mfinal p.1 p.2 = 4) =
          S_pos ∪ S_sent := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_pos,
          Finset.mem_map, S_sent, Finset.mem_insert, Finset.mem_singleton]
        rw [hMfinal]
        constructor
        · intro h4
          by_cases ha : a = q
          · subst ha
            by_cases hb : b.1 < n
            · left
              refine ⟨⟨b.1, hb⟩, ?_, rfl⟩
              simp only [hb, ↓reduceDIte, ↓reduceIte] at h4
              cases h1 : vecS a ⟨b.1, hb⟩ <;> cases h2 : X ⟨b.1, hb⟩ <;> simp_all
            · right
              have hb2 : b.1 = n ∨ b.1 = n + 1 := by omega
              rcases hb2 with hb2 | hb2
              · left; exact Prod.ext rfl (Fin.ext hb2)
              · right; exact Prod.ext rfl (Fin.ext hb2)
          · exfalso
            by_cases hb : b.1 < n
            · simp only [hb, ↓reduceDIte, ha, ↓reduceIte, add_zero] at h4
              cases h1 : vecS a ⟨b.1, hb⟩ <;> cases h2 : X ⟨b.1, hb⟩ <;> simp_all
            · simp [hb, ha] at h4
        · rintro (⟨j, ⟨h1, h2⟩, h⟩ | (h | h))
          · obtain ⟨ha, hb⟩ := Prod.mk.inj h
            subst ha; subst hb
            have hj := j.2
            simp [hj, h1, h2]
          · obtain ⟨ha, hb⟩ := Prod.mk.inj h
            subst ha; subst hb
            simp
          · obtain ⟨ha, hb⟩ := Prod.mk.inj h
            subst ha; subst hb
            simp
      rw [hfilt_eq, Finset.card_union_of_disjoint hdisj]
      have hsent_card : S_sent.card = 2 := by
        rw [Finset.card_pair]
        intro h
        have := congrArg (fun p : Fin m × Fin (n + 2) => p.2.1) h
        dsimp at this
        omega
      rw [hsent_card, Finset.card_map]
      have hodd_add :
          Odd ((Finset.univ.filter fun j : Fin n => vecS q j = true ∧ X j = true).card + 2) ↔
          Odd (Finset.univ.filter fun j : Fin n => vecS q j = true ∧ X j = true).card := by
        simp [Nat.odd_iff]
      -- Match with `innerProductBool (vecS q) X`:
      change _ = vecS q ⬝ᵥ X
      rw [dotProduct_bool_eq_decide_zmod2]
      have hzmod :
          (∑ j : Fin n, (if vecS q j then (1 : ZMod 2) else 0) * (if X j then 1 else 0)) =
          ((Finset.univ.filter fun j : Fin n => vecS q j = true ∧ X j = true).card : ZMod 2) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => by cases vecS q j <;> cases X j <;> simp
      rw [hzmod, decide_eq_decide]
      rw [hodd_add, Nat.odd_iff]
      constructor
      · intro h
        have h1 : ((Finset.univ.filter fun j : Fin n => vecS q j = true ∧ X j = true).card :
            ZMod 2).val = (1 : ZMod 2).val := by
          rw [ZMod.val_natCast, h]; rfl
        exact ZMod.val_injective 2 h1
      · intro h
        have h1 := congrArg ZMod.val h
        simpa [ZMod.val_natCast, ZMod.val_one] using h1 }

end Papers.arxiv_2603_25914
