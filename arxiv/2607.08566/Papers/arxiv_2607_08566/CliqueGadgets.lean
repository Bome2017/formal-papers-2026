module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estéban Gabory, "Algorithms and Indexing
   Lower Bounds for Variable String Matching", arXiv:2607.08566,
   https://arxiv.org/abs/2607.08566. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08566.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial `$k$-clique` GD Gadgets and Neighborhood Grouping (Section 4.2)

This module formalizes the graph-to-GD-string reduction from Section 4.2 (`main.tex:347-394`,
adapted from Bringmann et al. [bringmannDichotomy2016]), together with the grouped
neighborhood-subgraph equivalence used in Theorem 11 (`main.tex:390-394`) and the `GraphInput`
carrier with canonical Word-RAM encoding.

## Main definitions

* `Papers.arxiv_2607_08566.GraphInput`, `Papers.arxiv_2607_08566.HasKClique`,
  `Papers.arxiv_2607_08566.GraphInput.enc`: finite undirected graph carrier on `Fin dim`,
  `$k$-clique` decision predicate via Mathlib's `SimpleGraph.IsNClique`, and injective Word-RAM
  encoding.
* `Papers.arxiv_2607_08566.gdCliqueText`, `Papers.arxiv_2607_08566.gdCliquePattern`:
  the GD string `T^k_G = S(G) · E(G)^{k-1} · T(G)` and pattern `P_S` (`main.tex:347-374`).
* `Papers.arxiv_2607_08566.neighborSubgraph`, `Papers.arxiv_2607_08566.gdConcatGroup`:
  vertex neighborhood subgraphs `G_v` and `$`-delimited group concatenation (`main.tex:390-394`).

## Main results

* `Papers.arxiv_2607_08566.lemma_gd_reduction`: **Lemma 9** (`lem:gd-reduction`,
  `main.tex:376-378`).
* `Papers.arxiv_2607_08566.corollary_gd_reduction`: **Corollary 10** (`cor:reduction`,
  `main.tex:380-382`).
* `Papers.arxiv_2607_08566.gd_neighbor_group_equiv`: grouped-neighborhood occurrence equivalence
  used in Theorem 11 (`main.tex:390-394`).

## References

* Estéban Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*,
  arXiv:2607.08566, Section 4.2.
* Karl Bringmann, Allan Grønlund, and Kasper Green Larsen, *A dichotomy for regular expression
  membership testing*, FOCS 2016.
-/

public section

namespace Papers.arxiv_2607_08566

/-! ### 1. Finite undirected graph carrier and Word-RAM encoding -/

/-- A finite undirected simple graph on `Fin dim`, given by its symmetric irreflexive Boolean
adjacency matrix. -/
structure GraphInput where
  /-- Number of vertices `n`. -/
  dim : ℕ
  /-- Adjacency entry `(u, v)`. -/
  adj : Fin dim → Fin dim → Bool
  /-- Symmetry of undirected adjacency. -/
  symm : ∀ u v, adj u v = adj v u
  /-- Irreflexivity (no self-loops). -/
  loopless : ∀ v, adj v v = false

namespace GraphInput

/-- Canonical conversion of `GraphInput` to Mathlib's `SimpleGraph (Fin G.dim)`. -/
@[expose] def toSimpleGraph (G : GraphInput) : SimpleGraph (Fin G.dim) where
  Adj u v := G.adj u v = true
  symm := ⟨fun u v h ↦ by rw [G.symm]; exact h⟩
  loopless := ⟨fun v h ↦ by rw [G.loopless] at h; exact Bool.false_ne_true h⟩

/-- Decidability of adjacency in `G.toSimpleGraph`. -/
instance decidableAdj (G : GraphInput) : DecidableRel G.toSimpleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.adj u v = true))

/-- Canonical Word-RAM encoding of a graph: `[n] ++ row-major 0/1 adjacency matrix`. -/
def enc (G : GraphInput) : List ℕ :=
  G.dim :: ((List.finRange G.dim).flatMap fun u ↦
    (List.finRange G.dim).map fun v ↦ (G.adj u v).toNat)

/-- Length of `G.enc` is `1 + G.dim ^ 2`. -/
theorem enc_length (G : GraphInput) : G.enc.length = 1 + G.dim * G.dim := by
  simp only [enc, List.length_cons, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]
  omega

/-- Entry `0` of `G.enc` is the vertex count `G.dim`. -/
theorem enc_getElem_zero (G : GraphInput) :
    G.enc[0]'(by rw [enc_length]; omega) = G.dim := by
  simp [enc]

/-- Entry `(u, v)` sits at offset `1 + u.val * G.dim + v.val` in `G.enc`. -/
theorem enc_getElem_entry (G : GraphInput) (u v : Fin G.dim) :
    G.enc[1 + u.val * G.dim + v.val]'(by
      rw [enc_length]
      have h1 : (u.val + 1) * G.dim ≤ G.dim * G.dim := Nat.mul_le_mul_right _ u.isLt
      have h2 : u.val * G.dim + G.dim = (u.val + 1) * G.dim := by ring
      omega) = (G.adj u v).toNat := by
  have hidx_eq : 1 + u.val * G.dim + v.val = (u.val * G.dim + v.val) + 1 := by omega
  simp only [enc, hidx_eq, List.getElem_cons_succ]
  have hrow : ∀ (rows : List (Fin G.dim)) (r c : ℕ) (hr : r < rows.length) (hc : c < G.dim),
      (rows.flatMap fun u' ↦ (List.finRange G.dim).map fun v' ↦
        (G.adj u' v').toNat)[r * G.dim + c]'(by
          simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
            List.sum_replicate, smul_eq_mul]
          have h1 : (r + 1) * G.dim ≤ rows.length * G.dim := Nat.mul_le_mul_right _ hr
          have h2 : r * G.dim + G.dim = (r + 1) * G.dim := by ring
          omega) = (G.adj (rows[r]'hr) ⟨c, hc⟩).toNat := by
    intro rows
    induction rows with
    | nil => intro r _ hr; exact absurd hr (Nat.not_lt_zero _)
    | cons a rest ih =>
      intro r c hr hc
      simp only [List.flatMap_cons]
      cases r with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by simp [hc])]
        simp
      | succ r =>
        have hlen : ((List.finRange G.dim).map fun v' ↦ (G.adj a v').toNat).length = G.dim := by
          simp
        have hge : G.dim ≤ (r + 1) * G.dim := Nat.le_mul_of_pos_left G.dim (Nat.succ_pos r)
        rw [List.getElem_append_right (by rw [hlen]; omega)]
        simp only [hlen, List.getElem_cons_succ]
        have hsub : (r + 1) * G.dim + c - G.dim = r * G.dim + c := by
          have : (r + 1) * G.dim = r * G.dim + G.dim := by ring
          omega
        simpa [hsub] using ih r c (by simpa using hr) hc
  simpa using hrow (List.finRange G.dim) u.val v.val (by simp) v.isLt

/-- `G.enc` is injective on `GraphInput`. -/
theorem enc_injective : Function.Injective GraphInput.enc := by
  intro G₁ G₂ h
  have hdim : G₁.dim = G₂.dim := by
    have h0 := congrArg List.head? h
    simpa [enc] using h0
  cases G₁ with
  | mk n₁ a₁ s₁ l₁ =>
    cases G₂ with
    | mk n₂ a₂ s₂ l₂ =>
      simp only at hdim
      subst hdim
      congr 1
      funext u v
      have hi1 : 1 + u.val * n₁ + v.val < (GraphInput.mk n₁ a₁ s₁ l₁).enc.length := by
        simp only [enc_length]
        have h1 : (u.val + 1) * n₁ ≤ n₁ * n₁ := Nat.mul_le_mul_right _ u.isLt
        have h2 : u.val * n₁ + n₁ = (u.val + 1) * n₁ := by ring
        omega
      have hget := congrArg (fun l : List ℕ ↦ l[1 + u.val * n₁ + v.val]?) h
      rw [List.getElem?_eq_getElem hi1,
        List.getElem?_eq_getElem (by rw [← h]; exact hi1)] at hget
      have heq := Option.some.inj hget
      rw [enc_getElem_entry, enc_getElem_entry] at heq
      cases h1 : a₁ u v <;> cases h2 : a₂ u v <;> simp_all

end GraphInput

/-- The **`$k$-clique`** decision problem (`main.tex:341`): does `G` contain a clique of size `k`?
Formalized directly via Mathlib's `SimpleGraph.IsNClique`. -/
@[expose] def HasKClique (k : ℕ) (G : GraphInput) : Prop :=
  ∃ S : Finset (Fin G.dim), G.toSimpleGraph.IsNClique k S

/-! ### 2. Delimiter-separated block lemmas -/

/-- Join a list of blocks with a single delimiter symbol `d` between consecutive blocks. -/
@[expose] def joinWith (d : ℕ) : List (List ℕ) → List ℕ
  | [] => []
  | [b] => b
  | b :: c :: rest => b ++ d :: joinWith d (c :: rest)

theorem joinWith_nil (d : ℕ) : joinWith d [] = [] := rfl

theorem joinWith_singleton (d : ℕ) (b : List ℕ) : joinWith d [b] = b := rfl

theorem joinWith_cons_cons (d : ℕ) (b c : List ℕ) (rest : List (List ℕ)) :
    joinWith d (b :: c :: rest) = b ++ d :: joinWith d (c :: rest) := rfl

theorem joinWith_cons_of_ne_nil (d : ℕ) (b : List ℕ) {xs : List (List ℕ)} (hxs : xs ≠ []) :
    joinWith d (b :: xs) = b ++ d :: joinWith d xs := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons c rest => rfl

theorem joinWith_append_of_ne_nil (d : ℕ) {xs ys : List (List ℕ)}
    (hxs : xs ≠ []) (hys : ys ≠ []) :
    joinWith d (xs ++ ys) = joinWith d xs ++ d :: joinWith d ys := by
  induction xs with
  | nil => exact absurd rfl hxs
  | cons b rest ih =>
    cases rest with
    | nil =>
      simp only [List.singleton_append, joinWith_cons_of_ne_nil d b hys, joinWith]
    | cons c rest' =>
      simp only [List.cons_append]
      rw [joinWith_cons_of_ne_nil d b (List.cons_ne_nil c _),
        joinWith_cons_of_ne_nil d b (List.cons_ne_nil c rest'),
        ← List.cons_append, ih (List.cons_ne_nil c rest'), List.append_assoc]
      simp only [List.cons_append]

theorem count_joinWith {d : ℕ} {xs : List (List ℕ)} (hxs : xs ≠ [])
    (hfree : ∀ b ∈ xs, d ∉ b) :
    (joinWith d xs).count d = xs.length - 1 := by
  induction xs with
  | nil => exact absurd rfl hxs
  | cons b rest ih =>
    cases rest with
    | nil =>
      have hb : d ∉ b := hfree b (by simp)
      simp [joinWith, List.count_eq_zero.mpr hb]
    | cons c rest' =>
      have hb : d ∉ b := hfree b (by simp)
      rw [joinWith_cons_of_ne_nil d b (List.cons_ne_nil c rest'), List.count_append,
        List.count_cons_self, List.count_eq_zero.mpr hb,
        ih (List.cons_ne_nil c rest') (fun x hx ↦ hfree x (List.mem_cons_of_mem _ hx))]
      simp

private theorem append_cons_eq_of_not_mem {d : ℕ} {b c u v : List ℕ}
    (hb : d ∉ b) (hc : d ∉ c) (h : b ++ d :: u = c ++ d :: v) :
    b = c ∧ u = v := by
  induction b generalizing c with
  | nil =>
    cases c with
    | nil => simpa using h
    | cons x cs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hc
  | cons x bs ih =>
    cases c with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      exact absurd (h.1.symm ▸ List.mem_cons_self) hb
    | cons y cs =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, htail⟩ := h
      obtain ⟨hbc, huv⟩ := ih (fun hm ↦ hb (List.mem_cons_of_mem _ hm))
        (fun hm ↦ hc (List.mem_cons_of_mem _ hm)) htail
      exact ⟨congrArg (x :: ·) hbc, huv⟩

/-- Injectivity of `joinWith d` on nonempty lists of `d`-free blocks. -/
theorem joinWith_inj {d : ℕ} {xs ys : List (List ℕ)} (hxs : xs ≠ []) (hys : ys ≠ [])
    (hfx : ∀ b ∈ xs, d ∉ b) (hfy : ∀ b ∈ ys, d ∉ b)
    (heq : joinWith d xs = joinWith d ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact absurd rfl hxs
  | cons b rest ih =>
    cases ys with
    | nil => exact absurd rfl hys
    | cons c rest' =>
      cases rest with
      | nil =>
        cases rest' with
        | nil => simpa [joinWith] using heq
        | cons c' rest'' =>
          exfalso
          have hmem : d ∈ joinWith d (c :: c' :: rest'') := by
            rw [joinWith_cons_of_ne_nil d c (List.cons_ne_nil c' rest'')]
            simp
          rw [← heq, joinWith] at hmem
          exact hfx b (by simp) hmem
      | cons b' rest'' =>
        cases rest' with
        | nil =>
          exfalso
          have hmem : d ∈ joinWith d (b :: b' :: rest'') := by
            rw [joinWith_cons_of_ne_nil d b (List.cons_ne_nil b' rest'')]
            simp
          rw [heq, joinWith] at hmem
          exact hfy c (by simp) hmem
        | cons c' rest''' =>
          rw [joinWith_cons_of_ne_nil d b (List.cons_ne_nil b' rest''),
            joinWith_cons_of_ne_nil d c (List.cons_ne_nil c' rest''')] at heq
          obtain ⟨rfl, htail⟩ := append_cons_eq_of_not_mem (hfx b (by simp)) (hfy c (by simp)) heq
          congr 1
          exact ih (List.cons_ne_nil b' rest'') (List.cons_ne_nil c' rest''')
            (fun x hx ↦ hfx x (List.mem_cons_of_mem _ hx))
            (fun x hx ↦ hfy x (List.mem_cons_of_mem _ hx)) htail

/-- Core alignment lemma for Lemma 9: if `joinWith d xs` (with `xs.length = ys.length ≥ 2`,
nonempty first/last blocks, and all blocks `d`-free) occurs as a substring of
`List.replicate p d ++ joinWith d ys ++ List.replicate q d`, then every strictly interior block
matches (`xs[r] = ys[r]` for `0 < r < xs.length - 1`). -/
private theorem joinWith_infix_interior_eq {d p q : ℕ} {xs ys : List (List ℕ)}
    (hlen : xs.length = ys.length) (h2 : 2 ≤ xs.length)
    (hfx : ∀ b ∈ xs, d ∉ b) (hfy : ∀ b ∈ ys, d ∉ b)
    (hx0 : xs[0]'(by omega) ≠ [])
    (hxlast : xs[xs.length - 1]'(by omega) ≠ [])
    (hinf : joinWith d xs <:+: List.replicate p d ++ joinWith d ys ++ List.replicate q d) :
    ∀ r (_hr1 : 0 < r) (_hr2 : r + 1 < xs.length),
      xs[r]'(by omega) = ys[r]'(by omega) := by
  obtain ⟨pref, suff, heq⟩ := hinf
  -- First element of `joinWith d xs` is ≠ d, so `p ≤ pref.length`.
  have hxs_ne : xs ≠ [] := by intro h; rw [h, List.length_nil] at h2; omega
  have hys_ne : ys ≠ [] := by intro h; rw [h, List.length_nil] at hlen; omega
  obtain ⟨x0, xmid_last, hx_cons⟩ := List.exists_cons_of_ne_nil hxs_ne
  have hxm_ne : xmid_last ≠ [] := by intro h; simp [hx_cons, h] at h2
  have ⟨xmid, xlast, hx_last⟩ : ∃ xmid xlast, xmid_last = xmid ++ [xlast] :=
    ⟨xmid_last.dropLast, xmid_last.getLast hxm_ne, (List.dropLast_append_getLast hxm_ne).symm⟩
  have hx0_eq : x0 = xs[0]'(by omega) := by simp [hx_cons]
  have hxlast_eq : xlast = xs[xs.length - 1]'(by omega) := by
    have : xs = x0 :: (xmid ++ [xlast]) := by rw [hx_cons, hx_last]
    simp [this]
  have hx0_ne : x0 ≠ [] := hx0_eq ▸ hx0
  have hxlast_ne : xlast ≠ [] := hxlast_eq ▸ hxlast
  have hfirst_ne_d : ∀ hlen_j : 0 < (joinWith d xs).length,
      (joinWith d xs)[0]'hlen_j ≠ d := by
    intro hlen_j
    have hjd : joinWith d xs = x0 ++ d :: joinWith d xmid_last := by
      rw [hx_cons, joinWith_cons_of_ne_nil d x0 hxm_ne]
    have hx0_pos : 0 < x0.length := List.length_pos_iff.mpr hx0_ne
    have h0 : (joinWith d xs)[0]'hlen_j = x0[0]'hx0_pos := by
      simp [hjd, List.getElem_append_left hx0_pos]
    rw [h0]
    intro heqd
    exact hfx x0 (by rw [hx_cons]; simp) (heqd ▸ List.getElem_mem hx0_pos)
  have hlast_ne_d : ∀ hlen_j : 0 < (joinWith d xs).length,
      (joinWith d xs)[(joinWith d xs).length - 1]' (by omega) ≠ d := by
    intro hlen_j
    have hjd : joinWith d xs = joinWith d (x0 :: xmid) ++ d :: xlast := by
      have : xs = (x0 :: xmid) ++ [xlast] := by simp [hx_cons, hx_last]
      rw [this, joinWith_append_of_ne_nil d (List.cons_ne_nil _ _) (List.cons_ne_nil _ _),
        joinWith]
    have hxl_pos : 0 < xlast.length := List.length_pos_iff.mpr hxlast_ne
    have hL : (joinWith d xs)[(joinWith d xs).length - 1]'(by omega) =
        xlast[xlast.length - 1]'(by omega) := by
      have hlen_eq : (joinWith d xs).length =
          (joinWith d (x0 :: xmid) ++ [d]).length + xlast.length := by
        simp [hjd]; omega
      have hjd2 : joinWith d xs = (joinWith d (x0 :: xmid) ++ [d]) ++ xlast := by
        simp [hjd]
      simp only [hjd2]
      rw [List.getElem_append_right (by simp; omega)]
      congr 1; simp; omega
    rw [hL]
    intro heqd
    exact hfx xlast (by rw [hx_cons, hx_last]; simp) (heqd ▸ List.getElem_mem (by omega))
  have hjd_pos : 0 < (joinWith d xs).length := by
    rw [hx_cons, joinWith_cons_of_ne_nil d x0 hxm_ne, List.length_append]
    have := List.length_pos_iff.mpr hx0_ne; omega
  have hp_le : p ≤ pref.length := by
    by_contra hlt
    push Not at hlt
    have hidx_l : pref.length < (pref ++ joinWith d xs ++ suff).length := by simp; omega
    have h1 : (pref ++ joinWith d xs ++ suff)[pref.length]'hidx_l = (joinWith d xs)[0]'hjd_pos := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (le_refl _)]
      simp
    have h2 : (List.replicate p d ++ joinWith d ys ++ List.replicate q d)[pref.length]'(by
        rw [← heq]; exact hidx_l) = d := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp [hlt]),
        List.getElem_replicate]
    have h3 : (pref ++ joinWith d xs ++ suff)[pref.length]'hidx_l =
        (List.replicate p d ++ joinWith d ys ++ List.replicate q d)[pref.length]'(by
          rw [← heq]; exact hidx_l) := by
      simp [heq]
    rw [h1, h2] at h3
    exact hfirst_ne_d hjd_pos h3
  have hq_le : q ≤ suff.length := by
    by_contra hlt
    push Not at hlt
    set pos := pref.length + (joinWith d xs).length - 1
    have hlen_eq : (pref ++ joinWith d xs ++ suff).length =
        (List.replicate p d ++ joinWith d ys ++ List.replicate q d).length :=
          congrArg List.length heq
    have hpos_lt : pos < (pref ++ joinWith d xs ++ suff).length := by simp [pos]; omega
    have h1 : (pref ++ joinWith d xs ++ suff)[pos]'hpos_lt =
        (joinWith d xs)[(joinWith d xs).length - 1]'(by omega) := by
      rw [List.getElem_append_left (by simp [pos]; omega),
        List.getElem_append_right (by omega)]
      congr 1; omega
    have h2 : (List.replicate p d ++ joinWith d ys ++ List.replicate q d)[pos]'(by
        rw [← heq]; exact hpos_lt) = d := by
      have hge : (List.replicate p d ++ joinWith d ys).length ≤ pos := by
        simp only [List.length_append, List.length_replicate] at hlen_eq ⊢; omega
      rw [List.getElem_append_right hge, List.getElem_replicate]
    have h3 : (pref ++ joinWith d xs ++ suff)[pos]'hpos_lt =
        (List.replicate p d ++ joinWith d ys ++ List.replicate q d)[pos]'(by
          rw [← heq]; exact hpos_lt) := by
      simp [heq]
    rw [h1, h2] at h3
    exact hlast_ne_d hjd_pos h3
  -- Strip `List.replicate p d` from `pref` and `List.replicate q d` from `suff`.
  have hpref_split : pref = List.replicate p d ++ pref.drop p := by
    have htake : pref.take p = List.replicate p d := by
      have h1 := congrArg (List.take p) heq
      rw [List.append_assoc, List.take_append_of_le_length hp_le,
        List.append_assoc, List.take_append_of_le_length (by simp), List.take_replicate,
        Nat.min_self] at h1
      exact h1
    rw [← htake, List.take_append_drop]
  have hsuff_split : suff = suff.take (suff.length - q) ++ List.replicate q d := by
    have hdrop : suff.drop (suff.length - q) = List.replicate q d := by
      have h1 := congrArg (fun l : List ℕ ↦ l.drop (l.length - q)) heq
      have hlen_l : (pref ++ joinWith d xs ++ suff).length - q =
          (pref ++ joinWith d xs).length + (suff.length - q) := by simp; omega
      have hlen_r : (List.replicate p d ++ joinWith d ys ++ List.replicate q d).length - q =
          (List.replicate p d ++ joinWith d ys).length := by simp; omega
      rw [hlen_l, hlen_r, List.drop_append, List.drop_eq_nil_of_le (by omega),
        List.nil_append, show (pref ++ joinWith d xs).length + (suff.length - q) -
          (pref ++ joinWith d xs).length = suff.length - q by omega,
        List.drop_append, List.drop_eq_nil_of_le (le_refl _), List.nil_append,
        Nat.sub_self, List.drop_zero] at h1
      exact h1
    rw [← hdrop, List.take_append_drop]
  set pref' := pref.drop p
  set suff' := suff.take (suff.length - q)
  have hmid_eq : pref' ++ joinWith d xs ++ suff' = joinWith d ys := by
    rw [hpref_split, hsuff_split] at heq
    have heq' : List.replicate p d ++ ((pref' ++ joinWith d xs ++ suff') ++ List.replicate q d) =
        List.replicate p d ++ (joinWith d ys ++ List.replicate q d) := by
      simpa only [List.append_assoc] using heq
    exact List.append_cancel_right (List.append_cancel_left heq')
  -- Counting `d` shows `d ∉ pref'` and `d ∉ suff'`.
  have hcnt := congrArg (List.count d) hmid_eq
  rw [List.count_append, List.count_append, count_joinWith hxs_ne hfx,
    count_joinWith hys_ne hfy, hlen] at hcnt
  have hdp : d ∉ pref' := List.count_eq_zero.mp (by omega)
  have hds : d ∉ suff' := List.count_eq_zero.mp (by omega)
  -- Absorb `pref'` into `x0` and `suff'` into `xlast`, then apply `joinWith_inj`.
  let xs' : List (List ℕ) := (pref' ++ x0) :: xmid ++ [xlast ++ suff']
  have hxs'_join : joinWith d xs' = pref' ++ joinWith d xs ++ suff' := by
    have hxs_eq : xs = (x0 :: xmid) ++ [xlast] := by simp [hx_cons, hx_last]
    have hxs'_eq : xs' = ((pref' ++ x0) :: xmid) ++ [xlast ++ suff'] := by simp [xs']
    rw [hxs'_eq, joinWith_append_of_ne_nil d (List.cons_ne_nil _ _) (List.cons_ne_nil _ _),
      hxs_eq, joinWith_append_of_ne_nil d (List.cons_ne_nil _ _) (List.cons_ne_nil _ _),
      joinWith, joinWith]
    cases xmid with
    | nil => simp [joinWith, List.append_assoc]
    | cons m ms =>
      rw [joinWith_cons_of_ne_nil d (pref' ++ x0) (List.cons_ne_nil m ms),
        joinWith_cons_of_ne_nil d x0 (List.cons_ne_nil m ms)]
      simp only [List.append_assoc, List.cons_append]
  have hxs'_free : ∀ b ∈ xs', d ∉ b := by
    intro b hb
    simp only [xs', List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hb
    rcases hb with rfl | hb | rfl
    · simp [hdp, hfx x0 (by rw [hx_cons]; simp)]
    · exact hfx b (by rw [hx_cons, hx_last]; simp [hb])
    · simp [hds, hfx xlast (by rw [hx_cons, hx_last]; simp)]
  have hxs'_eq_ys : xs' = ys :=
    joinWith_inj (by simp [xs']) hys_ne hxs'_free hfy (hxs'_join.trans hmid_eq)
  intro r hr1 hr2
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
  have hlen_x : xs.length = xmid.length + 2 := by simp [hx_cons, hx_last]
  have hr'_lt : r' < xmid.length := by omega
  have hxs_eq : xs = x0 :: (xmid ++ [xlast]) := by simp [hx_cons, hx_last]
  have hys_eq : ys = (pref' ++ x0) :: (xmid ++ [xlast ++ suff']) := by
    rw [← hxs'_eq_ys]; simp [xs']
  have hxs_r : xs[r' + 1]'(by omega) = xmid[r']'hr'_lt := by
    simp only [hxs_eq, List.getElem_cons_succ, List.getElem_append_left hr'_lt]
  have hys_r : ys[r' + 1]'(by omega) = xmid[r']'hr'_lt := by
    simp only [hys_eq, List.getElem_cons_succ, List.getElem_append_left hr'_lt]
  rw [hxs_r, hys_r]

/-! ### 3. Alphabet symbols and GD-string clique gadgets (Lemma 9 & Corollary 10) -/

/-- The base permutation string `M = 1 2 ⋯ n` over `ℕ` (`main.tex:347`). -/
@[expose] def cliqueM (n : ℕ) : List ℕ :=
  (List.finRange n).map fun v ↦ v.val + 1

/-- Explicit mapped-`finRange` form of `cliqueM n`. -/
theorem cliqueM_eq_map (n : ℕ) : cliqueM n = (List.finRange n).map fun v ↦ v.val + 1 := rfl

@[simp]
theorem cliqueM_length (n : ℕ) : (cliqueM n).length = n := by
  simp [cliqueM]

theorem cliqueM_getElem (n : ℕ) (i : ℕ) (hi : i < n) :
    (cliqueM n)[i]'(by simp [hi]) = i + 1 := by
  simp [cliqueM]

theorem zero_not_mem_cliqueM (n : ℕ) : 0 ∉ cliqueM n := by
  simp [cliqueM]

theorem lt_succ_of_mem_cliqueM {n x : ℕ} (hx : x ∈ cliqueM n) : 1 ≤ x ∧ x ≤ n := by
  simp only [cliqueM, List.mem_map, List.mem_finRange, true_and] at hx
  obtain ⟨v, rfl⟩ := hx
  omega

/-- Starting vertex gadget `s(v_i) = #^{n - i + 1} M[1..i-1]` (0-indexed `v`, length `n`,
`main.tex:350`). -/
@[expose] def gdVertexStart (n : ℕ) (v : Fin n) : List ℕ :=
  List.replicate (n - v.val) 0 ++ (cliqueM n).take v.val

/-- Explicit concatenation form of `gdVertexStart n v`. -/
theorem gdVertexStart_eq (n : ℕ) (v : Fin n) :
    gdVertexStart n v = List.replicate (n - v.val) 0 ++ (cliqueM n).take v.val := rfl

/-- Ending vertex gadget `t(v_i) = M[i..n] #^{i-1}` (0-indexed `v`, length `n`,
`main.tex:351`). -/
@[expose] def gdVertexEnd (n : ℕ) (v : Fin n) : List ℕ :=
  (cliqueM n).drop v.val ++ List.replicate v.val 0

/-- Explicit concatenation form of `gdVertexEnd n v`. -/
theorem gdVertexEnd_eq (n : ℕ) (v : Fin n) :
    gdVertexEnd n v = (cliqueM n).drop v.val ++ List.replicate v.val 0 := rfl

/-- Directed edge gadget `e(v_i, v_j) = M[i..n] # j # M[1..i-1]` (length `n + 3`,
`main.tex:355`). -/
@[expose] def gdEdgeStr (n : ℕ) (u v : Fin n) : List ℕ :=
  (cliqueM n).drop u.val ++ [0, v.val + 1, 0] ++ (cliqueM n).take u.val

/-- Explicit concatenation form of `gdEdgeStr n u v`. -/
theorem gdEdgeStr_eq (n : ℕ) (u v : Fin n) :
    gdEdgeStr n u v = (cliqueM n).drop u.val ++ [0, v.val + 1, 0] ++ (cliqueM n).take u.val := rfl

@[simp]
theorem gdVertexStart_length (n : ℕ) (v : Fin n) : (gdVertexStart n v).length = n := by
  simp [gdVertexStart]

@[simp]
theorem gdVertexEnd_length (n : ℕ) (v : Fin n) : (gdVertexEnd n v).length = n := by
  simp [gdVertexEnd]

@[simp]
theorem gdEdgeStr_length (n : ℕ) (u v : Fin n) : (gdEdgeStr n u v).length = n + 3 := by
  simp [gdEdgeStr]; omega

/-- Start segment `S(G) = { s(v) : v ∈ V(G) }` (`main.tex:359`). -/
@[expose] def gdStartSeg (n : ℕ) (hn : 0 < n) : GDSegment ℕ where
  width := n
  width_pos := hn
  strings := Finset.univ.image (gdVertexStart n)
  nonempty := ⟨gdVertexStart n ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  length_eq s hs := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
    exact gdVertexStart_length n v

/-- End segment `T(G) = { t(v) : v ∈ V(G) }` (`main.tex:360`). -/
@[expose] def gdEndSeg (n : ℕ) (hn : 0 < n) : GDSegment ℕ where
  width := n
  width_pos := hn
  strings := Finset.univ.image (gdVertexEnd n)
  nonempty := ⟨gdVertexEnd n ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  length_eq s hs := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
    exact gdVertexEnd_length n v

/-- Edge segment `E(G) = { e(u, v) : (u, v) ∈ E(G) }` (`main.tex:361`). -/
@[expose] def gdEdgeSeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hE : ∃ u v, G.Adj u v) : GDSegment ℕ where
  width := n + 3
  width_pos := by omega
  strings := (Finset.univ.filter fun p : Fin n × Fin n ↦ G.Adj p.1 p.2).image
    fun p ↦ gdEdgeStr n p.1 p.2
  nonempty := by
    obtain ⟨u, v, huv⟩ := hE
    exact ⟨gdEdgeStr n u v,
      Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩⟩
  length_eq s hs := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
    exact gdEdgeStr_length n p.1 p.2

/-- Single-symbol dummy GD string `{[#]}` used when `G` has no vertices or no edges (so no
`$k$-clique` exists for `k ≥ 2`). -/
@[expose] def gdDummyText : GDString ℕ :=
  ⟨[⟨1, Nat.one_pos, {[0]}, by simp, by simp⟩]⟩

/-- Explicit constructor form of `gdDummyText`. -/
theorem gdDummyText_eq : gdDummyText = ⟨[⟨1, Nat.one_pos, {[0]}, by simp, by simp⟩]⟩ := rfl

/-- Core GD string `T^k_G = S(G) · E(G)^{k-1} · T(G)` when `0 < n` and `E(G)` is nonempty
(`main.tex:366`). -/
@[expose] def gdCliqueTextCore {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (hn : 0 < n) (hE : ∃ u v, G.Adj u v) : GDString ℕ :=
  ⟨[gdStartSeg n hn] ++ List.replicate (k - 1) (gdEdgeSeg G hE) ++ [gdEndSeg n hn]⟩

/-- Explicit constructor form of `gdCliqueTextCore`. -/
theorem gdCliqueTextCore_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (hn : 0 < n) (hE : ∃ u v, G.Adj u v) :
    gdCliqueTextCore G k hn hE =
      ⟨[gdStartSeg n hn] ++ List.replicate (k - 1) (gdEdgeSeg G hE) ++ [gdEndSeg n hn]⟩ := rfl

/-- Total GD string `T^k_G` for any graph `G` on `Fin n` (`main.tex:366`): equals
`S(G) · E(G)^{k-1} · T(G)` when `0 < n` and `E(G) ≠ ∅`, and `gdDummyText` otherwise. -/
@[expose] def gdCliqueText {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    GDString ℕ :=
  if h : 0 < n ∧ ∃ u v, G.Adj u v then
    gdCliqueTextCore G k h.1 h.2
  else
    gdDummyText

/-- Case-split characterization of `gdCliqueText`. -/
theorem gdCliqueText_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    gdCliqueText G k =
      if h : 0 < n ∧ ∃ u v, G.Adj u v then gdCliqueTextCore G k h.1 h.2 else gdDummyText := rfl

/-- Query pattern `P_S = M # i_1 # M # ⋯ # i_{r} # M` for a list `S` of vertices
(`main.tex:372`). -/
@[expose] def gdCliquePattern (n : ℕ) (S : List (Fin n)) : List ℕ :=
  cliqueM n ++ S.flatMap fun v ↦ [0, v.val + 1, 0] ++ cliqueM n

/-- Explicit concatenation form of `gdCliquePattern n S`. -/
theorem gdCliquePattern_eq (n : ℕ) (S : List (Fin n)) :
    gdCliquePattern n S = cliqueM n ++ S.flatMap fun v ↦ [0, v.val + 1, 0] ++ cliqueM n := rfl

@[simp]
theorem gdCliquePattern_length (n : ℕ) (S : List (Fin n)) :
    (gdCliquePattern n S).length = (S.length + 1) * n + 3 * S.length := by
  simp only [gdCliquePattern, List.length_append, cliqueM_length, List.length_flatMap,
    List.length_cons, List.length_nil]
  have hsum : (S.map fun _ : Fin n ↦ 3 + n).sum = S.length * (3 + n) := by
    simp [List.map_const']
  rw [hsum]; ring

theorem gdCliquePattern_le_n {n x : ℕ} {S : List (Fin n)} (hx : x ∈ gdCliquePattern n S) :
    x ≤ n := by
  simp only [gdCliquePattern, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with hM | ⟨v, _, (rfl | rfl | rfl) | hM⟩
  · exact (lt_succ_of_mem_cliqueM hM).2
  · omega
  · omega
  · omega
  · exact (lt_succ_of_mem_cliqueM hM).2

/-- Helper: blocks of `gdCliquePattern n S` separated by `0`. -/
def patBlocks (n : ℕ) : List (Fin n) → List (List ℕ)
  | [] => [cliqueM n]
  | v :: rest => cliqueM n :: [v.val + 1] :: patBlocks n rest

theorem patBlocks_length (n : ℕ) (S : List (Fin n)) :
    (patBlocks n S).length = 2 * S.length + 1 := by
  induction S with
  | nil => simp [patBlocks]
  | cons v rest ih => simp [patBlocks, ih]; omega

theorem patBlocks_ne_nil (n : ℕ) (S : List (Fin n)) : patBlocks n S ≠ [] := by
  cases S <;> simp [patBlocks]

theorem joinWith_patBlocks (n : ℕ) (S : List (Fin n)) :
    joinWith 0 (patBlocks n S) = gdCliquePattern n S := by
  induction S with
  | nil => simp [patBlocks, joinWith, gdCliquePattern]
  | cons v rest ih =>
    simp only [patBlocks, gdCliquePattern, List.flatMap_cons]
    rw [joinWith_cons_of_ne_nil 0 (cliqueM n) (List.cons_ne_nil _ _),
      joinWith_cons_of_ne_nil 0 [v.val + 1] (patBlocks_ne_nil n rest), ih]
    simp [gdCliquePattern]

theorem patBlocks_zero_free (n : ℕ) (S : List (Fin n)) :
    ∀ b ∈ patBlocks n S, 0 ∉ b := by
  induction S with
  | nil =>
    intro b hb
    simp only [patBlocks, List.mem_singleton] at hb
    exact hb ▸ zero_not_mem_cliqueM n
  | cons v rest ih =>
    intro b hb
    simp only [patBlocks, List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · exact zero_not_mem_cliqueM n
    · simp
    · exact ih b hb

theorem patBlocks_getElem_even (n : ℕ) (S : List (Fin n)) (r : ℕ) (hr : r ≤ S.length) :
    (patBlocks n S)[2 * r]'(by rw [patBlocks_length]; omega) = cliqueM n := by
  induction S generalizing r with
  | nil =>
    simp only [List.length_nil] at hr
    have : r = 0 := by omega
    subst this; simp [patBlocks]
  | cons v rest ih =>
    cases r with
    | zero => simp [patBlocks]
    | succ r =>
      have hidx : 2 * (r + 1) = (2 * r) + 2 := by omega
      simpa [patBlocks, hidx] using ih r (by simpa using hr)

theorem patBlocks_getElem_odd (n : ℕ) (S : List (Fin n)) (r : ℕ) (hr : r < S.length) :
    (patBlocks n S)[2 * r + 1]'(by rw [patBlocks_length]; omega) = [(S[r]'hr).val + 1] := by
  induction S generalizing r with
  | nil => exact absurd hr (Nat.not_lt_zero _)
  | cons v rest ih =>
    cases r with
    | zero => simp [patBlocks]
    | succ r =>
      have hidx : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
      simpa [patBlocks, hidx] using ih r (by simpa using hr)

/-- Helper: blocks of a chain of edges `e(a_1, b_1) ⋯ e(a_r, b_r)` bracketed by `M[0..u_0)` on
the left and `M[u_end..n)` on the right, separated by `0`. -/
def edgeChainBlocks (n : ℕ) : Fin n → List (Fin n × Fin n) → Fin n → List (List ℕ)
  | uL, [], uR => [(cliqueM n).take uL.val ++ (cliqueM n).drop uR.val]
  | uL, (a, b) :: rest, uR =>
      ((cliqueM n).take uL.val ++ (cliqueM n).drop a.val) :: [b.val + 1] ::
        edgeChainBlocks n a rest uR

theorem edgeChainBlocks_length (n : ℕ) (uL : Fin n) (es : List (Fin n × Fin n))
    (uR : Fin n) : (edgeChainBlocks n uL es uR).length = 2 * es.length + 1 := by
  induction es generalizing uL with
  | nil => simp [edgeChainBlocks]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp [edgeChainBlocks, ih]; omega

theorem edgeChainBlocks_ne_nil (n : ℕ) (uL : Fin n) (es : List (Fin n × Fin n))
    (uR : Fin n) : edgeChainBlocks n uL es uR ≠ [] := by
  cases es with
  | nil => simp [edgeChainBlocks]
  | cons p rest => rcases p with ⟨a, b⟩; simp [edgeChainBlocks]

theorem edgeChainBlocks_zero_free (n : ℕ) (uL : Fin n) (es : List (Fin n × Fin n))
    (uR : Fin n) : ∀ b ∈ edgeChainBlocks n uL es uR, 0 ∉ b := by
  have htake : ∀ k, 0 ∉ (cliqueM n).take k :=
    fun k h ↦ zero_not_mem_cliqueM n (List.mem_of_mem_take h)
  have hdrop : ∀ k, 0 ∉ (cliqueM n).drop k :=
    fun k h ↦ zero_not_mem_cliqueM n (List.mem_of_mem_drop h)
  induction es generalizing uL with
  | nil =>
    intro b hb
    simp only [edgeChainBlocks, List.mem_singleton] at hb
    subst hb; simp [htake, hdrop]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    intro c hc
    simp only [edgeChainBlocks, List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · simp [htake, hdrop]
    · simp
    · exact ih a c hc

theorem joinWith_edgeChainBlocks (n : ℕ) (uL : Fin n) (es : List (Fin n × Fin n))
    (uR : Fin n) :
    joinWith 0 (edgeChainBlocks n uL es uR) =
      (cliqueM n).take uL.val ++
        (es.flatMap fun p ↦ gdEdgeStr n p.1 p.2) ++ (cliqueM n).drop uR.val := by
  induction es generalizing uL with
  | nil => simp [edgeChainBlocks, joinWith]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [edgeChainBlocks, List.flatMap_cons]
    rw [joinWith_cons_of_ne_nil 0 _ (List.cons_ne_nil _ _),
      joinWith_cons_of_ne_nil 0 [b.val + 1] (edgeChainBlocks_ne_nil n a rest uR), ih a, gdEdgeStr]
    simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem edgeChainBlocks_getElem_odd (n : ℕ) (uL : Fin n) (es : List (Fin n × Fin n))
    (uR : Fin n) (r : ℕ) (hr : r < es.length) :
    (edgeChainBlocks n uL es uR)[2 * r + 1]'(by rw [edgeChainBlocks_length]; omega) =
      [(es[r]'hr).2.val + 1] := by
  induction es generalizing uL r with
  | nil => exact absurd hr (Nat.not_lt_zero _)
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    cases r with
    | zero => simp [edgeChainBlocks]
    | succ r =>
      have hidx : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
      simpa [edgeChainBlocks, hidx] using ih a r (by simpa using hr)

theorem edgeChainBlocks_getElem_even_interior (n : ℕ) (uL : Fin n)
    (es : List (Fin n × Fin n)) (uR : Fin n) (r : ℕ) (hr : r + 1 < es.length) :
    (edgeChainBlocks n uL es uR)[2 * (r + 1)]'(by rw [edgeChainBlocks_length]; omega) =
      (cliqueM n).take (es[r]'(by omega)).1.val ++
        (cliqueM n).drop (es[r + 1]'hr).1.val := by
  induction es generalizing uL r with
  | nil => simp at hr
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    cases r with
    | zero =>
      cases rest with
      | nil => simp at hr
      | cons p' rest' =>
        rcases p' with ⟨a', b'⟩
        simp [edgeChainBlocks]
    | succ r =>
      have hidx : 2 * (r + 1 + 1) = (2 * (r + 1)) + 2 := by omega
      simpa [edgeChainBlocks, hidx] using ih a r (by simpa using hr)

theorem edgeChainBlocks_getElem_last (n : ℕ) (uL : Fin n)
    (es : List (Fin n × Fin n)) (uR : Fin n) (hne : 0 < es.length) :
    (edgeChainBlocks n uL es uR)[2 * es.length]'(by rw [edgeChainBlocks_length]; omega) =
      (cliqueM n).take (es[es.length - 1]'(by omega)).1.val ++ (cliqueM n).drop uR.val := by
  induction es generalizing uL with
  | nil => simp at hne
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    cases rest with
    | nil => simp [edgeChainBlocks]
    | cons p' rest' =>
      have hidx : 2 * ((a, b) :: p' :: rest').length = 2 * (p' :: rest').length + 2 := by
        simp; omega
      have hres := ih a (by simp)
      have heq : (edgeChainBlocks n uL ((a, b) :: p' :: rest') uR)[2 * ((a,
            b) :: p' :: rest').length]'(by rw [edgeChainBlocks_length]; omega) =
          (edgeChainBlocks n a (p' :: rest') uR)[2 * (p' :: rest').length]'(by
            rw [edgeChainBlocks_length]; omega) := by
        simp only [edgeChainBlocks, hidx, List.getElem_cons_succ]
      rw [heq]
      simpa using hres

theorem edgeChainBlocks_getElem_zero_of_pos (n : ℕ) (uL : Fin n)
    (es : List (Fin n × Fin n)) (uR : Fin n) (hne : 0 < es.length) :
    (edgeChainBlocks n uL es uR)[0]'(by rw [edgeChainBlocks_length]; omega) =
      (cliqueM n).take uL.val ++ (cliqueM n).drop (es[0]'hne).1.val := by
  cases es with
  | nil => simp at hne
  | cons p rest => rcases p with ⟨a, b⟩; simp [edgeChainBlocks]

theorem mem_language_replicate_edgeSeg {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hE : ∃ u v, G.Adj u v) (r : ℕ) (w : List ℕ) :
    w ∈ (EDString.mk (List.replicate r (gdEdgeSeg G hE).toEDSegment)).language ↔
      ∃ es : List (Fin n × Fin n), es.length = r ∧ (∀ p ∈ es, G.Adj p.1 p.2) ∧
        w = es.flatMap fun p ↦ gdEdgeStr n p.1 p.2 := by
  induction r generalizing w with
  | zero =>
    simp only [List.replicate_zero, EDString.language_mk_nil, Set.mem_singleton_iff]
    constructor
    · rintro rfl; exact ⟨[], rfl, by simp, rfl⟩
    · rintro ⟨es, hlen, _, rfl⟩
      cases es with
      | nil => rfl
      | cons _ _ => simp at hlen
  | succ r ih =>
    rw [List.replicate_succ, EDString.language_mk_cons, mem_stringProd_iff]
    constructor
    · rintro ⟨s, hs, w', hw', rfl⟩
      simp only [GDSegment.toEDSegment_strings, gdEdgeSeg, Finset.mem_coe, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      obtain ⟨es, hlen, hadj, rfl⟩ := (ih w').mp hw'
      refine ⟨p :: es, by simp [hlen], ?_, by simp⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · exact hadj q hq
    · rintro ⟨es, hlen, hadj, rfl⟩
      cases es with
      | nil => simp at hlen
      | cons p rest =>
        refine ⟨gdEdgeStr n p.1 p.2, ?_, rest.flatMap fun q ↦ gdEdgeStr n q.1 q.2, ?_, by simp⟩
        · simp only [GDSegment.toEDSegment_strings, gdEdgeSeg, Finset.mem_coe, Finset.mem_image,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨p, hadj p (by simp), rfl⟩
        · exact (ih _).mpr ⟨rest, by simpa using hlen,
            fun q hq ↦ hadj q (List.mem_cons_of_mem _ hq), rfl⟩

/-- **Lemma 9** (`lem:gd-reduction`, `main.tex:376-378`, adapted from [bringmannDichotomy2016]):
for `k ≥ 2`, a graph `G` on `n` vertices, and any `(k - 1)`-clique `S` (given as a duplicate-free
list of length `k - 1`), the pattern `P_S` occurs in `T^k_G` if and only if there exists a vertex
`u` such that `S ∪ {u}` is a `k`-clique in `G`. -/
theorem lemma_gd_reduction {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : List (Fin n)) (hlen : S.length = k - 1)
    (hclique : G.IsNClique (k - 1) S.toFinset) :
    (gdCliqueText G k).toEDString.Occurs (gdCliquePattern n S) ↔
      ∃ u : Fin n, G.IsNClique k (insert u S.toFinset) := by
  by_cases hvalid : 0 < n ∧ ∃ u v, G.Adj u v
  · simp only [gdCliqueText, hvalid]
    obtain ⟨hn, hE⟩ := hvalid
    have hlang : ∀ w, w ∈ (gdCliqueTextCore G k hn hE).toEDString.language ↔
        ∃ (uL uR : Fin n) (es : List (Fin n × Fin n)),
          es.length = k - 1 ∧ (∀ p ∈ es, G.Adj p.1 p.2) ∧
          w = List.replicate (n - uL.val) 0 ++
            joinWith 0 (edgeChainBlocks n uL es uR) ++ List.replicate uR.val 0 := by
      intro w
      have hseg : (gdCliqueTextCore G k hn hE).toEDString =
          (EDString.mk [(gdStartSeg n hn).toEDSegment]).append
            ((EDString.mk (List.replicate (k - 1) (gdEdgeSeg G hE).toEDSegment)).append
              (EDString.mk [(gdEndSeg n hn).toEDSegment])) := by
        simp [gdCliqueTextCore, GDString.toEDString_mk, EDString.append_mk, List.map_replicate]
      rw [hseg, EDString.language_append, EDString.language_append, mem_stringProd_iff]
      constructor
      · rintro ⟨s, hs, _, ⟨mid, hmid, t, ht, rfl⟩, rfl⟩
        simp only [EDString.language_mk_singleton, GDSegment.toEDSegment_strings, gdStartSeg,
          Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hs
        simp only [EDString.language_mk_singleton, GDSegment.toEDSegment_strings, gdEndSeg,
          Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at ht
        obtain ⟨uL, rfl⟩ := hs
        obtain ⟨uR, rfl⟩ := ht
        obtain ⟨es, hes_len, hes_adj, rfl⟩ :=
          (mem_language_replicate_edgeSeg G hE (k - 1) mid).mp hmid
        refine ⟨uL, uR, es, hes_len, hes_adj, ?_⟩
        rw [joinWith_edgeChainBlocks]
        simp [gdVertexStart, gdVertexEnd, List.append_assoc]
      · rintro ⟨uL, uR, es, hes_len, hes_adj, rfl⟩
        refine ⟨gdVertexStart n uL, ?_,
          (es.flatMap fun p ↦ gdEdgeStr n p.1 p.2) ++ gdVertexEnd n uR, ?_, ?_⟩
        · simp [GDSegment.toEDSegment_strings, gdStartSeg]
        · rw [mem_stringProd_iff]
          refine ⟨es.flatMap fun p ↦ gdEdgeStr n p.1 p.2,
            (mem_language_replicate_edgeSeg G hE (k - 1) _).mpr ⟨es, hes_len, hes_adj, rfl⟩,
            gdVertexEnd n uR, ?_, rfl⟩
          simp [GDSegment.toEDSegment_strings, gdEndSeg]
        · rw [joinWith_edgeChainBlocks]
          simp [gdVertexStart, gdVertexEnd, List.append_assoc]
    constructor
    · rintro ⟨w, hw, hinf⟩
      obtain ⟨uL, uR, es, hes_len, hes_adj, rfl⟩ := (hlang w).mp hw
      rw [← joinWith_patBlocks n S] at hinf
      have hlen_bl : (patBlocks n S).length = (edgeChainBlocks n uL es uR).length := by
        rw [patBlocks_length, edgeChainBlocks_length, hlen, hes_len]
      have h2_bl : 2 ≤ (patBlocks n S).length := by rw [patBlocks_length, hlen]; omega
      have hM_ne : cliqueM n ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hx0 : (patBlocks n S)[0]'(by omega) ≠ [] := by
        simpa using (patBlocks_getElem_even n S 0 (Nat.zero_le _)).symm ▸ hM_ne
      have hxlast : (patBlocks n S)[(patBlocks n S).length - 1]'(by omega) ≠ [] := by
        have hidx : (patBlocks n S).length - 1 = 2 * S.length := by rw [patBlocks_length]; omega
        have heq_last : (patBlocks n S)[(patBlocks n S).length - 1]'(by omega) = cliqueM n := by
          simpa [hidx] using patBlocks_getElem_even n S S.length (le_refl _)
        exact heq_last.symm ▸ hM_ne
      have hint := joinWith_infix_interior_eq hlen_bl h2_bl (patBlocks_zero_free n S)
        (edgeChainBlocks_zero_free n uL es uR) hx0 hxlast hinf
      have hes_pos : 0 < es.length := by omega
      let u : Fin n := (es[0]'hes_pos).1
      -- All edges in `es` share the same source vertex `u`.
      have hsrc : ∀ r (hr : r < es.length), (es[r]'hr).1 = u := by
        intro r hr
        induction r with
        | zero => rfl
        | succ r ih =>
          have hprev := ih (by omega)
          have hbl := hint (2 * (r + 1)) (by omega) (by rw [patBlocks_length, hlen]; omega)
          rw [patBlocks_getElem_even n S (r + 1) (by omega),
            edgeChainBlocks_getElem_even_interior n uL es uR r hr] at hbl
          have hbl_len := congrArg List.length hbl
          simp only [cliqueM_length, List.length_append, List.length_take, List.length_drop,
            Nat.min_eq_left (Nat.le_of_lt (es[r]'(by omega)).1.isLt)] at hbl_len
          have hfin : (es[r + 1]'hr).1.val = (es[r]'(by omega)).1.val := by
            have := (es[r + 1]'hr).1.isLt; omega
          exact Fin.ext (hfin.trans (congrArg Fin.val hprev))
      -- Target vertex of edge `r` is `S[r]`.
      have hdst : ∀ r (hr : r < es.length), (es[r]'hr).2 = S[r]'(by omega) := by
        intro r hr
        have hbl := hint (2 * r + 1) (by omega) (by rw [patBlocks_length, hlen]; omega)
        rw [patBlocks_getElem_odd n S r (by omega),
          edgeChainBlocks_getElem_odd n uL es uR r hr] at hbl
        simp only [List.cons.injEq, and_true] at hbl
        exact Fin.ext (by omega)
      refine ⟨u, ?_⟩
      have hcard_eq : (k - 1) + 1 = k := by omega
      rw [← hcard_eq]
      apply hclique.insert
      intro v hv
      have hv_mem : v ∈ S := List.mem_toFinset.mp hv
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hv_mem
      have hres : r < es.length := by omega
      have hadj := hes_adj (es[r]'hres) (List.getElem_mem hres)
      rw [hsrc r hres, hdst r hres] at hadj
      exact hadj
    · rintro ⟨u, hcl⟩
      have hu_not_mem : u ∉ S.toFinset := by
        intro hmem
        have h1 := hcl.card_eq
        rw [Finset.insert_eq_of_mem hmem, hclique.card_eq] at h1
        omega
      have hu_adj : ∀ v ∈ S, G.Adj u v := by
        intro v hv
        have hv' : v ∈ S.toFinset := List.mem_toFinset.mpr hv
        exact hcl.isClique (Finset.mem_insert_self u _) (Finset.mem_insert_of_mem hv')
          (fun h ↦ hu_not_mem (h ▸ hv'))
      let es : List (Fin n × Fin n) := S.map fun v ↦ (u, v)
      have hw : List.replicate (n - u.val) 0 ++
          joinWith 0 (edgeChainBlocks n u es u) ++ List.replicate u.val 0 ∈
            (gdCliqueTextCore G k hn hE).toEDString.language := by
        refine (hlang _).mpr ⟨u, u, es, by simp [es, hlen], ?_, rfl⟩
        intro p hp
        simp only [es, List.mem_map] at hp
        obtain ⟨v, hv, rfl⟩ := hp
        exact hu_adj v hv
      have hjoin_eq : joinWith 0 (edgeChainBlocks n u es u) = gdCliquePattern n S := by
        rw [joinWith_edgeChainBlocks]
        have hflat : ∀ (L : List (Fin n)),
            (cliqueM n).take u.val ++
              ((L.map fun v ↦ (u, v)).flatMap fun p ↦ gdEdgeStr n p.1 p.2) ++
              (cliqueM n).drop u.val = gdCliquePattern n L := by
          intro L
          induction L with
          | nil =>
            simp [gdCliquePattern, List.take_append_drop]
          | cons v rest ih =>
            simp only [List.map_cons, List.flatMap_cons, gdEdgeStr, gdCliquePattern]
            calc (cliqueM n).take u.val ++
                  (((cliqueM n).drop u.val ++ [0, v.val + 1, 0] ++ (cliqueM n).take u.val) ++
                    ((rest.map fun v ↦ (u, v)).flatMap fun p ↦ gdEdgeStr n p.1 p.2)) ++
                  (cliqueM n).drop u.val
                = ((cliqueM n).take u.val ++ (cliqueM n).drop u.val) ++
                    ([0, v.val + 1, 0] ++
                      ((cliqueM n).take u.val ++
                        ((rest.map fun v ↦ (u, v)).flatMap fun p ↦ gdEdgeStr n p.1 p.2) ++
                        (cliqueM n).drop u.val)) := by
                  simp only [List.append_assoc]
              _ = cliqueM n ++ ([0, v.val + 1, 0] ++ gdCliquePattern n rest) := by
                  rw [List.take_append_drop, ih]
              _ = cliqueM n ++ ([0, v.val + 1, 0] ++ cliqueM n ++
                    rest.flatMap fun v ↦ [0, v.val + 1, 0] ++ cliqueM n) := by
                  simp only [gdCliquePattern, List.append_assoc]
        exact hflat S
      refine ⟨_, hw, ?_⟩
      rw [hjoin_eq]
      exact ⟨List.replicate (n - u.val) 0, List.replicate u.val 0, rfl⟩
  · -- Degenerate case: `n = 0` or `G` has no edges.
    simp only [gdCliqueText, hvalid, ↓reduceDIte]
    constructor
    · rintro ⟨w, hw, pref, suff, heq⟩
      exfalso
      simp only [gdDummyText, GDString.toEDString_mk, List.map_cons, List.map_nil,
        EDString.language_mk_singleton, GDSegment.toEDSegment_strings, Finset.coe_singleton,
        Set.mem_singleton_iff] at hw
      subst hw
      have hlen_eq := congrArg List.length heq
      simp only [List.length_append, gdCliquePattern_length, hlen, List.length_singleton] at hlen_eq
      omega
    · rintro ⟨u, hcl⟩
      exfalso
      have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ Fin.elim0 (h0 ▸ u))
      have hcard_ge : 2 ≤ (insert u S.toFinset).card := by rw [hcl.card_eq]; omega
      obtain ⟨x, hx, y, hy, hxy⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (insert u S.toFinset).card)
      exact hvalid ⟨hn, x, y, hcl.isClique hx hy hxy⟩

/-- **Corollary 10** (`cor:reduction`, `main.tex:380-382`): size, length, and pattern-length bounds
for `gdCliqueText` and `gdCliquePattern`, together with the exact extension equivalence. -/
theorem corollary_gd_reduction {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (gdCliqueText G k).length ≤ k + 1 ∧
    (gdCliqueText G k).size ≤ 2 * n ^ 2 + (k - 1) * n ^ 2 * (n + 3) + 1 ∧
    ∀ S : List (Fin n), S.length = k - 1 → G.IsNClique (k - 1) S.toFinset →
      (gdCliquePattern n S).length = k * n + 3 * (k - 1) ∧
      ((gdCliqueText G k).toEDString.Occurs (gdCliquePattern n S) ↔
        ∃ u : Fin n, G.IsNClique k (insert u S.toFinset)) := by
  have hlen_bound : (gdCliqueText G k).length ≤ k + 1 := by
    unfold gdCliqueText
    split_ifs with h
    · simp [gdCliqueTextCore, GDString.length_mk]; omega
    · simp [gdDummyText, GDString.length_mk]
  have hsize_bound : (gdCliqueText G k).size ≤ 2 * n ^ 2 + (k - 1) * n ^ 2 * (n + 3) + 1 := by
    unfold gdCliqueText
    split_ifs with h
    · rcases h with ⟨hn, hE⟩
      have hstart_card : (gdStartSeg n hn).strings.card ≤ n := by
        calc (Finset.univ.image (gdVertexStart n)).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
          _ = n := by simp
      have hend_card : (gdEndSeg n hn).strings.card ≤ n := by
        calc (Finset.univ.image (gdVertexEnd n)).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
          _ = n := by simp
      have hedge_card : (gdEdgeSeg G hE).strings.card ≤ n * n := by
        calc ((Finset.univ.filter fun p : Fin n × Fin n ↦ G.Adj p.1 p.2).image
              fun p ↦ gdEdgeStr n p.1 p.2).card
            ≤ (Finset.univ.filter fun p : Fin n × Fin n ↦ G.Adj p.1 p.2).card :=
              Finset.card_image_le
          _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
          _ = n * n := by simp
      have hs1 : (gdStartSeg n hn).size ≤ n ^ 2 := by
        rw [GDSegment.size_eq_width_mul_card, GDSegment.card_eq_strings_card]
        have hwid : (gdStartSeg n hn).width = n := rfl
        rw [hwid]; nlinarith only [hstart_card, Nat.zero_le n]
      have hs2 : (gdEndSeg n hn).size ≤ n ^ 2 := by
        rw [GDSegment.size_eq_width_mul_card, GDSegment.card_eq_strings_card]
        have hwid : (gdEndSeg n hn).width = n := rfl
        rw [hwid]; nlinarith only [hend_card, Nat.zero_le n]
      have hs3 : (gdEdgeSeg G hE).size ≤ n ^ 2 * (n + 3) := by
        rw [GDSegment.size_eq_width_mul_card, GDSegment.card_eq_strings_card]
        have hwid : (gdEdgeSeg G hE).width = n + 3 := rfl
        rw [hwid]
        calc (n + 3) * (gdEdgeSeg G hE).strings.card ≤ (n + 3) * (n * n) :=
              Nat.mul_le_mul_left _ hedge_card
          _ = n ^ 2 * (n + 3) := by ring
      have htot : (gdCliqueTextCore G k hn hE).size =
          (gdStartSeg n hn).size + (k - 1) * (gdEdgeSeg G hE).size + (gdEndSeg n hn).size := by
        rw [GDString.size_eq_sum_map]
        simp [gdCliqueTextCore, List.map_replicate, List.sum_replicate, smul_eq_mul]; omega
      rw [htot]
      have hmul : (k - 1) * (gdEdgeSeg G hE).size ≤ (k - 1) * (n ^ 2 * (n + 3)) :=
        Nat.mul_le_mul_left _ hs3
      have hassoc : (k - 1) * (n ^ 2 * (n + 3)) = (k - 1) * n ^ 2 * (n + 3) := by ring
      omega
    · rw [GDString.size_eq_sum_map]
      simp [gdDummyText, GDSegment.size_eq_width_mul_card, GDSegment.card_eq_strings_card]
  refine ⟨hlen_bound, hsize_bound, fun S hlen hcl ↦ ?_⟩
  refine ⟨?_, lemma_gd_reduction hk G S hlen hcl⟩
  rw [gdCliquePattern_length, hlen]
  have : k - 1 + 1 = k := by omega
  rw [this]

/-! ### 4. Neighborhood subgraphs and `$`-delimited group concatenation (Theorem 11) -/

/-- Neighborhood subgraph `G_v` on `Fin n` (`main.tex:390`): retains edges whose endpoints are
both adjacent to `v` (keeping the common vertex set `Fin n` so `P_S` is independent of `v`). -/
@[expose] def neighborSubgraph {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    SimpleGraph (Fin n) where
  Adj u w := G.Adj v u ∧ G.Adj v w ∧ G.Adj u w
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.2.2⟩

/-- Decidability of adjacency in `neighborSubgraph G v`. -/
instance decidableAdj_neighborSubgraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : DecidableRel (neighborSubgraph G v).Adj :=
  fun u w ↦ inferInstanceAs (Decidable (G.Adj v u ∧ G.Adj v w ∧ G.Adj u w))

/-- Fresh delimiter segment `{[$]}` with `$ = n + 1` (`main.tex:391`). -/
@[expose] def gdDollarSeg (n : ℕ) : GDSegment ℕ :=
  ⟨1, Nat.one_pos, {[n + 1]}, by simp, by simp⟩

/-- String set of `gdDollarSeg n`. -/
theorem gdDollarSeg_strings (n : ℕ) : (gdDollarSeg n).strings = {[n + 1]} := rfl

/-- Concatenate a list of GD strings, terminating each by the delimiter segment `gdDollarSeg n`
(`main.tex:391`). -/
@[expose] def gdConcatGroup (n : ℕ) (Ts : List (GDString ℕ)) : GDString ℕ :=
  ⟨Ts.flatMap fun T ↦ T.segments ++ [gdDollarSeg n]⟩

/-- Explicit constructor form of `gdConcatGroup n Ts`. -/
theorem gdConcatGroup_eq (n : ℕ) (Ts : List (GDString ℕ)) :
    gdConcatGroup n Ts = ⟨Ts.flatMap fun T ↦ T.segments ++ [gdDollarSeg n]⟩ := rfl

theorem gdConcatGroup_length (n : ℕ) (Ts : List (GDString ℕ)) :
    (gdConcatGroup n Ts).length = (Ts.map fun T ↦ T.length + 1).sum := by
  simp [gdConcatGroup, GDString.length_eq_segments_length, List.length_flatMap]

theorem gdConcatGroup_size (n : ℕ) (Ts : List (GDString ℕ)) :
    (gdConcatGroup n Ts).size = (Ts.map fun T ↦ T.size + 1).sum := by
  induction Ts with
  | nil => rw [GDString.size_eq_sum_map]; simp [gdConcatGroup]
  | cons T rest ih =>
    rw [GDString.size_eq_sum_map, gdConcatGroup, List.flatMap_cons, List.map_append,
      List.sum_append, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hd : (gdDollarSeg n).size = 1 := by
      rw [GDSegment.size_eq_width_mul_card, GDSegment.card_eq_strings_card]
      simp [gdDollarSeg]
    rw [← GDString.size_eq_sum_map, ← GDString.size_eq_sum_map,
      show GDString.mk (List.flatMap (fun T ↦ T.segments ++ [gdDollarSeg n]) rest) =
        gdConcatGroup n rest from rfl, hd, ih]
    simp [List.map_cons, List.sum_cons]

/-- Occurrence in a `$`-delimited concatenation of ED strings reduces to occurrence in one
component whenever `d ∉ P`. -/
private theorem occurs_delimited_append {d : ℕ} {P : List ℕ} (hdP : d ∉ P)
    {w₁ w₂ : List ℕ} :
    P <:+: w₁ ++ d :: w₂ ↔ P <:+: w₁ ∨ P <:+: w₂ := by
  constructor
  · rintro ⟨pref, suff, heq⟩
    by_cases hlt : pref.length + P.length ≤ w₁.length
    · left
      refine ⟨pref, (w₁.drop (pref.length + P.length)), ?_⟩
      have h1 := congrArg (List.take w₁.length) heq
      rw [List.take_append_of_le_length (le_refl _), List.take_length] at h1
      have h2 : (pref ++ P ++ suff).take w₁.length =
          pref ++ P ++ suff.take (w₁.length - (pref.length + P.length)) := by
        rw [List.take_append, List.take_of_length_le (by simp; omega)]
        simp only [List.length_append]
      rw [h2] at h1
      have hdrop : w₁.drop (pref.length + P.length) =
          suff.take (w₁.length - (pref.length + P.length)) := by
        conv_lhs => rw [← h1]
        rw [List.drop_left' (by simp)]
      rw [hdrop, h1]
    · by_cases hge : w₁.length + 1 ≤ pref.length
      · right
        refine ⟨pref.drop (w₁.length + 1), suff, ?_⟩
        have h1 := congrArg (List.drop (w₁.length + 1)) heq
        have hw1 : (w₁ ++ d :: w₂).drop (w₁.length + 1) = w₂ := by
          have : w₁ ++ d :: w₂ = (w₁ ++ [d]) ++ w₂ := by simp
          rw [this, List.drop_append_of_le_length (by simp)]
          simp
        rw [hw1, List.append_assoc, List.drop_append_of_le_length (by omega)] at h1
        simpa [List.append_assoc] using h1
      · exfalso
        have hidx_l : w₁.length < (pref ++ P ++ suff).length := by
          have hlen_eq := congrArg List.length heq
          simp only [List.length_append, List.length_cons] at hlen_eq ⊢; omega
        have h1 : (pref ++ P ++ suff)[w₁.length]'hidx_l =
            P[w₁.length - pref.length]'(by omega) := by
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by omega)]
        have h2 : (w₁ ++ d :: w₂)[w₁.length]'(by rw [← heq]; exact hidx_l) = d := by
          rw [List.getElem_append_right (le_refl _)]; simp
        have h3 : (pref ++ P ++ suff)[w₁.length]'hidx_l =
            (w₁ ++ d :: w₂)[w₁.length]'(by rw [← heq]; exact hidx_l) := by
          simp [heq]
        rw [h1, h2] at h3
        exact hdP (h3 ▸ List.getElem_mem (by omega))
  · rintro (⟨pref, suff, rfl⟩ | ⟨pref, suff, rfl⟩)
    · exact ⟨pref, suff ++ d :: w₂, by simp [List.append_assoc]⟩
    · exact ⟨w₁ ++ d :: pref, suff, by simp [List.append_assoc]⟩

theorem gdConcatGroup_occurs_iff {n : ℕ} {Ts : List (GDString ℕ)} {P : List ℕ}
    (hP : P ≠ []) (hdP : n + 1 ∉ P) :
    (gdConcatGroup n Ts).toEDString.Occurs P ↔ ∃ T ∈ Ts, T.toEDString.Occurs P := by
  induction Ts with
  | nil =>
    simp only [gdConcatGroup, List.flatMap_nil, GDString.toEDString_mk, List.map_nil,
      EDString.occurs_iff_exists_infix, EDString.language_mk_nil, Set.mem_singleton_iff,
      exists_eq_left, List.not_mem_nil, false_and, exists_false, iff_false]
    rintro ⟨pref, suff, h⟩
    have := congrArg List.length h
    simp only [List.length_append, List.length_nil] at this
    exact hP (List.eq_nil_of_length_eq_zero (by omega))
  | cons T rest ih =>
    have hseg : (gdConcatGroup n (T :: rest)).toEDString =
        (T.toEDString.append (EDString.mk [(gdDollarSeg n).toEDSegment])).append
          (gdConcatGroup n rest).toEDString := by
      rcases T with ⟨segs⟩
      simp [gdConcatGroup, GDString.toEDString_mk, EDString.append_mk, List.append_assoc]
    constructor
    · rintro ⟨w, hw, hinf⟩
      rw [hseg, EDString.language_append, EDString.language_append, mem_stringProd_iff] at hw
      obtain ⟨_, ⟨w₁, hw₁, dstr, hdstr, rfl⟩, w₂, hw₂, rfl⟩ := hw
      simp only [EDString.language_mk_singleton, gdDollarSeg, GDSegment.toEDSegment_strings,
        Finset.coe_singleton, Set.mem_singleton_iff] at hdstr
      subst hdstr
      have hinf' : P <:+: w₁ ++ (n + 1) :: w₂ := by simpa [List.append_assoc] using hinf
      rcases (occurs_delimited_append hdP).mp hinf' with h1 | h2
      · exact ⟨T, List.mem_cons_self, w₁, hw₁, h1⟩
      · obtain ⟨T', hT', hocc⟩ := ih.mp ⟨w₂, hw₂, h2⟩
        exact ⟨T', List.mem_cons_of_mem _ hT', hocc⟩
    · rintro ⟨T', hT', hocc⟩
      rcases List.mem_cons.mp hT' with rfl | hmem
      · obtain ⟨w₁, hw₁, hinf⟩ := hocc
        obtain ⟨w₂, hw₂⟩ := (gdConcatGroup n rest).toEDString.language_nonempty
        refine ⟨w₁ ++ (n + 1) :: w₂, ?_, (occurs_delimited_append hdP).mpr (Or.inl hinf)⟩
        rw [hseg, EDString.language_append, EDString.language_append, mem_stringProd_iff]
        refine ⟨w₁ ++ [n + 1], ⟨w₁, hw₁, [n + 1], ?_, rfl⟩, w₂, hw₂, by simp [List.append_assoc]⟩
        simp [gdDollarSeg, GDSegment.toEDSegment_strings]
      · obtain ⟨w₂, hw₂, hinf⟩ := ih.mpr ⟨T', hmem, hocc⟩
        obtain ⟨w₁, hw₁⟩ := T.toEDString.language_nonempty
        refine ⟨w₁ ++ (n + 1) :: w₂, ?_, (occurs_delimited_append hdP).mpr (Or.inr hinf)⟩
        rw [hseg, EDString.language_append, EDString.language_append, mem_stringProd_iff]
        refine ⟨w₁ ++ [n + 1], ⟨w₁, hw₁, [n + 1], ?_, rfl⟩, w₂, hw₂, by simp [List.append_assoc]⟩
        simp [gdDollarSeg, GDSegment.toEDSegment_strings]

/-- Grouped neighborhood-subgraph equivalence used in **Theorem 11** (`main.tex:390-394`):
for `k ≥ 3`, a list of vertices `vs`, and a `(k - 2)`-clique `S` in `G`, `P_S` occurs in the
`$`-delimited group of `T^{k-1}_{G_v}` (`v ∈ vs`) iff `∃ v ∈ vs, ∃ u, S ∪ {u, v}` is a
`k`-clique in `G`. -/
theorem gd_neighbor_group_equiv {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (vs : List (Fin n)) (S : List (Fin n))
    (hlen : S.length = k - 2) (hclique : G.IsNClique (k - 2) S.toFinset) :
    (gdConcatGroup n (vs.map fun v ↦ gdCliqueText (neighborSubgraph G v) (k - 1))).toEDString.Occurs
        (gdCliquePattern n S) ↔
      ∃ v ∈ vs, ∃ u : Fin n, G.IsNClique k (insert u (insert v S.toFinset)) := by
  have hP_ne : gdCliquePattern n S ≠ [] := by
    intro h
    have hlen_p := congrArg List.length h
    rw [gdCliquePattern_length, hlen] at hlen_p
    simp only [List.length_nil] at hlen_p
    omega
  have hdP : n + 1 ∉ gdCliquePattern n S := fun hmem ↦ by
    have := gdCliquePattern_le_n hmem; omega
  rw [gdConcatGroup_occurs_iff hP_ne hdP]
  constructor
  · rintro ⟨T, hT, hocc⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hT
    -- Check whether `S` is a `(k - 2)`-clique in `neighborSubgraph G v`? Even better:
    -- `lemma_gd_reduction` only needs `hclique` on `G_v` if we know all `w ∈ S` are neighbors of
    -- `v`.
    -- Wait: if `P_S` occurs in `T^{k-1}_{G_v}`, does that ALREADY imply all `w ∈ S` are neighbors
    -- of `v`?
    -- YES! Let's prove directly via `lemma_gd_reduction` when all `w ∈ S` are adjacent to `v`,
    -- and note that if some `w ∈ S` is NOT adjacent to `v`, then `w` has no incident edges in
    -- `G_v`!
    by_cases hvS : ∀ w ∈ S, G.Adj v w
    · have hcl_v : (neighborSubgraph G v).IsNClique (k - 1 - 1) S.toFinset := by
        rw [show k - 1 - 1 = k - 2 by omega]
        refine ⟨?_, hclique.card_eq⟩
        intro a ha b hb hab
        exact ⟨hvS a (List.mem_toFinset.mp ha), hvS b (List.mem_toFinset.mp hb),
          hclique.isClique ha hb hab⟩
      obtain ⟨u, hu_cl⟩ := (lemma_gd_reduction (by omega : 2 ≤ k - 1)
        (neighborSubgraph G v) S (by omega) hcl_v).mp hocc
      have hu_not_S : u ∉ S.toFinset := by
        intro hm
        have h1 := hu_cl.card_eq
        rw [Finset.insert_eq_of_mem hm, hclique.card_eq] at h1; omega
      have hS_ne : S.toFinset.Nonempty := by
        rw [← Finset.card_pos, hclique.card_eq]; omega
      obtain ⟨w₀, hw₀⟩ := hS_ne
      have hu_adj_w0 : (neighborSubgraph G v).Adj u w₀ :=
        hu_cl.isClique (Finset.mem_insert_self u _) (Finset.mem_insert_of_mem hw₀)
          (fun h ↦ hu_not_S (h ▸ hw₀))
      have hv_adj_u : G.Adj v u := hu_adj_w0.1
      have hcl_vS : G.IsNClique (k - 1) (insert v S.toFinset) := by
        rw [show k - 1 = (k - 2) + 1 by omega]
        exact hclique.insert fun w hw ↦ hvS w (List.mem_toFinset.mp hw)
      refine ⟨v, hv, u, ?_⟩
      rw [show k = (k - 1) + 1 by omega]
      apply hcl_vS.insert
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact hv_adj_u.symm
      · exact (hu_cl.isClique (Finset.mem_insert_self u _) (Finset.mem_insert_of_mem hwS)
          (fun h ↦ hu_not_S (h ▸ hwS))).2.2
    · exfalso
      -- If `∃ w ∈ S, ¬G.Adj v w`, then `P_S` cannot occur in `gdCliqueText (neighborSubgraph G v)
      -- (k-1)`
      -- because every `e(a, b) ∈ E(G_v)` has `G.Adj v b`, so `b ≠ w`!
      push Not at hvS
      obtain ⟨w, hwS, hnv⟩ := hvS
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hwS
      unfold gdCliqueText at hocc
      split_ifs at hocc with hvalid
      · obtain ⟨hn, hE⟩ := hvalid
        obtain ⟨W, hW, hinf⟩ := hocc
        have hseg : (gdCliqueTextCore (neighborSubgraph G v) (k - 1) hn hE).toEDString =
            (EDString.mk [(gdStartSeg n hn).toEDSegment]).append
              ((EDString.mk (List.replicate (k - 1 - 1)
                (gdEdgeSeg (neighborSubgraph G v) hE).toEDSegment)).append
                (EDString.mk [(gdEndSeg n hn).toEDSegment])) := by
          simp [gdCliqueTextCore, GDString.toEDString_mk, EDString.append_mk, List.map_replicate]
        rw [hseg, EDString.language_append, EDString.language_append, mem_stringProd_iff] at hW
        obtain ⟨s, hs, _, ⟨mid, hmid, t, ht, rfl⟩, rfl⟩ := hW
        simp only [EDString.language_mk_singleton, GDSegment.toEDSegment_strings, gdStartSeg,
          Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hs
        simp only [EDString.language_mk_singleton, GDSegment.toEDSegment_strings, gdEndSeg,
          Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at ht
        obtain ⟨uL, rfl⟩ := hs
        obtain ⟨uR, rfl⟩ := ht
        obtain ⟨es, hes_len, hes_adj, rfl⟩ :=
          (mem_language_replicate_edgeSeg (neighborSubgraph G v) hE (k - 1 - 1) mid).mp hmid
        have hW_eq : gdVertexStart n uL ++ ((es.flatMap fun p ↦ gdEdgeStr n p.1 p.2) ++
            gdVertexEnd n uR) = List.replicate (n - uL.val) 0 ++
              joinWith 0 (edgeChainBlocks n uL es uR) ++ List.replicate uR.val 0 := by
          rw [joinWith_edgeChainBlocks]; simp [gdVertexStart, gdVertexEnd, List.append_assoc]
        rw [hW_eq, ← joinWith_patBlocks n S] at hinf
        have hlen_bl : (patBlocks n S).length = (edgeChainBlocks n uL es uR).length := by
          rw [patBlocks_length, edgeChainBlocks_length, hlen, hes_len]; omega
        have h2_bl : 2 ≤ (patBlocks n S).length := by rw [patBlocks_length, hlen]; omega
        have hM_ne : cliqueM n ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        have hx0 : (patBlocks n S)[0]'(by omega) ≠ [] := by
          simpa using (patBlocks_getElem_even n S 0 (Nat.zero_le _)).symm ▸ hM_ne
        have hxlast : (patBlocks n S)[(patBlocks n S).length - 1]'(by omega) ≠ [] := by
          have hidx : (patBlocks n S).length - 1 = 2 * S.length := by rw [patBlocks_length]; omega
          have heq_last : (patBlocks n S)[(patBlocks n S).length - 1]'(by omega) = cliqueM n := by
            simpa [hidx] using patBlocks_getElem_even n S S.length (le_refl _)
          exact heq_last.symm ▸ hM_ne
        have hint := joinWith_infix_interior_eq hlen_bl h2_bl (patBlocks_zero_free n S)
          (edgeChainBlocks_zero_free n uL es uR) hx0 hxlast hinf
        have hbl := hint (2 * r + 1) (by omega) (by rw [patBlocks_length, hlen]; omega)
        rw [patBlocks_getElem_odd n S r hr,
          edgeChainBlocks_getElem_odd n uL es uR r (by omega)] at hbl
        simp only [List.cons.injEq, and_true] at hbl
        have hfin : (es[r]'(by omega)).2 = S[r]'hr := Fin.ext (by omega)
        have hadj := hes_adj (es[r]'(by omega)) (List.getElem_mem (by omega))
        exact hnv (hfin ▸ hadj.2.1)
      · obtain ⟨W, hW, pref, suff, heq⟩ := hocc
        simp only [gdDummyText, GDString.toEDString_mk, List.map_cons, List.map_nil,
          EDString.language_mk_singleton, GDSegment.toEDSegment_strings, Finset.coe_singleton,
          Set.mem_singleton_iff] at hW
        subst hW
        have hlen_eq := congrArg List.length heq
        simp only [List.length_append, gdCliquePattern_length, hlen, List.length_singleton]
          at hlen_eq
        omega
  · rintro ⟨v, hv, u, hcl⟩
    refine ⟨gdCliqueText (neighborSubgraph G v) (k - 1), List.mem_map_of_mem hv, ?_⟩
    have hv_not_S : v ∉ S.toFinset := by
      intro hm
      have h1 := hcl.card_eq
      rw [Finset.insert_eq_of_mem hm] at h1
      have h2 := Finset.card_insert_le u S.toFinset
      rw [hclique.card_eq] at h2; omega
    have hu_not_vS : u ∉ insert v S.toFinset := by
      intro hm
      have h1 := hcl.card_eq
      rw [Finset.insert_eq_of_mem hm, Finset.card_insert_of_notMem hv_not_S, hclique.card_eq] at h1
      omega
    have hvS : ∀ w ∈ S.toFinset, G.Adj v w := fun w hw ↦
      hcl.isClique (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
        (fun h ↦ hv_not_S (h ▸ hw))
    have hcl_v : (neighborSubgraph G v).IsNClique (k - 1 - 1) S.toFinset := by
      rw [show k - 1 - 1 = k - 2 by omega]
      exact ⟨fun a ha b hb hab ↦ ⟨hvS a ha, hvS b hb, hclique.isClique ha hb hab⟩, hclique.card_eq⟩
    rw [lemma_gd_reduction (by omega : 2 ≤ k - 1) (neighborSubgraph G v) S (by omega) hcl_v]
    refine ⟨u, ?_⟩
    rw [show k - 1 = (k - 1 - 1) + 1 by omega]
    apply hcl_v.insert
    intro w hw
    have huv : G.Adj v u := hcl.isClique (Finset.mem_insert_of_mem (Finset.mem_insert_self v _))
      (Finset.mem_insert_self u _) (fun h ↦ hu_not_vS (h ▸ Finset.mem_insert_self v _))
    have huw : G.Adj u w := hcl.isClique (Finset.mem_insert_self u _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
      (fun h ↦ hu_not_vS (h ▸ Finset.mem_insert_of_mem hw))
    exact ⟨huv, hvS w hw, huw⟩

end Papers.arxiv_2607_08566
