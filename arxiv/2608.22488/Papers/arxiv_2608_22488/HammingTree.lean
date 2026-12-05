module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Asaf Petruschka, Nir
   Petruschka, "Fast Metric Decompositions in High Dimension", arXiv:2608.22488,
   https://arxiv.org/abs/2608.22488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_22488.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Active-Coordinate Product-Metric Trees for Low-Dimensional Hamming Space

Structural foundation for Lemma 3.3 (`lem:det-NNS`, `main.tex:1250-1278`): coordinate-block
product metric, exact-match binary trie, double-exponential ball-splitting dichotomy, and
compressed-right-spine active-coordinate `ScaleTree` with exact query-soundness, node-count,
and depth bounds.

## Main definitions

- `blockSlice`, `blockDist`, `prodDist`: coordinate-block decomposition of `{0, 1}^D` into
  `r = ⌈D / b⌉` blocks of size `b` and the induced $\ell_\infty$ product metric $d_{\mathrm{prod}}$.
- `BitTrie`: exact-match binary trie of depth `D` for `q ∈ P` queries in `≤ D + 1` operations.
- `ScaleTree`, `buildScaleTree`: compressed-right-spine active-coordinate product-metric tree
  using per-block exact priority lookup tables of size `2^b` (Indyk 2002 / ANNRW 2017).

## Main results

- `prodDist_le_hammingDist`, `hammingDist_le_mul_prodDist`: exact distortion bounds
  $\frac{1}{r} d_{\mathcal{H}} \le d_{\mathrm{prod}} \le d_{\mathcal{H}}$ (`main.tex:1261-1262`).
- `exists_goodSplit_or_fullBall`: double-exponential ball-splitting dichotomy.
- `buildScaleTree_spec`: membership, approximation, peel-node, total-node, and depth invariants.
-/

public section

namespace Papers.arxiv_2608_22488

/-! ### Coordinate blocks and the product metric (`main.tex:1255-1262`) -/

/-- Extract the `j`-th coordinate block of length `b` from a binary string `x ∈ {0, 1}^D`,
padding out-of-range coordinates with `false`. -/
def blockSlice (D b j : ℕ) (x : HammingCube D) : Fin b → Bool :=
  fun t => if h : j * b + t.val < D then Hamming.ofHamming x ⟨j * b + t.val, h⟩ else false

/-- Hamming distance restricted to the `j`-th coordinate block of size `b`. -/
def blockDist (D b j : ℕ) (x y : HammingCube D) : ℕ :=
  hammingDist (blockSlice D b j x) (blockSlice D b j y)

/-- Product metric $d_{\mathrm{prod}}(x, y) = \max_{j < r} d_{\mathcal{H}}(x[I_j], y[I_j])$
(`main.tex:1256-1260`). -/
def prodDist (D b r : ℕ) (x y : HammingCube D) : ℕ :=
  Finset.univ.sup (fun j : Fin r => blockDist D b j.val x y)

theorem blockDist_self (D b j : ℕ) (x : HammingCube D) : blockDist D b j x x = 0 :=
  hammingDist_self _

theorem blockDist_comm (D b j : ℕ) (x y : HammingCube D) :
    blockDist D b j x y = blockDist D b j y x :=
  hammingDist_comm _ _

theorem blockDist_triangle (D b j : ℕ) (x y z : HammingCube D) :
    blockDist D b j x z ≤ blockDist D b j x y + blockDist D b j y z :=
  hammingDist_triangle _ _ _

theorem prodDist_self (D b r : ℕ) (x : HammingCube D) : prodDist D b r x x = 0 := by
  simp [prodDist, blockDist_self]

theorem prodDist_comm (D b r : ℕ) (x y : HammingCube D) :
    prodDist D b r x y = prodDist D b r y x := by
  simp only [prodDist]
  congr 1; ext j; exact blockDist_comm D b j.val x y

theorem blockDist_le_prodDist (D b r : ℕ) {j : ℕ} (hj : j < r) (x y : HammingCube D) :
    blockDist D b j x y ≤ prodDist D b r x y := by
  unfold prodDist
  exact Finset.le_sup (f := fun k : Fin r => blockDist D b k.val x y) (Finset.mem_univ ⟨j, hj⟩)

theorem prodDist_le_iff (D b r : ℕ) (x y : HammingCube D) (m : ℕ) :
    prodDist D b r x y ≤ m ↔ ∀ j : Fin r, blockDist D b j.val x y ≤ m := by
  simp [prodDist, Finset.sup_le_iff]

/-- Every coordinate-block Hamming distance is at most the full Hamming distance. -/
theorem blockDist_le_hammingDist (D b j : ℕ) (x y : HammingCube D) :
    blockDist D b j x y ≤ hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y) := by
  by_cases hD : D = 0
  · subst hD
    have : blockDist 0 b j x y = 0 := by
      simp [blockDist, blockSlice, hammingDist]
    omega
  · unfold blockDist hammingDist
    have hDpos : 0 < D := Nat.pos_of_ne_zero hD
    refine Finset.card_le_card_of_injOn
      (fun t : Fin b => if h : j * b + t.val < D then ⟨j * b + t.val, h⟩ else ⟨0, hDpos⟩)
      (fun t ht => ?_) (fun t₁ ht₁ t₂ ht₂ heq => ?_)
    · have hne : blockSlice D b j x t ≠ blockSlice D b j y t := (Finset.mem_filter.1 ht).2
      have hlt : j * b + t.val < D := by
        by_contra hge; simp [blockSlice, hge] at hne
      simp only [hlt, ↓reduceDIte]
      simp only [blockSlice, hlt, ↓reduceDIte] at hne
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
    · have hlt₁ : j * b + t₁.val < D := by
        have hne := (Finset.mem_filter.1 ht₁).2
        by_contra hge; simp [blockSlice, hge] at hne
      have hlt₂ : j * b + t₂.val < D := by
        have hne := (Finset.mem_filter.1 ht₂).2
        by_contra hge; simp [blockSlice, hge] at hne
      simp only [hlt₁, hlt₂, ↓reduceDIte] at heq
      have hval : j * b + t₁.val = j * b + t₂.val := congrArg Fin.val heq
      exact Fin.ext (by omega)

/-- The product metric never exceeds the full Hamming distance (`main.tex:1261`). -/
theorem prodDist_le_hammingDist (D b r : ℕ) (x y : HammingCube D) :
    prodDist D b r x y ≤ hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y) := by
  rw [prodDist_le_iff]
  intro j
  exact blockDist_le_hammingDist D b j.val x y

/-- Full Hamming distance is bounded by the sum of block Hamming distances when `D ≤ r * b`. -/
theorem hammingDist_le_sum_blockDist {D b r : ℕ} (hb : 0 < b) (hDrb : D ≤ r * b)
    (x y : HammingCube D) :
    hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y) ≤
      ∑ j : Fin r, blockDist D b j.val x y := by
  unfold hammingDist blockDist
  set T : Finset (Fin D) :=
    Finset.univ.filter (fun i => Hamming.ofHamming x i ≠ Hamming.ofHamming y i)
  have hsub : T ⊆ Finset.univ.biUnion (fun j : Fin r =>
      (Finset.univ.filter (fun t : Fin b =>
        blockSlice D b j.val x t ≠ blockSlice D b j.val y t)).attach.image
        (fun t => ⟨j.val * b + t.val.val, by
          have hne := (Finset.mem_filter.1 t.prop).2
          by_contra hge; simp [blockSlice, hge] at hne⟩)) := by
    intro i hi
    have hne : Hamming.ofHamming x i ≠ Hamming.ofHamming y i := (Finset.mem_filter.1 hi).2
    have hj : i.val / b < r := by
      have : i.val < r * b := lt_of_lt_of_le i.isLt hDrb
      exact (Nat.div_lt_iff_lt_mul hb).2 this
    have ht : i.val % b < b := Nat.mod_lt _ hb
    have hdiv : (i.val / b) * b + i.val % b = i.val := by
      rw [mul_comm]; exact Nat.div_add_mod i.val b
    refine Finset.mem_biUnion.2 ⟨⟨i.val / b, hj⟩, Finset.mem_univ _, ?_⟩
    have hmem : (⟨i.val % b, ht⟩ : Fin b) ∈ Finset.univ.filter (fun t : Fin b =>
        blockSlice D b (i.val / b) x t ≠ blockSlice D b (i.val / b) y t) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have hlt : (i.val / b) * b + i.val % b < D := by rw [hdiv]; exact i.isLt
      simp only [blockSlice, hlt, ↓reduceDIte]
      have hfin : (⟨(i.val / b) * b + i.val % b, hlt⟩ : Fin D) = i := Fin.ext hdiv
      rw [hfin]
      exact hne
    refine Finset.mem_image.2 ⟨⟨⟨i.val % b, ht⟩, hmem⟩, Finset.mem_attach _ _, ?_⟩
    exact Fin.ext hdiv
  calc T.card
      ≤ (Finset.univ.biUnion _).card := Finset.card_le_card hsub
    _ ≤ ∑ j : Fin r, _ := Finset.card_biUnion_le
    _ ≤ ∑ j : Fin r,
          (Finset.univ.filter (fun t : Fin b =>
            blockSlice D b j.val x t ≠ blockSlice D b j.val y t)).card := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        exact Finset.card_image_le.trans (by simp)

/-- Distortion bound $d_{\mathcal{H}}(x, y) \le r \cdot d_{\mathrm{prod}}(x, y)$
(`main.tex:1261-1262`). -/
theorem hammingDist_le_mul_prodDist {D b r : ℕ} (hb : 0 < b) (hDrb : D ≤ r * b)
    (x y : HammingCube D) :
    hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y) ≤ r * prodDist D b r x y := by
  calc hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y)
      ≤ ∑ j : Fin r, blockDist D b j.val x y := hammingDist_le_sum_blockDist hb hDrb x y
    _ ≤ ∑ _j : Fin r, prodDist D b r x y :=
        Finset.sum_le_sum (fun j _ => blockDist_le_prodDist D b r j.isLt x y)
    _ = r * prodDist D b r x y := by simp

/-! ### Exact-match binary trie of depth `D` -/

/-- Exact-match binary trie over bit-vectors of length `k`, supporting membership queries in
`≤ k + 1` bit comparisons with space `≤ 2 (k + 1) |S| + 1`. -/
inductive BitTrie : ℕ → Type
  | empty {k : ℕ} : BitTrie k
  | leaf : BitTrie 0
  | branch {k : ℕ} (left right : BitTrie k) : BitTrie (k + 1)

namespace BitTrie

/-- Number of nodes in a `BitTrie`. -/
def nodes : ∀ {k : ℕ}, BitTrie k → ℕ
  | _, .empty => 1
  | _, .leaf => 1
  | _, .branch l r => 1 + l.nodes + r.nodes

/-- Build an exact-match binary trie from a finite set of `k`-bit strings. -/
noncomputable def ofFinset : (k : ℕ) → Finset (Fin k → Bool) → BitTrie k
  | 0, S => if S.Nonempty then .leaf else .empty
  | k + 1, S => by
      classical
      if S.Nonempty then
        let S0 : Finset (Fin k → Bool) :=
          (S.filter (fun v => v 0 = false)).image Fin.tail
        let S1 : Finset (Fin k → Bool) :=
          (S.filter (fun v => v 0 = true)).image Fin.tail
        exact .branch (ofFinset k S0) (ofFinset k S1)
      else
        exact .empty

/-- Step-counted exact-membership query in a `BitTrie`. -/
def lookupTimed : ∀ {k : ℕ}, BitTrie k → (Fin k → Bool) → Timed Bool
  | _, .empty, _ => Timed.tick 1 false
  | _, .leaf, _ => Timed.tick 1 true
  | _, .branch l r, v =>
      Timed.bind (Timed.tick 1 ()) (fun _ =>
        if v 0 then r.lookupTimed (Fin.tail v) else l.lookupTimed (Fin.tail v))

theorem lookupTimed_steps_le : ∀ {k : ℕ} (t : BitTrie k) (v : Fin k → Bool),
    (t.lookupTimed v).steps ≤ k + 1
  | _, .empty, _ => by simp [lookupTimed]
  | _, .leaf, _ => by simp [lookupTimed]
  | k + 1, .branch l r, v => by
      simp only [lookupTimed, Timed.bind_steps, Timed.tick_steps]
      split_ifs
      · have h := lookupTimed_steps_le r (Fin.tail v); omega
      · have h := lookupTimed_steps_le l (Fin.tail v); omega

theorem lookupTimed_ofFinset_iff : ∀ (k : ℕ) (S : Finset (Fin k → Bool)) (v : Fin k → Bool),
    ((ofFinset k S).lookupTimed v).val = true ↔ v ∈ S
  | 0, S, v => by
      unfold ofFinset
      split_ifs with hne
      · simp only [lookupTimed, Timed.tick_val, true_iff]
        obtain ⟨w, hw⟩ := hne
        have : v = w := funext (fun i => Fin.elim0 i)
        rwa [this]
      · simp only [lookupTimed, Timed.tick_val, Bool.false_eq_true, false_iff]
        intro hv; exact hne ⟨v, hv⟩
  | k + 1, S, v => by
      classical
      unfold ofFinset
      split_ifs with hne
      · simp only [lookupTimed, Timed.bind_val]
        cases hv0 : v 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [lookupTimed_ofFinset_iff k _ (Fin.tail v), Finset.mem_image]
          constructor
          · rintro ⟨w, hw, htail⟩
            have hw' := Finset.mem_filter.1 hw
            have heq : v = w := by
              ext i
              refine Fin.cases ?_ (fun j => ?_) i
              · rw [hv0, hw'.2]
              · exact (congrFun htail j).symm
            exact heq ▸ hw'.1
          · intro hv
            exact ⟨v, Finset.mem_filter.2 ⟨hv, hv0⟩, rfl⟩
        · simp only [↓reduceIte]
          rw [lookupTimed_ofFinset_iff k _ (Fin.tail v), Finset.mem_image]
          constructor
          · rintro ⟨w, hw, htail⟩
            have hw' := Finset.mem_filter.1 hw
            have heq : v = w := by
              ext i
              refine Fin.cases ?_ (fun j => ?_) i
              · rw [hv0, hw'.2]
              · exact (congrFun htail j).symm
            exact heq ▸ hw'.1
          · intro hv
            exact ⟨v, Finset.mem_filter.2 ⟨hv, hv0⟩, rfl⟩
      · simp only [lookupTimed, Timed.tick_val, Bool.false_eq_true, false_iff]
        intro hv; exact hne ⟨v, hv⟩

theorem nodes_ofFinset_le : ∀ (k : ℕ) (S : Finset (Fin k → Bool)),
    (ofFinset k S).nodes ≤ 2 * (k + 1) * S.card + 1
  | 0, S => by
      unfold ofFinset
      split_ifs <;> simp [nodes]
  | k + 1, S => by
      classical
      unfold ofFinset
      split_ifs with hne
      · simp only [nodes]
        set S0 := (S.filter (fun v => v 0 = false)).image Fin.tail
        set S1 := (S.filter (fun v => v 0 = true)).image Fin.tail
        have h0 := nodes_ofFinset_le k S0
        have h1 := nodes_ofFinset_le k S1
        have hc0 : S0.card ≤ (S.filter (fun v => v 0 = false)).card := Finset.card_image_le
        have hc1 : S1.card ≤ (S.filter (fun v => v 0 = true)).card := Finset.card_image_le
        have hdisj : Disjoint (S.filter (fun v => v 0 = false))
            (S.filter (fun v => v 0 = true)) := by
          rw [Finset.disjoint_left]
          intro v hv0 hv1
          have a := (Finset.mem_filter.1 hv0).2
          have b := (Finset.mem_filter.1 hv1).2
          rw [a] at b; exact Bool.false_ne_true b
        have hunion : S.filter (fun v => v 0 = false) ∪ S.filter (fun v => v 0 = true) = S := by
          ext v
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hv; cases hv0 : v 0
            · exact Or.inl ⟨hv, rfl⟩
            · exact Or.inr ⟨hv, rfl⟩
        have hsum : (S.filter (fun v => v 0 = false)).card +
            (S.filter (fun v => v 0 = true)).card = S.card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hcard_pos : 1 ≤ S.card := Finset.Nonempty.card_pos hne
        have hS01 : S0.card + S1.card ≤ S.card := by omega
        calc 1 + (ofFinset k S0).nodes + (ofFinset k S1).nodes
            ≤ 1 + (2 * (k + 1) * S0.card + 1) + (2 * (k + 1) * S1.card + 1) := by omega
          _ = 2 * (k + 1) * (S0.card + S1.card) + 3 := by ring
          _ ≤ 2 * (k + 1) * S.card + 2 * S.card + 1 := by nlinarith
          _ = 2 * (k + 1 + 1) * S.card + 1 := by ring
      · simp [nodes]

end BitTrie

/-! ### Double-exponential ball-splitting dichotomy (`Indyk02` / `ANNRW17`) -/

/-- Radius budget $K(n, \delta) = \lceil \ln(\log_2 n) / \ln(1 + \delta) \rceil + 2$. -/
noncomputable def splitRadiusBudget (n : ℕ) (δ : ℝ) : ℕ :=
  Nat.ceil (Real.log (Real.logb 2 n) / Real.log (1 + δ)) + 2

/-- Upper bound on `splitRadiusBudget n δ` for `n ≥ 16` and `0 < δ ≤ 1`:
`(splitRadiusBudget n δ : ℝ) ≤ 2 * Real.log (Real.logb 2 n) / δ + 3`. -/
theorem splitRadiusBudget_le {n : ℕ} {δ : ℝ} (hn : 16 ≤ n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (splitRadiusBudget n δ : ℝ) ≤ 2 * Real.log (Real.logb 2 n) / δ + 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogN_ge4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hn_pos]
    norm_num; exact hn
  have hlog_nn : 0 ≤ Real.log (Real.logb 2 (n : ℝ)) := Real.log_nonneg (by linarith)
  have hlogδ : δ / 2 ≤ Real.log (1 + δ) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / (1 + δ))
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub] at h
    have h1 : 1 - 1 / (1 + δ) = δ / (1 + δ) := by
      field_simp [(by positivity : (1 : ℝ) + δ ≠ 0)]; ring
    have h2 : δ / 2 ≤ δ / (1 + δ) :=
      div_le_div_of_nonneg_left hδ0.le (by positivity) (by linarith)
    linarith
  have hlog_pos : 0 < Real.log (1 + δ) := lt_of_lt_of_le (by positivity) hlogδ
  have hquot : Real.log (Real.logb 2 (n : ℝ)) / Real.log (1 + δ) ≤
      2 * Real.log (Real.logb 2 (n : ℝ)) / δ := by
    calc Real.log (Real.logb 2 (n : ℝ)) / Real.log (1 + δ)
        ≤ Real.log (Real.logb 2 (n : ℝ)) / (δ / 2) :=
          div_le_div_of_nonneg_left hlog_nn (by positivity) hlogδ
      _ = 2 * Real.log (Real.logb 2 (n : ℝ)) / δ := by ring
  have hceil : (Nat.ceil (Real.log (Real.logb 2 (n : ℝ)) / Real.log (1 + δ)) : ℝ) ≤
      Real.log (Real.logb 2 (n : ℝ)) / Real.log (1 + δ) + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hlog_nn hlog_pos.le)).le
  unfold splitRadiusBudget
  push_cast
  linarith

/-- Ball of radius `(2 * s + 1) * R` around `p` in block coordinate `j` intersected with `S`. -/
def coordBall (D b j R : ℕ) (S : Finset (HammingCube D)) (p : HammingCube D) (s : ℕ) :
    Finset (HammingCube D) :=
  S.filter (fun x => blockDist D b j p x ≤ (2 * s + 1) * R)

theorem mem_coordBall {D b j R : ℕ} {S : Finset (HammingCube D)} {p x : HammingCube D} {s : ℕ} :
    x ∈ coordBall D b j R S p s ↔ x ∈ S ∧ blockDist D b j p x ≤ (2 * s + 1) * R := by
  simp [coordBall]

theorem coordBall_subset {D b j R : ℕ} {S : Finset (HammingCube D)} {p : HammingCube D} (s : ℕ) :
    coordBall D b j R S p s ⊆ S :=
  Finset.filter_subset _ _

theorem coordBall_mono {D b j R : ℕ} {S : Finset (HammingCube D)} {p : HammingCube D}
    {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    coordBall D b j R S p s₁ ⊆ coordBall D b j R S p s₂ := by
  intro x hx
  rw [mem_coordBall] at hx ⊢
  exact ⟨hx.1, hx.2.trans (Nat.mul_le_mul_right R (by omega))⟩

theorem self_mem_coordBall {D b j R : ℕ} {S : Finset (HammingCube D)} {p : HammingCube D}
    (hp : p ∈ S) (s : ℕ) : p ∈ coordBall D b j R S p s := by
  rw [mem_coordBall, blockDist_self]; exact ⟨hp, Nat.zero_le _⟩

/-- Elementary lower bound $\ln(1 + \delta) \ge \delta / 2$ for $\delta \in (0, 1]$. -/
theorem half_le_log_one_add {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    δ / 2 ≤ Real.log (1 + δ) := by
  have h1 : 0 < 1 - δ / 2 := by linarith
  have h2 : 1 - δ / 2 ≤ Real.exp (-(δ / 2)) := by
    have := Real.add_one_le_exp (-(δ / 2))
    linarith
  have h3 : Real.exp (δ / 2) ≤ 1 + δ := by
    have hmul : (1 - δ / 2) * Real.exp (δ / 2) ≤ 1 := by
      have hmul1 : (1 - δ / 2) * Real.exp (δ / 2) ≤
          Real.exp (-(δ / 2)) * Real.exp (δ / 2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul1
    have h4 : (1 : ℝ) ≤ (1 - δ / 2) * (1 + δ) := by nlinarith
    have h5 : (1 - δ / 2) * Real.exp (δ / 2) ≤ (1 - δ / 2) * (1 + δ) := hmul.trans h4
    exact le_of_mul_le_mul_left h5 h1
  have hlog := Real.log_le_log (Real.exp_pos (δ / 2)) h3
  rwa [Real.log_exp] at hlog

private theorem one_add_rpow_budget_gt_logb {n m : ℕ} {δ : ℝ}
    (hm2 : 2 ≤ m) (hmn : m ≤ n) (hδ0 : 0 < δ) :
    Real.logb 2 m < (1 + δ) ^ (splitRadiusBudget n δ) := by
  have hlog_pos : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have hlogb_ge : (1 : ℝ) ≤ Real.logb 2 m := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)]
    norm_num; exact_mod_cast hm2
  have hlogb_le : Real.logb 2 m ≤ Real.logb 2 n :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hmn)
  have hlogb_n_pos : 0 < Real.logb 2 n := lt_of_lt_of_le (by linarith) hlogb_le
  set K := splitRadiusBudget n δ
  have hceil : Real.log (Real.logb 2 n) / Real.log (1 + δ) < (K : ℝ) := by
    unfold K splitRadiusBudget
    push_cast
    have h := Nat.le_ceil (Real.log (Real.logb 2 n) / Real.log (1 + δ))
    linarith
  have hmul : Real.log (Real.logb 2 n) < (K : ℝ) * Real.log (1 + δ) := by
    have := (div_lt_iff₀ hlog_pos).1 hceil
    linarith
  have hexp : Real.logb 2 n < (1 + δ) ^ K := by
    have h1 := Real.exp_lt_exp.2 hmul
    rw [Real.exp_log hlogb_n_pos, ← Real.log_pow,
      Real.exp_log (pow_pos (by linarith : (0 : ℝ) < 1 + δ) K)] at h1
    exact h1
  exact lt_of_le_of_lt hlogb_le hexp

/-- Super-additive split predicate at radius step `s` on dataset `S`. -/
def IsGoodSplit (D b j R : ℕ) (δ : ℝ) (S : Finset (HammingCube D)) (p : HammingCube D)
    (s : ℕ) : Prop :=
  ((coordBall D b j R S p (s + 1)).card : ℝ) ^ (1 + δ) +
    ((S \ coordBall D b j R S p s).card : ℝ) ^ (1 + δ) ≤ (S.card : ℝ) ^ (1 + δ) ∧
  (coordBall D b j R S p (s + 1)).card < S.card

/-- Double-exponential ball-splitting dichotomy: for every point `p ∈ S` (`2 ≤ |S| ≤ n`), within
`2 * K(n, δ)` shells either a super-additive split exists or the `(4 K + 1) R`-ball covers all
of `S`. -/
theorem exists_goodSplit_or_fullBall {D b j R n : ℕ} {δ : ℝ}
    (_hn : 4 ≤ n) (hδ0 : 0 < δ) {S : Finset (HammingCube D)}
    (hS2 : 2 ≤ S.card) (hSn : S.card ≤ n) {p : HammingCube D} (hp : p ∈ S) :
    (∃ s < 2 * splitRadiusBudget n δ, IsGoodSplit D b j R δ S p s) ∨
      coordBall D b j R S p (2 * splitRadiusBudget n δ) = S := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hno, hne⟩ := hcon
  set K := splitRadiusBudget n δ
  set m : ℕ := S.card
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hS2
  let a : ℕ → ℝ := fun s => ((coordBall D b j R S p s).card : ℝ) / (m : ℝ)
  have ha_pos : ∀ s, 0 < a s := fun s => by
    have h1 : 1 ≤ (coordBall D b j R S p s).card :=
      Finset.card_pos.2 ⟨p, self_mem_coordBall hp s⟩
    exact div_pos (by exact_mod_cast h1) hm_pos
  have ha_le1 : ∀ s, a s ≤ 1 := fun s => by
    have h1 : (coordBall D b j R S p s).card ≤ m := Finset.card_le_card (coordBall_subset s)
    exact (div_le_one hm_pos).2 (by exact_mod_cast h1)
  have ha_strict : ∀ s < 2 * K,
      a (s + 1) ^ (1 + δ) + (1 - a s) ^ (1 + δ) > 1 := by
    intro s hs
    have hlt_m : (coordBall D b j R S p (s + 1)).card < m := by
      have hsub1 : coordBall D b j R S p (s + 1) ⊆ coordBall D b j R S p (2 * K) :=
        coordBall_mono (by omega)
      have hsub2 : coordBall D b j R S p (2 * K) ⊂ S :=
        Finset.ssubset_iff_subset_ne.2 ⟨coordBall_subset _, hne⟩
      exact (Finset.card_le_card hsub1).trans_lt (Finset.card_lt_card hsub2)
    have hfail : ¬ ((coordBall D b j R S p (s + 1)).card : ℝ) ^ (1 + δ) +
        ((S \ coordBall D b j R S p s).card : ℝ) ^ (1 + δ) ≤ (m : ℝ) ^ (1 + δ) := by
      intro hle; exact hno s hs ⟨hle, hlt_m⟩
    push Not at hfail
    have hsdiff : ((S \ coordBall D b j R S p s).card : ℝ) / (m : ℝ) = 1 - a s := by
      have hc : (S \ coordBall D b j R S p s).card =
          m - (coordBall D b j R S p s).card :=
        Finset.card_sdiff_of_subset (coordBall_subset s)
      have hle : (coordBall D b j R S p s).card ≤ m := Finset.card_le_card (coordBall_subset s)
      rw [hc, Nat.cast_sub hle, sub_div, div_self hm_pos.ne']
    have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos hm_pos _
    have hdiv : (((coordBall D b j R S p (s + 1)).card : ℝ) ^ (1 + δ) +
        ((S \ coordBall D b j R S p s).card : ℝ) ^ (1 + δ)) / (m : ℝ) ^ (1 + δ) > 1 :=
      (one_lt_div hpow_pos).2 hfail
    rw [add_div, ← Real.div_rpow (Nat.cast_nonneg _) hm_pos.le,
      ← Real.div_rpow (Nat.cast_nonneg _) hm_pos.le, hsdiff] at hdiv
    exact hdiv
  -- Phase 1: `a s ≥ (m : ℝ) ^ (-(1 + δ)⁻¹ ^ s)` for `s ≤ K`
  have hphase1 : ∀ s ≤ K, (m : ℝ) ^ (-((1 + δ)⁻¹ ^ s)) ≤ a s := by
    intro s hs
    induction s with
    | zero =>
      simp only [pow_zero, Real.rpow_neg_one]
      have h1 : (1 : ℝ) ≤ ((coordBall D b j R S p 0).card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 ⟨p, self_mem_coordBall hp 0⟩
      simpa [a, one_div] using div_le_div_of_nonneg_right h1 hm_pos.le
    | succ s ih =>
      have hsK : s ≤ K := by omega
      have hs2K : s < 2 * K := by omega
      have hst := ha_strict s hs2K
      have h1sub : (1 - a s) ^ (1 + δ) ≤ 1 - a s := by
        have hnn : 0 ≤ 1 - a s := sub_nonneg.2 (ha_le1 s)
        have hle1 : 1 - a s ≤ 1 := by linarith [ha_pos s]
        rcases eq_or_lt_of_le hnn with h0 | hpos
        · rw [← h0, Real.zero_rpow (by linarith)]
        · simpa using Real.rpow_le_rpow_of_exponent_ge hpos hle1 (by linarith : (1 : ℝ) ≤ 1 + δ)
      have ha_pow : a s ≤ a (s + 1) ^ (1 + δ) := by linarith
      have hstep : a s ^ (1 + δ)⁻¹ ≤ a (s + 1) := by
        have h1 := Real.rpow_le_rpow (ha_pos s).le ha_pow (by positivity : (0 : ℝ) ≤ (1 + δ)⁻¹)
        rw [← Real.rpow_mul (ha_pos (s + 1)).le, mul_inv_cancel₀ (by linarith), Real.rpow_one] at h1
        exact h1
      have hih := ih hsK
      have h2 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hm_pos _).le hih
        (by positivity : (0 : ℝ) ≤ (1 + δ)⁻¹)
      rw [← Real.rpow_mul hm_pos.le] at h2
      have hexp : -((1 + δ)⁻¹ ^ s) * (1 + δ)⁻¹ = -((1 + δ)⁻¹ ^ (s + 1)) := by
        rw [pow_succ]; ring
      rw [hexp] at h2
      exact h2.trans hstep
  have hpowK : Real.logb 2 m < (1 + δ) ^ K :=
    one_add_rpow_budget_gt_logb hS2 hSn hδ0
  have haK_gt : (1 : ℝ) / 2 < a K := by
    have hK := hphase1 K le_rfl
    have h1 : (1 : ℝ) / 2 < (m : ℝ) ^ (-((1 + δ)⁻¹ ^ K)) := by
      have hinv : ((1 + δ)⁻¹ ^ K) * Real.log m < Real.log 2 := by
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlt : Real.log m / Real.log 2 < (1 + δ) ^ K := by
          simpa [Real.logb] using hpowK
        have h2 : Real.log m < (1 + δ) ^ K * Real.log 2 := (div_lt_iff₀ hlog2).1 hlt
        rw [inv_pow]
        have hp : (0 : ℝ) < (1 + δ) ^ K := pow_pos (by linarith) K
        exact (inv_mul_lt_iff₀ hp).2 (by linarith)
      have h3 : -Real.log 2 < -((1 + δ)⁻¹ ^ K) * Real.log m := by linarith
      have h4 := Real.exp_lt_exp.2 h3
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h4
      rw [Real.rpow_def_of_pos hm_pos, mul_comm]
      simpa [one_div] using h4
    exact h1.trans_le hK
  -- Phase 2: `1 - a (K + t) < (1/2) ^ ((1 + δ) ^ t)` for `t ≤ K`
  have hphase2 : ∀ t ≤ K, 1 - a (K + t) < ((1 : ℝ) / 2) ^ ((1 + δ) ^ t) := by
    intro t ht
    induction t with
    | zero =>
      simp only [Nat.add_zero, pow_zero, Real.rpow_one]
      linarith
    | succ t ih =>
      have htK : t ≤ K := by omega
      have hs2K : K + t < 2 * K := by omega
      have hst := ha_strict (K + t) hs2K
      have ha_le : a (K + t + 1) ^ (1 + δ) ≤ a (K + t + 1) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (ha_pos _) (ha_le1 _)
          (by linarith : (1 : ℝ) ≤ 1 + δ)
      have hstep : 1 - a (K + t + 1) < (1 - a (K + t)) ^ (1 + δ) := by linarith
      have hnn : 0 ≤ 1 - a (K + t) := sub_nonneg.2 (ha_le1 _)
      have hih := ih htK
      have h2 : (1 - a (K + t)) ^ (1 + δ) < (((1 : ℝ) / 2) ^ ((1 + δ) ^ t)) ^ (1 + δ) :=
        Real.rpow_lt_rpow hnn hih (by linarith)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2), ← pow_succ] at h2
      exact hstep.trans h2
  have hfinal := hphase2 K le_rfl
  rw [show K + K = 2 * K by omega] at hfinal
  have hlt_inv_m : ((1 : ℝ) / 2) ^ ((1 + δ) ^ K) < (1 : ℝ) / (m : ℝ) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Real.log m < (1 + δ) ^ K * Real.log 2 := by
      have hlt : Real.log m / Real.log 2 < (1 + δ) ^ K := by
        simpa [Real.logb] using hpowK
      exact (div_lt_iff₀ hlog2).1 hlt
    have h2 : (1 + δ) ^ K * Real.log (1 / 2) < -Real.log m := by
      rw [one_div, Real.log_inv]; linarith
    have h3 := Real.exp_lt_exp.2 h2
    rw [Real.exp_neg, Real.exp_log hm_pos] at h3
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_comm]
    simpa [one_div] using h3
  have h1sub_lt : 1 - a (2 * K) < 1 / (m : ℝ) := hfinal.trans hlt_inv_m
  have hsdiff_eq : ((S \ coordBall D b j R S p (2 * K)).card : ℝ) / (m : ℝ) = 1 - a (2 * K) := by
    have hc := Finset.card_sdiff_of_subset (coordBall_subset (D := D) (b := b) (j := j) (R := R)
      (S := S) (p := p) (2 * K))
    have hle : (coordBall D b j R S p (2 * K)).card ≤ m := Finset.card_le_card (coordBall_subset _)
    rw [hc, Nat.cast_sub hle, sub_div, div_self hm_pos.ne']
  rw [← hsdiff_eq] at h1sub_lt
  have hcard_lt1 : ((S \ coordBall D b j R S p (2 * K)).card : ℝ) < 1 := by
    have := (div_lt_div_iff_of_pos_right hm_pos).1 h1sub_lt
    exact this
  have hcard0 : (S \ coordBall D b j R S p (2 * K)).card = 0 := by
    have hnat : (S \ coordBall D b j R S p (2 * K)).card < 1 := by exact_mod_cast hcard_lt1
    omega
  have hempty : S \ coordBall D b j R S p (2 * K) = ∅ := Finset.card_eq_zero.1 hcard0
  have hsup : S ⊆ coordBall D b j R S p (2 * K) := Finset.sdiff_eq_empty_iff_subset.1 hempty
  exact hne (Finset.Subset.antisymm (coordBall_subset _) hsup)

/-! ### Compressed-right-spine active-coordinate product-metric tree -/

/-- A fixed-scale active-coordinate product-metric tree for `HammingCube D` with block size `b`. -/
inductive ScaleTree (D b : ℕ) : Type
  | leaf (p : HammingCube D) : ScaleTree D b
  | peel (coord : ℕ) (ℓ : ℕ) (table : (Fin b → Bool) → Option (Fin ℓ))
      (children : Fin ℓ → ScaleTree D b) (rem : ScaleTree D b) : ScaleTree D b

namespace ScaleTree

/-- Number of peel nodes (each storing a `2^b`-entry priority lookup table). -/
def peelNodes {D b : ℕ} : ScaleTree D b → ℕ
  | .leaf _ => 0
  | .peel _ _ _ children rem => 1 + (∑ i, (children i).peelNodes) + rem.peelNodes

/-- Total number of nodes (peel nodes plus leaves). -/
def totalNodes {D b : ℕ} : ScaleTree D b → ℕ
  | .leaf _ => 1
  | .peel _ _ _ children rem => 1 + (∑ i, (children i).totalNodes) + rem.totalNodes

/-- Depth (maximum number of peel nodes on any root-to-leaf path). -/
def depth {D b : ℕ} : ScaleTree D b → ℕ
  | .leaf _ => 0
  | .peel _ _ _ children rem =>
      1 + max (Finset.univ.sup (fun i => (children i).depth)) rem.depth

/-- Step-counted deterministic query on a `ScaleTree`, charging `1` lookup step per node. -/
def query {D b : ℕ} : ScaleTree D b → HammingCube D → Timed (HammingCube D)
  | .leaf p, _ => Timed.tick 1 p
  | .peel j _ table children rem, q =>
      Timed.bind (Timed.tick 1 ()) (fun _ =>
        match table (blockSlice D b j q) with
        | some i => (children i).query q
        | none => rem.query q)

theorem query_steps_le {D b : ℕ} (T : ScaleTree D b) (q : HammingCube D) :
    (T.query q).steps ≤ T.depth + 1 := by
  induction T with
  | leaf p => simp [query, depth]
  | peel j ℓ table children rem ihc ihr =>
    simp only [query, Timed.bind_steps, Timed.tick_steps, depth]
    cases h : table (blockSlice D b j q) with
    | none =>
      dsimp only
      have hr := ihr
      have hmax : rem.depth ≤ max (Finset.univ.sup (fun i => (children i).depth)) rem.depth :=
        le_max_right _ _
      omega
    | some i =>
      dsimp only
      have hc := ihc i
      have hsup : (children i).depth ≤ Finset.univ.sup (fun k => (children k).depth) :=
        Finset.le_sup (f := fun k => (children k).depth) (Finset.mem_univ i)
      have hmax : (children i).depth ≤
          max (Finset.univ.sup (fun k => (children k).depth)) rem.depth :=
        hsup.trans (le_max_left _ _)
      omega

end ScaleTree

/-- One peeled chunk produced during the coordinate-`j` peel loop. -/
private structure PeelChunk (D : ℕ) where
  center : HammingCube D
  step : ℕ
  inner : Finset (HammingCube D)
  outer : Finset (HammingCube D)

/-- Output of the coordinate-`j` peel loop on a dataset `S`. -/
private structure PeelResult (D : ℕ) where
  chunks : List (PeelChunk D)
  rem : Finset (HammingCube D)
  fullBall : Bool
  fullCenter : HammingCube D

/-- Pick an arbitrary element from a nonempty finite set without exposing `Exists.choose` to
`implicit`-transparency rewriting. -/
private noncomputable def pickMem {α : Type*} (S : Finset α) (h : S.Nonempty) : α :=
  h.choose

private theorem pickMem_mem {α : Type*} (S : Finset α) (h : S.Nonempty) :
    pickMem S h ∈ S :=
  h.choose_spec

/-- Iteratively peel super-additive coordinate-`j` balls from `S_rem` until either `S_rem` is
covered by a single `(4 K + 1) R`-ball or `|S_rem| ≤ max 1 (m / q)`. -/
private noncomputable def peelLoop (D b j R n m q : ℕ) (δ : ℝ) (fallback : HammingCube D)
    (hn : 4 ≤ n) (hδ0 : 0 < δ) (S_rem : Finset (HammingCube D)) (hSn : S_rem.card ≤ n) :
    PeelResult D :=
  if hcond : 2 ≤ S_rem.card ∧ m < S_rem.card * q then
    let p : HammingCube D := pickMem S_rem (Finset.card_pos.1 (by omega : 0 < S_rem.card))
    let hp : p ∈ S_rem := pickMem_mem S_rem (Finset.card_pos.1 (by omega : 0 < S_rem.card))
    @dite _ (∃ s < 2 * splitRadiusBudget n δ, IsGoodSplit D b j R δ S_rem p s)
      (Classical.propDecidable _)
      (fun hex =>
        let s := hex.choose
        let C := coordBall D b j R S_rem p s
        let Dset := coordBall D b j R S_rem p (s + 1)
        let S_next := S_rem \ C
        have hC_pos : 0 < (coordBall D b j R S_rem p s).card :=
          Finset.card_pos.2 ⟨p, self_mem_coordBall hp s⟩
        have hlt : S_next.card < S_rem.card := by
          have hc := Finset.card_sdiff_of_subset (coordBall_subset (D := D) (b := b) (j := j)
            (R := R) (S := S_rem) (p := p) s)
          have hle : (coordBall D b j R S_rem p s).card ≤ S_rem.card :=
            Finset.card_le_card (coordBall_subset s)
          change (S_rem \ coordBall D b j R S_rem p s).card < S_rem.card
          omega
        have hnext_n : S_next.card ≤ n := le_trans (Nat.le_of_lt hlt) hSn
        let rest := peelLoop D b j R n m q δ fallback hn hδ0 S_next hnext_n
        ⟨⟨p, s, C, Dset⟩ :: rest.chunks, rest.rem, rest.fullBall, rest.fullCenter⟩)
      (fun _ => ⟨[], S_rem, true, p⟩)
  else
    ⟨[], S_rem, false, fallback⟩
termination_by S_rem.card

/-- Invariants guaranteed by `peelLoop`. -/
private structure PeelSpec (D b j R n m q : ℕ) (δ : ℝ) (S : Finset (HammingCube D))
    (res : PeelResult D) : Prop where
  chunks_step_lt : ∀ c ∈ res.chunks, c.step < 2 * splitRadiusBudget n δ
  chunks_inner_pos : ∀ c ∈ res.chunks, 0 < c.inner.card
  chunks_outer_pos : ∀ c ∈ res.chunks, 0 < c.outer.card
  chunks_inner_sub : ∀ c ∈ res.chunks, c.inner ⊆ S
  chunks_outer_sub : ∀ c ∈ res.chunks, c.outer ⊆ S
  chunks_outer_lt : ∀ c ∈ res.chunks, c.outer.card < S.card
  chunks_inner_ball : ∀ c ∈ res.chunks, ∀ x ∈ c.inner,
    blockDist D b j c.center x ≤ (2 * c.step + 1) * R
  chunks_outer_ball : ∀ c ∈ res.chunks, ∀ x ∈ c.outer,
    blockDist D b j c.center x ≤ (2 * c.step + 3) * R
  chunks_outer_of_rem : ∀ (i : Fin res.chunks.length) (x : HammingCube D),
    x ∈ S → (∀ i' : Fin res.chunks.length, i'.val < i.val → x ∉ res.chunks[i'].inner) →
    blockDist D b j res.chunks[i].center x ≤ (2 * res.chunks[i].step + 3) * R →
    x ∈ res.chunks[i].outer
  rem_sub : res.rem ⊆ S
  cover : ∀ x ∈ S, (∃ c ∈ res.chunks, x ∈ c.inner) ∨ x ∈ res.rem
  rem_mode :
    if res.fullBall then
      ∀ x ∈ res.rem, blockDist D b j res.fullCenter x ≤ (4 * splitRadiusBudget n δ + 1) * R
    else
      res.rem.card ≤ 1 ∨ res.rem.card * q ≤ m
  rem_lt_of_chunks : res.chunks ≠ [] → res.rem.card < S.card
  superadd :
    (∑ i : Fin res.chunks.length, (res.chunks[i].outer.card : ℝ) ^ (1 + δ)) +
      (res.rem.card : ℝ) ^ (1 + δ) ≤ (S.card : ℝ) ^ (1 + δ)
  chunks_ge2_of_rem_empty : res.chunks ≠ [] → res.rem = ∅ → 2 ≤ res.chunks.length

private theorem peelLoop_spec (D b j R n m q : ℕ) (δ : ℝ) (fallback : HammingCube D)
    (hn : 4 ≤ n) (hδ0 : 0 < δ) (S : Finset (HammingCube D)) (hSn : S.card ≤ n) :
    PeelSpec D b j R n m q δ S (peelLoop D b j R n m q δ fallback hn hδ0 S hSn) := by
  classical
  rw [peelLoop]
  by_cases hcond : 2 ≤ S.card ∧ m < S.card * q
  · rw [dite_eq_left_of_eq_true (eq_true hcond)]
    dsimp only
    set p : HammingCube D := pickMem S (Finset.card_pos.1 (by omega : 0 < S.card))
    have hp : p ∈ S := pickMem_mem S (Finset.card_pos.1 (by omega : 0 < S.card))
    by_cases hex : ∃ s < 2 * splitRadiusBudget n δ, IsGoodSplit D b j R δ S p s
    · rw [dite_eq_left_of_eq_true (eq_true hex)]
      set s := hex.choose
      have hs_lt : s < 2 * splitRadiusBudget n δ := hex.choose_spec.1
      have hgs : IsGoodSplit D b j R δ S p s := hex.choose_spec.2
      set C := coordBall D b j R S p s
      set Dset := coordBall D b j R S p (s + 1)
      set S_next := S \ C
      have hC_pos : 0 < C.card := Finset.card_pos.2 ⟨p, self_mem_coordBall hp s⟩
      have hD_pos : 0 < Dset.card := Finset.card_pos.2 ⟨p, self_mem_coordBall hp (s + 1)⟩
      have hlt : S_next.card < S.card := by
        have hc := Finset.card_sdiff_of_subset (coordBall_subset (D := D) (b := b) (j := j)
          (R := R) (S := S) (p := p) s)
        have hle : C.card ≤ S.card := Finset.card_le_card (coordBall_subset s)
        change S_next.card = S.card - C.card at hc
        omega
      have hnext_n : S_next.card ≤ n := le_trans (Nat.le_of_lt hlt) hSn
      set rest := peelLoop D b j R n m q δ fallback hn hδ0 S_next hnext_n
      have ih := peelLoop_spec D b j R n m q δ fallback hn hδ0 S_next hnext_n
      have hSnext_sub : S_next ⊆ S := Finset.sdiff_subset
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc'
        · exact hs_lt
        · exact ih.chunks_step_lt c hc'
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc'
        · exact hC_pos
        · exact ih.chunks_inner_pos c hc'
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc'
        · exact hD_pos
        · exact ih.chunks_outer_pos c hc'
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc'
        · exact coordBall_subset s
        · exact (ih.chunks_inner_sub c hc').trans hSnext_sub
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc'
        · exact coordBall_subset (s + 1)
        · exact (ih.chunks_outer_sub c hc').trans hSnext_sub
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc'
        · exact hgs.2
        · exact (ih.chunks_outer_lt c hc').trans hlt
      · intro c hc x hx
        rcases List.mem_cons.1 hc with rfl | hc'
        · exact (mem_coordBall.1 hx).2
        · exact ih.chunks_inner_ball c hc' x hx
      · intro c hc x hx
        rcases List.mem_cons.1 hc with rfl | hc'
        · have h := (mem_coordBall.1 hx).2
          simpa [show 2 * (s + 1) + 1 = 2 * s + 3 by omega] using h
        · exact ih.chunks_outer_ball c hc' x hx
      · dsimp only
        intro i x hx hnot hdist
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
        · simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero] at hdist ⊢
          rw [mem_coordBall]
          refine ⟨hx, ?_⟩
          simpa [show 2 * (s + 1) + 1 = 2 * s + 3 by omega] using hdist
        · simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ] at hdist ⊢
          have hx_notC : x ∉ C := by
            have h0 := hnot ⟨0, by simp⟩ (by simp)
            simpa [Fin.getElem_fin] using h0
          have hx_next : x ∈ S_next := Finset.mem_sdiff.2 ⟨hx, hx_notC⟩
          refine ih.chunks_outer_of_rem k x hx_next (fun k' hk' => ?_) hdist
          have h' := hnot k'.succ (by simpa using hk')
          simpa [Fin.getElem_fin] using h'
      · exact ih.rem_sub.trans hSnext_sub
      · intro x hx
        by_cases hxC : x ∈ C
        · exact Or.inl ⟨⟨p, s, C, Dset⟩, List.mem_cons_self, hxC⟩
        · have hx_next : x ∈ S_next := Finset.mem_sdiff.2 ⟨hx, hxC⟩
          rcases ih.cover x hx_next with ⟨c, hc, hxc⟩ | hxr
          · exact Or.inl ⟨c, List.mem_cons_of_mem _ hc, hxc⟩
          · exact Or.inr hxr
      · exact ih.rem_mode
      · intro _
        exact (Finset.card_le_card ih.rem_sub).trans_lt hlt
      · dsimp only
        change (∑ i : Fin (rest.chunks.length + 1),
            (({ center := p, step := s, inner := C, outer := Dset } ::
                rest.chunks)[i.val].outer.card : ℝ) ^ (1 + δ)) +
          (rest.rem.card : ℝ) ^ (1 + δ) ≤ (S.card : ℝ) ^ (1 + δ)
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
        have hih_sa := ih.superadd
        simp only [Fin.getElem_fin] at hih_sa
        have hgs_sa := hgs.1
        linarith
      · intro _ hrem_empty
        have hSnext_ne : S_next.Nonempty := by
          have hD_lt : Dset.card < S.card := hgs.2
          have hC_le_D : C.card ≤ Dset.card := Finset.card_le_card (coordBall_mono (Nat.le_succ s))
          have hc := Finset.card_sdiff_of_subset (coordBall_subset (D := D) (b := b) (j := j)
            (R := R) (S := S) (p := p) s)
          change S_next.card = S.card - C.card at hc
          exact Finset.card_pos.1 (by omega)
        obtain ⟨y, hy⟩ := hSnext_ne
        rcases ih.cover y hy with ⟨c, hc, _⟩ | hyr
        · have hpos : 1 ≤ rest.chunks.length := List.length_pos_of_mem hc
          simp only [List.length_cons]; omega
        · rw [hrem_empty] at hyr; exact absurd hyr (Finset.notMem_empty _)
    · rw [dite_eq_right_of_eq_false (eq_false hex)]
      have hfull : coordBall D b j R S p (2 * splitRadiusBudget n δ) = S := by
        rcases exists_goodSplit_or_fullBall hn hδ0 hcond.1 hSn hp with h | h
        · exact absurd h hex
        · exact h
      refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
        fun i => Fin.elim0 i, Finset.Subset.rfl, fun x hx => Or.inr hx, ?_,
        fun h => absurd rfl h, by simp, fun h => absurd rfl h⟩
      simp only [↓reduceIte]
      intro x hx
      rw [← hfull, mem_coordBall] at hx
      simpa [show 2 * (2 * splitRadiusBudget n δ) + 1 = 4 * splitRadiusBudget n δ + 1 by omega]
        using hx.2
  · rw [dite_eq_right_of_eq_false (eq_false hcond)]
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      fun i => Fin.elim0 i, Finset.Subset.rfl, fun x hx => Or.inr hx, ?_,
      fun h => absurd rfl h, by simp, fun h => absurd rfl h⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : 2 ≤ S.card
    · right; omega
    · left; omega
termination_by S.card

/-- Boolean indicator testing whether chunk `c` has an inner point within block distance `R` of
`u`. -/
private noncomputable def chunkHasClose (D b j R : ℕ) (u : Fin b → Bool) (c : PeelChunk D) : Bool :=
  decide (∃ y ∈ c.inner, hammingDist u (blockSlice D b j y) ≤ R)

/-- Exact per-block priority lookup table: returns the smallest chunk index `i` containing some
point `y ∈ C_i` within block Hamming distance `R` of `u`. -/
private noncomputable def buildPriorityTable (D b j R : ℕ) (chunks : List (PeelChunk D)) :
    (Fin b → Bool) → Option (Fin chunks.length) :=
  fun u =>
    if h : (Finset.univ.filter (fun i : Fin chunks.length =>
        chunkHasClose D b j R u chunks[i] = true)).Nonempty
    then some ((Finset.univ.filter (fun i : Fin chunks.length =>
        chunkHasClose D b j R u chunks[i] = true)).min' h)
    else none

private theorem buildPriorityTable_some {D b j R : ℕ} {chunks : List (PeelChunk D)}
    {u : Fin b → Bool} {i : Fin chunks.length}
    (h : buildPriorityTable D b j R chunks u = some i) :
    (∃ y ∈ chunks[i].inner, hammingDist u (blockSlice D b j y) ≤ R) ∧
      ∀ i' : Fin chunks.length, i'.val < i.val →
        ∀ y ∈ chunks[i'].inner, R < hammingDist u (blockSlice D b j y) := by
  classical
  unfold buildPriorityTable at h
  split_ifs at h with hne
  · injection h with hi
    subst hi
    have hmem_min := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    refine ⟨of_decide_eq_true hmem_min, ?_⟩
    intro i' hi' y hy
    by_contra hle
    push Not at hle
    have hmem : i' ∈ Finset.univ.filter (fun k : Fin chunks.length =>
        chunkHasClose D b j R u chunks[k] = true) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true ⟨y, hy, hle⟩⟩
    have hmin : ((Finset.univ.filter (fun k : Fin chunks.length =>
        chunkHasClose D b j R u chunks[k] = true)).min' hne).val ≤ i'.val :=
      Finset.min'_le _ i' hmem
    omega

private theorem buildPriorityTable_none {D b j R : ℕ} {chunks : List (PeelChunk D)}
    {u : Fin b → Bool} (h : buildPriorityTable D b j R chunks u = none)
    (i : Fin chunks.length) {y : HammingCube D} (hy : y ∈ chunks[i].inner) :
    R < hammingDist u (blockSlice D b j y) := by
  classical
  unfold buildPriorityTable at h
  split_ifs at h with hne
  · by_contra hle
    push Not at hle
    exact hne ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, decide_eq_true ⟨y, hy, hle⟩⟩⟩

/-- Recursive construction of the compressed-right-spine active-coordinate `ScaleTree` on subset
`S ⊆ P` starting from active coordinate index `idx`. -/
noncomputable def buildScaleTree (D b r R n q : ℕ) (δ : ℝ) (fallback : HammingCube D)
    (hn : 4 ≤ n) (hδ0 : 0 < δ) (S : Finset (HammingCube D)) (hSn : S.card ≤ n) (idx : ℕ) :
    ScaleTree D b :=
  if hbase : S.card ≤ 1 ∨ r ≤ idx then
    if hne : S.Nonempty then .leaf (pickMem S hne) else .leaf fallback
  else
    have hidx : idx < r := by omega
    have hS2 : 2 ≤ S.card := by omega
    let res := peelLoop D b idx R n S.card q δ fallback hn hδ0 S hSn
    have hspec := peelLoop_spec D b idx R n S.card q δ fallback hn hδ0 S hSn
    if hnil : res.chunks = [] then
      buildScaleTree D b r R n q δ fallback hn hδ0 S hSn (idx + 1)
    else
      let table := buildPriorityTable D b idx R res.chunks
      let children : Fin res.chunks.length → ScaleTree D b := fun i =>
        have hsub : res.chunks[i].outer.card ≤ n :=
          (Finset.card_le_card (hspec.chunks_outer_sub _ (List.getElem_mem _))).trans hSn
        buildScaleTree D b r R n q δ fallback hn hδ0 res.chunks[i].outer hsub (idx + 1)
      let remTree : ScaleTree D b :=
        if hrem : res.rem = ∅ then
          .leaf (pickMem S (Finset.card_pos.1 (by omega : 0 < S.card)))
        else if res.fullBall then
          have hsub : res.rem.card ≤ n := (Finset.card_le_card hspec.rem_sub).trans hSn
          buildScaleTree D b r R n q δ fallback hn hδ0 res.rem hsub (idx + 1)
        else
          have hsub : res.rem.card ≤ n := (Finset.card_le_card hspec.rem_sub).trans hSn
          have hlt : res.rem.card < S.card := hspec.rem_lt_of_chunks hnil
          buildScaleTree D b r R n q δ fallback hn hδ0 res.rem hsub idx
      .peel idx res.chunks.length table children remTree
termination_by (r - idx, S.card)

/-- Combined structural, query-soundness, node-count, and depth invariants of `buildScaleTree`. -/
structure TreeSpec (D b r R n q : ℕ) (δ : ℝ) (S : Finset (HammingCube D)) (idx : ℕ)
    (T : ScaleTree D b) : Prop where
  /-- Every query returns a point of `S`. -/
  query_mem : ∀ x, (T.query x).val ∈ S
  /-- Fixed-scale product-metric approximation soundness. -/
  query_approx :
    (∀ j < idx, ∀ x ∈ S, ∀ y ∈ S, blockDist D b j x y ≤ (8 * splitRadiusBudget n δ + 2) * R) →
    ∀ qPt : HammingCube D, ∀ x ∈ S, prodDist D b r qPt x ≤ R →
      prodDist D b r qPt (T.query qPt).val ≤ (8 * splitRadiusBudget n δ + 3) * R
  /-- Upper bound on the number of peel nodes. -/
  peelNodes_le :
    (T.peelNodes : ℝ) ≤ ((r - idx + 1 : ℕ) : ℝ) * ((S.card : ℝ) ^ (1 + δ) - 1)
  /-- Upper bound on the total number of nodes. -/
  totalNodes_le :
    (T.totalNodes : ℝ) ≤ ((2 * (r - idx) + 1 : ℕ) : ℝ) * (S.card : ℝ) ^ (1 + δ)
  /-- Upper bound on the tree depth. -/
  depth_le : T.depth ≤ (r - idx) + Nat.log q S.card + 1

/-- Non-recursive inductive step for `buildScaleTree_spec` on a peeled node, abstracted over
opaque `res`, `children`, and `remTree` so the kernel never unfolds `buildScaleTree` or
`peelLoop`. -/
private theorem buildScaleTree_step {D b r R n q idx : ℕ} {δ : ℝ}
    (hq : 2 ≤ q) (hδ0 : 0 < δ)
    {S : Finset (HammingCube D)} (hS2 : 2 ≤ S.card) (hidx : idx < r)
    (res : PeelResult D) (hspec : PeelSpec D b idx R n S.card q δ S res)
    (hnil : res.chunks ≠ [])
    (children : Fin res.chunks.length → ScaleTree D b)
    (hchild_spec : ∀ i : Fin res.chunks.length,
      TreeSpec D b r R n q δ res.chunks[i].outer (idx + 1) (children i))
    (remTree : ScaleTree D b)
    (hrem_empty : res.rem = ∅ → (∀ x, (remTree.query x).val ∈ S) ∧
      remTree.peelNodes = 0 ∧ remTree.totalNodes = 1 ∧ remTree.depth = 0)
    (hrem_full : res.rem ≠ ∅ → res.fullBall = true →
      TreeSpec D b r R n q δ res.rem (idx + 1) remTree)
    (hrem_stay : res.rem ≠ ∅ → res.fullBall = false →
      TreeSpec D b r R n q δ res.rem idx remTree ∧
      (res.rem.card ≤ 1 → remTree.depth = 0)) :
    TreeSpec D b r R n q δ S idx
      (.peel idx res.chunks.length (buildPriorityTable D b idx R res.chunks)
        children remTree) := by
  classical
  set K := splitRadiusBudget n δ
  set a : ℕ := r - idx
  have ha_pos : 1 ≤ a := by omega
  have hsub_a : r - (idx + 1) = a - 1 := by omega
  have hℓ_pos : 1 ≤ res.chunks.length := List.length_pos_of_ne_nil hnil
  have hrem_mem : ∀ x, (remTree.query x).val ∈ S := by
    intro x
    by_cases hrem : res.rem = ∅
    · exact (hrem_empty hrem).1 x
    · cases hfull : res.fullBall
      · exact hspec.rem_sub ((hrem_stay hrem hfull).1.query_mem x)
      · exact hspec.rem_sub ((hrem_full hrem hfull).query_mem x)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [ScaleTree.query, Timed.bind_val]
    cases h : buildPriorityTable D b idx R res.chunks (blockSlice D b idx x) with
    | some i =>
      exact hspec.chunks_outer_sub _ (List.getElem_mem _) ((hchild_spec i).query_mem x)
    | none =>
      exact hrem_mem x
  · intro hdiam qPt x hx hqx
    have hqx_j : blockDist D b idx qPt x ≤ R :=
      (blockDist_le_prodDist D b r hidx qPt x).trans hqx
    simp only [ScaleTree.query, Timed.bind_val]
    cases h : buildPriorityTable D b idx R res.chunks (blockSlice D b idx qPt) with
    | some i =>
      obtain ⟨⟨y, hy_in, hqy⟩, hmin⟩ := buildPriorityTable_some h
      have hcy : blockDist D b idx res.chunks[i].center y ≤ (2 * res.chunks[i].step + 1) * R :=
        hspec.chunks_inner_ball _ (List.getElem_mem _) y hy_in
      have hcx : blockDist D b idx res.chunks[i].center x ≤ (2 * res.chunks[i].step + 3) * R := by
        have h1 := blockDist_triangle D b idx res.chunks[i].center y qPt
        have h2 := blockDist_triangle D b idx res.chunks[i].center qPt x
        have hqy' : blockDist D b idx y qPt ≤ R := by rw [blockDist_comm]; exact hqy
        linarith
      have hnot_prev : ∀ i' : Fin res.chunks.length, i'.val < i.val →
          x ∉ res.chunks[i'].inner := by
        intro i' hi' hx'
        exact absurd hqx_j (not_le_of_gt (hmin i' hi' x hx'))
      have hx_out : x ∈ res.chunks[i].outer :=
        hspec.chunks_outer_of_rem i x hx hnot_prev hcx
      have hstep_lt : res.chunks[i].step < 2 * K :=
        hspec.chunks_step_lt _ (List.getElem_mem _)
      refine (hchild_spec i).query_approx (fun j hj u hu v hv => ?_) qPt x hx_out hqx
      by_cases hjeq : j = idx
      · subst hjeq
        have hu1 : blockDist D b j res.chunks[i].center u ≤ (2 * res.chunks[i].step + 3) * R :=
          hspec.chunks_outer_ball _ (List.getElem_mem _) u hu
        have hv1 : blockDist D b j res.chunks[i].center v ≤ (2 * res.chunks[i].step + 3) * R :=
          hspec.chunks_outer_ball _ (List.getElem_mem _) v hv
        have htri := blockDist_triangle D b j u res.chunks[i].center v
        rw [blockDist_comm D b j u res.chunks[i].center] at htri
        have hbound : 2 * res.chunks[i].step + 3 ≤ 4 * K + 1 := by omega
        have hmul : (2 * res.chunks[i].step + 3) * R ≤ (4 * K + 1) * R :=
          Nat.mul_le_mul_right R hbound
        change blockDist D b j u v ≤ (8 * K + 2) * R
        linarith
      · exact hdiam j (by omega) u (hspec.chunks_outer_sub _ (List.getElem_mem _) hu)
          v (hspec.chunks_outer_sub _ (List.getElem_mem _) hv)
    | none =>
      have hnot_any : ∀ c ∈ res.chunks, x ∉ c.inner := by
        intro c hc hxc
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        exact absurd hqx_j (not_le_of_gt (buildPriorityTable_none h ⟨i, hi⟩ hxc))
      have hx_rem : x ∈ res.rem := by
        rcases hspec.cover x hx with ⟨c, hc, hxc⟩ | hxr
        · exact absurd hxc (hnot_any c hc)
        · exact hxr
      have hrem_ne : res.rem ≠ ∅ := Finset.ne_empty_of_mem hx_rem
      cases hfull : res.fullBall
      · exact (hrem_stay hrem_ne hfull).1.query_approx (fun j hj u hu v hv =>
          hdiam j hj u (hspec.rem_sub hu) v (hspec.rem_sub hv)) qPt x hx_rem hqx
      · have hsp := hrem_full hrem_ne hfull
        have hball : ∀ z ∈ res.rem, blockDist D b idx res.fullCenter z ≤ (4 * K + 1) * R := by
          have hm := hspec.rem_mode
          rw [hfull, ite_eq_left_iff.2 (fun h => absurd rfl h)] at hm
          exact hm
        refine hsp.query_approx (fun j hj u hu v hv => ?_) qPt x hx_rem hqx
        by_cases hjeq : j = idx
        · subst hjeq
          have hu1 := hball u hu
          have hv1 := hball v hv
          have htri := blockDist_triangle D b j u res.fullCenter v
          rw [blockDist_comm D b j u res.fullCenter] at htri
          linarith
        · exact hdiam j (by omega) u (hspec.rem_sub hu) v (hspec.rem_sub hv)
  · -- `peelNodes_le`
    simp only [ScaleTree.peelNodes, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    have hsum_ch : ∑ i : Fin res.chunks.length, ((children i).peelNodes : ℝ) ≤
        (a : ℝ) * (∑ i : Fin res.chunks.length, (res.chunks[i].outer.card : ℝ) ^ (1 + δ)) -
          (a : ℝ) * (res.chunks.length : ℝ) := by
      have h1 : ∑ i : Fin res.chunks.length, ((children i).peelNodes : ℝ) ≤
          ∑ i : Fin res.chunks.length,
            (a : ℝ) * ((res.chunks[i].outer.card : ℝ) ^ (1 + δ) - 1) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hci := (hchild_spec i).peelNodes_le
        have hcast : ((r - (idx + 1) + 1 : ℕ) : ℝ) = (a : ℝ) := by
          exact_mod_cast (by omega : r - (idx + 1) + 1 = a)
        rwa [hcast] at hci
      calc _ ≤ ∑ i : Fin res.chunks.length,
            ((a : ℝ) * (res.chunks[i].outer.card : ℝ) ^ (1 + δ) - (a : ℝ)) := by
            simpa [mul_sub, mul_one] using h1
        _ = (a : ℝ) * (∑ i : Fin res.chunks.length, (res.chunks[i].outer.card : ℝ) ^ (1 + δ)) -
              (a : ℝ) * (res.chunks.length : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_comm (res.chunks.length : ℝ) (a : ℝ)]
    have hsa := hspec.superadd
    by_cases hrem : res.rem = ∅
    · have hrem0 : remTree.peelNodes = 0 := (hrem_empty hrem).2.1
      have hrem_card0 : (res.rem.card : ℝ) ^ (1 + δ) = 0 := by
        simp [hrem, Real.zero_rpow (by linarith : (1 : ℝ) + δ ≠ 0)]
      have hℓ2 : (2 : ℝ) ≤ (res.chunks.length : ℝ) := by
        exact_mod_cast hspec.chunks_ge2_of_rem_empty hnil hrem
      have hS_pow : (2 : ℝ) ≤ (S.card : ℝ) ^ (1 + δ) := by
        have h2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
        have h2p : (2 : ℝ) ^ (1 : ℝ) ≤ (S.card : ℝ) ^ (1 + δ) := by
          calc (2 : ℝ) ^ (1 : ℝ) ≤ (S.card : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow (by positivity) h2 (by positivity)
            _ ≤ (S.card : ℝ) ^ (1 + δ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        simpa using h2p
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
      rw [hrem0, Nat.cast_zero, add_zero]
      nlinarith
    · have hne_r : res.rem.Nonempty := Finset.nonempty_iff_ne_empty.2 hrem
      have hrem_le : (remTree.peelNodes : ℝ) ≤
          ((a : ℝ) + 1) * ((res.rem.card : ℝ) ^ (1 + δ) - 1) := by
        cases hfull : res.fullBall
        · simpa [a] using (hrem_stay hrem hfull).1.peelNodes_le
        · have hrc1 : (1 : ℝ) ≤ (res.rem.card : ℝ) ^ (1 + δ) :=
            Real.one_le_rpow (by exact_mod_cast Finset.Nonempty.card_pos hne_r) (by linarith)
          have hle : ((r - (idx + 1) + 1 : ℕ) : ℝ) ≤ (a : ℝ) + 1 := by
            have : r - (idx + 1) + 1 ≤ a + 1 := by omega
            exact_mod_cast this
          exact (hrem_full hrem hfull).peelNodes_le.trans
            (mul_le_mul_of_nonneg_right hle (sub_nonneg.2 hrc1))
      have hsum_nn : 0 ≤ ∑ i : Fin res.chunks.length, (res.chunks[i].outer.card : ℝ) ^ (1 + δ) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
      have hℓ1 : (1 : ℝ) ≤ (res.chunks.length : ℝ) := by exact_mod_cast hℓ_pos
      nlinarith
  · -- `totalNodes_le`
    simp only [ScaleTree.totalNodes, Nat.cast_add, Nat.cast_one, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_ofNat]
    have hsum_ch : ∑ i : Fin res.chunks.length, ((children i).totalNodes : ℝ) ≤
        (2 * (a : ℝ) + 1) * (∑ i : Fin res.chunks.length,
          (res.chunks[i].outer.card : ℝ) ^ (1 + δ)) - 2 * (res.chunks.length : ℝ) := by
      have h1 : ∑ i : Fin res.chunks.length, ((children i).totalNodes : ℝ) ≤
          ∑ i : Fin res.chunks.length,
            ((2 * (a : ℝ) + 1) * (res.chunks[i].outer.card : ℝ) ^ (1 + δ) - 2) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hci := (hchild_spec i).totalNodes_le
        have hcast : ((2 * (r - (idx + 1)) + 1 : ℕ) : ℝ) = (2 * (a : ℝ) + 1) - 2 := by
          have : 2 * (r - (idx + 1)) + 1 + 2 = 2 * a + 1 := by omega
          have h2 : ((2 * (r - (idx + 1)) + 1 : ℕ) : ℝ) + 2 = 2 * (a : ℝ) + 1 := by
            exact_mod_cast this
          linarith
        have hpow1 : (1 : ℝ) ≤ (res.chunks[i].outer.card : ℝ) ^ (1 + δ) :=
          Real.one_le_rpow (by exact_mod_cast hspec.chunks_outer_pos _ (List.getElem_mem _))
            (by linarith)
        rw [hcast] at hci
        nlinarith
      calc _ ≤ ∑ i : Fin res.chunks.length,
            ((2 * (a : ℝ) + 1) * (res.chunks[i].outer.card : ℝ) ^ (1 + δ) - 2) := h1
        _ = (2 * (a : ℝ) + 1) * (∑ i : Fin res.chunks.length,
              (res.chunks[i].outer.card : ℝ) ^ (1 + δ)) - 2 * (res.chunks.length : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_comm (res.chunks.length : ℝ) 2]
    have hsa := hspec.superadd
    by_cases hrem : res.rem = ∅
    · have hrem1 : remTree.totalNodes = 1 := (hrem_empty hrem).2.2.1
      have hrem_card0 : (res.rem.card : ℝ) ^ (1 + δ) = 0 := by
        simp [hrem, Real.zero_rpow (by linarith : (1 : ℝ) + δ ≠ 0)]
      have hℓ2 : (2 : ℝ) ≤ (res.chunks.length : ℝ) := by
        exact_mod_cast hspec.chunks_ge2_of_rem_empty hnil hrem
      rw [hrem1, Nat.cast_one]
      nlinarith
    · have hrem_le : (remTree.totalNodes : ℝ) ≤
          (2 * (a : ℝ) + 1) * (res.rem.card : ℝ) ^ (1 + δ) := by
        cases hfull : res.fullBall
        · simpa [a] using (hrem_stay hrem hfull).1.totalNodes_le
        · have hle : ((2 * (r - (idx + 1)) + 1 : ℕ) : ℝ) ≤ 2 * (a : ℝ) + 1 := by
            have : 2 * (r - (idx + 1)) + 1 ≤ 2 * a + 1 := by omega
            exact_mod_cast this
          exact (hrem_full hrem hfull).totalNodes_le.trans
            (mul_le_mul_of_nonneg_right hle (by positivity))
      have hℓ1 : (1 : ℝ) ≤ (res.chunks.length : ℝ) := by exact_mod_cast hℓ_pos
      nlinarith
  · -- `depth_le`
    simp only [ScaleTree.depth]
    have hch_d : Finset.univ.sup (fun i : Fin res.chunks.length => (children i).depth) ≤
        (a - 1) + Nat.log q S.card + 1 := by
      rw [Finset.sup_le_iff]
      intro i _
      have hdi := (hchild_spec i).depth_le
      have hlog : Nat.log q res.chunks[i].outer.card ≤ Nat.log q S.card :=
        Nat.log_mono_right (Finset.card_le_card (hspec.chunks_outer_sub _ (List.getElem_mem _)))
      omega
    have hrem_d : remTree.depth ≤ a + Nat.log q S.card := by
      by_cases hrem : res.rem = ∅
      · rw [(hrem_empty hrem).2.2.2]; omega
      · have hne_r : res.rem.Nonempty := Finset.nonempty_iff_ne_empty.2 hrem
        cases hfull : res.fullBall
        · have hm := hspec.rem_mode
          rw [hfull, ite_eq_right_iff.2 (fun h => by cases h)] at hm
          rcases hm with hle1 | hmul
          · rw [(hrem_stay hrem hfull).2 hle1]; omega
          · have hdr := (hrem_stay hrem hfull).1.depth_le
            have hrem_pos : 0 < res.rem.card := Finset.Nonempty.card_pos hne_r
            have hlog_step : Nat.log q res.rem.card + 1 ≤ Nat.log q S.card := by
              calc Nat.log q res.rem.card + 1
                  = Nat.log q (res.rem.card * q) :=
                    (Nat.log_mul_base (by omega : 1 < q) hrem_pos.ne').symm
                _ ≤ Nat.log q S.card := Nat.log_mono_right hmul
            omega
        · have hdr := (hrem_full hrem hfull).depth_le
          have hlog : Nat.log q res.rem.card ≤ Nat.log q S.card :=
            Nat.log_mono_right (Finset.card_le_card hspec.rem_sub)
          omega
    have hmax : max (Finset.univ.sup (fun i : Fin res.chunks.length => (children i).depth))
        remTree.depth ≤ a + Nat.log q S.card := max_le (by omega) hrem_d
    omega

/-- `buildScaleTree` satisfies all five `TreeSpec` invariants. -/
theorem buildScaleTree_spec (D b r R n q : ℕ) (δ : ℝ) (fallback : HammingCube D)
    (hn : 4 ≤ n) (hq : 2 ≤ q) (hδ0 : 0 < δ)
    (S : Finset (HammingCube D)) (hSne : S.Nonempty) (hSn : S.card ≤ n) (idx : ℕ) :
    TreeSpec D b r R n q δ S idx
      (buildScaleTree D b r R n q δ fallback hn hδ0 S hSn idx) := by
  classical
  set K := splitRadiusBudget n δ
  rw [buildScaleTree]
  by_cases hbase : S.card ≤ 1 ∨ r ≤ idx
  · rw [dite_eq_left_of_eq_true (eq_true hbase), dite_eq_left_of_eq_true (eq_true hSne)]
    have hp : pickMem S hSne ∈ S := pickMem_mem S hSne
    have hcard_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.Nonempty.card_pos hSne
    have hpow_ge1 : (1 : ℝ) ≤ (S.card : ℝ) ^ (1 + δ) := Real.one_le_rpow hcard_ge1 (by linarith)
    refine ⟨fun _ => hp, ?_, ?_, ?_, ?_⟩
    · intro hdiam qPt x hx hqx
      simp only [ScaleTree.query, Timed.tick_val]
      rcases hbase with hle1 | hidx
      · have heq : pickMem S hSne = x := by
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (le_antisymm hle1 (Finset.Nonempty.card_pos hSne))
          rw [Finset.mem_singleton.1 hp, Finset.mem_singleton.1 hx]
        rw [heq]
        exact hqx.trans (Nat.le_mul_of_pos_left R (by omega))
      · rw [prodDist_le_iff]
        intro j
        have hj : j.val < idx := lt_of_lt_of_le j.isLt hidx
        have h1 : blockDist D b j.val qPt x ≤ R :=
          (blockDist_le_prodDist D b r j.isLt qPt x).trans hqx
        have h2 : blockDist D b j.val x (pickMem S hSne) ≤ (8 * K + 2) * R :=
          hdiam j.val hj x hx (pickMem S hSne) hp
        have h3 := blockDist_triangle D b j.val qPt x (pickMem S hSne)
        linarith
    · simp only [ScaleTree.peelNodes, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 hpow_ge1)
    · simp only [ScaleTree.totalNodes, Nat.cast_one]
      have h1 : (1 : ℝ) ≤ ((2 * (r - idx) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      nlinarith
    · simp [ScaleTree.depth]
  · rw [dite_eq_right_of_eq_false (eq_false hbase)]
    dsimp only
    have hidx : idx < r := by omega
    have hS2 : 2 ≤ S.card := by omega
    set res := peelLoop D b idx R n S.card q δ fallback hn hδ0 S hSn
    have hspec := peelLoop_spec D b idx R n S.card q δ fallback hn hδ0 S hSn
    by_cases hnil : res.chunks = []
    · rw [dite_eq_left_of_eq_true (eq_true hnil)]
      have hrem_eq : res.rem = S := by
        refine Finset.Subset.antisymm hspec.rem_sub (fun x hx => ?_)
        rcases hspec.cover x hx with ⟨c, hc, _⟩ | hxr
        · rw [hnil] at hc; cases hc
        · exact hxr
      have hfull_true : res.fullBall = true := by
        by_contra hf
        have hfb : res.fullBall = false := Bool.eq_false_iff.2 hf
        have hm := hspec.rem_mode
        rw [hfb, ite_eq_right_iff.2 (fun h => by cases h), hrem_eq] at hm
        rcases hm with hle1 | hmul
        · omega
        · nlinarith
      have hball : ∀ x ∈ S, blockDist D b idx res.fullCenter x ≤ (4 * K + 1) * R := by
        have hm := hspec.rem_mode
        rw [hfull_true, ite_eq_left_iff.2 (fun h => absurd rfl h), hrem_eq] at hm
        exact hm
      have ih := buildScaleTree_spec D b r R n q δ fallback hn hq hδ0 S hSne hSn (idx + 1)
      have hcard_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.Nonempty.card_pos hSne
      have hpow_ge1 : (1 : ℝ) ≤ (S.card : ℝ) ^ (1 + δ) := Real.one_le_rpow hcard_ge1 (by linarith)
      refine ⟨ih.query_mem, ?_, ?_, ?_, ?_⟩
      · intro hdiam qPt x hx hqx
        refine ih.query_approx (fun j hj u hu v hv => ?_) qPt x hx hqx
        by_cases hjeq : j = idx
        · subst hjeq
          have h1 := hball u hu
          have h2 := hball v hv
          have h3 := blockDist_triangle D b j u res.fullCenter v
          rw [blockDist_comm D b j u res.fullCenter] at h3
          linarith
        · exact hdiam j (by omega) u hu v hv
      · have h1 : ((r - (idx + 1) + 1 : ℕ) : ℝ) ≤ ((r - idx + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : r - (idx + 1) + 1 ≤ r - idx + 1)
        exact ih.peelNodes_le.trans (mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hpow_ge1))
      · have h1 : ((2 * (r - (idx + 1)) + 1 : ℕ) : ℝ) ≤ ((2 * (r - idx) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * (r - (idx + 1)) + 1 ≤ 2 * (r - idx) + 1)
        exact ih.totalNodes_le.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
      · have hd := ih.depth_le
        omega
    · rw [dite_eq_right_of_eq_false (eq_false hnil)]
      have hch_n : ∀ i : Fin res.chunks.length, res.chunks[i].outer.card ≤ n := fun i =>
        (Finset.card_le_card (hspec.chunks_outer_sub _ (List.getElem_mem _))).trans hSn
      refine buildScaleTree_step hq hδ0 hS2 hidx res hspec hnil _ (fun i => ?_) _ ?_ ?_ ?_
      · have hne_i : res.chunks[i].outer.Nonempty :=
          Finset.card_pos.1 (hspec.chunks_outer_pos _ (List.getElem_mem _))
        exact buildScaleTree_spec D b r R n q δ fallback hn hq hδ0 res.chunks[i].outer hne_i
          (hch_n i) (idx + 1)
      · intro hrem
        rw [dite_eq_left_of_eq_true (eq_true hrem)]
        exact ⟨fun _ => pickMem_mem S (Finset.card_pos.1 (by omega : 0 < S.card)), rfl, rfl, rfl⟩
      · intro hrem hfull
        rw [dite_eq_right_of_eq_false (eq_false hrem), hfull,
          ite_eq_left_iff.2 (fun h => absurd rfl h)]
        exact buildScaleTree_spec D b r R n q δ fallback hn hq hδ0 res.rem
          (Finset.nonempty_iff_ne_empty.2 hrem)
          ((Finset.card_le_card hspec.rem_sub).trans hSn) (idx + 1)
      · intro hrem hfull
        rw [dite_eq_right_of_eq_false (eq_false hrem), hfull,
          ite_eq_right_iff.2 (fun h => by cases h)]
        have hne_r : res.rem.Nonempty := Finset.nonempty_iff_ne_empty.2 hrem
        have hlt_r : res.rem.card < S.card := hspec.rem_lt_of_chunks hnil
        refine ⟨buildScaleTree_spec D b r R n q δ fallback hn hq hδ0 res.rem hne_r
          ((Finset.card_le_card hspec.rem_sub).trans hSn) idx, fun hle1 => ?_⟩
        rw [buildScaleTree, dite_eq_left_of_eq_true (eq_true (Or.inl hle1)),
          dite_eq_left_of_eq_true (eq_true hne_r)]
        rfl
termination_by (r - idx, S.card)

end Papers.arxiv_2608_22488
