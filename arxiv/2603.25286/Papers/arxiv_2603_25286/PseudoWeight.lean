module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "Negative
   Avoiding Sequences", arXiv:2603.25286, https://arxiv.org/abs/2603.25286. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25286.LempelAndBound

/-!
# Pseudoweight and the Subgraph $U_k(n - 1)$

This module formalizes pseudoweights and the subdigraph $U_k(n - 1)$ of $B_k(n - 1)$ formed by
$n$-tuples of pseudoweight strictly less than $nk / 2$ (Mitchell and Wild, *Negative Avoiding
Sequences*, `arXiv:2603.25286`, Section 5.1, and Mitchell and Wild, *New orientable sequences*,
Acta Inform. 63 (2026), Theorem 5.5):

1. **Symbol and tuple pseudoweights (`symbolPseudoWeight`, `pseudoWeight`)**:
   $f(u) = u$ for $u \in \{1, \dots, k - 1\}$ and $f(0) = k / 2$ in $\mathbb{Q}$, satisfying
   $w^*(-\mathbf{u}) = nk - w^*(\mathbf{u})$ and $w^*(\mathbf{u}) \ge n$, together with the
   integer-doubled weight `twoTimesPseudoWeight` ($2 w^*(\mathbf{u}) \in \mathbb{N}$).
2. **Below-half pseudoweight edges $E_k(n)$ and Eulerian subgraph $U_k(n - 1)$**:
   `belowHalfPseudoWeightSet` ($E_k(n)$) and `belowHalfSubgraph` ($U_k(n - 1)$), proving
   **Lemma 5.2** (`isAntinegative_belowHalfSubgraph`), **Theorem 5.1**
   (`isEulerianSubgraph_belowHalfSubgraph`), and connectedness of $D^{-1}(U_k(n - 1))$
   (`connected_lempelPreimage_belowHalfSubgraph`).
3. **Example 5.1 (`\label{example:E33}`)**:
   verification that $E_3(3)$ has $10$ elements and $[1, 1, 1, 0, 0, 1, 0, 1, 1, 2]$ is a
   $\mathcal{NAS}_3(3)$ of period $10$ with edge-set $E_3(3)$.

## Main declarations

- `Papers.«arxiv-2603.25286».symbolPseudoWeight`, `Papers.«arxiv-2603.25286».pseudoWeight`,
  `Papers.«arxiv-2603.25286».twoTimesPseudoWeight`
- `Papers.«arxiv-2603.25286».belowHalfPseudoWeightSet`,
  `Papers.«arxiv-2603.25286».belowHalfSubgraph`
- `Papers.«arxiv-2603.25286».isAntinegative_belowHalfSubgraph`,
  `Papers.«arxiv-2603.25286».isEulerianSubgraph_belowHalfSubgraph`,
  `Papers.«arxiv-2603.25286».connected_lempelPreimage_belowHalfSubgraph`
- `Papers.«arxiv-2603.25286».isNAS_example_E33`

## Source correspondence

- `NAS_combined_260423_w_bbl.tex`:
  - Definition 5.1 (`\label{definition:pseudoweight}`): `symbolPseudoWeight`, `pseudoWeight`.
  - Definition 5.2: `belowHalfPseudoWeightSet` ($E_k(n)$).
  - Theorem 5.1 (`\label{theorem:pseudoweight}`): `isEulerianSubgraph_belowHalfSubgraph`.
  - Lemma 5.2 (`\label{lemma:Ukn_antinegative}`): `isAntinegative_belowHalfSubgraph`.
  - Example 5.1 (`\label{example:E33}`): `ncard_belowHalfPseudoWeightSet_three_three`,
    `isNAS_example_E33`, `edgeSetOf_example_E33`.
  - Section 7 (`\label{lemma:Wkn_properties even}`, citing Theorem 5.5 of `[18]`):
    `connected_lempelPreimage_belowHalfSubgraph`.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2603_25286

section PseudoWeight

/-- Symbol pseudoweight: for `u : ZMod k`, `symbolPseudoWeight u = k / 2` if `u = 0` and
`(u.val : ℚ)` otherwise. -/
def symbolPseudoWeight {k : ℕ} (u : ZMod k) : ℚ :=
  if u = 0 then (k : ℚ) / 2 else (u.val : ℚ)

/-- Definitional unfolding of `symbolPseudoWeight`. -/
lemma symbolPseudoWeight_def {k : ℕ} (u : ZMod k) :
    symbolPseudoWeight u = if u = 0 then (k : ℚ) / 2 else (u.val : ℚ) := rfl

@[simp]
theorem symbolPseudoWeight_zero (k : ℕ) :
    symbolPseudoWeight (0 : ZMod k) = (k : ℚ) / 2 := by
  simp [symbolPseudoWeight]

@[simp]
theorem symbolPseudoWeight_of_ne_zero {k : ℕ} {u : ZMod k} (hu : u ≠ 0) :
    symbolPseudoWeight u = (u.val : ℚ) := by
  simp [symbolPseudoWeight, hu]

/-- For `3 ≤ k`, `symbolPseudoWeight (1 : ZMod k) = 1`. -/
@[simp]
theorem symbolPseudoWeight_one {k : ℕ} (hk : 3 ≤ k) :
    symbolPseudoWeight (1 : ZMod k) = 1 := by
  have : NeZero k := ⟨by omega⟩
  have hval1 : (1 : ZMod k).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have h1 : (1 : ZMod k) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [hval1, ZMod.val_zero] at hv
    omega
  rw [symbolPseudoWeight_of_ne_zero h1, hval1]
  norm_num

/-- For `3 ≤ k`, every symbol `u : ZMod k` has pseudoweight at least `1`. -/
theorem one_le_symbolPseudoWeight {k : ℕ} (hk : 3 ≤ k) (u : ZMod k) :
    (1 : ℚ) ≤ symbolPseudoWeight u := by
  by_cases hu : u = 0
  · subst hu
    rw [symbolPseudoWeight_zero]
    have hkQ : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  · rw [symbolPseudoWeight_of_ne_zero hu]
    have : NeZero k := ⟨by omega⟩
    have hval_pos : 1 ≤ u.val :=
      Nat.pos_of_ne_zero fun hv ↦ hu ((ZMod.val_eq_zero u).mp hv)
    exact_mod_cast hval_pos

/-- Complementary symmetry `f(-u) + f(u) = k` in `ℚ` for `3 ≤ k`. -/
theorem symbolPseudoWeight_neg_add {k : ℕ} (hk : 3 ≤ k) (u : ZMod k) :
    symbolPseudoWeight (-u) + symbolPseudoWeight u = (k : ℚ) := by
  by_cases hu : u = 0
  · subst hu
    simp only [neg_zero, symbolPseudoWeight_zero]
    ring
  · have : NeZero k := ⟨by omega⟩
    have hneg : -u ≠ 0 := neg_ne_zero.mpr hu
    rw [symbolPseudoWeight_of_ne_zero hneg, symbolPseudoWeight_of_ne_zero hu]
    have hsum0 : (-u + u).val = 0 := by rw [neg_add_cancel, ZMod.val_zero]
    rw [ZMod.val_add] at hsum0
    have hlt1 : (-u).val < k := ZMod.val_lt (-u)
    have hlt2 : u.val < k := ZMod.val_lt u
    have hpos2 : 0 < u.val := Nat.pos_of_ne_zero fun hv ↦ hu ((ZMod.val_eq_zero u).mp hv)
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hsum0
    have hq2 : q < 2 := by
      by_contra hge
      have : k * 2 ≤ k * q := Nat.mul_le_mul_left k (by omega)
      omega
    have hq1 : q = 1 := by
      rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
      · rw [mul_zero] at hq
        omega
      · rfl
    subst hq1
    rw [mul_one] at hq
    have hcast : (((-u).val + u.val : ℕ) : ℚ) = (k : ℚ) := congrArg Nat.cast hq
    push_cast at hcast
    exact hcast

/-- Tuple pseudoweight `w*(u) = ∑ i, symbolPseudoWeight (u i)` computed in `ℚ`. -/
def pseudoWeight {k n : ℕ} (u : Fin n → ZMod k) : ℚ :=
  ∑ i : Fin n, symbolPseudoWeight (u i)

/-- Definitional unfolding of `pseudoWeight`. -/
lemma pseudoWeight_def {k n : ℕ} (u : Fin n → ZMod k) :
    pseudoWeight u = ∑ i : Fin n, symbolPseudoWeight (u i) := rfl

@[simp]
theorem pseudoWeight_zero (k n : ℕ) :
    pseudoWeight (0 : Fin n → ZMod k) = (n * k : ℚ) / 2 := by
  simp only [pseudoWeight, Pi.zero_apply, symbolPseudoWeight_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

@[simp]
theorem pseudoWeight_one {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    pseudoWeight (fun _ : Fin n ↦ (1 : ZMod k)) = (n : ℚ) := by
  simp [pseudoWeight, symbolPseudoWeight_one hk]

/-- For `3 ≤ k`, every `n`-tuple `u : Fin n → ZMod k` has pseudoweight at least `n`. -/
theorem le_pseudoWeight {k n : ℕ} (hk : 3 ≤ k) (u : Fin n → ZMod k) :
    (n : ℚ) ≤ pseudoWeight u := by
  calc
    (n : ℚ) = ∑ _i : Fin n, (1 : ℚ) := by simp
    _ ≤ ∑ i : Fin n, symbolPseudoWeight (u i) :=
      Finset.sum_le_sum fun i _ ↦ one_le_symbolPseudoWeight hk (u i)
    _ = pseudoWeight u := rfl

/-- Complementary pseudoweight identity `w*(-u) + w*(u) = n * k` for `3 ≤ k`. -/
theorem pseudoWeight_neg_add {k n : ℕ} (hk : 3 ≤ k) (u : Fin n → ZMod k) :
    pseudoWeight (-u) + pseudoWeight u = (n * k : ℚ) := by
  simp only [pseudoWeight, ← Finset.sum_add_distrib, Pi.neg_apply,
    symbolPseudoWeight_neg_add hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Explicit form `w*(-u) = n * k - w*(u)` for `3 ≤ k`. -/
theorem pseudoWeight_neg_eq {k n : ℕ} (hk : 3 ≤ k) (u : Fin n → ZMod k) :
    pseudoWeight (-u) = (n * k : ℚ) - pseudoWeight u :=
  eq_sub_of_add_eq (pseudoWeight_neg_add hk u)

@[simp]
theorem pseudoWeight_cons {k m : ℕ} (x : ZMod k) (v : Fin m → ZMod k) :
    pseudoWeight (Fin.cons x v) = symbolPseudoWeight x + pseudoWeight v := by
  simp [pseudoWeight, Fin.sum_univ_succ]

@[simp]
theorem pseudoWeight_snoc {k m : ℕ} (v : Fin m → ZMod k) (y : ZMod k) :
    pseudoWeight (Fin.snoc v y) = pseudoWeight v + symbolPseudoWeight y := by
  simp [pseudoWeight, Fin.sum_univ_castSucc]

/-- Integer-doubled symbol pseudoweight `2 * f(u) ∈ ℕ` (`k` if `u = 0`, `2 * u.val` otherwise). -/
def twoTimesSymbolPseudoWeight {k : ℕ} (u : ZMod k) : ℕ :=
  if u = 0 then k else 2 * u.val

theorem twoTimesSymbolPseudoWeight_cast {k : ℕ} (u : ZMod k) :
    (twoTimesSymbolPseudoWeight u : ℚ) = 2 * symbolPseudoWeight u := by
  by_cases hu : u = 0
  · subst hu
    simp only [twoTimesSymbolPseudoWeight, ↓reduceIte, symbolPseudoWeight_zero]
    ring
  · simp only [twoTimesSymbolPseudoWeight, symbolPseudoWeight_of_ne_zero hu, hu, ↓reduceIte,
      Nat.cast_mul, Nat.cast_ofNat]

/-- Integer-doubled tuple pseudoweight `2 * w*(u) ∈ ℕ`. -/
def twoTimesPseudoWeight {k n : ℕ} (u : Fin n → ZMod k) : ℕ :=
  ∑ i : Fin n, twoTimesSymbolPseudoWeight (u i)

theorem twoTimesPseudoWeight_cast {k n : ℕ} (u : Fin n → ZMod k) :
    (twoTimesPseudoWeight u : ℚ) = 2 * pseudoWeight u := by
  simp only [twoTimesPseudoWeight, pseudoWeight, Nat.cast_sum, twoTimesSymbolPseudoWeight_cast,
    ← Finset.mul_sum]

/-- Pure-`ℕ` characterization of `pseudoWeight u < (n * k : ℚ) / 2`. -/
theorem pseudoWeight_lt_half_iff {k n : ℕ} (u : Fin n → ZMod k) :
    pseudoWeight u < (n * k : ℚ) / 2 ↔ twoTimesPseudoWeight u < n * k := by
  have hcast : ((twoTimesPseudoWeight u : ℕ) : ℚ) < ((n * k : ℕ) : ℚ) ↔
      twoTimesPseudoWeight u < n * k := Nat.cast_lt
  rw [← hcast, twoTimesPseudoWeight_cast]
  push_cast
  constructor <;> intro h <;> linarith

/-- Pure-`ℕ` characterization of `pseudoWeight u = (n * k : ℚ) / 2`. -/
theorem pseudoWeight_eq_half_iff {k n : ℕ} (u : Fin n → ZMod k) :
    pseudoWeight u = (n * k : ℚ) / 2 ↔ twoTimesPseudoWeight u = n * k := by
  have hcast : ((twoTimesPseudoWeight u : ℕ) : ℚ) = ((n * k : ℕ) : ℚ) ↔
      twoTimesPseudoWeight u = n * k := Nat.cast_inj
  rw [← hcast, twoTimesPseudoWeight_cast]
  push_cast
  constructor <;> intro h <;> linarith

end PseudoWeight

section BelowHalfSubgraph

/-- The set `E_k(n)` of `k`-ary `n`-tuples with pseudoweight strictly less than `n * k / 2`. -/
def belowHalfPseudoWeightSet (k n : ℕ) : Set (Fin n → ZMod k) :=
  { u | pseudoWeight u < (n * k : ℚ) / 2 }

/-- Definitional unfolding of `belowHalfPseudoWeightSet`. -/
lemma belowHalfPseudoWeightSet_def (k n : ℕ) :
    belowHalfPseudoWeightSet k n = { u | pseudoWeight u < (n * k : ℚ) / 2 } := rfl

@[simp, grind =]
theorem mem_belowHalfPseudoWeightSet_iff {k n : ℕ} {u : Fin n → ZMod k} :
    u ∈ belowHalfPseudoWeightSet k n ↔ pseudoWeight u < (n * k : ℚ) / 2 := Iff.rfl

/-- If `u ∈ E_k(n)` then `-u ∉ E_k(n)` when `3 ≤ k`. -/
theorem neg_not_mem_belowHalfPseudoWeightSet {k n : ℕ} (hk : 3 ≤ k)
    {u : Fin n → ZMod k} (hu : u ∈ belowHalfPseudoWeightSet k n) :
    -u ∉ belowHalfPseudoWeightSet k n := by
  rw [mem_belowHalfPseudoWeightSet_iff] at hu ⊢
  rw [pseudoWeight_neg_eq hk u]
  linarith

/-- The all-ones tuple belongs to `E_k(n)` whenever `3 ≤ k` and `1 ≤ n`. -/
theorem allOnes_mem_belowHalfPseudoWeightSet {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    (fun _ : Fin n ↦ (1 : ZMod k)) ∈ belowHalfPseudoWeightSet k n := by
  rw [mem_belowHalfPseudoWeightSet_iff, pseudoWeight_one hk n]
  have hkQ : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hnQ : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  nlinarith

/-- Appending `1` to any `m`-tuple `v` of pseudoweight at most `m * k / 2` yields an element of
`E_k(m + 1)` whenever `3 ≤ k`. -/
theorem snoc_one_mem_belowHalfPseudoWeightSet_of_le {k m : ℕ} (hk : 3 ≤ k)
    {v : Fin m → ZMod k} (hv : pseudoWeight v ≤ (m * k : ℚ) / 2) :
    Fin.snoc v (1 : ZMod k) ∈ belowHalfPseudoWeightSet k (m + 1) := by
  rw [mem_belowHalfPseudoWeightSet_iff, pseudoWeight_snoc, symbolPseudoWeight_one hk]
  have hkQ : (3 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  push_cast
  linarith

/-- The subgraph `U_k(m)` of `B_k(m)` with edge set `E_k(m + 1)`. -/
def belowHalfSubgraph (k m : ℕ) : (deBruijnDigraphZMod k m).Subgraph :=
  subgraphOfEdges k m (belowHalfPseudoWeightSet k (m + 1))

/-- Definitional unfolding of `belowHalfSubgraph`. -/
lemma belowHalfSubgraph_def (k m : ℕ) :
    belowHalfSubgraph k m = subgraphOfEdges k m (belowHalfPseudoWeightSet k (m + 1)) := rfl

@[simp]
theorem edgeSetOf_belowHalfSubgraph {k m : ℕ} (hm : 1 ≤ m) :
    edgeSetOf (belowHalfSubgraph k m) = belowHalfPseudoWeightSet k (m + 1) :=
  edgeSetOf_subgraphOfEdges hm _

/-- For `3 ≤ k` and `1 ≤ m`, `U_k(m)` is an antinegative subgraph of `B_k(m)`. -/
theorem isAntinegative_belowHalfSubgraph {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) :
    IsAntinegative (belowHalfSubgraph k m) := by
  rw [isAntinegative_iff_edgeSetOf hm, edgeSetOf_belowHalfSubgraph hm]
  exact fun _ hu ↦ neg_not_mem_belowHalfPseudoWeightSet hk hu

private def shiftLeftAppend {k m : ℕ} (v : Fin m → ZMod k) (x : ZMod k) : Fin m → ZMod k :=
  fun i ↦ if hi : i.1 + 1 < m then v ⟨i.1 + 1, hi⟩ else x

private lemma edgeTgt_snoc_eq_shiftLeftAppend {k m : ℕ} (hm : 1 ≤ m)
    (v : Fin m → ZMod k) (x : ZMod k) :
    edgeTgt (Fin.snoc v x) = shiftLeftAppend v x := by
  ext ⟨j, hj⟩
  by_cases hlt : j + 1 < m
  · have hsucc : (⟨j, hj⟩ : Fin m).succ = (⟨j + 1, hlt⟩ : Fin m).castSucc := rfl
    simp only [edgeTgt_apply, hsucc, Fin.snoc_castSucc, shiftLeftAppend, hlt, ↓reduceDIte]
  · have hjm : j = m - 1 := by omega
    subst hjm
    have hsucc : (⟨m - 1, hj⟩ : Fin m).succ = Fin.last m := by
      ext; simp only [Fin.val_succ, Fin.val_last]; omega
    simp only [edgeTgt_apply, hsucc, Fin.snoc_last, shiftLeftAppend, hlt, ↓reduceDIte]

private lemma pseudoWeight_shiftLeftAppend_add {k m : ℕ} (hm : 1 ≤ m)
    (v : Fin m → ZMod k) (x : ZMod k) :
    pseudoWeight (shiftLeftAppend v x) + symbolPseudoWeight (v ⟨0, by omega⟩) =
      pseudoWeight v + symbolPseudoWeight x := by
  have h1 : pseudoWeight (Fin.snoc v x) = pseudoWeight v + symbolPseudoWeight x :=
    pseudoWeight_snoc v x
  have hcons : Fin.cons (v ⟨0, by omega⟩) (shiftLeftAppend v x) =
      Fin.snoc (α := fun _ ↦ ZMod k) v x := by
    ext i
    refine Fin.cases ?_ (fun r ↦ ?_) i
    · have h0 : (0 : Fin (m + 1)) = (⟨0, by omega⟩ : Fin m).castSucc := rfl
      rw [Fin.cons_zero, h0, Fin.snoc_castSucc]
    · rw [Fin.cons_succ]
      by_cases hlt : r.1 + 1 < m
      · have hcast : r.succ = (⟨r.1 + 1, hlt⟩ : Fin m).castSucc := rfl
        simp only [shiftLeftAppend, hlt, ↓reduceDIte, hcast, Fin.snoc_castSucc]
      · have hlast : r.succ = Fin.last m := by
          ext; simp only [Fin.val_succ, Fin.val_last]; omega
        simp only [shiftLeftAppend, hlt, ↓reduceDIte, hlast, Fin.snoc_last]
  have h2 := congrArg pseudoWeight hcons
  rw [pseudoWeight_cons, h1] at h2
  linarith

/-- Every vertex in `B_k(m)` (`1 ≤ m`) has equal in-degree and out-degree in `U_k(m)`. -/
theorem isBalanced_belowHalfSubgraph {k m : ℕ} [Fintype (ZMod k)] (hm : 1 ≤ m) :
    (belowHalfSubgraph k m).spanningCoe.IsBalanced := by
  classical
  intro v
  rw [Digraph.inDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  refine Finset.card_bij
    (fun u _ ↦ shiftLeftAppend v (u ⟨0, by omega⟩))
    (fun u hu ↦ ?_)
    (fun u₁ hu₁ u₂ hu₂ h ↦ ?_)
    (fun w hw ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj,
      belowHalfSubgraph_def, subgraphOfEdges_adj_iff hm] at hu ⊢
    obtain ⟨e, he, hu_src, hv_tgt⟩ := hu
    refine ⟨Fin.snoc v (u ⟨0, by omega⟩), ?_, Fin.init_snoc _ _,
      edgeTgt_snoc_eq_shiftLeftAppend hm v _⟩
    rw [mem_belowHalfPseudoWeightSet_iff, pseudoWeight_snoc, add_comm]
    have hdecomp : Fin.cons (u ⟨0, by omega⟩) v = e := by
      ext i
      refine Fin.cases ?_ (fun r ↦ ?_) i
      · rw [Fin.cons_zero]
        exact (congrFun hu_src ⟨0, by omega⟩).symm
      · rw [Fin.cons_succ]
        exact (congrFun hv_tgt r).symm
    have hpw := congrArg pseudoWeight hdecomp
    rw [pseudoWeight_cons] at hpw
    rw [hpw]
    exact he
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj,
      belowHalfSubgraph_def, subgraphOfEdges_adj_iff hm] at hu₁ hu₂
    obtain ⟨_, _, hu₁_src, hv₁_tgt⟩ := hu₁
    obtain ⟨_, _, hu₂_src, hv₂_tgt⟩ := hu₂
    ext ⟨j, hj⟩
    cases j with
    | zero =>
      have h0 := congrFun h ⟨m - 1, by omega⟩
      have hnot : ¬ (m - 1 + 1 < m) := by omega
      simpa only [shiftLeftAppend, hnot, ↓reduceDIte] using h0
    | succ r =>
      have h1 := congrFun hu₁_src ⟨r + 1, hj⟩
      have h2 := congrFun hu₂_src ⟨r + 1, hj⟩
      have hv1 := congrFun hv₁_tgt ⟨r, by omega⟩
      have hv2 := congrFun hv₂_tgt ⟨r, by omega⟩
      exact h1.symm.trans (hv1.trans (hv2.symm.trans h2))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj,
      belowHalfSubgraph_def, subgraphOfEdges_adj_iff hm] at hw
    obtain ⟨e, he, hv_src, hw_tgt⟩ := hw
    let x : ZMod k := w ⟨m - 1, by omega⟩
    let u : Fin m → ZMod k := fun i ↦ if hi : i.1 = 0 then x else v ⟨i.1 - 1, by omega⟩
    have hu0 : u ⟨0, by omega⟩ = x := by simp [u]
    have hu_eq : shiftLeftAppend v (u ⟨0, by omega⟩) = w := by
      rw [hu0]
      ext ⟨j, hj⟩
      by_cases hlt : j + 1 < m
      · simp only [shiftLeftAppend, hlt, ↓reduceDIte]
        have hstep := (deBruijnDigraphZMod_adj_iff hm).mp
          (hv_src ▸ hw_tgt ▸ deBruijnDigraphZMod_adj_edgeSrc_edgeTgt hm e) j hlt
        exact hstep.symm
      · have hjm : j = m - 1 := by omega
        subst hjm
        have hnot : ¬ (m - 1 + 1 < m) := by omega
        simp only [shiftLeftAppend, hnot, ↓reduceDIte, x]
    refine ⟨u, ?_, hu_eq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.spanningCoe_adj,
      belowHalfSubgraph_def, subgraphOfEdges_adj_iff hm]
    refine ⟨Fin.cons x v, ?_, ?_, Fin.tail_cons _ _⟩
    · rw [mem_belowHalfPseudoWeightSet_iff, pseudoWeight_cons, add_comm]
      have hdecomp : Fin.snoc (α := fun _ ↦ ZMod k) v x = e := by
        ext ⟨j, hj⟩
        by_cases hlt : j < m
        · have hcast : (⟨j, hj⟩ : Fin (m + 1)) = (⟨j, hlt⟩ : Fin m).castSucc := rfl
          rw [hcast, Fin.snoc_castSucc]
          exact (congrFun hv_src ⟨j, hlt⟩).symm
        · have hlast : (⟨j, hj⟩ : Fin (m + 1)) = Fin.last m := by
            ext; simp only [Fin.val_last]; omega
          rw [hlast, Fin.snoc_last]
          have hwt := (congrFun hw_tgt ⟨m - 1, by omega⟩).symm
          have hsucc_last : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m := by
            ext; simp only [Fin.val_succ, Fin.val_last]; omega
          simpa only [edgeTgt_apply, hsucc_last] using hwt
      have hpw := congrArg pseudoWeight hdecomp
      rw [pseudoWeight_snoc] at hpw
      rw [hpw]
      exact he
    · ext ⟨j, hj⟩
      cases j with
      | zero => simp [edgeSrc_apply, u]
      | succ r => rfl

private lemma reflTransGen_belowHalfSubgraph_allOnes_of_snoc_one_lt {k m : ℕ} (hk : 3 ≤ k)
    (hm : 1 ≤ m) {v : Fin m → ZMod k}
    (hv : pseudoWeight v + 1 < ((m + 1) * k : ℚ) / 2) :
    Relation.ReflTransGen (belowHalfSubgraph k m).Adj v (fun _ : Fin m ↦ (1 : ZMod k)) := by
  have hstep : ∀ (t : ℕ) (w : Fin m → ZMod k),
      pseudoWeight w + 1 < ((m + 1) * k : ℚ) / 2 →
      ∃ w' : Fin m → ZMod k,
        Relation.ReflTransGen (belowHalfSubgraph k m).Adj w w' ∧
        pseudoWeight w' + 1 < ((m + 1) * k : ℚ) / 2 ∧
        ∀ (i : ℕ) (hi : m - t ≤ i) (him : i < m), w' ⟨i, him⟩ = 1 := by
    intro t
    induction t with
    | zero =>
      intro w hw
      exact ⟨w, .refl, hw, fun i hi him ↦ by omega⟩
    | succ t ih =>
      intro w hw
      obtain ⟨w₁, hwalk₁, hw₁, htail₁⟩ := ih w hw
      let w₂ : Fin m → ZMod k := shiftLeftAppend w₁ (1 : ZMod k)
      have hadj : (belowHalfSubgraph k m).Adj w₁ w₂ := by
        rw [belowHalfSubgraph_def, subgraphOfEdges_adj_iff hm]
        refine ⟨Fin.snoc w₁ (1 : ZMod k), ?_, Fin.init_snoc _ _,
          edgeTgt_snoc_eq_shiftLeftAppend hm w₁ 1⟩
        rw [mem_belowHalfPseudoWeightSet_iff, pseudoWeight_snoc, symbolPseudoWeight_one hk]
        push_cast at hw₁ ⊢
        exact hw₁
      have hw₂_le : pseudoWeight w₂ ≤ pseudoWeight w₁ := by
        have hbal := pseudoWeight_shiftLeftAppend_add hm w₁ (1 : ZMod k)
        rw [symbolPseudoWeight_one hk] at hbal
        have h0 := one_le_symbolPseudoWeight hk (w₁ ⟨0, by omega⟩)
        linarith
      refine ⟨w₂, hwalk₁.tail hadj, by linarith, fun i hi him ↦ ?_⟩
      by_cases hlt : i + 1 < m
      · simp only [w₂, shiftLeftAppend, hlt, ↓reduceDIte]
        exact htail₁ (i + 1) (by omega) hlt
      · simp only [w₂, shiftLeftAppend, hlt, ↓reduceDIte]
  obtain ⟨w, hwalk, _, hones⟩ := hstep m v hv
  have hweq : w = fun _ : Fin m ↦ (1 : ZMod k) :=
    funext fun i ↦ hones i.1 (by omega) i.2
  exact hweq ▸ hwalk

/-- Every vertex `v : Fin m → ZMod k` with `pseudoWeight v ≤ m * k / 2` lies in `U_k(m).verts` and
has a directed walk in `U_k(m)` to the all-ones vertex `(1, ..., 1)` (`3 ≤ k`, `1 ≤ m`). -/
theorem reflTransGen_belowHalfSubgraph_allOnes_of_le {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    {v : Fin m → ZMod k} (hv : pseudoWeight v ≤ (m * k : ℚ) / 2) :
    v ∈ (belowHalfSubgraph k m).verts ∧
      Relation.ReflTransGen (belowHalfSubgraph k m).Adj v (fun _ : Fin m ↦ (1 : ZMod k)) := by
  have he : Fin.snoc v (1 : ZMod k) ∈ belowHalfPseudoWeightSet k (m + 1) :=
    snoc_one_mem_belowHalfPseudoWeightSet_of_le hk hv
  have hvert : v ∈ (belowHalfSubgraph k m).verts :=
    ⟨Fin.snoc v (1 : ZMod k), he, .inl (Fin.init_snoc _ _)⟩
  have hlt : pseudoWeight v + 1 < ((m + 1) * k : ℚ) / 2 := by
    rw [mem_belowHalfPseudoWeightSet_iff, pseudoWeight_snoc, symbolPseudoWeight_one hk] at he
    push_cast at he ⊢
    exact he
  exact ⟨hvert, reflTransGen_belowHalfSubgraph_allOnes_of_snoc_one_lt hk hm hlt⟩

/-- Every vertex in `U_k(m).verts` has a directed walk in `U_k(m)` to `(1, ..., 1)`
(`3 ≤ k`, `1 ≤ m`). -/
theorem reflTransGen_belowHalfSubgraph_allOnes {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    {v : Fin m → ZMod k} (hv : v ∈ (belowHalfSubgraph k m).verts) :
    Relation.ReflTransGen (belowHalfSubgraph k m).Adj v (fun _ : Fin m ↦ (1 : ZMod k)) := by
  obtain ⟨e, he, rfl | rfl⟩ := hv
  · have hlt : pseudoWeight (edgeSrc e) + 1 < ((m + 1) * k : ℚ) / 2 := by
      have hsnoc : Fin.snoc (edgeSrc e) (e (Fin.last m)) = e := Fin.snoc_init_self e
      have hpw := congrArg pseudoWeight hsnoc
      rw [pseudoWeight_snoc] at hpw
      have h1 := one_le_symbolPseudoWeight hk (e (Fin.last m))
      rw [mem_belowHalfPseudoWeightSet_iff] at he
      push_cast at he ⊢
      linarith
    exact reflTransGen_belowHalfSubgraph_allOnes_of_snoc_one_lt hk hm hlt
  · have hlt : pseudoWeight (edgeTgt e) + 1 < ((m + 1) * k : ℚ) / 2 := by
      have hcons : Fin.cons (e 0) (edgeTgt e) = e := by
        ext i
        exact Fin.cases rfl (fun _ ↦ rfl) i
      have hpw := congrArg pseudoWeight hcons
      rw [pseudoWeight_cons] at hpw
      have h1 := one_le_symbolPseudoWeight hk (e 0)
      rw [mem_belowHalfPseudoWeightSet_iff] at he
      push_cast at he ⊢
      linarith
    exact reflTransGen_belowHalfSubgraph_allOnes_of_snoc_one_lt hk hm hlt

/-- For `3 ≤ k` and `1 ≤ m`, `U_k(m)` is an Eulerian subgraph of `B_k(m)`. -/
theorem isEulerianSubgraph_belowHalfSubgraph {k m : ℕ} [Fintype (ZMod k)]
    (hk : 3 ≤ k) (hm : 1 ≤ m) :
    IsEulerianSubgraph (belowHalfSubgraph k m) := by
  refine ⟨isBalanced_belowHalfSubgraph hm, ?_⟩
  have h1_mem : (fun _ : Fin m ↦ (1 : ZMod k)) ∈ (belowHalfSubgraph k m).verts := by
    refine ⟨fun _ : Fin (m + 1) ↦ (1 : ZMod k),
      allOnes_mem_belowHalfPseudoWeightSet hk (by omega), .inl ?_⟩
    ext i
    rfl
  exact connected_coe_of_forall_reflTransGen (belowHalfSubgraph k m)
    ⟨_, h1_mem⟩ (fun _ : Fin m ↦ (1 : ZMod k))
    fun v hv ↦ reflTransGen_belowHalfSubgraph_allOnes hk hm hv

/-- For `3 ≤ k` and `1 ≤ m`, `D⁻¹(U_k(m))` is a connected subgraph of `B_k(m + 1)`. -/
theorem connected_lempelPreimage_belowHalfSubgraph {k m : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) :
    (lempelPreimage (belowHalfSubgraph k m)).coe.toSimpleGraphInclusive.Connected := by
  have : NeZero k := ⟨by omega⟩
  let ones : Fin m → ZMod k := fun _ ↦ 1
  let root : Fin (m + 1) → ZMod k := lempelLift 0 ones
  have hmap_root : lempelMap root = ones := lempelMap_lempelLift 0 ones
  have hones_mem : ones ∈ (belowHalfSubgraph k m).verts := by
    refine ⟨fun _ : Fin (m + 1) ↦ (1 : ZMod k),
      allOnes_mem_belowHalfPseudoWeightSet hk (by omega), .inl ?_⟩
    ext i
    rfl
  have hroot_mem : root ∈ (lempelPreimage (belowHalfSubgraph k m)).verts := by
    change lempelMap root ∈ (belowHalfSubgraph k m).verts
    rw [hmap_root]
    exact hones_mem
  have hstep_lift : ∀ c : ZMod k,
      (lempelPreimage (belowHalfSubgraph k m)).Adj
        (lempelLift c ones) (lempelLift (c + 1) ones) := by
    intro c
    have hadj_db : (deBruijnDigraphZMod k (m + 1)).Adj
        (lempelLift c ones) (lempelLift (c + 1) ones) := by
      rw [deBruijnDigraphZMod_adj_iff (by omega)]
      intro i hi
      have hsucc : (⟨i + 1, hi⟩ : Fin (m + 1)) = (⟨i, by omega⟩ : Fin m).succ := rfl
      have hcast : (⟨i, by omega⟩ : Fin (m + 1)) = (⟨i, by omega⟩ : Fin m).castSucc := rfl
      rw [hsucc, lempelLift_succ, hcast, lempelLift_def, lempelLift_def]
      dsimp only [ones]
      ring
    have hmap_c : lempelMap (lempelLift c ones) = ones := lempelMap_lempelLift c ones
    have hmap_c1 : lempelMap (lempelLift (c + 1) ones) = ones :=
      lempelMap_lempelLift (c + 1) ones
    have hadj_ones : (belowHalfSubgraph k m).Adj ones ones := by
      rw [belowHalfSubgraph_def, subgraphOfEdges_adj_iff hm]
      refine ⟨fun _ : Fin (m + 1) ↦ (1 : ZMod k),
        allOnes_mem_belowHalfPseudoWeightSet hk (by omega), ?_, ?_⟩
      · ext i; rfl
      · ext i; rfl
    refine ⟨hadj_db, ?_⟩
    rw [hmap_c, hmap_c1]
    exact hadj_ones
  have hreach_c : ∀ c : ZMod k,
      Relation.ReflTransGen (lempelPreimage (belowHalfSubgraph k m)).Adj
        root (lempelLift c ones) := by
    intro c
    have hnat : ∀ t : ℕ,
        Relation.ReflTransGen (lempelPreimage (belowHalfSubgraph k m)).Adj
          root (lempelLift (t : ZMod k) ones) := by
      intro t
      induction t with
      | zero =>
        simp only [Nat.cast_zero]
        exact .refl
      | succ t ih =>
        rw [Nat.cast_succ]
        exact ih.tail (hstep_lift (t : ZMod k))
    simpa [ZMod.natCast_zmod_val c] using hnat c.val
  let T := lempelPreimage (belowHalfSubgraph k m)
  have hlift : ∀ {x y : Fin (m + 1) → ZMod k} (hx : x ∈ T.verts) (hy : y ∈ T.verts),
      Relation.ReflTransGen T.Adj x y →
        T.coe.toSimpleGraphInclusive.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy hxy
    have hcoe : Relation.ReflTransGen T.coe.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      induction hxy with
      | refl => exact .refl
      | @tail a b hab hbc ih => exact (ih (T.head_vert hbc)).tail hbc
    exact Digraph.reflTransGen_imp_reachable hcoe
  have : Nonempty T.verts := ⟨⟨root, hroot_mem⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hreach_root : ∀ w : T.verts,
      T.coe.toSimpleGraphInclusive.Reachable w ⟨root, hroot_mem⟩ := by
    rintro ⟨w, hw⟩
    have hwalk_down : Relation.ReflTransGen (belowHalfSubgraph k m).Adj (lempelMap w) ones :=
      reflTransGen_belowHalfSubgraph_allOnes hk hm hw
    obtain ⟨y, hwy, hy_map⟩ := exists_lempelPreimage_reflTransGen_of_reflTransGen hm hwalk_down
    have hy_eq : y = lempelLift (y 0) ones := (lempelMap_eq_iff y ones).mp hy_map
    rw [hy_eq] at hwy
    have hy_mem : lempelLift (y 0) ones ∈ T.verts := by
      change lempelMap (lempelLift (y 0) ones) ∈ (belowHalfSubgraph k m).verts
      rw [lempelMap_lempelLift]
      exact hones_mem
    exact (hlift hw hy_mem hwy).trans (hlift hroot_mem hy_mem (hreach_c (y 0))).symm
  exact (hreach_root u).trans (hreach_root v).symm

end BelowHalfSubgraph

section ExampleE33

/-- `E_3(3)` contains `10` elements. -/
theorem ncard_belowHalfPseudoWeightSet_three_three :
    (belowHalfPseudoWeightSet 3 3).ncard = 10 := by
  have hfin_eq : belowHalfPseudoWeightSet 3 3 =
      ↑(Finset.univ.filter (fun u : Fin 3 → ZMod 3 ↦ twoTimesPseudoWeight u < 3 * 3)) := by
    ext u
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_belowHalfPseudoWeightSet_iff, pseudoWeight_lt_half_iff]
  rw [hfin_eq, Set.ncard_coe_finset]
  decide

/-- `[1, 1, 1, 0, 0, 1, 0, 1, 1, 2]` is a `3`-ary Negative Avoiding Sequence of span `3` and
period `10`. -/
theorem isNAS_example_E33 :
    IsNAS 3 3 10 (listCycleSeq [1, 1, 1, 0, 0, 1, 0, 1, 1, 2]) :=
  (isNAS_listCycleSeq_iff [1, 1, 1, 0, 0, 1, 0, 1, 1, 2] (by decide)).mpr ⟨by decide, by decide⟩

/-- The edges of `E_3([1, 1, 1, 0, 0, 1, 0, 1, 1, 2])` coincide with `E_3(3)`. -/
theorem edgeSetOf_example_E33 :
    edgeSetOf (edgeGraph 3 3 10 (listCycleSeq [1, 1, 1, 0, 0, 1, 0, 1, 1, 2])) =
      belowHalfPseudoWeightSet 3 3 := by
  ext e
  rw [edgeSetOf_edgeGraph (by decide), mem_belowHalfPseudoWeightSet_iff, pseudoWeight_lt_half_iff]
  revert e
  decide

end ExampleE33

end Papers.arxiv_2603_25286
