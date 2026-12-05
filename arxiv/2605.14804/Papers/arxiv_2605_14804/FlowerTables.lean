module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea C. Burgess, David A. Pike, Shahriyar
   Pourakbar-Saffar, "Uniquely 2-colourable 4-cycle decompositions", arXiv:2605.14804,
   https://arxiv.org/abs/2605.14804. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14804.Defs

import Mathlib.Tactic.FinCases

/-!
# Flower Form Base Cases: Table 1 (`K_9` and Cocktail Party Graphs `t = 1..4`)

This module formalizes the canonical `1`-factors and cocktail party graphs
`cocktailGraph t = ⊤ \ cocktailOneFactor t` and `cocktailSubGraph t = ⊤ \ innerOneFactor t` on
`Fin 8 ⊕ Fin (2 * t)` and `Fin (2 * t)`, Lemma `lem: flower form 1` (an anchored `4`-cycle
decomposition of `K_9` for any `9`-element vertex type partitioned as `4 + 4 + 1`), and the
base cases `t = 1, 2, 3, 4` of Table 1 (`tbl: flower form`) and Lemma `lem: flower form 2`,
including the `t = 4` key-cycle forcing property `row4_diff_forces_s`.

## Main declarations

* `cocktailPartner`, `cocktailOneFactor`, `innerPartner`, `innerOneFactor`, `cocktailGraph`,
  `cocktailSubGraph`, `cocktailSubHom`, `cocktailP1`, `cocktailP2`, `cocktailPsi`.
* `k9Decomp`, `k9Decomp_isHDecomposition`, `k9Decomp_isAnchored`,
  `exists_anchored_decomp_K9_fin`, `exists_anchored_decomp_K9`.
* Table 1 rows `t = 1, 2, 3, 4`: `row1SubDecomp`..`row4SubDecomp`,
  `row1DiffDecomp`..`row4DiffDecomp`, `row1Decomp`..`row4Decomp`, their `IsHDecomposition`,
  `IsWeakDecompColoring`, and `IsAnchored` theorems, and `row4_diff_forces_s`.

## Source correspondence

`U2C4CD_-_arXiv_submission.tex` (`arXiv:2605.14804`):
* Section 3 (lines 579–643): `lem: flower form 1` and Table 1 Row 1 (`K_9, K_1`).
* Section 3 (lines 587–637): Table 1 Rows 2–5 (`\overline{I_{t+4}}, \overline{I'_t}`, `t = 1..4`).
* Section 3 (lines 1235–1256): `lem: flower form 2` base cases (`t = 1, 2, 3, 4`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14804

open SimpleGraph

section BoolCycleEngine

/-- Map a `4`-tuple `(a, b, c, d)` to `Fin 4 → V`. -/
def quadToFun {V : Type*} (q : V × V × V × V) : Fin 4 → V
  | 0 => q.1
  | 1 => q.2.1
  | 2 => q.2.2.1
  | 3 => q.2.2.2

@[simp]
theorem quadToFun_zero {V : Type*} (q : V × V × V × V) : quadToFun q 0 = q.1 := by rfl

@[simp]
theorem quadToFun_one {V : Type*} (q : V × V × V × V) : quadToFun q 1 = q.2.1 := by rfl

@[simp]
theorem quadToFun_two {V : Type*} (q : V × V × V × V) : quadToFun q 2 = q.2.2.1 := by rfl

@[simp]
theorem quadToFun_three {V : Type*} (q : V × V × V × V) : quadToFun q 3 = q.2.2.2 := by rfl

/-- Boolean check that the four vertices of a `4`-tuple are pairwise distinct. -/
def quadDistinct {V : Type*} [DecidableEq V] (q : V × V × V × V) : Bool :=
  q.1 != q.2.1 && q.1 != q.2.2.1 && q.1 != q.2.2.2 &&
    q.2.1 != q.2.2.1 && q.2.1 != q.2.2.2 && q.2.2.1 != q.2.2.2

/-- Boolean check that the four edges of a `4`-cycle tuple satisfy `adj`. -/
def quadAdj {V : Type*} (adj : V → V → Bool) (q : V × V × V × V) : Bool :=
  adj q.1 q.2.1 && adj q.2.1 q.2.2.1 && adj q.2.2.1 q.2.2.2 && adj q.2.2.2 q.1

/-- Boolean check that `{u, v}` is an edge of the `4`-cycle `q`. -/
def quadHasEdge {V : Type*} [DecidableEq V] (q : V × V × V × V) (u v : V) : Bool :=
  (u == q.1 && v == q.2.1) || (u == q.2.1 && v == q.1) ||
    (u == q.2.1 && v == q.2.2.1) || (u == q.2.2.1 && v == q.2.1) ||
    (u == q.2.2.1 && v == q.2.2.2) || (u == q.2.2.2 && v == q.2.2.1) ||
    (u == q.2.2.2 && v == q.1) || (u == q.1 && v == q.2.2.2)

/-- Apply a vertex map to all four entries of a `4`-tuple. -/
def mapQuad {V W : Type*} (f : V → W) (q : V × V × V × V) : W × W × W × W :=
  (f q.1, f q.2.1, f q.2.2.1, f q.2.2.2)

@[simp]
theorem mapQuad_apply {V W : Type*} (f : V → W) (q : V × V × V × V) :
    mapQuad f q = (f q.1, f q.2.1, f q.2.2.1, f q.2.2.2) := by rfl

/-- Computable `Bool` verifier that `cs` is an edge-disjoint `4`-cycle decomposition of the
graph on `Fin n` represented by `adj`. -/
def checkCycleList (n : ℕ) (adj : Fin n → Fin n → Bool)
    (cs : List (Fin n × Fin n × Fin n × Fin n)) : Bool :=
  cs.all (fun q ↦ quadDistinct q && quadAdj adj q) &&
    (List.finRange n).all fun u ↦ (List.finRange n).all fun v ↦
      if adj u v then (cs.countP (fun q ↦ quadHasEdge q u v) == 1) else true

/-- Computable `Bool` verifier that `ψ` is not monochromatic on any `4`-tuple in `cs`. -/
def checkWeakColoringList {V α : Type*} [DecidableEq α]
    (cs : List (V × V × V × V)) (ψ : V → α) : Bool :=
  cs.all fun q ↦ (ψ q.1 != ψ q.2.1) || (ψ q.1 != ψ q.2.2.1) || (ψ q.1 != ψ q.2.2.2)

private lemma quadDistinct_map_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (q : V × V × V × V) :
    quadDistinct (mapQuad f q) = quadDistinct q := by
  apply Bool.eq_iff_iff.mpr
  simp [quadDistinct, mapQuad, hf.eq_iff]

private lemma quadHasEdge_map_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (q : V × V × V × V) (u v : V) :
    quadHasEdge (mapQuad f q) (f u) (f v) = quadHasEdge q u v := by
  apply Bool.eq_iff_iff.mpr
  simp [quadHasEdge, mapQuad, hf.eq_iff]

private lemma quadToFun_injective {V : Type*} [DecidableEq V] {q : V × V × V × V}
    (hd : quadDistinct q = true) : Function.Injective (quadToFun q) := by
  simp only [quadDistinct, Bool.and_eq_true, bne_iff_ne] at hd
  rcases hd with ⟨⟨⟨⟨⟨h12, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h14
    | exact absurd hij h23 | exact absurd hij h24 | exact absurd hij h34
    | exact absurd hij.symm h12 | exact absurd hij.symm h13 | exact absurd hij.symm h14
    | exact absurd hij.symm h23 | exact absurd hij.symm h24 | exact absurd hij.symm h34

/-- Construct a `Copy (cycleGraph 4) G` from a `4`-tuple of distinct adjacent vertices. -/
def quadCopy {V : Type*} (G : SimpleGraph V) (q : V × V × V × V)
    (hinj : Function.Injective (quadToFun q))
    (h12 : G.Adj q.1 q.2.1) (h23 : G.Adj q.2.1 q.2.2.1)
    (h34 : G.Adj q.2.2.1 q.2.2.2) (h41 : G.Adj q.2.2.2 q.1) :
    Copy (cycleGraph 4) G where
  toHom :=
    { toFun := quadToFun q
      map_rel' := by
        intro a b hab
        fin_cases a <;> fin_cases b <;>
          first
          | exact absurd hab (by decide)
          | exact h12 | exact h12.symm
          | exact h23 | exact h23.symm
          | exact h34 | exact h34.symm
          | exact h41 | exact h41.symm }
  injective' := hinj

@[simp]
theorem quadCopy_apply {V : Type*} (G : SimpleGraph V) (q : V × V × V × V)
    (hinj : Function.Injective (quadToFun q))
    (h12 : G.Adj q.1 q.2.1) (h23 : G.Adj q.2.1 q.2.2.1)
    (h34 : G.Adj q.2.2.1 q.2.2.2) (h41 : G.Adj q.2.2.2 q.1) (i : Fin 4) :
    quadCopy G q hinj h12 h23 h34 h41 i = quadToFun q i := by rfl

theorem mem_verts_quadCopy_toSubgraph {V : Type*} (G : SimpleGraph V) (q : V × V × V × V)
    (hinj : Function.Injective (quadToFun q))
    (h12 : G.Adj q.1 q.2.1) (h23 : G.Adj q.2.1 q.2.2.1)
    (h34 : G.Adj q.2.2.1 q.2.2.2) (h41 : G.Adj q.2.2.2 q.1) (v : V) :
    v ∈ (quadCopy G q hinj h12 h23 h34 h41).toSubgraph.verts ↔
      v = q.1 ∨ v = q.2.1 ∨ v = q.2.2.1 ∨ v = q.2.2.2 := by
  constructor
  · rintro ⟨i, _, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, trivial, by simp⟩
    · exact ⟨1, trivial, by simp⟩
    · exact ⟨2, trivial, by simp⟩
    · exact ⟨3, trivial, by simp⟩

private lemma map_copy_adj_iff_quadHasEdge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (c : Copy (cycleGraph 4) G) (q : V × V × V × V)
    (hc : ∀ k : Fin 4, c k = quadToFun q k) (u v : V) :
    ((cycleGraph 4).map c.toEmbedding).Adj u v ↔ quadHasEdge q u v = true := by
  rw [(cycleGraph 4).map_adj]
  have h0 : c.toEmbedding 0 = q.1 := hc 0
  have h1 : c.toEmbedding 1 = q.2.1 := hc 1
  have h2 : c.toEmbedding 2 = q.2.2.1 := hc 2
  have h3 : c.toEmbedding 3 = q.2.2.2 := hc 3
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    change quadHasEdge q (c a) (c b) = true
    rw [hc a, hc b]
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp [quadHasEdge]
  · intro h
    simp only [quadHasEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (((((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) |
      ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) <;>
      first
      | exact ⟨0, 1, by decide, h0, h1⟩ | exact ⟨1, 0, by decide, h1, h0⟩
      | exact ⟨1, 2, by decide, h1, h2⟩ | exact ⟨2, 1, by decide, h2, h1⟩
      | exact ⟨2, 3, by decide, h2, h3⟩ | exact ⟨3, 2, by decide, h3, h2⟩
      | exact ⟨3, 0, by decide, h3, h0⟩ | exact ⟨0, 3, by decide, h0, h3⟩

private lemma countP_ge_two_of_ne {α : Type*} (p : α → Bool) :
    ∀ (l : List α) {i j : Fin l.length}, i ≠ j → p l[i] = true → p l[j] = true →
      2 ≤ l.countP p
  | [], i, _ => i.elim0
  | _ :: _, ⟨0, _⟩, ⟨0, _⟩ => fun hne _ _ ↦ absurd rfl hne
  | a :: as, ⟨0, _⟩, ⟨j + 1, hj'⟩ => fun _ hi hj ↦ by
    have hj'' : j < as.length := Nat.lt_of_succ_lt_succ hj'
    have ha : p a = true := hi
    have h1 : 1 ≤ as.countP p := Nat.succ_le_of_lt
      (List.countP_pos_iff.mpr ⟨as[j], List.getElem_mem hj'', hj⟩)
    rw [List.countP_cons, ha]; simp only [↓reduceIte]; omega
  | a :: as, ⟨i + 1, hi'⟩, ⟨0, _⟩ => fun _ hi hj ↦ by
    have hi'' : i < as.length := Nat.lt_of_succ_lt_succ hi'
    have ha : p a = true := hj
    have h1 : 1 ≤ as.countP p := Nat.succ_le_of_lt
      (List.countP_pos_iff.mpr ⟨as[i], List.getElem_mem hi'', hi⟩)
    rw [List.countP_cons, ha]; simp only [↓reduceIte]; omega
  | _ :: as, ⟨i + 1, hi'⟩, ⟨j + 1, hj'⟩ => fun hne hi hj ↦ by
    have hne' : (⟨i, Nat.lt_of_succ_lt_succ hi'⟩ : Fin as.length) ≠
        ⟨j, Nat.lt_of_succ_lt_succ hj'⟩ := fun h ↦
      hne (Fin.ext (congrArg (· + 1) (congrArg Fin.val h)))
    have h2 := countP_ge_two_of_ne p as hne' hi hj
    rw [List.countP_cons]; split_ifs <;> omega

private lemma checkCycleList_item_ok {V : Type*} {n : ℕ} (e : V ≃ Fin n)
    (adj : Fin n → Fin n → Bool) (cs : List (Fin n × Fin n × Fin n × Fin n))
    (hcheck : checkCycleList n adj cs = true) (i : Fin cs.length) :
    Function.Injective (quadToFun (mapQuad e.symm cs[i])) ∧ quadAdj adj cs[i] = true := by
  classical
  have hmem : cs[i] ∈ cs := List.getElem_mem i.isLt
  have hall : cs.all (fun r ↦ quadDistinct r && quadAdj adj r) = true :=
    (Bool.and_eq_true _ _ ▸ hcheck).1
  have hq : quadDistinct cs[i] = true ∧ quadAdj adj cs[i] = true := by
    simpa [Bool.and_eq_true] using List.all_eq_true.mp hall cs[i] hmem
  refine ⟨quadToFun_injective ?_, hq.2⟩
  rw [quadDistinct_map_iff e.symm e.symm.injective]
  exact hq.1

/-- Construct a verified `Copy (cycleGraph 4) G` family from a `checkCycleList`-certified list
via an equivalence `e : V ≃ Fin n`. -/
def copiesOfCheckCycleList {V : Type*} {n : ℕ} (e : V ≃ Fin n) (G : SimpleGraph V)
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v : V, G.Adj u v ↔ adj (e u) (e v) = true)
    (cs : List (Fin n × Fin n × Fin n × Fin n))
    (hcheck : checkCycleList n adj cs = true) (i : Fin cs.length) : Copy (cycleGraph 4) G :=
  let hok := checkCycleList_item_ok e adj cs hcheck i
  let ha : adj cs[i].1 cs[i].2.1 = true ∧ adj cs[i].2.1 cs[i].2.2.1 = true ∧
      adj cs[i].2.2.1 cs[i].2.2.2 = true ∧ adj cs[i].2.2.2 cs[i].1 = true := by
    have h := hok.2
    simp only [quadAdj, Bool.and_eq_true] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  quadCopy G (mapQuad e.symm cs[i]) hok.1
    ((hadj _ _).mpr (by simpa using ha.1))
    ((hadj _ _).mpr (by simpa using ha.2.1))
    ((hadj _ _).mpr (by simpa using ha.2.2.1))
    ((hadj _ _).mpr (by simpa using ha.2.2.2))

theorem copiesOfCheckCycleList_apply {V : Type*} {n : ℕ} (e : V ≃ Fin n) (G : SimpleGraph V)
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v : V, G.Adj u v ↔ adj (e u) (e v) = true)
    (cs : List (Fin n × Fin n × Fin n × Fin n))
    (hcheck : checkCycleList n adj cs = true) (i : Fin cs.length) (k : Fin 4) :
    copiesOfCheckCycleList e G adj hadj cs hcheck i k =
      quadToFun (mapQuad e.symm cs[i]) k := by rfl

theorem isHDecomposition_of_checkCycleList {V : Type*} {n : ℕ} (e : V ≃ Fin n) (G : SimpleGraph V)
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v : V, G.Adj u v ↔ adj (e u) (e v) = true)
    (cs : List (Fin n × Fin n × Fin n × Fin n))
    (hcheck : checkCycleList n adj cs = true) :
    G.IsHDecomposition (cycleGraph 4)
      (fun i : Fin cs.length ↦ (copiesOfCheckCycleList e G adj hadj cs hcheck i).toSubgraph) := by
  classical
  have hcov_bool : ∀ u' v' : Fin n, adj u' v' = true →
      cs.countP (fun q ↦ quadHasEdge q u' v') = 1 := by
    intro u' v' huv
    have h2 : ((List.finRange n).all fun u ↦ (List.finRange n).all fun v ↦
        if adj u v then (cs.countP (fun q ↦ quadHasEdge q u v) == 1) else true) = true :=
      (Bool.and_eq_true _ _ ▸ hcheck).2
    have h3 := List.all_eq_true.mp (List.all_eq_true.mp h2 u' (List.mem_finRange u')) v'
      (List.mem_finRange v')
    simpa [huv] using h3
  have hc_app := copiesOfCheckCycleList_apply e G adj hadj cs hcheck
  refine IsHDecomposition.of_copy (copiesOfCheckCycleList e G adj hadj cs hcheck)
    (fun i j hij ↦ ?_) (fun u v huv ↦ ?_)
  · dsimp only
    rw [SimpleGraph.disjoint_left]
    intro u v h₁ h₂
    have hG : G.Adj u v := by
      rw [SimpleGraph.map_adj] at h₁
      obtain ⟨a, b, hab, rfl, rfl⟩ := h₁
      exact (copiesOfCheckCycleList e G adj hadj cs hcheck i).toHom.map_adj hab
    have hcnt := hcov_bool (e u) (e v) ((hadj u v).mp hG)
    have hq_of : ∀ idx (h : ((cycleGraph 4).map
        (copiesOfCheckCycleList e G adj hadj cs hcheck idx).toEmbedding).Adj u v),
        quadHasEdge cs[idx] (e u) (e v) = true := fun idx h ↦ by
      have hm := (map_copy_adj_iff_quadHasEdge _ (mapQuad e.symm cs[idx]) (hc_app idx) u v).mp h
      have heq := quadHasEdge_map_iff e.symm e.symm.injective cs[idx] (e u) (e v)
      simp only [Equiv.symm_apply_apply] at heq; exact heq ▸ hm
    have h2 := countP_ge_two_of_ne (fun q ↦ quadHasEdge q (e u) (e v)) cs hij
      (hq_of i h₁) (hq_of j h₂)
    omega
  · have hcnt := hcov_bool (e u) (e v) ((hadj u v).mp huv)
    have hpos : 0 < cs.countP (fun q ↦ quadHasEdge q (e u) (e v)) := by omega
    obtain ⟨q, hqmem, hqed⟩ := List.countP_pos_iff.mp hpos
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hqmem
    refine ⟨⟨idx, hidx⟩, (map_copy_adj_iff_quadHasEdge _ _ (hc_app ⟨idx, hidx⟩) u v).mpr ?_⟩
    have heq := quadHasEdge_map_iff e.symm e.symm.injective cs[idx] (e u) (e v)
    simp only [Equiv.symm_apply_apply] at heq
    exact heq.symm ▸ hqed

/-- A `Bool`-verified `checkWeakColoringList` implies `IsWeakDecompColoring` on `Copy`s. -/
theorem isWeakDecompColoring_of_checkWeakColoringList {V α : Type*} [DecidableEq α]
    {G : SimpleGraph V} {n : ℕ} (e : V ≃ Fin n) (cs : List (Fin n × Fin n × Fin n × Fin n))
    (c : Fin cs.length → Copy (cycleGraph 4) G)
    (hc : ∀ (i : Fin cs.length) (k : Fin 4), c i k = quadToFun (mapQuad e.symm cs[i]) k)
    (ψ : V → α) (hcheck : checkWeakColoringList cs (ψ ∘ e.symm) = true) :
    IsWeakDecompColoring (fun i ↦ (c i).toSubgraph) ψ := by
  rw [isWeakDecompColoring_iff]
  intro i
  have hmem : cs[i] ∈ cs := List.getElem_mem i.isLt
  have hq := List.all_eq_true.mp hcheck cs[i] hmem
  simp only [Bool.or_eq_true, bne_iff_ne, Function.comp_apply] at hq
  have hv : ∀ k : Fin 4, c i k ∈ (c i).toSubgraph.verts := fun k ↦ ⟨k, trivial, rfl⟩
  rcases hq with (h01 | h02) | h03
  · exact ⟨c i 0, hv 0, c i 1, hv 1, by simpa [hc i 0, hc i 1, mapQuad] using h01⟩
  · exact ⟨c i 0, hv 0, c i 2, hv 2, by simpa [hc i 0, hc i 2, mapQuad] using h02⟩
  · exact ⟨c i 0, hv 0, c i 3, hv 3, by simpa [hc i 0, hc i 3, mapQuad] using h03⟩

private lemma areHeterochromatic_of_eq {V : Type*} {k : ℕ} {T : Fin k → Set V}
    {ψ : V → Fin k} (hbase : ∀ c v, v ∈ T c → ψ v = c) : AreHeterochromatic T ψ := by
  rw [areHeterochromatic_iff]
  exact ⟨fun j u v hu hv ↦ by rw [hbase j u hu, hbase j v hv],
    fun j₁ j₂ hj u v hu hv ↦ by rw [hbase j₁ u hu, hbase j₂ v hv]; exact hj⟩

/-- Transport `IsAnchored` along a graph isomorphism `e : G ≃g G'`. -/
theorem isAnchored_map_iff {V V' ι : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {k : ℕ} {B : ι → G.Subgraph} {T : Fin k → Set V} (e : G ≃g G') :
    IsAnchored (fun i ↦ (B i).map e.toHom) (fun c ↦ e '' T c) ↔ IsAnchored B T := by
  simp only [isAnchored_iff]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor <;> intro h c₁ c₂ hne
    · rw [Set.disjoint_left]; exact fun x hx₁ hx₂ ↦ (h hne).le_bot ⟨⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩
    · rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      exact (h hne).le_bot ⟨hx, (e.injective hxy) ▸ hy⟩
  · constructor
    · rintro ⟨ψ', ⟨hw', _, h0'⟩, huniq'⟩
      refine ⟨ψ' ∘ e, ⟨(isWeakDecompColoring_map_iff e ψ').mp hw',
        areHeterochromatic_of_eq fun c v hv ↦ h0' c (e v) ⟨v, hv, rfl⟩,
        fun c v hv ↦ h0' c (e v) ⟨v, hv, rfl⟩⟩, fun φ ⟨hw, _, h0⟩ ↦ ?_⟩
      have h0' : ∀ c v', v' ∈ e '' T c → (φ ∘ e.symm) v' = c := by
        rintro c _ ⟨v, hv, rfl⟩; simp [h0 c v hv]
      have h_eq := huniq' (φ ∘ e.symm) ⟨hw.congr e, areHeterochromatic_of_eq h0', h0'⟩
      funext v; simpa [Function.comp_apply] using congrFun h_eq (e v)
    · rintro ⟨ψ, ⟨hw, _, h0⟩, huniq⟩
      have h0' : ∀ c v', v' ∈ e '' T c → (ψ ∘ e.symm) v' = c := by
        rintro c _ ⟨v, hv, rfl⟩; simp [h0 c v hv]
      refine ⟨ψ ∘ e.symm, ⟨hw.congr e, areHeterochromatic_of_eq h0', h0'⟩,
        fun φ' ⟨hw', _, h0''⟩ ↦ ?_⟩
      have h0''' : ∀ c v, v ∈ T c → (φ' ∘ e) v = c := fun c v hv ↦ h0'' c (e v) ⟨v, hv, rfl⟩
      have h_eq := huniq (φ' ∘ e)
        ⟨(isWeakDecompColoring_map_iff e φ').mp hw', areHeterochromatic_of_eq h0''', h0'''⟩
      funext v'; obtain ⟨v, rfl⟩ := e.surjective v'
      simpa [Function.comp_apply] using congrFun h_eq v

end BoolCycleEngine

section K9AndFlowerForm1

private lemma fin2_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> simp

/-- The `9` explicit `4`-cycles of Table 1 Row 1 (`K_9`), with `0..3` = `a₁..a₄`, `4..7` =
`b₁..b₄`, and `8` = `s₁`. -/
def k9Quads : List (Fin 9 × Fin 9 × Fin 9 × Fin 9) :=
  [ (0, 2, 1, 8), (1, 3, 2, 6), (2, 4, 3, 7),
    (3, 5, 4, 0), (4, 8, 5, 1), (5, 6, 8, 2),
    (8, 7, 6, 3), (6, 0, 7, 4), (7, 1, 0, 5) ]

private def k9AdjBool (u v : Fin 9) : Bool := u != v

private lemma k9AdjBool_iff (u v : Fin 9) :
    (completeGraph (Fin 9)).Adj u v ↔
      k9AdjBool (Equiv.refl (Fin 9) u) (Equiv.refl (Fin 9) v) = true := by
  simp [k9AdjBool]

private lemma k9Check : checkCycleList 9 k9AdjBool k9Quads = true := by decide

private lemma k9Quads_length : k9Quads.length = 9 := by decide

/-- The `9` copies of `cycleGraph 4` in `completeGraph (Fin 9)` from Table 1 Row 1. -/
def k9Copy (i : Fin 9) : Copy (cycleGraph 4) (completeGraph (Fin 9)) :=
  copiesOfCheckCycleList (Equiv.refl (Fin 9)) (completeGraph (Fin 9)) k9AdjBool
    k9AdjBool_iff k9Quads k9Check (finCongr k9Quads_length.symm i)

theorem k9Copy_apply (i : Fin 9) (k : Fin 4) :
    k9Copy i k = quadToFun (k9Quads[i.val]'(by rw [k9Quads_length]; exact i.isLt)) k := by
  dsimp only [k9Copy]; rw [copiesOfCheckCycleList_apply]; rfl

/-- Table 1 Row 1 (`K_9`) `4`-cycle decomposition. -/
def k9Decomp (i : Fin 9) : (completeGraph (Fin 9)).Subgraph :=
  (k9Copy i).toSubgraph

/-- Definitional expansion of `k9Decomp`. -/
theorem k9Decomp_def (i : Fin 9) : k9Decomp i = (k9Copy i).toSubgraph := by rfl

/-- `k9Decomp` is a `4`-cycle decomposition of `completeGraph (Fin 9)`. -/
theorem k9Decomp_isHDecomposition :
    (completeGraph (Fin 9)).IsHDecomposition (cycleGraph 4) k9Decomp := by
  have h0 := isHDecomposition_of_checkCycleList (Equiv.refl (Fin 9)) (completeGraph (Fin 9))
    k9AdjBool k9AdjBool_iff k9Quads k9Check
  exact h0.comp_equiv (finCongr k9Quads_length.symm)

/-- First `4`-element anchor part `{a₁, a₂, a₃, a₄}` on `Fin 9`. -/
def k9P1 : Set (Fin 9) := {x : Fin 9 | x.val < 4}

/-- Second `4`-element anchor part `{b₁, b₂, b₃, b₄}` on `Fin 9`. -/
def k9P2 : Set (Fin 9) := {x : Fin 9 | 4 ≤ x.val ∧ x.val < 8}

/-- Canonical `2`-colouring of `k9Decomp` sending `aᵢ ↦ 0`, `bᵢ ↦ 1`, `s₁ ↦ 1`. -/
def k9Psi (x : Fin 9) : Fin 2 := if x.val < 4 then 0 else 1

@[simp]
theorem mem_k9P1_iff (x : Fin 9) : x ∈ k9P1 ↔ x.val < 4 := by rfl

@[simp]
theorem mem_k9P2_iff (x : Fin 9) : x ∈ k9P2 ↔ 4 ≤ x.val ∧ x.val < 8 := by rfl

@[simp]
theorem k9Psi_apply (x : Fin 9) : k9Psi x = if x.val < 4 then 0 else 1 := by rfl

private lemma k9WeakCheck : checkWeakColoringList k9Quads (k9Psi ∘ (Equiv.refl (Fin 9)).symm) =
    true := by
  decide

/-- `k9Psi` is a weak `2`-colouring of `k9Decomp`. -/
theorem isWeakDecompColoring_k9Psi : IsWeakDecompColoring k9Decomp k9Psi := by
  have hw := isWeakDecompColoring_of_checkWeakColoringList (Equiv.refl (Fin 9)) k9Quads
    (fun i ↦ k9Copy (finCongr k9Quads_length i))
    (fun i k ↦ by
      rw [k9Copy_apply]
      simp [mapQuad])
    k9Psi k9WeakCheck
  exact hw.comp_equiv (finCongr k9Quads_length.symm)

/-- `k9Decomp` is anchored to `![k9P1, k9P2]` (concrete `Fin 9` form of Lemma
`lem: flower form 1`). -/
theorem k9Decomp_isAnchored : IsAnchored k9Decomp ![k9P1, k9P2] := by
  rw [isAnchored_iff]
  have hd : Disjoint k9P1 k9P2 := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    simp only [mem_k9P1_iff, mem_k9P2_iff] at h1 h2; omega
  have hdisj : Pairwise (fun c₁ c₂ : Fin 2 ↦ Disjoint (![k9P1, k9P2] c₁) (![k9P1, k9P2] c₂)) := by
    intro c₁ c₂ hne
    fin_cases c₁ <;> fin_cases c₂ <;> first | exact absurd rfl hne | exact hd | exact hd.symm
  have hbase : ∀ (c : Fin 2) (v : Fin 9), v ∈ ![k9P1, k9P2] c → k9Psi v = c := by
    intro c v hv; rcases fin2_cases c with rfl | rfl
    · simp only [Matrix.cons_val_zero, mem_k9P1_iff] at hv; simp [k9Psi_apply, hv]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mem_k9P2_iff] at hv
      simp [k9Psi_apply, show ¬ v.val < 4 by omega]
  refine ⟨by decide, hdisj, k9Psi,
    ⟨isWeakDecompColoring_k9Psi, areHeterochromatic_of_eq hbase, hbase⟩, ?_⟩
  rintro φ ⟨hw, _, h0⟩
  have h00 : φ 0 = 0 := h0 0 0 (by simp)
  have h01 : φ 1 = 0 := h0 0 1 (by simp)
  have h02 : φ 2 = 0 := h0 0 2 (by simp)
  have hs1 : φ 8 = 1 := by
    rcases fin2_cases (φ 8) with h80 | h81
    · exfalso
      obtain ⟨u, ⟨a, _, rfl⟩, v, ⟨b, _, rfl⟩, huv⟩ := (isWeakDecompColoring_iff.mp hw) 0
      have hcol : ∀ k : Fin 4, φ (k9Copy 0 k) = 0 := fun k ↦ by
        rw [k9Copy_apply]; fin_cases k <;> simp [k9Quads, h00, h01, h02, h80]
      exact huv ((hcol a).trans (hcol b).symm)
    · exact h81
  funext x
  by_cases hx4 : x.val < 4
  · simp only [k9Psi_apply, hx4, ↓reduceIte]; exact h0 0 x (by simp [hx4])
  · by_cases hx8 : x.val < 8
    · simp only [k9Psi_apply, hx4, ↓reduceIte]; exact h0 1 x (by simp; omega)
    · have : x = 8 := Fin.ext (by have := x.isLt; omega); subst this; exact hs1

/-- Concrete `Fin 9` statement of Lemma `lem: flower form 1`. -/
theorem exists_anchored_decomp_K9_fin :
    ∃ D : Fin 9 → (completeGraph (Fin 9)).Subgraph,
      (completeGraph (Fin 9)).IsHDecomposition (cycleGraph 4) D ∧
        IsAnchored D ![k9P1, k9P2] :=
  ⟨k9Decomp, k9Decomp_isHDecomposition, k9Decomp_isAnchored⟩

/-- Lemma `lem: flower form 1` (L579–585): for any `9`-element vertex type `V` and disjoint
`4`-element subsets `P₁, P₂ ⊆ V`, `completeGraph V` admits a `4`-cycle decomposition anchored
to `![P₁, P₂]`. -/
theorem exists_anchored_decomp_K9 {V : Type*} [Fintype V] (hcard : Fintype.card V = 9)
    {P₁ P₂ : Set V} (hP₁ : P₁.ncard = 4) (hP₂ : P₂.ncard = 4) (hdisj : Disjoint P₁ P₂) :
    ∃ D : Fin 9 → (completeGraph V).Subgraph,
      (completeGraph V).IsHDecomposition (cycleGraph 4) D ∧ IsAnchored D ![P₁, P₂] := by
  classical
  let S₁ : Finset V := P₁.toFinset
  let S₂ : Finset V := P₂.toFinset
  let S₃ : Finset V := (S₁ ∪ S₂)ᶜ
  have hS₁ : S₁.card = 4 := by simpa [S₁, Set.ncard_eq_toFinset_card'] using hP₁
  have hS₂ : S₂.card = 4 := by simpa [S₂, Set.ncard_eq_toFinset_card'] using hP₂
  have hd12 : Disjoint S₁ S₂ := Set.disjoint_toFinset.mpr hdisj
  have hS₃ : S₃.card = 1 := by
    rw [Finset.card_compl, hcard, Finset.card_union_of_disjoint hd12, hS₁, hS₂]
  have hd13 : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun x hx hxc ↦
    (Finset.mem_compl.mp hxc) (Finset.mem_union_left S₂ hx)
  have hd23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun x hx hxc ↦
    (Finset.mem_compl.mp hxc) (Finset.mem_union_right S₁ hx)
  let e₁ : Fin 4 ≃ S₁ := (S₁.equivFin.trans (finCongr hS₁)).symm
  let e₂ : Fin 4 ≃ S₂ := (S₂.equivFin.trans (finCongr hS₂)).symm
  let e₃ : Fin 1 ≃ S₃ := (S₃.equivFin.trans (finCongr hS₃)).symm
  let f : Fin 9 → V := fun x ↦
    if hx4 : x.val < 4 then (e₁ ⟨x.val, hx4⟩).1
    else if hx8 : x.val < 8 then (e₂ ⟨x.val - 4, by omega⟩).1
    else (e₃ ⟨0, by decide⟩).1
  have hmem1 : ∀ x (hx : x.val < 4), f x ∈ S₁ := fun x hx ↦ by
    simp only [f, hx, ↓reduceDIte]; exact (e₁ _).2
  have hmem2 : ∀ x (hx4 : ¬ x.val < 4) (hx8 : x.val < 8), f x ∈ S₂ := fun x hx4 hx8 ↦ by
    simp only [f, hx4, hx8, ↓reduceDIte]; exact (e₂ _).2
  have hmem3 : ∀ x (hx4 : ¬ x.val < 4) (hx8 : ¬ x.val < 8), f x ∈ S₃ := fun x hx4 hx8 ↦ by
    simp only [f, hx4, hx8, ↓reduceDIte]; exact (e₃ _).2
  have hf_inj : Function.Injective f := by
    intro x y hxy
    by_cases hx4 : x.val < 4 <;> by_cases hy4 : y.val < 4
    · simp only [f, hx4, hy4, ↓reduceDIte] at hxy
      have hi := congrArg Fin.val (e₁.injective (Subtype.ext hxy))
      dsimp at hi; exact Fin.ext hi
    · by_cases hy8 : y.val < 8
      · exact (Finset.disjoint_left.mp hd12 (hmem1 x hx4) (hxy ▸ hmem2 y hy4 hy8)).elim
      · exact (Finset.disjoint_left.mp hd13 (hmem1 x hx4) (hxy ▸ hmem3 y hy4 hy8)).elim
    · by_cases hx8 : x.val < 8
      · exact (Finset.disjoint_left.mp hd12 (hmem1 y hy4) (hxy.symm ▸ hmem2 x hx4 hx8)).elim
      · exact (Finset.disjoint_left.mp hd13 (hmem1 y hy4) (hxy.symm ▸ hmem3 x hx4 hx8)).elim
    · by_cases hx8 : x.val < 8 <;> by_cases hy8 : y.val < 8
      · simp only [f, hx4, hx8, hy4, hy8, ↓reduceDIte] at hxy
        have hi := congrArg Fin.val (e₂.injective (Subtype.ext hxy))
        dsimp at hi; exact Fin.ext (by omega)
      · exact (Finset.disjoint_left.mp hd23 (hmem2 x hx4 hx8) (hxy ▸ hmem3 y hy4 hy8)).elim
      · exact (Finset.disjoint_left.mp hd23 (hmem2 y hy4 hy8) (hxy.symm ▸ hmem3 x hx4 hx8)).elim
      · exact Fin.ext (by omega)
  let e : Fin 9 ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hcard]⟩)
  let eG : completeGraph (Fin 9) ≃g completeGraph V := SimpleGraph.Iso.completeGraph e
  have himg1 : eG '' k9P1 = P₁ := by
    ext v; simp only [Set.mem_image, mem_k9P1_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact Set.mem_toFinset.mp (hmem1 x hx)
    · intro hv
      let i := e₁.symm ⟨v, Set.mem_toFinset.mpr hv⟩
      refine ⟨⟨i.val, by omega⟩, by dsimp; omega, ?_⟩
      change f ⟨i.val, by omega⟩ = v
      simp only [f, i.isLt, ↓reduceDIte]
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨v, Set.mem_toFinset.mpr hv⟩)
  have himg2 : eG '' k9P2 = P₂ := by
    ext v; simp only [Set.mem_image, mem_k9P2_iff]
    constructor
    · rintro ⟨x, ⟨hx4, hx8⟩, rfl⟩; exact Set.mem_toFinset.mp (hmem2 x (by omega) hx8)
    · intro hv
      let i := e₂.symm ⟨v, Set.mem_toFinset.mpr hv⟩
      refine ⟨⟨i.val + 4, by omega⟩, by dsimp; omega, ?_⟩
      change f ⟨i.val + 4, by omega⟩ = v
      simp only [f, show ¬ i.val + 4 < 4 by omega, show i.val + 4 < 8 by omega, ↓reduceDIte]
      have hidx : (⟨i.val + 4 - 4, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp; omega)
      rw [hidx]
      exact congrArg Subtype.val (e₂.apply_symm_apply ⟨v, Set.mem_toFinset.mpr hv⟩)
  have hT : ![P₁, P₂] = fun c ↦ eG '' ![k9P1, k9P2] c := by
    funext c; rcases fin2_cases c with rfl | rfl <;> simp [himg1, himg2]
  refine ⟨fun i ↦ (k9Decomp i).map eG.toHom, k9Decomp_isHDecomposition.congr eG Iso.refl, ?_⟩
  rw [hT]; exact (isAnchored_map_iff eG).mpr k9Decomp_isAnchored

/-- Variant of `exists_anchored_decomp_K9` matching the explicit partition hypotheses
`V = P₁ ∪ P₂ ∪ {s₁}` of Lemma `lem: flower form 1`. -/
theorem exists_anchored_decomp_K9_of_partition {V : Type*}
    {P₁ P₂ : Set V} {s₁ : V} (hP₁ : P₁.ncard = 4) (hP₂ : P₂.ncard = 4)
    (hdisj : Disjoint P₁ P₂) (hs₁₁ : s₁ ∉ P₁) (hs₁₂ : s₁ ∉ P₂)
    (huniv : P₁ ∪ P₂ ∪ {s₁} = Set.univ) :
    ∃ D : Fin 9 → (completeGraph V).Subgraph,
      (completeGraph V).IsHDecomposition (cycleGraph 4) D ∧ IsAnchored D ![P₁, P₂] := by
  have hfin1 : P₁.Finite := Set.finite_of_ncard_pos (by omega)
  have hfin2 : P₂.Finite := Set.finite_of_ncard_pos (by omega)
  have hfinU : (Set.univ : Set V).Finite := by
    rw [← huniv]; exact (hfin1.union hfin2).union (Set.finite_singleton s₁)
  have hfinV : Finite V := Set.finite_univ_iff.mp hfinU
  let _inst : Fintype V := Fintype.ofFinite V
  have hd12s : Disjoint (P₁ ∪ P₂) {s₁} :=
    Set.disjoint_singleton_right.mpr (fun h ↦ h.elim hs₁₁ hs₁₂)
  have h12 : (P₁ ∪ P₂).ncard = 8 := by
    rw [Set.ncard_union_eq hdisj, hP₁, hP₂]
  have hcard : Fintype.card V = 9 := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← huniv,
      Set.ncard_union_eq hd12s, h12, Set.ncard_singleton]
  exact exists_anchored_decomp_K9 hcard hP₁ hP₂ hdisj

end K9AndFlowerForm1

section CocktailGraphs

/-- Canonical `1`-factor involution `innerPartner t` on `Fin (2 * t)` pairing `2 * j` (`s_{2j+1}`)
with `2 * j + 1` (`s_{2j+2}`). -/
def innerPartner (t : ℕ) (x : Fin (2 * t)) : Fin (2 * t) :=
  if h : x.val % 2 = 0 then ⟨x.val + 1, by have := x.isLt; omega⟩
  else ⟨x.val - 1, by have := x.isLt; omega⟩

/-- Definitional expansion of `innerPartner`. -/
theorem innerPartner_def (t : ℕ) (x : Fin (2 * t)) :
    innerPartner t x =
      if h : x.val % 2 = 0 then ⟨x.val + 1, by have := x.isLt; omega⟩
      else ⟨x.val - 1, by have := x.isLt; omega⟩ := by rfl

theorem innerPartner_involutive (t : ℕ) : Function.Involutive (innerPartner t) := by
  intro x; have hx := x.isLt; dsimp only [innerPartner]
  by_cases h : x.val % 2 = 0
  · simp only [h, ↓reduceDIte, show (x.val + 1) % 2 ≠ 0 by omega]; exact Fin.eta x hx
  · simp only [h, ↓reduceDIte, show (x.val - 1) % 2 = 0 by omega]; ext; dsimp; omega

theorem innerPartner_ne (t : ℕ) (x : Fin (2 * t)) : innerPartner t x ≠ x := by
  intro h; have hv := congrArg Fin.val h
  by_cases hx : x.val % 2 = 0 <;>
    (simp only [innerPartner, hx, ↓reduceDIte, Fin.val_mk] at hv; omega)

theorem innerPartner_eq_iff_div (t : ℕ) {u v : Fin (2 * t)} (hne : u ≠ v) :
    innerPartner t u = v ↔ u.val / 2 = v.val / 2 := by
  have hu := u.isLt; have hv := v.isLt
  have hne_val : u.val ≠ v.val := fun h ↦ hne (Fin.ext h)
  by_cases h : u.val % 2 = 0 <;> (simp only [innerPartner, h, ↓reduceDIte, Fin.ext_iff]; omega)

theorem innerPartner_even (t : ℕ) {x : Fin (2 * t)} (hx : x.val % 2 = 0) :
    (innerPartner t x).val = x.val + 1 := by
  simp [innerPartner, hx]

theorem innerPartner_odd (t : ℕ) {x : Fin (2 * t)} (hx : x.val % 2 ≠ 0) :
    (innerPartner t x).val = x.val - 1 := by
  simp [innerPartner, hx]

/-- Canonical `1`-factor involution `cocktailPartner t` on `Fin 8 ⊕ Fin (2 * t)` pairing
`aᵢ = .inl i` with `bᵢ = .inl (i + 4)` and `s_{2j+1} = .inr (2 * j)` with
`s_{2j+2} = .inr (2 * j + 1)`. -/
def cocktailPartner (t : ℕ) : Fin 8 ⊕ Fin (2 * t) → Fin 8 ⊕ Fin (2 * t)
  | .inl m => .inl (m + 4)
  | .inr s => .inr (innerPartner t s)

@[simp]
theorem cocktailPartner_inl (t : ℕ) (m : Fin 8) :
    cocktailPartner t (.inl m) = .inl (m + 4) := by rfl

@[simp]
theorem cocktailPartner_inr (t : ℕ) (s : Fin (2 * t)) :
    cocktailPartner t (.inr s) = .inr (innerPartner t s) := by rfl

theorem cocktailPartner_involutive (t : ℕ) : Function.Involutive (cocktailPartner t) := by
  rintro (m | s)
  · simp only [cocktailPartner_inl, Sum.inl.injEq]; fin_cases m <;> decide
  · simp only [cocktailPartner_inr, Sum.inr.injEq]; exact innerPartner_involutive t s

theorem cocktailPartner_ne (t : ℕ) (v : Fin 8 ⊕ Fin (2 * t)) :
    cocktailPartner t v ≠ v := by
  rcases v with m | s
  · simp only [cocktailPartner_inl, ne_eq, Sum.inl.injEq]; fin_cases m <;> decide
  · simp only [cocktailPartner_inr, ne_eq, Sum.inr.injEq]; exact innerPartner_ne t s

theorem isOneFactor_innerPartner (t : ℕ) :
    (⊤ : SimpleGraph (Fin (2 * t))).IsOneFactor (innerPartner t) :=
  ⟨innerPartner_involutive t, fun x ↦ (innerPartner_ne t x).symm⟩

theorem isOneFactor_cocktailPartner (t : ℕ) :
    (⊤ : SimpleGraph (Fin 8 ⊕ Fin (2 * t))).IsOneFactor (cocktailPartner t) :=
  ⟨cocktailPartner_involutive t, fun v ↦ (cocktailPartner_ne t v).symm⟩

/-- Canonical `1`-factor `I'_t` on `Fin (2 * t)`. -/
def innerOneFactor (t : ℕ) : SimpleGraph (Fin (2 * t)) :=
  (isOneFactor_innerPartner t).toSimpleGraph

/-- Definitional expansion of `innerOneFactor`. -/
theorem innerOneFactor_def (t : ℕ) :
    innerOneFactor t = (isOneFactor_innerPartner t).toSimpleGraph := by rfl

/-- Canonical `1`-factor `I_{t+4}` on `Fin 8 ⊕ Fin (2 * t)`. -/
def cocktailOneFactor (t : ℕ) : SimpleGraph (Fin 8 ⊕ Fin (2 * t)) :=
  (isOneFactor_cocktailPartner t).toSimpleGraph

/-- Definitional expansion of `cocktailOneFactor`. -/
theorem cocktailOneFactor_def (t : ℕ) :
    cocktailOneFactor t = (isOneFactor_cocktailPartner t).toSimpleGraph := by rfl

@[simp]
theorem innerOneFactor_adj (t : ℕ) (u v : Fin (2 * t)) :
    (innerOneFactor t).Adj u v ↔ innerPartner t u = v := by
  rw [innerOneFactor, IsOneFactor.toSimpleGraph_adj]

@[simp]
theorem cocktailOneFactor_adj (t : ℕ) (u v : Fin 8 ⊕ Fin (2 * t)) :
    (cocktailOneFactor t).Adj u v ↔ cocktailPartner t u = v := by
  rw [cocktailOneFactor, IsOneFactor.toSimpleGraph_adj]

theorem isKFactor_innerOneFactor (t : ℕ) :
    (⊤ : SimpleGraph (Fin (2 * t))).IsKFactor (innerOneFactor t) 1 :=
  (isOneFactor_innerPartner t).isKFactor_toSimpleGraph

theorem isKFactor_cocktailOneFactor (t : ℕ) :
    (⊤ : SimpleGraph (Fin 8 ⊕ Fin (2 * t))).IsKFactor (cocktailOneFactor t) 1 :=
  (isOneFactor_cocktailPartner t).isKFactor_toSimpleGraph

/-- Cocktail party graph `S_t = \overline{I'_t}` on `Fin (2 * t)`. -/
def cocktailSubGraph (t : ℕ) : SimpleGraph (Fin (2 * t)) :=
  (⊤ : SimpleGraph (Fin (2 * t))) \ innerOneFactor t

/-- Definitional expansion of `cocktailSubGraph`. -/
theorem cocktailSubGraph_def (t : ℕ) :
    cocktailSubGraph t = (⊤ : SimpleGraph (Fin (2 * t))) \ innerOneFactor t := by rfl

/-- Cocktail party graph `G_t = \overline{I_{t+4}}` on `Fin 8 ⊕ Fin (2 * t)`. -/
def cocktailGraph (t : ℕ) : SimpleGraph (Fin 8 ⊕ Fin (2 * t)) :=
  (⊤ : SimpleGraph (Fin 8 ⊕ Fin (2 * t))) \ cocktailOneFactor t

/-- Definitional expansion of `cocktailGraph`. -/
theorem cocktailGraph_def (t : ℕ) :
    cocktailGraph t = (⊤ : SimpleGraph (Fin 8 ⊕ Fin (2 * t))) \ cocktailOneFactor t := by rfl

@[simp]
theorem cocktailSubGraph_adj (t : ℕ) (u v : Fin (2 * t)) :
    (cocktailSubGraph t).Adj u v ↔ u ≠ v ∧ innerPartner t u ≠ v := by simp [cocktailSubGraph]

@[simp]
theorem cocktailGraph_adj (t : ℕ) (u v : Fin 8 ⊕ Fin (2 * t)) :
    (cocktailGraph t).Adj u v ↔ u ≠ v ∧ cocktailPartner t u ≠ v := by simp [cocktailGraph]

/-- Canonical graph embedding `Sum.inr : cocktailSubGraph t ↪g cocktailGraph t`. -/
def cocktailSubHom (t : ℕ) : cocktailSubGraph t ↪g cocktailGraph t where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := by intro u v; simp [cocktailPartner]

@[simp]
theorem cocktailSubHom_apply (t : ℕ) (u : Fin (2 * t)) :
    cocktailSubHom t u = Sum.inr u := by rfl

/-- First anchor set `P₁ = {a₁, a₂, a₃, a₄}` (`inl 0..3`) in `Fin 8 ⊕ Fin (2 * t)`. -/
def cocktailP1 (t : ℕ) : Set (Fin 8 ⊕ Fin (2 * t)) :=
  {v | ∃ m : Fin 8, v = .inl m ∧ m.val < 4}

/-- Second anchor set `P₂ = {b₁, b₂, b₃, b₄}` (`inl 4..7`) in `Fin 8 ⊕ Fin (2 * t)`. -/
def cocktailP2 (t : ℕ) : Set (Fin 8 ⊕ Fin (2 * t)) :=
  {v | ∃ m : Fin 8, v = .inl m ∧ 4 ≤ m.val}

@[simp]
theorem mem_cocktailP1_inl (t : ℕ) (m : Fin 8) :
    (Sum.inl m : Fin 8 ⊕ Fin (2 * t)) ∈ cocktailP1 t ↔ m.val < 4 := by simp [cocktailP1]

@[simp]
theorem mem_cocktailP1_inr (t : ℕ) (s : Fin (2 * t)) :
    (Sum.inr s : Fin 8 ⊕ Fin (2 * t)) ∉ cocktailP1 t := by simp [cocktailP1]

@[simp]
theorem mem_cocktailP2_inl (t : ℕ) (m : Fin 8) :
    (Sum.inl m : Fin 8 ⊕ Fin (2 * t)) ∈ cocktailP2 t ↔ 4 ≤ m.val := by simp [cocktailP2]

@[simp]
theorem mem_cocktailP2_inr (t : ℕ) (s : Fin (2 * t)) :
    (Sum.inr s : Fin 8 ⊕ Fin (2 * t)) ∉ cocktailP2 t := by simp [cocktailP2]

theorem disjoint_cocktailP1_cocktailP2 (t : ℕ) : Disjoint (cocktailP1 t) (cocktailP2 t) := by
  rw [Set.disjoint_left]; rintro (m | s) h1 h2
  · simp only [mem_cocktailP1_inl, mem_cocktailP2_inl] at h1 h2; omega
  · exact mem_cocktailP1_inr t s h1

/-- Standard `2`-colouring `ψ_t` of `cocktailGraph t` sending `aᵢ ↦ 0`, `bᵢ ↦ 1`,
`s_{2j} ↦ 0`, `s_{2j+1} ↦ 1`. -/
def cocktailPsi (t : ℕ) : Fin 8 ⊕ Fin (2 * t) → Fin 2
  | .inl m => if m.val < 4 then 0 else 1
  | .inr s => ⟨s.val % 2, Nat.mod_lt _ (by decide)⟩

@[simp]
theorem cocktailPsi_inl (t : ℕ) (m : Fin 8) :
    cocktailPsi t (.inl m) = if m.val < 4 then 0 else 1 := by rfl

@[simp]
theorem cocktailPsi_inr (t : ℕ) (s : Fin (2 * t)) :
    cocktailPsi t (.inr s) = ⟨s.val % 2, Nat.mod_lt _ (by decide)⟩ := by rfl

end CocktailGraphs

section CocktailRowEngine

private def innerAdjBool (t : ℕ) (u v : Fin (2 * t)) : Bool :=
  u != v && !(u.val / 2 == v.val / 2)

private lemma innerAdjBool_iff (t : ℕ) (u v : Fin (2 * t)) :
    (cocktailSubGraph t).Adj u v ↔
      innerAdjBool t (Equiv.refl (Fin (2 * t)) u) (Equiv.refl (Fin (2 * t)) v) = true := by
  rw [cocktailSubGraph_adj]
  simp only [Equiv.refl_apply, innerAdjBool, Bool.and_eq_true, Bool.not_eq_true',
    bne_iff_ne, beq_eq_false_iff_ne, ne_eq]
  exact ⟨fun ⟨hne, hnp⟩ ↦ ⟨hne, fun hdiv ↦ hnp ((innerPartner_eq_iff_div t hne).mpr hdiv)⟩,
    fun ⟨hne, hdiv⟩ ↦ ⟨hne, fun hnp ↦ hdiv ((innerPartner_eq_iff_div t hne).mp hnp)⟩⟩

private def cocktailAdjBool (t : ℕ) (u v : Fin (8 + 2 * t)) : Bool :=
  u != v &&
    !((u.val < 8 && v.val < 8 && u.val % 4 == v.val % 4) ||
      (8 ≤ u.val && 8 ≤ v.val && (u.val - 8) / 2 == (v.val - 8) / 2))

private lemma cocktailAdjBool_eq_true_iff (t : ℕ) (u v : Fin (8 + 2 * t)) :
    cocktailAdjBool t u v = true ↔
      u ≠ v ∧ ¬ (u.val < 8 ∧ v.val < 8 ∧ u.val % 4 = v.val % 4) ∧
        ¬ (8 ≤ u.val ∧ 8 ≤ v.val ∧ (u.val - 8) / 2 = (v.val - 8) / 2) := by
  simp only [cocktailAdjBool, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
  tauto

private lemma mod4_eq_iff_add4 (m₁ m₂ : Fin 8) (hne : m₁ ≠ m₂) :
    m₁ + 4 = m₂ ↔ m₁.val % 4 = m₂.val % 4 := by
  have hne' : m₁.val ≠ m₂.val := fun h ↦ hne (Fin.ext h)
  have h1 := m₁.isLt; have h2 := m₂.isLt
  rw [Fin.ext_iff, Fin.val_add]
  change (m₁.val + 4) % 8 = m₂.val ↔ m₁.val % 4 = m₂.val % 4; omega

private lemma cocktailAdjBool_iff (t : ℕ) (u v : Fin 8 ⊕ Fin (2 * t)) :
    (cocktailGraph t).Adj u v ↔
      cocktailAdjBool t (finSumFinEquiv u) (finSumFinEquiv v) = true := by
  rw [cocktailGraph_adj, cocktailAdjBool_eq_true_iff]
  rcases u with m₁ | s₁ <;> rcases v with m₂ | s₂
  · simp only [ne_eq, Sum.inl.injEq, cocktailPartner, finSumFinEquiv_apply_left,
      Fin.castAdd_inj, Fin.val_castAdd]
    refine ⟨fun ⟨hne, hnp⟩ ↦ ⟨hne, fun ⟨_, _, hmod⟩ ↦ hnp ((mod4_eq_iff_add4 m₁ m₂ hne).mpr hmod),
      fun ⟨h8, _⟩ ↦ by have := m₁.isLt; omega⟩,
      fun ⟨hne, hmod, _⟩ ↦ ⟨hne, fun hnp ↦ hmod ⟨m₁.isLt, m₂.isLt,
        (mod4_eq_iff_add4 m₁ m₂ hne).mp hnp⟩⟩⟩
  · have hm1 := m₁.isLt
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, cocktailPartner, true_and,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
    exact ⟨fun _ ↦ ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega,
      fun ⟨_, h, _⟩ ↦ by omega, fun ⟨h, _⟩ ↦ by omega⟩, fun _ ↦ trivial⟩
  · have hm2 := m₂.isLt
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, cocktailPartner, true_and,
      finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.val_natAdd, Fin.val_castAdd]
    exact ⟨fun _ ↦ ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega,
      fun ⟨h, _⟩ ↦ by omega, fun ⟨_, h, _⟩ ↦ by omega⟩, fun _ ↦ trivial⟩
  · simp only [ne_eq, Sum.inr.injEq, cocktailPartner, finSumFinEquiv_apply_right,
      Fin.natAdd_inj, Fin.val_natAdd, Nat.add_sub_cancel_left]
    exact ⟨fun ⟨hne, hnp⟩ ↦ ⟨hne, fun ⟨h, _⟩ ↦ by omega,
        fun ⟨_, _, hdiv⟩ ↦ hnp ((innerPartner_eq_iff_div t hne).mpr hdiv)⟩,
      fun ⟨hne, _, hdiv⟩ ↦ ⟨hne, fun hnp ↦ hdiv ⟨by omega, by omega,
        (innerPartner_eq_iff_div t hne).mp hnp⟩⟩⟩

private lemma copy_toSubgraph_map_eq {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (c₁ : Copy (cycleGraph 4) G₁) (f : G₁ ↪g G₂) (c₂ : Copy (cycleGraph 4) G₂)
    (hc : ∀ k : Fin 4, f (c₁ k) = c₂ k) :
    c₁.toSubgraph.map f.toHom = c₂.toSubgraph := by
  ext u v
  · constructor
    · rintro ⟨_, ⟨k, _, rfl⟩, rfl⟩; exact ⟨k, trivial, (hc k).symm⟩
    · rintro ⟨k, _, rfl⟩; exact ⟨c₁ k, ⟨k, trivial, rfl⟩, hc k⟩
  · constructor
    · rintro ⟨_, _, ⟨x, y, hxy, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨x, y, hxy, (hc x).symm, (hc y).symm⟩
    · rintro ⟨x, y, hxy, rfl, rfl⟩
      exact ⟨c₁ x, c₁ y, ⟨x, y, hxy, rfl, rfl⟩, hc x, hc y⟩

private lemma cycle4_force_ne {V ι : Type*} {G : SimpleGraph V}
    {B : ι → G.Subgraph} {φ : V → Fin 2} (hweak : IsWeakDecompColoring B φ) {i : ι}
    {x y z w : V} (hverts : ∀ u ∈ (B i).verts, u = x ∨ u = y ∨ u = z ∨ u = w)
    {c : Fin 2} (hx : φ x = c) (hy : φ y = c) (hz : φ z = c) :
    φ w ≠ c := by
  intro hw
  obtain ⟨u, hu, v, hv, huv⟩ := (isWeakDecompColoring_iff.mp hweak) i
  have hcol : ∀ a ∈ (B i).verts, φ a = c := fun a ha ↦ by
    rcases hverts a ha with rfl | rfl | rfl | rfl <;> assumption
  exact huv ((hcol u hu).trans (hcol v hv).symm)

private lemma fin2_eq_one_of_ne_zero {a : Fin 2} (h : a ≠ 0) : a = 1 := by
  rcases fin2_cases a with rfl | rfl <;> first | exact absurd rfl h | rfl

private lemma fin2_eq_zero_of_ne_one {a : Fin 2} (h : a ≠ 1) : a = 0 := by
  rcases fin2_cases a with rfl | rfl <;> first | rfl | exact absurd rfl h

private lemma isAnchored_cocktail_of_forces {t kD kDiff : ℕ}
    {D : Fin kD → (cocktailSubGraph t).Subgraph}
    {Diff : Fin kDiff → (cocktailGraph t).Subgraph}
    (hweakPsi : IsWeakDecompColoring
      (Sum.elim (fun i ↦ (D i).map (cocktailSubHom t).toHom) Diff) (cocktailPsi t))
    (hforce : ∀ φ : Fin 8 ⊕ Fin (2 * t) → Fin 2, IsWeakDecompColoring Diff φ →
      (∀ m : Fin 8, φ (.inl m) = cocktailPsi t (.inl m)) →
      ∀ s : Fin (2 * t), φ (.inr s) = cocktailPsi t (.inr s)) :
    IsAnchored (Sum.elim (fun i ↦ (D i).map (cocktailSubHom t).toHom) Diff)
      ![cocktailP1 t, cocktailP2 t] := by
  rw [isAnchored_iff]
  have hd := disjoint_cocktailP1_cocktailP2 t
  have hdisj : Pairwise (fun c₁ c₂ : Fin 2 ↦
      Disjoint (![cocktailP1 t, cocktailP2 t] c₁) (![cocktailP1 t, cocktailP2 t] c₂)) := by
    intro c₁ c₂ hne
    fin_cases c₁ <;> fin_cases c₂ <;> first | exact absurd rfl hne | exact hd | exact hd.symm
  have hbase : ∀ (c : Fin 2) (v : Fin 8 ⊕ Fin (2 * t)),
      v ∈ ![cocktailP1 t, cocktailP2 t] c → cocktailPsi t v = c := by
    rintro c (m | s) hv
    · rcases fin2_cases c with rfl | rfl
      · simp only [Matrix.cons_val_zero, mem_cocktailP1_inl] at hv; simp [cocktailPsi_inl, hv]
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mem_cocktailP2_inl] at hv
        simp [cocktailPsi_inl, show ¬ m.val < 4 by omega]
    · rcases fin2_cases c with rfl | rfl <;> simp at hv
  refine ⟨by decide, hdisj, cocktailPsi t,
    ⟨hweakPsi, areHeterochromatic_of_eq hbase, hbase⟩, ?_⟩
  rintro φ ⟨hw, _, h0⟩
  have hinl : ∀ m : Fin 8, φ (.inl m) = cocktailPsi t (.inl m) := fun m ↦ by
    by_cases hm : m.val < 4
    · simp only [cocktailPsi_inl, hm, ↓reduceIte]; exact h0 0 (.inl m) (by simp [hm])
    · simp only [cocktailPsi_inl, hm, ↓reduceIte]; exact h0 1 (.inl m) (by simp; omega)
  have hinr := hforce φ (isWeakDecompColoring_sum_elim_iff.mp hw).2 hinl
  funext x; rcases x with m | s
  · exact hinl m
  · exact hinr s

private lemma copy_toSubgraph_eq {V : Type*} {G : SimpleGraph V}
    (c₁ c₂ : Copy (cycleGraph 4) G) (hc : ∀ k : Fin 4, c₁ k = c₂ k) :
    c₁.toSubgraph = c₂.toSubgraph := by
  ext u v
  · constructor <;> rintro ⟨k, _, rfl⟩
    · exact ⟨k, trivial, (hc k).symm⟩
    · exact ⟨k, trivial, hc k⟩
  · constructor <;> rintro ⟨x, y, hxy, rfl, rfl⟩
    · exact ⟨x, y, hxy, (hc x).symm, (hc y).symm⟩
    · exact ⟨x, y, hxy, hc x, hc y⟩

private def mkCocktailSubCopy (t kD : ℕ)
    (subQuads : List (Fin (2 * t) × Fin (2 * t) × Fin (2 * t) × Fin (2 * t)))
    (hSubLen : subQuads.length = kD)
    (hSubCheck : checkCycleList (2 * t) (innerAdjBool t) subQuads = true)
    (i : Fin kD) : Copy (cycleGraph 4) (cocktailSubGraph t) :=
  copiesOfCheckCycleList (Equiv.refl (Fin (2 * t))) (cocktailSubGraph t) (innerAdjBool t)
    (innerAdjBool_iff t) subQuads hSubCheck (finCongr hSubLen.symm i)

private lemma mkCocktailSubCopy_apply (t kD : ℕ)
    (subQuads : List (Fin (2 * t) × Fin (2 * t) × Fin (2 * t) × Fin (2 * t)))
    (hSubLen : subQuads.length = kD)
    (hSubCheck : checkCycleList (2 * t) (innerAdjBool t) subQuads = true)
    (i : Fin kD) (k : Fin 4) :
    mkCocktailSubCopy t kD subQuads hSubLen hSubCheck i k =
      quadToFun (subQuads[i.val]'(by rw [hSubLen]; exact i.isLt)) k := by
  dsimp only [mkCocktailSubCopy]; rw [copiesOfCheckCycleList_apply]; rfl

private lemma mkCocktailSubDecomp_isHDecomposition (t kD : ℕ)
    (subQuads : List (Fin (2 * t) × Fin (2 * t) × Fin (2 * t) × Fin (2 * t)))
    (hSubLen : subQuads.length = kD)
    (hSubCheck : checkCycleList (2 * t) (innerAdjBool t) subQuads = true) :
    (cocktailSubGraph t).IsHDecomposition (cycleGraph 4)
      (fun i : Fin kD ↦ (mkCocktailSubCopy t kD subQuads hSubLen hSubCheck i).toSubgraph) :=
  (isHDecomposition_of_checkCycleList (Equiv.refl (Fin (2 * t))) (cocktailSubGraph t)
    (innerAdjBool t) (innerAdjBool_iff t) subQuads hSubCheck).comp_equiv (finCongr hSubLen.symm)

private def mkCocktailDiffCopy (t kD kDiff : ℕ)
    (subQuads : List (Fin (2 * t) × Fin (2 * t) × Fin (2 * t) × Fin (2 * t)))
    (diffQuads : List (Fin (8 + 2 * t) × Fin (8 + 2 * t) × Fin (8 + 2 * t) × Fin (8 + 2 * t)))
    (hSubLen : subQuads.length = kD) (hDiffLen : diffQuads.length = kDiff)
    (hAllCheck : checkCycleList (8 + 2 * t) (cocktailAdjBool t)
      (subQuads.map (mapQuad (Fin.natAdd 8)) ++ diffQuads) = true)
    (j : Fin kDiff) : Copy (cycleGraph 4) (cocktailGraph t) :=
  copiesOfCheckCycleList finSumFinEquiv (cocktailGraph t) (cocktailAdjBool t)
    (cocktailAdjBool_iff t) (subQuads.map (mapQuad (Fin.natAdd 8)) ++ diffQuads)
    hAllCheck (finCongr (by simp [hSubLen, hDiffLen]) (Fin.natAdd kD j))

private lemma mkCocktailDiffCopy_apply (t kD kDiff : ℕ)
    (subQuads : List (Fin (2 * t) × Fin (2 * t) × Fin (2 * t) × Fin (2 * t)))
    (diffQuads : List (Fin (8 + 2 * t) × Fin (8 + 2 * t) × Fin (8 + 2 * t) × Fin (8 + 2 * t)))
    (hSubLen : subQuads.length = kD) (hDiffLen : diffQuads.length = kDiff)
    (hAllCheck : checkCycleList (8 + 2 * t) (cocktailAdjBool t)
      (subQuads.map (mapQuad (Fin.natAdd 8)) ++ diffQuads) = true)
    (j : Fin kDiff) (k : Fin 4) :
    mkCocktailDiffCopy t kD kDiff subQuads diffQuads hSubLen hDiffLen hAllCheck j k =
      finSumFinEquiv.symm
        (quadToFun (diffQuads[j.val]'(by rw [hDiffLen]; exact j.isLt)) k) := by
  dsimp only [mkCocktailDiffCopy]
  rw [copiesOfCheckCycleList_apply]
  have h1 : (subQuads.map (mapQuad (Fin.natAdd 8))).length = kD := by simp [hSubLen]
  have helem : ∀ h, (subQuads.map (mapQuad (Fin.natAdd 8)) ++ diffQuads)[
      finCongr h (Fin.natAdd kD j)] =
      diffQuads[j.val]'(by rw [hDiffLen]; exact j.isLt) := fun h ↦ by
    change (subQuads.map (mapQuad (Fin.natAdd 8)) ++ diffQuads)[
      (finCongr h (Fin.natAdd kD j)).val]'(finCongr h (Fin.natAdd kD j)).isLt = _
    have hidx : (finCongr h (Fin.natAdd kD j)).val = kD + j.val := Fin.val_natAdd kD j
    simp only [hidx]
    rw [List.getElem_append_right (by omega)]
    simp [h1]
  rw [helem _]
  fin_cases k <;> rfl

private lemma cocktail_row_decomp_and_weak (t kD kDiff : ℕ)
    (subQuads : List (Fin (2 * t) × Fin (2 * t) × Fin (2 * t) × Fin (2 * t)))
    (diffQuads : List (Fin (8 + 2 * t) × Fin (8 + 2 * t) × Fin (8 + 2 * t) × Fin (8 + 2 * t)))
    (hSubLen : subQuads.length = kD) (hDiffLen : diffQuads.length = kDiff)
    (hSubCheck : checkCycleList (2 * t) (innerAdjBool t) subQuads = true)
    (hAllCheck : checkCycleList (8 + 2 * t) (cocktailAdjBool t)
      (subQuads.map (mapQuad (Fin.natAdd 8)) ++ diffQuads) = true)
    (hWeakCheck : checkWeakColoringList
      (subQuads.map (mapQuad (Fin.natAdd 8)) ++ diffQuads)
      (cocktailPsi t ∘ finSumFinEquiv.symm) = true) :
    let Dhat : Fin kD ⊕ Fin kDiff → (cocktailGraph t).Subgraph :=
      Sum.elim
        (fun i ↦ ((mkCocktailSubCopy t kD subQuads hSubLen hSubCheck i).toSubgraph).map
          (cocktailSubHom t).toHom)
        (fun j ↦ (mkCocktailDiffCopy t kD kDiff subQuads diffQuads
          hSubLen hDiffLen hAllCheck j).toSubgraph)
    (cocktailGraph t).IsHDecomposition (cycleGraph 4) Dhat ∧
      IsWeakDecompColoring Dhat (cocktailPsi t) := by
  intro Dhat
  let allQuads := subQuads.map (mapQuad (Fin.natAdd 8)) ++ diffQuads
  let allCopy := copiesOfCheckCycleList finSumFinEquiv (cocktailGraph t) (cocktailAdjBool t)
    (cocktailAdjBool_iff t) allQuads hAllCheck
  have hlen : allQuads.length = kD + kDiff := by simp [allQuads, hSubLen, hDiffLen]
  let eIdx : Fin kD ⊕ Fin kDiff ≃ Fin allQuads.length :=
    finSumFinEquiv.trans (finCongr hlen.symm)
  have hDhat_eq : Dhat = fun x ↦ (allCopy (eIdx x)).toSubgraph := by
    funext x
    rcases x with i | j
    · dsimp only [Dhat]
      refine copy_toSubgraph_map_eq _ (cocktailSubHom t) (allCopy (eIdx (.inl i))) ?_
      intro k
      have heIdx : (eIdx (.inl i)).val = i.val := by simp [eIdx]
      have hidx_sub : i.val < (subQuads.map (mapQuad (Fin.natAdd 8))).length := by
        simp [hSubLen]
      rw [cocktailSubHom_apply, mkCocktailSubCopy_apply t kD subQuads hSubLen hSubCheck i k]
      change Sum.inr (quadToFun (subQuads[i.val]'_) k) = allCopy (eIdx (.inl i)) k
      rw [copiesOfCheckCycleList_apply]
      have heq_elem : allQuads[(eIdx (.inl i)).val]'(eIdx (.inl i)).isLt =
          mapQuad (Fin.natAdd 8) (subQuads[i.val]'(by rw [hSubLen]; exact i.isLt)) := by
        simp only [allQuads, heIdx]
        rw [List.getElem_append_left hidx_sub, List.getElem_map]
      change Sum.inr (quadToFun (subQuads[i.val]'_) k) =
        quadToFun (mapQuad finSumFinEquiv.symm (allQuads[(eIdx (.inl i)).val]'_)) k
      rw [heq_elem]
      fin_cases k <;> simp [mapQuad]
    · dsimp only [Dhat]
      refine copy_toSubgraph_eq _ (allCopy (eIdx (.inr j))) ?_
      intro k
      have heIdx : (eIdx (.inr j)).val = kD + j.val := by simp [eIdx]
      have hlen_sub : (subQuads.map (mapQuad (Fin.natAdd 8))).length = kD := by simp [hSubLen]
      rw [mkCocktailDiffCopy_apply t kD kDiff subQuads diffQuads hSubLen hDiffLen hAllCheck j k,
        copiesOfCheckCycleList_apply]
      have heq_elem : allQuads[(eIdx (.inr j)).val]'(eIdx (.inr j)).isLt =
          diffQuads[j.val]'(by rw [hDiffLen]; exact j.isLt) := by
        simp only [allQuads, heIdx]
        rw [List.getElem_append_right (by omega)]
        simp [hlen_sub]
      change finSumFinEquiv.symm (quadToFun (diffQuads[j.val]'_) k) =
        quadToFun (mapQuad finSumFinEquiv.symm (allQuads[(eIdx (.inr j)).val]'_)) k
      rw [heq_elem]
      fin_cases k <;> rfl
  have hdecAll : (cocktailGraph t).IsHDecomposition (cycleGraph 4)
      (fun idx ↦ (allCopy idx).toSubgraph) :=
    isHDecomposition_of_checkCycleList finSumFinEquiv (cocktailGraph t) (cocktailAdjBool t)
      (cocktailAdjBool_iff t) allQuads hAllCheck
  have hwAll : IsWeakDecompColoring (fun idx ↦ (allCopy idx).toSubgraph) (cocktailPsi t) :=
    isWeakDecompColoring_of_checkWeakColoringList finSumFinEquiv allQuads allCopy
      (fun idx k ↦ copiesOfCheckCycleList_apply _ _ _ _ _ _ idx k) (cocktailPsi t) hWeakCheck
  rw [hDhat_eq]
  exact ⟨hdecAll.comp_equiv eIdx, hwAll.comp_equiv eIdx⟩

private lemma force_diff_verts {t kDiff : ℕ}
    {diffQuads : List (Fin (8 + 2 * t) × Fin (8 + 2 * t) × Fin (8 + 2 * t) × Fin (8 + 2 * t))}
    (hLen : diffQuads.length = kDiff)
    {diffCopy : Fin kDiff → Copy (cycleGraph 4) (cocktailGraph t)}
    (hApp : ∀ (j : Fin kDiff) (k : Fin 4), diffCopy j k = finSumFinEquiv.symm
      (quadToFun (diffQuads[j.val]'(by rw [hLen]; exact j.isLt)) k))
    (j : Fin kDiff) (u₀ u₁ u₂ u₃ : Fin 8 ⊕ Fin (2 * t))
    (hq : diffQuads[j.val]?.map (mapQuad finSumFinEquiv.symm) = some (u₀, u₁, u₂, u₃)) :
    ∀ u ∈ (diffCopy j).toSubgraph.verts, u = u₀ ∨ u = u₁ ∨ u = u₂ ∨ u = u₃ := by
  have hlt : j.val < diffQuads.length := by rw [hLen]; exact j.isLt
  have hq' : mapQuad finSumFinEquiv.symm (diffQuads[j.val]'hlt) = (u₀, u₁, u₂, u₃) := by
    rw [List.getElem?_eq_getElem hlt] at hq; simpa using hq
  rintro _ ⟨k, _, rfl⟩
  change diffCopy j k = u₀ ∨ diffCopy j k = u₁ ∨ diffCopy j k = u₂ ∨ diffCopy j k = u₃
  rw [hApp j k]
  have hlhs : quadToFun (mapQuad finSumFinEquiv.symm (diffQuads[j.val]'hlt)) k =
      finSumFinEquiv.symm (quadToFun (diffQuads[j.val]'hlt) k) := by fin_cases k <;> rfl
  rw [← hlhs, hq']; fin_cases k <;> simp

private lemma force_diff_fourth {t kDiff : ℕ}
    {diffQuads : List (Fin (8 + 2 * t) × Fin (8 + 2 * t) × Fin (8 + 2 * t) × Fin (8 + 2 * t))}
    (hLen : diffQuads.length = kDiff)
    {diffCopy : Fin kDiff → Copy (cycleGraph 4) (cocktailGraph t)}
    (hApp : ∀ (j : Fin kDiff) (k : Fin 4), diffCopy j k = finSumFinEquiv.symm
      (quadToFun (diffQuads[j.val]'(by rw [hLen]; exact j.isLt)) k))
    {φ : Fin 8 ⊕ Fin (2 * t) → Fin 2}
    (hweak : IsWeakDecompColoring (fun j ↦ (diffCopy j).toSubgraph) φ)
    (j : Fin kDiff) (u₀ u₁ u₂ u₃ : Fin 8 ⊕ Fin (2 * t))
    (hq : diffQuads[j.val]?.map (mapQuad finSumFinEquiv.symm) = some (u₀, u₁, u₂, u₃))
    {col : Fin 2} (h0 : φ u₀ = col) (h1 : φ u₁ = col) (h2 : φ u₂ = col) : φ u₃ ≠ col :=
  cycle4_force_ne hweak (i := j) (force_diff_verts hLen hApp j u₀ u₁ u₂ u₃ hq) h0 h1 h2

private lemma force_diff_first {t kDiff : ℕ}
    {diffQuads : List (Fin (8 + 2 * t) × Fin (8 + 2 * t) × Fin (8 + 2 * t) × Fin (8 + 2 * t))}
    (hLen : diffQuads.length = kDiff)
    {diffCopy : Fin kDiff → Copy (cycleGraph 4) (cocktailGraph t)}
    (hApp : ∀ (j : Fin kDiff) (k : Fin 4), diffCopy j k = finSumFinEquiv.symm
      (quadToFun (diffQuads[j.val]'(by rw [hLen]; exact j.isLt)) k))
    {φ : Fin 8 ⊕ Fin (2 * t) → Fin 2}
    (hweak : IsWeakDecompColoring (fun j ↦ (diffCopy j).toSubgraph) φ)
    (j : Fin kDiff) (u₀ u₁ u₂ u₃ : Fin 8 ⊕ Fin (2 * t))
    (hq : diffQuads[j.val]?.map (mapQuad finSumFinEquiv.symm) = some (u₀, u₁, u₂, u₃))
    {col : Fin 2} (h1 : φ u₁ = col) (h2 : φ u₂ = col) (h3 : φ u₃ = col) : φ u₀ ≠ col :=
  cycle4_force_ne hweak (i := j) (fun u hu ↦ by
    rcases force_diff_verts hLen hApp j u₀ u₁ u₂ u₃ hq u hu with rfl | rfl | rfl | rfl <;> simp)
    h1 h2 h3

end CocktailRowEngine

section Table1Rows

/-! ### Table 1 Row 2 (`t = 1`, `(\overline{I_5}, \overline{I'_1})`) -/

/-- `0` inner `4`-cycles `D_1 = ∅` of Table 1 Row 2 (`t = 1`). -/
def row1SubQuads : List (Fin 2 × Fin 2 × Fin 2 × Fin 2) := []

/-- `10` outer `4`-cycles `Dhat_1 \ D_1` of Table 1 Row 2 (`t = 1`), with `0..3` = `a₁..a₄`,
`4..7` = `b₁..b₄`, `8..9` = `s₁..s₂`. -/
def row1DiffQuads : List (Fin 10 × Fin 10 × Fin 10 × Fin 10) :=
  [ (0, 1, 2, 9), (0, 2, 4, 6), (8, 1, 9, 5), (4, 9, 6, 3), (4, 5, 6, 8),
    (0, 8, 2, 7), (0, 5, 2, 3), (4, 1, 6, 7), (3, 8, 7, 9), (1, 3, 5, 7) ]

private lemma row1SubLen : row1SubQuads.length = 0 := by decide
private lemma row1DiffLen : row1DiffQuads.length = 10 := by decide
private lemma row1SubCheck : checkCycleList 2 (innerAdjBool 1) row1SubQuads = true := by decide
private lemma row1AllCheck : checkCycleList 10 (cocktailAdjBool 1)
    (row1SubQuads.map (mapQuad (Fin.natAdd 8)) ++ row1DiffQuads) = true := by decide
private lemma row1WeakCheck : checkWeakColoringList
    (row1SubQuads.map (mapQuad (Fin.natAdd 8)) ++ row1DiffQuads)
    (cocktailPsi 1 ∘ finSumFinEquiv.symm) = true := by decide

/-- Empty `4`-cycle copy family `D_1` for `cocktailSubGraph 1`. -/
def row1SubCopy (i : Fin 0) : Copy (cycleGraph 4) (cocktailSubGraph 1) :=
  mkCocktailSubCopy 1 0 row1SubQuads row1SubLen row1SubCheck i

/-- Empty `4`-cycle decomposition `D_1` of `cocktailSubGraph 1`. -/
def row1SubDecomp (i : Fin 0) : (cocktailSubGraph 1).Subgraph := (row1SubCopy i).toSubgraph

/-- Outer `10` copies `Dhat_1 \ D_1` in `cocktailGraph 1`. -/
def row1DiffCopy (j : Fin 10) : Copy (cycleGraph 4) (cocktailGraph 1) :=
  mkCocktailDiffCopy 1 0 10 row1SubQuads row1DiffQuads row1SubLen row1DiffLen row1AllCheck j

/-- Outer `10`-piece subgraph family `Dhat_1 \ D_1` of `cocktailGraph 1`. -/
def row1DiffDecomp (j : Fin 10) : (cocktailGraph 1).Subgraph := (row1DiffCopy j).toSubgraph

/-- Full Table 1 Row 2 decomposition `Dhat_1` of `cocktailGraph 1`, decomposed as
`Sum.elim (embedded D_1) (Dhat_1 \ D_1)`. -/
def row1Decomp : Fin 0 ⊕ Fin 10 → (cocktailGraph 1).Subgraph :=
  Sum.elim (fun i ↦ (row1SubDecomp i).map (cocktailSubHom 1).toHom) row1DiffDecomp

theorem row1Decomp_def : row1Decomp =
    Sum.elim (fun i ↦ (row1SubDecomp i).map (cocktailSubHom 1).toHom) row1DiffDecomp := by rfl

theorem row1SubDecomp_isHDecomposition :
    (cocktailSubGraph 1).IsHDecomposition (cycleGraph 4) row1SubDecomp :=
  mkCocktailSubDecomp_isHDecomposition 1 0 row1SubQuads row1SubLen row1SubCheck

theorem row1Decomp_isHDecomposition :
    (cocktailGraph 1).IsHDecomposition (cycleGraph 4) row1Decomp :=
  (cocktail_row_decomp_and_weak 1 0 10 row1SubQuads row1DiffQuads row1SubLen row1DiffLen
    row1SubCheck row1AllCheck row1WeakCheck).1

theorem isWeakDecompColoring_row1Decomp : IsWeakDecompColoring row1Decomp (cocktailPsi 1) :=
  (cocktail_row_decomp_and_weak 1 0 10 row1SubQuads row1DiffQuads row1SubLen row1DiffLen
    row1SubCheck row1AllCheck row1WeakCheck).2

/-- For `t = 1`, any weak `2`-colouring of `row1DiffDecomp` agreeing with `cocktailPsi 1` on
`P₁ ∪ P₂` is forced to agree on `s₁, s₂`. -/
theorem row1_diff_forces_s {φ : Fin 8 ⊕ Fin 2 → Fin 2}
    (hweak : IsWeakDecompColoring row1DiffDecomp φ)
    (hinl : ∀ m : Fin 8, φ (.inl m) = cocktailPsi 1 (.inl m)) :
    ∀ s : Fin 2, φ (.inr s) = cocktailPsi 1 (.inr s) := by
  have hApp := mkCocktailDiffCopy_apply 1 0 10 row1SubQuads row1DiffQuads
    row1SubLen row1DiffLen row1AllCheck
  have hs1 : φ (.inr 1) = 1 := fin2_eq_one_of_ne_zero
    (force_diff_fourth row1DiffLen hApp hweak 0 (.inl 0) (.inl 1) (.inl 2) (.inr 1)
      (by decide) (hinl 0) (hinl 1) (hinl 2))
  have hs0 : φ (.inr 0) = 0 := fin2_eq_zero_of_ne_one
    (force_diff_fourth row1DiffLen hApp hweak 4 (.inl 4) (.inl 5) (.inl 6) (.inr 0)
      (by decide) (hinl 4) (hinl 5) (hinl 6))
  intro s; fin_cases s <;> first | exact hs0 | exact hs1

theorem row1Decomp_isAnchored : IsAnchored row1Decomp ![cocktailP1 1, cocktailP2 1] :=
  isAnchored_cocktail_of_forces isWeakDecompColoring_row1Decomp
    (fun _ hw hinl ↦ row1_diff_forces_s hw hinl)

/-! ### Table 1 Row 3 (`t = 2`, `(\overline{I_6}, \overline{I'_2})`) -/

/-- `1` inner `4`-cycle `D_2` of Table 1 Row 3 (`t = 2`). -/
def row2SubQuads : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) := [(0, 2, 1, 3)]

/-- `14` outer `4`-cycles `Dhat_2 \ D_2` of Table 1 Row 3 (`t = 2`). -/
def row2DiffQuads : List (Fin 12 × Fin 12 × Fin 12 × Fin 12) :=
  [ (0, 1, 2, 9), (8, 2, 10, 5), (1, 10, 3, 6), (2, 3, 4, 11),
    (10, 4, 9, 7), (3, 9, 5, 0), (4, 5, 6, 8), (9, 6, 11, 1),
    (5, 11, 7, 2), (6, 7, 0, 10), (11, 0, 8, 3), (7, 8, 1, 4),
    (1, 3, 5, 7), (2, 4, 6, 0) ]

private lemma row2SubLen : row2SubQuads.length = 1 := by decide
private lemma row2DiffLen : row2DiffQuads.length = 14 := by decide
private lemma row2SubCheck : checkCycleList 4 (innerAdjBool 2) row2SubQuads = true := by decide
private lemma row2AllCheck : checkCycleList 12 (cocktailAdjBool 2)
    (row2SubQuads.map (mapQuad (Fin.natAdd 8)) ++ row2DiffQuads) = true := by decide
private lemma row2WeakCheck : checkWeakColoringList
    (row2SubQuads.map (mapQuad (Fin.natAdd 8)) ++ row2DiffQuads)
    (cocktailPsi 2 ∘ finSumFinEquiv.symm) = true := by decide

/-- Inner `4`-cycle copy `D_2` for `cocktailSubGraph 2`. -/
def row2SubCopy (i : Fin 1) : Copy (cycleGraph 4) (cocktailSubGraph 2) :=
  mkCocktailSubCopy 2 1 row2SubQuads row2SubLen row2SubCheck i

/-- Inner `4`-cycle decomposition `D_2` of `cocktailSubGraph 2`. -/
def row2SubDecomp (i : Fin 1) : (cocktailSubGraph 2).Subgraph := (row2SubCopy i).toSubgraph

/-- Outer `14` copies `Dhat_2 \ D_2` in `cocktailGraph 2`. -/
def row2DiffCopy (j : Fin 14) : Copy (cycleGraph 4) (cocktailGraph 2) :=
  mkCocktailDiffCopy 2 1 14 row2SubQuads row2DiffQuads row2SubLen row2DiffLen row2AllCheck j

/-- Outer `14`-piece subgraph family `Dhat_2 \ D_2` of `cocktailGraph 2`. -/
def row2DiffDecomp (j : Fin 14) : (cocktailGraph 2).Subgraph := (row2DiffCopy j).toSubgraph

/-- Full Table 1 Row 3 decomposition `Dhat_2` of `cocktailGraph 2`. -/
def row2Decomp : Fin 1 ⊕ Fin 14 → (cocktailGraph 2).Subgraph :=
  Sum.elim (fun i ↦ (row2SubDecomp i).map (cocktailSubHom 2).toHom) row2DiffDecomp

theorem row2Decomp_def : row2Decomp =
    Sum.elim (fun i ↦ (row2SubDecomp i).map (cocktailSubHom 2).toHom) row2DiffDecomp := by rfl

theorem row2SubDecomp_isHDecomposition :
    (cocktailSubGraph 2).IsHDecomposition (cycleGraph 4) row2SubDecomp :=
  mkCocktailSubDecomp_isHDecomposition 2 1 row2SubQuads row2SubLen row2SubCheck

theorem row2Decomp_isHDecomposition :
    (cocktailGraph 2).IsHDecomposition (cycleGraph 4) row2Decomp :=
  (cocktail_row_decomp_and_weak 2 1 14 row2SubQuads row2DiffQuads row2SubLen row2DiffLen
    row2SubCheck row2AllCheck row2WeakCheck).1

theorem isWeakDecompColoring_row2Decomp : IsWeakDecompColoring row2Decomp (cocktailPsi 2) :=
  (cocktail_row_decomp_and_weak 2 1 14 row2SubQuads row2DiffQuads row2SubLen row2DiffLen
    row2SubCheck row2AllCheck row2WeakCheck).2

/-- For `t = 2`, any weak `2`-colouring of `row2DiffDecomp` agreeing with `cocktailPsi 2` on
`P₁ ∪ P₂` is forced to agree on `s₁..s₄`. -/
theorem row2_diff_forces_s {φ : Fin 8 ⊕ Fin 4 → Fin 2}
    (hweak : IsWeakDecompColoring row2DiffDecomp φ)
    (hinl : ∀ m : Fin 8, φ (.inl m) = cocktailPsi 2 (.inl m)) :
    ∀ s : Fin 4, φ (.inr s) = cocktailPsi 2 (.inr s) := by
  have hApp := mkCocktailDiffCopy_apply 2 1 14 row2SubQuads row2DiffQuads
    row2SubLen row2DiffLen row2AllCheck
  have hs1 : φ (.inr 1) = 1 := fin2_eq_one_of_ne_zero
    (force_diff_fourth row2DiffLen hApp hweak 0 (.inl 0) (.inl 1) (.inl 2) (.inr 1)
      (by decide) (hinl 0) (hinl 1) (hinl 2))
  have hs2 : φ (.inr 2) = 0 := fin2_eq_zero_of_ne_one
    (force_diff_first row2DiffLen hApp hweak 4 (.inr 2) (.inl 4) (.inr 1) (.inl 7)
      (by decide) (hinl 4) hs1 (hinl 7))
  have hs0 : φ (.inr 0) = 0 := fin2_eq_zero_of_ne_one
    (force_diff_fourth row2DiffLen hApp hweak 6 (.inl 4) (.inl 5) (.inl 6) (.inr 0)
      (by decide) (hinl 4) (hinl 5) (hinl 6))
  have hs3 : φ (.inr 3) = 1 := fin2_eq_one_of_ne_zero
    (force_diff_first row2DiffLen hApp hweak 10 (.inr 3) (.inl 0) (.inr 0) (.inl 3)
      (by decide) (hinl 0) hs0 (hinl 3))
  intro s; fin_cases s <;> first | exact hs0 | exact hs1 | exact hs2 | exact hs3

theorem row2Decomp_isAnchored : IsAnchored row2Decomp ![cocktailP1 2, cocktailP2 2] :=
  isAnchored_cocktail_of_forces isWeakDecompColoring_row2Decomp
    (fun _ hw hinl ↦ row2_diff_forces_s hw hinl)

/-! ### Table 1 Row 4 (`t = 3`, `(\overline{I_7}, \overline{I'_3})`) -/

/-- `3` inner `4`-cycles `D_3` of Table 1 Row 4 (`t = 3`). -/
def row3SubQuads : List (Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  [(0, 2, 1, 3), (0, 5, 3, 4), (2, 5, 1, 4)]

/-- `18` outer `4`-cycles `Dhat_3 \ D_3` of Table 1 Row 4 (`t = 3`). -/
def row3DiffQuads : List (Fin 14 × Fin 14 × Fin 14 × Fin 14) :=
  [ (0, 1, 2, 9), (8, 2, 10, 5), (13, 0, 12, 4), (2, 3, 4, 11),
    (10, 4, 9, 7), (3, 9, 5, 0), (4, 5, 6, 8), (9, 6, 11, 1),
    (13, 2, 12, 6), (6, 7, 0, 10), (11, 0, 8, 3), (7, 8, 1, 4),
    (1, 3, 5, 7), (2, 4, 6, 0), (1, 10, 3, 13), (5, 11, 7, 12),
    (13, 5, 2, 7), (12, 1, 6, 3) ]

private lemma row3SubLen : row3SubQuads.length = 3 := by decide
private lemma row3DiffLen : row3DiffQuads.length = 18 := by decide
private lemma row3SubCheck : checkCycleList 6 (innerAdjBool 3) row3SubQuads = true := by decide
private lemma row3AllCheck : checkCycleList 14 (cocktailAdjBool 3)
    (row3SubQuads.map (mapQuad (Fin.natAdd 8)) ++ row3DiffQuads) = true := by decide
private lemma row3WeakCheck : checkWeakColoringList
    (row3SubQuads.map (mapQuad (Fin.natAdd 8)) ++ row3DiffQuads)
    (cocktailPsi 3 ∘ finSumFinEquiv.symm) = true := by decide

/-- Inner `3` copies `D_3` for `cocktailSubGraph 3`. -/
def row3SubCopy (i : Fin 3) : Copy (cycleGraph 4) (cocktailSubGraph 3) :=
  mkCocktailSubCopy 3 3 row3SubQuads row3SubLen row3SubCheck i

/-- Inner `3`-piece `4`-cycle decomposition `D_3` of `cocktailSubGraph 3`. -/
def row3SubDecomp (i : Fin 3) : (cocktailSubGraph 3).Subgraph := (row3SubCopy i).toSubgraph

/-- Outer `18` copies `Dhat_3 \ D_3` in `cocktailGraph 3`. -/
def row3DiffCopy (j : Fin 18) : Copy (cycleGraph 4) (cocktailGraph 3) :=
  mkCocktailDiffCopy 3 3 18 row3SubQuads row3DiffQuads row3SubLen row3DiffLen row3AllCheck j

/-- Outer `18`-piece subgraph family `Dhat_3 \ D_3` of `cocktailGraph 3`. -/
def row3DiffDecomp (j : Fin 18) : (cocktailGraph 3).Subgraph := (row3DiffCopy j).toSubgraph

/-- Full Table 1 Row 4 decomposition `Dhat_3` of `cocktailGraph 3`. -/
def row3Decomp : Fin 3 ⊕ Fin 18 → (cocktailGraph 3).Subgraph :=
  Sum.elim (fun i ↦ (row3SubDecomp i).map (cocktailSubHom 3).toHom) row3DiffDecomp

theorem row3Decomp_def : row3Decomp =
    Sum.elim (fun i ↦ (row3SubDecomp i).map (cocktailSubHom 3).toHom) row3DiffDecomp := by rfl

theorem row3SubDecomp_isHDecomposition :
    (cocktailSubGraph 3).IsHDecomposition (cycleGraph 4) row3SubDecomp :=
  mkCocktailSubDecomp_isHDecomposition 3 3 row3SubQuads row3SubLen row3SubCheck

theorem row3Decomp_isHDecomposition :
    (cocktailGraph 3).IsHDecomposition (cycleGraph 4) row3Decomp :=
  (cocktail_row_decomp_and_weak 3 3 18 row3SubQuads row3DiffQuads row3SubLen row3DiffLen
    row3SubCheck row3AllCheck row3WeakCheck).1

theorem isWeakDecompColoring_row3Decomp : IsWeakDecompColoring row3Decomp (cocktailPsi 3) :=
  (cocktail_row_decomp_and_weak 3 3 18 row3SubQuads row3DiffQuads row3SubLen row3DiffLen
    row3SubCheck row3AllCheck row3WeakCheck).2

/-- For `t = 3`, any weak `2`-colouring of `row3DiffDecomp` agreeing with `cocktailPsi 3` on
`P₁ ∪ P₂` is forced to agree on `s₁..s₆`. -/
theorem row3_diff_forces_s {φ : Fin 8 ⊕ Fin 6 → Fin 2}
    (hweak : IsWeakDecompColoring row3DiffDecomp φ)
    (hinl : ∀ m : Fin 8, φ (.inl m) = cocktailPsi 3 (.inl m)) :
    ∀ s : Fin 6, φ (.inr s) = cocktailPsi 3 (.inr s) := by
  have hApp := mkCocktailDiffCopy_apply 3 3 18 row3SubQuads row3DiffQuads
    row3SubLen row3DiffLen row3AllCheck
  have hs1 : φ (.inr 1) = 1 := fin2_eq_one_of_ne_zero
    (force_diff_fourth row3DiffLen hApp hweak 0 (.inl 0) (.inl 1) (.inl 2) (.inr 1)
      (by decide) (hinl 0) (hinl 1) (hinl 2))
  have hs2 : φ (.inr 2) = 0 := fin2_eq_zero_of_ne_one
    (force_diff_first row3DiffLen hApp hweak 4 (.inr 2) (.inl 4) (.inr 1) (.inl 7)
      (by decide) (hinl 4) hs1 (hinl 7))
  have hs0 : φ (.inr 0) = 0 := fin2_eq_zero_of_ne_one
    (force_diff_fourth row3DiffLen hApp hweak 6 (.inl 4) (.inl 5) (.inl 6) (.inr 0)
      (by decide) (hinl 4) (hinl 5) (hinl 6))
  have hs3 : φ (.inr 3) = 1 := fin2_eq_one_of_ne_zero
    (force_diff_first row3DiffLen hApp hweak 10 (.inr 3) (.inl 0) (.inr 0) (.inl 3)
      (by decide) (hinl 0) hs0 (hinl 3))
  have hs5 : φ (.inr 5) = 1 := fin2_eq_one_of_ne_zero
    (force_diff_fourth row3DiffLen hApp hweak 14 (.inl 1) (.inr 2) (.inl 3) (.inr 5)
      (by decide) (hinl 1) hs2 (hinl 3))
  have hs4 : φ (.inr 4) = 0 := fin2_eq_zero_of_ne_one
    (force_diff_fourth row3DiffLen hApp hweak 15 (.inl 5) (.inr 3) (.inl 7) (.inr 4)
      (by decide) (hinl 5) hs3 (hinl 7))
  intro s
  fin_cases s <;> first | exact hs0 | exact hs1 | exact hs2 | exact hs3 | exact hs4 | exact hs5

theorem row3Decomp_isAnchored : IsAnchored row3Decomp ![cocktailP1 3, cocktailP2 3] :=
  isAnchored_cocktail_of_forces isWeakDecompColoring_row3Decomp
    (fun _ hw hinl ↦ row3_diff_forces_s hw hinl)

/-! ### Table 1 Row 5 (`t = 4`, `(\overline{I_8}, \overline{I'_4})`) -/

/-- `6` inner `4`-cycles `D_4` of Table 1 Row 5 (`t = 4`). -/
def row4SubQuads : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  [ (0, 7, 1, 6), (0, 3, 7, 5), (2, 1, 4, 6),
    (2, 5, 3, 4), (0, 2, 7, 4), (3, 1, 5, 6) ]

/-- `22` outer `4`-cycles `Dhat_4 \ D_4` of Table 1 Row 5 (`t = 4`). -/
def row4DiffQuads : List (Fin 16 × Fin 16 × Fin 16 × Fin 16) :=
  [ (0, 1, 2, 11), (8, 2, 10, 5), (13, 0, 12, 4), (2, 3, 4, 9),
    (10, 4, 11, 7), (3, 11, 5, 0), (4, 5, 6, 8), (11, 6, 9, 1),
    (13, 2, 12, 6), (6, 7, 0, 10), (9, 0, 8, 3), (7, 8, 1, 4),
    (1, 3, 5, 7), (2, 4, 6, 0), (1, 10, 3, 13), (5, 9, 7, 12),
    (15, 5, 2, 7), (14, 1, 6, 3), (15, 0, 14, 4), (15, 1, 12, 3),
    (15, 2, 14, 6), (14, 5, 13, 7) ]

private lemma row4SubLen : row4SubQuads.length = 6 := by decide
private lemma row4DiffLen : row4DiffQuads.length = 22 := by decide
private lemma row4SubCheck : checkCycleList 8 (innerAdjBool 4) row4SubQuads = true := by decide
private lemma row4AllCheck : checkCycleList 16 (cocktailAdjBool 4)
    (row4SubQuads.map (mapQuad (Fin.natAdd 8)) ++ row4DiffQuads) = true := by decide
private lemma row4WeakCheck : checkWeakColoringList
    (row4SubQuads.map (mapQuad (Fin.natAdd 8)) ++ row4DiffQuads)
    (cocktailPsi 4 ∘ finSumFinEquiv.symm) = true := by decide

/-- Inner `6` copies `D_4` for `cocktailSubGraph 4`. -/
def row4SubCopy (i : Fin 6) : Copy (cycleGraph 4) (cocktailSubGraph 4) :=
  mkCocktailSubCopy 4 6 row4SubQuads row4SubLen row4SubCheck i

/-- Inner `6`-piece `4`-cycle decomposition `D_4` of `cocktailSubGraph 4`. -/
def row4SubDecomp (i : Fin 6) : (cocktailSubGraph 4).Subgraph := (row4SubCopy i).toSubgraph

/-- Outer `22` copies `Dhat_4 \ D_4` in `cocktailGraph 4`. -/
def row4DiffCopy (j : Fin 22) : Copy (cycleGraph 4) (cocktailGraph 4) :=
  mkCocktailDiffCopy 4 6 22 row4SubQuads row4DiffQuads row4SubLen row4DiffLen row4AllCheck j

/-- Outer `22`-piece subgraph family `Dhat_4 \ D_4` of `cocktailGraph 4`. -/
def row4DiffDecomp (j : Fin 22) : (cocktailGraph 4).Subgraph := (row4DiffCopy j).toSubgraph

/-- Full Table 1 Row 5 decomposition `Dhat_4` of `cocktailGraph 4`. -/
def row4Decomp : Fin 6 ⊕ Fin 22 → (cocktailGraph 4).Subgraph :=
  Sum.elim (fun i ↦ (row4SubDecomp i).map (cocktailSubHom 4).toHom) row4DiffDecomp

theorem row4Decomp_def : row4Decomp =
    Sum.elim (fun i ↦ (row4SubDecomp i).map (cocktailSubHom 4).toHom) row4DiffDecomp := by rfl

theorem row4SubDecomp_def (i : Fin 6) : row4SubDecomp i = (row4SubCopy i).toSubgraph := by rfl

theorem row4DiffDecomp_def (j : Fin 22) : row4DiffDecomp j = (row4DiffCopy j).toSubgraph := by rfl

theorem row4SubDecomp_isHDecomposition :
    (cocktailSubGraph 4).IsHDecomposition (cycleGraph 4) row4SubDecomp :=
  mkCocktailSubDecomp_isHDecomposition 4 6 row4SubQuads row4SubLen row4SubCheck

theorem row4Decomp_isHDecomposition :
    (cocktailGraph 4).IsHDecomposition (cycleGraph 4) row4Decomp :=
  (cocktail_row_decomp_and_weak 4 6 22 row4SubQuads row4DiffQuads row4SubLen row4DiffLen
    row4SubCheck row4AllCheck row4WeakCheck).1

theorem isWeakDecompColoring_row4Decomp : IsWeakDecompColoring row4Decomp (cocktailPsi 4) :=
  (cocktail_row_decomp_and_weak 4 6 22 row4SubQuads row4DiffQuads row4SubLen row4DiffLen
    row4SubCheck row4AllCheck row4WeakCheck).2

theorem row4DiffCopy_apply (j : Fin 22) (k : Fin 4) :
    row4DiffCopy j k =
      finSumFinEquiv.symm (quadToFun (row4DiffQuads[j.val]'(by rw [row4DiffLen]; exact j.isLt))
        k) :=
  mkCocktailDiffCopy_apply 4 6 22 row4SubQuads row4DiffQuads row4SubLen row4DiffLen
    row4AllCheck j k

/-- Critical key-cycle forcing lemma for `t = 4`: any weak `2`-colouring `φ` of the `22` outer
cycles `row4DiffDecomp` (`Dhat_4 \ D_4`) that assigns `aᵢ ↦ 0` and `bᵢ ↦ 1` necessarily forces
`s_{2j} ↦ 0` and `s_{2j+1} ↦ 1` on `Fin 8`. -/
theorem row4_diff_forces_s {φ : Fin 8 ⊕ Fin 8 → Fin 2}
    (hweak : IsWeakDecompColoring row4DiffDecomp φ)
    (hinl : ∀ m : Fin 8, φ (.inl m) = cocktailPsi 4 (.inl m)) :
    ∀ s : Fin 8, φ (.inr s) = cocktailPsi 4 (.inr s) := by
  have hs3 : φ (.inr 3) = 1 := fin2_eq_one_of_ne_zero
    (force_diff_fourth row4DiffLen row4DiffCopy_apply hweak 0 (.inl 0) (.inl 1) (.inl 2)
      (.inr 3) (by decide) (hinl 0) (hinl 1) (hinl 2))
  have hs2 : φ (.inr 2) = 0 := fin2_eq_zero_of_ne_one
    (force_diff_first row4DiffLen row4DiffCopy_apply hweak 4 (.inr 2) (.inl 4) (.inr 3)
      (.inl 7) (by decide) (hinl 4) hs3 (hinl 7))
  have hs0 : φ (.inr 0) = 0 := fin2_eq_zero_of_ne_one
    (force_diff_fourth row4DiffLen row4DiffCopy_apply hweak 6 (.inl 4) (.inl 5) (.inl 6)
      (.inr 0) (by decide) (hinl 4) (hinl 5) (hinl 6))
  have hs1 : φ (.inr 1) = 1 := fin2_eq_one_of_ne_zero
    (force_diff_first row4DiffLen row4DiffCopy_apply hweak 10 (.inr 1) (.inl 0) (.inr 0)
      (.inl 3) (by decide) (hinl 0) hs0 (hinl 3))
  have hs5 : φ (.inr 5) = 1 := fin2_eq_one_of_ne_zero
    (force_diff_fourth row4DiffLen row4DiffCopy_apply hweak 14 (.inl 1) (.inr 2) (.inl 3)
      (.inr 5) (by decide) (hinl 1) hs2 (hinl 3))
  have hs4 : φ (.inr 4) = 0 := fin2_eq_zero_of_ne_one
    (force_diff_fourth row4DiffLen row4DiffCopy_apply hweak 15 (.inl 5) (.inr 1) (.inl 7)
      (.inr 4) (by decide) (hinl 5) hs1 (hinl 7))
  have hs7 : φ (.inr 7) = 1 := fin2_eq_one_of_ne_zero
    (force_diff_first row4DiffLen row4DiffCopy_apply hweak 19 (.inr 7) (.inl 1) (.inr 4)
      (.inl 3) (by decide) (hinl 1) hs4 (hinl 3))
  have hs6 : φ (.inr 6) = 0 := fin2_eq_zero_of_ne_one
    (force_diff_first row4DiffLen row4DiffCopy_apply hweak 21 (.inr 6) (.inl 5) (.inr 5)
      (.inl 7) (by decide) (hinl 5) hs5 (hinl 7))
  intro s
  fin_cases s <;>
    first | exact hs0 | exact hs1 | exact hs2 | exact hs3
          | exact hs4 | exact hs5 | exact hs6 | exact hs7

/-- Explicit `(ha : aᵢ ↦ 0)` / `(hb : bᵢ ↦ 1)` form of `row4_diff_forces_s`. -/
theorem row4_diff_forces_s' {φ : Fin 8 ⊕ Fin 8 → Fin 2}
    (hweak : IsWeakDecompColoring row4DiffDecomp φ)
    (ha : ∀ m : Fin 4, φ (.inl (m.castAdd 4)) = 0)
    (hb : ∀ m : Fin 4, φ (.inl (Fin.natAdd 4 m)) = 1) :
    ∀ s : Fin 8, φ (.inr s) = cocktailPsi 4 (.inr s) := by
  refine row4_diff_forces_s hweak fun m ↦ ?_
  by_cases hm : m.val < 4
  · have hm' : m = Fin.castAdd 4 ⟨m.val, hm⟩ := by ext; rfl
    have hpsi : cocktailPsi 4 (.inl m) = 0 := by rw [cocktailPsi_inl]; simp [hm]
    rw [hpsi, hm']; exact ha ⟨m.val, hm⟩
  · have hm' : m = Fin.natAdd 4 (⟨m.val - 4, by have := m.isLt; omega⟩ : Fin 4) := by
      ext; simp; omega
    have hpsi : cocktailPsi 4 (.inl m) = 1 := by rw [cocktailPsi_inl]; simp [hm]
    rw [hpsi, hm']; exact hb (⟨m.val - 4, by have := m.isLt; omega⟩ : Fin 4)

theorem row4Decomp_isAnchored : IsAnchored row4Decomp ![cocktailP1 4, cocktailP2 4] :=
  isAnchored_cocktail_of_forces isWeakDecompColoring_row4Decomp
    (fun _ hw hinl ↦ row4_diff_forces_s hw hinl)

end Table1Rows

end Papers.arxiv_2605_14804
