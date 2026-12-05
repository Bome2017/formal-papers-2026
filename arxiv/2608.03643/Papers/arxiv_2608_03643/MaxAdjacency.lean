module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam D. W. Clay, Tibor Jordán, "Removable
   trees and matchings in $k$-connected and $k$-edge-connected graphs", arXiv:2608.03643v1,
   https://arxiv.org/abs/2608.03643. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03643.Defs

/-!
# Section 2: Maximum Adjacency Orderings of Graphs (`arXiv:2608.03643v1`)

This module formalizes Section 2 of Clay and Jordán, *Removable trees and matchings in
$k$-connected and $k$-edge-connected graphs* (`arXiv:2608.03643v1`):

1. **Existence of MA orderings extending an initial clique prefix, an initial vertex or edge,
   or minimizing the position of a target vertex** (Section 2, Section 3 p. 5, Section 4 p. 11).
2. **Left-neighbor ranks, back-degree identities, residual graphs $G - E_w$, and isolation of
   the first $w$ vertices** (Section 2 p. 4, Section 3 p. 5).
3. **Acyclicity and maximal forest property of the forest of an ordering $F$ and iterated
   forests $F_r$** (Section 2, p. 4).
4. **Leaf properties in $F_r$ and forest edge-exchange lemmas** (Section 2 Lemma 2.2,
   Section 3 p. 8, Section 4 p. 11, Section 5 pp. 12–13).
5. **Lemma 2.1, Lemma 2.2, and local
   $k$-(edge-)connectivity certificates** (Section 2 pp. 4–5, Section 3 p. 8).
-/

public section

namespace Papers.arxiv_2608_03643

open Finset SimpleGraph

variable {V : Type*}

/-! ### 1. Prefix Set Degrees and Existence of MA Orderings -/

/-- The degree of `v i` into the prefix `prefixFinset v m` equals the number of indices `k < m`
such that `v k` is adjacent to `v i` in `G`. -/
theorem setDegree_prefixFinset_eq_card_filter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (v : Fin n ≃ V) (i : Fin n) (m : ℕ) :
    setDegree G (v i) (prefixFinset v m) =
      #(Finset.univ.filter fun k : Fin n ↦ k.val < m ∧ G.Adj (v k) (v i)) := by
  rw [setDegree_def]
  have hmap : (Finset.univ.filter fun k : Fin n ↦ k.val < m ∧ G.Adj (v k) (v i)).map
      v.toEmbedding = G.neighborFinset (v i) ∩ prefixFinset v m := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply, mem_inter,
      mem_neighborFinset, mem_prefixFinset_iff]
    exact ⟨fun ⟨k, ⟨hkm, hadj⟩, hkx⟩ ↦ hkx ▸ by simpa [hadj.symm] using hkm,
      fun ⟨hadj, hkm⟩ ↦ ⟨v.symm x, ⟨hkm, by simpa using hadj.symm⟩, v.apply_symm_apply x⟩⟩
  rw [← hmap, card_map]

@[simp]
theorem backDegree_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (v : Fin n ≃ V) (h0 : 0 < n) :
    backDegree G v ⟨0, h0⟩ = 0 := by
  simp [backDegree_def]

/-- Every injective prefix `f₀ : Fin q ↪ V` whose vertices are pairwise adjacent in `G` extends
to a maximum adjacency ordering `v : Fin (Fintype.card V) ≃ V` of `G`. -/
theorem exists_isMAOrdering_extending_embedding [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {q : ℕ} (f₀ : Fin q ↪ V)
    (hclique : ∀ a b : Fin q, a < b → G.Adj (f₀ a) (f₀ b)) :
    ∃ v : Fin (Fintype.card V) ≃ V,
      IsMAOrdering G v ∧
      ∀ a : Fin q, v ⟨a.val, lt_of_lt_of_le a.isLt (Fintype.card_fin q ▸
        Fintype.card_le_of_embedding f₀)⟩ = f₀ a := by
  classical
  have hqn : q ≤ Fintype.card V := Fintype.card_fin q ▸ Fintype.card_le_of_embedding f₀
  let embP : ∀ {k : ℕ}, (Fin k ↪ V) → ℕ → Finset V := fun {k} f m ↦
    (Finset.univ.filter fun i : Fin k ↦ i.val < m).map f
  have hstep : ∀ d : ℕ, q + d ≤ Fintype.card V →
      ∃ f : Fin (q + d) ↪ V,
        (∀ a : Fin q, f ⟨a.val, lt_of_lt_of_le a.isLt (Nat.le_add_right q d)⟩ = f₀ a) ∧
        ∀ (i : Fin (q + d)), 0 < i.val → ∀ z ∉ embP f i.val,
          setDegree G z (embP f i.val) ≤ setDegree G (f i) (embP f i.val) := by
    intro d
    induction d with
    | zero =>
      intro _
      let f : Fin (q + 0) ↪ V := f₀
      refine ⟨f, fun _ ↦ rfl, fun i _ z _ ↦ ?_⟩
      have hsub : embP f i.val ⊆ G.neighborFinset (f i) := by
        intro u hu
        simp only [embP, mem_map, mem_filter, mem_univ, true_and] at hu
        rcases hu with ⟨a, hai, rfl⟩
        exact (mem_neighborFinset G (f₀ i) (f₀ a)).mpr (hclique a i hai).symm
      have heq : setDegree G (f i) (embP f i.val) = #(embP f i.val) := by
        rw [setDegree_def, inter_eq_right.mpr hsub]
      rw [heq]
      exact setDegree_le_card G z (embP f i.val)
    | succ d ih =>
      intro hd_le
      obtain ⟨f, hf₀, hfinv⟩ := ih (by omega)
      let W : Finset V := Finset.univ.map f
      have hrem : (Finset.univ \ W).Nonempty := sdiff_nonempty.mpr fun hsub ↦ by
        have hcard := card_le_card hsub
        simp only [W, card_univ, card_map, Fintype.card_fin] at hcard; omega
      obtain ⟨x, hx_mem, hxmax⟩ :=
        Finset.exists_max_image (Finset.univ \ W) (fun z ↦ setDegree G z W) hrem
      have hxW : x ∉ W := (mem_sdiff.mp hx_mem).2
      let gFun : Fin (q + (d + 1)) → V := fun a ↦ if ha : a.val < q + d then f ⟨a.val, ha⟩ else x
      have hgi : Function.Injective gFun := fun a b hab ↦ by
        by_cases ha : a.val < q + d <;> by_cases hb : b.val < q + d <;>
          simp only [gFun, ha, hb, ↓reduceDIte] at hab
        · exact Fin.ext (congrArg (Fin.val : Fin (q + d) → ℕ) (f.injective hab))
        · exact absurd (hab ▸ mem_map.mpr ⟨⟨a.val, ha⟩, mem_univ _, rfl⟩) hxW
        · exact absurd (hab.symm ▸ mem_map.mpr ⟨⟨b.val, hb⟩, mem_univ _, rfl⟩) hxW
        · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
      let g : Fin (q + (d + 1)) ↪ V := ⟨gFun, hgi⟩
      have hpref : ∀ m ≤ q + d, embP g m = embP f m := fun m hm ↦ by
        ext u; simp only [embP, mem_map, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨a, ha, hga⟩ ↦ ⟨⟨a.val, lt_of_lt_of_le ha hm⟩, ha,
            by simpa [g, gFun, lt_of_lt_of_le ha hm] using hga⟩,
          fun ⟨i, hi, hfi⟩ ↦ ⟨⟨i.val, by omega⟩, hi, by simpa [g, gFun, i.isLt] using hfi⟩⟩
      refine ⟨g, fun a ↦ ?_, fun i hi z hz ↦ ?_⟩
      · have hak : a.val < q + d := lt_of_lt_of_le a.isLt (Nat.le_add_right q d)
        simpa [g, gFun, hak] using hf₀ a
      · by_cases hik : i.val < q + d
        · rw [hpref i.val (le_of_lt hik)] at hz ⊢
          simpa [g, gFun, hik] using hfinv ⟨i.val, hik⟩ hi z hz
        · have hik_eq : i.val = q + d := by have := i.isLt; omega
          have hpk : embP f (q + d) = W := by
            ext u; simp only [embP, W, mem_map, mem_filter, mem_univ, true_and]
            exact ⟨fun ⟨a, _, hfa⟩ ↦ ⟨a, hfa⟩, fun ⟨a, hfa⟩ ↦ ⟨a, a.isLt, hfa⟩⟩
          have hgW : embP g i.val = W := by rw [hik_eq, hpref (q + d) le_rfl, hpk]
          rw [hgW] at hz ⊢
          simpa [g, gFun, hik] using hxmax z (mem_sdiff.mpr ⟨mem_univ z, hz⟩)
  obtain ⟨f, hf₀, hfinv⟩ := hstep (Fintype.card V - q) (by omega)
  have hlen : q + (Fintype.card V - q) = Fintype.card V := Nat.add_sub_of_le hqn
  let f' : Fin (Fintype.card V) ↪ V := (finCongr hlen).symm.toEmbedding.trans f
  let v : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f'
    ((Fintype.bijective_iff_injective_and_card f').mpr ⟨f'.injective, Fintype.card_fin _⟩)
  have hpeq : ∀ m, prefixFinset v m = embP f m := fun m ↦ by
    ext u; simp only [prefixFinset_def, embP, mem_map, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨i, hi, hvi⟩ ↦ ⟨⟨i.val, by omega⟩, hi, hvi⟩,
      fun ⟨i, hi, hfi⟩ ↦ ⟨⟨i.val, by omega⟩, hi, hfi⟩⟩
  refine ⟨v, isMAOrdering_iff.mpr fun i j hi hij ↦ ?_, fun a ↦ hf₀ a⟩
  rw [hpeq i.val]
  refine hfinv ⟨i.val, by omega⟩ hi (v j) ?_
  rw [← hpeq i.val, mem_prefixFinset_iff, Equiv.symm_apply_apply]
  exact not_lt.mpr hij

/-- Given any clique `K : Finset V` in `G`, there exists a maximum adjacency ordering
`v : Fin (Fintype.card V) ≃ V` of `G` whose first `#K` vertices form `K`. -/
theorem exists_isMAOrdering_extending_clique [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) (hK : G.IsClique (K : Set V)) :
    ∃ v : Fin (Fintype.card V) ≃ V,
      IsMAOrdering G v ∧ prefixFinset v #K = K := by
  let e : Fin #K ≃ K := K.equivFin.symm
  let f₀ : Fin #K ↪ V := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ K))
  have hclique : ∀ a b : Fin #K, a < b → G.Adj (f₀ a) (f₀ b) := fun a b hab ↦
    hK (e a).2 (e b).2 (by simpa [f₀] using f₀.injective.ne hab.ne)
  obtain ⟨v, hv, hpref⟩ := exists_isMAOrdering_extending_embedding G f₀ hclique
  refine ⟨v, hv, ?_⟩
  ext x
  simp only [prefixFinset_def, mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
  refine ⟨fun ⟨i, hi, hvi⟩ ↦ hvi ▸ hpref ⟨i.val, hi⟩ ▸ (e ⟨i.val, hi⟩).2, fun hx ↦ ?_⟩
  let a : Fin #K := e.symm ⟨x, hx⟩
  refine ⟨⟨a.val, lt_of_lt_of_le a.isLt (card_le_univ K)⟩, a.isLt, ?_⟩
  rw [hpref a]
  change (e (e.symm ⟨x, hx⟩)).val = x
  simp

/-- For any vertex `x : V`, there exists a maximum adjacency ordering of `G` starting with `x`. -/
theorem exists_isMAOrdering_starting_with [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    ∃ v : Fin (Fintype.card V) ≃ V,
      IsMAOrdering G v ∧ v ⟨0, Fintype.card_pos_iff.mpr ⟨x⟩⟩ = x := by
  let f₀ : Fin 1 ↪ V := ⟨fun _ ↦ x, fun _ _ _ ↦ Fin.ext (by omega)⟩
  obtain ⟨v, hv, h0⟩ := exists_isMAOrdering_extending_embedding G f₀
    (fun _ _ hab ↦ absurd hab (by omega))
  exact ⟨v, hv, h0 ⟨0, Nat.zero_lt_one⟩⟩

/-- For any edge `G.Adj x y`, there exists a maximum adjacency ordering of `G` starting with
`v₀ = x` and `v₁ = y`. -/
theorem exists_isMAOrdering_starting_with_edge [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y) :
    ∃ (v : Fin (Fintype.card V) ≃ V) (h2 : 2 ≤ Fintype.card V),
      IsMAOrdering G v ∧
      v ⟨0, lt_of_lt_of_le Nat.zero_lt_two h2⟩ = x ∧
      v ⟨1, lt_of_lt_of_le Nat.one_lt_two h2⟩ = y := by
  let fFun : Fin 2 → V := fun i ↦ if i.val = 0 then x else y
  have hfi : Function.Injective fFun := fun a b hab ↦ by
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
      simp only [fFun, ha, hb, ↓reduceIte] at hab
    · exact Fin.ext (by omega)
    · exact absurd hab hxy.ne
    · exact absurd hab.symm hxy.ne
    · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
  let f₀ : Fin 2 ↪ V := ⟨fFun, hfi⟩
  have h2 : 2 ≤ Fintype.card V := Fintype.card_fin 2 ▸ Fintype.card_le_of_embedding f₀
  obtain ⟨v, hv, hpref⟩ := exists_isMAOrdering_extending_embedding G f₀ (fun a b hab ↦ by
    have ha : f₀ a = x :=
      ite_eq_left_iff.mpr fun h ↦ absurd (by have := a.isLt; have := b.isLt; omega) h
    have hb : f₀ b = y :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (by have := a.isLt; have := b.isLt; omega)
    rw [ha, hb]; exact hxy)
  exact ⟨v, h2, hv, hpref ⟨0, Nat.zero_lt_two⟩, hpref ⟨1, Nat.one_lt_two⟩⟩

/-- For any vertices `x y : V`, there exists a maximum adjacency ordering of `G` starting with `x`
in which `y` appears as early as possible (Section 4, proof of Theorem 1.4, p. 11). -/
theorem exists_isMAOrdering_starting_with_earliest [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    ∃ v : Fin (Fintype.card V) ≃ V,
      IsMAOrdering G v ∧
      v ⟨0, Fintype.card_pos_iff.mpr ⟨x⟩⟩ = x ∧
      ∀ v' : Fin (Fintype.card V) ≃ V,
        IsMAOrdering G v' → v' ⟨0, Fintype.card_pos_iff.mpr ⟨x⟩⟩ = x →
        v.symm y ≤ v'.symm y := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  let S : Finset (Fin (Fintype.card V) ≃ V) :=
    Finset.univ.filter fun v ↦ IsMAOrdering G v ∧ v ⟨0, hpos⟩ = x
  obtain ⟨v₀, hv₀, hx₀⟩ := exists_isMAOrdering_starting_with G x
  have hSne : S.Nonempty := ⟨v₀, mem_filter.mpr ⟨mem_univ _, hv₀, hx₀⟩⟩
  obtain ⟨v, hvS, hmin⟩ := Finset.exists_min_image S (fun v ↦ v.symm y) hSne
  rcases (mem_filter.mp hvS).2 with ⟨hv, hvx⟩
  exact ⟨v, hv, hvx, fun v' hv' hvx' ↦ hmin v' (mem_filter.mpr ⟨mem_univ _, hv', hvx'⟩)⟩

/-- If an MA ordering `v : Fin n ≃ V` satisfies
`setDegree G (v ⟨n - 1, _⟩) (prefixFinset v (n - 2)) = backDegree G v ⟨n - 2, _⟩`, then swapping
the last two vertices yields another MA ordering of `G`. -/
theorem isMAOrdering_swap_penultimate_last [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 2 ≤ n) {v : Fin n ≃ V}
    (hv : IsMAOrdering G v)
    (heq : setDegree G (v ⟨n - 1, by omega⟩) (prefixFinset v (n - 2)) =
      backDegree G v ⟨n - 2, by omega⟩) :
    IsMAOrdering G ((Equiv.swap (⟨n - 2, by omega⟩ : Fin n) ⟨n - 1, by omega⟩).trans v) := by
  let p : Fin n := ⟨n - 2, by omega⟩
  let q : Fin n := ⟨n - 1, by omega⟩
  have hp_val : p.val = n - 2 := rfl
  have hq_val : q.val = n - 1 := rfl
  let σ : Fin n ≃ Fin n := Equiv.swap p q
  let v' : Fin n ≃ V := σ.trans v
  have hlt_p : ∀ k : Fin n, k.val < n - 2 → σ k = k := fun k hk ↦
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
  have hpref : ∀ m ≤ n - 2, prefixFinset v' m = prefixFinset v m := fun m hm ↦ by
    ext u
    simp only [mem_prefixFinset_iff, v', Equiv.symm_trans_apply, σ, Equiv.symm_swap]
    exact ⟨fun h ↦ by
        have hσ : σ (σ (v.symm u)) = σ (v.symm u) := hlt_p _ (lt_of_lt_of_le h hm)
        rw [Equiv.swap_apply_self] at hσ
        rwa [hσ],
      fun h ↦ by rw [hlt_p _ (lt_of_lt_of_le h hm)]; exact h⟩
  rw [isMAOrdering_iff] at hv ⊢
  intro i j hi hij
  by_cases hi_lt : i.val < n - 2
  · have hσi : σ i = i := hlt_p i hi_lt
    have hij' : i ≤ σ j := by
      by_cases hjp : j = p
      · subst hjp; simp only [σ, Equiv.swap_apply_left, Fin.le_iff_val_le_val]; omega
      · by_cases hjq : j = q
        · subst hjq; simp only [σ, Equiv.swap_apply_right, Fin.le_iff_val_le_val]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hjp hjq]; exact hij
    rw [hpref i.val (by omega)]
    change setDegree G (v (σ j)) (prefixFinset v i.val) ≤
      setDegree G (v (σ i)) (prefixFinset v i.val)
    rw [hσi]
    exact hv i (σ j) hi hij'
  · by_cases hi_eq : i.val = n - 2
    · have hip : i = p := Fin.ext hi_eq
      subst hip
      rw [hpref p.val le_rfl]
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hjq : j = q := Fin.ext (by have := j.isLt; have : p.val < j.val := hlt; omega)
        subst hjq
        change setDegree G (v (σ q)) (prefixFinset v (n - 2)) ≤
          setDegree G (v (σ p)) (prefixFinset v (n - 2))
        simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
        rw [heq, backDegree_def]
    · have hiq : i = q := Fin.ext (by have := i.isLt; omega)
      subst hiq
      have hjq : j = q := Fin.ext (by have := j.isLt; have : q.val ≤ j.val := hij; omega)
      subst hjq
      exact le_rfl

/-- If `v` is an MA ordering starting with `x` in which `y` appears as early as possible, and `y`
is the last vertex `v ⟨n - 1, _⟩` with `3 ≤ n`, then the back-degree of `v ⟨n - 2, _⟩` is strictly
greater than `setDegree G y (prefixFinset v (n - 2))` (Section 4, proof of Theorem 1.4, p. 11). -/
theorem lt_backDegree_penultimate_of_earliest_last [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (hn : 3 ≤ Fintype.card V) {v : Fin (Fintype.card V) ≃ V}
    (hv : IsMAOrdering G v) (hvx : v ⟨0, by omega⟩ = x)
    (hearliest : ∀ v' : Fin (Fintype.card V) ≃ V,
      IsMAOrdering G v' → v' ⟨0, by omega⟩ = x → v.symm y ≤ v'.symm y)
    (hlast : v ⟨Fintype.card V - 1, by omega⟩ = y) :
    setDegree G y (prefixFinset v (Fintype.card V - 2)) <
      backDegree G v ⟨Fintype.card V - 2, by omega⟩ := by
  let p : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  let q : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have hle : setDegree G y (prefixFinset v p.val) ≤ backDegree G v p := by
    rw [← hlast, backDegree_def]
    exact isMAOrdering_iff.mp hv p q (by simp [p]; omega) (by simp [p, q]; omega)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have heq' : setDegree G (v q) (prefixFinset v (Fintype.card V - 2)) = backDegree G v p := by
    rwa [hlast]
  let v' := (Equiv.swap p q).trans v
  have hv' : IsMAOrdering G v' := isMAOrdering_swap_penultimate_last (by omega) hv heq'
  have hv'x : v' ⟨0, by omega⟩ = x := by
    change v (Equiv.swap p q ⟨0, by omega⟩) = x
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp [p]; omega))
      (Fin.ne_of_val_ne (by simp [q]; omega)), hvx]
  have hmin := hearliest v' hv' hv'x
  have hsymm_v : v.symm y = q := v.symm_apply_eq.mpr hlast.symm
  have hsymm_v' : v'.symm y = p := by
    change (Equiv.swap p q).symm (v.symm y) = p
    rw [hsymm_v, Equiv.symm_swap, Equiv.swap_apply_right]
  rw [hsymm_v, hsymm_v'] at hmin
  change Fintype.card V - 1 ≤ Fintype.card V - 2 at hmin
  omega

/-! ### 2. Left-Neighbor Rank, Residual Graphs, Iterated Forests, and Back-Degrees -/

/-- The rank of a left neighbor `v j` of `v i` in `G`: the number of neighbors `v k` of `v i` in
`G` with `k < j`. -/
def leftNeighborRank (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (v : Fin n ≃ V) (i j : Fin n) : ℕ :=
  #(Finset.univ.filter fun k : Fin n ↦ k < j ∧ G.Adj (v k) (v i))

theorem leftNeighborRank_def (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (v : Fin n ≃ V) (i j : Fin n) :
    leftNeighborRank G v i j =
      #(Finset.univ.filter fun k : Fin n ↦ k < j ∧ G.Adj (v k) (v i)) := by
  rfl

theorem leftNeighborRank_eq_setDegree_prefixFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (v : Fin n ≃ V) (i j : Fin n) :
    leftNeighborRank G v i j = setDegree G (v i) (prefixFinset v j.val) :=
  (setDegree_prefixFinset_eq_card_filter G v i j.val).symm

theorem leftNeighborRank_self_eq_backDegree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (v : Fin n ≃ V) (i : Fin n) :
    leftNeighborRank G v i i = backDegree G v i := by
  rw [leftNeighborRank_eq_setDegree_prefixFinset, backDegree_def]

theorem leftNeighborRank_le_val (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (v : Fin n ≃ V) (i j : Fin n) :
    leftNeighborRank G v i j ≤ j.val := by
  classical
  let _ : Fintype V := Fintype.ofEquiv (Fin n) v
  rw [leftNeighborRank_eq_setDegree_prefixFinset]
  exact (setDegree_le_card G (v i) (prefixFinset v j.val)).trans
    (by rw [card_prefixFinset v j.isLt.le])

theorem leftNeighborRank_lt_of_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (v : Fin n ≃ V) {i j₁ j₂ : Fin n} (h12 : j₁ < j₂) (hadj : G.Adj (v j₁) (v i)) :
    leftNeighborRank G v i j₁ < leftNeighborRank G v i j₂ := by
  refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact ⟨hk.1.trans h12, hk.2⟩
  · have hmem : j₁ ∈ Finset.univ.filter (fun k : Fin n ↦ k < j₁ ∧ G.Adj (v k) (v i)) :=
      hsub (mem_filter.mpr ⟨mem_univ _, h12, hadj⟩)
    exact (mem_filter.mp hmem).2.1.false

private theorem exists_leftNeighborRank_eq_of_lt
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (v : Fin n ≃ V)
    {i j : Fin n} {w : ℕ} (hw : w < leftNeighborRank G v i j) :
    ∃ k : Fin n, k < j ∧ G.Adj (v k) (v i) ∧ w ≤ leftNeighborRank G v i k := by
  let S := Finset.univ.filter fun k : Fin n ↦ k < j ∧ G.Adj (v k) (v i)
  have hSne : S.Nonempty := card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le w) hw)
  let k₀ := S.max' hSne
  rcases (mem_filter.mp (max'_mem S hSne)).2 with ⟨hk₀_lt, hk₀_adj⟩
  have hS_eq : S = insert k₀ (Finset.univ.filter fun k : Fin n ↦ k < k₀ ∧ G.Adj (v k) (v i)) := by
    ext k
    simp only [S, mem_insert, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hkj, hkadj⟩
      rcases eq_or_lt_of_le (le_max' S k (mem_filter.mpr ⟨mem_univ _, hkj, hkadj⟩)) with heq | hlt
      · exact Or.inl heq
      · exact Or.inr ⟨hlt, hkadj⟩
    · rintro (rfl | ⟨hkk₀, hkadj⟩)
      · exact ⟨hk₀_lt, hk₀_adj⟩
      · exact ⟨hkk₀.trans hk₀_lt, hkadj⟩
  have hcard : leftNeighborRank G v i j = leftNeighborRank G v i k₀ + 1 := by
    change #S = _
    rw [hS_eq, card_insert_of_notMem (by simp)]
    rfl
  exact ⟨k₀, hk₀_lt, hk₀_adj, by omega⟩

/-- Characterization of adjacency in `maResidualGraph G v w` and `iteratedOrderingForest G v w`
via `leftNeighborRank`. -/
theorem maResidualGraph_and_iteratedOrderingForest_adj_of_lt
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (v : Fin n ≃ V) (w : ℕ) :
    (∀ {j i : Fin n}, j < i →
      ((maResidualGraph G v w).Adj (v j) (v i) ↔
        G.Adj (v j) (v i) ∧ w ≤ leftNeighborRank G v i j)) ∧
    (∀ {j i : Fin n}, j < i →
      ((iteratedOrderingForest G v w).Adj (v j) (v i) ↔
        G.Adj (v j) (v i) ∧ leftNeighborRank G v i j = w)) := by
  induction w with
  | zero =>
    refine ⟨fun _ ↦ by simp, fun {j i} hji ↦ ?_⟩
    rw [iteratedOrderingForest_zero, orderingForest_adj_of_lt G v hji]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h k hkj hkadj ↦ ?_⟩
    · by_contra hne
      obtain ⟨k, hkj, hkadj, _⟩ :=
        exists_leftNeighborRank_eq_of_lt G v (Nat.pos_of_ne_zero hne)
      exact h k hkj hkadj
    · have hlt := leftNeighborRank_lt_of_lt G v hkj hkadj
      omega
  | succ w ih =>
    rcases ih with ⟨ih_res, ih_for⟩
    have hres_succ : ∀ {j i : Fin n}, j < i →
        ((maResidualGraph G v (w + 1)).Adj (v j) (v i) ↔
          G.Adj (v j) (v i) ∧ w + 1 ≤ leftNeighborRank G v i j) := by
      intro j i hji
      rw [maResidualGraph_succ, sdiff_adj, ih_res hji, ← iteratedOrderingForest_def, ih_for hji]
      exact ⟨fun ⟨⟨hadj, hle⟩, hnot⟩ ↦ ⟨hadj,
          by have : leftNeighborRank G v i j ≠ w := fun heq ↦ hnot ⟨hadj, heq⟩; omega⟩,
        fun ⟨hadj, hle⟩ ↦ ⟨⟨hadj, by omega⟩, fun ⟨_, heq⟩ ↦ by omega⟩⟩
    refine ⟨hres_succ, fun {j i} hji ↦ ?_⟩
    rw [iteratedOrderingForest_def, orderingForest_adj_of_lt _ v hji, hres_succ hji]
    refine ⟨fun ⟨⟨hadj, hle⟩, hmin⟩ ↦ ⟨hadj, ?_⟩, fun ⟨hadj, heq⟩ ↦ ⟨⟨hadj, by omega⟩, ?_⟩⟩
    · by_contra hne
      have hgt : w + 1 < leftNeighborRank G v i j := lt_of_le_of_ne hle (Ne.symm hne)
      obtain ⟨k, hkj, hkadj, hkle⟩ := exists_leftNeighborRank_eq_of_lt G v hgt
      exact hmin k hkj ((hres_succ (hkj.trans hji)).mpr ⟨hkadj, hkle⟩)
    · intro k hkj hres_k
      rcases (hres_succ (hkj.trans hji)).mp hres_k with ⟨hkadj, hkle⟩
      have hlt := leftNeighborRank_lt_of_lt G v hkj hkadj
      omega

theorem maResidualGraph_adj_of_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (v : Fin n ≃ V) (w : ℕ) {j i : Fin n} (hji : j < i) :
    (maResidualGraph G v w).Adj (v j) (v i) ↔
      G.Adj (v j) (v i) ∧ w ≤ leftNeighborRank G v i j :=
  (maResidualGraph_and_iteratedOrderingForest_adj_of_lt G v w).1 hji

theorem iteratedOrderingForest_adj_of_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (v : Fin n ≃ V) (w : ℕ) {j i : Fin n} (hji : j < i) :
    (iteratedOrderingForest G v w).Adj (v j) (v i) ↔
      G.Adj (v j) (v i) ∧ leftNeighborRank G v i j = w :=
  (maResidualGraph_and_iteratedOrderingForest_adj_of_lt G v w).2 hji

theorem maSpanningSubgraph_adj_of_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (v : Fin n ≃ V) (w : ℕ) {j i : Fin n} (hji : j < i) :
    (maSpanningSubgraph G v w).Adj (v j) (v i) ↔
      G.Adj (v j) (v i) ∧ leftNeighborRank G v i j < w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [maSpanningSubgraph_succ, sup_adj, ih, iteratedOrderingForest_adj_of_lt G v w hji]
    exact ⟨fun h ↦ h.elim (fun ⟨hadj, hlt⟩ ↦ ⟨hadj, by omega⟩)
        (fun ⟨hadj, heq⟩ ↦ ⟨hadj, by omega⟩),
      fun ⟨hadj, hlt⟩ ↦ (lt_or_eq_of_le (Nat.le_of_lt_succ hlt)).elim
        (fun h ↦ Or.inl ⟨hadj, h⟩) (fun h ↦ Or.inr ⟨hadj, h⟩)⟩

/-- `maResidualGraph G v w` is the complement of `maSpanningSubgraph G v w` in `G`. -/
theorem maResidualGraph_eq_sdiff_maSpanningSubgraph
    (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) (w : ℕ) :
    maResidualGraph G v w = G \ maSpanningSubgraph G v w := by
  classical
  ext x y
  rcases lt_trichotomy (v.symm x) (v.symm y) with hlt | heq | hgt
  · rw [← v.apply_symm_apply x, ← v.apply_symm_apply y, sdiff_adj,
      maResidualGraph_adj_of_lt G v w hlt, maSpanningSubgraph_adj_of_lt G v w hlt]
    simp only [not_and, not_lt]; tauto
  · rw [v.symm.injective heq]; simp
  · rw [adj_comm (maResidualGraph G v w), adj_comm (G \ maSpanningSubgraph G v w),
      ← v.apply_symm_apply x, ← v.apply_symm_apply y, sdiff_adj,
      maResidualGraph_adj_of_lt G v w hgt, maSpanningSubgraph_adj_of_lt G v w hgt]
    simp only [not_and, not_lt]; tauto

theorem disjoint_maResidualGraph_maSpanningSubgraph
    (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) (w : ℕ) :
    Disjoint (maResidualGraph G v w) (maSpanningSubgraph G v w) := by
  rw [maResidualGraph_eq_sdiff_maSpanningSubgraph]
  exact disjoint_sdiff_self_left

theorem sup_maSpanningSubgraph_maResidualGraph
    (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) (w : ℕ) :
    maSpanningSubgraph G v w ⊔ maResidualGraph G v w = G := by
  rw [maResidualGraph_eq_sdiff_maSpanningSubgraph,
    sup_sdiff_cancel_right (maSpanningSubgraph_le G v w)]

theorem maResidualGraph_maResidualGraph_one (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) (w : ℕ) :
    maResidualGraph (maResidualGraph G v 1) v w = maResidualGraph G v (w + 1) := by
  induction w with
  | zero => rw [maResidualGraph_zero]
  | succ w ih => rw [maResidualGraph_succ, ih, ← maResidualGraph_succ]

theorem iteratedOrderingForest_maResidualGraph_one
    (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) (w : ℕ) :
    iteratedOrderingForest (maResidualGraph G v 1) v w = iteratedOrderingForest G v (w + 1) := by
  rw [iteratedOrderingForest_def, maResidualGraph_maResidualGraph_one, iteratedOrderingForest_def]

theorem orderingForest_sup_maSpanningSubgraph_maResidualGraph_one
    (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) (w : ℕ) :
    orderingForest G v ⊔ maSpanningSubgraph (maResidualGraph G v 1) v w =
      maSpanningSubgraph G v (w + 1) := by
  induction w with
  | zero => simp [maSpanningSubgraph_succ]
  | succ w ih =>
    rw [maSpanningSubgraph_succ, ← sup_assoc, ih, iteratedOrderingForest_maResidualGraph_one,
      ← maSpanningSubgraph_succ]

private theorem card_filter_leftNeighborRank_ge
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (v : Fin n ≃ V) (b : Fin n) (w m : ℕ) :
    #((Finset.univ.filter fun j : Fin n ↦ j.val < m ∧ G.Adj (v j) (v b)).filter
        fun j : Fin n ↦ w ≤ leftNeighborRank G v b j) =
      #(Finset.univ.filter fun j : Fin n ↦ j.val < m ∧ G.Adj (v j) (v b)) - w := by
  let S := fun t : ℕ ↦ Finset.univ.filter fun j : Fin n ↦ j.val < t ∧ G.Adj (v j) (v b)
  let P : Fin n → Prop := fun j ↦ w ≤ leftNeighborRank G v b j
  change #((S m).filter P) = #(S m) - w
  induction m with
  | zero => simp [S]
  | succ m ih =>
    by_cases h : ∃ hm : m < n, G.Adj (v ⟨m, hm⟩) (v b)
    · rcases h with ⟨hm, hadj⟩
      let jm : Fin n := ⟨m, hm⟩
      have hS_step : S (m + 1) = insert jm (S m) := by
        ext j
        simp only [S, jm, mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff]
        refine ⟨fun ⟨hjm, hjadj⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hjm) with hlt | heq
          · exact Or.inr ⟨hlt, hjadj⟩
          · exact Or.inl heq
        · rcases h with heq | ⟨hjm, hjadj⟩
          · have hj_eq : j = jm := Fin.ext heq
            exact ⟨heq ▸ Nat.lt_succ_self m, hj_eq ▸ hadj⟩
          · exact ⟨Nat.lt_succ_of_lt hjm, hjadj⟩
      have hjm_notMem : jm ∉ S m := by simp [S, jm]
      have hP_jm : P jm ↔ w ≤ #(S m) := Iff.rfl
      rw [hS_step, filter_insert, card_insert_of_notMem hjm_notMem]
      split_ifs with hP
      · have hjm_notMem_f : jm ∉ (S m).filter P := fun hmem ↦ hjm_notMem (mem_filter.mp hmem).1
        rw [card_insert_of_notMem hjm_notMem_f, ih]
        have hw : w ≤ #(S m) := hP_jm.mp hP
        omega
      · rw [ih]
        have hw : ¬ w ≤ #(S m) := fun hw ↦ hP (hP_jm.mpr hw)
        omega
    · push Not at h
      have hS_eq : S (m + 1) = S m := by
        ext j
        simp only [S, mem_filter, mem_univ, true_and]
        refine ⟨fun ⟨hjm, hjadj⟩ ↦ ⟨?_, hjadj⟩,
          fun ⟨hjm, hjadj⟩ ↦ ⟨Nat.lt_succ_of_lt hjm, hjadj⟩⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hjm) with hlt | heq
        · exact hlt
        · exfalso
          have hmn : m < n := heq ▸ j.isLt
          exact h hmn ((Fin.ext heq : j = ⟨m, hmn⟩) ▸ hjadj)
      rw [hS_eq, ih]

/-- For every `m ≤ b.val`, peeling off `w` iterated forests reduces the prefix degree of `v b`
into `prefixFinset v m` by `w` (truncated at `0`). -/
theorem setDegree_maResidualGraph_prefixFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (v : Fin n ≃ V) (w : ℕ)
    [DecidableRel (maResidualGraph G v w).Adj] {b : Fin n} {m : ℕ} (hmb : m ≤ b.val) :
    setDegree (maResidualGraph G v w) (v b) (prefixFinset v m) =
      setDegree G (v b) (prefixFinset v m) - w := by
  rw [setDegree_prefixFinset_eq_card_filter, setDegree_prefixFinset_eq_card_filter,
    ← card_filter_leftNeighborRank_ge G v b w m]
  congr 1; ext j; simp only [mem_filter, mem_univ, true_and]
  by_cases hjm : j.val < m
  · have hjb : j < b := Fin.lt_def.mpr (lt_of_lt_of_le hjm hmb)
    simp only [hjm, true_and, maResidualGraph_adj_of_lt G v w hjb]
  · simp [hjm]

/-- For every `m ≤ b.val`, the degree of `v b` into `prefixFinset v m` in `maSpanningSubgraph G v w`
equals `min w (setDegree G (v b) (prefixFinset v m))`. -/
theorem setDegree_maSpanningSubgraph_prefixFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (v : Fin n ≃ V) (w : ℕ)
    [DecidableRel (maSpanningSubgraph G v w).Adj] {b : Fin n} {m : ℕ} (hmb : m ≤ b.val) :
    setDegree (maSpanningSubgraph G v w) (v b) (prefixFinset v m) =
      min w (setDegree G (v b) (prefixFinset v m)) := by
  classical
  have hpart : (Finset.univ.filter fun j : Fin n ↦ j.val < m ∧ G.Adj (v j) (v b)) =
      (Finset.univ.filter fun j : Fin n ↦
        j.val < m ∧ (maSpanningSubgraph G v w).Adj (v j) (v b)) ∪
      (Finset.univ.filter fun j : Fin n ↦
        j.val < m ∧ (maResidualGraph G v w).Adj (v j) (v b)) := by
    ext j; simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases hjm : j.val < m
    · have hjb : j < b := Fin.lt_def.mpr (lt_of_lt_of_le hjm hmb)
      rw [maSpanningSubgraph_adj_of_lt G v w hjb, maResidualGraph_adj_of_lt G v w hjb]
      simp only [hjm, true_and]
      exact ⟨fun hadj ↦ (lt_or_ge (leftNeighborRank G v b j) w).elim
          (fun h ↦ Or.inl ⟨hadj, h⟩) (fun h ↦ Or.inr ⟨hadj, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    · simp [hjm]
  have hdisj : Disjoint
      (Finset.univ.filter fun j : Fin n ↦
        j.val < m ∧ (maSpanningSubgraph G v w).Adj (v j) (v b))
      (Finset.univ.filter fun j : Fin n ↦
        j.val < m ∧ (maResidualGraph G v w).Adj (v j) (v b)) := by
    rw [disjoint_filter]
    intro j _ ⟨hjm, hspan⟩ ⟨_, hres⟩
    have hjb : j < b := Fin.lt_def.mpr (lt_of_lt_of_le hjm hmb)
    rw [maSpanningSubgraph_adj_of_lt G v w hjb] at hspan
    rw [maResidualGraph_adj_of_lt G v w hjb] at hres
    omega
  have hsum : setDegree G (v b) (prefixFinset v m) =
      setDegree (maSpanningSubgraph G v w) (v b) (prefixFinset v m) +
      setDegree (maResidualGraph G v w) (v b) (prefixFinset v m) := by
    rw [setDegree_prefixFinset_eq_card_filter G,
      setDegree_prefixFinset_eq_card_filter (maSpanningSubgraph G v w),
      setDegree_prefixFinset_eq_card_filter (maResidualGraph G v w),
      hpart, card_union_of_disjoint hdisj]
  have hres := setDegree_maResidualGraph_prefixFinset G v w hmb
  omega

@[simp]
theorem backDegree_maResidualGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (v : Fin n ≃ V) (w : ℕ)
    [DecidableRel (maResidualGraph G v w).Adj] (i : Fin n) :
    backDegree (maResidualGraph G v w) v i = backDegree G v i - w := by
  rw [backDegree_def, backDegree_def]
  exact setDegree_maResidualGraph_prefixFinset G v w le_rfl

@[simp]
theorem backDegree_maSpanningSubgraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (v : Fin n ≃ V) (w : ℕ)
    [DecidableRel (maSpanningSubgraph G v w).Adj] (i : Fin n) :
    backDegree (maSpanningSubgraph G v w) v i = min w (backDegree G v i) := by
  rw [backDegree_def, backDegree_def]
  exact setDegree_maSpanningSubgraph_prefixFinset G v w le_rfl

/-- **Lemma 2.1 (second part, , Section 2, p. 4)**: if `v` is an MA ordering
of `G`, then `v` is also an MA ordering of `G - E_w = maResidualGraph G v w` for every `w : ℕ`. -/
theorem isMAOrdering_maResidualGraph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {v : Fin n ≃ V}
    (hv : IsMAOrdering G v) (w : ℕ) [DecidableRel (maResidualGraph G v w).Adj] :
    IsMAOrdering (maResidualGraph G v w) v := by
  rw [isMAOrdering_iff] at hv ⊢
  intro i j hi hij
  rw [setDegree_maResidualGraph_prefixFinset G v w hij,
    setDegree_maResidualGraph_prefixFinset G v w le_rfl]
  exact Nat.sub_le_sub_right (hv i j hi hij) w

/-- If `v` is an MA ordering of `G`, then `v` is an MA ordering of `G \ orderingForest G v`. -/
theorem isMAOrdering_sdiff_orderingForest [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {v : Fin n ≃ V}
    (hv : IsMAOrdering G v) [DecidableRel (G \ orderingForest G v).Adj] :
    IsMAOrdering (G \ orderingForest G v) v := by
  classical
  have hEq : G \ orderingForest G v = maResidualGraph G v 1 := by
    rw [maResidualGraph_succ, maResidualGraph_zero]
  have hcongr : ∀ u X, setDegree (G \ orderingForest G v) u X =
      setDegree (maResidualGraph G v 1) u X := by
    intro u X; rw [setDegree_def, setDegree_def]; congr 2; ext w
    simp only [mem_neighborFinset, hEq]
  rw [isMAOrdering_iff]
  intro i j hi hij
  rw [hcongr, hcongr]
  exact isMAOrdering_iff.mp (isMAOrdering_maResidualGraph hv 1) i j hi hij

/-- **Isolation of the first `w` vertices in `G - E_w`** (Section 3, line 378, p. 5):
for every `i : Fin n` with `i.val < w` and every `u : V`, `v i` is not adjacent to `u` in
`maResidualGraph G v w`. -/
theorem not_adj_maResidualGraph_of_lt
    (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) {w : ℕ}
    {i : Fin n} (hi : i.val < w) (u : V) :
    ¬ (maResidualGraph G v w).Adj (v i) u := by
  classical
  intro hadj
  let j := v.symm u
  have hu : u = v j := (v.apply_symm_apply u).symm
  rw [hu] at hadj
  rcases lt_trichotomy i j with hij | heq | hji
  · rcases (maResidualGraph_adj_of_lt G v w hij).mp hadj with ⟨_, hle⟩
    have hlt := lt_of_le_of_lt (leftNeighborRank_le_val G v j i) hi; omega
  · rw [← heq] at hadj; exact (maResidualGraph G v w).loopless.irrefl (v i) hadj
  · rcases (maResidualGraph_adj_of_lt G v w hji).mp hadj.symm with ⟨_, hle⟩
    have hlt := lt_of_le_of_lt (leftNeighborRank_le_val G v i j) (lt_trans hji hi); omega

/-! ### 3. Acyclicity and Maximal Forest Properties -/

/-- Each vertex `v i` has at most one left neighbor in `orderingForest H v`. -/
theorem orderingForest_left_neighbor_unique (H : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V)
    {i j₁ j₂ : Fin n} (hj₁ : j₁ < i) (hj₂ : j₂ < i)
    (h₁ : (orderingForest H v).Adj (v j₁) (v i))
    (h₂ : (orderingForest H v).Adj (v j₂) (v i)) :
    j₁ = j₂ := by
  rw [orderingForest_adj_of_lt H v hj₁] at h₁
  rw [orderingForest_adj_of_lt H v hj₂] at h₂
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact absurd h₁.1 (h₂.2 j₁ hlt)
  · rfl
  · exact absurd h₂.1 (h₁.2 j₂ hgt)

/-- The forest of an ordering `orderingForest G v` is always acyclic (Section 2, p. 4). -/
theorem isAcyclic_orderingForest (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) :
    (orderingForest G v).IsAcyclic := by
  classical
  rw [isAcyclic_iff_forall_not_isCycle]
  intro u c hc
  let S : Finset (Fin n) := c.support.toFinset.image v.symm
  have hSne : S.Nonempty :=
    ⟨v.symm u, mem_image_of_mem _ (List.mem_toFinset.mpr c.start_mem_support)⟩
  let i := S.max' hSne
  obtain ⟨x, hx_mem, hxi⟩ := mem_image.mp (max'_mem S hSne)
  have hx_eq : x = v i := by rw [← v.apply_symm_apply x, hxi]
  have hx_supp : v i ∈ c.support := hx_eq ▸ List.mem_toFinset.mp hx_mem
  obtain ⟨n₁, hn₁⟩ := Walk.support_rotate c (v i) hx_supp
  have hmax : ∀ z ∈ (c.rotate (v i) hx_supp).support, v.symm z ≤ i := by
    intro z hz
    rcases (Walk.mem_support_iff _).mp hz with rfl | htail
    · simp
    · have hz_rot : z ∈ (c.rotate (v i) hx_supp).support.tail.rotate n₁ :=
        List.mem_rotate.mpr htail
      rw [hn₁] at hz_rot
      exact le_max' S (v.symm z)
        (mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_of_mem_tail hz_rot)))
  have hc' : (c.rotate (v i) hx_supp).IsCycle := hc.rotate hx_supp
  generalize c.rotate (v i) hx_supp = c' at hc' hmax
  cases c' with
  | nil => exact Walk.not_isCycle_nil hc'
  | @cons _ a _ hadj₁ p =>
    rcases (Walk.cons_isCycle_iff p hadj₁).mp hc' with ⟨_, hnot_mem⟩
    cases hr : p.reverse with
    | nil => exact (orderingForest G v).loopless.irrefl _ hadj₁
    | @cons _ b _ hadj₂ q =>
      have hmem_p : s(v i, b) ∈ p.edges := by
        simpa [Walk.edges_reverse] using (by simp [hr] : s(v i, b) ∈ p.reverse.edges)
      have hab : a ≠ b := fun hEq ↦ hnot_mem (hEq ▸ hmem_p)
      have ha_supp : a ∈ (Walk.cons hadj₁ p).support :=
        Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ p.start_mem_support
      have hb_rev : b ∈ p.reverse.support := by
        rw [hr, Walk.support_cons]; exact List.mem_cons_of_mem _ q.start_mem_support
      have hb_supp : b ∈ (Walk.cons hadj₁ p).support := by
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem _ (by simpa [Walk.support_reverse] using hb_rev)
      have ha_lt : v.symm a < i := lt_of_le_of_ne (hmax a ha_supp)
        (fun hEq ↦ hadj₁.ne (by rw [← hEq, v.apply_symm_apply]))
      have hb_lt : v.symm b < i := lt_of_le_of_ne (hmax b hb_supp)
        (fun hEq ↦ hadj₂.ne (by rw [← hEq, v.apply_symm_apply]))
      have heq := orderingForest_left_neighbor_unique G v ha_lt hb_lt
        (by simpa using hadj₁.symm) (by simpa using hadj₂.symm)
      exact hab (v.symm.injective heq)

theorem isAcyclic_iteratedOrderingForest (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) (r : ℕ) :
    (iteratedOrderingForest G v r).IsAcyclic := by
  rw [iteratedOrderingForest_def]
  exact isAcyclic_orderingForest (maResidualGraph G v r) v

/-- If `v` is an MA ordering of `G` and `backDegree G v i = 0`, then no edge of `G` crosses from
`{v a | a < i}` to `{v b | i ≤ b}`. -/
theorem no_edge_crossing_of_backDegree_eq_zero [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {v : Fin n ≃ V}
    (hv : IsMAOrdering G v) {i a b : Fin n} (h0 : backDegree G v i = 0)
    (hai : a < i) (hib : i ≤ b) :
    ¬ G.Adj (v a) (v b) := by
  intro hadj
  have hi_pos : 0 < i.val := Nat.lt_of_le_of_lt (Nat.zero_le a.val) hai
  have hle : setDegree G (v b) (prefixFinset v i.val) ≤ 0 := by
    rw [← h0, backDegree_def]; exact isMAOrdering_iff.mp hv i b hi_pos hib
  have hmem : v a ∈ G.neighborFinset (v b) ∩ prefixFinset v i.val :=
    mem_inter.mpr ⟨(mem_neighborFinset G (v b) (v a)).mpr hadj.symm,
      (mem_prefixFinset_iff v).mpr (by simpa using hai)⟩
  have hpos : 0 < setDegree G (v b) (prefixFinset v i.val) := by
    rw [setDegree_def]; exact card_pos.mpr ⟨v a, hmem⟩
  omega

/-- Along `[m₀, m]`, if `P : V → Prop` is invariant under `orderingForest G v`-edges in `[m₀, m]`,
then `P (v m) ↔ P (v m₀)`. -/
theorem prop_iff_of_forall_backDegree_pos [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {v : Fin n ≃ V}
    (hv : IsMAOrdering G v) {m₀ m : Fin n} (hm₀ : backDegree G v m₀ = 0) (hle : m₀ ≤ m)
    (hpos : ∀ k : Fin n, m₀ < k → k ≤ m → 0 < backDegree G v k) (P : V → Prop)
    (hinv : ∀ j k : Fin n, m₀ ≤ j → j < k → k ≤ m →
      (orderingForest G v).Adj (v j) (v k) → (P (v j) ↔ P (v k))) :
    P (v m) ↔ P (v m₀) := by
  suffices h : ∀ t : ℕ, (ht : t < n) → m₀ ≤ ⟨t, ht⟩ → ⟨t, ht⟩ ≤ m →
      (P (v ⟨t, ht⟩) ↔ P (v m₀)) from h m.val m.isLt hle le_rfl
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht hm₀t htm
    let k : Fin n := ⟨t, ht⟩
    rcases eq_or_lt_of_le hm₀t with hEq | hlt
    · rw [← hEq]
    · have hback : 0 < backDegree G v k := hpos k hlt htm
      rw [backDegree_def, setDegree_prefixFinset_eq_card_filter] at hback
      let L := Finset.univ.filter fun j : Fin n ↦ j < k ∧ G.Adj (v j) (v k)
      have hLne : L.Nonempty := card_pos.mp hback
      let j := L.min' hLne
      rcases (mem_filter.mp (min'_mem L hLne)).2 with ⟨hjk, hjadj⟩
      have hadj_F : (orderingForest G v).Adj (v j) (v k) := by
        rw [orderingForest_adj_of_lt G v hjk]
        exact ⟨hjadj, fun l hlj hladj ↦
          not_le_of_gt hlj (min'_le L l (mem_filter.mpr ⟨mem_univ _, hlj.trans hjk, hladj⟩))⟩
      have hm₀j : m₀ ≤ j := by
        by_contra! hjm₀
        exact no_edge_crossing_of_backDegree_eq_zero hv hm₀ hjm₀ hlt.le hjadj
      rw [← hinv j k hm₀j hjk htm hadj_F]
      exact ih j.val hjk j.isLt hm₀j (hjk.le.trans htm)

/-- For an MA ordering `v` of `G`, if `backDegree G v m₀ = 0` and every `k` with `m₀ < k ≤ m` has
`0 < backDegree G v k`, then `v m` is reachable from `v m₀` in `orderingForest G v`. -/
theorem reachable_orderingForest_of_forall_backDegree_pos [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {v : Fin n ≃ V}
    (hv : IsMAOrdering G v) {m₀ m : Fin n} (hm₀ : backDegree G v m₀ = 0) (hle : m₀ ≤ m)
    (hpos : ∀ k : Fin n, m₀ < k → k ≤ m → 0 < backDegree G v k) :
    (orderingForest G v).Reachable (v m₀) (v m) :=
  (prop_iff_of_forall_backDegree_pos hv hm₀ hle hpos ((orderingForest G v).Reachable (v m₀))
    fun _ _ _ _ _ hadj ↦ ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩).mpr
    Reachable.rfl

/-- If `v` is an MA ordering of `G`, then `orderingForest G v` is a maximal forest of `G`
(Section 2, line 296, p. 4). -/
theorem isMaximalForest_orderingForest [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {v : Fin n ≃ V}
    (hv : IsMAOrdering G v) :
    IsMaximalForest G (orderingForest G v) := by
  refine isMaximalForest_iff.mpr
    ⟨orderingForest_le G v, isAcyclic_orderingForest G v, fun x y hreach ↦ ?_⟩
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact Reachable.rfl
  | @cons y z _ hadj _ ih =>
    refine Reachable.trans ?_ ih
    have hstep : ∀ a b : Fin n, a < b → G.Adj (v a) (v b) →
        (orderingForest G v).Reachable (v a) (v b) := by
      intro a b hab hadj_ab
      let Z := Finset.univ.filter fun k : Fin n ↦ k ≤ b ∧ backDegree G v k = 0
      have h0 : 0 < n := b.pos
      have hZne : Z.Nonempty := ⟨⟨0, h0⟩, mem_filter.mpr ⟨mem_univ _, Nat.zero_le b.val,
        backDegree_zero G v h0⟩⟩
      let m₀ := Z.max' hZne
      rcases (mem_filter.mp (max'_mem Z hZne)).2 with ⟨hm₀b, hm₀_zero⟩
      have hpos_b : ∀ k : Fin n, m₀ < k → k ≤ b → 0 < backDegree G v k := fun k hmk hkb ↦ by
        by_contra hzero
        exact not_le_of_gt hmk (le_max' Z k
          (mem_filter.mpr ⟨mem_univ _, hkb, Nat.eq_zero_of_not_pos hzero⟩))
      have hm₀a : m₀ ≤ a := by
        by_contra! ham₀
        exact no_edge_crossing_of_backDegree_eq_zero hv hm₀_zero ham₀ hm₀b hadj_ab
      have hreach_b := reachable_orderingForest_of_forall_backDegree_pos hv hm₀_zero hm₀b hpos_b
      have hreach_a := reachable_orderingForest_of_forall_backDegree_pos hv hm₀_zero hm₀a
        (fun k hmk hka ↦ hpos_b k hmk (hka.trans hab.le))
      exact hreach_a.symm.trans hreach_b
    rcases lt_trichotomy (v.symm y) (v.symm z) with hlt | heq | hgt
    · simpa using hstep (v.symm y) (v.symm z) hlt (by simpa using hadj)
    · rw [v.symm.injective heq]
    · simpa using (hstep (v.symm z) (v.symm y) hgt (by simpa using hadj.symm)).symm

/-- If `v` is an MA ordering of `G`, then `iteratedOrderingForest G v r` is a maximal forest of
`maResidualGraph G v r` for every `r : ℕ` (Section 2, p. 4). -/
theorem isMaximalForest_iteratedOrderingForest [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {v : Fin n ≃ V}
    (hv : IsMAOrdering G v) (r : ℕ) :
    IsMaximalForest (maResidualGraph G v r) (iteratedOrderingForest G v r) := by
  classical
  rw [iteratedOrderingForest_def]
  exact isMaximalForest_orderingForest (isMAOrdering_maResidualGraph hv r)

/-! ### 4. Leaf Property and Forest Edge-Swap Lemmas -/

/-- **General forest edge-exchange lemma**: if `F` is a maximal forest of `H`, `F.Adj r x₀`,
`H.Adj r y₀`, and `r` and `y₀` are not reachable in `F.deleteEdges {s(r, x₀)}`, then replacing the
edge `s(r, x₀)` by `s(r, y₀)` yields a maximal forest `F.deleteEdges {s(r, x₀)} ⊔ edge r y₀` of
`H`. -/
theorem IsMaximalForest.swap_edge {H F : SimpleGraph V} (hF : IsMaximalForest H F)
    {r x₀ y₀ : V} (hrx : F.Adj r x₀) (hry : H.Adj r y₀)
    (hnreach : ¬ (F.deleteEdges {s(r, x₀)}).Reachable r y₀) :
    IsMaximalForest H (F.deleteEdges {s(r, x₀)} ⊔ SimpleGraph.edge r y₀) := by
  classical
  rcases isMaximalForest_iff.mp hF with ⟨hFH, hF_acyc, hF_reach⟩
  have hxy_F₀ : (F.deleteEdges {s(r, x₀)}).Reachable x₀ y₀ := by
    obtain ⟨p, hp⟩ := (hF_reach r y₀ hry.reachable).exists_isPath
    cases p with
    | nil => exact absurd rfl hry.ne
    | cons hadj q =>
      rename_i z
      rcases (Walk.cons_isPath_iff hadj q).mp hp with ⟨_, hr_notMem⟩
      have hnot_q : s(r, x₀) ∉ q.edges := fun hmem ↦
        hr_notMem (q.mem_support_of_mem_edges hmem (Sym2.mem_mk_left r x₀))
      by_cases hzx : z = x₀
      · exact hzx ▸ (q.toDeleteEdges {s(r, x₀)} (fun e he hes ↦
          hnot_q (Set.mem_singleton_iff.mp hes ▸ he))).reachable
      · refine absurd ((Walk.cons hadj q).toDeleteEdges {s(r, x₀)} (fun e he hes ↦ ?_)).reachable
          hnreach
        rw [Set.mem_singleton_iff] at hes; subst hes
        simp only [Walk.edges_cons, List.mem_cons] at he
        rcases he with heq | hmem
        · rcases Sym2.eq_iff.mp heq with ⟨_, hxz'⟩ | ⟨hrz', _⟩
          · exact hzx hxz'.symm
          · exact hadj.ne hrz'
        · exact hnot_q hmem
  let F₀ := F.deleteEdges {s(r, x₀)}
  let F' := F₀ ⊔ SimpleGraph.edge r y₀
  have hF'_le : F' ≤ H := sup_le (deleteEdges_le _ |>.trans hFH) (fun a b hab ↦ by
    rcases (SimpleGraph.edge_adj r y₀ a b).mp hab with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact hry
    · exact hry.symm)
  have hF'_acyc : F'.IsAcyclic :=
    (hF_acyc.anti (deleteEdges_le _)).sup_edge_of_not_reachable hnreach
  have hrx_F' : F'.Reachable r x₀ :=
    (SimpleGraph.Adj.reachable (G := F')
      (Or.inr ((SimpleGraph.edge_adj r y₀ r y₀).mpr ⟨Or.inl ⟨rfl, rfl⟩, hry.ne⟩))).trans
      (hxy_F₀.mono le_sup_left).symm
  refine isMaximalForest_iff.mpr ⟨hF'_le, hF'_acyc, fun a b hab ↦ ?_⟩
  obtain ⟨p⟩ := hF_reach a b hab
  clear hab
  induction p with
  | nil => exact Reachable.rfl
  | @cons y z _ hadj _ ih =>
    refine Reachable.trans ?_ ih
    by_cases he : s(y, z) = s(r, x₀)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hrx_F'
      · exact hrx_F'.symm
    · exact SimpleGraph.Adj.reachable (Or.inl (deleteEdges_adj.mpr ⟨hadj, he⟩))

/-- **Leaf edge-exchange lemma**: if `F` is a maximal forest of `H`, `r` is a leaf of `F` with
unique neighbor `u`, and `H.Adj r w`, then replacing `s(r, u)` by `s(r, w)` yields a maximal forest
`F.deleteEdges {s(r, u)} ⊔ SimpleGraph.edge r w` of `H`. -/
theorem IsMaximalForest.swap_leaf_edge {H F : SimpleGraph V} (hF : IsMaximalForest H F)
    {r u w : V} (hru : F.Adj r u) (huniq : ∀ z, F.Adj r z → z = u) (hrw : H.Adj r w) :
    IsMaximalForest H (F.deleteEdges {s(r, u)} ⊔ SimpleGraph.edge r w) := by
  refine hF.swap_edge hru hrw fun ⟨p⟩ ↦ ?_
  cases p with
  | nil => exact hrw.ne rfl
  | cons hadj _ =>
    rcases deleteEdges_adj.mp hadj with ⟨hF_rz, hne⟩
    exact hne (by rw [huniq _ hF_rz, Set.mem_singleton_iff])

/-- If `v i` has no right neighbors in `orderingForest H v`, then `v i` has at most one neighbor
in `orderingForest H v`. -/
theorem orderingForest_adj_unique_of_no_right_neighbor (H : SimpleGraph V) {n : ℕ}
    (v : Fin n ≃ V) {i : Fin n}
    (hright : ∀ j : Fin n, i < j → ¬ (orderingForest H v).Adj (v i) (v j))
    {u₁ u₂ : V} (h₁ : (orderingForest H v).Adj (v i) u₁)
    (h₂ : (orderingForest H v).Adj (v i) u₂) :
    u₁ = u₂ := by
  let j₁ := v.symm u₁; let j₂ := v.symm u₂
  have hu₁ : u₁ = v j₁ := (v.apply_symm_apply u₁).symm
  have hu₂ : u₂ = v j₂ := (v.apply_symm_apply u₂).symm
  rw [hu₁] at h₁ ⊢; rw [hu₂] at h₂ ⊢
  have hj₁ : j₁ < i := (lt_trichotomy j₁ i).resolve_right fun h ↦
    h.elim (fun heq ↦ h₁.ne (congrArg v heq.symm)) (hright j₁ · h₁)
  have hj₂ : j₂ < i := (lt_trichotomy j₂ i).resolve_right fun h ↦
    h.elim (fun heq ↦ h₂.ne (congrArg v heq.symm)) (hright j₂ · h₂)
  rw [orderingForest_left_neighbor_unique H v hj₁ hj₂ h₁.symm h₂.symm]

/-- If `v i` has no right neighbors in `iteratedOrderingForest G v r`, then `v i` has at most one
neighbor in `iteratedOrderingForest G v r`. -/
theorem iteratedOrderingForest_adj_unique_of_no_right_neighbor
    (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) (r : ℕ) {i : Fin n}
    (hright : ∀ j : Fin n, i < j → ¬ (iteratedOrderingForest G v r).Adj (v i) (v j))
    {u₁ u₂ : V} (h₁ : (iteratedOrderingForest G v r).Adj (v i) u₁)
    (h₂ : (iteratedOrderingForest G v r).Adj (v i) u₂) :
    u₁ = u₂ := by
  rw [iteratedOrderingForest_def] at hright h₁ h₂
  exact orderingForest_adj_unique_of_no_right_neighbor (maResidualGraph G v r) v hright h₁ h₂

/-- The last vertex `v ⟨n - 1, _⟩` has at most one neighbor in `iteratedOrderingForest G v r`. -/
theorem iteratedOrderingForest_adj_unique_last
    (G : SimpleGraph V) {n : ℕ} (hn : 1 ≤ n) (v : Fin n ≃ V) (r : ℕ)
    {u₁ u₂ : V} (h₁ : (iteratedOrderingForest G v r).Adj (v ⟨n - 1, by omega⟩) u₁)
    (h₂ : (iteratedOrderingForest G v r).Adj (v ⟨n - 1, by omega⟩) u₂) :
    u₁ = u₂ :=
  iteratedOrderingForest_adj_unique_of_no_right_neighbor G v r
    (fun j hj ↦ absurd hj (by have := j.isLt; change ¬ (n - 1 < j.val); omega)) h₁ h₂

/-- Swapping the unique incident edge of a vertex `v i` with no right neighbors in
`iteratedOrderingForest G v r` for another edge of `maResidualGraph G v r` incident to `v i`
yields a maximal forest of `maResidualGraph G v r` (Section 3 p. 8, Section 4 p. 11, Section 5
p. 12). -/
theorem isMaximalForest_swap_iteratedOrderingForest_of_no_right_neighbor
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} {v : Fin n ≃ V} (hv : IsMAOrdering G v) (r : ℕ) {i : Fin n}
    (hright : ∀ j : Fin n, i < j → ¬ (iteratedOrderingForest G v r).Adj (v i) (v j))
    {u w : V} (hiu : (iteratedOrderingForest G v r).Adj (v i) u)
    (hiw : (maResidualGraph G v r).Adj (v i) w) :
    IsMaximalForest (maResidualGraph G v r)
      ((iteratedOrderingForest G v r).deleteEdges {s(v i, u)} ⊔ SimpleGraph.edge (v i) w) :=
  (isMaximalForest_iteratedOrderingForest hv r).swap_leaf_edge hiu
    (fun _ hz ↦ iteratedOrderingForest_adj_unique_of_no_right_neighbor G v r hright hz hiu) hiw

/-- Swapping the unique incident edge of the last vertex `v ⟨n - 1, _⟩` in
`iteratedOrderingForest G v r` for another edge of `maResidualGraph G v r` incident to
`v ⟨n - 1, _⟩` yields a maximal forest of `maResidualGraph G v r`. -/
theorem isMaximalForest_swap_iteratedOrderingForest_last
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (hn : 1 ≤ n) {v : Fin n ≃ V} (hv : IsMAOrdering G v) (r : ℕ)
    {u w : V} (hiu : (iteratedOrderingForest G v r).Adj (v ⟨n - 1, by omega⟩) u)
    (hiw : (maResidualGraph G v r).Adj (v ⟨n - 1, by omega⟩) w) :
    IsMaximalForest (maResidualGraph G v r)
      ((iteratedOrderingForest G v r).deleteEdges {s(v ⟨n - 1, by omega⟩, u)} ⊔
        SimpleGraph.edge (v ⟨n - 1, by omega⟩) w) :=
  isMaximalForest_swap_iteratedOrderingForest_of_no_right_neighbor hv r
    (fun j hj ↦ absurd hj (by have := j.isLt; change ¬ (n - 1 < j.val); omega)) hiu hiw

/-! ### 5. Lemma 2.1, Lemma 2.2, and Local Connectivity Certificates -/

private theorem cutDegree_congr [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (h : G₁ = G₂) (X : Finset V) :
    cutDegree G₁ X = cutDegree G₂ X := by
  subst h; rw [cutDegree_def, cutDegree_def]; congr 1; ext e
  simp only [mem_edgeBoundaryFinset_iff]

private theorem cutDegree_sup_of_disjoint [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hdisj : Disjoint G₁ G₂) (X : Finset V) :
    cutDegree (G₁ ⊔ G₂) X = cutDegree G₁ X + cutDegree G₂ X := by
  rw [cutDegree_def, cutDegree_def, cutDegree_def]
  have hunion : (G₁ ⊔ G₂).edgeBoundaryFinset X =
      G₁.edgeBoundaryFinset X ∪ G₂.edgeBoundaryFinset X := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y => simp only [mem_union, sym2_mem_edgeBoundaryFinset_iff, sup_adj]; tauto
  have hdisj_edge : Disjoint (G₁.edgeBoundaryFinset X) (G₂.edgeBoundaryFinset X) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.inductionOn with
    | _ x y =>
      exact SimpleGraph.disjoint_left.mp hdisj x y
        (sym2_mem_edgeBoundaryFinset_iff.mp he₁).1 (sym2_mem_edgeBoundaryFinset_iff.mp he₂).1
  rw [hunion, card_union_of_disjoint hdisj_edge]

private theorem cutDegree_pos_of_isMaximalForest [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hF : IsMaximalForest G F) {X : Finset V} (hpos : 0 < cutDegree G X) :
    0 < cutDegree F X := by
  rcases isMaximalForest_iff.mp hF with ⟨_, _, hF_reach⟩
  rw [cutDegree_def] at hpos ⊢
  obtain ⟨e, he⟩ := card_pos.mp hpos
  induction e using Sym2.inductionOn with
  | _ u w =>
    rcases sym2_mem_edgeBoundaryFinset_iff.mp he with ⟨hadj, ⟨hu, hw⟩ | ⟨hw, hu⟩⟩
    · obtain ⟨p⟩ := hF_reach u w hadj.reachable
      obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (X : Set V) hu hw
      exact card_pos.mpr ⟨s(d.fst, d.snd),
        sym2_mem_edgeBoundaryFinset_iff.mpr ⟨d.adj, Or.inl ⟨hd1, hd2⟩⟩⟩
    · obtain ⟨p⟩ := hF_reach w u hadj.symm.reachable
      obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (X : Set V) hw hu
      exact card_pos.mpr ⟨s(d.fst, d.snd),
        sym2_mem_edgeBoundaryFinset_iff.mpr ⟨d.adj, Or.inl ⟨hd1, hd2⟩⟩⟩

private theorem min_cutDegree_le_aux [Fintype V] [DecidableEq V]
    {n : ℕ} {v : Fin n ≃ V} (X : Finset V) (m : ℕ) :
    ∀ {G : SimpleGraph V} [DecidableRel G.Adj], IsMAOrdering G v →
      ∀ {F' : SimpleGraph V} [DecidableRel (maSpanningSubgraph G v m ⊔ F').Adj],
        IsMaximalForest (maResidualGraph G v m) F' →
        min (cutDegree G X) (m + 1) ≤ cutDegree (maSpanningSubgraph G v m ⊔ F') X := by
  induction m with
  | zero =>
    intro G _ _ F' _ hF'
    classical
    rw [maResidualGraph_zero] at hF'
    have h0 : cutDegree (maSpanningSubgraph G v 0 ⊔ F') X = cutDegree F' X :=
      cutDegree_congr (by simp [maSpanningSubgraph_zero]) X
    rw [h0]
    by_cases hG0 : cutDegree G X = 0
    · omega
    · have hF'_pos := cutDegree_pos_of_isMaximalForest hF' (Nat.pos_of_ne_zero hG0)
      omega
  | succ m ih =>
    intro G _ hv F' _ hF'
    classical
    let F₀ := orderingForest G v
    let G₁ := maResidualGraph G v 1
    let H₁ := maSpanningSubgraph G₁ v m ⊔ F'
    have hG₁_ma : IsMAOrdering G₁ v := isMAOrdering_maResidualGraph hv 1
    have hF'₁ : IsMaximalForest (maResidualGraph G₁ v m) F' := by
      rwa [maResidualGraph_maResidualGraph_one]
    have hih : min (cutDegree G₁ X) (m + 1) ≤ cutDegree H₁ X := ih hG₁_ma hF'₁
    have hG_eq : F₀ ⊔ G₁ = G := by
      simpa [F₀, G₁, maSpanningSubgraph_succ] using sup_maSpanningSubgraph_maResidualGraph G v 1
    have hdisj_G : Disjoint F₀ G₁ := by
      simpa [F₀, G₁, maSpanningSubgraph_succ] using
        (disjoint_maResidualGraph_maSpanningSubgraph G v 1).symm
    have hH₁_le : H₁ ≤ G₁ := sup_le (maSpanningSubgraph_le G₁ v m)
      ((isMaximalForest_iff.mp hF'₁).1.trans (maResidualGraph_le G₁ v m))
    have hdisj_H : Disjoint F₀ H₁ := hdisj_G.mono_right hH₁_le
    have hH_eq : maSpanningSubgraph G v (m + 1) ⊔ F' = F₀ ⊔ H₁ := by
      rw [← orderingForest_sup_maSpanningSubgraph_maResidualGraph_one, sup_assoc]
    have hcut_G : cutDegree G X = cutDegree F₀ X + cutDegree G₁ X := by
      rw [← cutDegree_congr hG_eq X, cutDegree_sup_of_disjoint hdisj_G X]
    have hcut_H : cutDegree (maSpanningSubgraph G v (m + 1) ⊔ F') X =
        cutDegree F₀ X + cutDegree H₁ X := by
      rw [cutDegree_congr hH_eq X, cutDegree_sup_of_disjoint hdisj_H X]
    by_cases hG0 : cutDegree G X = 0
    · omega
    · have hF₀_pos : 0 < cutDegree F₀ X :=
        cutDegree_pos_of_isMaximalForest (isMaximalForest_orderingForest hv)
          (Nat.pos_of_ne_zero hG0)
      omega

/-- **Cut-degree preservation under Lemma 2.2**: for any MA ordering `v` of `G`, any `k ≥ 1`,
and any maximal forest `F'` of `maResidualGraph G v (k - 1)`,
`min (cutDegree G X) k ≤ cutDegree (maSpanningSubgraph G v (k - 1) ⊔ F') X` for every
`X : Finset V`. -/
theorem min_cutDegree_le_cutDegree_maSpanningSubgraph_sup [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {v : Fin n ≃ V}
    (hv : IsMAOrdering G v) {k : ℕ} (hk : 1 ≤ k) {F' : SimpleGraph V}
    (hF' : IsMaximalForest (maResidualGraph G v (k - 1)) F')
    [DecidableRel (maSpanningSubgraph G v (k - 1) ⊔ F').Adj] (X : Finset V) :
    min (cutDegree G X) k ≤ cutDegree (maSpanningSubgraph G v (k - 1) ⊔ F') X := by
  have h := min_cutDegree_le_aux X (k - 1) hv hF'
  rwa [Nat.sub_add_cancel hk] at h

/-- Any spanning subgraph `H ≤ G` satisfying `min (cutDegree G X) k ≤ cutDegree H X` for all
`X : Finset V` is a local `k`-edge-connectivity certificate of `G`. -/
theorem isLocalEdgeConnCert_of_forall_min_cutDegree_le [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) {k : ℕ}
    (hcut : ∀ X : Finset V, min (cutDegree G X) k ≤ cutDegree H X) :
    IsLocalEdgeConnCert G H k := by
  refine isLocalEdgeConnCert_iff.mpr ⟨hHG, fun u w l hlk hG F hF ↦ ?_⟩
  by_contra hnr
  classical
  let X : Finset V := Finset.univ.filter fun x ↦ (H.deleteEdges F).Reachable u x
  have huX : u ∈ X := by simp [X]
  have hwX : w ∉ X := by simp [X, hnr]
  have hsub : (H.edgeBoundaryFinset X : Set (Sym2 V)) ⊆ F := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      rcases sym2_mem_edgeBoundaryFinset_iff.mp he with ⟨hxy, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
      · simp only [X, mem_filter, mem_univ, true_and] at hx hy
        by_contra hnotF
        exact hy (hx.trans (deleteEdges_adj.mpr ⟨hxy, hnotF⟩).reachable)
      · simp only [X, mem_filter, mem_univ, true_and] at hx hy
        by_contra hnotF
        exact hx (hy.trans (deleteEdges_adj.mpr ⟨hxy.symm, by rwa [Sym2.eq_swap]⟩).reachable)
  have hH_le_F : (cutDegree H X : ℕ∞) ≤ F.encard := by
    rw [cutDegree_def, ← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_le_encard hsub
  have hH_lt_l : cutDegree H X < l := by exact_mod_cast hH_le_F.trans_lt hF
  have hmin := hcut X
  have hG_lt_l : cutDegree G X < l := by omega
  have henc_G : (G.edgeBoundaryFinset X : Set (Sym2 V)).encard < (l : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard, ← cutDegree_def]; exact_mod_cast hG_lt_l
  obtain ⟨p⟩ := hG henc_G
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (X : Set V) huX hwX
  have hadj := deleteEdges_adj.mp d.adj
  exact hadj.2 (sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hadj.1, Or.inl ⟨hd1, hd2⟩⟩)

/-- **Lemma 2.2 (Local edge-connectivity certificate version, , Section 2 p. 5 &
Section 3 p. 8)**: for any MA ordering `v` of `G`, any `k ≥ 1`, and any maximal forest `F'` of
`maResidualGraph G v (k - 1)`, `maSpanningSubgraph G v (k - 1) ⊔ F'` is a local
`k`-edge-connectivity certificate of `G`. -/
theorem isLocalEdgeConnCert_maSpanningSubgraph_sup_of_isMaximalForest [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {v : Fin n ≃ V}
    (hv : IsMAOrdering G v) {k : ℕ} (hk : 1 ≤ k) {F' : SimpleGraph V}
    (hF' : IsMaximalForest (maResidualGraph G v (k - 1)) F') :
    IsLocalEdgeConnCert G (maSpanningSubgraph G v (k - 1) ⊔ F') k := by
  classical
  refine isLocalEdgeConnCert_of_forall_min_cutDegree_le
    (sup_le (maSpanningSubgraph_le G v (k - 1))
      ((isMaximalForest_iff.mp hF').1.trans (maResidualGraph_le G v (k - 1))))
    (min_cutDegree_le_cutDegree_maSpanningSubgraph_sup hv hk hF')

/-- **Lemma 2.1 (Local edge-connectivity certificate version, , Section 2 p. 4
& Section 3 line 516, p. 8)**: for any MA ordering `v` of `G` and any `k : ℕ`,
`maSpanningSubgraph G v k` is a local `k`-edge-connectivity certificate of `G`. -/
theorem isLocalEdgeConnCert_maSpanningSubgraph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {v : Fin n ≃ V}
    (hv : IsMAOrdering G v) (k : ℕ) :
    IsLocalEdgeConnCert G (maSpanningSubgraph G v k) k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine isLocalEdgeConnCert_iff.mpr ⟨maSpanningSubgraph_le G v 0, fun u w l hl _ ↦ ?_⟩
    obtain rfl : l = 0 := Nat.le_zero.mp hl
    exact IsEdgeReachable.zero
  · have hEq : maSpanningSubgraph G v k =
        maSpanningSubgraph G v (k - 1) ⊔ iteratedOrderingForest G v (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, maSpanningSubgraph_succ]
    rw [hEq]
    exact isLocalEdgeConnCert_maSpanningSubgraph_sup_of_isMaximalForest hv hk
      (isMaximalForest_iteratedOrderingForest hv (k - 1))

/-- **Lemma 2.2 (Edge-connected version, , Section 2, p. 5)**: if `G` is
`k`-edge-connected (`k ≥ 1`), `v` is an MA ordering of `G`, and `F'` is a maximal forest in
`G - E_{k-1} = maResidualGraph G v (k - 1)`, then `G_k' = maSpanningSubgraph G v (k - 1) ⊔ F'` is
a `k`-edge-connected spanning subgraph of `G`. -/
theorem isEdgeConnected_maSpanningSubgraph_sup_of_isMaximalForest [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {v : Fin n ≃ V}
    (hv : IsMAOrdering G v) {k : ℕ} (hk : 1 ≤ k) (hG : G.IsEdgeConnected k)
    {F' : SimpleGraph V} (hF' : IsMaximalForest (maResidualGraph G v (k - 1)) F') :
    (maSpanningSubgraph G v (k - 1) ⊔ F').IsEdgeConnected k :=
  (isLocalEdgeConnCert_maSpanningSubgraph_sup_of_isMaximalForest hv hk hF').isEdgeConnected hG

/-- **Lemma 2.1 (Edge-connected version, , Section 2, p. 4)**: if `G` is
`k`-edge-connected and `v` is an MA ordering of `G`, then `G_k = maSpanningSubgraph G v k` is a
`k`-edge-connected spanning subgraph of `G`. -/
theorem isEdgeConnected_maSpanningSubgraph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {v : Fin n ≃ V}
    (hv : IsMAOrdering G v) {k : ℕ} (hG : G.IsEdgeConnected k) :
    (maSpanningSubgraph G v k).IsEdgeConnected k :=
  (isLocalEdgeConnCert_maSpanningSubgraph hv k).isEdgeConnected hG

/-- **Vertex-separator preservation under Lemma 2.2**: for any MA ordering `v` of `G`, any `m : ℕ`,
any maximal forest `F'` of `maResidualGraph G v m`, any separator `S : Finset V` with `#S < m + 1`,
and any `A : Finset V` disjoint from `S`, if `maSpanningSubgraph G v m ⊔ F'` has no edge between
`A` and `(S ∪ A)ᶜ`, then `G` has no edge between `A` and `(S ∪ A)ᶜ`. -/
theorem no_adj_of_no_adj_maSpanningSubgraph_sup [Fintype V] [DecidableEq V]
    {n : ℕ} {v : Fin n ≃ V} {m : ℕ} :
    ∀ {G : SimpleGraph V} [DecidableRel G.Adj], IsMAOrdering G v →
      ∀ {F' : SimpleGraph V}, IsMaximalForest (maResidualGraph G v m) F' →
      ∀ {S A : Finset V}, #S < m + 1 → Disjoint A S →
      (∀ a ∈ A, ∀ b ∉ S, b ∉ A → ¬ (maSpanningSubgraph G v m ⊔ F').Adj a b) →
      ∀ a ∈ A, ∀ b ∉ S, b ∉ A → ¬ G.Adj a b := by
  induction m with
  | zero =>
    intro G _ _ F' hF' S A hS _ hno a ha b _ hbA hadj
    have hS_empty : S = ∅ := card_eq_zero.mp (Nat.lt_one_iff.mp hS)
    subst hS_empty
    rw [maResidualGraph_zero] at hF'
    obtain ⟨p⟩ := (isMaximalForest_iff.mp hF').2.2 a b hadj.reachable
    have hwalk : ∀ {x y : V}, F'.Walk x y → x ∈ A → y ∈ A := by
      intro x y p
      induction p with
      | nil => exact id
      | @cons x z _ hxz _ ih =>
        intro hxA
        have hzA : z ∈ A := by
          by_contra hzA; exact hno x hxA z (notMem_empty z) hzA (Or.inr hxz)
        exact ih hzA
    exact hbA (hwalk p ha)
  | succ m ih =>
    intro G _ hv F' hF' S A hS hAS hno
    classical
    let F₀ := orderingForest G v
    let G₁ := maResidualGraph G v 1
    let H₁ := maSpanningSubgraph G₁ v m ⊔ F'
    have hG₁_ma : IsMAOrdering G₁ v := isMAOrdering_maResidualGraph hv 1
    have hF'₁ : IsMaximalForest (maResidualGraph G₁ v m) F' := by
      rwa [maResidualGraph_maResidualGraph_one]
    have hH₁_le : H₁ ≤ G₁ := sup_le (maSpanningSubgraph_le G₁ v m)
      ((isMaximalForest_iff.mp hF'₁).1.trans (maResidualGraph_le G₁ v m))
    have hH_eq : maSpanningSubgraph G v (m + 1) ⊔ F' = F₀ ⊔ H₁ := by
      rw [← orderingForest_sup_maSpanningSubgraph_maResidualGraph_one, sup_assoc]
    have hno_F₀ : ∀ a ∈ A, ∀ b ∉ S, b ∉ A → ¬ F₀.Adj a b := fun a ha b hbS hbA h ↦
      hno a ha b hbS hbA (hH_eq ▸ Or.inl h)
    have hno_H₁ : ∀ a ∈ A, ∀ b ∉ S, b ∉ A → ¬ H₁.Adj a b := fun a ha b hbS hbA h ↦
      hno a ha b hbS hbA (hH_eq ▸ Or.inr h)
    have hG_eq : F₀ ⊔ G₁ = G := by
      simpa [F₀, G₁, maSpanningSubgraph_succ] using sup_maSpanningSubgraph_maResidualGraph G v 1
    suffices hG₁_no : ∀ a ∈ A, ∀ b ∉ S, b ∉ A → ¬ G₁.Adj a b by
      intro a ha b hbS hbA hadj
      rw [← hG_eq, sup_adj] at hadj
      exact hadj.elim (hno_F₀ a ha b hbS hbA) (hG₁_no a ha b hbS hbA)
    by_cases hS_ne : S.Nonempty
    · let C := Finset.univ.filter fun c : Fin n ↦ v c ∈ S
      have hC_ne : C.Nonempty := by
        obtain ⟨x, hx⟩ := hS_ne
        exact ⟨v.symm x, mem_filter.mpr ⟨mem_univ _, by simpa using hx⟩⟩
      let c₀ := C.min' hC_ne
      let s₀ := v c₀
      have hs₀_S : s₀ ∈ S := (mem_filter.mp (min'_mem C hC_ne)).2
      have hlt_c₀_not_S : ∀ j : Fin n, j < c₀ → v j ∉ S := fun j hj hjS ↦
        not_le_of_gt hj (min'_le C j (mem_filter.mpr ⟨mem_univ _, hjS⟩))
      let S' := S.erase s₀
      have hS'_card : #S' < m + 1 := by
        have hpos : 0 < #S := card_pos.mpr hS_ne
        rw [card_erase_of_mem hs₀_S]; omega
      have hdich : (∀ b ∉ S, b ∉ A → ¬ G₁.Adj s₀ b) ∨ (∀ a ∈ A, ¬ G₁.Adj s₀ a) := by
        by_cases hc₀_zero : c₀.val = 0
        · exact Or.inl fun b _ _ hadj ↦
            not_adj_maResidualGraph_of_lt G v (w := 1) (i := c₀) (by omega) b hadj
        · have hc₀_pos : 0 < c₀.val := Nat.pos_of_ne_zero hc₀_zero
          let Z := Finset.univ.filter fun k : Fin n ↦ k < c₀ ∧ backDegree G v k = 0
          have h0_lt : (⟨0, c₀.pos⟩ : Fin n) < c₀ := hc₀_pos
          have hZ_ne : Z.Nonempty :=
            ⟨⟨0, c₀.pos⟩, mem_filter.mpr ⟨mem_univ _, h0_lt, backDegree_zero G v c₀.pos⟩⟩
          let m₀ := Z.max' hZ_ne
          rcases (mem_filter.mp (max'_mem Z hZ_ne)).2 with ⟨hm₀_lt, hm₀_zero⟩
          have hpos_interval : ∀ k : Fin n, m₀ < k → k < c₀ → 0 < backDegree G v k := by
            intro k hmk hkc
            by_contra hzero
            exact not_le_of_gt hmk (le_max' Z k
              (mem_filter.mpr ⟨mem_univ _, hkc, Nat.eq_zero_of_not_pos hzero⟩))
          have hF₀_iff : ∀ x y : V, x ∉ S → y ∉ S → F₀.Adj x y → (x ∈ A ↔ y ∈ A) := by
            intro x y hxS hyS hxy
            exact ⟨fun hxA ↦ by by_contra hyA; exact hno_F₀ x hxA y hyS hyA hxy,
              fun hyA ↦ by by_contra hxA; exact hno_F₀ y hyA x hxS hxA hxy.symm⟩
          have hI_iff : ∀ k : Fin n, m₀ ≤ k → k < c₀ → (v k ∈ A ↔ v m₀ ∈ A) := by
            intro k hmk hkc
            refine prop_iff_of_forall_backDegree_pos hv hm₀_zero hmk
              (fun l hml hlk ↦ hpos_interval l hml (lt_of_le_of_lt hlk hkc)) (· ∈ A) ?_
            intro j l _ hjl hlk hadj_jl
            have hlc : l < c₀ := lt_of_le_of_lt hlk hkc
            exact hF₀_iff (v j) (v l) (hlt_c₀_not_S j (hjl.trans hlc))
              (hlt_c₀_not_S l hlc) hadj_jl
          have hG₁_nbr_iff : ∀ x : V, x ∉ S → G₁.Adj s₀ x → (x ∈ A ↔ v m₀ ∈ A) := by
            intro x hxS hadj₁
            let j := v.symm x
            have hx_eq : x = v j := (v.apply_symm_apply x).symm
            rw [hx_eq] at hadj₁ hxS ⊢
            have hG₁_eq : G₁ = G \ F₀ := by
              dsimp only [G₁, F₀]; rw [maResidualGraph_succ, maResidualGraph_zero]
            have hadj_sdiff : (G \ F₀).Adj (v c₀) (v j) := hG₁_eq ▸ hadj₁
            have hadj_G : G.Adj (v c₀) (v j) := hadj_sdiff.1
            have hnot_F₀ : ¬ F₀.Adj (v c₀) (v j) := hadj_sdiff.2
            rcases lt_trichotomy j c₀ with hjc | heq | hcj
            · have hm₀j : m₀ ≤ j := by
                by_contra! hjm₀
                exact no_edge_crossing_of_backDegree_eq_zero hv hm₀_zero hjm₀ hm₀_lt.le hadj_G.symm
              exact hI_iff j hm₀j hjc
            · rw [heq] at hadj_G
              exact absurd hadj_G (G.loopless.irrefl (v c₀))
            · let L := Finset.univ.filter fun l : Fin n ↦ l < j ∧ G.Adj (v l) (v j)
              have hL_ne : L.Nonempty := ⟨c₀, mem_filter.mpr ⟨mem_univ _, hcj, hadj_G⟩⟩
              let l := L.min' hL_ne
              rcases (mem_filter.mp (min'_mem L hL_ne)).2 with ⟨hlj, hladj⟩
              have hadj_l_F₀ : F₀.Adj (v l) (v j) := by
                rw [orderingForest_adj_of_lt G v hlj]
                exact ⟨hladj, fun r hrl hradj ↦ not_le_of_gt hrl
                  (min'_le L r (mem_filter.mpr ⟨mem_univ _, hrl.trans hlj, hradj⟩))⟩
              have hlc₀ : l < c₀ :=
                lt_of_le_of_ne (min'_le L c₀ (mem_filter.mpr ⟨mem_univ _, hcj, hadj_G⟩))
                  fun hEq ↦ hnot_F₀ (hEq ▸ hadj_l_F₀)
              have hm₀l : m₀ ≤ l := by
                by_contra! hlm₀
                exact no_edge_crossing_of_backDegree_eq_zero hv hm₀_zero hlm₀
                  (hm₀_lt.trans hcj).le hladj
              rw [← hF₀_iff (v l) (v j) (hlt_c₀_not_S l hlc₀) hxS hadj_l_F₀]
              exact hI_iff l hm₀l hlc₀
          by_cases hm₀A : v m₀ ∈ A
          · exact Or.inl fun b hbS hbA hadj₁ ↦ hbA ((hG₁_nbr_iff b hbS hadj₁).mpr hm₀A)
          · exact Or.inr fun a haA hadj₁ ↦
              hm₀A ((hG₁_nbr_iff a (Finset.disjoint_left.mp hAS haA) hadj₁).mp haA)
      rcases hdich with hno_B | hno_A
      · let A' := insert s₀ A
        have hA'S' : Disjoint A' S' :=
          disjoint_insert_left.mpr ⟨notMem_erase s₀ S, hAS.mono_right (erase_subset s₀ S)⟩
        have hno_H₁' : ∀ a ∈ A', ∀ b ∉ S', b ∉ A' → ¬ H₁.Adj a b := by
          intro a ha' b hbS' hbA'
          have hb_ne : b ≠ s₀ := fun hEq ↦ hbA' (hEq ▸ mem_insert_self s₀ A)
          have hbS : b ∉ S := fun hbS ↦ hbS' (mem_erase.mpr ⟨hb_ne, hbS⟩)
          have hbA : b ∉ A := fun hbA ↦ hbA' (mem_insert_of_mem hbA)
          rcases mem_insert.mp ha' with rfl | haA
          · exact fun h ↦ hno_B b hbS hbA (hH₁_le h)
          · exact hno_H₁ a haA b hbS hbA
        have hres := ih hG₁_ma hF'₁ hS'_card hA'S' hno_H₁'
        intro a haA b hbS hbA
        have hb_ne : b ≠ s₀ := fun hEq ↦ hbS (hEq ▸ hs₀_S)
        exact hres a (mem_insert_of_mem haA) b (fun h ↦ hbS (erase_subset s₀ S h))
          (fun h ↦ (mem_insert.mp h).elim hb_ne hbA)
      · have hAS' : Disjoint A S' := hAS.mono_right (erase_subset s₀ S)
        have hno_H₁' : ∀ a ∈ A, ∀ b ∉ S', b ∉ A → ¬ H₁.Adj a b := by
          intro a haA b hbS' hbA
          by_cases hbs₀ : b = s₀
          · subst hbs₀
            exact fun h ↦ hno_A a haA (hH₁_le h.symm)
          · exact hno_H₁ a haA b (fun hbS ↦ hbS' (mem_erase.mpr ⟨hbs₀, hbS⟩)) hbA
        have hres := ih hG₁_ma hF'₁ hS'_card hAS' hno_H₁'
        intro a haA b hbS hbA
        exact hres a haA b (fun h ↦ hbS (erase_subset s₀ S h)) hbA
    · rw [not_nonempty_iff_eq_empty] at hS_ne
      subst hS_ne
      exact ih hG₁_ma hF'₁ (by simp) (Finset.disjoint_empty_right A) hno_H₁

/-- **Lemma 2.2 (Local vertex-connectivity certificate version, , Section 2 p. 5 &
Section 3 p. 8)**: for any MA ordering `v` of `G`, any `k ≥ 1`, and any maximal forest `F'` of
`maResidualGraph G v (k - 1)`, `maSpanningSubgraph G v (k - 1) ⊔ F'` is a local `k`-connectivity
certificate of `G`. -/
theorem isLocalVertexConnCert_maSpanningSubgraph_sup_of_isMaximalForest [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {v : Fin n ≃ V}
    (hv : IsMAOrdering G v) {k : ℕ} (hk : 1 ≤ k) {F' : SimpleGraph V}
    (hF' : IsMaximalForest (maResidualGraph G v (k - 1)) F') :
    IsLocalVertexConnCert G (maSpanningSubgraph G v (k - 1) ⊔ F') k := by
  classical
  let H := maSpanningSubgraph G v (k - 1) ⊔ F'
  have hHG : H ≤ G := sup_le (maSpanningSubgraph_le G v (k - 1))
    ((isMaximalForest_iff.mp hF').1.trans (maResidualGraph_le G v (k - 1)))
  refine isLocalVertexConnCert_iff.mpr ⟨hHG, fun u w l hlk hG ↦ ?_⟩
  rw [isVertexReachable_def] at hG ⊢
  intro s hs hu hw
  let S : Finset V := s.toFinset
  have hS_lt_l : #S < l := by
    have henc : (#S : ℕ∞) < (l : ℕ∞) := by
      rwa [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
    exact_mod_cast henc
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  simp only [Nat.add_sub_cancel] at hF' H
  have hS_lt : #S < m + 1 := lt_of_lt_of_le hS_lt_l hlk
  let A : Finset V := Finset.univ.filter fun a : V ↦
    ∃ ha : a ∉ s, (H.induce sᶜ).Reachable ⟨u, hu⟩ ⟨a, ha⟩
  have hAS : Disjoint A S := by
    rw [Finset.disjoint_left]
    intro a haA haS
    rcases (mem_filter.mp haA).2 with ⟨ha, _⟩
    exact ha (Set.mem_toFinset.mp haS)
  have hno_H : ∀ a ∈ A, ∀ b ∉ S, b ∉ A → ¬ H.Adj a b := by
    intro a haA b hbS hbA hadj
    rcases (mem_filter.mp haA).2 with ⟨ha, hreach_a⟩
    have hb : b ∉ s := fun hbs ↦ hbS (Set.mem_toFinset.mpr hbs)
    have hreach_b : (H.induce sᶜ).Reachable ⟨u, hu⟩ ⟨b, hb⟩ :=
      hreach_a.trans (SimpleGraph.Adj.reachable hadj)
    exact hbA (mem_filter.mpr ⟨mem_univ _, hb, hreach_b⟩)
  have hno_G := no_adj_of_no_adj_maSpanningSubgraph_sup hv hF' hS_lt hAS hno_H
  obtain ⟨p⟩ := hG hs hu hw
  have hwalk : ∀ {x y : (sᶜ : Set V)}, (G.induce sᶜ).Walk x y → x.1 ∈ A → y.1 ∈ A := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons x z _ hxz _ ih =>
      intro hxA
      have hzA : z.1 ∈ A := by
        by_contra hzA
        exact hno_G x.1 hxA z.1 (fun h ↦ z.2 (Set.mem_toFinset.mp h)) hzA hxz
      exact ih hzA
  have huA : u ∈ A := mem_filter.mpr ⟨mem_univ _, hu, Reachable.rfl⟩
  have hwA : w ∈ A := hwalk p huA
  rcases (mem_filter.mp hwA).2 with ⟨_, hreach_w⟩
  exact hreach_w

/-- **Lemma 2.1 (Local vertex-connectivity certificate version, , Section 2
p. 4 & Section 3 line 516, p. 8)**: for any MA ordering `v` of `G` and any `k : ℕ`,
`maSpanningSubgraph G v k` is a local `k`-connectivity certificate of `G`. -/
theorem isLocalVertexConnCert_maSpanningSubgraph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {v : Fin n ≃ V}
    (hv : IsMAOrdering G v) (k : ℕ) :
    IsLocalVertexConnCert G (maSpanningSubgraph G v k) k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine isLocalVertexConnCert_iff.mpr ⟨maSpanningSubgraph_le G v 0, fun u w l hl _ ↦ ?_⟩
    obtain rfl : l = 0 := Nat.le_zero.mp hl
    exact IsVertexReachable.zero
  · have hEq : maSpanningSubgraph G v k =
        maSpanningSubgraph G v (k - 1) ⊔ iteratedOrderingForest G v (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, maSpanningSubgraph_succ]
    rw [hEq]
    exact isLocalVertexConnCert_maSpanningSubgraph_sup_of_isMaximalForest hv hk
      (isMaximalForest_iteratedOrderingForest hv (k - 1))

/-- **Lemma 2.2 (Vertex-connected version, , Section 2, p. 5)**: if `G` is
`k`-connected (`k ≥ 1`), `v` is an MA ordering of `G`, and `F'` is a maximal forest in
`G - E_{k-1} = maResidualGraph G v (k - 1)`, then `G_k' = maSpanningSubgraph G v (k - 1) ⊔ F'` is
a `k`-connected spanning subgraph of `G`. -/
theorem isVertexConnected_maSpanningSubgraph_sup_of_isMaximalForest [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {v : Fin n ≃ V}
    (hv : IsMAOrdering G v) {k : ℕ} (hk : 1 ≤ k) (hG : G.IsVertexConnected k)
    {F' : SimpleGraph V} (hF' : IsMaximalForest (maResidualGraph G v (k - 1)) F') :
    (maSpanningSubgraph G v (k - 1) ⊔ F').IsVertexConnected k :=
  (isLocalVertexConnCert_maSpanningSubgraph_sup_of_isMaximalForest hv hk hF').isVertexConnected hG

/-- **Lemma 2.1 (Vertex-connected version, , Section 2, p. 4)**: if `G` is
`k`-connected and `v` is an MA ordering of `G`, then `G_k = maSpanningSubgraph G v k` is a
`k`-connected spanning subgraph of `G`. -/
theorem isVertexConnected_maSpanningSubgraph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {v : Fin n ≃ V}
    (hv : IsMAOrdering G v) {k : ℕ} (hG : G.IsVertexConnected k) :
    (maSpanningSubgraph G v k).IsVertexConnected k :=
  (isLocalVertexConnCert_maSpanningSubgraph hv k).isVertexConnected hG

/-- If `s ⊆ (maResidualGraph G v k).edgeSet`, then `maSpanningSubgraph G v k ≤ G.deleteEdges s`. -/
theorem maSpanningSubgraph_le_deleteEdges_of_subset_maResidualGraph
    (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V) (k : ℕ)
    {s : Set (Sym2 V)} (hs : s ⊆ (maResidualGraph G v k).edgeSet) :
    maSpanningSubgraph G v k ≤ G.deleteEdges s := by
  intro x y hadj
  rw [deleteEdges_adj]
  refine ⟨maSpanningSubgraph_le G v k hadj, fun hmem ↦ ?_⟩
  have hres : (maResidualGraph G v k).Adj x y := hs hmem
  exact SimpleGraph.disjoint_left.mp
    (disjoint_maResidualGraph_maSpanningSubgraph G v k) x y hres hadj

/-- If `F' ≤ G` and `s : Set (Sym2 V)` is disjoint from both
`(maSpanningSubgraph G v (k - 1)).edgeSet` and `F'.edgeSet`, then
`maSpanningSubgraph G v (k - 1) ⊔ F' ≤ G.deleteEdges s`. -/
theorem maSpanningSubgraph_sup_le_deleteEdges (G : SimpleGraph V) {n : ℕ} (v : Fin n ≃ V)
    (k : ℕ) {F' : SimpleGraph V} (hF' : F' ≤ G) {s : Set (Sym2 V)}
    (hs₁ : Disjoint s (maSpanningSubgraph G v (k - 1)).edgeSet)
    (hs₂ : Disjoint s F'.edgeSet) :
    maSpanningSubgraph G v (k - 1) ⊔ F' ≤ G.deleteEdges s := by
  intro x y hadj
  rw [deleteEdges_adj]
  rcases hadj with h1 | h2
  · exact ⟨maSpanningSubgraph_le G v (k - 1) h1,
      fun hmem ↦ Set.disjoint_left.mp hs₁ hmem h1⟩
  · exact ⟨hF' h2, fun hmem ↦ Set.disjoint_left.mp hs₂ hmem h2⟩

end Papers.arxiv_2608_03643
