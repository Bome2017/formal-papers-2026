module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Jakovac, Sandi Klavžar, Mirjana
   Mikalački, Andrej Taranenko, "Maker-Breaker Sabotage Game", arXiv:2606.27120,
   https://arxiv.org/abs/2606.27120. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2606_27120.BasicClasses
public import Papers.arxiv_2606_27120.Game

/-!
# Generalized Sierpiński Graphs: Prefix Copies and General Bounds

Formalization of the generalized Sierpiński graph structure and Proposition
`\label{prp:generalized-sierpinski-bounds}` from Subsection 5.2 of
Jakovac, Klavžar, Mikalački, and Taranenko, *Maker-Breaker Sabotage Game* (`arXiv:2606.27120`),
under standard Lean axioms:

* **Prefix copies and unique linking neighbors**: `sameSierpinskiCopy`, `sierpinskiCopyEmb`,
  `sierpinskiCopyFinset`, `sierpinski_linking_spec`, `sierpinski_linking_unique`, and
  `sierpinski_linking_adj_of_lt`.
* **General bounds**:
  `sabotageBlockerVal_sierpinski_copy_trap` and `sabotageNumber_sierpinskiGraph_bounds`, proving
  $\mathrm{sab}(G) \le \mathrm{sab}(S_G^k) \le n(G) + 1$ for every connected finite graph $G$
  and every $k \ge 1$.
* **Lower-bound sharpness**: `sabotageNumber_starGraph` and
  `sabotageNumber_sierpinskiGraph_starGraph`, proving
  $\mathrm{sab}(S_{K_{1, n}}^k) = \mathrm{sab}(K_{1, n}) = 3$ for all $n \ge 3$ and $k \ge 1$.
-/

public section

namespace Papers.arxiv_2606_27120

open SimpleGraph

/-! ### Prefix Copies and Unique Linking Neighbors in $S_G^{r+1}$ -/

section SierpinskiStructure

variable {V : Type*}

/-- Two words `x, y : Fin (r + 1) → V` lie in the same `G`-copy of `G.sierpinskiGraph (r + 1)`
when they agree on all coordinates strictly before `Fin.last r`. -/
def sameSierpinskiCopy (r : ℕ) (x y : Fin (r + 1) → V) : Prop :=
  ∀ i < Fin.last r, x i = y i

theorem sameSierpinskiCopy_def (r : ℕ) (x y : Fin (r + 1) → V) :
    sameSierpinskiCopy r x y ↔ ∀ i < Fin.last r, x i = y i := Iff.rfl

instance instDecidableRelSameSierpinskiCopy [DecidableEq V] (r : ℕ) :
    DecidableRel (sameSierpinskiCopy (V := V) r) :=
  fun _ _ ↦ decidable_of_iff _ (sameSierpinskiCopy_def r _ _).symm

theorem sameSierpinskiCopy.refl (r : ℕ) (x : Fin (r + 1) → V) : sameSierpinskiCopy r x x :=
  fun _ _ ↦ rfl

theorem sameSierpinskiCopy.symm {r : ℕ} {x y : Fin (r + 1) → V} (h : sameSierpinskiCopy r x y) :
    sameSierpinskiCopy r y x :=
  fun i hi ↦ (h i hi).symm

theorem sameSierpinskiCopy.trans {r : ℕ} {x y z : Fin (r + 1) → V}
    (hxy : sameSierpinskiCopy r x y) (hyz : sameSierpinskiCopy r y z) :
    sameSierpinskiCopy r x z :=
  fun i hi ↦ (hxy i hi).trans (hyz i hi)

/-- Inside the same `G`-copy, adjacency in `G.sierpinskiGraph (r + 1)` reduces to adjacency of
the final entries in `G`. -/
theorem sierpinskiGraph_succ_adj_of_sameCopy {G : SimpleGraph V} {r : ℕ}
    {x y : Fin (r + 1) → V} (h : sameSierpinskiCopy r x y) :
    (G.sierpinskiGraph (r + 1)).Adj x y ↔ G.Adj (x (Fin.last r)) (y (Fin.last r)) := by
  rw [sierpinskiGraph_adj_iff]
  refine ⟨fun ⟨p, _, hadj, _⟩ ↦ ?_, fun hadj ↦ ⟨Fin.last r, h, hadj, fun i hi ↦
    (not_lt_of_ge (Fin.le_last i) hi).elim⟩⟩
  rcases eq_or_lt_of_le (Fin.le_last p) with rfl | hp
  · exact hadj
  · exact absurd (h p hp) (G.ne_of_adj hadj)

private lemma snoc_injective {r : ℕ} (s : Fin r → V) :
    Function.Injective (fun v : V ↦ (Fin.snoc s v : Fin (r + 1) → V)) :=
  fun _ _ h ↦ by simpa using congrFun h (Fin.last r)

/-- Canonical graph embedding `v ↦ Fin.snoc s v` of `G` onto the copy of `G` indexed by prefix
`s : Fin r → V` inside `G.sierpinskiGraph (r + 1)`. -/
def sierpinskiCopyEmb (G : SimpleGraph V) (r : ℕ) (s : Fin r → V) :
    G ↪g G.sierpinskiGraph (r + 1) where
  toEmbedding := ⟨fun v : V ↦ (Fin.snoc s v : Fin (r + 1) → V), snoc_injective s⟩
  map_rel_iff' {v w} := by
    have hsame : sameSierpinskiCopy r (Fin.snoc s v) (Fin.snoc s w) := by
      intro i hi
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hi)
      simp
    change (G.sierpinskiGraph (r + 1)).Adj (Fin.snoc s v) (Fin.snoc s w) ↔ G.Adj v w
    rw [sierpinskiGraph_succ_adj_of_sameCopy hsame]
    simp

@[simp, grind =]
theorem sierpinskiCopyEmb_apply (G : SimpleGraph V) (r : ℕ) (s : Fin r → V) (v : V) :
    sierpinskiCopyEmb G r s v = (Fin.snoc s v : Fin (r + 1) → V) := by
  rfl

/-- Characterization of linking edges in `G.sierpinskiGraph (r + 1)`: if `x` and `y` are adjacent
in different `G`-copies, there is a unique index `p < Fin.last r` where `x` differs from
`x (Fin.last r)`, `G.Adj (x p) (x (Fin.last r))`, `x i = x (Fin.last r)` for all `i > p`, and `y`
is obtained from `x` by swapping `x p` and `x (Fin.last r)` on `i ≥ p`. -/
theorem sierpinski_linking_spec {G : SimpleGraph V} {r : ℕ} {x y : Fin (r + 1) → V}
    (hadj : (G.sierpinskiGraph (r + 1)).Adj x y) (hdiff : ¬ sameSierpinskiCopy r x y) :
    ∃ p : Fin (r + 1), p < Fin.last r ∧ x p ≠ x (Fin.last r) ∧
      G.Adj (x p) (x (Fin.last r)) ∧ (∀ i > p, x i = x (Fin.last r)) ∧
      ∀ i : Fin (r + 1),
        y i = if i < p then x i else if i = p then x (Fin.last r) else x p := by
  obtain ⟨p, hlt, hadj_p, hgt⟩ := sierpinskiGraph_adj_iff.mp hadj
  have hp_lt : p < Fin.last r := lt_of_le_of_ne (Fin.le_last p) fun hpeq ↦
    hdiff fun i hi ↦ hlt i (hpeq ▸ hi)
  obtain ⟨hx_last, hy_last⟩ := hgt (Fin.last r) hp_lt
  refine ⟨p, hp_lt, ?_, hx_last ▸ hadj_p, fun i hi ↦ (hgt i hi).1.trans hx_last.symm, fun i ↦ ?_⟩
  · rw [hx_last]; exact G.ne_of_adj hadj_p
  · split_ifs with hip hipeq
    · exact (hlt i hip).symm
    · exact hipeq ▸ hx_last.symm
    · exact (hgt i (lt_of_le_of_ne (not_lt.mp hip) (Ne.symm hipeq))).2

/-- Every vertex `x : Fin (r + 1) → V` is incident to at most one linking edge in
`G.sierpinskiGraph (r + 1)`. -/
theorem sierpinski_linking_unique {G : SimpleGraph V} {r : ℕ} {x y₁ y₂ : Fin (r + 1) → V}
    (hadj₁ : (G.sierpinskiGraph (r + 1)).Adj x y₁) (hdiff₁ : ¬ sameSierpinskiCopy r x y₁)
    (hadj₂ : (G.sierpinskiGraph (r + 1)).Adj x y₂) (hdiff₂ : ¬ sameSierpinskiCopy r x y₂) :
    y₁ = y₂ := by
  obtain ⟨p₁, _, hp₁_ne, _, hp₁_gt, hy₁⟩ := sierpinski_linking_spec hadj₁ hdiff₁
  obtain ⟨p₂, _, hp₂_ne, _, hp₂_gt, hy₂⟩ := sierpinski_linking_spec hadj₂ hdiff₂
  have hp_eq : p₁ = p₂ := by
    rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
    · exact absurd (hp₁_gt p₂ hlt) hp₂_ne
    · rfl
    · exact absurd (hp₂_gt p₁ hgt) hp₁_ne
  subst hp_eq
  exact funext fun i ↦ (hy₁ i).trans (hy₂ i).symm

/-- Construction of the linking neighbor of `x` when `p < Fin.last r` satisfies
`G.Adj (x p) (x (Fin.last r))` and `x i = x (Fin.last r)` for all `i > p`. -/
theorem sierpinski_linking_adj_of_lt {G : SimpleGraph V} {r : ℕ} {x : Fin (r + 1) → V}
    {p : Fin (r + 1)} (hp : p < Fin.last r) (hadj : G.Adj (x p) (x (Fin.last r)))
    (hgt : ∀ i > p, x i = x (Fin.last r)) :
    let y : Fin (r + 1) → V :=
      fun i ↦ if i < p then x i else if i = p then x (Fin.last r) else x p
    (G.sierpinskiGraph (r + 1)).Adj x y ∧ ¬ sameSierpinskiCopy r x y := by
  intro y
  refine ⟨sierpinskiGraph_adj_iff.mpr ⟨p, fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩, fun hsame ↦ ?_⟩
  · simp [y, hi]
  · have : y p = x (Fin.last r) := by simp [y]
    rwa [this]
  · have h1 : ¬ i < p := not_lt.mpr hi.le
    have h2 : i ≠ p := ne_of_gt hi
    simp [y, h1, h2, hgt i hi]
  · have hxp := hsame p hp
    have hyp : y p = x (Fin.last r) := by simp [y]
    rw [hxp, hyp] at hadj
    exact G.loopless.irrefl _ hadj

/-- The finset of vertices in the `G`-copy of `G.sierpinskiGraph (r + 1)` indexed by prefix
`s : Fin r → V`. -/
def sierpinskiCopyFinset (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) (s : Fin r → V) :
    Finset (Fin (r + 1) → V) :=
  Finset.univ.image (fun v : V ↦ (Fin.snoc s v : Fin (r + 1) → V))

@[simp, grind =]
theorem mem_sierpinskiCopyFinset {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    {s : Fin r → V} {x : Fin (r + 1) → V} :
    x ∈ sierpinskiCopyFinset V r s ↔ ∀ i : Fin r, x i.castSucc = s i := by
  simp only [sierpinskiCopyFinset, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, fun h ↦ ⟨x (Fin.last r), funext fun i ↦ ?_⟩⟩
  · rintro ⟨v, rfl⟩ i
    simp
  · rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hi
    · simp
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hi)
      simpa using (h j).symm

@[simp]
theorem card_sierpinskiCopyFinset (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) (s : Fin r → V) :
    (sierpinskiCopyFinset V r s).card = Fintype.card V :=
  (Finset.card_image_of_injective _ (snoc_injective s)).trans (Finset.card_univ)

theorem mem_sierpinskiCopyFinset_self {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (v : Fin (r + 1) → V) :
    v ∈ sierpinskiCopyFinset V r (Fin.init v) :=
  mem_sierpinskiCopyFinset.mpr fun _ ↦ rfl

theorem mem_sierpinskiCopyFinset_init_iff {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} {v x : Fin (r + 1) → V} :
    x ∈ sierpinskiCopyFinset V r (Fin.init v) ↔ sameSierpinskiCopy r v x := by
  rw [mem_sierpinskiCopyFinset, sameSierpinskiCopy_def]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ (h i.castSucc (Fin.castSucc_lt_last i)).symm⟩
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hi)
  exact (h j).symm

/-- Re-indexing a `G`-copy finset by the prefix `Fin.init v` of any member `v`. -/
theorem sierpinskiCopyFinset_eq_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} {s : Fin r → V} {v : Fin (r + 1) → V} (hv : v ∈ sierpinskiCopyFinset V r s) :
    sierpinskiCopyFinset V r s = sierpinskiCopyFinset V r (Fin.init v) := by
  ext x; simp only [mem_sierpinskiCopyFinset]
  exact ⟨fun hx i ↦ (hx i).trans (mem_sierpinskiCopyFinset.mp hv i).symm,
    fun hx i ↦ (hx i).trans (mem_sierpinskiCopyFinset.mp hv i)⟩

/-- Distinct vertices in the same copy of `completeGraph (Fin p)` inside its Sierpiński graph are
adjacent. -/
theorem completeGraph_sierpinskiCopy_adj {p r : ℕ} {s : Fin r → Fin p}
    {a b : Fin (r + 1) → Fin p}
    (ha : a ∈ sierpinskiCopyFinset (Fin p) r s) (hb : b ∈ sierpinskiCopyFinset (Fin p) r s)
    (hab : a ≠ b) :
    ((completeGraph (Fin p)).sierpinskiGraph (r + 1)).Adj a b :=
  sierpinskiGraph_adj_iff.mpr ⟨Fin.last r,
    fun i hi ↦ by
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hi)
      exact (mem_sierpinskiCopyFinset.mp ha j).trans (mem_sierpinskiCopyFinset.mp hb j).symm,
    fun hlast ↦ hab (funext fun i ↦ by
      rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hi
      · exact hlast
      · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hi)
        exact (mem_sierpinskiCopyFinset.mp ha j).trans (mem_sierpinskiCopyFinset.mp hb j).symm),
    fun i hi ↦ (not_lt_of_ge (Fin.le_last i) hi).elim⟩

end SierpinskiStructure

/-! ### General Bounds and Sharpness -/

section GeneralizedSierpinskiBounds

private lemma sabotageBlockerVal_sierpinski_copy_trap_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} {s : Fin r → V} :
    ∀ n : ℕ, ∀ (v : Fin (r + 1) → V) (vis : Finset (Fin (r + 1) → V))
      (rem : Finset (Sym2 (Fin (r + 1) → V))),
      rem.card ≤ n →
      rem ⊆ (G.sierpinskiGraph (r + 1)).edgeFinset →
      v ∈ sierpinskiCopyFinset V r s →
      sabotageBlockerVal v vis rem ≤
        (vis \ sierpinskiCopyFinset V r s).card + Fintype.card V
  | 0, v, vis, rem, hcard, _, _ => by
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard), sabotageBlockerVal_empty,
        ← Finset.card_sdiff_add_card_inter vis (sierpinskiCopyFinset V r s),
        ← card_sierpinskiCopyFinset V r s]
      exact Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _
  | n + 1, v, vis, rem, hcard, hrem, hvC => by
      have hsdiff_le : vis.card ≤ (vis \ sierpinskiCopyFinset V r s).card + Fintype.card V := by
        rw [← Finset.card_sdiff_add_card_inter vis (sierpinskiCopyFinset V r s),
          ← card_sierpinskiCopyFinset V r s]
        exact Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _
      rcases rem.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
      · simpa using hsdiff_le
      · rw [sabotageBlockerVal_le_iff ⟨e₀, he₀⟩]
        have hsame_v : ∀ z, z ∈ sierpinskiCopyFinset V r s ↔ sameSierpinskiCopy r v z := fun z ↦ by
          rw [sierpinskiCopyFinset_eq_of_mem hvC, mem_sierpinskiCopyFinset_init_iff]
        by_cases hlink : ∃ y, y ∉ sierpinskiCopyFinset V r s ∧ s(v, y) ∈ rem
        · obtain ⟨y, hyC, hvy_mem⟩ := hlink
          refine ⟨s(v, y), hvy_mem, sabotageRunnerVal_le_iff.mpr ⟨hsdiff_le, fun z _ hz_mem ↦ ?_⟩⟩
          have hzC : z ∈ sierpinskiCopyFinset V r s := by
            by_contra hzC
            have hadj_vy : (G.sierpinskiGraph (r + 1)).Adj v y :=
              (G.sierpinskiGraph (r + 1)).mem_edgeSet.mp (mem_edgeFinset.mp (hrem hvy_mem))
            have hadj_vz : (G.sierpinskiGraph (r + 1)).Adj v z :=
              (G.sierpinskiGraph (r + 1)).mem_edgeSet.mp
                (mem_edgeFinset.mp (hrem (Finset.mem_of_mem_erase hz_mem)))
            have hzy := sierpinski_linking_unique hadj_vz ((hsame_v z).not.mp hzC)
              hadj_vy ((hsame_v y).not.mp hyC)
            exact (Finset.mem_erase.mp hz_mem).1 (congrArg (fun u ↦ s(v, u)) hzy)
          have hlt : ((rem.erase s(v, y)).erase s(v, z)).card ≤ n := by
            have := Finset.card_erase_lt_of_mem hvy_mem
            have := Finset.card_erase_le (s := rem.erase s(v, y)) (a := s(v, z)); omega
          have hsub' : (rem.erase s(v, y)).erase s(v, z) ⊆
              (G.sierpinskiGraph (r + 1)).edgeFinset :=
            (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hrem)
          have hih := sabotageBlockerVal_sierpinski_copy_trap_aux n z (insert z vis) _
            hlt hsub' hzC
          rwa [Finset.insert_sdiff_of_mem vis hzC] at hih
        · push Not at hlink
          refine ⟨e₀, he₀, sabotageRunnerVal_le_iff.mpr ⟨hsdiff_le, fun z _ hz_mem ↦ ?_⟩⟩
          have hzC : z ∈ sierpinskiCopyFinset V r s := by
            by_contra hzC
            exact hlink z hzC (Finset.mem_of_mem_erase hz_mem)
          have hlt : ((rem.erase e₀).erase s(v, z)).card ≤ n := by
            have := Finset.card_erase_lt_of_mem he₀
            have := Finset.card_erase_le (s := rem.erase e₀) (a := s(v, z)); omega
          have hsub' : (rem.erase e₀).erase s(v, z) ⊆
              (G.sierpinskiGraph (r + 1)).edgeFinset :=
            (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hrem)
          have hih := sabotageBlockerVal_sierpinski_copy_trap_aux n z (insert z vis) _
            hlt hsub' hzC
          rwa [Finset.insert_sdiff_of_mem vis hzC] at hih

/-- Copy-trapping strategy of Proposition `\label{prp:generalized-sierpinski-bounds}`: starting at
`v` on Blocker's turn, Blocker deletes the unique linking edge incident to Runner's current vertex
at each step, trapping Runner inside `v`'s `G`-copy and limiting visited vertices to at most
`(vis \ C).card + Fintype.card V`. -/
theorem sabotageBlockerVal_sierpinski_copy_trap {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    {v : Fin (r + 1) → V} {vis : Finset (Fin (r + 1) → V)}
    {rem : Finset (Sym2 (Fin (r + 1) → V))}
    (hrem : rem ⊆ (G.sierpinskiGraph (r + 1)).edgeFinset) :
    sabotageBlockerVal v vis rem ≤
      (vis \ sierpinskiCopyFinset V r (Fin.init v)).card + Fintype.card V :=
  sabotageBlockerVal_sierpinski_copy_trap_aux rem.card v vis rem le_rfl hrem
    (mem_sierpinskiCopyFinset_self v)

/-- **Proposition `\label{prp:generalized-sierpinski-bounds}`** (bounds): for every connected
finite graph `G` and every `k ≥ 1`, `sabotageNumber G ≤ sabotageNumber (G.sierpinskiGraph k)` and
`sabotageNumber (G.sierpinskiGraph k) ≤ Fintype.card V + 1`. -/
theorem sabotageNumber_sierpinskiGraph_bounds {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {k : ℕ} (hk : 1 ≤ k) :
    sabotageNumber G ≤ sabotageNumber (G.sierpinskiGraph k) ∧
      sabotageNumber (G.sierpinskiGraph k) ≤ Fintype.card V + 1 := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have hneV : Nonempty V := hconn.nonempty
  refine ⟨?_, ?_⟩
  · exact sabotageNumber_le_of_isContained hconn
      ⟨(sierpinskiCopyEmb G r fun _ ↦ hneV.some).toCopy⟩
  · rcases (G.sierpinskiGraph (r + 1)).edgeSet.eq_empty_or_nonempty with hempty | hne
    · rw [sabotageNumber_eq_one_of_edgeSet_eq_empty hempty]
      omega
    · rw [sabotageNumber_le_iff_of_edgeSet_nonempty hne]
      intro u v _
      have hvC : v ∈ sierpinskiCopyFinset V r (Fin.init v) := mem_sierpinskiCopyFinset_self v
      have hsdiff : ({u, v} \ sierpinskiCopyFinset V r (Fin.init v)).card ≤ 1 := by
        have hsub : ({u, v} : Finset (Fin (r + 1) → V)) \
            sierpinskiCopyFinset V r (Fin.init v) ⊆ {u} := by
          intro x hx
          rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hx).1 with hxu | hxv
          · exact Finset.mem_singleton.mpr hxu
          · exact absurd (Finset.mem_singleton.mp hxv ▸ hvC) (Finset.mem_sdiff.mp hx).2
        exact (Finset.card_le_card hsub).trans (by simp)
      exact (sabotageBlockerVal_sierpinski_copy_trap (Finset.erase_subset _ _)).trans (by omega)

/-! #### Lower-Bound Sharpness via Star Graphs $K_{1, n}$ ($n \ge 3$) -/

private lemma starGraph_sierpinski_leaf_degree_le_two {n r : ℕ}
    {x : Fin (r + 1) → Fin (n + 1)} (hx : x (Fin.last r) ≠ 0) :
    ((starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)).degree x ≤ 2 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  let c : Fin (r + 1) → Fin (n + 1) := Function.update x (Fin.last r) 0
  have hsame_c : ∀ z, ((starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)).Adj x z →
      sameSierpinskiCopy r x z → z = c := by
    intro z hadj hsame
    have hstar := (sierpinskiGraph_succ_adj_of_sameCopy hsame).mp hadj
    rw [starGraph_adj] at hstar
    have hz0 : z (Fin.last r) = 0 := hstar.2.resolve_left hx
    exact funext fun i ↦ by
      rcases eq_or_lt_of_le (Fin.le_last i) with rfl | hi
      · simp [c, hz0]
      · simp [c, ne_of_lt hi, (hsame i hi).symm]
  by_cases hlink : ∃ y, ((starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)).Adj x y ∧
      ¬ sameSierpinskiCopy r x y
  · obtain ⟨y₀, hadj₀, hdiff₀⟩ := hlink
    have hsub : ((starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)).neighborFinset x ⊆
        {c, y₀} := by
      intro z hz
      have hadj := (mem_neighborFinset _ x z).mp hz
      by_cases hsame : sameSierpinskiCopy r x z
      · simp [hsame_c z hadj hsame]
      · simp [sierpinski_linking_unique hadj hsame hadj₀ hdiff₀]
    exact (Finset.card_le_card hsub).trans (by simpa using Finset.card_insert_le c {y₀})
  · push Not at hlink
    have hsub : ((starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)).neighborFinset x ⊆ {c} := by
      intro z hz
      have hadj := (mem_neighborFinset _ x z).mp hz
      simp [hsame_c z hadj (hlink z hadj)]
    exact (Finset.card_le_card hsub).trans (by simp)

private lemma starGraph_sierpinski_center_adj_ne_zero {n r : ℕ}
    {x y : Fin (r + 1) → Fin (n + 1)} (hx : x (Fin.last r) = 0)
    (hadj : ((starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)).Adj x y) :
    y (Fin.last r) ≠ 0 := by
  by_cases hsame : sameSierpinskiCopy r x y
  · have hstar := (sierpinskiGraph_succ_adj_of_sameCopy hsame).mp hadj
    rw [hx, starGraph_adj_center_iff] at hstar
    exact hstar.symm
  · obtain ⟨p, hp, _, hadj_p, _, hy⟩ := sierpinski_linking_spec hadj hsame
    have hylast : y (Fin.last r) = x p := by
      have hnot_lt : ¬ Fin.last r < p := not_lt.mpr (Fin.le_last p)
      simpa [hnot_lt, ne_of_gt hp] using hy (Fin.last r)
    rw [hylast]
    intro hxp0
    rw [hxp0, hx] at hadj_p
    exact (starGraph 0).loopless.irrefl _ hadj_p

private lemma starGraph_sierpinski_blockerVal_leaf_le {n r : ℕ}
    {u x : Fin (r + 1) → Fin (n + 1)} {vis : Finset (Fin (r + 1) → Fin (n + 1))}
    {rem : Finset (Sym2 (Fin (r + 1) → Fin (n + 1)))}
    (hx : x (Fin.last r) ≠ 0)
    (hadj : ((starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)).Adj u x)
    (hnot_rem : s(u, x) ∉ rem)
    (hrem : rem ⊆ ((starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)).edgeFinset) :
    sabotageBlockerVal x vis rem ≤ vis.card := by
  classical
  let T := (starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)
  have hu_nb : u ∈ T.neighborFinset x := (mem_neighborFinset T x u).mpr hadj.symm
  have hdeg : ((T.neighborFinset x).erase u).card ≤ 1 := by
    have her : ((T.neighborFinset x).erase u).card = (T.neighborFinset x).card - 1 :=
      Finset.card_erase_of_mem hu_nb
    have hd : (T.neighborFinset x).card ≤ 2 := by
      rw [card_neighborFinset_eq_degree]
      exact starGraph_sierpinski_leaf_degree_le_two hx
    omega
  rcases rem.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · simp
  · rw [sabotageBlockerVal_le_iff ⟨_, he₀⟩]
    by_cases hother : ∃ w, w ≠ x ∧ s(x, w) ∈ rem
    · obtain ⟨w, _, hw_mem⟩ := hother
      refine ⟨s(x, w), hw_mem, ?_⟩
      rw [sabotageRunnerVal_eq_card_of_forall]
      intro z _ hz_mem
      obtain ⟨hz_ne, hz_rem⟩ := Finset.mem_erase.mp hz_mem
      have hmem_er : ∀ y, s(x, y) ∈ rem → y ∈ (T.neighborFinset x).erase u := fun y hy ↦
        Finset.mem_erase.mpr ⟨fun hyu ↦ hnot_rem (hyu ▸ (by rwa [Sym2.eq_swap])),
          (mem_neighborFinset T x y).mpr (T.mem_edgeSet.mp (mem_edgeFinset.mp (hrem hy)))⟩
      exact hz_ne (congrArg (fun y ↦ s(x, y))
        (Finset.card_le_one_iff.mp hdeg (hmem_er z hz_rem) (hmem_er w hw_mem)))
    · push Not at hother
      refine ⟨e₀, he₀, ?_⟩
      rw [sabotageRunnerVal_eq_card_of_forall]
      exact fun z hzx hz_mem ↦ hother z hzx (Finset.mem_of_mem_erase hz_mem)

private lemma sabotageNumber_sierpinskiGraph_starGraph_le {n r : ℕ} (hn : 3 ≤ n) :
    sabotageNumber ((starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)) ≤ 3 := by
  classical
  have hne : ((starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)).edgeSet.Nonempty := by
    let c : Fin (r + 1) → Fin (n + 1) := fun _ ↦ 0
    let l : Fin (r + 1) → Fin (n + 1) := Function.update c (Fin.last r) ⟨1, by omega⟩
    have hadj : ((starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)).Adj c l :=
      (sierpinskiGraph_succ_adj_of_sameCopy fun i hi ↦ by simp [c, l, ne_of_lt hi]).mpr
        (by simp [c, l, Fin.ext_iff])
    exact ⟨s(c, l), ((starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)).mem_edgeSet.mpr hadj⟩
  rw [sabotageNumber_le_iff_of_edgeSet_nonempty hne]
  intro u v huv
  by_cases hv0 : v (Fin.last r) = 0
  · generalize hrem₀ :
        ((starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)).edgeFinset.erase s(u, v) = rem₀
    have hrem₀_sub : rem₀ ⊆ ((starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)).edgeFinset :=
      hrem₀ ▸ Finset.erase_subset _ _
    rcases rem₀.eq_empty_or_nonempty with hempty | ⟨e₀, he₀⟩
    · rw [hempty, sabotageBlockerVal_empty, Finset.card_pair huv.ne]; decide
    · rw [sabotageBlockerVal_le_iff ⟨_, he₀⟩]
      refine ⟨e₀, he₀, sabotageRunnerVal_le_iff.mpr
        ⟨(Finset.card_pair huv.ne).le.trans (by omega), fun w _ hw_mem ↦ ?_⟩⟩
      have hvw : ((starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)).Adj v w :=
        ((starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)).mem_edgeSet.mp
          (mem_edgeFinset.mp (hrem₀_sub (Finset.mem_of_mem_erase hw_mem)))
      have hw0 : w (Fin.last r) ≠ 0 := starGraph_sierpinski_center_adj_ne_zero hv0 hvw
      have hcard3 : (insert w ({u, v} : Finset (Fin (r + 1) → Fin (n + 1)))).card ≤ 3 :=
        (Finset.card_insert_le w {u, v}).trans (by rw [Finset.card_pair huv.ne])
      exact (starGraph_sierpinski_blockerVal_leaf_le hw0 hvw
        (fun hmem ↦ (Finset.mem_erase.mp hmem).1 rfl)
        ((Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hrem₀_sub))).trans hcard3
  · exact (starGraph_sierpinski_blockerVal_leaf_le hv0 huv
      (Finset.notMem_erase _ _) (Finset.erase_subset _ _)).trans
      ((Finset.card_pair huv.ne).le.trans (by omega))

/-- Lower-bound sharpness family for Proposition `\label{prp:generalized-sierpinski-bounds}`:
for every `n ≥ 3` and `k ≥ 1`,
`sabotageNumber ((starGraph (0 : Fin (n + 1))).sierpinskiGraph k) = 3`. -/
theorem sabotageNumber_sierpinskiGraph_starGraph {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    sabotageNumber ((starGraph (0 : Fin (n + 1))).sierpinskiGraph k) = 3 := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  apply le_antisymm (sabotageNumber_sierpinskiGraph_starGraph_le hn)
  let s : Fin r → Fin (n + 1) := fun _ ↦ 0
  let c : Fin (r + 1) → Fin (n + 1) := Fin.snoc s 0
  let f : Fin 3 → Fin (r + 1) → Fin (n + 1) := fun i ↦ Fin.snoc s ⟨i.1 + 1, by omega⟩
  have hf_sub : Finset.univ.image f ⊆
      ((starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)).neighborFinset c := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rw [mem_neighborFinset]
    refine (sierpinskiGraph_succ_adj_of_sameCopy fun j hj ↦ ?_).mpr ?_
    · obtain ⟨q, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hj)
      simp [c, f]
    · simp only [c, f, Fin.snoc_last, starGraph_adj_center_iff]
      intro h; have := congrArg Fin.val h; simp at this
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hlast := congrFun hij (Fin.last r)
    simp only [f, Fin.snoc_last, Fin.mk.injEq] at hlast
    exact Fin.ext (by omega)
  have hdeg : 3 ≤ ((starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)).degree c := by
    rw [← card_neighborFinset_eq_degree]
    calc 3 = (Finset.univ.image f).card := by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      _ ≤ (((starGraph (0 : Fin (n + 1))).sierpinskiGraph (r + 1)).neighborFinset c).card :=
          Finset.card_le_card hf_sub
  exact three_le_sabotageNumber_of_three_le_degree hdeg

/-- Every star graph $K_{1, n}$ ($n \ge 3$) has sabotage number `3`. -/
theorem sabotageNumber_starGraph {n : ℕ} (hn : 3 ≤ n) :
    sabotageNumber (starGraph (0 : Fin (n + 1))) = 3 := by
  rw [← iso_sabotageNumber_eq (sierpinskiGraphOneIso (starGraph (0 : Fin (n + 1))))]
  exact sabotageNumber_sierpinskiGraph_starGraph hn le_rfl

end GeneralizedSierpinskiBounds

end Papers.arxiv_2606_27120
