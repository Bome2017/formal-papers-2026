module

public import PaperLib.Combinatorics.StructuralDecomposition.Modular

/-!
# Chains and Characterization of Prime Graphs

Formalization of Section 2 (and the agreement/disagreement definitions of Section 1) of
Robert Brignall, Sean Mandrick, and Vincent Vatter,
*Chains and unique transitive orientations of prime graphs* (`arXiv:2609.08057`, 2026).

## Main declarations

- `Papers.arxiv_2609_08057.AgreesOn`, `Papers.arxiv_2609_08057.DisagreesOn`,
  `Papers.arxiv_2609_08057.isModule_iff_forall_agreesOn`
- `Papers.arxiv_2609_08057.IsPendantAt`, `Papers.arxiv_2609_08057.IsCoPendantAt`,
  `Papers.arxiv_2609_08057.IsChain`, `Papers.arxiv_2609_08057.IsChain.disagreesOn_prefix`,
  `Papers.arxiv_2609_08057.IsChain.take`, `Papers.arxiv_2609_08057.IsChain.concat_of_agreesOn_init`
- `Papers.arxiv_2609_08057.isChain_swap_first_two`,
  `Papers.arxiv_2609_08057.isChain_swap_first_two_iff` (`prop:chains-swap-first-two-elements`)
- `Papers.arxiv_2609_08057.IsChain.compl`,
  `Papers.arxiv_2609_08057.isChain_compl_iff` (`prop:chains-in-complement`)
- `Papers.arxiv_2609_08057.IsChain.connected_or_iso_sum_pathGraph`,
  `Papers.arxiv_2609_08057.IsChain.connected_or_isolated` (`prop:disconnected_chains`)
- `Papers.arxiv_2609_08057.isPrimeGraph_iff_forall_exists_chain` (`prop:chains-exist`)

## Source correspondence

Corresponds to `Gallai-chains.tex` (`sec:intro`, `sec:chains`):
- Section 1 (`sec:intro`): `Papers.arxiv_2609_08057.AgreesOn`,
  `Papers.arxiv_2609_08057.DisagreesOn`,
  `Papers.arxiv_2609_08057.isModule_iff_forall_agreesOn`.
- Section 2 (`sec:chains`): `Papers.arxiv_2609_08057.IsPendantAt`,
  `Papers.arxiv_2609_08057.IsCoPendantAt`, `Papers.arxiv_2609_08057.IsChain`,
  `Papers.arxiv_2609_08057.IsChain.disagreesOn_prefix`.
- `prop:chains-swap-first-two-elements`: `Papers.arxiv_2609_08057.isChain_swap_first_two`,
  `Papers.arxiv_2609_08057.isChain_swap_first_two_iff`.
- `prop:chains-in-complement`: `Papers.arxiv_2609_08057.IsChain.compl`,
  `Papers.arxiv_2609_08057.isChain_compl_iff`.
- `prop:disconnected_chains`: `Papers.arxiv_2609_08057.IsChain.connected_or_iso_sum_pathGraph`,
  `Papers.arxiv_2609_08057.IsChain.connected_or_isolated`.
- `prop:chains-exist`: `Papers.arxiv_2609_08057.isPrimeGraph_iff_forall_exists_chain`.
-/

@[expose] public section

namespace Papers.arxiv_2609_08057

open SimpleGraph

/-! ### 1. Vertex Agreement and Disagreement -/

section Agreement

variable {V : Type*}

/-- A vertex `v : V` *agrees* on a set `S : Set V` in `G` if `v` is adjacent to every vertex of
`S` or to none of them. -/
def AgreesOn (G : SimpleGraph V) (S : Set V) (v : V) : Prop :=
  (∀ u ∈ S, G.Adj v u) ∨ (∀ u ∈ S, ¬ G.Adj v u)

/-- Definitional unfolding of `Papers.arxiv_2609_08057.AgreesOn`. -/
lemma agreesOn_def (G : SimpleGraph V) (S : Set V) (v : V) :
    AgreesOn G S v = ((∀ u ∈ S, G.Adj v u) ∨ (∀ u ∈ S, ¬ G.Adj v u)) := rfl

/-- Equivalence unfolding `Papers.arxiv_2609_08057.AgreesOn`. -/
@[grind =] theorem agreesOn_iff {G : SimpleGraph V} {S : Set V} {v : V} :
    AgreesOn G S v ↔ (∀ u ∈ S, G.Adj v u) ∨ (∀ u ∈ S, ¬ G.Adj v u) := .rfl

/-- Every vertex agrees on the empty set. -/
@[simp] theorem agreesOn_empty (G : SimpleGraph V) (v : V) : AgreesOn G ∅ v :=
  Or.inl fun _ h ↦ h.elim

/-- Every vertex agrees on any singleton set. -/
@[simp] theorem agreesOn_singleton (G : SimpleGraph V) (u v : V) : AgreesOn G {u} v := by
  by_cases huv : G.Adj v u
  · exact Or.inl fun _ hw ↦ hw ▸ huv
  · exact Or.inr fun _ hw ↦ hw ▸ huv

/-- Agreement on `S` is downward closed under set inclusion. -/
theorem AgreesOn.mono {G : SimpleGraph V} {S T : Set V} {v : V}
    (h : AgreesOn G T v) (hST : S ⊆ T) : AgreesOn G S v :=
  h.elim (fun hall ↦ Or.inl fun u hu ↦ hall u (hST hu))
    (fun hnone ↦ Or.inr fun u hu ↦ hnone u (hST hu))

/-- A subset `M : Set V` is a module of `G` if and only if every vertex outside `M` agrees on
`M`. -/
theorem isModule_iff_forall_agreesOn {G : SimpleGraph V} {M : Set V} :
    G.IsModule M ↔ ∀ ⦃v : V⦄, v ∉ M → AgreesOn G M v :=
  isModule_iff_forall_or_forall_not

/-- A vertex `v : V` *disagrees* on a set `S : Set V` in `G` if it does not agree on `S`. -/
def DisagreesOn (G : SimpleGraph V) (S : Set V) (v : V) : Prop :=
  ¬ AgreesOn G S v

/-- Definitional unfolding of `Papers.arxiv_2609_08057.DisagreesOn`. -/
lemma disagreesOn_def (G : SimpleGraph V) (S : Set V) (v : V) :
    DisagreesOn G S v = ¬ AgreesOn G S v := rfl

/-- Equivalence unfolding `Papers.arxiv_2609_08057.DisagreesOn`. -/
@[grind =] theorem disagreesOn_iff {G : SimpleGraph V} {S : Set V} {v : V} :
    DisagreesOn G S v ↔ ¬ AgreesOn G S v := .rfl

/-- A vertex `v` disagrees on `S` iff `S` contains both a neighbor and a non-neighbor of `v`. -/
theorem disagreesOn_iff_exists {G : SimpleGraph V} {S : Set V} {v : V} :
    DisagreesOn G S v ↔ (∃ u ∈ S, G.Adj v u) ∧ (∃ w ∈ S, ¬ G.Adj v w) := by
  rw [disagreesOn_iff, agreesOn_iff, not_or]
  push Not
  exact and_comm

/-- Disagreement on `S` is upward closed under set inclusion. -/
theorem DisagreesOn.mono {G : SimpleGraph V} {S T : Set V} {v : V}
    (h : DisagreesOn G S v) (hST : S ⊆ T) : DisagreesOn G T v :=
  fun hT ↦ h (hT.mono hST)

/-- No vertex outside a module `M` can disagree on `M`. -/
theorem IsModule.not_disagreesOn {G : SimpleGraph V} {M : Set V} (hM : G.IsModule M)
    {v : V} (hv : v ∉ M) : ¬ DisagreesOn G M v :=
  not_not.mpr (isModule_iff_forall_agreesOn.mp hM hv)

/-- Outside `S`, agreement is preserved by graph complementation. -/
theorem agreesOn_compl_iff {G : SimpleGraph V} {S : Set V} {v : V} (hv : v ∉ S) :
    AgreesOn Gᶜ S v ↔ AgreesOn G S v := by
  have hmem : ∀ u ∈ S, (Gᶜ.Adj v u ↔ ¬ G.Adj v u) := fun u hu ↦ by
    have hne : v ≠ u := fun heq ↦ hv (heq ▸ hu)
    simp [compl_adj, hne]
  constructor <;> intro h
  · rcases h with hall | hnone
    · exact Or.inr fun u hu ↦ (hmem u hu).mp (hall u hu)
    · exact Or.inl fun u hu ↦ of_not_not ((hmem u hu).not.mp (hnone u hu))
  · rcases h with hall | hnone
    · exact Or.inr fun u hu ↦ fun hc ↦ (hmem u hu).mp hc (hall u hu)
    · exact Or.inl fun u hu ↦ (hmem u hu).mpr (hnone u hu)

end Agreement

/-! ### 2. Chains, Pendant/Co-pendant Extensions, and Basic Properties -/

section ChainDefs

variable {V : Type*}

/-- Index `i` (`1 ≤ i < p.length`) of a vertex list `p` is *pendant* in `G` if `p[i]` is adjacent
to `p[i - 1]` and nonadjacent to every `p[j]` with `j + 1 < i`. -/
def IsPendantAt (G : SimpleGraph V) (p : List V) (i : ℕ) : Prop :=
  1 ≤ i ∧ ∃ hi : i < p.length,
    G.Adj (p[i]'hi) (p[i - 1]'(by omega)) ∧
      ∀ (j : ℕ) (hj : j + 1 < i), ¬ G.Adj (p[i]'hi) (p[j]'(by omega))

/-- Definitional unfolding of `Papers.arxiv_2609_08057.IsPendantAt`. -/
lemma isPendantAt_def (G : SimpleGraph V) (p : List V) (i : ℕ) :
    IsPendantAt G p i = (1 ≤ i ∧ ∃ hi : i < p.length,
      G.Adj (p[i]'hi) (p[i - 1]'(by omega)) ∧
        ∀ (j : ℕ) (hj : j + 1 < i), ¬ G.Adj (p[i]'hi) (p[j]'(by omega))) := rfl

/-- Index `i` (`1 ≤ i < p.length`) of a vertex list `p` is *co-pendant* in `G` if `p[i]` is
nonadjacent to `p[i - 1]` and adjacent to every `p[j]` with `j + 1 < i`. -/
def IsCoPendantAt (G : SimpleGraph V) (p : List V) (i : ℕ) : Prop :=
  1 ≤ i ∧ ∃ hi : i < p.length,
    ¬ G.Adj (p[i]'hi) (p[i - 1]'(by omega)) ∧
      ∀ (j : ℕ) (hj : j + 1 < i), G.Adj (p[i]'hi) (p[j]'(by omega))

/-- Definitional unfolding of `Papers.arxiv_2609_08057.IsCoPendantAt`. -/
lemma isCoPendantAt_def (G : SimpleGraph V) (p : List V) (i : ℕ) :
    IsCoPendantAt G p i = (1 ≤ i ∧ ∃ hi : i < p.length,
      ¬ G.Adj (p[i]'hi) (p[i - 1]'(by omega)) ∧
        ∀ (j : ℕ) (hj : j + 1 < i), G.Adj (p[i]'hi) (p[j]'(by omega))) := rfl

/-- A *chain* in `G` is a list `p : List V` of at least `2` distinct vertices (`2 ≤ p.length`,
`p.Nodup`) such that every vertex `p[i]` (`1 ≤ i < p.length`) is either pendant or co-pendant. -/
def IsChain (G : SimpleGraph V) (p : List V) : Prop :=
  2 ≤ p.length ∧ p.Nodup ∧ ∀ i : ℕ, 1 ≤ i → i < p.length →
    IsPendantAt G p i ∨ IsCoPendantAt G p i

/-- Definitional unfolding of `Papers.arxiv_2609_08057.IsChain`. -/
lemma isChain_def (G : SimpleGraph V) (p : List V) :
    IsChain G p = (2 ≤ p.length ∧ p.Nodup ∧ ∀ i : ℕ, 1 ≤ i → i < p.length →
      IsPendantAt G p i ∨ IsCoPendantAt G p i) := rfl

/-- Equivalence unfolding `Papers.arxiv_2609_08057.IsChain`. -/
@[grind =] theorem isChain_iff {G : SimpleGraph V} {p : List V} :
    IsChain G p ↔ 2 ≤ p.length ∧ p.Nodup ∧ ∀ i : ℕ, 1 ≤ i → i < p.length →
      IsPendantAt G p i ∨ IsCoPendantAt G p i := .rfl

/-- Every chain has length at least `2`. -/
theorem IsChain.two_le_length {G : SimpleGraph V} {p : List V} (hp : IsChain G p) :
    2 ≤ p.length := hp.1

/-- Every chain has pairwise distinct vertices. -/
theorem IsChain.nodup {G : SimpleGraph V} {p : List V} (hp : IsChain G p) : p.Nodup := hp.2.1

/-- Every index `1 ≤ i < p.length` in a chain is pendant or co-pendant. -/
theorem IsChain.pendant_or_coPendant {G : SimpleGraph V} {p : List V} (hp : IsChain G p)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i < p.length) :
    IsPendantAt G p i ∨ IsCoPendantAt G p i := hp.2.2 i hi1 hi

/-- Any pair of distinct vertices `[u, v]` forms a chain in `G`. -/
theorem isChain_pair {G : SimpleGraph V} {u v : V} (huv : u ≠ v) : IsChain G [u, v] := by
  refine ⟨le_rfl, by simp [huv], fun i hi1 hi ↦ ?_⟩
  have hi_eq : i = 1 := by simp at hi; omega
  subst hi_eq
  by_cases hadj : G.Adj v u
  · exact Or.inl ⟨le_rfl, hi, hadj, fun j hj ↦ by omega⟩
  · exact Or.inr ⟨le_rfl, hi, hadj, fun j hj ↦ by omega⟩

private lemma getElem_mem_take {p : List V} {j i : ℕ} (hji : j < i) (hp : i ≤ p.length) :
    p[j]'(lt_of_lt_of_le hji hp) ∈ p.take i := by
  have hj_take : j < (p.take i).length := by rw [List.length_take]; omega
  have heq : (p.take i)[j]'hj_take = p[j]'(lt_of_lt_of_le hji hp) := List.getElem_take
  rw [← heq]
  exact List.getElem_mem hj_take

/-- For every `i ≥ 2` in a chain `p`, `p[i]` disagrees on `{v | v ∈ p.take i}`. -/
theorem IsChain.disagreesOn_prefix {G : SimpleGraph V} {p : List V} (hp : IsChain G p)
    {i : ℕ} (hi2 : 2 ≤ i) (hi : i < p.length) :
    DisagreesOn G {v : V | v ∈ p.take i} (p[i]'hi) := by
  rw [disagreesOn_iff_exists]
  have h0_mem : p[0]'(by omega) ∈ p.take i := getElem_mem_take (by omega) (le_of_lt hi)
  have hprev_mem : p[i - 1]'(by omega) ∈ p.take i := getElem_mem_take (by omega) (le_of_lt hi)
  rcases hp.pendant_or_coPendant (by omega) hi with ⟨_, hi', hadj, hnone⟩ | ⟨_, hi', hnadj, hall⟩
  · exact ⟨⟨p[i - 1]'(by omega), hprev_mem, hadj⟩, ⟨p[0]'(by omega), h0_mem, hnone 0 (by omega)⟩⟩
  · exact ⟨⟨p[0]'(by omega), h0_mem, hall 0 (by omega)⟩, ⟨p[i - 1]'(by omega), hprev_mem, hnadj⟩⟩

/-- Every vertex `p[i]` with `2 ≤ i` in a chain has a neighbor among `p[0], ..., p[i - 1]`. -/
theorem IsChain.adj_some_prefix {G : SimpleGraph V} {p : List V} (hp : IsChain G p)
    {i : ℕ} (hi2 : 2 ≤ i) (hi : i < p.length) :
    ∃ j : ℕ, ∃ hj : j < i, G.Adj (p[i]'hi) (p[j]'(Nat.lt_trans hj hi)) := by
  rcases hp.pendant_or_coPendant (by omega) hi with ⟨_, _, hadj, _⟩ | ⟨_, _, _, hall⟩
  · exact ⟨i - 1, by omega, hadj⟩
  · exact ⟨0, by omega, hall 0 (by omega)⟩

/-- Truncating a chain `p` to a prefix `p.take k` of length `2 ≤ k ≤ p.length` yields a chain. -/
theorem IsChain.take {G : SimpleGraph V} {p : List V} (hp : IsChain G p)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ p.length) : IsChain G (p.take k) := by
  have hlen : (p.take k).length = k := List.length_take_of_le hk
  refine ⟨by omega, hp.nodup.take, fun i hi1 hi ↦ ?_⟩
  have hik : i < k := hlen ▸ hi
  have hip : i < p.length := lt_of_lt_of_le hik hk
  rcases hp.pendant_or_coPendant hi1 hip with
    ⟨_, _, hadj, hnone⟩ | ⟨_, _, hnadj, hall⟩
  · refine Or.inl ⟨hi1, hi, ?_, fun j hj ↦ ?_⟩
    · simpa only [List.getElem_take] using hadj
    · simpa only [List.getElem_take] using hnone j hj
  · refine Or.inr ⟨hi1, hi, ?_, fun j hj ↦ ?_⟩
    · simpa only [List.getElem_take] using hnadj
    · simpa only [List.getElem_take] using hall j hj

/-- Extending a chain `p` by a new vertex `z ∉ p` that is pendant over `p`. -/
theorem IsChain.concat_of_pendant {G : SimpleGraph V} {p : List V} (hp : IsChain G p)
    {z : V} (hz : z ∉ p)
    (hadj : G.Adj z (p[p.length - 1]'(by have := hp.two_le_length; omega)))
    (hnone : ∀ (j : ℕ) (hj : j + 1 < p.length), ¬ G.Adj z (p[j]'(by omega))) :
    IsChain G (p ++ [z]) := by
  have hlen_p := hp.two_le_length
  have hnodup : (p ++ [z]).Nodup := List.nodup_append.mpr ⟨hp.nodup, List.nodup_singleton z,
    fun x hx y hy heq ↦ hz (List.mem_singleton.mp hy ▸ heq ▸ hx)⟩
  refine ⟨by simp; omega, hnodup, fun i hi1 hi ↦ ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hip | rfl
  · have heqi : (p ++ [z])[i]'(by simp; omega) = p[i]'hip := List.getElem_append_left hip
    have heqprev : (p ++ [z])[i - 1]'(by simp; omega) = p[i - 1]'(by omega) :=
      List.getElem_append_left (by omega : i - 1 < p.length)
    rcases hp.pendant_or_coPendant hi1 hip with ⟨_, _, hadj_i, hnone_i⟩ |
      ⟨_, _, hnadj_i, hall_i⟩
    · refine Or.inl ⟨hi1, by simp; omega, ?_, fun j hj ↦ ?_⟩
      · rw [heqi, heqprev]; exact hadj_i
      · rw [heqi, List.getElem_append_left (by omega : j < p.length)]; exact hnone_i j hj
    · refine Or.inr ⟨hi1, by simp; omega, ?_, fun j hj ↦ ?_⟩
      · rw [heqi, heqprev]; exact hnadj_i
      · rw [heqi, List.getElem_append_left (by omega : j < p.length)]; exact hall_i j hj
  · refine Or.inl ⟨hi1, by simp, ?_, fun j hj ↦ ?_⟩
    · rw [List.getElem_append_right (le_refl p.length),
        List.getElem_append_left (by omega : p.length - 1 < p.length)]
      simp [hadj]
    · rw [List.getElem_append_right (le_refl p.length),
        List.getElem_append_left (by omega : j < p.length)]
      simpa using hnone j hj

/-- Extending a chain `p` by a new vertex `z ∉ p` that is co-pendant over `p`. -/
theorem IsChain.concat_of_coPendant {G : SimpleGraph V} {p : List V} (hp : IsChain G p)
    {z : V} (hz : z ∉ p)
    (hnadj : ¬ G.Adj z (p[p.length - 1]'(by have := hp.two_le_length; omega)))
    (hall : ∀ (j : ℕ) (hj : j + 1 < p.length), G.Adj z (p[j]'(by omega))) :
    IsChain G (p ++ [z]) := by
  have hlen_p := hp.two_le_length
  have hnodup : (p ++ [z]).Nodup := List.nodup_append.mpr ⟨hp.nodup, List.nodup_singleton z,
    fun x hx y hy heq ↦ hz (List.mem_singleton.mp hy ▸ heq ▸ hx)⟩
  refine ⟨by simp; omega, hnodup, fun i hi1 hi ↦ ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hip | rfl
  · have heqi : (p ++ [z])[i]'(by simp; omega) = p[i]'hip := List.getElem_append_left hip
    have heqprev : (p ++ [z])[i - 1]'(by simp; omega) = p[i - 1]'(by omega) :=
      List.getElem_append_left (by omega : i - 1 < p.length)
    rcases hp.pendant_or_coPendant hi1 hip with ⟨_, _, hadj_i, hnone_i⟩ |
      ⟨_, _, hnadj_i, hall_i⟩
    · refine Or.inl ⟨hi1, by simp; omega, ?_, fun j hj ↦ ?_⟩
      · rw [heqi, heqprev]; exact hadj_i
      · rw [heqi, List.getElem_append_left (by omega : j < p.length)]; exact hnone_i j hj
    · refine Or.inr ⟨hi1, by simp; omega, ?_, fun j hj ↦ ?_⟩
      · rw [heqi, heqprev]; exact hnadj_i
      · rw [heqi, List.getElem_append_left (by omega : j < p.length)]; exact hall_i j hj
  · refine Or.inr ⟨hi1, by simp, ?_, fun j hj ↦ ?_⟩
    · rw [List.getElem_append_right (le_refl p.length),
        List.getElem_append_left (by omega : p.length - 1 < p.length)]
      simp [hnadj]
    · rw [List.getElem_append_right (le_refl p.length),
        List.getElem_append_left (by omega : j < p.length)]
      simpa using hall j hj

/-- Extending a chain `p` by a new vertex `z ∉ p` whenever `z` agrees on the proper prefix
`p.take (p.length - 1)` yet disagrees on all of `p`. -/
theorem IsChain.concat_of_agreesOn_init {G : SimpleGraph V} {p : List V} (hp : IsChain G p)
    {z : V} (hz : z ∉ p)
    (hagree : AgreesOn G {v : V | v ∈ p.take (p.length - 1)} z)
    (hdis : DisagreesOn G {v : V | v ∈ p} z) :
    IsChain G (p ++ [z]) := by
  have hlen := hp.two_le_length
  have hmem_prefix : ∀ (j : ℕ) (hj : j + 1 < p.length),
      p[j]'(by omega) ∈ p.take (p.length - 1) :=
    fun j hj ↦ getElem_mem_take (by omega) (by omega)
  rcases hagree with hall | hnone
  · have hnlast : ¬ G.Adj z (p[p.length - 1]'(by omega)) := by
      intro hadj_last
      apply hdis
      refine Or.inl fun u hu ↦ ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : j < (p.length - 1) + 1)) with
        hj' | rfl
      · exact hall _ (hmem_prefix j (by omega))
      · exact hadj_last
    exact IsChain.concat_of_coPendant hp hz hnlast fun j hj ↦ hall _ (hmem_prefix j hj)
  · have hlast : G.Adj z (p[p.length - 1]'(by omega)) := by
      by_contra hn_last
      apply hdis
      refine Or.inr fun u hu ↦ ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : j < (p.length - 1) + 1)) with
        hj' | rfl
      · exact hnone _ (hmem_prefix j (by omega))
      · exact hn_last
    exact IsChain.concat_of_pendant hp hz hlast fun j hj ↦ hnone _ (hmem_prefix j hj)

end ChainDefs

/-! ### 3. Section 2 Propositions (`prop:chains-*`) -/

section ChainPropositions

variable {V : Type*}

/-- Swapping the first two vertices of a chain `a :: b :: t` yields a chain `b :: a :: t`. -/
theorem isChain_swap_first_two {G : SimpleGraph V} {a b : V} {t : List V}
    (h : IsChain G (a :: b :: t)) : IsChain G (b :: a :: t) := by
  have hnodup : (b :: a :: t).Nodup := by
    have hnd := h.nodup
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ⊢
    exact ⟨⟨Ne.symm hnd.1.1, hnd.2.1⟩, hnd.1.2, hnd.2.2⟩
  refine ⟨by simp, hnodup, fun i hi1 hi ↦ ?_⟩
  have hip : i < (a :: b :: t).length := by simpa using hi
  rcases Nat.lt_trichotomy i 2 with hi_lt2 | rfl | hi_gt2
  · have hi_eq : i = 1 := by omega
    subst hi_eq
    by_cases hadj : G.Adj a b
    · exact Or.inl ⟨le_rfl, hi, hadj, fun j hj ↦ by omega⟩
    · exact Or.inr ⟨le_rfl, hi, hadj, fun j hj ↦ by omega⟩
  · have h2 : (b :: a :: t)[2] = (a :: b :: t)[2] := rfl
    rcases h.pendant_or_coPendant (by omega) hip with
      ⟨_, _, hadj, hnone⟩ | ⟨_, _, hnadj, hall⟩
    · refine Or.inr ⟨by omega, hi, ?_, fun j hj ↦ ?_⟩
      · simpa [h2] using hnone 0 (by omega)
      · have hj0 : j = 0 := by omega
        subst hj0
        simpa [h2] using hadj
    · refine Or.inl ⟨by omega, hi, ?_, fun j hj ↦ ?_⟩
      · simpa [h2] using hall 0 (by omega)
      · have hj0 : j = 0 := by omega
        subst hj0
        simpa [h2] using hnadj
  · have h_get : ∀ k : ℕ, 2 ≤ k → (hk : k < (b :: a :: t).length) →
        (b :: a :: t)[k] = (a :: b :: t)[k]'(by simpa using hk) := by
      intro k hk2 hk
      rcases k with _ | _ | k
      · omega
      · omega
      · rfl
    have heq_i : (b :: a :: t)[i]'hi = (a :: b :: t)[i]'hip := h_get i (by omega) hi
    have heq_prev : (b :: a :: t)[i - 1]'(by omega) = (a :: b :: t)[i - 1]'(by omega) :=
      h_get (i - 1) (by omega) (by omega)
    have h_prefix : ∀ (j : ℕ) (hj : j + 1 < i),
        ∃ j' : ℕ, ∃ hj' : j' + 1 < i,
          (b :: a :: t)[j]'(by omega) = (a :: b :: t)[j']'(by omega) := by
      intro j hj
      rcases j with _ | _ | j
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨j + 2, hj, rfl⟩
    rcases h.pendant_or_coPendant hi1 hip with
      ⟨_, _, hadj, hnone⟩ | ⟨_, _, hnadj, hall⟩
    · refine Or.inl ⟨hi1, hi, ?_, fun j hj ↦ ?_⟩
      · rw [heq_i, heq_prev]; exact hadj
      · obtain ⟨j', hj', heq_j⟩ := h_prefix j hj
        rw [heq_i, heq_j]; exact hnone j' hj'
    · refine Or.inr ⟨hi1, hi, ?_, fun j hj ↦ ?_⟩
      · rw [heq_i, heq_prev]; exact hnadj
      · obtain ⟨j', hj', heq_j⟩ := h_prefix j hj
        rw [heq_i, heq_j]; exact hall j' hj'

/-- Swapping the first two elements preserves and reflects being a chain. -/
theorem isChain_swap_first_two_iff {G : SimpleGraph V} {a b : V} {t : List V} :
    IsChain G (b :: a :: t) ↔ IsChain G (a :: b :: t) :=
  ⟨isChain_swap_first_two, isChain_swap_first_two⟩

/-- Every chain in `G` is also a chain in the complement `Gᶜ`. -/
theorem IsChain.compl {G : SimpleGraph V} {p : List V} (hp : IsChain G p) : IsChain Gᶜ p := by
  refine ⟨hp.two_le_length, hp.nodup, fun i hi1 hi ↦ ?_⟩
  have hne : ∀ (j : ℕ) (hj : j < i), p[i]'hi ≠ p[j]'(lt_trans hj hi) := fun j hj heq ↦ by
    have := hp.nodup.getElem_inj_iff.mp heq; omega
  rcases hp.pendant_or_coPendant hi1 hi with
    ⟨_, _, hadj, hnone⟩ | ⟨_, _, hnadj, hall⟩
  · refine Or.inr ⟨hi1, hi, ?_, fun j hj ↦ ?_⟩
    · rw [compl_adj]; exact fun ⟨_, hn⟩ ↦ hn hadj
    · rw [compl_adj]; exact ⟨hne j (by omega), hnone j hj⟩
  · refine Or.inl ⟨hi1, hi, ?_, fun j hj ↦ ?_⟩
    · rw [compl_adj]; exact ⟨hne (i - 1) (by omega), hnadj⟩
    · rw [compl_adj]; exact fun ⟨_, hn⟩ ↦ hn (hall j hj)

/-- Being a chain is invariant under graph complementation. -/
@[simp] theorem isChain_compl_iff {G : SimpleGraph V} {p : List V} :
    IsChain Gᶜ p ↔ IsChain G p :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, IsChain.compl⟩

private theorem connected_induce_take_succ {G : SimpleGraph V} {p : List V} (hp : IsChain G p)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k < p.length)
    (hconn : (G.induce {v : V | v ∈ p.take k}).Connected) :
    (G.induce {v : V | v ∈ p.take (k + 1)}).Connected := by
  have hsub : {v : V | v ∈ p.take k} ⊆ {v : V | v ∈ p.take (k + 1)} :=
    fun _ hv ↦ List.take_subset_take_left p (Nat.le_succ k) hv
  obtain ⟨j, hj, hadj⟩ := hp.adj_some_prefix hk2 hk
  have hj_mem : p[j]'(Nat.lt_trans hj hk) ∈ p.take k := getElem_mem_take hj (le_of_lt hk)
  have hk_mem : p[k]'hk ∈ p.take (k + 1) := getElem_mem_take (Nat.lt_succ_self k) hk
  let v₀ : {v : V | v ∈ p.take (k + 1)} := ⟨p[k]'hk, hk_mem⟩
  have _ : Nonempty {v : V | v ∈ p.take (k + 1)} := ⟨v₀⟩
  let ι : G.induce {v : V | v ∈ p.take k} →g G.induce {v : V | v ∈ p.take (k + 1)} :=
    ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun h ↦ h⟩
  have hreach_v₀ : ∀ u : {v : V | v ∈ p.take (k + 1)},
      (G.induce {v : V | v ∈ p.take (k + 1)}).Reachable v₀ u := by
    rintro ⟨u, hu⟩
    by_cases hu_k : u ∈ p.take k
    · have hreach_in_k : (G.induce {v : V | v ∈ p.take k}).Reachable
          ⟨p[j]'(Nat.lt_trans hj hk), hj_mem⟩ ⟨u, hu_k⟩ := hconn.preconnected _ _
      have hreach_lift : (G.induce {v : V | v ∈ p.take (k + 1)}).Reachable
          ⟨p[j]'(Nat.lt_trans hj hk), hsub hj_mem⟩ ⟨u, hu⟩ :=
        hreach_in_k.map ι
      have hstep : (G.induce {v : V | v ∈ p.take (k + 1)}).Adj v₀
          ⟨p[j]'(Nat.lt_trans hj hk), hsub hj_mem⟩ := hadj
      exact hstep.reachable.trans hreach_lift
    · change u ∈ p.take (k + 1) at hu
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append,
        List.mem_singleton] at hu
      rcases hu with huk | rfl
      · exact (hu_k huk).elim
      · exact Reachable.refl _
  refine ⟨fun u w ↦ (hreach_v₀ u).symm.trans (hreach_v₀ w)⟩

private theorem connected_induce_of_prefix_connected {G : SimpleGraph V} {p : List V}
    (hp : IsChain G p) {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ p.length)
    (hconn : (G.induce {v : V | v ∈ p.take k}).Connected) :
    (G.induce {v : V | v ∈ p}).Connected := by
  have hgen : ∀ r : ℕ, k ≤ r → r ≤ p.length →
      (G.induce {v : V | v ∈ p.take r}).Connected := by
    intro r hkr
    induction hkr with
    | refl => intro _; exact hconn
    | @step m hm ih =>
      intro hm1
      exact connected_induce_take_succ hp (le_trans hk2 hm) hm1 (ih (Nat.le_of_succ_le hm1))
  have hfin := hgen p.length hk (le_refl p.length)
  rwa [List.take_length] at hfin

private theorem iso_sum_pathGraph_of_all_pendant {G : SimpleGraph V} {p : List V}
    (hp : IsChain G p) (hn01 : ¬ G.Adj (p[0]'(by have := hp.two_le_length; omega))
      (p[1]'(by have := hp.two_le_length; omega)))
    (hpendant : ∀ i : ℕ, (hi : 2 ≤ i) → (hip : i < p.length) → IsPendantAt G p i) :
    ∃ φ : G.induce {v : V | v ∈ p} ≃g (pathGraph 1 ⊕g pathGraph (p.length - 1)),
      φ ⟨p[0]'(by have := hp.two_le_length; omega), List.getElem_mem _⟩ = Sum.inl 0 := by
  have hlen := hp.two_le_length
  let f : Fin 1 ⊕ Fin (p.length - 1) → {v : V | v ∈ p} := fun x ↦ match x with
    | Sum.inl _ => ⟨p[0]'(by omega), List.getElem_mem _⟩
    | Sum.inr j => ⟨p[j.val + 1]'(by omega), List.getElem_mem _⟩
  have hinj : Function.Injective f := by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · have heq := hp.nodup.getElem_inj_iff.mp (congrArg Subtype.val hab)
      omega
    · have heq := hp.nodup.getElem_inj_iff.mp (congrArg Subtype.val hab)
      omega
    · have heq := hp.nodup.getElem_inj_iff.mp (congrArg Subtype.val hab)
      exact congrArg Sum.inr (Fin.ext (by omega))
  have hsurj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hv
    rcases idx with _ | j
    · exact ⟨Sum.inl 0, rfl⟩
    · exact ⟨Sum.inr ⟨j, by omega⟩, rfl⟩
  let e : {v : V | v ∈ p} ≃ Fin 1 ⊕ Fin (p.length - 1) := (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm
  have hadj_f : ∀ x y : Fin 1 ⊕ Fin (p.length - 1),
      (pathGraph 1 ⊕g pathGraph (p.length - 1)).Adj x y ↔
        (G.induce {v : V | v ∈ p}).Adj (f x) (f y) := by
    intro x y
    rcases x with a | a <;> rcases y with b | b
    · simp only [sum_adj_inl, pathGraph_adj, Fin.val_eq_zero, induce_adj, f]
      exact ⟨fun h ↦ by omega, fun h ↦ absurd h (G.loopless.irrefl _)⟩
    · simp only [sum_adj, induce_adj, f, false_iff]
      rcases eq_or_ne b.val 0 with hb0 | hbpos
      · have hbeq : p[b.val + 1]'(by omega) = p[1]'(by omega) := by congr 1; omega
        rw [hbeq]
        exact hn01
      · obtain ⟨_, _, _, hnone⟩ := hpendant (b.val + 1) (by omega) (by omega)
        exact fun hadj ↦ hnone 0 (by omega) hadj.symm
    · simp only [sum_adj, induce_adj, f, false_iff]
      rcases eq_or_ne a.val 0 with ha0 | hapos
      · have haeq : p[a.val + 1]'(by omega) = p[1]'(by omega) := by congr 1; omega
        rw [haeq]
        exact fun hadj ↦ hn01 hadj.symm
      · obtain ⟨_, _, _, hnone⟩ := hpendant (a.val + 1) (by omega) (by omega)
        exact fun hadj ↦ hnone 0 (by omega) hadj
    · simp only [sum_adj_inr, pathGraph_adj, induce_adj, f]
      constructor
      · rintro (hab | hba)
        · obtain ⟨_, _, hadj, _⟩ := hpendant (b.val + 1) (by omega) (by omega)
          have hadj' : G.Adj (p[b.val + 1]'(by omega)) (p[a.val + 1]'(by omega)) := by
            convert hadj using 2; omega
          exact hadj'.symm
        · obtain ⟨_, _, hadj, _⟩ := hpendant (a.val + 1) (by omega) (by omega)
          convert hadj using 2; omega
      · intro hadj
        rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
        · by_cases hstep : a.val + 1 = b.val
          · exact Or.inl hstep
          · obtain ⟨_, _, _, hnone⟩ := hpendant (b.val + 1) (by omega) (by omega)
            exact absurd hadj.symm (hnone (a.val + 1) (by omega))
        · have heq_p : p[a.val + 1]'(by omega) = p[b.val + 1]'(by omega) := by congr 1; omega
          rw [heq_p] at hadj
          exact absurd hadj (G.loopless.irrefl _)
        · by_cases hstep : b.val + 1 = a.val
          · exact Or.inr hstep
          · obtain ⟨_, _, _, hnone⟩ := hpendant (a.val + 1) (by omega) (by omega)
            exact absurd hadj (hnone (b.val + 1) (by omega))
  refine ⟨⟨e, fun {u w} ↦ ?_⟩, ?_⟩
  · have hu : u = f (e u) := ((Equiv.ofBijective f ⟨hinj, hsurj⟩).apply_symm_apply u).symm
    have hw : w = f (e w) := ((Equiv.ofBijective f ⟨hinj, hsurj⟩).apply_symm_apply w).symm
    conv_rhs => rw [hu, hw]
    exact hadj_f (e u) (e w)
  · exact (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm_apply_apply (Sum.inl 0)

/-- For any chain `p`, the vertices of `p` induce either a connected graph or a disjoint union
`P₁ ∪ P_{m-1}` in which `p[0]` or `p[1]` is the isolated vertex of `P₁`. -/
theorem IsChain.connected_or_iso_sum_pathGraph {G : SimpleGraph V} {p : List V}
    (hp : IsChain G p) :
    (G.induce {v : V | v ∈ p}).Connected ∨
      ∃ φ : G.induce {v : V | v ∈ p} ≃g (pathGraph 1 ⊕g pathGraph (p.length - 1)),
        φ ⟨p[0]'(by have := hp.two_le_length; omega), List.getElem_mem _⟩ = Sum.inl 0 ∨
          φ ⟨p[1]'(by have := hp.two_le_length; omega), List.getElem_mem _⟩ = Sum.inl 0 := by
  have hlen := hp.two_le_length
  by_cases hex : ∃ k : ℕ, 2 ≤ k ∧ k ≤ p.length ∧ (G.induce {v : V | v ∈ p.take k}).Connected
  · obtain ⟨k, hk2, hk, hconn⟩ := hex
    exact Or.inl (connected_induce_of_prefix_connected hp hk2 hk hconn)
  · right
    push Not at hex
    have hn01 : ¬ G.Adj (p[0]'(by omega)) (p[1]'(by omega)) := by
      intro hadj01
      apply hex 2 (le_refl 2) hlen
      have h0_mem : p[0]'(by omega) ∈ p.take 2 := getElem_mem_take (by omega) hlen
      have h1_mem : p[1]'(by omega) ∈ p.take 2 := getElem_mem_take (by omega) hlen
      have _ : Nonempty {v : V | v ∈ p.take 2} := ⟨⟨p[0]'(by omega), h0_mem⟩⟩
      refine ⟨fun ⟨u, hu⟩ ⟨w, hw⟩ ↦ ?_⟩
      have hmem2 : ∀ x ∈ p.take 2, x = p[0]'(by omega) ∨ x = p[1]'(by omega) := by
        intro x hx
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
        rw [List.length_take] at hidx
        have hidx2 : idx = 0 ∨ idx = 1 := by omega
        rcases hidx2 with rfl | rfl
        · left; rw [List.getElem_take]
        · right; rw [List.getElem_take]
      have hadj_ind : (G.induce {v : V | v ∈ p.take 2}).Adj ⟨p[0]'(by omega), h0_mem⟩
          ⟨p[1]'(by omega), h1_mem⟩ := hadj01
      have hreach : ∀ x : V, (hx : x ∈ p.take 2) →
          (G.induce {v : V | v ∈ p.take 2}).Reachable ⟨p[0]'(by omega), h0_mem⟩ ⟨x, hx⟩ := by
        intro x hx
        rcases hmem2 x hx with rfl | rfl
        · exact Reachable.refl _
        · exact hadj_ind.reachable
      exact (hreach u hu).symm.trans (hreach w hw)
    have hpendant_ge3 : ∀ i : ℕ, 3 ≤ i → (hip : i < p.length) → IsPendantAt G p i := by
      intro i hi3 hip
      rcases hp.pendant_or_coPendant (by omega) hip with hpend | ⟨_, _, _, hall⟩
      · exact hpend
      · exfalso
        apply hex (i + 1) (by omega) (by omega)
        have h_in_take : ∀ (j : ℕ) (hj : j ≤ i), p[j]'(by omega) ∈ p.take (i + 1) :=
          fun j hj ↦ getElem_mem_take (by omega) (by omega)
        have h0_mem := h_in_take 0 (by omega)
        have hi_mem := h_in_take i (le_refl i)
        have _ : Nonempty {v : V | v ∈ p.take (i + 1)} := ⟨⟨p[0]'(by omega), h0_mem⟩⟩
        have hadj_i0 : (G.induce {v : V | v ∈ p.take (i + 1)}).Adj ⟨p[0]'(by omega), h0_mem⟩
            ⟨p[i]'hip, hi_mem⟩ := (hall 0 (by omega)).symm
        obtain ⟨j₀, hj₀, hadj_prev⟩ := hp.adj_some_prefix (by omega : 2 ≤ i - 1) (by omega)
        have hj₀_mem := h_in_take j₀ (by omega)
        have hprev_mem := h_in_take (i - 1) (by omega)
        have hadj_ij₀ : (G.induce {v : V | v ∈ p.take (i + 1)}).Adj ⟨p[i]'hip, hi_mem⟩
            ⟨p[j₀]'(by omega), hj₀_mem⟩ := hall j₀ (by omega)
        have hadj_j₀prev : (G.induce {v : V | v ∈ p.take (i + 1)}).Adj
            ⟨p[j₀]'(by omega), hj₀_mem⟩ ⟨p[i - 1]'(by omega), hprev_mem⟩ := hadj_prev.symm
        have hreach0 : ∀ x : V, (hx : x ∈ p.take (i + 1)) →
            (G.induce {v : V | v ∈ p.take (i + 1)}).Reachable
              ⟨p[0]'(by omega), h0_mem⟩ ⟨x, hx⟩ := by
          intro x hx
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
          rw [List.length_take] at hidx
          rcases Nat.lt_or_eq_of_le (by omega : idx ≤ i) with hlt_i | heq_i
          · rcases Nat.lt_or_eq_of_le (by omega : idx ≤ i - 1) with hlt_prev | heq_prev
            · have hadj_i_idx : (G.induce {v : V | v ∈ p.take (i + 1)}).Adj
                  ⟨p[i]'hip, hi_mem⟩ ⟨(p.take (i + 1))[idx]'_, hx⟩ := by
                change G.Adj (p[i]'hip) ((p.take (i + 1))[idx]'_)
                rw [List.getElem_take]
                exact hall idx (by omega)
              exact hadj_i0.reachable.trans hadj_i_idx.reachable
            · have heq_sub : (⟨(p.take (i + 1))[idx]'_, hx⟩ :
                  {v : V | v ∈ p.take (i + 1)}) = ⟨p[i - 1]'(by omega), hprev_mem⟩ := by
                apply Subtype.ext; dsimp only; rw [List.getElem_take]; congr 1
              rw [heq_sub]
              exact hadj_i0.reachable.trans (hadj_ij₀.reachable.trans hadj_j₀prev.reachable)
          · have heq_sub : (⟨(p.take (i + 1))[idx]'_, hx⟩ :
                {v : V | v ∈ p.take (i + 1)}) = ⟨p[i]'hip, hi_mem⟩ := by
              apply Subtype.ext; dsimp only; rw [List.getElem_take]; congr 1
            rw [heq_sub]
            exact hadj_i0.reachable
        exact ⟨fun ⟨u, hu⟩ ⟨w, hw⟩ ↦ (hreach0 u hu).symm.trans (hreach0 w hw)⟩
    by_cases hp2 : ∃ h2 : 2 < p.length, IsCoPendantAt G p 2
    · obtain ⟨h2, hco2⟩ := hp2
      rcases p with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp at hlen
      · simp at hlen
      · let q := b :: a :: t
        have hq : IsChain G q := isChain_swap_first_two hp
        have hq_set : {v : V | v ∈ q} = {v : V | v ∈ a :: b :: t} := by
          ext v; simp [q, or_left_comm]
        have hq_n01 : ¬ G.Adj (q[0]'(by simp [q])) (q[1]'(by simp [q])) :=
          fun hadj ↦ hn01 hadj.symm
        have hq_pend : ∀ i : ℕ, 2 ≤ i → (hiq : i < q.length) → IsPendantAt G q i := by
          intro i hi2 hiq
          rcases eq_or_lt_of_le hi2 with rfl | hi3
          · refine ⟨by omega, hiq, ?_, fun j hj ↦ ?_⟩
            · simpa [q] using hco2.2.2.2 0 (by omega)
            · have hj0 : j = 0 := by omega
              subst hj0
              simpa [q] using hco2.2.2.1
          · have hip : i < (a :: b :: t).length := by simpa [q] using hiq
            obtain ⟨_, _, hadj, hnone⟩ := hpendant_ge3 i hi3 hip
            have h_get : ∀ k : ℕ, 2 ≤ k → (hk : k < q.length) →
                q[k]'hk = (a :: b :: t)[k]'(by simpa [q] using hk) := by
              intro k hk2 hk
              rcases k with _ | _ | k <;> [omega; omega; rfl]
            refine ⟨by omega, hiq, ?_, fun j hj ↦ ?_⟩
            · rw [h_get i (by omega) hiq, h_get (i - 1) (by omega) (by omega)]
              exact hadj
            · rw [h_get i (by omega) hiq]
              rcases j with _ | _ | j
              · exact hnone 1 (by omega)
              · exact hnone 0 (by omega)
              · exact hnone (j + 2) hj
        obtain ⟨ψ, hψ⟩ := iso_sum_pathGraph_of_all_pendant hq hq_n01 hq_pend
        let isoSet : G.induce {v : V | v ∈ a :: b :: t} ≃g G.induce {v : V | v ∈ q} :=
          { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hq_set ▸ hx⟩
            invFun := fun ⟨x, hx⟩ ↦ ⟨x, hq_set.symm ▸ hx⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        refine ⟨isoSet.trans ψ, Or.inr ?_⟩
        simpa [isoSet, q] using hψ
    · have hpendant_ge2 : ∀ i : ℕ, 2 ≤ i → (hip : i < p.length) → IsPendantAt G p i := by
        intro i hi2 hip
        rcases eq_or_lt_of_le hi2 with rfl | hi3
        · rcases hp.pendant_or_coPendant (by omega) hip with hpend | hco
          · exact hpend
          · exact (hp2 ⟨hip, hco⟩).elim
        · exact hpendant_ge3 i hi3 hip
      obtain ⟨φ, hφ⟩ := iso_sum_pathGraph_of_all_pendant hp hn01 hpendant_ge2
      exact ⟨φ, Or.inl hφ⟩

/-- Isolated-vertex formulation for chains: the induced subgraph on `p` is either connected, or
isomorphic to `P₁ ∪ P_{m-1}` with `p[0]` or `p[1]` having no neighbors in the induced subgraph. -/
theorem IsChain.connected_or_isolated {G : SimpleGraph V} {p : List V} (hp : IsChain G p) :
    (G.induce {v : V | v ∈ p}).Connected ∨
      (Nonempty (G.induce {v : V | v ∈ p} ≃g (pathGraph 1 ⊕g pathGraph (p.length - 1))) ∧
        ((∀ w : {v : V | v ∈ p},
            ¬ (G.induce {v : V | v ∈ p}).Adj
              ⟨p[0]'(by have := hp.two_le_length; omega), List.getElem_mem _⟩ w) ∨
          (∀ w : {v : V | v ∈ p},
            ¬ (G.induce {v : V | v ∈ p}).Adj
              ⟨p[1]'(by have := hp.two_le_length; omega), List.getElem_mem _⟩ w))) := by
  rcases hp.connected_or_iso_sum_pathGraph with hconn | ⟨φ, h0 | h1⟩
  · exact Or.inl hconn
  · refine Or.inr ⟨⟨φ⟩, Or.inl fun w ↦ ?_⟩
    rw [← φ.map_rel_iff, h0]
    cases h : φ w with
    | inl a => simp [Fin.eq_zero a]
    | inr b => simp [sum_adj]
  · refine Or.inr ⟨⟨φ⟩, Or.inr fun w ↦ ?_⟩
    rw [← φ.map_rel_iff, h1]
    cases h : φ w with
    | inl a => simp [Fin.eq_zero a]
    | inr b => simp [sum_adj]

private lemma getElem_zero_of_head?_eq {p : List V} {u : V} (hp : 0 < p.length)
    (h : p.head? = some u) : p[0]'hp = u := by
  cases p with
  | nil => simp at hp
  | cons x xs => simpa using h

private lemma getElem_one_of_getElem?_eq {p : List V} {v : V} (hp : 1 < p.length)
    (h : p[1]? = some v) : p[1]'hp = v := by
  rw [List.getElem?_eq_getElem hp] at h
  exact Option.some.inj h

private lemma head?_take_eq_of_pos {p : List V} {k : ℕ} (hk : 1 ≤ k) :
    (p.take k).head? = p.head? := by
  cases p <;> cases k <;> simp at hk ⊢

/-- **Chudnovsky–Kim–Oum–Seymour chain characterization**: a simple graph `G` is prime if and only
if for every three distinct vertices `u, v, w`, there exists a chain starting with `u, v` and
ending with `w`. -/
theorem isPrimeGraph_iff_forall_exists_chain {G : SimpleGraph V} :
    G.IsPrimeGraph ↔
      ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w →
        ∃ p : List V, IsChain G p ∧
          p.head? = some u ∧ p[1]? = some v ∧ p.getLast? = some w := by
  constructor
  · intro hG u v w huv huw hvw
    let R : Set V := {x : V | ∃ p : List V, IsChain G p ∧
      p.head? = some u ∧ p[1]? = some v ∧ x ∈ p}
    have huR : u ∈ R := ⟨[u, v], isChain_pair huv, rfl, rfl, by simp⟩
    have hvR : v ∈ R := ⟨[u, v], isChain_pair huv, rfl, rfl, by simp⟩
    have hR_mod : G.IsModule R := by
      rw [isModule_iff_forall_agreesOn]
      intro z hz
      have h_adj_eq : ∀ x ∈ R, (G.Adj z x ↔ G.Adj z u) := by
        intro x hxR
        by_cases hxu : x = u
        · subst hxu; rfl
        · obtain ⟨p, hp, hhead, h1, hx⟩ := hxR
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
          have hlen := hp.two_le_length
          have hp0 : p[0]'(by omega) = u := getElem_zero_of_head?_eq (by omega) hhead
          have h_idx_pos : 1 ≤ idx := by
            rcases idx with _ | idx'
            · exact absurd hp0 hxu
            · exact Nat.succ_le_succ (Nat.zero_le idx')
          let q := p.take (idx + 1)
          have hq : IsChain G q := hp.take (by omega) (by omega)
          have hq_len : q.length = idx + 1 := List.length_take_of_le (by omega)
          have hz_not_q : z ∉ q := fun hzq ↦ hz ⟨p, hp, hhead, h1, List.mem_of_mem_take hzq⟩
          have hq_head : q.head? = some u := by rw [head?_take_eq_of_pos (by omega), hhead]
          have hq_one : q[1]? = some v := by
            have h1lt : 1 < q.length := by omega
            rw [List.getElem?_eq_getElem h1lt]
            have hq1 : q[1]'h1lt = p[1]'(by omega) := List.getElem_take
            rw [hq1, getElem_one_of_getElem?_eq (by omega) h1]
          have hq_agree : ∀ k : ℕ, 1 ≤ k → k ≤ q.length →
              AgreesOn G {y : V | y ∈ q.take k} z := by
            intro k hk1
            induction hk1 with
            | refl =>
              intro hk
              have hsing : {y : V | y ∈ q.take 1} = {u} := by
                ext y
                have hlen1 : (q.take 1).length = 1 := List.length_take_of_le hk
                refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
                · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
                  have hj0 : j = 0 := by omega
                  subst hj0
                  have hq0 : (q.take 1)[0]'hj = p[0]'(by omega) := by
                    rw [List.getElem_take, List.getElem_take]
                  rw [hq0, hp0]; rfl
                · rw [Set.mem_singleton_iff.mp hy, ← hp0]
                  have h0lt : 0 < (q.take 1).length := by omega
                  have hq0 : (q.take 1)[0]'h0lt = p[0]'(by omega) := by
                    rw [List.getElem_take, List.getElem_take]
                  rw [← hq0]
                  exact List.getElem_mem _
              rw [hsing]
              exact agreesOn_singleton G u z
            | @step m hm ih =>
              intro hk
              have hqm : IsChain G (q.take (m + 1)) := hq.take (Nat.succ_le_succ hm) hk
              have hqm_len : (q.take (m + 1)).length = m + 1 := List.length_take_of_le hk
              have htake_init :
                  (q.take (m + 1)).take ((q.take (m + 1)).length - 1) = q.take m := by
                rw [hqm_len, Nat.add_sub_cancel, List.take_take, min_eq_left (Nat.le_succ m)]
              have hz_not_qm : z ∉ q.take (m + 1) :=
                fun hzqm ↦ hz_not_q (List.mem_of_mem_take hzqm)
              by_contra hdis
              have hchain_z := hqm.concat_of_agreesOn_init hz_not_qm
                (htake_init ▸ ih (Nat.le_of_succ_le hk)) hdis
              have hlen_qm := hqm.two_le_length
              have hz_head : (q.take (m + 1) ++ [z]).head? = some u := by
                rw [List.head?_append_of_ne_nil _ (by intro hnil; simp [hnil] at hlen_qm),
                  head?_take_eq_of_pos (by omega), hq_head]
              have hz_one : (q.take (m + 1) ++ [z])[1]? = some v := by
                rw [List.getElem?_append_left (by omega : 1 < (q.take (m + 1)).length),
                  List.getElem?_eq_getElem (by omega : 1 < (q.take (m + 1)).length)]
                have htake1 : (q.take (m + 1))[1]'(by omega) = q[1]'(by omega) :=
                  List.getElem_take
                rw [htake1, getElem_one_of_getElem?_eq (by omega) hq_one]
              exact hz ⟨q.take (m + 1) ++ [z], hchain_z, hz_head, hz_one, by simp⟩
          have hagree_all := hq_agree q.length (by omega) (le_refl q.length)
          rw [List.take_length] at hagree_all
          have hq0_mem : u ∈ q := List.mem_of_head? hq_head
          have hq_last_mem : p[idx]'hidx ∈ q := by
            have hqidx : q[idx]'(by omega) = p[idx]'hidx := List.getElem_take
            rw [← hqidx]
            exact List.getElem_mem _
          rcases hagree_all with hall | hnone
          · exact iff_of_true (hall _ hq_last_mem) (hall _ hq0_mem)
          · exact iff_of_false (hnone _ hq_last_mem) (hnone _ hq0_mem)
      rcases Classical.em (G.Adj z u) with hadj | hnadj
      · exact Or.inl fun x hx ↦ (h_adj_eq x hx).mpr hadj
      · exact Or.inr fun x hx ↦ (h_adj_eq x hx).not.mpr hnadj
    have hR_ntriv : R.Nontrivial := ⟨u, huR, v, hvR, huv⟩
    have hR_univ : R = Set.univ :=
      (hG hR_mod).resolve_right (Set.not_subsingleton_iff.mpr hR_ntriv)
    have hwR : w ∈ R := hR_univ ▸ Set.mem_univ w
    obtain ⟨p, hp, hhead, h1, hw⟩ := hwR
    obtain ⟨idx, hidx, hweq⟩ := List.mem_iff_getElem.mp hw
    have hlen := hp.two_le_length
    have hp0 : p[0]'(by omega) = u := getElem_zero_of_head?_eq (by omega) hhead
    have hp1 : p[1]'(by omega) = v := getElem_one_of_getElem?_eq (by omega) h1
    have hidx2 : 2 ≤ idx := by
      rcases idx with _ | _ | idx'
      · exact absurd (hp0.symm.trans hweq) huw
      · exact absurd (hp1.symm.trans hweq) hvw
      · omega
    refine ⟨p.take (idx + 1), hp.take (by omega) (by omega), ?_, ?_, ?_⟩
    · rw [head?_take_eq_of_pos (by omega), hhead]
    · have h1lt : 1 < (p.take (idx + 1)).length := by rw [List.length_take]; omega
      rw [List.getElem?_eq_getElem h1lt, List.getElem_take, hp1]
    · have hne_nil : p.take (idx + 1) ≠ [] := by
        intro hnil
        have hlen_t : (p.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
        simp [hnil] at hlen_t
      have hlast_eq : (p.take (idx + 1)).getLast hne_nil =
          (p.take (idx + 1))[idx]'(by rw [List.length_take]; omega) := by
        rw [List.getLast_eq_getElem]
        congr 1
        rw [List.length_take_of_le (by omega)]
        omega
      rw [List.getLast?_eq_some_getLast hne_nil, hlast_eq, List.getElem_take, hweq]
  · intro hall
    by_contra hnprime
    obtain ⟨M, hM, hM_univ, u, hu, v, hv, huv⟩ := not_isPrimeGraph_iff.mp hnprime
    obtain ⟨w, hwM⟩ : ∃ w : V, w ∉ M := by
      by_contra hnone
      push Not at hnone
      exact hM_univ (Set.eq_univ_of_forall hnone)
    have huw : u ≠ w := fun h ↦ hwM (h ▸ hu)
    have hvw : v ≠ w := fun h ↦ hwM (h ▸ hv)
    obtain ⟨p, hp, hhead, h1, hlast⟩ := hall u v w huv huw hvw
    have hlen := hp.two_le_length
    have hp0 : p[0]'(by omega) = u := getElem_zero_of_head?_eq (by omega) hhead
    have hp1 : p[1]'(by omega) = v := getElem_one_of_getElem?_eq (by omega) h1
    have h_in_M : ∀ k : ℕ, (hk : k < p.length) → p[k]'hk ∈ M := by
      intro k
      induction k using Nat.strong_induction_on with | _ k ih =>
      intro hk
      rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
      · have hk_eq : k = 0 := by omega
        subst hk_eq; exact hp0 ▸ hu
      · exact hp1 ▸ hv
      · by_contra hpkM
        have hdis := hp.disagreesOn_prefix (by omega) hk
        have hsub : {x : V | x ∈ p.take k} ⊆ M := by
          intro x hx
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
          rw [List.length_take] at hj
          rw [List.getElem_take]
          exact ih j (by omega) (by omega)
        exact IsModule.not_disagreesOn hM hpkM (hdis.mono hsub)
    have hne_nil : p ≠ [] := by intro h; simp [h] at hlen
    rw [List.getLast?_eq_some_getLast hne_nil, Option.some.injEq, List.getLast_eq_getElem] at hlast
    exact hwM (hlast ▸ h_in_M (p.length - 1) (by omega))

end ChainPropositions

end Papers.arxiv_2609_08057
