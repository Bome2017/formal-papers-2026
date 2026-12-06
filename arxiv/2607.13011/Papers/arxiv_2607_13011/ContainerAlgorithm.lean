module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Shreya Nasa, Cameron
   Seth, "Testing the Independent Set Property in Hypergraphs", arXiv:2607.13011,
   https://arxiv.org/abs/2607.13011. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Hypergraph.Basic
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Combinatorics.Colex
import Papers.arxiv_2607_13011.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergraph Container Algorithm, Uniqueness, and Maximum Degree Bound

Formalization of Algorithm 1 (`alg:main-alg`, `main.tex:256-284`), the basic monotonicity and
inclusion invariants (`main.tex:286-291`), the **Uniqueness of Containers** Proposition
(`main.tex:294-301`), and the **Maximum Degree Bound** (Proposition 2, `prop2`,
`main.tex:324-391`, together with its inner-loop Claim `eqn1`).

## Main definitions

* `Papers.arxiv_2607_13011.pickBest`: deterministic argmax breaking ties by the linear order.
* `Papers.arxiv_2607_13011.linkHypergraph`: `(k + 1)`-uniform to `k`-uniform link hypergraph
  at a vertex `v`.
* `Papers.arxiv_2607_13011.cappedMaxDeg`: maximum `q`-degree of a vertex over all
  `(≤ cap)`-induced subhypergraphs of `H[C]`.
* `Papers.arxiv_2607_13011.containerState`: `t`-step state `(F_t(I), C_t(I))` of Algorithm 1.
* `Papers.arxiv_2607_13011.containerFingerprint` and `Papers.arxiv_2607_13011.containerSet`:
  `F_t(I)` and `C_t(I)`.

## Main results

* `Papers.arxiv_2607_13011.container_invariants`: `F_t ⊆ I`, `I ⊆ C_t ∪ F_t`, `Disjoint F_t C_t`,
  and exact fingerprint cardinality `|F_t| = (q - 1) * t` when `t ≤ |I| / (q - 1)`.
* `Papers.arxiv_2607_13011.containerSet_containerFingerprint_eq`: Uniqueness of Containers
  (`main.tex:294-301`): `C_t(F_t(I)) = C_t(I)` for all `t`.
* `Papers.arxiv_2607_13011.innerLoop_card_edges_le`: Claim (`eqn1`, `main.tex:342-348`).
* `Papers.arxiv_2607_13011.max_degree_le_of_containerSet`: Proposition 2 (`prop2`,
  `main.tex:324-391`).
-/

public section

open Finset TauCeti

namespace Papers.arxiv_2607_13011

/-! ### Deterministic Tie-Breaking Argmax (`pickBest`) -/

section PickBest

variable {α : Type*} [LinearOrder α]

/-- Choose the element of a nonempty finset `s` maximizing `score`, breaking ties in favor of
the smallest element under the linear order on `α`. -/
def pickBest (s : Finset α) (hs : s.Nonempty) (score : α → ℕ) : α :=
  (s.filter fun a ↦ score a = s.sup score).min' (by
    obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup s hs score
    exact ⟨a, mem_filter.mpr ⟨ha, hmax.symm⟩⟩)

/-- `pickBest` returns a member of `s`. -/
theorem pickBest_mem (s : Finset α) (hs : s.Nonempty) (score : α → ℕ) :
    pickBest s hs score ∈ s :=
  (mem_filter.mp (min'_mem _ _)).1

/-- The score of `pickBest` equals the supremum of `score` on `s`. -/
theorem score_pickBest_eq_sup (s : Finset α) (hs : s.Nonempty) (score : α → ℕ) :
    score (pickBest s hs score) = s.sup score := by
  unfold pickBest
  exact (mem_filter.mp (min'_mem (s.filter fun a ↦ score a = s.sup score) _)).2

/-- Every element of `s` has score at most that of `pickBest`. -/
theorem score_le_pickBest {s : Finset α} (hs : s.Nonempty) (score : α → ℕ) {a : α} (ha : a ∈ s) :
    score a ≤ score (pickBest s hs score) := by
  rw [score_pickBest_eq_sup s hs score]
  exact le_sup (f := score) ha

/-- Among maximizers of `score` in `s`, `pickBest` is minimal in the linear order. -/
theorem pickBest_le_of_score_eq {s : Finset α} (hs : s.Nonempty) (score : α → ℕ) {a : α}
    (ha : a ∈ s) (heq : score a = score (pickBest s hs score)) :
    pickBest s hs score ≤ a := by
  have heq' : score a = s.sup score := heq.trans (score_pickBest_eq_sup s hs score)
  unfold pickBest
  apply min'_le
  exact mem_filter.mpr ⟨ha, heq'⟩

/-- Subset stability of `pickBest`: if `t ⊆ s` contains `pickBest s hs score`, then
`pickBest t ht score = pickBest s hs score`. -/
theorem pickBest_subset_eq {s t : Finset α} (hs : s.Nonempty) (ht : t.Nonempty)
    (score : α → ℕ) (hts : t ⊆ s) (hmem : pickBest s hs score ∈ t) :
    pickBest t ht score = pickBest s hs score := by
  have hle1 : score (pickBest s hs score) ≤ score (pickBest t ht score) :=
    score_le_pickBest ht score hmem
  have hle2 : score (pickBest t ht score) ≤ score (pickBest s hs score) :=
    score_le_pickBest hs score (hts (pickBest_mem t ht score))
  have heq : score (pickBest t ht score) = score (pickBest s hs score) := le_antisymm hle2 hle1
  have hord1 : pickBest s hs score ≤ pickBest t ht score :=
    pickBest_le_of_score_eq hs score (hts (pickBest_mem t ht score)) heq
  have hord2 : pickBest t ht score ≤ pickBest s hs score :=
    pickBest_le_of_score_eq ht score hmem heq.symm
  exact le_antisymm hord2 hord1

end PickBest

/-! ### Link Hypergraphs -/

section LinkHypergraph

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- The link hypergraph of a vertex `v` in a `(k + 1)`-uniform hypergraph `G`:
its `k`-edges are `{e \ {v} | e ∈ G.edges ∧ v ∈ e}`. -/
def linkHypergraph (G : UniformHypergraph (k + 1) V) (v : V) : UniformHypergraph k V where
  edges := (G.incEdges v).image (·.erase v)
  edge_card := by
    intro f hf
    obtain ⟨e, he, rfl⟩ := mem_image.mp hf
    obtain ⟨heE, hve⟩ := UniformHypergraph.mem_incEdges_iff.mp he
    rw [card_erase_of_mem hve, G.edge_card e heE, Nat.add_sub_cancel]

/-- Membership in the edges of `linkHypergraph G v`. -/
theorem mem_edges_linkHypergraph {G : UniformHypergraph (k + 1) V} {v : V} {f : Finset V} :
    f ∈ (linkHypergraph G v).edges ↔ v ∉ f ∧ insert v f ∈ G.edges := by
  simp only [linkHypergraph, mem_image, UniformHypergraph.mem_incEdges_iff]
  constructor
  · rintro ⟨e, ⟨he, hve⟩, rfl⟩
    exact ⟨notMem_erase v e, by rwa [insert_erase hve]⟩
  · rintro ⟨hvf, hins⟩
    exact ⟨insert v f, ⟨hins, mem_insert_self v f⟩, erase_insert hvf⟩

/-- The number of edges of `linkHypergraph G v` equals `G.degree v`. -/
theorem card_edges_linkHypergraph (G : UniformHypergraph (k + 1) V) (v : V) :
    (linkHypergraph G v).edges.card = G.degree v := by
  rw [UniformHypergraph.degree_def, linkHypergraph]
  apply card_image_of_injOn
  intro e₁ he₁ e₂ he₂ heq
  have hv1 : v ∈ e₁ := (UniformHypergraph.mem_incEdges_iff.mp he₁).2
  have hv2 : v ∈ e₂ := (UniformHypergraph.mem_incEdges_iff.mp he₂).2
  dsimp only at heq
  rw [← insert_erase hv1, ← insert_erase hv2, heq]

/-- If every edge of `G` lies in `W`, then every edge of `linkHypergraph G v` lies in
`W.erase v`. -/
theorem edges_linkHypergraph_subset {G : UniformHypergraph (k + 1) V} {W : Finset V} {v : V}
    (hW : ∀ e ∈ G.edges, e ⊆ W) :
    ∀ f ∈ (linkHypergraph G v).edges, f ⊆ W.erase v := by
  intro f hf
  obtain ⟨hvf, hins⟩ := mem_edges_linkHypergraph.mp hf
  intro x hx
  have hxW : x ∈ W := hW (insert v f) hins (mem_insert_of_mem hx)
  have hxv : x ≠ v := fun h ↦ hvf (h ▸ hx)
  exact mem_erase.mpr ⟨hxv, hxW⟩

/-- If every edge of `G` lies in `W`, then `G.induce W = G`. -/
theorem induce_eq_self_of_edges_subset {r : ℕ} {G : UniformHypergraph r V} {W : Finset V}
    (hW : ∀ e ∈ G.edges, e ⊆ W) : G.induce W = G := by
  ext e
  simp only [UniformHypergraph.mem_induce_edges_iff, and_iff_left_iff_imp]
  exact hW e

/-- If `linkHypergraph G v` has at least one edge and every edge of `G` lies in `W`, then
`v ∈ W` (so `(W.erase v).card = W.card - 1`). -/
theorem mem_of_linkHypergraph_nonempty {G : UniformHypergraph (k + 1) V} {W : Finset V} {v : V}
    (hW : ∀ e ∈ G.edges, e ⊆ W) (hne : (linkHypergraph G v).edges.Nonempty) : v ∈ W := by
  obtain ⟨f, hf⟩ := hne
  obtain ⟨_, hins⟩ := mem_edges_linkHypergraph.mp hf
  exact hW (insert v f) hins (mem_insert_self v f)

/-- If `G` has no edge contained in `I` and `v ∈ I`, then `linkHypergraph G v` has no edge
contained in `I`. -/
theorem isStrongIndep_linkHypergraph {G : UniformHypergraph (k + 1) V} {I : Finset V} {v : V}
    (hI : G.IsStrongIndep I) (hv : v ∈ I) : (linkHypergraph G v).IsStrongIndep I := by
  rw [UniformHypergraph.isStrongIndep_iff] at hI ⊢
  intro f hf hfI
  obtain ⟨_, hins⟩ := mem_edges_linkHypergraph.mp hf
  exact hI (insert v f) hins (insert_subset hv hfI)

end LinkHypergraph

/-! ### Algorithm 1: Inner Loop and Outer Loop (`alg:main-alg`, `main.tex:256-284`) -/

section AlgorithmOne

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Recursive inner loop of Algorithm 1 (`main.tex:268-277`). Given remaining uniformity parameter
`r` (operating on an `(r + 1)`-uniform hypergraph `G` supported on vertex set `W`), independent
set `I`, and accumulated fingerprint `F`, returns `(F_out, removed)` where `F_out` adds `r`
fingerprint vertices from `I \ F` and `removed` collects all higher-degree sets `X_ℓ`, the
1-edge vertices `{v | {v} ∈ D_{t, 1}}`, and the newly chosen fingerprint vertices. -/
def innerLoop (I : Finset V) :
    (r : ℕ) → Finset V → UniformHypergraph (r + 1) V → Finset V → Finset V × Finset V
  | 0, _W, G, F =>
      (F, Finset.univ.filter fun v ↦ {v} ∈ G.edges)
  | r + 1, W, G, F =>
      if hne : (I \ F).Nonempty then
        let v := pickBest (I \ F) hne G.degree
        let X := W.filter fun w ↦ G.degree v < G.degree w
        let res := innerLoop I r (W.erase v) (linkHypergraph G v) (insert v F)
        (res.1, X ∪ insert v res.2)
      else
        (F, ∅)

/-- First component of `innerLoop` always contains the input fingerprint `F` and stays inside
`F ∪ I`. -/
theorem innerLoop_fingerprint_bounds (I : Finset V) (r : ℕ) (W : Finset V)
    (G : UniformHypergraph (r + 1) V) (F : Finset V) (hFI : F ⊆ I) :
    F ⊆ (innerLoop I r W G F).1 ∧ (innerLoop I r W G F).1 ⊆ I := by
  induction r generalizing W F with
  | zero => exact ⟨Subset.rfl, hFI⟩
  | succ r ih =>
    simp only [innerLoop]
    split_ifs with hne
    · set v := pickBest (I \ F) hne G.degree
      have hvI : v ∈ I := (mem_sdiff.mp (pickBest_mem (I \ F) hne G.degree)).1
      have hsub := ih (W.erase v) (linkHypergraph G v) (insert v F) (insert_subset hvI hFI)
      exact ⟨(subset_insert v F).trans hsub.1, hsub.2⟩
    · exact ⟨Subset.rfl, hFI⟩

/-- Exact cardinality of the fingerprint after `innerLoop` when `r ≤ (I \ F).card`. -/
theorem card_innerLoop_fingerprint (I : Finset V) (r : ℕ) (W : Finset V)
    (G : UniformHypergraph (r + 1) V) (F : Finset V) (hFI : F ⊆ I) (hr : r ≤ (I \ F).card) :
    (innerLoop I r W G F).1.card = F.card + r := by
  induction r generalizing W F with
  | zero => simp [innerLoop]
  | succ r ih =>
    have hne : (I \ F).Nonempty := Finset.card_pos.mp (by omega)
    simp only [innerLoop, hne, ↓reduceDIte]
    set v := pickBest (I \ F) hne G.degree
    have hv : v ∈ I \ F := pickBest_mem (I \ F) hne G.degree
    have hvI : v ∈ I := (mem_sdiff.mp hv).1
    have hvF : v ∉ F := (mem_sdiff.mp hv).2
    have hsdiff : (I \ insert v F).card = (I \ F).card - 1 := by
      rw [show I \ insert v F = (I \ F).erase v by ext x; simp; tauto, card_erase_of_mem hv]
    have hrec := ih (W.erase v) (linkHypergraph G v) (insert v F) (insert_subset hvI hFI) (by omega)
    rw [hrec, card_insert_of_notMem hvF]
    omega

/-- All newly added fingerprint vertices `F_out \ F` are included in the removed set `res.2`. -/
theorem innerLoop_new_fingerprint_subset_removed (I : Finset V) (r : ℕ) (W : Finset V)
    (G : UniformHypergraph (r + 1) V) (F : Finset V) :
    (innerLoop I r W G F).1 \ F ⊆ (innerLoop I r W G F).2 := by
  induction r generalizing W F with
  | zero => simp [innerLoop]
  | succ r ih =>
    simp only [innerLoop]
    split_ifs with hne
    · set v := pickBest (I \ F) hne G.degree
      have hrec := ih (W.erase v) (linkHypergraph G v) (insert v F)
      intro x hx
      rw [mem_sdiff] at hx
      rw [mem_union, mem_insert]
      by_cases hxv : x = v
      · exact Or.inr (Or.inl hxv)
      · right; right
        exact hrec (mem_sdiff.mpr ⟨hx.1, fun h ↦ (mem_insert.mp h).elim hxv hx.2⟩)
    · simp

/-- No vertex of `I \ F_out` is ever removed by `innerLoop` when `I` is an independent set of
`G`. -/
theorem innerLoop_disjoint_indep_sdiff (I : Finset V) (r : ℕ) (W : Finset V)
    (G : UniformHypergraph (r + 1) V) (F : Finset V) (hFI : F ⊆ I)
    (hI : G.IsStrongIndep I) :
    Disjoint (I \ (innerLoop I r W G F).1) (innerLoop I r W G F).2 := by
  induction r generalizing W F with
  | zero =>
    rw [disjoint_left]
    intro x hx hrem
    simp only [innerLoop, mem_filter, mem_univ, true_and] at hrem
    have hxI : x ∈ I := (mem_sdiff.mp hx).1
    exact (UniformHypergraph.isStrongIndep_iff.mp hI) {x} hrem (singleton_subset_iff.mpr hxI)
  | succ r ih =>
    simp only [innerLoop]
    split_ifs with hne
    · set v := pickBest (I \ F) hne G.degree
      have hvI : v ∈ I := (mem_sdiff.mp (pickBest_mem (I \ F) hne G.degree)).1
      have hG' : (linkHypergraph G v).IsStrongIndep I := isStrongIndep_linkHypergraph hI hvI
      have hrec := ih (W.erase v) (linkHypergraph G v) (insert v F) (insert_subset hvI hFI) hG'
      have hFsub := (innerLoop_fingerprint_bounds I r (W.erase v) (linkHypergraph G v)
        (insert v F) (insert_subset hvI hFI)).1
      rw [disjoint_left] at hrec ⊢
      intro x hx hrem
      have hxI : x ∈ I := (mem_sdiff.mp hx).1
      have hxFout : x ∉ (innerLoop I r (W.erase v) (linkHypergraph G v) (insert v F)).1 :=
        (mem_sdiff.mp hx).2
      have hxins : x ∉ insert v F := fun h ↦ hxFout (hFsub h)
      have hxF : x ∉ F := fun h ↦ hxins (mem_insert_of_mem h)
      have hxv : x ≠ v := fun h ↦ hxins (h ▸ mem_insert_self v F)
      rw [mem_union, mem_insert] at hrem
      rcases hrem with hX | rfl | hrem'
      · have hgt : G.degree v < G.degree x := (mem_filter.mp hX).2
        have hle : G.degree x ≤ G.degree v :=
          score_le_pickBest hne G.degree (mem_sdiff.mpr ⟨hxI, hxF⟩)
        omega
      · exact hxv rfl
      · exact hrec hx hrem'
    · simp [disjoint_empty_right]

private theorem innerLoop_fingerprint_subset (I : Finset V) (r : ℕ) :
    ∀ (W : Finset V) (G : UniformHypergraph (r + 1) V) (F : Finset V),
      F ⊆ (innerLoop I r W G F).1 := by
  induction r with
  | zero => intro _ _ _; exact Subset.rfl
  | succ k ih =>
    intro W G F
    simp only [innerLoop]
    split_ifs with hne
    · exact (subset_insert _ _).trans (ih _ _ _)
    · exact Subset.rfl

/-- Subset stability of `innerLoop`: running `innerLoop` on any `J ⊆ I` that contains all output
fingerprint vertices produces the exact same `(F_out, removed)` pair. -/
theorem innerLoop_subset_eq {I J : Finset V} (r : ℕ) :
    ∀ (W : Finset V) (G : UniformHypergraph (r + 1) V) (F : Finset V),
      J ⊆ I → (innerLoop I r W G F).1 ⊆ J →
      innerLoop J r W G F = innerLoop I r W G F := by
  induction r with
  | zero => intro _ _ _ _ _; rfl
  | succ r ih =>
    intro W G F hJI hFout
    simp only [innerLoop] at hFout ⊢
    by_cases hneI : (I \ F).Nonempty
    · simp only [hneI, ↓reduceDIte] at hFout ⊢
      set vI := pickBest (I \ F) hneI G.degree
      have hvI_in : vI ∈ (innerLoop I r (W.erase vI) (linkHypergraph G vI) (insert vI F)).1 :=
        innerLoop_fingerprint_subset I r _ _ _ (mem_insert_self vI F)
      have hvI_JF : vI ∈ J \ F :=
        mem_sdiff.mpr ⟨hFout hvI_in, (mem_sdiff.mp (pickBest_mem (I \ F) hneI G.degree)).2⟩
      have hneJ : (J \ F).Nonempty := ⟨vI, hvI_JF⟩
      simp only [hneJ, ↓reduceDIte]
      have hv_eq : pickBest (J \ F) hneJ G.degree = vI :=
        pickBest_subset_eq hneI hneJ G.degree (sdiff_subset_sdiff hJI Subset.rfl) hvI_JF
      simp only [hv_eq]
      have hrec := ih (W.erase vI) (linkHypergraph G vI) (insert vI F) hJI hFout
      rw [hrec]
    · have hnotJ : ¬ (J \ F).Nonempty := fun ⟨x, hx⟩ ↦
        hneI ⟨x, sdiff_subset_sdiff hJI Subset.rfl hx⟩
      simp only [hneI, hnotJ, ↓reduceDIte]

/-- The maximum `q`-degree of a vertex `v` over all induced subhypergraphs `H[D]` with
`D ⊆ C` and `#D ≤ cap` (`deg_C^{≤ cap}(v)` in `main.tex:265`). -/
def cappedMaxDeg {q : ℕ} (H : UniformHypergraph q V) (C : Finset V) (cap : ℕ) (v : V) : ℕ :=
  (C.powerset.filter fun D ↦ D.card ≤ cap).sup fun D ↦ (H.induce D).degree v

omit [Fintype V] in
/-- Every `(≤ cap)`-subset `D ⊆ C` satisfies `(H.induce D).degree v ≤ cappedMaxDeg H C cap v`. -/
theorem degree_induce_le_cappedMaxDeg {q : ℕ} (H : UniformHypergraph q V) {C D : Finset V}
    {cap : ℕ} (hDC : D ⊆ C) (hD : D.card ≤ cap) (v : V) :
    (H.induce D).degree v ≤ cappedMaxDeg H C cap v := by
  apply le_sup (f := fun D ↦ (H.induce D).degree v)
  rw [mem_filter, mem_powerset]
  exact ⟨hDC, hD⟩

omit [Fintype V] [LinearOrder V] in
/-- The family of `(≤ cap)`-subsets of `C` is always nonempty (it contains `∅`). -/
private theorem cappedSubsets_nonempty (C : Finset V) (cap : ℕ) :
    (C.powerset.filter fun D ↦ D.card ≤ cap).Nonempty :=
  ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset C), Nat.zero_le cap⟩⟩

/-- Deterministically chosen `(≤ cap)`-subset `D ⊆ C` achieving `cappedMaxDeg H C cap v`,
breaking ties via `Colex`. -/
def bestCappedSubset {q : ℕ} (H : UniformHypergraph q V) (C : Finset V) (cap : ℕ) (v : V) :
    Finset V :=
  ofColex (pickBest
    ((C.powerset.filter fun D ↦ D.card ≤ cap).image toColex)
    ((cappedSubsets_nonempty C cap).image toColex)
    (fun cD ↦ (H.induce (ofColex cD)).degree v))

omit [Fintype V] in
/-- `bestCappedSubset` lies inside `C`, has cardinality at most `cap`, and achieves
`cappedMaxDeg H C cap v`. -/
theorem bestCappedSubset_spec {q : ℕ} (H : UniformHypergraph q V) (C : Finset V) (cap : ℕ) (v : V) :
    bestCappedSubset H C cap v ⊆ C ∧
    (bestCappedSubset H C cap v).card ≤ cap ∧
    (H.induce (bestCappedSubset H C cap v)).degree v = cappedMaxDeg H C cap v := by
  set S := C.powerset.filter fun D ↦ D.card ≤ cap
  have hmem := pickBest_mem (S.image toColex) ((cappedSubsets_nonempty C cap).image toColex)
    (fun cD ↦ (H.induce (ofColex cD)).degree v)
  obtain ⟨D, hDS, hDeq⟩ := mem_image.mp hmem
  have hbest_eq : bestCappedSubset H C cap v = D := by
    change ofColex (pickBest (S.image toColex) ((cappedSubsets_nonempty C cap).image toColex)
      (fun cD ↦ (H.induce (ofColex cD)).degree v)) = D
    rw [← hDeq, ofColex_toColex]
  have hDspec := mem_filter.mp hDS
  refine ⟨hbest_eq ▸ mem_powerset.mp hDspec.1, hbest_eq ▸ hDspec.2, ?_⟩
  apply le_antisymm
  · exact degree_induce_le_cappedMaxDeg H (hbest_eq ▸ mem_powerset.mp hDspec.1)
      (hbest_eq ▸ hDspec.2) v
  · rw [cappedMaxDeg]
    apply Finset.sup_le
    intro E hES
    have hEim : toColex E ∈ S.image toColex := mem_image_of_mem toColex hES
    have hle := score_le_pickBest ((cappedSubsets_nonempty C cap).image toColex)
      (fun cD ↦ (H.induce (ofColex cD)).degree v) hEim
    simpa [bestCappedSubset] using hle

/-- One outer iteration of Algorithm 1 (`main.tex:261-282`) for a `(r + 1)`-uniform hypergraph
`H : UniformHypergraph (r + 1) V` (where `r = q - 1 ≥ 1`).
When `(I \ F).card < r` (corresponding to `t > |I| / (q - 1)` in `main.tex:300`), sets
`F_next = I` and `C_next = ∅`. -/
def containerStep {r : ℕ} (H : UniformHypergraph (r + 1) V) (cap : ℕ) (I : Finset V)
    (state : Finset V × Finset V) : Finset V × Finset V :=
  let F := state.1
  let C := state.2
  if hrem : r ≤ (I \ F).card ∧ (I ∩ C).Nonempty then
    let v := pickBest (I ∩ C) hrem.2 (cappedMaxDeg H C cap)
    let D := bestCappedSubset H C cap v
    let Xq := C.filter fun w ↦ cappedMaxDeg H C cap v < cappedMaxDeg H C cap w
    let res := innerLoop I r D (H.induce D) F
    (res.1, C \ (Xq ∪ res.2))
  else
    (I, ∅)

/-- State `(F_t(I), C_t(I))` after `t` outer iterations of Algorithm 1, starting from
`(F_0, C_0) = (∅, univ)`. -/
def containerState {r : ℕ} (H : UniformHypergraph (r + 1) V) (cap : ℕ) (I : Finset V) :
    ℕ → Finset V × Finset V
  | 0 => (∅, Finset.univ)
  | t + 1 => containerStep H cap I (containerState H cap I t)

/-- The `t`-th fingerprint `F_t(I)` produced by Algorithm 1. -/
def containerFingerprint {r : ℕ} (H : UniformHypergraph (r + 1) V) (cap : ℕ) (I : Finset V)
    (t : ℕ) : Finset V :=
  (containerState H cap I t).1

/-- The `t`-th container `C_t(I)` produced by Algorithm 1. -/
def containerSet {r : ℕ} (H : UniformHypergraph (r + 1) V) (cap : ℕ) (I : Finset V)
    (t : ℕ) : Finset V :=
  (containerState H cap I t).2

@[simp]
theorem containerFingerprint_zero {r : ℕ} (H : UniformHypergraph (r + 1) V) (cap : ℕ)
    (I : Finset V) : containerFingerprint H cap I 0 = ∅ := by
  simp [containerFingerprint, containerState]

@[simp]
theorem containerSet_zero {r : ℕ} (H : UniformHypergraph (r + 1) V) (cap : ℕ)
    (I : Finset V) : containerSet H cap I 0 = Finset.univ := by
  simp [containerSet, containerState]

/-! ### Basic Chain Invariants (`main.tex:286-291`) -/

/-- Core step invariants of Algorithm 1 for an independent set `I`:
`F_t ⊆ I`, `I \ F_t ⊆ C_t`, `Disjoint F_t C_t`, `F_t ⊆ F_{t+1}`, `C_{t+1} ⊆ C_t`, and
`F_t.card = r * t` whenever `r * t ≤ I.card` (with `r ≥ 1`). -/
theorem containerState_invariants {r : ℕ} (hr : 1 ≤ r) (H : UniformHypergraph (r + 1) V)
    (cap : ℕ) {I : Finset V} (hI : H.IsStrongIndep I) (t : ℕ) :
    containerFingerprint H cap I t ⊆ I ∧
    I \ containerFingerprint H cap I t ⊆ containerSet H cap I t ∧
    Disjoint (containerFingerprint H cap I t) (containerSet H cap I t) ∧
    (r * t ≤ I.card → (containerFingerprint H cap I t).card = r * t) ∧
    (I.card < r * t → containerFingerprint H cap I t = I ∧ containerSet H cap I t = ∅) := by
  induction t with
  | zero =>
    refine ⟨empty_subset I, subset_univ _, disjoint_empty_left _, fun _ ↦ by simp, fun h ↦ by omega⟩
  | succ t ih =>
    obtain ⟨hFI, hIC, hdisj, hcard, hover⟩ := ih
    set F := containerFingerprint H cap I t
    set C := containerSet H cap I t
    have hIC_eq : I ∩ C = I \ F := by
      ext x
      simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨hxI, hxC⟩
        exact ⟨hxI, fun hxF ↦ (disjoint_left.mp hdisj hxF) hxC⟩
      · rintro ⟨hxI, hxF⟩
        exact ⟨hxI, hIC (mem_sdiff.mpr ⟨hxI, hxF⟩)⟩
    change (containerStep H cap I (F, C)).1 ⊆ I ∧
      I \ (containerStep H cap I (F, C)).1 ⊆ (containerStep H cap I (F, C)).2 ∧
      Disjoint (containerStep H cap I (F, C)).1 (containerStep H cap I (F, C)).2 ∧
      (r * (t + 1) ≤ I.card → (containerStep H cap I (F, C)).1.card = r * (t + 1)) ∧
      (I.card < r * (t + 1) →
        (containerStep H cap I (F, C)).1 = I ∧ (containerStep H cap I (F, C)).2 = ∅)
    simp only [containerStep]
    by_cases hcond : r ≤ (I \ F).card ∧ (I ∩ C).Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hcond)]
      set v := pickBest (I ∩ C) hcond.2 (cappedMaxDeg H C cap)
      set D := bestCappedSubset H C cap v
      set Xq := C.filter fun w ↦ cappedMaxDeg H C cap v < cappedMaxDeg H C cap w
      set res := innerLoop I r D (H.induce D) F
      have hres_bounds := innerLoop_fingerprint_bounds I r D (H.induce D) F hFI
      have hI_D : (H.induce D).IsStrongIndep I := by
        rw [UniformHypergraph.isStrongIndep_iff] at hI ⊢
        intro e he
        exact hI e (UniformHypergraph.mem_induce_edges_iff.mp he).1
      have hres_disj := innerLoop_disjoint_indep_sdiff I r D (H.induce D) F hFI hI_D
      have hnew_rem := innerLoop_new_fingerprint_subset_removed I r D (H.induce D) F
      have hnext_IC : I \ res.1 ⊆ C \ (Xq ∪ res.2) := by
        intro x hx
        have hxI : x ∈ I := (mem_sdiff.mp hx).1
        have hxFout : x ∉ res.1 := (mem_sdiff.mp hx).2
        have hxF : x ∉ F := fun h ↦ hxFout (hres_bounds.1 h)
        have hxC : x ∈ C := hIC (mem_sdiff.mpr ⟨hxI, hxF⟩)
        rw [mem_sdiff, mem_union]
        refine ⟨hxC, fun hbad ↦ ?_⟩
        rcases hbad with hXq | hrem
        · have hgt : cappedMaxDeg H C cap v < cappedMaxDeg H C cap x := (mem_filter.mp hXq).2
          have hle : cappedMaxDeg H C cap x ≤ cappedMaxDeg H C cap v :=
            score_le_pickBest hcond.2 (cappedMaxDeg H C cap) (mem_inter.mpr ⟨hxI, hxC⟩)
          omega
        · exact (disjoint_left.mp hres_disj hx) hrem
      have hnext_disj : Disjoint res.1 (C \ (Xq ∪ res.2)) := by
        rw [disjoint_left]
        intro x hxFout hxC'
        rw [mem_sdiff, mem_union] at hxC'
        by_cases hxF : x ∈ F
        · exact (disjoint_left.mp hdisj hxF) hxC'.1
        · exact hxC'.2 (Or.inr (hnew_rem (mem_sdiff.mpr ⟨hxFout, hxF⟩)))
      have hrt : r * (t + 1) ≤ I.card := by
        have h1 : F.card + (I \ F).card = I.card := by
          rw [add_comm, card_sdiff_add_card_eq_card hFI]
        by_cases hlt : I.card < r * t
        · have hFI' := (hover hlt).1
          have h0 : (I \ F).card = 0 := by rw [hFI', sdiff_self]; simp
          omega
        · have hFc := hcard (le_of_not_gt hlt)
          rw [Nat.mul_succ]; omega
      refine ⟨hres_bounds.2, hnext_IC, hnext_disj, ?_, fun hbad ↦ absurd hbad (not_lt.mpr hrt)⟩
      intro _
      have hFc : F.card = r * t := hcard (by rw [Nat.mul_succ] at hrt; omega)
      rw [card_innerLoop_fingerprint I r D (H.induce D) F hFI hcond.1, hFc, Nat.mul_succ]
    · rw [dite_eq_right_of_eq_false (eq_false hcond)]
      have hcard_lt : I.card < r * (t + 1) := by
        by_contra hge
        have hle : r * (t + 1) ≤ I.card := le_of_not_gt hge
        have hFc : F.card = r * t := hcard (by rw [Nat.mul_succ] at hle; omega)
        have hsdiff : (I \ F).card = I.card - F.card := card_sdiff_of_subset hFI
        have hr_le : r ≤ (I \ F).card := by rw [hsdiff, hFc, Nat.mul_succ] at *; omega
        have hne : (I ∩ C).Nonempty := by
          rw [hIC_eq]
          exact Finset.card_pos.mp (by omega)
        exact hcond ⟨hr_le, hne⟩
      refine ⟨Subset.rfl, by simp, disjoint_empty_right _,
        fun hbad ↦ absurd hbad (not_le.mpr hcard_lt), fun _ ↦ ⟨rfl, rfl⟩⟩

/-- Fingerprint monotonicity: `F_t(I) ⊆ F_{t+1}(I)`. -/
theorem containerFingerprint_step_subset {r : ℕ} (hr : 1 ≤ r) (H : UniformHypergraph (r + 1) V)
    (cap : ℕ) {I : Finset V} (hI : H.IsStrongIndep I) (t : ℕ) :
    containerFingerprint H cap I t ⊆ containerFingerprint H cap I (t + 1) := by
  have hFI := (containerState_invariants hr H cap hI t).1
  change (containerState H cap I t).1 ⊆ (containerStep H cap I (containerState H cap I t)).1
  simp only [containerStep]
  split_ifs with hcond
  · exact (innerLoop_fingerprint_bounds I r _ _ _ hFI).1
  · exact hFI

/-- Fingerprint monotonicity: `s ≤ t → F_s(I) ⊆ F_t(I)`. -/
theorem containerFingerprint_mono {r : ℕ} (hr : 1 ≤ r) (H : UniformHypergraph (r + 1) V)
    (cap : ℕ) {I : Finset V} (hI : H.IsStrongIndep I) :
    Monotone (containerFingerprint H cap I) :=
  monotone_nat_of_le_succ (containerFingerprint_step_subset hr H cap hI)

/-- Container antitonicity: `C_{t+1}(I) ⊆ C_t(I)`. -/
theorem containerSet_step_subset {r : ℕ} (H : UniformHypergraph (r + 1) V) (cap : ℕ)
    (I : Finset V) (t : ℕ) :
    containerSet H cap I (t + 1) ⊆ containerSet H cap I t := by
  change (containerStep H cap I (containerState H cap I t)).2 ⊆ (containerState H cap I t).2
  simp only [containerStep]
  split_ifs
  · exact sdiff_subset
  · exact empty_subset _

/-- Container antitonicity: `s ≤ t → C_t(I) ⊆ C_s(I)`. -/
theorem containerSet_antitone {r : ℕ} (H : UniformHypergraph (r + 1) V) (cap : ℕ) (I : Finset V) :
    Antitone (containerSet H cap I) :=
  antitone_nat_of_succ_le (containerSet_step_subset H cap I)

/-- Fundamental covering invariant (`main.tex:289`): `I ⊆ C_t(I) ∪ F_t(I)`. -/
theorem subset_containerSet_union_fingerprint {r : ℕ} (hr : 1 ≤ r)
    (H : UniformHypergraph (r + 1) V) (cap : ℕ) {I : Finset V} (hI : H.IsStrongIndep I) (t : ℕ) :
    I ⊆ containerSet H cap I t ∪ containerFingerprint H cap I t := by
  have hIC := (containerState_invariants hr H cap hI t).2.1
  intro x hxI
  rw [mem_union]
  by_cases hxF : x ∈ containerFingerprint H cap I t
  · exact Or.inr hxF
  · exact Or.inl (hIC (mem_sdiff.mpr ⟨hxI, hxF⟩))

/-! ### Proposition: Uniqueness of Containers (`main.tex:294-301`) -/

omit [Fintype V] in
/-- Key alignment property: in step `t + 1` of Algorithm 1 (when active), the outer-selected vertex
`v_t` is identical to the first inner-loop vertex `v_{t, q-1}`, hence belongs to `F_{t+1}(I)`. -/
private theorem outerVertex_eq_firstInnerVertex {r : ℕ} (H : UniformHypergraph (r + 1) V)
    (cap : ℕ) {I F C : Finset V} (hIC_eq : I ∩ C = I \ F) (hne : (I ∩ C).Nonempty) :
    let v := pickBest (I ∩ C) hne (cappedMaxDeg H C cap)
    let D := bestCappedSubset H C cap v
    pickBest (I \ F) (hIC_eq ▸ hne) (H.induce D).degree = v := by
  set v := pickBest (I ∩ C) hne (cappedMaxDeg H C cap)
  set D := bestCappedSubset H C cap v
  have hD := bestCappedSubset_spec H C cap v
  have hD_deg : (H.induce D).degree v = cappedMaxDeg H C cap v := hD.2.2
  have hv_mem : v ∈ I \ F := hIC_eq ▸ pickBest_mem (I ∩ C) hne (cappedMaxDeg H C cap)
  set w := pickBest (I \ F) (hIC_eq ▸ hne) (H.induce D).degree
  have hw_mem : w ∈ I ∩ C := hIC_eq.symm ▸ pickBest_mem (I \ F) (hIC_eq ▸ hne) (H.induce D).degree
  have hle1 : (H.induce D).degree v ≤ (H.induce D).degree w :=
    score_le_pickBest (hIC_eq ▸ hne) (H.induce D).degree hv_mem
  have hle2 : (H.induce D).degree w ≤ cappedMaxDeg H C cap w :=
    degree_induce_le_cappedMaxDeg H hD.1 hD.2.1 w
  have hle3 : cappedMaxDeg H C cap w ≤ cappedMaxDeg H C cap v :=
    score_le_pickBest hne (cappedMaxDeg H C cap) hw_mem
  have hdeg_eq : (H.induce D).degree w = (H.induce D).degree v := by omega
  have hcap_eq : cappedMaxDeg H C cap w = cappedMaxDeg H C cap v := by omega
  have hvw : v ≤ w := pickBest_le_of_score_eq hne (cappedMaxDeg H C cap) hw_mem hcap_eq
  have hwv : w ≤ v := pickBest_le_of_score_eq (hIC_eq ▸ hne) (H.induce D).degree hv_mem hdeg_eq.symm
  exact le_antisymm hwv hvw

/-- Stronger uniqueness theorem: for any `s ≤ t`, running Algorithm 1 on `F_t(I)` produces the
exact same state `(F_s(I), C_s(I))` at step `s` as running it on `I`. -/
theorem containerState_containerFingerprint_eq_of_le {r : ℕ} (hr : 1 ≤ r)
    (H : UniformHypergraph (r + 1) V) (cap : ℕ) {I : Finset V} (hI : H.IsStrongIndep I)
    {s t : ℕ} (hst : s ≤ t) :
    containerState H cap (containerFingerprint H cap I t) s = containerState H cap I s := by
  set J := containerFingerprint H cap I t
  have hJI : J ⊆ I := (containerState_invariants hr H cap hI t).1
  have hJ : H.IsStrongIndep J := hI.subset hJI
  induction s with
  | zero => rfl
  | succ s ih =>
    have hprev := ih (Nat.le_of_succ_le hst)
    change containerStep H cap J (containerState H cap J s) =
      containerStep H cap I (containerState H cap I s)
    rw [hprev]
    set F := containerFingerprint H cap I s
    set C := containerSet H cap I s
    have hinvI := containerState_invariants hr H cap hI s
    have hF_next_sub_J : containerFingerprint H cap I (s + 1) ⊆ J :=
      containerFingerprint_mono hr H cap hI hst
    have hIC_eq : I ∩ C = I \ F := by
      ext x; simp only [mem_inter, mem_sdiff]
      exact ⟨fun ⟨hxI, hxC⟩ ↦ ⟨hxI, fun hxF ↦ (disjoint_left.mp hinvI.2.2.1 hxF) hxC⟩,
        fun ⟨hxI, hxF⟩ ↦ ⟨hxI, hinvI.2.1 (mem_sdiff.mpr ⟨hxI, hxF⟩)⟩⟩
    have hJC_eq : J ∩ C = J \ F := by
      ext x; simp only [mem_inter, mem_sdiff]
      exact ⟨fun ⟨hxJ, hxC⟩ ↦ ⟨hxJ, fun hxF ↦ (disjoint_left.mp hinvI.2.2.1 hxF) hxC⟩,
        fun ⟨hxJ, hxF⟩ ↦ ⟨hxJ, hinvI.2.1 (mem_sdiff.mpr ⟨hJI hxJ, hxF⟩)⟩⟩
    change containerStep H cap J (F, C) = containerStep H cap I (F, C)
    simp only [containerStep]
    by_cases hcondI : r ≤ (I \ F).card ∧ (I ∩ C).Nonempty
    · have hFout_eq : (innerLoop I r (bestCappedSubset H C cap
          (pickBest (I ∩ C) hcondI.2 (cappedMaxDeg H C cap)))
          (H.induce (bestCappedSubset H C cap
            (pickBest (I ∩ C) hcondI.2 (cappedMaxDeg H C cap)))) F).1 =
          containerFingerprint H cap I (s + 1) := by
        change _ = (containerStep H cap I (F, C)).1
        simp only [containerStep]
        rw [dite_eq_left_of_eq_true (eq_true hcondI)]
      have hFout_sub_J : (innerLoop I r (bestCappedSubset H C cap
          (pickBest (I ∩ C) hcondI.2 (cappedMaxDeg H C cap)))
          (H.induce (bestCappedSubset H C cap
            (pickBest (I ∩ C) hcondI.2 (cappedMaxDeg H C cap)))) F).1 ⊆ J :=
        hFout_eq ▸ hF_next_sub_J
      have hcard_JF : r ≤ (J \ F).card := by
        have hsub : containerFingerprint H cap I (s + 1) \ F ⊆ J \ F :=
          sdiff_subset_sdiff hF_next_sub_J Subset.rfl
        have hF_sub_next : F ⊆ containerFingerprint H cap I (s + 1) :=
          containerFingerprint_step_subset hr H cap hI s
        have hcard_next : (containerFingerprint H cap I (s + 1)).card = F.card + r := by
          rw [← hFout_eq]
          exact card_innerLoop_fingerprint I r _ _ F hinvI.1 hcondI.1
        have h1 : (containerFingerprint H cap I (s + 1) \ F).card = r := by
          rw [card_sdiff_of_subset hF_sub_next, hcard_next]; omega
        exact h1 ▸ card_le_card hsub
      have hneJ : (J ∩ C).Nonempty := by
        rw [hJC_eq]
        exact Finset.card_pos.mp (by omega)
      have hcondJ : r ≤ (J \ F).card ∧ (J ∩ C).Nonempty := ⟨hcard_JF, hneJ⟩
      rw [dite_eq_left_of_eq_true (eq_true hcondJ), dite_eq_left_of_eq_true (eq_true hcondI)]
      set vI := pickBest (I ∩ C) hcondI.2 (cappedMaxDeg H C cap)
      set DI := bestCappedSubset H C cap vI
      have hvI_in_Fout : vI ∈ (innerLoop I r DI (H.induce DI) F).1 := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
        have hneIF : (I \ F).Nonempty := hIC_eq ▸ hcondI.2
        have hv_first : pickBest (I \ F) hneIF (H.induce DI).degree = vI :=
          outerVertex_eq_firstInnerVertex H cap hIC_eq hcondI.2
        simp only [innerLoop, hneIF, ↓reduceDIte, hv_first]
        have hsub_ins : insert vI F ⊆ (innerLoop I k (DI.erase vI)
            (linkHypergraph (H.induce DI) vI) (insert vI F)).1 :=
          innerLoop_fingerprint_subset I k _ _ _
        exact hsub_ins (mem_insert_self vI F)
      have hvI_JC : vI ∈ J ∩ C :=
        mem_inter.mpr ⟨hFout_sub_J hvI_in_Fout, (mem_inter.mp (pickBest_mem (I ∩ C) hcondI.2 _)).2⟩
      have hv_eq : pickBest (J ∩ C) hcondJ.2 (cappedMaxDeg H C cap) = vI :=
        pickBest_subset_eq hcondI.2 hcondJ.2 (cappedMaxDeg H C cap)
          (inter_subset_inter_right hJI) hvI_JC
      simp only [hv_eq]
      have hloop_eq := innerLoop_subset_eq r DI (H.induce DI) F hJI hFout_sub_J
      rw [hloop_eq]
    · have hnotJ : ¬ (r ≤ (J \ F).card ∧ (J ∩ C).Nonempty) := by
        intro hcondJ
        have h1 : (J \ F).card ≤ (I \ F).card := card_le_card (sdiff_subset_sdiff hJI Subset.rfl)
        have h2 : (I ∩ C).Nonempty := hcondJ.2.mono (inter_subset_inter_right hJI)
        exact hcondI ⟨hcondJ.1.trans h1, h2⟩
      rw [dite_eq_right_of_eq_false (eq_false hnotJ), dite_eq_right_of_eq_false (eq_false hcondI)]
      have hcard_lt : I.card < r * (s + 1) := by
        by_contra hge
        have hle : r * (s + 1) ≤ I.card := le_of_not_gt hge
        have hFc : F.card = r * s := hinvI.2.2.2.1 (by rw [Nat.mul_succ] at hle; omega)
        have hsdiff : (I \ F).card = I.card - F.card := card_sdiff_of_subset hinvI.1
        have hr_le : r ≤ (I \ F).card := by rw [hsdiff, hFc, Nat.mul_succ] at *; omega
        exact hcondI ⟨hr_le, by rw [hIC_eq]; exact Finset.card_pos.mp (by omega)⟩
      have hJeqI : J = I :=
        ((containerState_invariants hr H cap hI t).2.2.2.2
          (lt_of_lt_of_le hcard_lt (Nat.mul_le_mul_left r hst))).1
      rw [hJeqI]

/-- **Proposition (Uniqueness of Containers)** (`main.tex:294-301`): for any `q`-uniform
hypergraph `H` (`q = r + 1 ≥ 2`), ordering of vertices, independent set `I`, and step `t`,
`C_t(F_t(I)) = C_t(I)`. -/
theorem containerSet_containerFingerprint_eq {r : ℕ} (hr : 1 ≤ r)
    (H : UniformHypergraph (r + 1) V) (cap : ℕ) {I : Finset V} (hI : H.IsStrongIndep I) (t : ℕ) :
    containerSet H cap (containerFingerprint H cap I t) t = containerSet H cap I t := by
  exact congrArg Prod.snd (containerState_containerFingerprint_eq_of_le hr H cap hI le_rfl)

/-- Idempotence of fingerprints: `F_t(F_t(I)) = F_t(I)`. -/
theorem containerFingerprint_idem {r : ℕ} (hr : 1 ≤ r)
    (H : UniformHypergraph (r + 1) V) (cap : ℕ) {I : Finset V} (hI : H.IsStrongIndep I) (t : ℕ) :
    containerFingerprint H cap (containerFingerprint H cap I t) t =
      containerFingerprint H cap I t :=
  congrArg Prod.fst (containerState_containerFingerprint_eq_of_le hr H cap hI le_rfl)

/-! ### Claim (`eqn1`) and Proposition 2 (`prop2`, Maximum Degree Bound, `main.tex:324-391`) -/

/-- **Claim (`eqn1`, `main.tex:342-348`)**: in any active inner loop starting at uniformity `r + 1`
on a vertex subset `W` of size at most `M` whose removed vertices satisfy
`((innerLoop I r W G F).2 ∩ W).card ≤ n / t` and `ρ * n < 2 * (M - r)` (with `ρ > 0`, `t ≥ 1`),
the number of `(r + 1)`-edges in `G` is at most `(2 * (r + 1) / (ρ * t)) * choose M (r + 1)`. -/
theorem innerLoop_card_edges_le (I : Finset V) (r : ℕ) :
    ∀ {W F : Finset V} (G : UniformHypergraph (r + 1) V) {M : ℕ} {ρ : ℝ} {n t : ℕ},
      0 < ρ → 1 ≤ t →
      (∀ e ∈ G.edges, e ⊆ W) →
      W.card ≤ M →
      r ≤ (I \ F).card →
      ρ * (n : ℝ) < 2 * ((M - r : ℕ) : ℝ) →
      (((innerLoop I r W G F).2 ∩ W).card : ℝ) ≤ (n : ℝ) / (t : ℝ) →
      (G.edges.card : ℝ) ≤
        (2 * ((r + 1 : ℕ) : ℝ) / (ρ * (t : ℝ))) * (M.choose (r + 1) : ℝ) := by
  induction r with
  | zero =>
    intro W F G M ρ n t hρ ht hW hWM _ hmargin hloss
    have hsub : G.edges.image (fun e ↦ (Finset.univ.filter fun v ↦ {v} = e)) =
        G.edges.image (fun e ↦ (Finset.univ.filter fun v ↦ {v} = e)) := rfl
    have hcard_le : G.edges.card ≤ ((innerLoop I 0 W G F).2 ∩ W).card := by
      have hinj : ∀ e ∈ G.edges, ∃ v ∈ (innerLoop I 0 W G F).2 ∩ W, {v} = e := by
        intro e he
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (G.edge_card e he)
        refine ⟨v, mem_inter.mpr ⟨?_, hW {v} he (mem_singleton_self v)⟩, rfl⟩
        simp [innerLoop, he]
      have hmap : G.edges ⊆ ((innerLoop I 0 W G F).2 ∩ W).image (fun v ↦ ({v} : Finset V)) := by
        intro e he
        obtain ⟨v, hv, rfl⟩ := hinj e he
        exact mem_image_of_mem _ hv
      exact (card_le_card hmap).trans card_image_le
    have hcard_r : (G.edges.card : ℝ) ≤ (n : ℝ) / (t : ℝ) :=
      (Nat.cast_le.mpr hcard_le).trans hloss
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have h1 : (n : ℝ) / (t : ℝ) ≤ (2 * (1 : ℝ) / (ρ * (t : ℝ))) * (M : ℝ) := by
      rw [div_le_iff₀ ht_pos]
      have hrew : (2 * (1 : ℝ) / (ρ * (t : ℝ))) * (M : ℝ) * (t : ℝ) =
          (2 * (M : ℝ)) / ρ := by
        field_simp [hρ.ne', ht_pos.ne']
      rw [hrew, le_div_iff₀ hρ]
      simp only [Nat.sub_zero] at hmargin
      linarith
    simpa only [Nat.zero_add, Nat.choose_one_right, Nat.cast_one] using hcard_r.trans h1
  | succ r ih =>
    intro W F G M ρ n t hρ ht hW hWM hr hmargin hloss
    by_cases hE0 : G.edges = ∅
    · rw [hE0, card_empty, Nat.cast_zero]
      positivity
    have hEne : G.edges.Nonempty := nonempty_iff_ne_empty.mpr hE0
    have hne : (I \ F).Nonempty := Finset.card_pos.mp (by omega)
    set v := pickBest (I \ F) hne G.degree
    set X := W.filter fun w ↦ G.degree v < G.degree w
    set G' := linkHypergraph G v
    set W' := W.erase v
    set F' := insert v F
    -- First obtain the inductive bound on G.degree v = G'.edges.card
    have hdeg_v : (G.degree v : ℝ) ≤
        (2 * ((r + 1 : ℕ) : ℝ) / (ρ * (t : ℝ))) * ((M - 1).choose (r + 1) : ℝ) := by
      rw [← card_edges_linkHypergraph G v]
      by_cases hE'0 : G'.edges = ∅
      · rw [hE'0, card_empty, Nat.cast_zero]
        positivity
      have hE'ne : G'.edges.Nonempty := nonempty_iff_ne_empty.mpr hE'0
      have hvW : v ∈ W := mem_of_linkHypergraph_nonempty hW hE'ne
      have hW'_sub : ∀ f ∈ G'.edges, f ⊆ W' := edges_linkHypergraph_subset hW
      have hW'_card : W'.card ≤ M - 1 := by
        rw [card_erase_of_mem hvW]
        omega
      have hv_mem : v ∈ I \ F := pickBest_mem (I \ F) hne G.degree
      have hr' : r ≤ (I \ F').card := by
        rw [show I \ F' = (I \ F).erase v by ext x; simp [F']; tauto, card_erase_of_mem hv_mem]
        omega
      have hmargin' : ρ * (n : ℝ) < 2 * (((M - 1) - r : ℕ) : ℝ) := by
        rwa [Nat.sub_sub, Nat.add_comm 1 r]
      have hloss' : (((innerLoop I r W' G' F').2 ∩ W').card : ℝ) ≤ (n : ℝ) / (t : ℝ) := by
        have hsub : (innerLoop I r W' G' F').2 ∩ W' ⊆ (innerLoop I (r + 1) W G F).2 ∩ W := by
          intro x hx
          rw [mem_inter] at hx ⊢
          refine ⟨?_, erase_subset v W hx.2⟩
          simp only [innerLoop, hne, ↓reduceDIte]
          exact mem_union_right _ (mem_insert_of_mem hx.1)
        exact (Nat.cast_le.mpr (card_le_card hsub)).trans hloss
      exact ih G' hρ ht hW'_sub hW'_card hr' hmargin' hloss'
    -- Now prove the bound for G by contradiction via Proposition 1 (Standard Averaging Bound)
    by_contra hgt_raw
    have hgt : (2 * ((r + 2 : ℕ) : ℝ) / (ρ * (t : ℝ))) * (M.choose (r + 2) : ℝ) <
        (G.edges.card : ℝ) := lt_of_not_ge hgt_raw
    have hW_ge : r + 2 ≤ W.card := by
      obtain ⟨e, he⟩ := hEne
      calc
        r + 2 = e.card := (G.edge_card e he).symm
        _ ≤ W.card := card_le_card (hW e he)
    have hM_ge : r + 2 ≤ M := hW_ge.trans hWM
    have hW_pos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast (show 0 < W.card by omega)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hE_pos : (0 : ℝ) < (G.edges.card : ℝ) := by exact_mod_cast hEne.card_pos
    have hW_ch_pos : (0 : ℝ) < (((W.card - 1).choose (r + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hM_ch_pos : (0 : ℝ) < (((M - 1).choose (r + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hW_ch_le : (((W.card - 1).choose (r + 1) : ℕ) : ℝ) ≤
        (((M - 1).choose (r + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (r + 1) (by omega)
    -- Binomial identity: (r + 2) * M.choose (r + 2) = M * (M - 1).choose (r + 1)
    have hbinom_M : ((r + 2 : ℕ) : ℝ) * (M.choose (r + 2) : ℝ) =
        (M : ℝ) * (((M - 1).choose (r + 1) : ℕ) : ℝ) := by
      have hnat : M * (M - 1).choose (r + 1) = M.choose (r + 2) * (r + 2) := by
        have := Nat.add_one_mul_choose_eq (M - 1) (r + 1)
        rw [Nat.sub_add_cancel (by omega)] at this
        linarith
      have hr' : (M : ℝ) * (((M - 1).choose (r + 1) : ℕ) : ℝ) =
          (M.choose (r + 2) : ℝ) * ((r + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hbinom_W : ((r + 2 : ℕ) : ℝ) * (W.card.choose (r + 2) : ℝ) =
        (W.card : ℝ) * (((W.card - 1).choose (r + 1) : ℕ) : ℝ) := by
      have hnat : W.card * (W.card - 1).choose (r + 1) = W.card.choose (r + 2) * (r + 2) := by
        have := Nat.add_one_mul_choose_eq (W.card - 1) (r + 1)
        rw [Nat.sub_add_cancel (by omega)] at this
        linarith
      have hr' : (W.card : ℝ) * (((W.card - 1).choose (r + 1) : ℕ) : ℝ) =
          (W.card.choose (r + 2) : ℝ) * ((r + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    set d : ℝ := ((r + 1 : ℕ) : ℝ) * (G.edges.card : ℝ) / (W.card : ℝ)
    have hd0 : 0 < d := by positivity
    have hE_le_chW : (G.edges.card : ℝ) ≤ (W.card.choose (r + 2) : ℝ) := by
      have hsub : G.edges ⊆ W.powersetCard (r + 2) := by
        intro e he
        exact mem_powersetCard.mpr ⟨hW e he, G.edge_card e he⟩
      exact_mod_cast (card_le_card hsub).trans (card_powersetCard (r + 2) W).le
    have hdlt : d < (((W.card - 1).choose (r + 1) : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hW_pos]
      have h1 : ((r + 1 : ℕ) : ℝ) * (G.edges.card : ℝ) <
          ((r + 2 : ℕ) : ℝ) * (G.edges.card : ℝ) := by
        have : ((r + 1 : ℕ) : ℝ) < ((r + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self (r + 1)
        exact mul_lt_mul_of_pos_right this hE_pos
      have h2 : ((r + 2 : ℕ) : ℝ) * (G.edges.card : ℝ) ≤
          ((r + 2 : ℕ) : ℝ) * (W.card.choose (r + 2) : ℝ) :=
        mul_le_mul_of_nonneg_left hE_le_chW (by positivity)
      linarith
    have hnum_eq : ((r + 2 : ℕ) : ℝ) * ((G.induce W).edges.card : ℝ) - d * (W.card : ℝ) =
        (G.edges.card : ℝ) := by
      rw [induce_eq_self_of_edges_subset hW]
      dsimp [d]
      field_simp [hW_pos.ne']
      push_cast
      ring
    have hnum_pos : d * (W.card : ℝ) < ((r + 2 : ℕ) : ℝ) * ((G.induce W).edges.card : ℝ) := by
      linarith
    have havg := standardAveragingBound_on G W hd0 hdlt hnum_pos
    set S := W.filter fun w ↦ d < ((G.induce W).degree w : ℝ)
    have hS_gt : (G.edges.card : ℝ) / (((W.card - 1).choose (r + 1) : ℕ) : ℝ) < (S.card : ℝ) := by
      rw [← hnum_eq]
      exact havg.2.trans_le havg.1
    -- Show d > G.degree v, so S ⊆ X
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hd_gt_degv : (G.degree v : ℝ) < d := by
      have hW_le_M : (W.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hWM
      have h1 : ((r + 1 : ℕ) : ℝ) * (G.edges.card : ℝ) / (M : ℝ) ≤ d :=
        div_le_div_of_nonneg_left (by positivity) hW_pos hW_le_M
      have h2 : (2 * ((r + 1 : ℕ) : ℝ) / (ρ * (t : ℝ))) * (((M - 1).choose (r + 1) : ℕ) : ℝ) <
          ((r + 1 : ℕ) : ℝ) * (G.edges.card : ℝ) / (M : ℝ) := by
        rw [lt_div_iff₀ hM_pos]
        have hrew : (2 * ((r + 1 : ℕ) : ℝ) / (ρ * (t : ℝ))) *
              (((M - 1).choose (r + 1) : ℕ) : ℝ) * (M : ℝ) =
            ((r + 1 : ℕ) : ℝ) * ((2 * ((r + 2 : ℕ) : ℝ) / (ρ * (t : ℝ))) *
              (M.choose (r + 2) : ℝ)) := by
          calc
            (2 * ((r + 1 : ℕ) : ℝ) / (ρ * (t : ℝ))) *
                (((M - 1).choose (r + 1) : ℕ) : ℝ) * (M : ℝ)
                = (2 * ((r + 1 : ℕ) : ℝ) / (ρ * (t : ℝ))) *
                    ((M : ℝ) * (((M - 1).choose (r + 1) : ℕ) : ℝ)) := by ring
            _ = (2 * ((r + 1 : ℕ) : ℝ) / (ρ * (t : ℝ))) *
                  (((r + 2 : ℕ) : ℝ) * (M.choose (r + 2) : ℝ)) := by rw [← hbinom_M]
            _ = ((r + 1 : ℕ) : ℝ) * ((2 * ((r + 2 : ℕ) : ℝ) / (ρ * (t : ℝ))) *
                  (M.choose (r + 2) : ℝ)) := by ring
        rw [hrew]
        exact mul_lt_mul_of_pos_left hgt (by positivity)
      exact (hdeg_v.trans_lt h2).trans_le h1
    have hS_sub_X : S ⊆ X := by
      intro w hw
      rw [mem_filter] at hw ⊢
      refine ⟨hw.1, ?_⟩
      have hdeg_eq : (G.induce W).degree w = G.degree w := by rw [induce_eq_self_of_edges_subset hW]
      rw [hdeg_eq] at hw
      exact_mod_cast hd_gt_degv.trans hw.2
    -- Show (G.edges.card : ℝ) / choose(W-1, r+1) > n / t
    have hfrac_gt : (n : ℝ) / (t : ℝ) <
        (G.edges.card : ℝ) / (((W.card - 1).choose (r + 1) : ℕ) : ℝ) := by
      have h1 : (G.edges.card : ℝ) / (((M - 1).choose (r + 1) : ℕ) : ℝ) ≤
          (G.edges.card : ℝ) / (((W.card - 1).choose (r + 1) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left hE_pos.le hW_ch_pos hW_ch_le
      have h2 : (2 / (ρ * (t : ℝ))) * (M : ℝ) <
          (G.edges.card : ℝ) / (((M - 1).choose (r + 1) : ℕ) : ℝ) := by
        rw [lt_div_iff₀ hM_ch_pos]
        have hrew : (2 / (ρ * (t : ℝ))) * (M : ℝ) * (((M - 1).choose (r + 1) : ℕ) : ℝ) =
            (2 * ((r + 2 : ℕ) : ℝ) / (ρ * (t : ℝ))) * (M.choose (r + 2) : ℝ) := by
          calc
            (2 / (ρ * (t : ℝ))) * (M : ℝ) * (((M - 1).choose (r + 1) : ℕ) : ℝ)
                = (2 / (ρ * (t : ℝ))) * ((M : ℝ) * (((M - 1).choose (r + 1) : ℕ) : ℝ)) := by ring
            _ = (2 / (ρ * (t : ℝ))) * (((r + 2 : ℕ) : ℝ) * (M.choose (r + 2) : ℝ)) := by
              rw [← hbinom_M]
            _ = (2 * ((r + 2 : ℕ) : ℝ) / (ρ * (t : ℝ))) * (M.choose (r + 2) : ℝ) := by ring
        rw [hrew]
        exact hgt
      have h3 : (n : ℝ) / (t : ℝ) < (2 / (ρ * (t : ℝ))) * (M : ℝ) := by
        rw [div_lt_iff₀ ht_pos]
        have hrew : (2 / (ρ * (t : ℝ))) * (M : ℝ) * (t : ℝ) = 2 * (M : ℝ) / ρ := by
          field_simp [hρ.ne', ht_pos.ne']
        rw [hrew, lt_div_iff₀ hρ]
        have hsub_le : ((M - (r + 1) : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M (r + 1)
        linarith
      exact (h3.trans h2).trans_le h1
    -- Finally, X ⊆ (innerLoop I (r + 1) W G F).2 ∩ W, contradicting hloss
    have hX_sub : X ⊆ (innerLoop I (r + 1) W G F).2 ∩ W := by
      intro w hw
      rw [mem_inter]
      refine ⟨?_, (mem_filter.mp hw).1⟩
      simp only [innerLoop, hne, ↓reduceDIte]
      exact mem_union_left _ hw
    have hcard_contra : (n : ℝ) / (t : ℝ) < (((innerLoop I (r + 1) W G F).2 ∩ W).card : ℝ) := by
      have h1 : (S.card : ℝ) ≤ (((innerLoop I (r + 1) W G F).2 ∩ W).card : ℝ) := by
        exact_mod_cast card_le_card (hS_sub_X.trans hX_sub)
      exact (hfrac_gt.trans hS_gt).trans_le h1
    linarith

/-- **Proposition 2 (Maximum Degree Bound)** (`prop2`, `main.tex:324-391`):
for any `q`-uniform hypergraph `H` (`q = r + 1 ≥ 2`) on `n = |V|` vertices, independent set `I`,
subhypergraph cap `cap` satisfying `ρ * n < 2 * (cap - r)` (explicit version of `q = o(ρ n)` in
Footnote 3, `main.tex:357`), and step `t ≥ 1` (valid for all `t ≥ 1`, since `C_t = ∅` when
`t > |I| / r`), every `(≤ cap)`-induced subhypergraph `H[D]` of `H[C_t(I)]` has maximum
`q`-degree at most `(2 * r / (ρ * t)) * choose (cap - 1) r`. -/
theorem max_degree_le_of_containerSet {r : ℕ} (hr : 1 ≤ r) (H : UniformHypergraph (r + 1) V)
    {cap : ℕ} {ρ : ℝ} {I : Finset V} {t : ℕ}
    (hρ : 0 < ρ) (ht : 1 ≤ t) (hI : H.IsStrongIndep I)
    (hmargin : ρ * (Fintype.card V : ℝ) < 2 * ((cap - r : ℕ) : ℝ))
    {D : Finset V} (hDC : D ⊆ containerSet H cap I t) (hD : D.card ≤ cap) (w : V) :
    ((H.induce D).degree w : ℝ) ≤
      (2 * (r : ℝ) / (ρ * (t : ℝ))) * ((cap - 1).choose r : ℝ) := by
  by_cases hrt : I.card < r * t
  · have hC0 : containerSet H cap I t = ∅ :=
      (containerState_invariants hr H cap hI t).2.2.2.2 hrt |>.2
    rw [hC0, subset_empty] at hDC
    subst hDC
    have hdeg0 : (H.induce ∅).degree w = 0 := by
      rw [UniformHypergraph.degree_def, UniformHypergraph.incEdges_def]
      have hemp : (H.induce ∅).edges = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro e he
        obtain ⟨heH, hesub⟩ := UniformHypergraph.mem_induce_edges_iff.mp he
        have hecard := H.edge_card e heH
        have h0 : e = ∅ := subset_empty.mp hesub
        rw [h0, card_empty] at hecard
        omega
      simp [hemp]
    rw [hdeg0, Nat.cast_zero]
    positivity
  have hrt_le : r * t ≤ I.card := le_of_not_gt hrt
  set n := Fintype.card V
  -- Pigeonhole on ∑_{i < t} |C_i \ C_{i+1}| = |C_0| - |C_t| ≤ n
  have hsum : ∑ i ∈ Finset.range t,
      (containerSet H cap I i \ containerSet H cap I (i + 1)).card =
      n - (containerSet H cap I t).card := by
    have htelescope : ∀ k : ℕ, ∑ i ∈ Finset.range k,
        (containerSet H cap I i \ containerSet H cap I (i + 1)).card =
        (containerSet H cap I 0).card - (containerSet H cap I k).card := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : containerSet H cap I (k + 1) ⊆ containerSet H cap I k :=
          containerSet_step_subset H cap I k
        have h2 : containerSet H cap I k ⊆ containerSet H cap I 0 :=
          containerSet_antitone H cap I (Nat.zero_le k)
        have hc1 := card_le_card h1
        have hc2 := card_le_card h2
        rw [card_sdiff_of_subset h1]
        omega
    simpa [n, containerSet_zero] using htelescope t
  have hsum_le : (∑ i ∈ Finset.range t,
      ((containerSet H cap I i \ containerSet H cap I (i + 1)).card : ℝ)) ≤ (n : ℝ) := by
    have hnat : ∑ i ∈ Finset.range t,
        (containerSet H cap I i \ containerSet H cap I (i + 1)).card ≤ n := by
      rw [hsum]; exact Nat.sub_le _ _
    exact_mod_cast hnat
  have hexists_j : ∃ j ∈ Finset.range t,
      ((containerSet H cap I j \ containerSet H cap I (j + 1)).card : ℝ) ≤ (n : ℝ) / (t : ℝ) := by
    by_contra hall
    push Not at hall
    have hgt : (n : ℝ) < ∑ i ∈ Finset.range t,
        ((containerSet H cap I i \ containerSet H cap I (i + 1)).card : ℝ) := by
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      calc
        (n : ℝ) = ∑ _i ∈ Finset.range t, (n : ℝ) / (t : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ ht_pos.ne']
        _ < ∑ i ∈ Finset.range t,
              ((containerSet H cap I i \ containerSet H cap I (i + 1)).card : ℝ) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
    linarith
  obtain ⟨j, hj_mem, hj_loss⟩ := hexists_j
  have hj_lt : j < t := Finset.mem_range.mp hj_mem
  set Fj := containerFingerprint H cap I j
  set Cj := containerSet H cap I j
  have hinv_j := containerState_invariants hr H cap hI j
  have hIC_eq : I ∩ Cj = I \ Fj := by
    ext x; simp only [mem_inter, mem_sdiff]
    exact ⟨fun ⟨hxI, hxC⟩ ↦ ⟨hxI, fun hxF ↦ (disjoint_left.mp hinv_j.2.2.1 hxF) hxC⟩,
      fun ⟨hxI, hxF⟩ ↦ ⟨hxI, hinv_j.2.1 (mem_sdiff.mpr ⟨hxI, hxF⟩)⟩⟩
  have hrj : r ≤ (I \ Fj).card := by
    have hFc : Fj.card = r * j := hinv_j.2.2.2.1 (by
      have : r * j ≤ r * t := Nat.mul_le_mul_left r hj_lt.le
      omega)
    have h1 : r * (j + 1) ≤ I.card := (Nat.mul_le_mul_left r (Nat.succ_le_of_lt hj_lt)).trans hrt_le
    rw [card_sdiff_of_subset hinv_j.1, hFc, Nat.mul_succ] at *
    omega
  have hne_j : (I ∩ Cj).Nonempty := by rw [hIC_eq]; exact Finset.card_pos.mp (by omega)
  have hcond_j : r ≤ (I \ Fj).card ∧ (I ∩ Cj).Nonempty := ⟨hrj, hne_j⟩
  set vj := pickBest (I ∩ Cj) hne_j (cappedMaxDeg H Cj cap)
  set Dj := bestCappedSubset H Cj cap vj
  have hDj := bestCappedSubset_spec H Cj cap vj
  set Xq := Cj.filter fun u ↦ cappedMaxDeg H Cj cap vj < cappedMaxDeg H Cj cap u
  have hCj1 : containerSet H cap I (j + 1) =
      Cj \ (Xq ∪ (innerLoop I r Dj (H.induce Dj) Fj).2) := by
    change (containerStep H cap I (Fj, Cj)).2 = _
    simp only [containerStep]
    rw [dite_eq_left_of_eq_true (eq_true hcond_j)]
  -- Bound cappedMaxDeg H Cj cap vj using the inner-loop Claim on linkHypergraph (H.induce Dj) vj
  have hvj_deg : (cappedMaxDeg H Cj cap vj : ℝ) ≤
      (2 * (r : ℝ) / (ρ * (t : ℝ))) * ((cap - 1).choose r : ℝ) := by
    rw [← hDj.2.2]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨k, rfl⟩
    set G := H.induce Dj
    set G' := linkHypergraph G vj
    rw [← card_edges_linkHypergraph G vj]
    by_cases hG'0 : G'.edges = ∅
    · rw [hG'0, card_empty, Nat.cast_zero]
      positivity
    have hG'ne : G'.edges.Nonempty := nonempty_iff_ne_empty.mpr hG'0
    have hG_sub : ∀ e ∈ G.edges, e ⊆ Dj := fun e he ↦
      (UniformHypergraph.mem_induce_edges_iff.mp he).2
    have hvj_Dj : vj ∈ Dj := mem_of_linkHypergraph_nonempty hG_sub hG'ne
    have hW'_sub : ∀ f ∈ G'.edges, f ⊆ Dj.erase vj := edges_linkHypergraph_subset hG_sub
    have hW'_card : (Dj.erase vj).card ≤ cap - 1 := by
      rw [card_erase_of_mem hvj_Dj]
      exact Nat.sub_le_sub_right hDj.2.1 1
    have hvj_IF : vj ∈ I \ Fj := hIC_eq ▸ pickBest_mem (I ∩ Cj) hne_j (cappedMaxDeg H Cj cap)
    have hk_rem : k ≤ (I \ insert vj Fj).card := by
      rw [show I \ insert vj Fj = (I \ Fj).erase vj by ext x; simp; tauto,
        card_erase_of_mem hvj_IF]
      omega
    have hmargin' : ρ * (n : ℝ) < 2 * (((cap - 1) - k : ℕ) : ℝ) := by
      rwa [Nat.sub_sub, Nat.add_comm 1 k]
    have hloss' : (((innerLoop I k (Dj.erase vj) G' (insert vj Fj)).2 ∩ (Dj.erase vj)).card : ℝ) ≤
        (n : ℝ) / (t : ℝ) := by
      have hsub : (innerLoop I k (Dj.erase vj) G' (insert vj Fj)).2 ∩ (Dj.erase vj) ⊆
          Cj \ containerSet H cap I (j + 1) := by
        intro x hx
        rw [mem_inter] at hx
        have hxDj : x ∈ Dj := erase_subset vj Dj hx.2
        have hxCj : x ∈ Cj := hDj.1 hxDj
        rw [mem_sdiff, hCj1]
        refine ⟨hxCj, fun hnot ↦ ?_⟩
        rw [mem_sdiff] at hnot
        apply hnot.2
        apply mem_union_right
        have hneIF : (I \ Fj).Nonempty := hIC_eq ▸ hne_j
        have hv_first : pickBest (I \ Fj) hneIF (H.induce Dj).degree = vj :=
          outerVertex_eq_firstInnerVertex H cap hIC_eq hne_j
        have hstep_inner :
            (innerLoop I (k + 1) Dj (H.induce Dj) Fj).2 =
              (Dj.filter fun u ↦ (H.induce Dj).degree vj < (H.induce Dj).degree u) ∪
                insert vj (innerLoop I k (Dj.erase vj) G' (insert vj Fj)).2 := by
          simp only [innerLoop, hneIF, ↓reduceDIte, hv_first, G', G]
        rw [hstep_inner]
        exact mem_union_right _ (mem_insert_of_mem hx.1)
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans hj_loss
    exact innerLoop_card_edges_le I k G' hρ ht hW'_sub hW'_card hk_rem hmargin' hloss'
  -- Now deduce the bound for any w in D ⊆ C_t ⊆ C_{j+1} ⊆ C_j
  by_cases hwD : w ∈ D
  · have hCt_sub : containerSet H cap I t ⊆ containerSet H cap I (j + 1) :=
      containerSet_antitone H cap I (Nat.succ_le_of_lt hj_lt)
    have hCj1_sub : containerSet H cap I (j + 1) ⊆ Cj := containerSet_step_subset H cap I j
    have hwCj1 : w ∈ containerSet H cap I (j + 1) := hCt_sub (hDC hwD)
    have hwCj : w ∈ Cj := hCj1_sub hwCj1
    have hDCj : D ⊆ Cj := hDC.trans (hCt_sub.trans hCj1_sub)
    have hnotXq : w ∉ Xq := by
      rw [hCj1, mem_sdiff, mem_union] at hwCj1
      exact fun h ↦ hwCj1.2 (Or.inl h)
    have hw_cap : cappedMaxDeg H Cj cap w ≤ cappedMaxDeg H Cj cap vj := by
      by_contra hlt
      exact hnotXq (mem_filter.mpr ⟨hwCj, lt_of_not_ge hlt⟩)
    have hw_deg : (H.induce D).degree w ≤ cappedMaxDeg H Cj cap vj :=
      (degree_induce_le_cappedMaxDeg H hDCj hD w).trans hw_cap
    exact (Nat.cast_le.mpr hw_deg).trans hvj_deg
  · have hdeg0 : (H.induce D).degree w = 0 := by
      rw [UniformHypergraph.degree_def, UniformHypergraph.incEdges_def, card_eq_zero,
        filter_eq_empty_iff]
      intro e he hwe
      exact hwD ((UniformHypergraph.mem_induce_edges_iff.mp he).2 hwe)
    rw [hdeg0, Nat.cast_zero]
    positivity

omit [Fintype V] in
/-- Upper bound on `cappedMaxDeg` from a uniform degree bound on `(≤ cap)`-subsets of `C`. -/
theorem cappedMaxDeg_le_of_forall {q : ℕ} (H : UniformHypergraph q V) {C : Finset V}
    {cap m : ℕ} {u : V} (h : ∀ D ⊆ C, D.card ≤ cap → (H.induce D).degree u ≤ m) :
    cappedMaxDeg H C cap u ≤ m := by
  rw [cappedMaxDeg]
  apply Finset.sup_le
  intro D hD
  obtain ⟨hDC, hDcard⟩ := mem_filter.mp hD
  exact h D (mem_powerset.mp hDC) hDcard

private theorem innerLoop_removed_subset (I : Finset V) (r : ℕ) :
    ∀ (W : Finset V) (G : UniformHypergraph (r + 1) V) (F : Finset V),
      (∀ e ∈ G.edges, e ⊆ W) →
      (innerLoop I r W G F).2 ⊆ W ∪ ((innerLoop I r W G F).1 \ F) := by
  induction r with
  | zero =>
    intro W G F hW x hx
    simp only [innerLoop, mem_filter, mem_univ, true_and] at hx
    exact mem_union_left _ (hW {x} hx (mem_singleton_self x))
  | succ r ih =>
    intro W G F hW
    simp only [innerLoop]
    split_ifs with hne
    · set v := pickBest (I \ F) hne G.degree
      have hv_notF : v ∉ F := (mem_sdiff.mp (pickBest_mem (I \ F) hne G.degree)).2
      have hrec := ih (W.erase v) (linkHypergraph G v) (insert v F) (edges_linkHypergraph_subset hW)
      have hv_in_out : v ∈ (innerLoop I r (W.erase v) (linkHypergraph G v) (insert v F)).1 :=
        innerLoop_fingerprint_subset I r _ _ _ (mem_insert_self v F)
      intro x hx
      rw [mem_union, mem_insert] at hx
      rcases hx with hX | rfl | hrem
      · exact mem_union_left _ (mem_filter.mp hX).1
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hv_in_out, hv_notF⟩)
      · rcases mem_union.mp (hrec hrem) with hxW | hxF
        · exact mem_union_left _ (erase_subset v W hxW)
        · rw [mem_sdiff] at hxF
          exact mem_union_right _ (mem_sdiff.mpr ⟨hxF.1, fun h ↦ hxF.2 (mem_insert_of_mem h)⟩)
    · exact empty_subset _

/-- One-step container size lower bound when `cappedMaxDeg` is constant on `C_j(I)`:
if `r * (j + 1) ≤ |I|` and every vertex of `C_j(I)` achieves the same `cappedMaxDeg`, then
at most `cap + r` vertices are removed in step `j + 1`. -/
theorem containerSet_succ_card_ge_of_cappedMaxDeg_const {r : ℕ} (hr : 1 ≤ r)
    (H : UniformHypergraph (r + 1) V) (cap : ℕ) {I : Finset V} (hI : H.IsStrongIndep I)
    {j m : ℕ} (hrt : r * (j + 1) ≤ I.card)
    (hconst : ∀ w ∈ containerSet H cap I j, cappedMaxDeg H (containerSet H cap I j) cap w = m) :
    (containerSet H cap I j).card - (cap + r) ≤ (containerSet H cap I (j + 1)).card := by
  set Fj := containerFingerprint H cap I j
  set Cj := containerSet H cap I j
  have hinv_j := containerState_invariants hr H cap hI j
  have hFc : Fj.card = r * j := hinv_j.2.2.2.1 (by rw [Nat.mul_succ] at hrt; omega)
  have hr_le : r ≤ (I \ Fj).card := by
    rw [card_sdiff_of_subset hinv_j.1, hFc, Nat.mul_succ] at *; omega
  have hne : (I ∩ Cj).Nonempty := by
    have hsub : I \ Fj ⊆ I ∩ Cj := subset_inter sdiff_subset hinv_j.2.1
    exact (Finset.card_pos.mp (by omega : 0 < (I \ Fj).card)).mono hsub
  have hcond : r ≤ (I \ Fj).card ∧ (I ∩ Cj).Nonempty := ⟨hr_le, hne⟩
  change Cj.card - (cap + r) ≤ (containerStep H cap I (Fj, Cj)).2.card
  simp only [containerStep]
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  set vj := pickBest (I ∩ Cj) hcond.2 (cappedMaxDeg H Cj cap)
  set Dj := bestCappedSubset H Cj cap vj
  set Xq := Cj.filter fun w ↦ cappedMaxDeg H Cj cap vj < cappedMaxDeg H Cj cap w
  have hXq_empty : Xq = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro w hw
    obtain ⟨hwC, hlt⟩ := mem_filter.mp hw
    have hvjC : vj ∈ Cj := (mem_inter.mp (pickBest_mem _ hcond.2 _)).2
    rw [hconst w hwC, hconst vj hvjC] at hlt
    exact lt_irrefl _ hlt
  have hrem_sub : (innerLoop I r Dj (H.induce Dj) Fj).2 ⊆
      Dj ∪ ((innerLoop I r Dj (H.induce Dj) Fj).1 \ Fj) :=
    innerLoop_removed_subset I r Dj (H.induce Dj) Fj
      (fun e he ↦ (UniformHypergraph.mem_induce_edges_iff.mp he).2)
  have hFout_card : ((innerLoop I r Dj (H.induce Dj) Fj).1 \ Fj).card = r := by
    have hsubF := (innerLoop_fingerprint_bounds I r Dj (H.induce Dj) Fj hinv_j.1).1
    have hc := card_innerLoop_fingerprint I r Dj (H.induce Dj) Fj hinv_j.1 hcond.1
    rw [card_sdiff_of_subset hsubF, hc]; omega
  have hDj_card : Dj.card ≤ cap := (bestCappedSubset_spec H Cj cap vj).2.1
  have hrem_card : (Xq ∪ (innerLoop I r Dj (H.induce Dj) Fj).2).card ≤ cap + r := by
    rw [hXq_empty, empty_union]
    calc
      (innerLoop I r Dj (H.induce Dj) Fj).2.card
          ≤ (Dj ∪ ((innerLoop I r Dj (H.induce Dj) Fj).1 \ Fj)).card := card_le_card hrem_sub
      _ ≤ Dj.card + ((innerLoop I r Dj (H.induce Dj) Fj).1 \ Fj).card := card_union_le _ _
      _ ≤ cap + r := by omega
  have hcs : Cj.card - (Xq ∪ (innerLoop I r Dj (H.induce Dj) Fj).2).card ≤
      (Cj \ (Xq ∪ (innerLoop I r Dj (H.induce Dj) Fj).2)).card := by
    have h1 := card_sdiff_add_card_inter Cj (Xq ∪ (innerLoop I r Dj (H.induce Dj) Fj).2)
    have h2 : (Cj ∩ (Xq ∪ (innerLoop I r Dj (H.induce Dj) Fj).2)).card ≤
        (Xq ∪ (innerLoop I r Dj (H.induce Dj) Fj).2).card := card_le_card inter_subset_right
    omega
  exact le_trans (Nat.sub_le_sub_left hrem_card _) hcs

end AlgorithmOne

end Papers.arxiv_2607_13011
