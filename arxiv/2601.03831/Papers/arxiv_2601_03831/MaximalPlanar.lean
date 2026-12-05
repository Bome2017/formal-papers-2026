module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Zheyu Wu, Shanpu Shen, Bruno
   Clerckx, "Low-Complexity Planar Beyond-Diagonal RIS Architecture Design Using Graph Theory",
   arXiv:2601.03831 (v2), https://arxiv.org/abs/2601.03831. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import Papers.arxiv_2601_03831.BandConnected

/-!
# Maximal-Planar-Connected BD-RIS Architectures

Formalizes Section IV (Proposition 5, Definition 2, and Examples 1–3, together with Figs. 4–5) of
*Low-Complexity Planar Beyond-Diagonal RIS Architecture Design Using Graph Theory*
(`arXiv:2601.03831v2`) by M. Nerini, Z. Wu, S. Shen, and B. Clerckx:

1. **Proposition 5 and Definition 2 (Maximal-Planar-Connected RIS)**:
   - Every topologically planar graph on $N \ge 3$ vertices satisfies $|E(\mathcal{G})| \le 3N - 6$
     (`ncard_edgeSet_le_three_mul_sub_six_of_isTopologicallyPlanar`).
   - Reuses upstream `SimpleGraph.IsMaximalPlanarGraph` from `PaperLib` for $N \ge 3$ and
     defines `IsMaximalPlanarConnectedFamily arch` by requiring `(arch N).IsMaximalPlanarGraph`
     for all $N \ge 3$ and `arch N = completeGraph (Fin N)` for $N < 3$.
   - Proves edge-maximality against any strict supergraph (`not_exists_gt_isTopologicallyPlanar`
     and `not_isTopologicallyPlanar_sup_edge` for all $N$), circuit complexity $4N - 6$ for
     $N \ge 3$ (`IsMaximalPlanarConnectedFamily.circuitComplexity_eq`), and a negative $N = 2$
     sharpness witness (`not_isMaximalPlanarConnectedFamily_truncate_singleConnected`).
2. **Examples 1, 2, and 3 (Figs. 2, 4, and 5)**:
   - Exact edge counts `(example{1,2,3}Graph (n + 3)).edgeSet.ncard = 3 * (n + 3) - 6`, inductive
     planar-map constructions (`example2PlanarMapAndTriangle`, `example3PlanarMapAndTriangle`),
     planarity (`isTopologicallyPlanar_example{2,3}Graph`), maximal-planar-connected proofs
     (`isMaximalPlanarConnectedFamily_example{1,2,3}`), and the $N = 8$ summary
     `examples_fin8_circuitComplexity` ($18$ interconnections and $26$ tunable admittances).

## Main declarations

* `Papers.arxiv_2601_03831.ncard_edgeSet_le_three_mul_sub_six_of_isTopologicallyPlanar`
* `Papers.arxiv_2601_03831.IsMaximalPlanarConnectedFamily`
* `Papers.arxiv_2601_03831.ncard_edgeSet_example1Graph`
* `Papers.arxiv_2601_03831.isMaximalPlanarConnectedFamily_example1`
* `Papers.arxiv_2601_03831.example2PlanarMapAndTriangle`
* `Papers.arxiv_2601_03831.isTopologicallyPlanar_example2Graph`
* `Papers.arxiv_2601_03831.isMaximalPlanarConnectedFamily_example2`
* `Papers.arxiv_2601_03831.example3PlanarMapAndTriangle`
* `Papers.arxiv_2601_03831.isTopologicallyPlanar_example3Graph`
* `Papers.arxiv_2601_03831.isMaximalPlanarConnectedFamily_example3`
* `Papers.arxiv_2601_03831.examples_fin8_circuitComplexity`

## Source correspondence

* `main.tex` (`arXiv:2601.03831v2`), Section IV:
  Proposition 5, Definition 2, and Examples 1–3 (Figs. 2, 4, and 5).
-/

public section

namespace Papers.arxiv_2601_03831

open Equiv SimpleGraph Function

/-! ### 1. Proposition 5 (`pro:3N-6`) and Definition 2 (Maximal-Planar-Connected RIS) -/

section MaximalPlanarDefinition

/-- **Proposition 5**: a planar BD-RIS graph on $N \ge 3$ elements has at most
$3N - 6$ edges ($|\mathcal{E}| \le 3N - 6$). -/
theorem ncard_edgeSet_le_three_mul_sub_six_of_isTopologicallyPlanar {N : ℕ}
    {G : SimpleGraph (Fin N)} (hP : G.IsTopologicallyPlanar) (hN : 3 ≤ N) :
    G.edgeSet.ncard ≤ 3 * N - 6 := by
  have hb := hP.ncard_edgeSet_add_six_le (by rw [Nat.card_fin]; exact hN)
  rw [Nat.card_fin] at hb
  omega

/-- Any planar-connected BD-RIS architecture family `arch` satisfies
`(arch N).edgeSet.ncard ≤ 3 * N - 6` for every $N \ge 3$. -/
theorem IsPlanarConnectedFamily.ncard_edgeSet_le_three_mul_sub_six
    {arch : ∀ N : ℕ, SimpleGraph (Fin N)} (hP : IsPlanarConnectedFamily arch)
    {N : ℕ} (hN : 3 ≤ N) :
    (arch N).edgeSet.ncard ≤ 3 * N - 6 :=
  ncard_edgeSet_le_three_mul_sub_six_of_isTopologicallyPlanar (hP N) hN

/-- **Definition 2 (Maximal-Planar-Connected RIS Architecture)**: a BD-RIS architecture family
`arch : ∀ N : ℕ, SimpleGraph (Fin N)` is *maximal-planar-connected* if `arch N` is maximal planar
(`SimpleGraph.IsMaximalPlanarGraph` from `PaperLib`) for every $N \ge 3$, and coincides with the
complete graph `completeGraph (Fin N)` for $N < 3$. -/
@[expose]
def IsMaximalPlanarConnectedFamily (arch : ∀ N : ℕ, SimpleGraph (Fin N)) : Prop :=
  (∀ N : ℕ, 3 ≤ N → (arch N).IsMaximalPlanarGraph) ∧
    (∀ N : ℕ, N < 3 → arch N = completeGraph (Fin N))

/-- Definitional expansion of `IsMaximalPlanarConnectedFamily`. -/
theorem isMaximalPlanarConnectedFamily_def (arch : ∀ N : ℕ, SimpleGraph (Fin N)) :
    IsMaximalPlanarConnectedFamily arch =
      ((∀ N : ℕ, 3 ≤ N → (arch N).IsMaximalPlanarGraph) ∧
        (∀ N : ℕ, N < 3 → arch N = completeGraph (Fin N))) := rfl

/-- Unfolding characterization of `IsMaximalPlanarConnectedFamily`. -/
@[simp, grind =]
theorem isMaximalPlanarConnectedFamily_iff (arch : ∀ N : ℕ, SimpleGraph (Fin N)) :
    IsMaximalPlanarConnectedFamily arch ↔
      (∀ N : ℕ, 3 ≤ N → (arch N).IsMaximalPlanarGraph) ∧
        (∀ N : ℕ, N < 3 → arch N = completeGraph (Fin N)) := Iff.rfl

/-- Characterization of `IsMaximalPlanarConnectedFamily` via `IsPlanarConnectedFamily` and the
exact edge count $3N - 6$ for $N \ge 3$. -/
theorem isMaximalPlanarConnectedFamily_iff_isPlanar_and_ncard
    (arch : ∀ N : ℕ, SimpleGraph (Fin N)) :
    IsMaximalPlanarConnectedFamily arch ↔
      IsPlanarConnectedFamily arch ∧
        (∀ N : ℕ, 3 ≤ N → (arch N).edgeSet.ncard = 3 * N - 6) ∧
        (∀ N : ℕ, N < 3 → arch N = completeGraph (Fin N)) := by
  constructor
  · intro ⟨hmax, hlt⟩
    refine ⟨fun N ↦ ?_, fun N hN ↦ ?_, hlt⟩
    · by_cases h3 : 3 ≤ N
      · exact (isTopologicallyPlanar_iff_isKuratowskiPlanar (arch N)).mpr (hmax N h3).2.1
      · exact isTopologicallyPlanar_of_card_le_four _ (by rw [Nat.card_fin]; omega)
    · have hed := (hmax N hN).2.2
      rw [Nat.card_fin] at hed
      omega
  · intro ⟨hp, hed, hlt⟩
    refine ⟨fun N hN ↦ ?_, hlt⟩
    exact SimpleGraph.IsMaximalPlanarGraph.of_isTopologicallyPlanar
      (by rw [Nat.card_fin]; exact hN) (hp N) (by rw [Nat.card_fin, hed N hN]; omega)

/-- Every maximal-planar-connected BD-RIS architecture is planar-connected. -/
theorem IsMaximalPlanarConnectedFamily.isPlanarConnectedFamily
    {arch : ∀ N : ℕ, SimpleGraph (Fin N)} (h : IsMaximalPlanarConnectedFamily arch) :
    IsPlanarConnectedFamily arch :=
  ((isMaximalPlanarConnectedFamily_iff_isPlanar_and_ncard arch).mp h).1

/-- Any maximal-planar-connected BD-RIS architecture has $3N - 6$ edges for every $N \ge 3$. -/
theorem IsMaximalPlanarConnectedFamily.ncard_edgeSet_eq
    {arch : ∀ N : ℕ, SimpleGraph (Fin N)} (h : IsMaximalPlanarConnectedFamily arch)
    {N : ℕ} (hN : 3 ≤ N) :
    (arch N).edgeSet.ncard = 3 * N - 6 :=
  ((isMaximalPlanarConnectedFamily_iff_isPlanar_and_ncard arch).mp h).2.1 N hN

/-- Any maximal-planar-connected BD-RIS architecture has circuit complexity $4N - 6$ for every
$N \ge 3$ ($3N - 6$ interconnecting admittances plus $N$ ground admittances). -/
theorem IsMaximalPlanarConnectedFamily.circuitComplexity_eq
    {arch : ∀ N : ℕ, SimpleGraph (Fin N)} (h : IsMaximalPlanarConnectedFamily arch)
    {N : ℕ} (hN : 3 ≤ N) :
    circuitComplexity (arch N) = 4 * N - 6 := by
  rw [circuitComplexity_def, h.ncard_edgeSet_eq hN]
  omega

/-- Edge-maximality for all $N \in \mathbb{N}$: a maximal-planar-connected architecture admits no
strictly larger planar simple graph `arch N < H` on `Fin N`. -/
theorem IsMaximalPlanarConnectedFamily.not_exists_gt_isTopologicallyPlanar
    {arch : ∀ N : ℕ, SimpleGraph (Fin N)} (h : IsMaximalPlanarConnectedFamily arch) (N : ℕ) :
    ¬ ∃ H : SimpleGraph (Fin N), arch N < H ∧ H.IsTopologicallyPlanar := by
  rintro ⟨H, hlt, hP⟩
  by_cases hN : 3 ≤ N
  · have hb : H.edgeSet.ncard + 6 ≤ 3 * Nat.card (Fin N) := by
      have h1 := ncard_edgeSet_le_three_mul_sub_six_of_isTopologicallyPlanar hP hN
      rw [Nat.card_fin]
      omega
    exact (h.1 N hN).not_lt_of_ncard_edgeSet_add_six_le hb hlt
  · have htop : arch N = ⊤ := by
      rw [h.2 N (by omega), completeGraph_eq_top]
    rw [htop] at hlt
    exact not_top_lt hlt

/-- Adding any absent edge `s(u, v)` to `arch N` for any $N \in \mathbb{N}$ destroys planarity
(vacuously impossible for $N < 3$ since `arch N = completeGraph (Fin N)` is already complete). -/
theorem IsMaximalPlanarConnectedFamily.not_isTopologicallyPlanar_sup_edge
    {arch : ∀ N : ℕ, SimpleGraph (Fin N)} (h : IsMaximalPlanarConnectedFamily arch)
    (N : ℕ) {u v : Fin N} (huv : u ≠ v) (hnadj : ¬ (arch N).Adj u v) :
    ¬ (arch N ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).IsTopologicallyPlanar := by
  intro hsup
  let G' := arch N ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hle : arch N ≤ G' := le_sup_left
  have hadjG' : G'.Adj u v := Or.inr ⟨Set.mem_singleton _, huv⟩
  have hne : arch N ≠ G' := fun heq ↦ hnadj (heq ▸ hadjG')
  exact h.not_exists_gt_isTopologicallyPlanar N ⟨G', lt_of_le_of_ne hle hne, hsup⟩

/-- Negative $N = 2$ sharpness witness: `singleConnectedGraph 2 ≠ completeGraph (Fin 2)`. -/
theorem singleConnectedGraph_two_ne_completeGraph :
    singleConnectedGraph 2 ≠ completeGraph (Fin 2) := by
  intro heq
  have hadj : (completeGraph (Fin 2)).Adj 0 1 := by decide
  rw [← heq] at hadj
  exact singleConnectedGraph_adj 2 0 1 hadj

end MaximalPlanarDefinition

/-! ### 2. Inductive Edge Counts and Planar Maps for Examples 1, 2, and 3 (Figs. 2, 4, 5) -/

section ExamplesOneTwoThree

private lemma card_edgeFinset_sub_one_of_deg_three {n : ℕ}
    (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (G₀ : SimpleGraph (Fin n)) [DecidableRel G₀.Adj]
    (hG₀ : ∀ u v : Fin n, G.Adj u.castSucc v.castSucc ↔ G₀.Adj u v)
    (hdeg : (G.neighborFinset (Fin.last n)).card = 3) :
    G.edgeFinset.card = G₀.edgeFinset.card + 3 := by
  classical
  have hsumG := G.sum_degrees_eq_twice_card_edges
  have hsumG₀ := G₀.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ v : Fin (n + 1), G.degree v =
      (∑ u : Fin n, G.degree u.castSucc) + G.degree (Fin.last n) :=
    Fin.sum_univ_castSucc (fun v ↦ G.degree v)
  have hdeg_last : G.degree (Fin.last n) = 3 := by
    rwa [← G.card_neighborFinset_eq_degree]
  have hdeg_u : ∀ u : Fin n,
      G.degree u.castSucc =
        G₀.degree u + if G.Adj u.castSucc (Fin.last n) then 1 else 0 := by
    intro u
    rw [← G.card_neighborFinset_eq_degree, ← G₀.card_neighborFinset_eq_degree]
    let f : Fin n → Fin (n + 1) := Fin.castSucc
    have hf_inj : Injective f := Fin.castSucc_injective n
    have hmap : G.neighborFinset u.castSucc =
        (G₀.neighborFinset u).map ⟨f, hf_inj⟩ ∪
          (if G.Adj u.castSucc (Fin.last n) then {Fin.last n} else ∅) := by
      ext w
      rcases Fin.lastCases (motive := fun x ↦ x = Fin.last n ∨ ∃ j : Fin n, j.castSucc = x)
          (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) w with hlast | ⟨j, hj⟩
      · rw [hlast]
        split_ifs with hadj
        · simp [f, hadj, Fin.castSucc_ne_last]
        · simp [f, hadj, Fin.castSucc_ne_last]
      · rw [← hj]
        simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
          mem_neighborFinset, hG₀, f]
        split_ifs with hadj
        · simp [Fin.castSucc_injective n |>.eq_iff, Fin.castSucc_ne_last]
        · simp [Fin.castSucc_injective n |>.eq_iff]
    have hdisj : Disjoint ((G₀.neighborFinset u).map ⟨f, hf_inj⟩)
        (if G.Adj u.castSucc (Fin.last n) then {Fin.last n} else ∅) := by
      split_ifs
      · simp only [Finset.disjoint_singleton_right, Finset.mem_map,
          Function.Embedding.coeFn_mk, not_exists, not_and]
        intro j _
        exact Fin.castSucc_ne_last j
      · exact Finset.disjoint_empty_right _
    rw [hmap, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    split_ifs <;> simp
  have hsum_u : ∑ u : Fin n, G.degree u.castSucc =
      (∑ u : Fin n, G₀.degree u) +
        (Finset.univ.filter fun u : Fin n ↦ G.Adj u.castSucc (Fin.last n)).card := by
    simp_rw [hdeg_u, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
  have hfilter : (Finset.univ.filter fun u : Fin n ↦ G.Adj u.castSucc (Fin.last n)).card = 3 := by
    rw [← hdeg]
    refine Finset.card_bij (fun u _ ↦ u.castSucc) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ ?_)
      (fun w hw ↦ ?_)
    · rw [Finset.mem_filter] at hu
      rw [mem_neighborFinset]
      exact hu.2.symm
    · exact Fin.castSucc_injective n h
    · rw [mem_neighborFinset] at hw
      rcases Fin.lastCases (motive := fun x ↦ x = Fin.last n ∨ ∃ j : Fin n, j.castSucc = x)
          (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) w with hlast | ⟨j, hj⟩
      · exact absurd (hlast ▸ hw) (G.loopless.irrefl _)
      · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hj ▸ hw).symm⟩, hj⟩
  omega

private lemma card_edgeFinset_eq_of_eq {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) :
    G.edgeFinset.card = H.edgeFinset.card := by
  classical
  rw [← Set.ncard_coe_finset, coe_edgeFinset, h, ← coe_edgeFinset, Set.ncard_coe_finset]

/-- Exact edge count of `example1Graph (n + 3)`: $3(n + 3) - 6 = 3n + 3$. -/
theorem ncard_edgeSet_example1Graph (n : ℕ) :
    (example1Graph (n + 3)).edgeSet.ncard = 3 * (n + 3) - 6 := by
  have hfin : (example1Graph (n + 3)).edgeFinset.card = 3 * n + 3 := by
    induction n with
    | zero =>
      rw [card_edgeFinset_eq_of_eq (example1Graph_eq_completeGraph_of_le_four (by omega))]
      decide
    | succ n ih =>
      have hsub : ∀ u v : Fin (n + 3),
          (example1Graph (n + 4)).Adj u.castSucc v.castSucc ↔ (example1Graph (n + 3)).Adj u v := by
        intro u v
        simp only [example1Graph_adj, Fin.val_castSucc, ne_eq, Fin.ext_iff]
      have hdeg : ((example1Graph (n + 4)).neighborFinset (Fin.last (n + 3))).card = 3 := by
        have heq : (example1Graph (n + 4)).neighborFinset (Fin.last (n + 3)) =
            {⟨n, by omega⟩, ⟨n + 1, by omega⟩, ⟨n + 2, by omega⟩} := by
          ext w
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro h
            rw [mem_neighborFinset, example1Graph_adj] at h
            have hne := Fin.val_ne_of_ne h.1
            have h1 := h.2.1
            have h2 := h.2.2
            have hlast : (Fin.last (n + 3)).val = n + 3 := Fin.val_last _
            rw [hlast] at hne h1 h2
            have hw := w.isLt
            rcases (by omega : w.val = n ∨ w.val = n + 1 ∨ w.val = n + 2) with hv | hv | hv
            · exact Or.inl (Fin.ext hv)
            · exact Or.inr (Or.inl (Fin.ext hv))
            · exact Or.inr (Or.inr (Fin.ext hv))
          · rintro (rfl | rfl | rfl)
            · simp [mem_neighborFinset, example1Graph_adj, Fin.ext_iff, Fin.val_last]; omega
            · simp [mem_neighborFinset, example1Graph_adj, Fin.ext_iff, Fin.val_last]
            · simp [mem_neighborFinset, example1Graph_adj, Fin.ext_iff, Fin.val_last]
        rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Fin.ext_iff]
        · simp [Fin.ext_iff]
      have hcard := card_edgeFinset_sub_one_of_deg_three (example1Graph (n + 4))
        (example1Graph (n + 3)) hsub hdeg
      rw [show n + 1 + 3 = n + 4 from rfl]
      omega
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- **Example 1 (`3`-Band-Connected RIS) is Maximal-Planar-Connected**:
`example1Graph` is maximal planar for every $N \ge 3$ and equals `completeGraph (Fin N)` for
$N < 3$. -/
theorem isMaximalPlanarConnectedFamily_example1 :
    IsMaximalPlanarConnectedFamily example1Graph := by
  rw [isMaximalPlanarConnectedFamily_iff_isPlanar_and_ncard]
  refine ⟨isTopologicallyPlanar_example1Graph, fun N hN ↦ ?_, fun N hN ↦
    example1Graph_eq_completeGraph_of_le_four (by omega)⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 3 := ⟨N - 3, by omega⟩
  exact ncard_edgeSet_example1Graph n

/-- Sharpness of the $N < 3$ completeness condition: modifying `example1Graph` for $N < 3$ to be
`singleConnectedGraph N` still satisfies `SimpleGraph.IsMaximalPlanarGraph` for all $N \ge 3$, yet
fails `IsMaximalPlanarConnectedFamily` at $N = 2$. -/
theorem not_isMaximalPlanarConnectedFamily_truncate_singleConnected :
    let arch : ∀ N : ℕ, SimpleGraph (Fin N) :=
      fun N ↦ if N < 3 then singleConnectedGraph N else example1Graph N
    (∀ N : ℕ, 3 ≤ N → (arch N).IsMaximalPlanarGraph) ∧
      ¬ IsMaximalPlanarConnectedFamily arch := by
  intro arch
  refine ⟨fun N hN ↦ ?_, fun hmax ↦ ?_⟩
  · have harch : arch N = example1Graph N := by
      dsimp [arch]; split_ifs with hlt
      · exact absurd hlt (by omega)
      · rfl
    rw [harch]
    exact isMaximalPlanarConnectedFamily_example1.1 N hN
  · have h2 : arch 2 = singleConnectedGraph 2 := rfl
    exact singleConnectedGraph_two_ne_completeGraph (h2 ▸ hmax.2 2 (by omega))

/-- **Example 2 Inductive Planar Map Construction**: for every $n : \mathbb{N}$,
`example2Graph (n + 3)` admits a combinatorial planar map with outer triangular face
`(0, n + 1, n + 2)` (up to orientation reversal at each subdivision step). -/
noncomputable def example2PlanarMapAndTriangle (n : ℕ) :
    Σ M : PlanarMap (example2Graph (n + 3)),
      TriangleFace M (0 : Fin (n + 3)) ⟨n + 1, by omega⟩ ⟨n + 2, by omega⟩ ⊕
        TriangleFace M (0 : Fin (n + 3)) ⟨n + 2, by omega⟩ ⟨n + 1, by omega⟩ := by
  induction n with
  | zero =>
    have heq : example2Graph 3 = completeGraph (Fin 3) :=
      example2Graph_eq_completeGraph_of_le_three (by omega)
    let iso : completeGraph (Fin 3) ≃g example2Graph 3 :=
      { toEquiv := Equiv.refl (Fin 3), map_rel_iff' := by intro u v; rw [heq]; rfl }
    exact ⟨k3PlanarMap.1.ofIso iso, Sum.inl (k3PlanarMap.2.ofIso iso)⟩
  | succ n ih =>
    obtain ⟨M_prev, htri_prev⟩ := ih
    let e : Option (Fin (n + 3)) ≃ Fin (n + 4) := (finSuccEquivLast (n := n + 3)).symm
    let hstep : ∀ (G' : SimpleGraph (Option (Fin (n + 3)))),
        (∀ x y : Option (Fin (n + 3)), G'.Adj x y ↔
          match x, y with
          | some u, some v => (example2Graph (n + 3)).Adj u v
          | none, some v => v = 0 ∨ v = ⟨n + 1, by omega⟩ ∨ v = ⟨n + 2, by omega⟩
          | some u, none => u = 0 ∨ u = ⟨n + 1, by omega⟩ ∨ u = ⟨n + 2, by omega⟩
          | none, none => False) →
        G' ≃g example2Graph (n + 4) := fun G' hadj_iff ↦
      { toEquiv := e
        map_rel_iff' := by
          intro x y
          rw [hadj_iff]
          rcases x with _ | u <;> rcases y with _ | v
          · simp [e]
          · rw [example2Graph_adj]
            simp only [e, finSuccEquivLast_symm_none, finSuccEquivLast_symm_some, Fin.val_last,
              Fin.val_castSucc]
            constructor
            · rintro ⟨_, h⟩
              have hv := v.isLt
              rcases h with h | h | ⟨h1, h2⟩
              · omega
              · exact Or.inl (Fin.ext h)
              · rcases (by omega : v.val = n + 1 ∨ v.val = n + 2) with h' | h'
                · exact Or.inr (Or.inl (Fin.ext h'))
                · exact Or.inr (Or.inr (Fin.ext h'))
            · rintro (rfl | rfl | rfl) <;>
                refine ⟨Fin.ext_iff.ne.mpr (by dsimp; omega), ?_⟩
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)
              · exact Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)
          · rw [example2Graph_adj]
            simp only [e, finSuccEquivLast_symm_none, finSuccEquivLast_symm_some, Fin.val_last,
              Fin.val_castSucc]
            constructor
            · rintro ⟨_, h⟩
              have hu := u.isLt
              rcases h with h | h | ⟨h1, h2⟩
              · exact Or.inl (Fin.ext h)
              · omega
              · rcases (by omega : u.val = n + 1 ∨ u.val = n + 2) with h' | h'
                · exact Or.inr (Or.inl (Fin.ext h'))
                · exact Or.inr (Or.inr (Fin.ext h'))
            · rintro (rfl | rfl | rfl) <;>
                refine ⟨Fin.ext_iff.ne.mpr (by dsimp; omega), ?_⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)
              · exact Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)
          · simp only [e, finSuccEquivLast_symm_some, example2Graph_adj, Fin.val_castSucc, ne_eq,
              Fin.castSucc_inj] }
    rcases htri_prev with T_prev | T_prev
    · obtain ⟨G', M', hadj_iff, hfaces⟩ := T_prev.subdivide
      have hadj_iff' : ∀ x y : Option (Fin (n + 3)), G'.Adj x y ↔
          match x, y with
          | some u, some v => (example2Graph (n + 3)).Adj u v
          | none, some v => v = 0 ∨ v = ⟨n + 1, by omega⟩ ∨ v = ⟨n + 2, by omega⟩
          | some u, none => u = 0 ∨ u = ⟨n + 1, by omega⟩ ∨ u = ⟨n + 2, by omega⟩
          | none, none => False := by
        intro x y; rw [hadj_iff]
        rcases x with _ | u <;> rcases y with _ | v <;> exact Iff.rfl
      let iso := hstep G' hadj_iff'
      have htri' : TriangleFace (M'.ofIso iso) (iso (some (0 : Fin (n + 3)))) (iso none)
          (iso (some ⟨n + 2, by omega⟩)) := hfaces.2.1.some.rotate.ofIso iso
      have h0 : iso (some (0 : Fin (n + 3))) = 0 := Fin.ext (by simp [iso, hstep, e])
      have h1 : iso none = ⟨n + 3, by omega⟩ := Fin.ext (by simp [iso, hstep, e])
      have h2 : iso (some ⟨n + 2, by omega⟩) = ⟨n + 2, by omega⟩ :=
        Fin.ext (by simp [iso, hstep, e])
      rw [h0, h1, h2] at htri'
      exact ⟨M'.ofIso iso, Sum.inr htri'⟩
    · obtain ⟨G', M', hadj_iff, hfaces⟩ := T_prev.subdivide
      have hadj_iff' : ∀ x y : Option (Fin (n + 3)), G'.Adj x y ↔
          match x, y with
          | some u, some v => (example2Graph (n + 3)).Adj u v
          | none, some v => v = 0 ∨ v = ⟨n + 1, by omega⟩ ∨ v = ⟨n + 2, by omega⟩
          | some u, none => u = 0 ∨ u = ⟨n + 1, by omega⟩ ∨ u = ⟨n + 2, by omega⟩
          | none, none => False := by
        intro x y; rw [hadj_iff]
        rcases x with _ | u <;> rcases y with _ | v
        · exact Iff.rfl
        · exact ⟨by rintro (h | h | h) <;> [exact Or.inl h; exact Or.inr (Or.inr h);
              exact Or.inr (Or.inl h)],
            by rintro (h | h | h) <;> [exact Or.inl h; exact Or.inr (Or.inr h);
              exact Or.inr (Or.inl h)]⟩
        · exact ⟨by rintro (h | h | h) <;> [exact Or.inl h; exact Or.inr (Or.inr h);
              exact Or.inr (Or.inl h)],
            by rintro (h | h | h) <;> [exact Or.inl h; exact Or.inr (Or.inr h);
              exact Or.inr (Or.inl h)]⟩
        · exact Iff.rfl
      let iso := hstep G' hadj_iff'
      have htri' : TriangleFace (M'.ofIso iso) (iso (some (0 : Fin (n + 3))))
          (iso (some ⟨n + 2, by omega⟩)) (iso none) := hfaces.2.2.some.ofIso iso
      have h0 : iso (some (0 : Fin (n + 3))) = 0 := Fin.ext (by simp [iso, hstep, e])
      have h1 : iso (some ⟨n + 2, by omega⟩) = ⟨n + 2, by omega⟩ :=
        Fin.ext (by simp [iso, hstep, e])
      have h2 : iso none = ⟨n + 3, by omega⟩ := Fin.ext (by simp [iso, hstep, e])
      rw [h0, h1, h2] at htri'
      exact ⟨M'.ofIso iso, Sum.inl htri'⟩

private lemma example2Graph_preconnected (n : ℕ) : (example2Graph (n + 3)).Preconnected := by
  intro u v
  have h0 : ∀ w : Fin (n + 3), (example2Graph (n + 3)).Reachable 0 w := fun w ↦ by
    by_cases hw : w = 0
    · subst hw; exact .refl _
    · exact Adj.reachable (by rw [example2Graph_adj]; exact ⟨Ne.symm hw, Or.inl rfl⟩)
  exact (h0 u).symm.trans (h0 v)

/-- Every Example 2 BD-RIS graph `example2Graph N` is topologically planar for all
$N \in \mathbb{N}$. -/
theorem isTopologicallyPlanar_example2Graph (N : ℕ) : (example2Graph N).IsTopologicallyPlanar := by
  by_cases hN : N ≤ 3
  · exact isTopologicallyPlanar_of_card_le_four _ (by simpa using by omega)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 3 := ⟨N - 3, by omega⟩
    exact (example2PlanarMapAndTriangle n).1.isTopologicallyPlanar (example2Graph_preconnected n)

/-- Exact edge count of `example2Graph (n + 3)`: $3(n + 3) - 6 = 3n + 3$. -/
theorem ncard_edgeSet_example2Graph (n : ℕ) :
    (example2Graph (n + 3)).edgeSet.ncard = 3 * (n + 3) - 6 := by
  have hfin : (example2Graph (n + 3)).edgeFinset.card = 3 * n + 3 := by
    induction n with
    | zero =>
      rw [card_edgeFinset_eq_of_eq (example2Graph_eq_completeGraph_of_le_three (by omega))]
      decide
    | succ n ih =>
      have hsub : ∀ u v : Fin (n + 3),
          (example2Graph (n + 4)).Adj u.castSucc v.castSucc ↔ (example2Graph (n + 3)).Adj u v := by
        intro u v; simp only [example2Graph_adj, Fin.val_castSucc, ne_eq, Fin.ext_iff]
      have hdeg : ((example2Graph (n + 4)).neighborFinset (Fin.last (n + 3))).card = 3 := by
        have heq : (example2Graph (n + 4)).neighborFinset (Fin.last (n + 3)) =
            {0, ⟨n + 1, by omega⟩, ⟨n + 2, by omega⟩} := by
          ext w
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro h
            rw [mem_neighborFinset, example2Graph_adj] at h
            have hne := Fin.val_ne_of_ne h.1
            have hlast : (Fin.last (n + 3)).val = n + 3 := Fin.val_last _
            rw [hlast] at hne
            have hw := w.isLt
            rcases h.2 with h0 | h0 | ⟨h1, h2⟩
            · rw [hlast] at h0; omega
            · exact Or.inl (Fin.ext h0)
            · rw [hlast] at h1 h2
              rcases (by omega : w.val = n + 1 ∨ w.val = n + 2) with hv | hv
              · exact Or.inr (Or.inl (Fin.ext hv))
              · exact Or.inr (Or.inr (Fin.ext hv))
          · rintro (rfl | rfl | rfl) <;>
              simp [mem_neighborFinset, example2Graph_adj, Fin.ext_iff, Fin.val_last]
        rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Fin.ext_iff]
        · simp [Fin.ext_iff]
      have hcard := card_edgeFinset_sub_one_of_deg_three (example2Graph (n + 4))
        (example2Graph (n + 3)) hsub hdeg
      rw [show n + 1 + 3 = n + 4 from rfl]; omega
  rw [← coe_edgeFinset, Set.ncard_coe_finset]; omega

/-- **Example 2 is Maximal-Planar-Connected**:
`example2Graph` is maximal planar for every $N \ge 3$ and equals `completeGraph (Fin N)` for
$N < 3$. -/
theorem isMaximalPlanarConnectedFamily_example2 : IsMaximalPlanarConnectedFamily example2Graph := by
  rw [isMaximalPlanarConnectedFamily_iff_isPlanar_and_ncard]
  refine ⟨isTopologicallyPlanar_example2Graph, fun N hN ↦ ?_, fun N hN ↦
    example2Graph_eq_completeGraph_of_le_three (by omega)⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 3 := ⟨N - 3, by omega⟩
  exact ncard_edgeSet_example2Graph n

/-- **Example 3 Inductive Planar Map Construction**: for every $n : \mathbb{N}$,
`example3Graph (n + 3)` admits a combinatorial planar map with outer triangular face
`(0, 1, n + 2)`. -/
noncomputable def example3PlanarMapAndTriangle (n : ℕ) :
    Σ M : PlanarMap (example3Graph (n + 3)),
      TriangleFace M (0 : Fin (n + 3)) ⟨1, by omega⟩ ⟨n + 2, by omega⟩ := by
  induction n with
  | zero =>
    have heq : example3Graph 3 = completeGraph (Fin 3) :=
      example3Graph_eq_completeGraph_of_le_three (by omega)
    let iso : completeGraph (Fin 3) ≃g example3Graph 3 :=
      { toEquiv := Equiv.refl (Fin 3), map_rel_iff' := by intro u v; rw [heq]; rfl }
    exact ⟨k3PlanarMap.1.ofIso iso, k3PlanarMap.2.ofIso iso⟩
  | succ n ih =>
    obtain ⟨M_prev, T_prev⟩ := ih
    obtain ⟨G', M', hadj_iff, hfaces⟩ := T_prev.subdivide
    let e : Option (Fin (n + 3)) ≃ Fin (n + 4) := (finSuccEquivLast (n := n + 3)).symm
    let iso : G' ≃g example3Graph (n + 4) :=
      { toEquiv := e
        map_rel_iff' := by
          intro x y
          rw [hadj_iff]
          rcases x with _ | u <;> rcases y with _ | v
          · simp [e]
          · rw [example3Graph_adj]
            simp only [e, finSuccEquivLast_symm_none, finSuccEquivLast_symm_some, Fin.val_last,
              Fin.val_castSucc]
            constructor
            · rintro ⟨_, h⟩
              have hv := v.isLt
              rcases h with h | h | ⟨h1, h2⟩
              · omega
              · rcases (by omega : v.val = 0 ∨ v.val = 1) with h' | h'
                · exact Or.inl (Fin.ext h')
                · exact Or.inr (Or.inl (Fin.ext h'))
              · exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))
            · rintro (rfl | rfl | rfl) <;>
                refine ⟨Fin.ext_iff.ne.mpr (by simp), ?_⟩
              · exact Or.inr (Or.inl (by simp))
              · exact Or.inr (Or.inl (by simp))
              · exact Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)
          · rw [example3Graph_adj]
            simp only [e, finSuccEquivLast_symm_none, finSuccEquivLast_symm_some, Fin.val_last,
              Fin.val_castSucc]
            constructor
            · rintro ⟨_, h⟩
              have hu := u.isLt
              rcases h with h | h | ⟨h1, h2⟩
              · rcases (by omega : u.val = 0 ∨ u.val = 1) with h' | h'
                · exact Or.inl (Fin.ext h')
                · exact Or.inr (Or.inl (Fin.ext h'))
              · omega
              · exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))
            · rintro (rfl | rfl | rfl) <;>
                refine ⟨Fin.ext_iff.ne.mpr (by simp), ?_⟩
              · exact Or.inl (by simp)
              · exact Or.inl (by simp)
              · exact Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)
          · simp only [e, finSuccEquivLast_symm_some, example3Graph_adj, Fin.val_castSucc, ne_eq,
              Fin.castSucc_inj] }
    have htri' := hfaces.2.2.some.ofIso iso
    have h0 : iso (some (0 : Fin (n + 3))) = 0 := Fin.ext (by simp [iso, e])
    have h1 : iso (some ⟨1, by omega⟩) = ⟨1, by omega⟩ := Fin.ext (by simp [iso, e])
    have h2 : iso none = ⟨n + 3, by omega⟩ := Fin.ext (by simp [iso, e])
    rw [h0, h1, h2] at htri'
    exact ⟨M'.ofIso iso, htri'⟩

private lemma example3Graph_preconnected (n : ℕ) : (example3Graph (n + 3)).Preconnected := by
  intro u v
  have h0 : ∀ w : Fin (n + 3), (example3Graph (n + 3)).Reachable 0 w := fun w ↦ by
    by_cases hw : w = 0
    · subst hw; exact .refl _
    · exact Adj.reachable (by rw [example3Graph_adj]; exact ⟨Ne.symm hw, Or.inl (by simp)⟩)
  exact (h0 u).symm.trans (h0 v)

/-- Every Example 3 BD-RIS graph `example3Graph N` is topologically planar for all
$N \in \mathbb{N}$. -/
theorem isTopologicallyPlanar_example3Graph (N : ℕ) : (example3Graph N).IsTopologicallyPlanar := by
  by_cases hN : N ≤ 3
  · exact isTopologicallyPlanar_of_card_le_four _ (by simpa using by omega)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 3 := ⟨N - 3, by omega⟩
    exact (example3PlanarMapAndTriangle n).1.isTopologicallyPlanar (example3Graph_preconnected n)

/-- Exact edge count of `example3Graph (n + 3)`: $3(n + 3) - 6 = 3n + 3$. -/
theorem ncard_edgeSet_example3Graph (n : ℕ) :
    (example3Graph (n + 3)).edgeSet.ncard = 3 * (n + 3) - 6 := by
  have hfin : (example3Graph (n + 3)).edgeFinset.card = 3 * n + 3 := by
    induction n with
    | zero =>
      rw [card_edgeFinset_eq_of_eq (example3Graph_eq_completeGraph_of_le_three (by omega))]
      decide
    | succ n ih =>
      have hsub : ∀ u v : Fin (n + 3),
          (example3Graph (n + 4)).Adj u.castSucc v.castSucc ↔ (example3Graph (n + 3)).Adj u v := by
        intro u v; simp only [example3Graph_adj, Fin.val_castSucc, ne_eq, Fin.ext_iff]
      have hdeg : ((example3Graph (n + 4)).neighborFinset (Fin.last (n + 3))).card = 3 := by
        have heq : (example3Graph (n + 4)).neighborFinset (Fin.last (n + 3)) =
            {0, ⟨1, by omega⟩, ⟨n + 2, by omega⟩} := by
          ext w
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro h
            rw [mem_neighborFinset, example3Graph_adj] at h
            have hne := Fin.val_ne_of_ne h.1
            have hlast : (Fin.last (n + 3)).val = n + 3 := Fin.val_last _
            rw [hlast] at hne
            have hw := w.isLt
            rcases h.2 with h0 | h0 | ⟨h1, h2⟩
            · rw [hlast] at h0; omega
            · rcases (by omega : w.val = 0 ∨ w.val = 1) with hv | hv
              · exact Or.inl (Fin.ext hv)
              · exact Or.inr (Or.inl (Fin.ext hv))
            · rw [hlast] at h1 h2
              exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))
          · rintro (rfl | rfl | rfl)
            · simp [mem_neighborFinset, example3Graph_adj, Fin.ext_iff, Fin.val_last]
            · simp [mem_neighborFinset, example3Graph_adj, Fin.ext_iff, Fin.val_last]
            · rw [mem_neighborFinset, example3Graph_adj]
              have hlast : (Fin.last (n + 3)).val = n + 3 := Fin.val_last _
              have hmk : (⟨n + 2, by omega⟩ : Fin (n + 4)).val = n + 2 := rfl
              rw [hlast, hmk]
              exact ⟨Fin.ext_iff.ne.mpr (by omega), Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
        rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Fin.ext_iff]
        · simp [Fin.ext_iff]
      have hcard := card_edgeFinset_sub_one_of_deg_three (example3Graph (n + 4))
        (example3Graph (n + 3)) hsub hdeg
      rw [show n + 1 + 3 = n + 4 from rfl]; omega
  rw [← coe_edgeFinset, Set.ncard_coe_finset]; omega

/-- **Example 3 is Maximal-Planar-Connected**:
`example3Graph` is maximal planar for every $N \ge 3$ and equals `completeGraph (Fin N)` for
$N < 3$. -/
theorem isMaximalPlanarConnectedFamily_example3 : IsMaximalPlanarConnectedFamily example3Graph := by
  rw [isMaximalPlanarConnectedFamily_iff_isPlanar_and_ncard]
  refine ⟨isTopologicallyPlanar_example3Graph, fun N hN ↦ ?_, fun N hN ↦
    example3Graph_eq_completeGraph_of_le_three (by omega)⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 3 := ⟨N - 3, by omega⟩
  exact ncard_edgeSet_example3Graph n

/-- Every `example1Graph`, `example2Graph`, and `example3Graph` on $N = 8$ elements (matching Figs.
2, 4, and 5) is topologically planar with $18$ interconnections and $26$ tunable admittances. -/
theorem examples_fin8_circuitComplexity :
    (example1Graph 8).IsTopologicallyPlanar ∧ circuitComplexity (example1Graph 8) = 26 ∧
    (example2Graph 8).IsTopologicallyPlanar ∧ circuitComplexity (example2Graph 8) = 26 ∧
    (example3Graph 8).IsTopologicallyPlanar ∧ circuitComplexity (example3Graph 8) = 26 :=
  ⟨isMaximalPlanarConnectedFamily_example1.isPlanarConnectedFamily 8,
    isMaximalPlanarConnectedFamily_example1.circuitComplexity_eq (by omega),
    isMaximalPlanarConnectedFamily_example2.isPlanarConnectedFamily 8,
    isMaximalPlanarConnectedFamily_example2.circuitComplexity_eq (by omega),
    isMaximalPlanarConnectedFamily_example3.isPlanarConnectedFamily 8,
    isMaximalPlanarConnectedFamily_example3.circuitComplexity_eq (by omega)⟩

end ExamplesOneTwoThree

end Papers.arxiv_2601_03831
