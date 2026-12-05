module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Swaroop Hegde, Andrew Lott, Giorgis Petridis,
and Nagendar Reddy Ponagandla, "Refined upper bounds on Schur-like numbers", arXiv:2608.03661v1
(math.CO, math.NT; submitted 2026-08-04, updated 2026-08-05), https://arxiv.org/abs/2608.03661.
Original paper copyright (c) 2026 the authors, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_03661.Defs
public import Papers.arxiv_2608_03661.ProductBounds

/-!
# Refined Upper Bounds on Schur-Like Numbers

This module formalizes the signed-walk independence and branching lemmas, the induced-subgraph
vertex-weight upper bound (together with its strict refinement on subgraphs of order at least `2`),
and the main product, factorial, and asymptotic upper bounds on Schur-like numbers from Swaroop
Hegde, Andrew Lott, Giorgis Petridis, and Nagendar Reddy Ponagandla, *Refined upper bounds on
Schur-like numbers*, `arXiv:2608.03661v1` (all declarations in
`namespace Papers.arxiv_2608_03661`).

## Main declarations

- **Signed-walk independence and branching**:
  - `Papers.arxiv_2608_03661.isIndepSet_walkEndpointSet`,
    `Papers.arxiv_2608_03661.disjoint_walkEndpointSet_colorNeighborhood`: color-`c` independence of
    walk endpoint sets $Z_{i,j}$ (`i ≤ m`) and disjointness from $N_c^H(Z_{i,j})$ in the absence
    of monochromatic Schur-like solutions.
  - `Papers.arxiv_2608_03661.colorNeighborhood_walkEndpointSet_subset`,
    `Papers.arxiv_2608_03661.colorNeighborhood_singleton_eq_walkEndpointSet_one`,
    `Papers.arxiv_2608_03661.setWeight_colorNeighborhood_walkEndpointSet_le`: inclusion
    $N_c^H(Z_{i,j}) \subseteq Z_{i+1,j} \cup Z_{i+1,j+1}$, single-step decomposition
    $N_c^H(\{v\}) = Z_{1,0} \cup Z_{1,1}$, and subset-weight branching inequality.
- **Induced-subgraph total weight bounds**:
  - `Papers.arxiv_2608_03661.setWeight_verts_le_one`: for every induced subgraph $H$ of the
    difference-colored complete graph on $\{1, \ldots, N + 1\}$ with $1 \le m$ and no
    monochromatic Schur-like solution, $w_H(V(H)) \le 1$.
  - `Papers.arxiv_2608_03661.setWeight_verts_lt_one`: strict inequality $w_H(V(H)) < 1$ whenever
    $|V(H)| \ge 2$.
- **Main upper bounds and asymptotics for Schur-like numbers**:
  - `Papers.arxiv_2608_03661.hasMonoSchurLikeSol_of_schurLikeProd_le`,
    `Papers.arxiv_2608_03661.hasMonoSchurLikeSolOn_of_schurLikeProd_le`,
    `Papers.arxiv_2608_03661.hasMonoSchurLikeSol_of_three_pow_mul_factorial_le`,
    `Papers.arxiv_2608_03661.hasMonoSchurLikeSolOn_of_three_pow_mul_factorial_le`,
    `Papers.arxiv_2608_03661.isSchurLikeRamsey_of_schurLikeProd_le`: monochromatic Schur-like
    solutions and Ramsey thresholds whenever $\prod_{k=1}^r (1 + 2 k^{1/m}) \le N$ or
    $3^r (r!)^{1/m} \le N$.
  - `Papers.arxiv_2608_03661.schurLikeNumber_lt_schurLikeProd`,
    `Papers.arxiv_2608_03661.schurLikeNumber_le_schurLikeProd`,
    `Papers.arxiv_2608_03661.schurLikeNumber_lt_three_pow_mul_factorial`,
    `Papers.arxiv_2608_03661.schurLikeNumber_le_three_pow_mul_factorial`: upper bounds
    $S_m(r) < \prod_{k=1}^r (1 + 2 k^{1/m}) \le 3^r (r!)^{1/m}$ (for $1 \le r$) and weak versions
    for all $r : \mathbb{N}$.
  - `Papers.arxiv_2608_03661.schurLikeNumber_lt_two_rpow_add_mul_factorial`,
    `Papers.arxiv_2608_03661.schurLikeNumber_le_two_rpow_add_mul_factorial`,
    `Papers.arxiv_2608_03661.exists_isLittleO_schurLikeNumber_fixed`: fixed-$m$ asymptotic bound
    $S_m(r) \le 2^{r + o(r)} (r!)^{1/m}$.
  - `Papers.arxiv_2608_03661.eventually_schurLikeNumber_lt_three_rpow_add`,
    `Papers.arxiv_2608_03661.exists_isLittleO_schurLikeNumber_log`: logarithmic-regime asymptotic
    bound $S_{m(r)}(r) \le 3^{r + o(r)}$ when $m(r) / \log r \to \infty$.

## Source correspondence

Corresponds to `Schurlike-arxiv-v1.tex` (`arXiv:2608.03661v1`):
- Abstract: `hasMonoSchurLikeSol_of_three_pow_mul_factorial_le`,
  `hasMonoSchurLikeSolOn_of_three_pow_mul_factorial_le`.
- Section 1, `\label{thm:schurlike}`: `hasMonoSchurLikeSol_of_schurLikeProd_le`,
  `hasMonoSchurLikeSolOn_of_schurLikeProd_le`, `isSchurLikeRamsey_of_schurLikeProd_le`.
- Section 1, `\label{eq:Smr}` and asymptotic corollaries:
  `schurLikeNumber_lt_schurLikeProd`, `schurLikeNumber_le_schurLikeProd`,
  `schurLikeNumber_lt_three_pow_mul_factorial`, `schurLikeNumber_le_three_pow_mul_factorial`,
  `schurLikeNumber_lt_two_rpow_add_mul_factorial`,
  `schurLikeNumber_le_two_rpow_add_mul_factorial`, `exists_isLittleO_schurLikeNumber_fixed`,
  `eventually_schurLikeNumber_lt_three_rpow_add`, `exists_isLittleO_schurLikeNumber_log`.
- Section 2, `\label{lem:independence}`: `isIndepSet_walkEndpointSet`,
  `disjoint_walkEndpointSet_colorNeighborhood`.
- Section 2, `\label{lem:branching}` and `\label{eq:branching}`:
  `colorNeighborhood_walkEndpointSet_subset`, `colorNeighborhood_singleton_eq_walkEndpointSet_one`,
  `setWeight_colorNeighborhood_walkEndpointSet_le`.
- Section 2, `\label{prop:weight_le1}`: `setWeight_verts_le_one`, `setWeight_verts_lt_one`.
-/

@[expose] public section

namespace Papers.arxiv_2608_03661

section WalkAndWeightBounds

open SimpleGraph

section WalkIndependenceAndBranching

private lemma hasMonoSchurLikeSol_of_walkEndpointSet_adj_lt {κ : Type*} {m N i j : ℕ}
    {φ : ℕ → κ} {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {v u w : Finset.Icc 1 (N + 1)} {c : κ}
    (him : i ≤ m)
    (hu : u ∈ walkEndpointSet φ H v c i j) (hw : w ∈ walkEndpointSet φ H v c i j)
    (hadj : (colorSubgraph φ H c).Adj u w) (hlt : u.1 < w.1) :
    HasMonoSchurLikeSol m N φ := by
  have hj : j ≤ i := le_of_mem_walkEndpointSet hu
  have hij : (i - j) + j = i := Nat.sub_add_cancel hj
  have ha₀ : w.1 - u.1 ∈ schurColorClass N φ c :=
    sub_mem_schurColorClass_of_colorSubgraph_adj_of_lt hadj hlt
  obtain ⟨a, b, ha, hb, hsum_u⟩ := exists_sum_eq_of_mem_walkEndpointSet hu
  obtain ⟨a', b', ha', hb', hsum_w⟩ := exists_sum_eq_of_mem_walkEndpointSet hw
  have hrel : (w.1 - u.1) + (∑ k, a k + ∑ k, b' k) = ∑ k, a' k + ∑ k, b k := by
    omega
  let e : Fin ((i - j) + j) ≃ Fin i := (Fin.castOrderIso hij).toEquiv
  let x : Fin (i + 1) → ℕ := Fin.cons (w.1 - u.1) (fun k ↦ Fin.append a b' (e.symm k))
  let y : Fin i → ℕ := fun k ↦ Fin.append a' b (e.symm k)
  have hx_mem : ∀ k, x k ∈ schurColorClass N φ c := by
    refine Fin.cases ha₀ fun k ↦ ?_
    change Fin.append a b' (e.symm k) ∈ schurColorClass N φ c
    exact Fin.addCases (motive := fun z ↦ Fin.append a b' z ∈ schurColorClass N φ c)
      (fun t ↦ by rw [Fin.append_left]; exact ha t)
      (fun t ↦ by rw [Fin.append_right]; exact hb' t) (e.symm k)
  have hy_mem : ∀ k, y k ∈ schurColorClass N φ c := fun k ↦
    Fin.addCases (motive := fun z ↦ Fin.append a' b z ∈ schurColorClass N φ c)
      (fun t ↦ by rw [Fin.append_left]; exact ha' t)
      (fun t ↦ by rw [Fin.append_right]; exact hb t) (e.symm k)
  have hsum_x : ∑ k, x k = (w.1 - u.1) + (∑ k, a k + ∑ k, b' k) := by
    rw [Fin.sum_univ_succ]
    simp only [x, Fin.cons_zero, Fin.cons_succ]
    rw [Equiv.sum_comp e.symm (Fin.append a b'), Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  have hsum_y : ∑ k, y k = ∑ k, a' k + ∑ k, b k := by
    dsimp only [y]
    rw [Equiv.sum_comp e.symm (Fin.append a' b), Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  have hsol_i : HasMonoSchurLikeSol i N φ := by
    rw [hasMonoSchurLikeSol_iff]
    refine ⟨c, x, y, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
    · obtain ⟨h1, hc⟩ := mem_schurColorClass_iff.mp (hx_mem k)
      exact ⟨Finset.mem_Icc.mpr h1, hc⟩
    · obtain ⟨h1, hc⟩ := mem_schurColorClass_iff.mp (hy_mem k)
      exact ⟨Finset.mem_Icc.mpr h1, hc⟩
    · rw [hsum_x, hsum_y, hrel]
  exact hsol_i.of_le_left him

/-- When `φ` admits no monochromatic solution in `{1, ..., N}` to
`x_1 + ⋯ + x_{m + 1} = y_1 + ⋯ + y_m`, every walk endpoint set `walkEndpointSet φ H v c i j` with
`i ≤ m` is an independent set in `colorSubgraph φ H c`. -/
theorem isIndepSet_walkEndpointSet {κ : Type*} {m N i j : ℕ} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {v : Finset.Icc 1 (N + 1)} {c : κ}
    (hi : i ≤ m) (hno : ¬ HasMonoSchurLikeSol m N φ) :
    (colorSubgraph φ H c).IsIndepSet (walkEndpointSet φ H v c i j) := by
  intro u hu w hw hne hadj
  have hval_ne : u.1 ≠ w.1 := Subtype.coe_ne_coe.mpr hne
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · exact hno (hasMonoSchurLikeSol_of_walkEndpointSet_adj_lt hi hu hw hadj hlt)
  · exact hno (hasMonoSchurLikeSol_of_walkEndpointSet_adj_lt hi hw hu hadj.symm hgt)

/-- When `φ` admits no monochromatic solution in `{1, ..., N}` to
`x_1 + ⋯ + x_{m + 1} = y_1 + ⋯ + y_m`, every walk endpoint set `walkEndpointSet φ H v c i j` with
`i ≤ m` is disjoint from its color-`c` neighborhood in `H`. -/
theorem disjoint_walkEndpointSet_colorNeighborhood {κ : Type*} {m N i j : ℕ} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {v : Finset.Icc 1 (N + 1)} {c : κ}
    (hi : i ≤ m) (hno : ¬ HasMonoSchurLikeSol m N φ) :
    Disjoint (walkEndpointSet φ H v c i j)
      (colorNeighborhood φ H c (walkEndpointSet φ H v c i j)) :=
  disjoint_colorNeighborhood_iff_isIndepSet.mpr (isIndepSet_walkEndpointSet hi hno)

/-- Branching inclusion for color-`c` walk endpoint sets: the color-`c` neighborhood of
`walkEndpointSet φ H v c i j` in `H` is contained in the union of
`walkEndpointSet φ H v c (i + 1) j` and `walkEndpointSet φ H v c (i + 1) (j + 1)`. -/
theorem colorNeighborhood_walkEndpointSet_subset {κ : Type*} {N : ℕ} (φ : ℕ → κ)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (v : Finset.Icc 1 (N + 1)) (c : κ) (i j : ℕ) :
    colorNeighborhood φ H c (walkEndpointSet φ H v c i j) ⊆
      walkEndpointSet φ H v c (i + 1) j ∪ walkEndpointSet φ H v c (i + 1) (j + 1) := by
  rintro y ⟨z, hz, hadj⟩
  have hj : j ≤ i := le_of_mem_walkEndpointSet hz
  obtain ⟨_, hv, w, hlen, hpos, hneg⟩ := mem_walkEndpointSet_iff.mp hz
  have hy_verts : y ∈ H.verts := snd_mem_verts_of_colorSubgraph_adj hadj
  have hne : z.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hadj.ne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    refine mem_walkEndpointSet_iff.mpr ⟨hy_verts, hv, w.concat hadj, ?_, ?_, ?_⟩
    · rw [Walk.length_concat, hlen]
    · simp only [posStepCount_concat, hpos, hlt, ↓reduceIte]
      omega
    · have hnot : ¬ y.1 < z.1 := by omega
      simp only [negStepCount_concat, hneg, hnot, ↓reduceIte, add_zero]
  · right
    refine mem_walkEndpointSet_iff.mpr ⟨hy_verts, hv, w.concat hadj, ?_, ?_, ?_⟩
    · rw [Walk.length_concat, hlen]
    · have hnot : ¬ z.1 < y.1 := by omega
      simp only [posStepCount_concat, hpos, hnot, ↓reduceIte]
      omega
    · simp only [negStepCount_concat, hneg, hgt, ↓reduceIte]

/-- For `v ∈ H.verts`, the color-`c` neighborhood of `{v}` in `H` decomposes into positive-step
and negative-step walks of length `1`:
`colorNeighborhood φ H c {v} = walkEndpointSet φ H v c 1 0 ∪ walkEndpointSet φ H v c 1 1`. -/
theorem colorNeighborhood_singleton_eq_walkEndpointSet_one {κ : Type*} {N : ℕ} (φ : ℕ → κ)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    {v : Finset.Icc 1 (N + 1)} (hv : v ∈ H.verts) (c : κ) :
    colorNeighborhood φ H c {v} =
      walkEndpointSet φ H v c 1 0 ∪ walkEndpointSet φ H v c 1 1 := by
  apply Set.Subset.antisymm
  · rw [← walkEndpointSet_zero_zero φ H hv c]
    exact colorNeighborhood_walkEndpointSet_subset φ H v c 0 0
  · rintro y (hy | hy) <;>
    · obtain ⟨_, _, w, hlen, -, -⟩ := mem_walkEndpointSet_iff.mp hy
      cases w with
      | nil => simp at hlen
      | @cons _ z _ hadj p =>
        simp only [Walk.length_cons, Nat.add_eq_right] at hlen
        have hp : z = y := Walk.eq_of_length_eq_zero hlen
        subst hp
        exact mem_colorNeighborhood_iff.mpr ⟨v, Set.mem_singleton v, hadj⟩

/-- Subset-weight branching bound: the weight of the color-`c` neighborhood of
`walkEndpointSet φ H v c i j` is at most the sum of the weights of
`walkEndpointSet φ H v c (i + 1) j` and `walkEndpointSet φ H v c (i + 1) (j + 1)`. -/
theorem setWeight_colorNeighborhood_walkEndpointSet_le (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (v : Finset.Icc 1 (N + 1)) (c : Fin r) (i j : ℕ) :
    setWeight m φ H (colorNeighborhood φ H c (walkEndpointSet φ H v c i j)) ≤
      setWeight m φ H (walkEndpointSet φ H v c (i + 1) j) +
        setWeight m φ H (walkEndpointSet φ H v c (i + 1) (j + 1)) :=
  (setWeight_mono m φ H (colorNeighborhood_walkEndpointSet_subset φ H v c i j)).trans
    (setWeight_union_le m φ H _ _)

end WalkIndependenceAndBranching

section TotalWeightBounds

private def topInducedSubgraph {N : ℕ} (S : Set (Finset.Icc 1 (N + 1))) :
    (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph where
  verts := S
  Adj u w := u ∈ S ∧ w ∈ S ∧ u ≠ w
  adj_sub h := h.2.2
  edge_vert h := h.1
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩

private lemma topInducedSubgraph_isInduced {N : ℕ} (S : Set (Finset.Icc 1 (N + 1))) :
    (topInducedSubgraph S).IsInduced := by
  intro _ hu _ hw hne
  exact ⟨hu, hw, hne⟩

private lemma topInducedSubgraph_le_of_isInduced {N : ℕ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {S : Set (Finset.Icc 1 (N + 1))} (hind : H.IsInduced) (hS : S ⊆ H.verts) :
    topInducedSubgraph S ≤ H :=
  ⟨hS, fun _ _ ⟨hu, hw, hne⟩ ↦ hind (hS hu) (hS hw) hne⟩

private lemma exists_min_subgraphColorDegree {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    (hne : H.verts.Nonempty) :
    ∃ v ∈ H.verts, ∀ u ∈ H.verts, subgraphColorDegree φ H v ≤ subgraphColorDegree φ H u := by
  classical
  let s : Finset (Finset.Icc 1 (N + 1)) := H.verts.toFinite.toFinset
  have hs : s.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hne
    exact ⟨v₀, (Set.Finite.mem_toFinset _).mpr hv₀⟩
  obtain ⟨v, hv_mem, hv_min⟩ := s.exists_min_image (subgraphColorDegree φ H) hs
  exact ⟨v, (Set.Finite.mem_toFinset _).mp hv_mem,
    fun u hu ↦ hv_min u ((Set.Finite.mem_toFinset _).mpr hu)⟩

private lemma exists_incidentColor_setWeight_ge (m : ℕ) {r N : ℕ} (φ : ℕ → Fin r)
    (H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph)
    {v : Finset.Icc 1 (N + 1)} (hind : H.IsInduced) (hv : v ∈ H.verts)
    (hd : 1 ≤ subgraphColorDegree φ H v) :
    ∃ c ∈ subgraphIncidentColors φ H v,
      (setWeight m φ H H.verts - vertexWeight m φ H v) / (subgraphColorDegree φ H v : ℝ) ≤
        setWeight m φ H (colorNeighborhood φ H c {v}) := by
  classical
  let I : Finset (Fin r) := (subgraphIncidentColors φ H v).toFinite.toFinset
  have hcard : I.card = subgraphColorDegree φ H v := by
    rw [subgraphColorDegree_def, ← Set.ncard_coe_finset I, Set.Finite.coe_toFinset]
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  have hsdiff_sub : H.verts \ {v} ⊆ ⋃ c ∈ I, colorNeighborhood φ H c {v} := by
    rintro u ⟨hu, huv⟩
    rw [Set.mem_singleton_iff] at huv
    let c : Fin r := φ (Int.natAbs ((v.1 : ℤ) - (u.1 : ℤ)))
    have hadj : (colorSubgraph φ H c).Adj v u :=
      colorSubgraph_adj_of_isInduced hind hv hu (Ne.symm huv) rfl
    have hcI : c ∈ I := (Set.Finite.mem_toFinset _).mpr ⟨u, hadj⟩
    exact Set.mem_biUnion hcI (mem_colorNeighborhood_iff.mpr ⟨v, Set.mem_singleton v, hadj⟩)
  have hw_sdiff :
      setWeight m φ H H.verts - vertexWeight m φ H v ≤
        ∑ c ∈ I, setWeight m φ H (colorNeighborhood φ H c {v}) := by
    have hv_sub : ({v} : Set (Finset.Icc 1 (N + 1))) ⊆ H.verts := Set.singleton_subset_iff.mpr hv
    calc setWeight m φ H H.verts - vertexWeight m φ H v
        = setWeight m φ H (H.verts \ {v}) := by
          rw [setWeight_sdiff m φ H hv_sub, setWeight_singleton]
      _ ≤ setWeight m φ H (⋃ c ∈ I, colorNeighborhood φ H c {v}) :=
          setWeight_mono m φ H hsdiff_sub
      _ ≤ ∑ c ∈ I, setWeight m φ H (colorNeighborhood φ H c {v}) :=
          setWeight_biUnion_le m φ H I _
  by_contra! hlt
  have hsum_lt :
      ∑ c ∈ I, setWeight m φ H (colorNeighborhood φ H c {v}) <
        ∑ _c ∈ I,
          (setWeight m φ H H.verts - vertexWeight m φ H v) / (subgraphColorDegree φ H v : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty hI_ne fun c hc ↦ ?_
    exact hlt c ((Set.Finite.mem_toFinset _).mp hc)
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum_lt
  have hd_pos : (0 : ℝ) < (subgraphColorDegree φ H v : ℝ) := Nat.cast_pos.mpr hd
  rw [mul_div_cancel₀ _ hd_pos.ne'] at hsum_lt
  linarith

private lemma case_one_step_weight_le (m : ℕ) {r N d i j : ℕ} {φ : ℕ → Fin r}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {v : Finset.Icc 1 (N + 1)} {c : Fin r}
    (hind : H.IsInduced)
    (hd_min : ∀ u ∈ H.verts, d ≤ subgraphColorDegree φ H u)
    (hi1 : 1 ≤ i) (him : i ≤ m)
    (hno : ¬ HasMonoSchurLikeSol m N φ)
    (hne : (walkEndpointSet φ H v c i j).Nonempty)
    (hcase1 :
      setWeight m φ H (colorNeighborhood φ H c (walkEndpointSet φ H v c i j)) ≤
        2 * (d : ℝ) ^ (1 / (m : ℝ)) * setWeight m φ H (walkEndpointSet φ H v c i j)) :
    let Z := walkEndpointSet φ H v c i j
    let N_Z := colorNeighborhood φ H c Z
    let H' := topInducedSubgraph (H.verts \ N_Z)
    H'.IsInduced ∧ H'.verts.ncard < H.verts.ncard ∧
      setWeight m φ H H.verts ≤ setWeight m φ H' H'.verts := by
  intro Z N_Z H'
  have hZ_verts : Z ⊆ H.verts := walkEndpointSet_subset_verts
  have hNZ_verts : N_Z ⊆ H.verts := colorNeighborhood_subset_verts
  have hdisj : Disjoint Z N_Z := disjoint_walkEndpointSet_colorNeighborhood him hno
  have hZ_sub_H' : Z ⊆ H'.verts := Set.subset_sdiff.mpr ⟨hZ_verts, hdisj⟩
  have hH'_le : H' ≤ H := topInducedSubgraph_le_of_isInduced hind Set.sdiff_subset
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨y₀, hy₀_verts, hy₀_adj⟩ := exists_adj_of_mem_walkEndpointSet hi1 hx₀
  have hy₀_NZ : y₀ ∈ N_Z := mem_colorNeighborhood_iff.mpr ⟨x₀, hx₀, hy₀_adj.symm⟩
  have hssub : H'.verts ⊂ H.verts :=
    ⟨Set.sdiff_subset, fun hsub ↦ (hsub hy₀_verts).2 hy₀_NZ⟩
  have hncard_lt : H'.verts.ncard < H.verts.ncard :=
    Set.ncard_lt_ncard hssub (Set.toFinite _)
  have hboost_Z :
      (1 + 2 * (d : ℝ) ^ (1 / (m : ℝ))) * setWeight m φ H Z ≤ setWeight m φ H' Z := by
    refine mul_setWeight_le_setWeight_of_forall fun u hu ↦ ?_
    obtain ⟨y, _, hyu⟩ := exists_adj_of_mem_walkEndpointSet hi1 hu
    have hc_inc : c ∈ subgraphIncidentColors φ H u := ⟨y, hyu.symm⟩
    have hno_adj : ∀ w, H'.Adj u w → ¬ (colorSubgraph φ H c).Adj u w := by
      intro w hadjH' hadj_c
      exact hadjH'.2.1.2 (mem_colorNeighborhood_iff.mpr ⟨u, hu, hadj_c⟩)
    exact mul_vertexWeight_le_of_subgraphColorDegree_add_one_le m
      (hd_min u (hZ_verts hu))
      (subgraphColorDegree_add_one_le_of_not_adj hH'_le hc_inc hno_adj)
  have hmono_rest :
      setWeight m φ H (H'.verts \ Z) ≤ setWeight m φ H' (H'.verts \ Z) :=
    setWeight_le_setWeight_of_forall fun u _ ↦ vertexWeight_anti_subgraph m hH'_le u
  have hw_H' :
      setWeight m φ H' H'.verts = setWeight m φ H' (H'.verts \ Z) + setWeight m φ H' Z := by
    have hsdiff := setWeight_sdiff m φ H' hZ_sub_H'
    linarith
  have hw_H_H' :
      setWeight m φ H H'.verts = setWeight m φ H H.verts - setWeight m φ H N_Z :=
    setWeight_sdiff m φ H hNZ_verts
  have hw_H_rest :
      setWeight m φ H (H'.verts \ Z) = setWeight m φ H H'.verts - setWeight m φ H Z :=
    setWeight_sdiff m φ H hZ_sub_H'
  refine ⟨topInducedSubgraph_isInduced _, hncard_lt, ?_⟩
  linarith

private lemma case_two_iterated_walkEndpointSet {m r N d : ℕ} {φ : ℕ → Fin r}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {v : Finset.Icc 1 (N + 1)} {c : Fin r}
    (hm : 1 ≤ m) (hv : v ∈ H.verts)
    (hc_lb :
      (setWeight m φ H H.verts - vertexWeight m φ H v) / (d : ℝ) ≤
        setWeight m φ H (colorNeighborhood φ H c {v}))
    (hpos_rem : 0 < setWeight m φ H H.verts - vertexWeight m φ H v)
    (hd : 1 ≤ d)
    (hcase2 : ∀ i ∈ Finset.Icc 1 m, ∀ j ≤ i,
      (walkEndpointSet φ H v c i j).Nonempty →
        2 * (d : ℝ) ^ (1 / (m : ℝ)) * setWeight m φ H (walkEndpointSet φ H v c i j) <
          setWeight m φ H (colorNeighborhood φ H c (walkEndpointSet φ H v c i j))) :
    ∃ j_m ≤ m, (walkEndpointSet φ H v c m j_m).Nonempty ∧
      (setWeight m φ H H.verts - vertexWeight m φ H v) / (2 * (d : ℝ) ^ (1 / (m : ℝ))) ≤
        setWeight m φ H (walkEndpointSet φ H v c m j_m) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hx_pos : 0 < (d : ℝ) ^ (1 / (m : ℝ)) := Real.rpow_pos_of_pos hd_pos _
  have hN1 :
      setWeight m φ H (colorNeighborhood φ H c {v}) ≤
        setWeight m φ H (walkEndpointSet φ H v c 1 0) +
          setWeight m φ H (walkEndpointSet φ H v c 1 1) := by
    rw [colorNeighborhood_singleton_eq_walkEndpointSet_one φ H hv c]
    exact setWeight_union_le m φ H _ _
  obtain ⟨j₁, hj₁_le, hj₁_wt⟩ :
      ∃ j₁ ≤ 1,
        (setWeight m φ H H.verts - vertexWeight m φ H v) / (2 * (d : ℝ)) ≤
          setWeight m φ H (walkEndpointSet φ H v c 1 j₁) := by
    have hdiv :
        (setWeight m φ H H.verts - vertexWeight m φ H v) / (2 * (d : ℝ)) =
          ((setWeight m φ H H.verts - vertexWeight m φ H v) / (d : ℝ)) / 2 := by ring
    by_cases hcmp :
        setWeight m φ H (walkEndpointSet φ H v c 1 0) ≤
          setWeight m φ H (walkEndpointSet φ H v c 1 1)
    · refine ⟨1, le_rfl, ?_⟩
      have hhalf :
          setWeight m φ H (colorNeighborhood φ H c {v}) / 2 ≤
            setWeight m φ H (walkEndpointSet φ H v c 1 1) := by linarith
      rw [hdiv]
      exact (div_le_div_of_nonneg_right hc_lb zero_le_two).trans hhalf
    · refine ⟨0, Nat.zero_le 1, ?_⟩
      have hhalf :
          setWeight m φ H (colorNeighborhood φ H c {v}) / 2 ≤
            setWeight m φ H (walkEndpointSet φ H v c 1 0) := by linarith
      rw [hdiv]
      exact (div_le_div_of_nonneg_right hc_lb zero_le_two).trans hhalf
  have hj₁_ne : (walkEndpointSet φ H v c 1 j₁).Nonempty := by
    rw [← setWeight_pos_iff m φ H]
    exact lt_of_lt_of_le (_root_.div_pos hpos_rem (by positivity)) hj₁_wt
  have hiter : ∀ k : ℕ, 1 + k ≤ m →
      ∃ j ≤ 1 + k, (walkEndpointSet φ H v c (1 + k) j).Nonempty ∧
        ((d : ℝ) ^ (1 / (m : ℝ))) ^ k * setWeight m φ H (walkEndpointSet φ H v c 1 j₁) ≤
          setWeight m φ H (walkEndpointSet φ H v c (1 + k) j) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨j₁, hj₁_le, hj₁_ne, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨j_k, hj_k_le, hj_k_ne, hj_k_wt⟩ := ih (by omega)
      have hi_mem : 1 + k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hgt := hcase2 (1 + k) hi_mem j_k hj_k_le hj_k_ne
      have hbr := setWeight_colorNeighborhood_walkEndpointSet_le m φ H v c (1 + k) j_k
      obtain ⟨j_next, hj_next_le, hj_next_gt⟩ :
          ∃ j_next ≤ 1 + (k + 1),
            (d : ℝ) ^ (1 / (m : ℝ)) * setWeight m φ H (walkEndpointSet φ H v c (1 + k) j_k) <
              setWeight m φ H (walkEndpointSet φ H v c (1 + (k + 1)) j_next) := by
        have heq_step : 1 + k + 1 = 1 + (k + 1) := by omega
        rw [heq_step] at hbr
        by_cases hcmp :
            setWeight m φ H (walkEndpointSet φ H v c (1 + (k + 1)) j_k) ≤
              setWeight m φ H (walkEndpointSet φ H v c (1 + (k + 1)) (j_k + 1))
        · exact ⟨j_k + 1, by omega, by linarith⟩
        · exact ⟨j_k, by omega, by linarith⟩
      have hj_next_ne : (walkEndpointSet φ H v c (1 + (k + 1)) j_next).Nonempty := by
        rw [← setWeight_pos_iff m φ H]
        have hw_pos : 0 < setWeight m φ H (walkEndpointSet φ H v c (1 + k) j_k) :=
          (setWeight_pos_iff m φ H).mpr hj_k_ne
        exact lt_trans (_root_.mul_pos hx_pos hw_pos) hj_next_gt
      refine ⟨j_next, hj_next_le, hj_next_ne, ?_⟩
      calc ((d : ℝ) ^ (1 / (m : ℝ))) ^ (k + 1) *
              setWeight m φ H (walkEndpointSet φ H v c 1 j₁)
          = (d : ℝ) ^ (1 / (m : ℝ)) *
              (((d : ℝ) ^ (1 / (m : ℝ))) ^ k *
                setWeight m φ H (walkEndpointSet φ H v c 1 j₁)) := by
            rw [pow_succ']
            ring
        _ ≤ (d : ℝ) ^ (1 / (m : ℝ)) *
              setWeight m φ H (walkEndpointSet φ H v c (1 + k) j_k) :=
            mul_le_mul_of_nonneg_left hj_k_wt hx_pos.le
        _ ≤ setWeight m φ H (walkEndpointSet φ H v c (1 + (k + 1)) j_next) := hj_next_gt.le
  obtain ⟨j_m, hj_m_le, hj_m_ne, hj_m_wt⟩ := hiter (m - 1) (by omega)
  have hm_eq : 1 + (m - 1) = m := by omega
  rw [hm_eq] at hj_m_le hj_m_ne hj_m_wt
  refine ⟨j_m, hj_m_le, hj_m_ne, ?_⟩
  calc (setWeight m φ H H.verts - vertexWeight m φ H v) / (2 * (d : ℝ) ^ (1 / (m : ℝ)))
      = (setWeight m φ H H.verts - vertexWeight m φ H v) *
          (1 / (2 * (d : ℝ) ^ (1 / (m : ℝ)))) := div_eq_mul_one_div _ _
    _ = (setWeight m φ H H.verts - vertexWeight m φ H v) *
          (((d : ℝ) ^ (1 / (m : ℝ))) ^ (m - 1) / (2 * (d : ℝ))) := by
        rw [← rpow_pow_sub_one_div_two_eq hm hd]
    _ = ((d : ℝ) ^ (1 / (m : ℝ))) ^ (m - 1) *
          ((setWeight m φ H H.verts - vertexWeight m φ H v) / (2 * (d : ℝ))) := by ring
    _ ≤ ((d : ℝ) ^ (1 / (m : ℝ))) ^ (m - 1) *
          setWeight m φ H (walkEndpointSet φ H v c 1 j₁) :=
        mul_le_mul_of_nonneg_left hj₁_wt (pow_nonneg hx_pos.le _)
    _ ≤ setWeight m φ H (walkEndpointSet φ H v c m j_m) := hj_m_wt

private lemma case_two_induce_endpoint_bounds (m : ℕ) {r N d j_m : ℕ} {φ : ℕ → Fin r}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {v : Finset.Icc 1 (N + 1)} {c : Fin r}
    (hm : 1 ≤ m) (hind : H.IsInduced)
    (hd_min : ∀ u ∈ H.verts, d ≤ subgraphColorDegree φ H u)
    (hno : ¬ HasMonoSchurLikeSol m N φ)
    (hne : (walkEndpointSet φ H v c m j_m).Nonempty) :
    let Z_m := walkEndpointSet φ H v c m j_m
    let H' := topInducedSubgraph Z_m
    H'.IsInduced ∧ H'.verts.ncard < H.verts.ncard ∧
      (1 + 2 * (d : ℝ) ^ (1 / (m : ℝ))) * setWeight m φ H Z_m ≤ setWeight m φ H' H'.verts := by
  intro Z_m H'
  have hZ_verts : Z_m ⊆ H.verts := walkEndpointSet_subset_verts
  have hH'_le : H' ≤ H := topInducedSubgraph_le_of_isInduced hind hZ_verts
  have hindep : (colorSubgraph φ H c).IsIndepSet Z_m := isIndepSet_walkEndpointSet le_rfl hno
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨y₀, hy₀_verts, hy₀_adj⟩ := exists_adj_of_mem_walkEndpointSet hm hx₀
  have hy₀_notMem : y₀ ∉ Z_m := fun hy₀_Z ↦ hindep hy₀_Z hx₀ hy₀_adj.ne hy₀_adj
  have hssub : H'.verts ⊂ H.verts := ⟨hZ_verts, fun hsub ↦ hy₀_notMem (hsub hy₀_verts)⟩
  have hncard_lt : H'.verts.ncard < H.verts.ncard := Set.ncard_lt_ncard hssub (Set.toFinite _)
  have hboost :
      (1 + 2 * (d : ℝ) ^ (1 / (m : ℝ))) * setWeight m φ H Z_m ≤ setWeight m φ H' H'.verts := by
    refine mul_setWeight_le_setWeight_of_forall fun u hu ↦ ?_
    obtain ⟨y, _, hyu⟩ := exists_adj_of_mem_walkEndpointSet hm hu
    have hc_inc : c ∈ subgraphIncidentColors φ H u := ⟨y, hyu.symm⟩
    have hno_adj : ∀ w, H'.Adj u w → ¬ (colorSubgraph φ H c).Adj u w := by
      intro w hadjH' hadj_c
      exact hindep hu hadjH'.2.1 hadjH'.2.2 hadj_c
    exact mul_vertexWeight_le_of_subgraphColorDegree_add_one_le m
      (hd_min u (hZ_verts hu))
      (subgraphColorDegree_add_one_le_of_not_adj hH'_le hc_inc hno_adj)
  exact ⟨topInducedSubgraph_isInduced _, hncard_lt, hboost⟩

/-- For `1 ≤ m` and any induced subgraph `H` of the difference-colored complete graph on
`Finset.Icc 1 (N + 1)`, if `φ` admits no monochromatic solution in `{1, ..., N}` to
`x_1 + ⋯ + x_{m + 1} = y_1 + ⋯ + y_m`, then the total vertex weight `setWeight m φ H H.verts` is
at most `1`. -/
theorem setWeight_verts_le_one {m r N : ℕ} {φ : ℕ → Fin r}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    (hm : 1 ≤ m) (hind : H.IsInduced) (hno : ¬ HasMonoSchurLikeSol m N φ) :
    setWeight m φ H H.verts ≤ 1 := by
  suffices ∀ n : ℕ, ∀ H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph,
      H.verts.ncard = n → H.IsInduced → setWeight m φ H H.verts ≤ 1 from
    this H.verts.ncard H rfl hind
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hcard hind
    rcases le_or_gt n 1 with hn1 | hn2
    · rcases (Set.ncard_le_one_iff_eq (Set.toFinite H.verts)).mp (hcard ▸ hn1) with
        hv_emp | ⟨v, hv_eq⟩
      · simp [hv_emp]
      · rw [hv_eq, setWeight_singleton]
        have hdeg0 : subgraphColorDegree φ H v = 0 :=
          subgraphColorDegree_eq_zero_of_subsingleton_verts (hv_eq ▸ Set.subsingleton_singleton) v
        simp [hdeg0]
    · have hcard2 : 1 < H.verts.ncard := hcard ▸ hn2
      have hne_verts : H.verts.Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨v, hv, hv_min⟩ := exists_min_subgraphColorDegree φ H hne_verts
      let d : ℕ := subgraphColorDegree φ H v
      obtain ⟨u₀, hu₀, huv₀⟩ := Set.exists_ne_of_one_lt_ncard hcard2 v
      have hd : 1 ≤ d := subgraphColorDegree_pos_of_isInduced hind hv hu₀ huv₀.symm
      obtain ⟨c, _, hc_lb⟩ := exists_incidentColor_setWeight_ge m φ H hind hv hd
      have hpos_rem : 0 < setWeight m φ H H.verts - vertexWeight m φ H v := by
        have hv_sub : ({v} : Set (Finset.Icc 1 (N + 1))) ⊆ H.verts :=
          Set.singleton_subset_iff.mpr hv
        have heq_sdiff : setWeight m φ H H.verts - vertexWeight m φ H v =
            setWeight m φ H (H.verts \ {v}) := by
          rw [setWeight_sdiff m φ H hv_sub, setWeight_singleton]
        rw [heq_sdiff, setWeight_pos_iff m φ H]
        exact ⟨u₀, hu₀, huv₀⟩
      by_cases hcase1 : ∃ i ∈ Finset.Icc 1 m, ∃ j ≤ i,
          (walkEndpointSet φ H v c i j).Nonempty ∧
          setWeight m φ H (colorNeighborhood φ H c (walkEndpointSet φ H v c i j)) ≤
            2 * (d : ℝ) ^ (1 / (m : ℝ)) * setWeight m φ H (walkEndpointSet φ H v c i j)
      · obtain ⟨i, hi_mem, j, _, hZ_ne, hZ_le⟩ := hcase1
        obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi_mem
        obtain ⟨hH'_ind, hH'_lt, hw_le⟩ :=
          case_one_step_weight_le m hind hv_min hi1 him hno hZ_ne hZ_le
        exact hw_le.trans (ih _ (hcard ▸ hH'_lt) _ rfl hH'_ind)
      · push Not at hcase1
        obtain ⟨j_m, _, hZm_ne, hZm_lb⟩ :=
          case_two_iterated_walkEndpointSet hm hv hc_lb hpos_rem hd hcase1
        obtain ⟨hH'_ind, hH'_lt, hboost⟩ :=
          case_two_induce_endpoint_bounds m hm hind hv_min hno hZm_ne
        have hwH'_ub :
            setWeight m φ (topInducedSubgraph (walkEndpointSet φ H v c m j_m))
              (topInducedSubgraph (walkEndpointSet φ H v c m j_m)).verts ≤ 1 :=
          ih _ (hcard ▸ hH'_lt) _ rfl hH'_ind
        have hwv : vertexWeight m φ H v ≤ 1 / (3 * (d : ℝ) ^ (1 / (m : ℝ))) := by
          rw [vertexWeight_def, prod_one_div_eq_inv_schurLikeProd]
          exact inv_schurLikeProd_le_one_div_three_rpow hd
        have hwH'_lb := case_two_weight_lower_bound hd hZm_lb hboost
        exact case_two_total_weight_le_one hd hpos_rem.le hwv hwH'_lb hwH'_ub

private lemma hasMonoSchurLikeSol_of_colorClique_three {κ : Type*} {m N : ℕ} {φ : ℕ → κ}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {c : κ} {x y z : Finset.Icc 1 (N + 1)}
    (hm : 1 ≤ m)
    (hxy : (colorSubgraph φ H c).Adj x y)
    (hyz : (colorSubgraph φ H c).Adj y z)
    (hxz : (colorSubgraph φ H c).Adj x z) :
    HasMonoSchurLikeSol m N φ := by
  have helper : ∀ p q s : Finset.Icc 1 (N + 1),
      p.1 < q.1 → q.1 < s.1 →
      (colorSubgraph φ H c).Adj p q →
      (colorSubgraph φ H c).Adj q s →
      (colorSubgraph φ H c).Adj p s →
      HasMonoSchurLikeSol m N φ := by
    intro p q s hpq hqs hadj_pq hadj_qs hadj_ps
    obtain ⟨hpq_icc, hpq_c⟩ := mem_schurColorClass_iff.mp
      (sub_mem_schurColorClass_of_colorSubgraph_adj_of_lt hadj_pq hpq)
    obtain ⟨hqs_icc, hqs_c⟩ := mem_schurColorClass_iff.mp
      (sub_mem_schurColorClass_of_colorSubgraph_adj_of_lt hadj_qs hqs)
    obtain ⟨hps_icc, hps_c⟩ := mem_schurColorClass_iff.mp
      (sub_mem_schurColorClass_of_colorSubgraph_adj_of_lt hadj_ps (lt_trans hpq hqs))
    exact HasMonoSchurLikeSol.of_add_eq
      (Finset.mem_Icc.mpr hpq_icc) (Finset.mem_Icc.mpr hqs_icc) (Finset.mem_Icc.mpr hps_icc)
      (by omega : (q.1 - p.1) + (s.1 - q.1) = s.1 - p.1)
      hpq_c hqs_c hps_c hm
  have hne_xy : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy.ne
  have hne_yz : y.1 ≠ z.1 := Subtype.coe_ne_coe.mpr hyz.ne
  have hne_xz : x.1 ≠ z.1 := Subtype.coe_ne_coe.mpr hxz.ne
  rcases lt_or_gt_of_ne hne_xy with hlt_xy | hgt_xy
  · rcases lt_or_gt_of_ne hne_yz with hlt_yz | hgt_yz
    · exact helper x y z hlt_xy hlt_yz hxy hyz hxz
    · rcases lt_or_gt_of_ne hne_xz with hlt_xz | hgt_xz
      · exact helper x z y hlt_xz hgt_yz hxz hyz.symm hxy
      · exact helper z x y hgt_xz hlt_xy hxz.symm hxy hyz.symm
  · rcases lt_or_gt_of_ne hne_yz with hlt_yz | hgt_yz
    · rcases lt_or_gt_of_ne hne_xz with hlt_xz | hgt_xz
      · exact helper y x z hgt_xy hlt_xz hxy.symm hxz hyz
      · exact helper y z x hlt_yz hgt_xz hyz hxz.symm hxy.symm
    · exact helper z y x hgt_yz hgt_xy hyz.symm hxy.symm hxz.symm

private lemma setWeight_verts_lt_one_of_colorDegree_eq_one {m r N : ℕ} {φ : ℕ → Fin r}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    {u : Finset.Icc 1 (N + 1)}
    (hm : 1 ≤ m) (hind : H.IsInduced) (hno : ¬ HasMonoSchurLikeSol m N φ)
    (hu : u ∈ H.verts) (hdeg1 : subgraphColorDegree φ H u = 1) :
    setWeight m φ H H.verts < 1 := by
  have hncard1 : (subgraphIncidentColors φ H u).ncard = 1 := by
    rwa [← subgraphColorDegree_def]
  obtain ⟨c, hc_eq⟩ := Set.ncard_eq_one.mp hncard1
  let S : Set (Finset.Icc 1 (N + 1)) := H.verts \ {u}
  let H' := topInducedSubgraph S
  have hH'_le : H' ≤ H := topInducedSubgraph_le_of_isInduced hind Set.sdiff_subset
  have hadj_u : ∀ z ∈ S, (colorSubgraph φ H c).Adj u z := by
    rintro z ⟨hz, hzu⟩
    rw [Set.mem_singleton_iff] at hzu
    let c' : Fin r := φ (Int.natAbs ((u.1 : ℤ) - (z.1 : ℤ)))
    have hadj' : (colorSubgraph φ H c').Adj u z :=
      colorSubgraph_adj_of_isInduced hind hu hz (Ne.symm hzu) rfl
    have hc'_mem : c' ∈ subgraphIncidentColors φ H u := ⟨z, hadj'⟩
    have hc'_eq : c' = c := Set.mem_singleton_iff.mp (hc_eq ▸ hc'_mem)
    rwa [hc'_eq] at hadj'
  have hindep_S : (colorSubgraph φ H c).IsIndepSet S := by
    intro z₁ hz₁ z₂ hz₂ _ hadj12
    exact hno (hasMonoSchurLikeSol_of_colorClique_three hm (hadj_u z₁ hz₁) hadj12 (hadj_u z₂ hz₂))
  have hboost_S : 3 * setWeight m φ H S ≤ setWeight m φ H' H'.verts := by
    have hfac : (1 + 2 * ((1 : ℕ) : ℝ) ^ (1 / (m : ℝ))) = 3 := by
      rw [Nat.cast_one, Real.one_rpow]
      norm_num
    rw [← hfac]
    refine mul_setWeight_le_setWeight_of_forall fun z hz ↦ ?_
    have hadj_zu : (colorSubgraph φ H c).Adj z u := (hadj_u z hz).symm
    have hc_inc_z : c ∈ subgraphIncidentColors φ H z := ⟨u, hadj_zu⟩
    have hd1_z : 1 ≤ subgraphColorDegree φ H z := by
      rw [subgraphColorDegree_def]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨c, hc_inc_z⟩
    have hno_adj : ∀ w, H'.Adj z w → ¬ (colorSubgraph φ H c).Adj z w :=
      fun w hadjH' hadj_c ↦ hindep_S hz hadjH'.2.1 hadjH'.2.2 hadj_c
    exact mul_vertexWeight_le_of_subgraphColorDegree_add_one_le m hd1_z
      (subgraphColorDegree_add_one_le_of_not_adj hH'_le hc_inc_z hno_adj)
  have hwH'_le : setWeight m φ H' H'.verts ≤ 1 :=
    setWeight_verts_le_one hm (topInducedSubgraph_isInduced S) hno
  have hw_u : vertexWeight m φ H u = 1 / 3 := by
    rw [vertexWeight_def, hdeg1, prod_one_div_eq_inv_schurLikeProd,
      schurLikeProd_one_right]
    norm_num
  have hu_sub : ({u} : Set (Finset.Icc 1 (N + 1))) ⊆ H.verts := Set.singleton_subset_iff.mpr hu
  have hw_split : setWeight m φ H H.verts = vertexWeight m φ H u + setWeight m φ H S := by
    have hsdiff := setWeight_sdiff m φ H hu_sub
    rw [setWeight_singleton] at hsdiff
    dsimp only [S]
    linarith
  linarith

/-- Strict total vertex-weight upper bound: for `1 ≤ m` and any induced subgraph `H` of the
difference-colored complete graph on `Finset.Icc 1 (N + 1)` with `2 ≤ H.verts.ncard`, if `φ`
admits no monochromatic solution in `{1, ..., N}` to `x_1 + ⋯ + x_{m + 1} = y_1 + ⋯ + y_m`, then
`setWeight m φ H H.verts < 1`. -/
theorem setWeight_verts_lt_one {m r N : ℕ} {φ : ℕ → Fin r}
    {H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph}
    (hm : 1 ≤ m) (hind : H.IsInduced) (hcard : 2 ≤ H.verts.ncard)
    (hno : ¬ HasMonoSchurLikeSol m N φ) :
    setWeight m φ H H.verts < 1 := by
  suffices ∀ n : ℕ, 2 ≤ n → ∀ H : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph,
      H.verts.ncard = n → H.IsInduced → setWeight m φ H H.verts < 1 from
    this H.verts.ncard hcard H rfl hind
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn2 H hcard_eq hind
    by_cases hex1 : ∃ u ∈ H.verts, subgraphColorDegree φ H u = 1
    · obtain ⟨u, hu, hdeg1⟩ := hex1
      exact setWeight_verts_lt_one_of_colorDegree_eq_one hm hind hno hu hdeg1
    · push Not at hex1
      have hcard_gt1 : 1 < H.verts.ncard := by omega
      have hdeg_ge2 : ∀ u ∈ H.verts, 2 ≤ subgraphColorDegree φ H u := by
        intro u hu
        obtain ⟨w, hw, hwu⟩ := Set.exists_ne_of_one_lt_ncard hcard_gt1 u
        have h1 : 1 ≤ subgraphColorDegree φ H u :=
          subgraphColorDegree_pos_of_isInduced hind hu hw hwu.symm
        have hne1 : subgraphColorDegree φ H u ≠ 1 := hex1 u hu
        omega
      have hne_verts : H.verts.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨v, hv, hv_min⟩ := exists_min_subgraphColorDegree φ H hne_verts
      let d : ℕ := subgraphColorDegree φ H v
      have hd2 : 2 ≤ d := hdeg_ge2 v hv
      have hd1 : 1 ≤ d := by omega
      obtain ⟨c, _, hc_lb⟩ := exists_incidentColor_setWeight_ge m φ H hind hv hd1
      have hpos_rem : 0 < setWeight m φ H H.verts - vertexWeight m φ H v := by
        obtain ⟨u₀, hu₀, huv₀⟩ := Set.exists_ne_of_one_lt_ncard hcard_gt1 v
        have hv_sub : ({v} : Set (Finset.Icc 1 (N + 1))) ⊆ H.verts :=
          Set.singleton_subset_iff.mpr hv
        have heq_sdiff : setWeight m φ H H.verts - vertexWeight m φ H v =
            setWeight m φ H (H.verts \ {v}) := by
          rw [setWeight_sdiff m φ H hv_sub, setWeight_singleton]
        rw [heq_sdiff, setWeight_pos_iff m φ H]
        exact ⟨u₀, hu₀, huv₀⟩
      by_cases hcase1 : ∃ i ∈ Finset.Icc 1 m, ∃ j ≤ i,
          (walkEndpointSet φ H v c i j).Nonempty ∧
          setWeight m φ H (colorNeighborhood φ H c (walkEndpointSet φ H v c i j)) ≤
            2 * (d : ℝ) ^ (1 / (m : ℝ)) * setWeight m φ H (walkEndpointSet φ H v c i j)
      · obtain ⟨i, hi_mem, j, _, hZ_ne, hZ_le⟩ := hcase1
        obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi_mem
        obtain ⟨hH'_ind, hH'_lt, hw_le⟩ :=
          case_one_step_weight_le m hind hv_min hi1 him hno hZ_ne hZ_le
        let Z := walkEndpointSet φ H v c i j
        let N_Z := colorNeighborhood φ H c Z
        let H' := topInducedSubgraph (H.verts \ N_Z)
        rcases le_or_gt 2 H'.verts.ncard with hH'_card2 | hH'_card_lt2
        · exact lt_of_le_of_lt hw_le (ih _ (hcard_eq ▸ hH'_lt) hH'_card2 H' rfl hH'_ind)
        · obtain ⟨x₀, hx₀⟩ := hZ_ne
          have hZ_verts : Z ⊆ H.verts := walkEndpointSet_subset_verts
          have hdisj : Disjoint Z N_Z := disjoint_walkEndpointSet_colorNeighborhood him hno
          have hZ_sub_H' : Z ⊆ H'.verts := Set.subset_sdiff.mpr ⟨hZ_verts, hdisj⟩
          have hH'_eq : H'.verts = {x₀} := by
            rcases (Set.ncard_le_one_iff_eq (Set.toFinite H'.verts)).mp (by omega) with
              hemp | ⟨z₀, hz₀_eq⟩
            · exact False.elim ((hemp ▸ hZ_sub_H' hx₀ : x₀ ∈ (∅ : Set _)))
            · have hx₀_eq : x₀ = z₀ := Set.mem_singleton_iff.mp (hz₀_eq ▸ hZ_sub_H' hx₀)
              exact hx₀_eq ▸ hz₀_eq
          have hZ_eq : Z = {x₀} :=
            Set.Subset.antisymm (hH'_eq ▸ hZ_sub_H') (Set.singleton_subset_iff.mpr hx₀)
          have hx₀_verts : x₀ ∈ H.verts := hZ_verts hx₀
          have hdeg_x₀ : subgraphColorDegree φ H x₀ ≤ 1 := by
            have hinc : subgraphIncidentColors φ H x₀ ⊆ {c} := by
              rintro c' ⟨w, hadj'⟩
              rw [Set.mem_singleton_iff]
              have hw_verts : w ∈ H.verts := snd_mem_verts_of_colorSubgraph_adj hadj'
              have hw_ne : w ≠ x₀ := hadj'.ne.symm
              have hw_not_H' : w ∉ H'.verts := fun hw_H' ↦
                hw_ne (Set.mem_singleton_iff.mp (hH'_eq ▸ hw_H'))
              have hw_NZ : w ∈ N_Z := by
                by_contra hw_not_NZ
                exact hw_not_H' ⟨hw_verts, hw_not_NZ⟩
              have hw_N_singleton : w ∈ colorNeighborhood φ H c {x₀} := by
                dsimp only [N_Z] at hw_NZ
                rwa [hZ_eq] at hw_NZ
              obtain ⟨z, hz_eq, hadj_zw⟩ := mem_colorNeighborhood_iff.mp hw_N_singleton
              rw [Set.mem_singleton_iff.mp hz_eq] at hadj_zw
              exact (colorSubgraph_adj.mp hadj').2.symm.trans (colorSubgraph_adj.mp hadj_zw).2
            calc subgraphColorDegree φ H x₀
                = (subgraphIncidentColors φ H x₀).ncard := subgraphColorDegree_def φ H x₀
              _ ≤ ({c} : Set (Fin r)).ncard := Set.ncard_le_ncard hinc (Set.finite_singleton c)
              _ = 1 := Set.ncard_singleton c
          exact absurd (hdeg_ge2 x₀ hx₀_verts) (by omega)
      · push Not at hcase1
        obtain ⟨j_m, _, hZm_ne, hZm_lb⟩ :=
          case_two_iterated_walkEndpointSet hm hv hc_lb hpos_rem hd1 hcase1
        obtain ⟨hH'_ind, _, hboost⟩ :=
          case_two_induce_endpoint_bounds m hm hind hv_min hno hZm_ne
        have hwH'_ub :
            setWeight m φ (topInducedSubgraph (walkEndpointSet φ H v c m j_m))
              (topInducedSubgraph (walkEndpointSet φ H v c m j_m)).verts ≤ 1 :=
          setWeight_verts_le_one hm hH'_ind hno
        have hwv : vertexWeight m φ H v ≤ 1 / (3 * (d : ℝ) ^ (1 / (m : ℝ))) := by
          rw [vertexWeight_def, prod_one_div_eq_inv_schurLikeProd]
          exact inv_schurLikeProd_le_one_div_three_rpow hd1
        have hwH'_lb := case_two_weight_lower_bound hd1 hZm_lb hboost
        exact case_two_total_weight_lt_one hm hd2 hpos_rem hwv hwH'_lb hwH'_ub

end TotalWeightBounds

end WalkAndWeightBounds

section SchurLikeUpperBounds

private lemma card_icc_one_succ (N : ℕ) :
    Fintype.card (Finset.Icc 1 (N + 1)) = N + 1 := by
  rw [Fintype.card_coe, Nat.card_Icc]
  omega

private lemma ncard_top_verts_icc (N : ℕ) :
    (⊤ : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph).verts.ncard = N + 1 := by
  rw [SimpleGraph.Subgraph.verts_top, Set.ncard_univ, Nat.card_eq_fintype_card,
    card_icc_one_succ]

private lemma mul_inv_schurLikeProd_le_setWeight_top (m N : ℕ) {r : ℕ} (col : ℕ → Fin r) :
    ((N : ℝ) + 1) * (schurLikeProd m r)⁻¹ ≤
      setWeight m col
        (⊤ : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph) Set.univ := by
  rw [setWeight_univ]
  calc ((N : ℝ) + 1) * (schurLikeProd m r)⁻¹
      = ∑ _u : Finset.Icc 1 (N + 1), (schurLikeProd m r)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, card_icc_one_succ, nsmul_eq_mul, Nat.cast_add,
            Nat.cast_one]
    _ = ∑ _u : Finset.Icc 1 (N + 1),
          ∏ k ∈ Finset.Icc 1 r, (1 / (1 + 2 * (k : ℝ) ^ (1 / (m : ℝ)))) := by
          simp_rw [prod_one_div_eq_inv_schurLikeProd]
    _ ≤ ∑ u : Finset.Icc 1 (N + 1),
          vertexWeight m col
            (⊤ : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph) u :=
          Finset.sum_le_sum fun u _ ↦ prod_le_vertexWeight m col ⊤ u

/-- Every `r`-coloring `col : ℕ → Fin r` admits a monochromatic solution in `{1, ..., N}` to
`x_1 + ⋯ + x_{m + 1} = y_1 + ⋯ + y_m` whenever `1 ≤ m` and `schurLikeProd m r ≤ N`. -/
theorem hasMonoSchurLikeSol_of_schurLikeProd_le {r m N : ℕ}
    (hm : 1 ≤ m) (hN : schurLikeProd m r ≤ (N : ℝ)) (col : ℕ → Fin r) :
    HasMonoSchurLikeSol m N col := by
  by_contra hno
  have hind : (⊤ : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph).IsInduced := by
    intro _ _ _ _ hne
    exact SimpleGraph.Subgraph.top_adj.mpr hne
  have hw_le :
      setWeight m col
        (⊤ : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph) Set.univ ≤ 1 := by
    simpa only [SimpleGraph.Subgraph.verts_top] using setWeight_verts_le_one hm hind hno
  have hw_lb := mul_inv_schurLikeProd_le_setWeight_top m N col
  have hprod_pos : 0 < schurLikeProd m r := schurLikeProd_pos m r
  have hmul_le : ((N : ℝ) + 1) * (schurLikeProd m r)⁻¹ ≤ 1 := hw_lb.trans hw_le
  have hN1_le : (N : ℝ) + 1 ≤ schurLikeProd m r := by
    calc (N : ℝ) + 1
        = (((N : ℝ) + 1) * (schurLikeProd m r)⁻¹) * schurLikeProd m r := by
            rw [mul_assoc, inv_mul_cancel₀ hprod_pos.ne', mul_one]
      _ ≤ 1 * schurLikeProd m r := mul_le_mul_of_nonneg_right hmul_le hprod_pos.le
      _ = schurLikeProd m r := one_mul _
  linarith

/-- Interval-coloring form of `Nat.hasMonoSchurLikeSol_of_schurLikeProd_le`: for `1 ≤ m` and
`Nat.schurLikeProd m r ≤ N`, every coloring `col : Finset.Icc 1 N → Fin r` admits a monochromatic
solution to `x_1 + ⋯ + x_{m + 1} = y_1 + ⋯ + y_m`. -/
theorem hasMonoSchurLikeSolOn_of_schurLikeProd_le {r m N : ℕ}
    (hm : 1 ≤ m) (hN : schurLikeProd m r ≤ (N : ℝ))
    (col : Finset.Icc 1 N → Fin r) :
    HasMonoSchurLikeSolOn m N col := by
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := (one_le_schurLikeProd m r).trans hN
  have hN_pos : 0 < N := by
    have : 1 ≤ N := Nat.one_le_cast.mp hN_one
    omega
  exact (forall_hasMonoSchurLikeSolOn_iff hN_pos).mpr
    (hasMonoSchurLikeSol_of_schurLikeProd_le hm hN) col

/-- Factorial upper-bound sufficient condition: for `1 ≤ m` and `3 ^ r * (r!) ^ (1 / m) ≤ N`,
every `r`-coloring `col : ℕ → Fin r` admits a monochromatic solution in `{1, ..., N}` to
`x_1 + ⋯ + x_{m + 1} = y_1 + ⋯ + y_m`. -/
theorem hasMonoSchurLikeSol_of_three_pow_mul_factorial_le {r m N : ℕ}
    (hm : 1 ≤ m) (hN : (3 : ℝ) ^ r * (r.factorial : ℝ) ^ (1 / (m : ℝ)) ≤ (N : ℝ))
    (col : ℕ → Fin r) :
    HasMonoSchurLikeSol m N col :=
  hasMonoSchurLikeSol_of_schurLikeProd_le hm
    ((schurLikeProd_le_three_pow_mul_factorial m r).trans hN) col

/-- Interval-coloring form of `Nat.hasMonoSchurLikeSol_of_three_pow_mul_factorial_le`: for `1 ≤ m`
and `3 ^ r * (r!) ^ (1 / m) ≤ N`, every coloring `col : Finset.Icc 1 N → Fin r` admits a
monochromatic solution to `x_1 + ⋯ + x_{m + 1} = y_1 + ⋯ + y_m`. -/
theorem hasMonoSchurLikeSolOn_of_three_pow_mul_factorial_le {r m N : ℕ}
    (hm : 1 ≤ m) (hN : (3 : ℝ) ^ r * (r.factorial : ℝ) ^ (1 / (m : ℝ)) ≤ (N : ℝ))
    (col : Finset.Icc 1 N → Fin r) :
    HasMonoSchurLikeSolOn m N col :=
  hasMonoSchurLikeSolOn_of_schurLikeProd_le hm
    ((schurLikeProd_le_three_pow_mul_factorial m r).trans hN) col

/-- If `1 ≤ m` and `Nat.schurLikeProd m r ≤ N`, then `N` satisfies
`Nat.IsSchurLikeRamsey m N r`. -/
theorem isSchurLikeRamsey_of_schurLikeProd_le {r m N : ℕ}
    (hm : 1 ≤ m) (hN : schurLikeProd m r ≤ (N : ℝ)) :
    IsSchurLikeRamsey m N r := by
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := (one_le_schurLikeProd m r).trans hN
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (Nat.one_le_cast.mp hN_one)
  exact ⟨hN_pos, hasMonoSchurLikeSol_of_schurLikeProd_le hm hN⟩

/-- Strict product upper bound on Schur-like numbers: for `1 ≤ m` and `1 ≤ r`,
`(schurLikeNumber m r : ℝ) < schurLikeProd m r`. -/
theorem schurLikeNumber_lt_schurLikeProd {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (schurLikeNumber m r : ℝ) < schurLikeProd m r := by
  let S := schurLikeNumber m r
  have h2le : 2 ≤ S := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
      _ ≤ S := two_pow_le_schurLikeNumber hm r
  let N : ℕ := S - 1
  have hN_pos : 0 < N := by omega
  have hN_succ : N + 1 = S := by omega
  have hnot_ram : ¬ IsSchurLikeRamsey m N r :=
    (lt_schurLikeNumber_iff hm).mp (by omega : N < S)
  have hnot_all : ¬ ∀ col : ℕ → Fin r, HasMonoSchurLikeSol m N col := fun hall ↦
    hnot_ram ⟨hN_pos, hall⟩
  push Not at hnot_all
  obtain ⟨col, hno⟩ := hnot_all
  have hind : (⊤ : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph).IsInduced := by
    intro _ _ _ _ hne
    exact SimpleGraph.Subgraph.top_adj.mpr hne
  have hcard2 :
      2 ≤ (⊤ : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph).verts.ncard := by
    rw [ncard_top_verts_icc]
    omega
  have hw_lt :
      setWeight m col
        (⊤ : (⊤ : SimpleGraph (Finset.Icc 1 (N + 1))).Subgraph) Set.univ < 1 := by
    simpa only [SimpleGraph.Subgraph.verts_top] using
      setWeight_verts_lt_one hm hind hcard2 hno
  have hw_lb := mul_inv_schurLikeProd_le_setWeight_top m N col
  have hmul_lt : ((N : ℝ) + 1) * (schurLikeProd m r)⁻¹ < 1 := lt_of_le_of_lt hw_lb hw_lt
  have hprod_pos : 0 < schurLikeProd m r := schurLikeProd_pos m r
  have hS_cast : (S : ℝ) = (N : ℝ) + 1 := by
    rw [← hN_succ, Nat.cast_add, Nat.cast_one]
  calc (S : ℝ)
      = (((N : ℝ) + 1) * (schurLikeProd m r)⁻¹) * schurLikeProd m r := by
          rw [hS_cast, mul_assoc, inv_mul_cancel₀ hprod_pos.ne', mul_one]
    _ < 1 * schurLikeProd m r := mul_lt_mul_of_pos_right hmul_lt hprod_pos
    _ = schurLikeProd m r := one_mul _

/-- Product upper bound on Schur-like numbers for all `r : ℕ` and `1 ≤ m`:
`(schurLikeNumber m r : ℝ) ≤ schurLikeProd m r`. -/
theorem schurLikeNumber_le_schurLikeProd {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    (schurLikeNumber m r : ℝ) ≤ schurLikeProd m r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [schurLikeNumber_zero_right hm]
  · exact (schurLikeNumber_lt_schurLikeProd hm (Nat.pos_of_ne_zero hr0)).le

/-- Strict factorial upper bound on Schur-like numbers: for `1 ≤ m` and `1 ≤ r`,
`(schurLikeNumber m r : ℝ) < 3 ^ r * (r!) ^ (1 / m)`. -/
theorem schurLikeNumber_lt_three_pow_mul_factorial {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (schurLikeNumber m r : ℝ) < (3 : ℝ) ^ r * (r.factorial : ℝ) ^ (1 / (m : ℝ)) :=
  lt_of_lt_of_le (schurLikeNumber_lt_schurLikeProd hm hr)
    (schurLikeProd_le_three_pow_mul_factorial m r)

/-- Factorial upper bound on Schur-like numbers for all `r : ℕ` and `1 ≤ m`:
`(schurLikeNumber m r : ℝ) ≤ 3 ^ r * (r!) ^ (1 / m)`. -/
theorem schurLikeNumber_le_three_pow_mul_factorial {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    (schurLikeNumber m r : ℝ) ≤ (3 : ℝ) ^ r * (r.factorial : ℝ) ^ (1 / (m : ℝ)) :=
  (schurLikeNumber_le_schurLikeProd hm r).trans (schurLikeProd_le_three_pow_mul_factorial m r)

/-- Strict fixed-`m` exponential-factorial upper bound on Schur-like numbers for `1 ≤ m` and
`1 ≤ r`, expressed with the explicit error term `Nat.schurLikeFixedError m r`. -/
theorem schurLikeNumber_lt_two_rpow_add_mul_factorial {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (schurLikeNumber m r : ℝ) <
      (2 : ℝ) ^ ((r : ℝ) + schurLikeFixedError m r) * (r.factorial : ℝ) ^ (1 / (m : ℝ)) := by
  rw [← schurLikeProd_eq_two_rpow_add_mul_factorial]
  exact schurLikeNumber_lt_schurLikeProd hm hr

/-- Fixed-`m` exponential-factorial upper bound on Schur-like numbers for `1 ≤ m` and all `r : ℕ`,
expressed with the explicit error term `Nat.schurLikeFixedError m r`. -/
theorem schurLikeNumber_le_two_rpow_add_mul_factorial {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    (schurLikeNumber m r : ℝ) ≤
      (2 : ℝ) ^ ((r : ℝ) + schurLikeFixedError m r) * (r.factorial : ℝ) ^ (1 / (m : ℝ)) := by
  rw [← schurLikeProd_eq_two_rpow_add_mul_factorial]
  exact schurLikeNumber_le_schurLikeProd hm r

/-- Fixed-`m` asymptotic upper bound on Schur-like numbers (`1 ≤ m`): there exists an error
function `f : ℕ → ℝ` with `f =o[Filter.atTop] (fun r ↦ (r : ℝ))` such that
`(schurLikeNumber m r : ℝ) ≤ 2 ^ (r + f r) * (r!) ^ (1 / m)` for all `r : ℕ`. -/
theorem exists_isLittleO_schurLikeNumber_fixed {m : ℕ} (hm : 1 ≤ m) :
    ∃ f : ℕ → ℝ, f =o[Filter.atTop] (fun r : ℕ ↦ (r : ℝ)) ∧
      ∀ r : ℕ,
        (schurLikeNumber m r : ℝ) ≤
          (2 : ℝ) ^ ((r : ℝ) + f r) * (r.factorial : ℝ) ^ (1 / (m : ℝ)) :=
  ⟨schurLikeFixedError m, isLittleO_schurLikeFixedError hm,
    schurLikeNumber_le_two_rpow_add_mul_factorial hm⟩

/-- Logarithmic-regime strict upper bound on Schur-like numbers: whenever `m r / log r → ∞` as
`r → ∞`, eventually `(schurLikeNumber (m r) r : ℝ) < 3 ^ (r + schurLikeLogError m r)`. -/
theorem eventually_schurLikeNumber_lt_three_rpow_add {m : ℕ → ℕ}
    (hlim : Filter.Tendsto (fun r : ℕ ↦ (m r : ℝ) / Real.log (r : ℝ))
      Filter.atTop Filter.atTop) :
    ∀ᶠ r in Filter.atTop,
      (schurLikeNumber (m r) r : ℝ) < (3 : ℝ) ^ ((r : ℝ) + schurLikeLogError m r) := by
  filter_upwards [Filter.eventually_ge_atTop 2,
    hlim.eventually (Filter.eventually_ge_atTop 1)] with r hr2 hmr_div
  have hr1 : 1 ≤ r := by omega
  have hr_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr2
  have hlog_pos : 0 < Real.log (r : ℝ) := Real.log_pos hr_gt1
  have hmr_pos_real : 0 < (m r : ℝ) := by
    have hle : Real.log (r : ℝ) ≤ (m r : ℝ) := by
      simpa only [one_mul] using (le_div_iff₀ hlog_pos).mp hmr_div
    exact lt_of_lt_of_le hlog_pos hle
  have hmr1 : 1 ≤ m r := by
    have : 0 < m r := Nat.cast_pos.mp hmr_pos_real
    omega
  rw [← three_pow_mul_factorial_rpow_eq_three_rpow_add]
  exact schurLikeNumber_lt_three_pow_mul_factorial hmr1 hr1

/-- Logarithmic-regime asymptotic upper bound on Schur-like numbers: whenever `m r / log r → ∞` as
`r → ∞`, there exists `g : ℕ → ℝ` with `g =o[Filter.atTop] (fun r ↦ (r : ℝ))` such that
eventually `(schurLikeNumber (m r) r : ℝ) ≤ 3 ^ (r + g r)`. -/
theorem exists_isLittleO_schurLikeNumber_log {m : ℕ → ℕ}
    (hlim : Filter.Tendsto (fun r : ℕ ↦ (m r : ℝ) / Real.log (r : ℝ))
      Filter.atTop Filter.atTop) :
    ∃ g : ℕ → ℝ, g =o[Filter.atTop] (fun r : ℕ ↦ (r : ℝ)) ∧
      ∀ᶠ r in Filter.atTop,
        (schurLikeNumber (m r) r : ℝ) ≤ (3 : ℝ) ^ ((r : ℝ) + g r) :=
  ⟨schurLikeLogError m, isLittleO_schurLikeLogError hlim,
    (eventually_schurLikeNumber_lt_three_rpow_add hlim).mono fun _ h ↦ h.le⟩

end SchurLikeUpperBounds

end Papers.arxiv_2608_03661
