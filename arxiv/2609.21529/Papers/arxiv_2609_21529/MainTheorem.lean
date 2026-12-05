module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cunxiang Duan, Tingting Han, Lin-Peng
   Zhang, "Spectral Extremal Graphs without a $K_k$-Factor", arXiv:2609.21529,
   https://arxiv.org/abs/2609.21529. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2609_21529.Defs
public import Papers.arxiv_2609_21529.LocalSpectral
public import Papers.arxiv_2609_21529.SpectralClaims
public import Papers.arxiv_2609_21529.StructuralDichotomy

import PaperLib.Combinatorics.SpectralGraph.SpectralOperations

/-!
# Main Spectral Extremal Theorem for $K_k$-Factor-Free Graphs (`arXiv:2609.21529`)

Formalization of the remaining proof ingredients in Section 3 and the main theorem and open
problem in Section 1 of *Spectral Extremal Graphs without a $K_k$-Factor*
(`main-15.tex`, `arXiv:2609.21529`):

1. **Minimum-degree upper bound**: if $3 \le k$, $2k - 1 \le m$, $|V| = km$, $G$ has no
   $K_k$-factor, and $\delta(G) \ge k - 1$, then $\rho(G) \le km - 2$, deduced from the
   Hong–Shu–Fang spectral bound, the structural dichotomy, complete-split comparison, and local
   spectral exclusion.
2. **Structural uniqueness of spectral-maximal graphs**: any spectral-maximal $K_k$-factor-free
   graph on $km$ vertices has minimum degree at most $k - 2$, induces a complete graph away from
   a minimum-degree vertex $v$, gives $v$ degree $k - 2$, and is therefore isomorphic to
   `extremalGraph (k * m) k`.
3. **Main theorem**: every $K_k$-factor-free graph $G$ of order $n = km$ ($k \ge 3$,
   $m \ge 2k - 1$) satisfies $\rho(G) \le \rho(H_{n,k})$, with equality if and only if
   $G \cong H_{n,k}$.
4. **Open problem**: formal statement `SmallOrderExtremalProblem` for the small-order regime
   $k \le m \le 2k - 2$.

All declarations reside in `namespace Papers.arxiv_2609_21529` and use only the standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2609_21529.adjSpectralRadius_le_sub_two_of_minDegree`
- `Papers.arxiv_2609_21529.iso_extremalGraph_of_maximal_not_hasCliqueFactor`
- `Papers.arxiv_2609_21529.adjSpectralRadius_le_extremalGraph`
- `Papers.arxiv_2609_21529.adjSpectralRadius_eq_extremalGraph_iff`
- `Papers.arxiv_2609_21529.adjSpectralRadius_le_and_eq_iff_extremalGraph`
- `Papers.arxiv_2609_21529.SmallOrderExtremalProblem`

## Source correspondence

Corresponds to `main-15.tex` (`arXiv:2609.21529`):
- Section 3 (`main-15.tex:593-649`): `Claim \ref{lem:core-spectral}`
  (`adjSpectralRadius_le_sub_two_of_minDegree`).
- Section 3 (`main-15.tex:651-671`) and Section 1 (`main-15.tex:142-152`):
  `Theorem \ref{thm:main}` (`iso_extremalGraph_of_maximal_not_hasCliqueFactor`,
  `adjSpectralRadius_le_extremalGraph`, `adjSpectralRadius_eq_extremalGraph_iff`,
  `adjSpectralRadius_le_and_eq_iff_extremalGraph`).
- Section 1 (`main-15.tex:182-184`): `Problem` (`SmallOrderExtremalProblem`).

## Formalization Notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2609_21529

/-! ### 1. Minimum-Degree Spectral Bound (`lem:core-spectral`) -/

section CoreSpectral

private lemma card_edgeFinset_compl_le_of_hong_gt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 2 ≤ n) (hcard : Fintype.card V = n)
    (hmin : 1 ≤ G.minDegree) (hρ : (n : ℝ) - 2 < G.adjSpectralRadius) :
    Gᶜ.edgeFinset.card ≤ n - 2 := by
  have hdeg : ∀ v : V, 1 ≤ G.degree v := fun v ↦ hmin.trans (G.minDegree_le_degree v)
  have hhong := G.adjSpectralRadius_sq_sub_le_of_forall_le_degree hdeg
  rw [hcard] at hhong
  simp only [Nat.cast_one, sub_self, zero_mul, sub_zero, mul_one] at hhong
  have hn2_nn : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsq : ((n : ℝ) - 2) ^ 2 < G.adjSpectralRadius ^ 2 :=
    sq_lt_sq' (by linarith [G.adjSpectralRadius_nonneg]) hρ
  have hreal : ((n : ℝ) - 2) ^ 2 < 2 * (G.edgeFinset.card : ℝ) - ((n : ℝ) - 1) := by
    linarith
  have hlt_z : ((n : ℤ) - 2) ^ 2 < 2 * (G.edgeFinset.card : ℤ) - ((n : ℤ) - 1) := by
    exact_mod_cast hreal
  have hchoose : 2 * n.choose 2 + n = n ^ 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      ring
  have hchoose_z : 2 * (n.choose 2 : ℤ) + (n : ℤ) = (n : ℤ) ^ 2 := by
    exact_mod_cast hchoose
  have hcompl : G.edgeFinset.card + Gᶜ.edgeFinset.card = n.choose 2 := by
    have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
      exact ⟨fun h ↦ h.elim G.ne_of_adj And.left, fun hne ↦ by by_cases h : G.Adj u v <;> tauto⟩
    rw [← Finset.card_union_of_disjoint (disjoint_edgeFinset.mpr disjoint_compl_right), hunion,
      card_edgeFinset_top_eq_card_choose_two, hcard]
  have hcompl_z : (G.edgeFinset.card : ℤ) + (Gᶜ.edgeFinset.card : ℤ) = (n.choose 2 : ℤ) := by
    exact_mod_cast hcompl
  have hgc_z : (Gᶜ.edgeFinset.card : ℤ) ≤ (n : ℤ) - 2 := by
    linarith
  omega

/-- If `k ≥ 3`, `m ≥ 2 * k - 1`, `|V| = k * m`, `G` has no `K_k`-factor, and `δ(G) ≥ k - 1`,
then `G.adjSpectralRadius ≤ ((k * m : ℕ) : ℝ) - 2`. -/
theorem adjSpectralRadius_le_sub_two_of_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ} (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m)
    (hcard : Fintype.card V = k * m) (hnofac : ¬ HasCliqueFactor G k)
    (hdeg : k - 1 ≤ G.minDegree) :
    G.adjSpectralRadius ≤ ((k * m : ℕ) : ℝ) - 2 := by
  classical
  by_contra hgt
  push Not at hgt
  have hm5 : 5 ≤ m := by omega
  have hkm15 : 15 ≤ k * m := Nat.mul_le_mul hk hm5
  have hmin1 : 1 ≤ G.minDegree := by omega
  have hcompl_le : Gᶜ.edgeFinset.card ≤ k * m - 2 :=
    card_edgeFinset_compl_le_of_hong_gt (by omega) hcard hmin1 hgt
  rcases structural_dichotomy_isNIndepSet hk hm hcard hnofac hcompl_le with ⟨I, hI⟩ | ⟨v, hv⟩
  · obtain ⟨H, hGH, ⟨eH⟩⟩ := exists_le_iso_completeSplitGraph_of_isNIndepSet hI
    have hsub : Fintype.card V - (m + 1) = (k - 1) * m - 1 := by
      rw [hcard, Nat.sub_mul, one_mul]
      have hm_le : m ≤ k * m := Nat.le_mul_of_pos_left m (by omega)
      omega
    have hH_le : G.adjSpectralRadius ≤ H.adjSpectralRadius := adjSpectralRadius_mono hGH
    have hH_eq :
        H.adjSpectralRadius =
          (completeSplitGraph ((k - 1) * m - 1) (m + 1)).adjSpectralRadius := by
      rw [eH.adjSpectralRadius_eq, hsub]
    have hlt := adjSpectralRadius_completeSplitGraph_lt_sub_two hk hm
    linarith
  · have hlt := adjSpectralRadius_lt_sub_two_of_minDegree hk hm hcard hdeg hv
    linarith

end CoreSpectral

/-! ### 2. Structural Uniqueness and Main Theorem -/

section MainTheorem

private lemma sup_single_edge_degree_eq_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y v : V} (hx : x ≠ v) (hy : y ≠ v) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).degree v = G.degree v := by
  classical
  have hnbr : (G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).neighborFinset v = G.neighborFinset v := by
    ext w
    simp only [mem_neighborFinset, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨hsym, -⟩)
      · exact h
      · have hv_mem : v ∈ s(x, y) := hsym ▸ Sym2.mem_mk_left v w
        rw [Sym2.mem_iff] at hv_mem
        rcases hv_mem with rfl | rfl <;> contradiction
    · exact fun h ↦ Or.inl h
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnbr]

private lemma sup_single_edge_degree_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj v u) :
    (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).degree v = G.degree v + 1 := by
  classical
  have hnbr : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).neighborFinset v =
      insert u (G.neighborFinset v) := by
    ext w
    simp only [mem_neighborFinset, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
      Finset.mem_insert]
    constructor
    · rintro (h | ⟨hsym, hvw⟩)
      · exact Or.inr h
      · have hw_mem : w ∈ s(u, v) := hsym ▸ Sym2.mem_mk_right v w
        rw [Sym2.mem_iff] at hw_mem
        rcases hw_mem with rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hvw
    · rintro (rfl | h)
      · exact Or.inr ⟨Sym2.eq_swap, huv.symm⟩
      · exact Or.inl h
  have hu_not : u ∉ G.neighborFinset v := by
    rwa [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hnbr,
    Finset.card_insert_of_notMem hu_not]

/-- Any graph `G` on `V` (`|V| = k * m`, `k ≥ 3`, `m ≥ 2 * k - 1`) that has no `K_k`-factor and
maximizes `adjSpectralRadius` among all `K_k`-factor-free graphs on `V` is isomorphic to
`extremalGraph (k * m) k`. -/
theorem iso_extremalGraph_of_maximal_not_hasCliqueFactor {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ} (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m)
    (hcard : Fintype.card V = k * m) (hnofac : ¬ HasCliqueFactor G k)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      ¬ HasCliqueFactor H k → H.adjSpectralRadius ≤ G.adjSpectralRadius) :
    Nonempty (G ≃g extremalGraph (k * m) k) := by
  classical
  have hm5 : 5 ≤ m := by omega
  have hkn : k ≤ k * m := Nat.le_mul_of_pos_right k (by omega)
  have hkm15 : 15 ≤ k * m := Nat.mul_le_mul hk hm5
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hgt : ((k * m : ℕ) : ℝ) - 2 < G.adjSpectralRadius :=
    sub_two_lt_adjSpectralRadius_of_maximal hk hkn hcard hmax
  have hconn : G.Connected := connected_of_maximal_not_hasCliqueFactor hk hnofac hmax
  have hmin_le : G.minDegree ≤ k - 2 := by
    by_contra hnot
    push Not at hnot
    have hle := adjSpectralRadius_le_sub_two_of_minDegree hk hm hcard hnofac (by omega)
    linarith
  obtain ⟨v, hv_deg_eq⟩ := G.exists_minimal_degree_vertex
  have hv_deg_le : G.degree v ≤ k - 2 := by omega
  have hclique_compl : ∀ x y : V, x ≠ v → y ≠ v → x ≠ y → G.Adj x y := by
    intro x y hxv hyv hxy
    by_contra hnadj
    let G' : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
    have hG'_deg : G'.degree v < k - 1 := by
      rw [sup_single_edge_degree_eq_of_ne G hxv hyv]
      omega
    have hG'_nofac : ¬ HasCliqueFactor G' k := not_hasCliqueFactor_of_degree_lt hG'_deg
    have hlt := hconn.adjSpectralRadius_lt_sup_edge hxy hnadj
    have hle := hmax G' hG'_nofac
    linarith
  have hv_deg_exact : G.degree v = k - 2 := by
    by_contra hne_deg
    have hv_lt : G.degree v < k - 2 := lt_of_le_of_ne hv_deg_le hne_deg
    have hsub_nbr : G.neighborFinset v ⊆ Finset.univ.erase v := by
      intro w hw
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj ((mem_neighborFinset G v w).mp hw)).symm,
        Finset.mem_univ w⟩
    have hcard_er : (Finset.univ.erase v).card = k * m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
    have hcard_lt : (G.neighborFinset v).card < (Finset.univ.erase v).card := by
      rw [card_neighborFinset_eq_degree, hcard_er]
      omega
    have hdiff_ne : ((Finset.univ.erase v) \ G.neighborFinset v).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hsub_nbr]; omega)
    obtain ⟨u, hu⟩ := hdiff_ne
    rw [Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset] at hu
    have huv : u ≠ v := hu.1.1
    have hnadj_vu : ¬ G.Adj v u := hu.2
    have hnadj_uv : ¬ G.Adj u v := fun h ↦ hnadj_vu h.symm
    let G'' : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
    have hG''_deg : G''.degree v < k - 1 := by
      rw [sup_single_edge_degree_add_one G huv hnadj_vu]
      omega
    have hG''_nofac : ¬ HasCliqueFactor G'' k := not_hasCliqueFactor_of_degree_lt hG''_deg
    have hlt := hconn.adjSpectralRadius_lt_sup_edge huv hnadj_uv
    have hle := hmax G'' hG''_nofac
    linarith
  let A₁ : Finset V := G.neighborFinset v
  let A₂ : Finset V := (Finset.univ.erase v) \ A₁
  have hv_notA₁ : v ∉ A₁ := fun hvA₁ ↦
    G.ne_of_adj ((mem_neighborFinset G v v).mp hvA₁) rfl
  have hA₁_card : A₁.card = k - 2 := by
    rw [← hv_deg_exact, card_neighborFinset_eq_degree]
  have hsub_A₁ : A₁ ⊆ Finset.univ.erase v := fun w hw ↦
    Finset.mem_erase.mpr ⟨(G.ne_of_adj ((mem_neighborFinset G v w).mp hw)).symm, Finset.mem_univ w⟩
  have hA₂_card : A₂.card = k * m - k + 1 := by
    rw [Finset.card_sdiff_of_subset hsub_A₁, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, hcard, hA₁_card]
    omega
  let e₁ : ↥A₁ ≃ Fin (k - 2) :=
    Fintype.equivFinOfCardEq (by simp [hA₁_card])
  let e₂ : ↥A₂ ≃ Fin (k * m - k + 1) :=
    Fintype.equivFinOfCardEq (by simp [hA₂_card])
  let toSum : V → Fin (k - 2) ⊕ (Fin (k * m - k + 1) ⊕ Fin 1) := fun w ↦
    if hw : w ∈ A₁ then .inl (e₁ ⟨w, hw⟩)
    else if hwv : w = v then .inr (.inr 0)
    else .inr (.inl (e₂ ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩,
      hw⟩⟩))
  let fromSum : Fin (k - 2) ⊕ (Fin (k * m - k + 1) ⊕ Fin 1) → V :=
    Sum.elim (fun i ↦ (e₁.symm i).1)
      (Sum.elim (fun j ↦ (e₂.symm j).1) (fun _ ↦ v))
  have hleft : Function.LeftInverse fromSum toSum := by
    intro w
    by_cases hw : w ∈ A₁
    · simp [toSum, fromSum, hw]
    · by_cases hwv : w = v
      · subst hwv
        simp [toSum, fromSum, hv_notA₁]
      · simp [toSum, fromSum, hw, hwv]
  have hright : Function.RightInverse fromSum toSum := by
    rintro (i | (j | z))
    · have hi_mem : (e₁.symm i).1 ∈ A₁ := (e₁.symm i).2
      simp [toSum, fromSum, hi_mem]
    · have hj_mem : (e₂.symm j).1 ∈ A₂ := (e₂.symm j).2
      have hj_notA₁ : (e₂.symm j).1 ∉ A₁ := (Finset.mem_sdiff.mp hj_mem).2
      have hj_nev : (e₂.symm j).1 ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj_mem).1).1
      simp [toSum, fromSum, hj_notA₁, hj_nev]
    · simp [toSum, fromSum, hv_notA₁, Fin.eq_zero z]
  let eqv : V ≃ Fin (k - 2) ⊕ (Fin (k * m - k + 1) ⊕ Fin 1) :=
    ⟨toSum, fromSum, hleft, hright⟩
  refine ⟨⟨eqv, ?_⟩⟩
  intro x y
  change (extremalGraph (k * m) k).Adj (toSum x) (toSum y) ↔ G.Adj x y
  by_cases hx1 : x ∈ A₁ <;> by_cases hy1 : y ∈ A₁
  · have hxv : x ≠ v := (Finset.mem_erase.mp (hsub_A₁ hx1)).1
    have hyv : y ≠ v := (Finset.mem_erase.mp (hsub_A₁ hy1)).1
    simp only [toSum, hx1, hy1, ↓reduceDIte, extremalGraph_adj, ne_eq,
      EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
    exact ⟨fun hne ↦ hclique_compl x y hxv hyv hne, G.ne_of_adj⟩
  · by_cases hyv : y = v
    · have hxv : x ≠ v := (Finset.mem_erase.mp (hsub_A₁ hx1)).1
      have hGx : G.Adj x v := ((mem_neighborFinset G v x).mp hx1).symm
      simp [toSum, hx1, hyv, hv_notA₁, hGx]
    · have hxv : x ≠ v := (Finset.mem_erase.mp (hsub_A₁ hx1)).1
      have hxy : x ≠ y := fun heq ↦ hy1 (heq ▸ hx1)
      simp [toSum, hx1, hy1, hyv, hclique_compl x y hxv hyv hxy]
  · by_cases hxv : x = v
    · have hyv : y ≠ v := (Finset.mem_erase.mp (hsub_A₁ hy1)).1
      have hGy : G.Adj v y := (mem_neighborFinset G v y).mp hy1
      simp [toSum, hy1, hxv, hv_notA₁, hGy]
    · have hyv : y ≠ v := (Finset.mem_erase.mp (hsub_A₁ hy1)).1
      have hxy : x ≠ y := fun heq ↦ hx1 (heq.symm ▸ hy1)
      simp [toSum, hx1, hy1, hxv, hclique_compl x y hxv hyv hxy]
  · by_cases hxv : x = v <;> by_cases hyv : y = v
    · simp [toSum, hxv, hyv, hv_notA₁]
    · have hnot : ¬ G.Adj v y := fun h ↦ hy1 ((mem_neighborFinset G v y).mpr h)
      simp [toSum, hxv, hyv, hv_notA₁, hy1, hnot]
    · have hnot : ¬ G.Adj x v := fun h ↦ hx1 ((mem_neighborFinset G v x).mpr h.symm)
      simp [toSum, hxv, hyv, hv_notA₁, hx1, hnot]
    · simp only [toSum, hx1, hy1, hxv, hyv, ↓reduceDIte, extremalGraph_adj, ne_eq,
        EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
      exact ⟨fun hne ↦ hclique_compl x y hxv hyv hne, G.ne_of_adj⟩

private lemma exists_extremal_graph_on_card {V : Type*} [Fintype V] {k m : ℕ}
    (hk : 3 ≤ k) (hm : 1 ≤ m) (hcard : Fintype.card V = k * m) :
    ∃ (G₀ : SimpleGraph V) (d₀ : DecidableRel G₀.Adj), ¬ HasCliqueFactor G₀ k ∧
      ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
        ¬ HasCliqueFactor H k →
          H.adjSpectralRadius ≤ @SimpleGraph.adjSpectralRadius V _ G₀ d₀ := by
  classical
  have hkn : k ≤ k * m := Nat.le_mul_of_pos_right k hm
  have hcard_eq :
      Fintype.card V = Fintype.card (Fin (k - 2) ⊕ (Fin (k * m - k + 1) ⊕ Fin 1)) := by
    rw [hcard, card_extremalGraph_verts (by omega) hkn]
  let e : V ≃ Fin (k - 2) ⊕ (Fin (k * m - k + 1) ⊕ Fin 1) := Fintype.equivOfCardEq hcard_eq
  let Gbase : SimpleGraph V := (extremalGraph (k * m) k).comap e
  have hIso : Gbase ≃g extremalGraph (k * m) k := ⟨e, fun {u v} ↦ Iff.rfl⟩
  have hbase_nofac : ¬ HasCliqueFactor Gbase k := by
    rw [Iso.hasCliqueFactor_iff hIso k]
    exact not_hasCliqueFactor_extremalGraph hk
  let S : Finset (SimpleGraph V) := Finset.univ.filter (fun H ↦ ¬ HasCliqueFactor H k)
  have hS_ne : S.Nonempty := ⟨Gbase, Finset.mem_filter.mpr ⟨Finset.mem_univ Gbase, hbase_nofac⟩⟩
  obtain ⟨G₀, hG₀_mem, hG₀_max⟩ :=
    Finset.exists_max_image S (fun H ↦ H.adjSpectralRadius) hS_ne
  refine ⟨G₀, Classical.decRel G₀.Adj, (Finset.mem_filter.mp hG₀_mem).2, fun H dH hH ↦ ?_⟩
  have hH_mem : H ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH⟩
  have hle := hG₀_max H hH_mem
  calc @SimpleGraph.adjSpectralRadius V _ H dH
      = @SimpleGraph.adjSpectralRadius V _ H (Classical.decRel H.Adj) :=
        SimpleGraph.adjSpectralRadius_congr dH (Classical.decRel H.Adj)
    _ ≤ @SimpleGraph.adjSpectralRadius V _ G₀ (Classical.decRel G₀.Adj) := hle

/-- **Main spectral Turán theorem for $K_k$-factors**: for integers `k ≥ 3` and `m ≥ 2 * k - 1`,
every graph `G` on `n = k * m` vertices containing no `K_k`-factor satisfies
`G.adjSpectralRadius ≤ (extremalGraph (k * m) k).adjSpectralRadius`. -/
theorem adjSpectralRadius_le_extremalGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ} (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m)
    (hcard : Fintype.card V = k * m) (hnofac : ¬ HasCliqueFactor G k) :
    G.adjSpectralRadius ≤ (extremalGraph (k * m) k).adjSpectralRadius := by
  classical
  obtain ⟨G₀, d₀, hG₀_nofac, hG₀_max⟩ := exists_extremal_graph_on_card hk (by omega) hcard
  let _ := d₀
  obtain ⟨e₀⟩ := iso_extremalGraph_of_maximal_not_hasCliqueFactor hk hm hcard hG₀_nofac hG₀_max
  calc G.adjSpectralRadius
      ≤ G₀.adjSpectralRadius := hG₀_max G hnofac
    _ = (extremalGraph (k * m) k).adjSpectralRadius := e₀.adjSpectralRadius_eq

/-- **Uniqueness of the extremal graph**: under the hypotheses of the main theorem, equality
`G.adjSpectralRadius = (extremalGraph (k * m) k).adjSpectralRadius` holds if and only if
`G` is isomorphic to `extremalGraph (k * m) k`. -/
theorem adjSpectralRadius_eq_extremalGraph_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ} (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m)
    (hcard : Fintype.card V = k * m) (hnofac : ¬ HasCliqueFactor G k) :
    G.adjSpectralRadius = (extremalGraph (k * m) k).adjSpectralRadius ↔
      Nonempty (G ≃g extremalGraph (k * m) k) := by
  constructor
  · intro heq
    refine iso_extremalGraph_of_maximal_not_hasCliqueFactor hk hm hcard hnofac ?_
    intro H dH hH
    calc H.adjSpectralRadius
        ≤ (extremalGraph (k * m) k).adjSpectralRadius :=
          adjSpectralRadius_le_extremalGraph hk hm hcard hH
      _ = G.adjSpectralRadius := heq.symm
  · rintro ⟨e⟩
    exact e.adjSpectralRadius_eq

/-- **Combined main theorem**: for integers `k ≥ 3` and `m ≥ 2 * k - 1`, every graph `G` on
`n = k * m` vertices containing no `K_k`-factor satisfies
`G.adjSpectralRadius ≤ (extremalGraph (k * m) k).adjSpectralRadius`, with equality if and only
if `G` is isomorphic to `extremalGraph (k * m) k`. -/
theorem adjSpectralRadius_le_and_eq_iff_extremalGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ} (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m)
    (hcard : Fintype.card V = k * m) (hnofac : ¬ HasCliqueFactor G k) :
    G.adjSpectralRadius ≤ (extremalGraph (k * m) k).adjSpectralRadius ∧
      (G.adjSpectralRadius = (extremalGraph (k * m) k).adjSpectralRadius ↔
        Nonempty (G ≃g extremalGraph (k * m) k)) :=
  ⟨adjSpectralRadius_le_extremalGraph hk hm hcard hnofac,
    adjSpectralRadius_eq_extremalGraph_iff hk hm hcard hnofac⟩

/-- Joint non-vacuity sanity check instantiating the main theorem on the concrete extremal
witness `extremalGraph 15 3` (`k = 3`, `m = 5`, `n = 15`). -/
theorem extremalGraph_15_3_extremal_witness :
    Fintype.card (Fin (3 - 2) ⊕ (Fin (15 - 3 + 1) ⊕ Fin 1)) = 3 * 5 ∧
      ¬ HasCliqueFactor (extremalGraph 15 3) 3 ∧
      (extremalGraph 15 3).adjSpectralRadius ≤ (extremalGraph (3 * 5) 3).adjSpectralRadius ∧
      ((extremalGraph 15 3).adjSpectralRadius = (extremalGraph (3 * 5) 3).adjSpectralRadius ↔
        Nonempty (extremalGraph 15 3 ≃g extremalGraph (3 * 5) 3)) := by
  have h15 : Fintype.card (Fin (3 - 2) ⊕ (Fin (15 - 3 + 1) ⊕ Fin 1)) = 3 * 5 := by
    simp
  have hnf : ¬ HasCliqueFactor (extremalGraph 15 3) 3 := extremalGraph_15_3_witness.2.2
  have hmain := adjSpectralRadius_le_and_eq_iff_extremalGraph (k := 3) (m := 5)
    (by omega) (by omega) h15 hnf
  exact ⟨h15, hnf, hmain⟩

end MainTheorem

/-! ### 3. Open Small-Order Spectral Extremal Problem -/

section OpenProblem

universe u

/-- **Open small-order spectral extremal problem**: for integers `k ≥ 3` and
`k ≤ m ≤ 2 * k - 2`, is `extremalGraph (k * m) k` the unique spectral extremal graph among all
`k * m`-vertex graphs containing no `K_k`-factor? -/
@[expose] def SmallOrderExtremalProblem : Prop :=
  ∀ (k m : ℕ), 3 ≤ k → k ≤ m → m ≤ 2 * k - 2 →
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = k * m → ¬ HasCliqueFactor G k →
        G.adjSpectralRadius ≤ (extremalGraph (k * m) k).adjSpectralRadius ∧
          (G.adjSpectralRadius = (extremalGraph (k * m) k).adjSpectralRadius ↔
            Nonempty (G ≃g extremalGraph (k * m) k))

/-- Definitional unfolding of `SmallOrderExtremalProblem`. -/
theorem smallOrderExtremalProblem_def :
    SmallOrderExtremalProblem.{u} =
      (∀ (k m : ℕ), 3 ≤ k → k ≤ m → m ≤ 2 * k - 2 →
        ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          Fintype.card V = k * m → ¬ HasCliqueFactor G k →
            G.adjSpectralRadius ≤ (extremalGraph (k * m) k).adjSpectralRadius ∧
              (G.adjSpectralRadius = (extremalGraph (k * m) k).adjSpectralRadius ↔
                Nonempty (G ≃g extremalGraph (k * m) k))) :=
  rfl

/-- Logical characterization of `SmallOrderExtremalProblem`. -/
@[simp, grind =]
theorem smallOrderExtremalProblem_iff :
    SmallOrderExtremalProblem.{u} ↔
      ∀ (k m : ℕ), 3 ≤ k → k ≤ m → m ≤ 2 * k - 2 →
        ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          Fintype.card V = k * m → ¬ HasCliqueFactor G k →
            G.adjSpectralRadius ≤ (extremalGraph (k * m) k).adjSpectralRadius ∧
              (G.adjSpectralRadius = (extremalGraph (k * m) k).adjSpectralRadius ↔
                Nonempty (G ≃g extremalGraph (k * m) k)) :=
  Iff.rfl

end OpenProblem

end Papers.arxiv_2609_21529
