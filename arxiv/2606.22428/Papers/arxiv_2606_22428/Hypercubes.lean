module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandra Tepeh, "On $k$-limited
   domination: complexity and Cartesian products", arXiv:2606.22428 (v2),
   https://arxiv.org/abs/2606.22428v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Hypercube
public import PaperLib.Combinatorics.Domination.Limited
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# `k`-Limited Domination on Prisms, Hypercubes, and Cartesian Product Problems

Formalization under standard Lean axioms of Sections 4.4 and 5 of Aleksandra Tepeh,
*On $k$-limited domination: complexity and Cartesian products*
(`k-limited-CP-1102026.tex`, `arXiv:2606.22428v2`):
degree-regularity reductions from `k`-limited domination to `(1, d - k)`-domination and
`SimpleGraph.totalDominationNumber` (via $\gamma_{1, 1} = \gamma_t$) on bipartite prisms,
exact evaluations of $\gamma_{d-1}^{\mathrm{L}}(Q_d)$ on the infinite hypercube families
$d = 2^r$ and $d = 2^r + 1$ together with $\gamma_1^{\mathrm{L}}(Q_d) = 2^{d-1}$ for all
$d \ge 1$, the strict sub-multiplicative witness $K_2 \mathbin{\square} K_{1,3}$ at $k = 2$, and
the open Cartesian product question for `1`-limited domination on connected graphs.

## Main declarations

- **Regular graphs and bipartite prisms**:
  `Papers.arxiv_2606_22428.proposition_d_regular`,
  `Papers.arxiv_2606_22428.theorem_prism_bipartite`,
  `Papers.arxiv_2606_22428.corollary_prism_regular`.
- **Hypercube evaluations**:
  `Papers.arxiv_2606_22428.corollary_total_hypercube`,
  `Papers.arxiv_2606_22428.corollary_hypercube_pow_two`,
  `Papers.arxiv_2606_22428.corollary_hypercube_pow_two_succ`,
  `Papers.arxiv_2606_22428.proposition_one_limited_hypercube`.
- **Conclusion counterexample and open `1`-limited Cartesian product problem**:
  `Papers.arxiv_2606_22428.example_k2_boxProd_k13`,
  `Papers.arxiv_2606_22428.BoxProdOneLimitedProblem`,
  `Papers.arxiv_2606_22428.boxProdOneLimitedProblem_def`,
  `Papers.arxiv_2606_22428.boxProdOneLimitedProblem_iff`,
  `Papers.arxiv_2606_22428.kLimitedDominationNumber_one_boxProd_of_boxProdOneLimitedProblem`,
  `Papers.arxiv_2606_22428.kLimitedDominationNumber_one_hypercubeGraph_boxProd`.

## Source correspondence

`k-limited-CP-1102026.tex` (`arXiv:2606.22428v2`; Section 4.4,
lines 1025–1073, and Section 5):
- `\label{d-regular}` (lines 1029–1033):
  `Papers.arxiv_2606_22428.proposition_d_regular`.
- Bipartite prism total domination theorem and regular bipartite prism corollary
  (lines 1035–1037):
  `Papers.arxiv_2606_22428.theorem_prism_bipartite`,
  `Papers.arxiv_2606_22428.corollary_prism_regular`.
- Hypercube prism corollary and exact $\gamma_{d-1}^{\mathrm{L}}(Q_d)$ values for $d = 2^r$ and
  $d = 2^r + 1$ (lines 1039–1049):
  `Papers.arxiv_2606_22428.corollary_total_hypercube`,
  `Papers.arxiv_2606_22428.corollary_hypercube_pow_two`,
  `Papers.arxiv_2606_22428.corollary_hypercube_pow_two_succ`.
- `\label{1Lkock}` (lines 1054–1073):
  `Papers.arxiv_2606_22428.proposition_one_limited_hypercube`.
- `\label{sec:conclusion}` ($K_2 \mathbin{\square} K_{1,3}$ strict upper-bound witness at line 1088
  and open `1`-limited Cartesian product problem at lines 1091–1098):
  `Papers.arxiv_2606_22428.example_k2_boxProd_k13`,
  `Papers.arxiv_2606_22428.BoxProdOneLimitedProblem`,
  `Papers.arxiv_2606_22428.boxProdOneLimitedProblem_def`,
  `Papers.arxiv_2606_22428.boxProdOneLimitedProblem_iff`,
  `Papers.arxiv_2606_22428.kLimitedDominationNumber_one_boxProd_of_boxProdOneLimitedProblem`,
  `Papers.arxiv_2606_22428.kLimitedDominationNumber_one_hypercubeGraph_boxProd`.
-/

public section

noncomputable abbrev _root_.SimpleGraph.totalDominationNumber
    {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  PaperLib.SimpleGraph.totalDominationNumber G

namespace Papers.arxiv_2606_22428

open SimpleGraph

universe u v

/-! ### 1. Regular-Graph Reduction and Bipartite Prisms -/

section RegularAndPrism

variable {V : Type*}

private lemma not_isIsolated_of_connected_of_two_le_card [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (v : V) :
    ¬ G.IsIsolated v := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact (hw rfl).elim
  | cons hadj _ => exact fun hiso ↦ hiso _ hadj

/-- In a finite connected `d`-regular graph `G` of order at least `3`, the `k`-limited domination
number coincides with the `(1, d - k)`-domination number for every integer `k` satisfying `1 ≤ k`
and `k < d`. -/
theorem proposition_d_regular [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {d k : ℕ}
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d)
    (hk1 : 1 ≤ k) (hkd : k < d) :
    G.kLimitedDominationNumber k = G.oneTDominationNumber (d - k) := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.sub_pos_of_lt hkd)) with ht1 | _
    · rw [← ht1]
      obtain ⟨D, hD, hcard⟩ := G.exists_isOneTDominatingSet_one_card_eq
        (not_isIsolated_of_connected_of_two_le_card hconn (Nat.le_of_succ_le hn))
      have hone : G.IsOneTDominatingSet (d - k) (D : Set V) := ht1 ▸ hD
      have hlim : G.IsKLimitedDominatingSet k (D : Set V) :=
        (hreg.isKLimitedDominatingSet_iff_isOneTDominatingSet
          (Nat.le_of_lt hkd) (D : Set V)).mpr hone
      exact (G.kLimitedDominationNumber_le_of_isKLimitedDominatingSet hlim).trans_eq hcard
    · have hdlt : d - k < d :=
        Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hk1) (Nat.le_of_lt hkd)) hk1
      have hdeg : ∀ v : V, d - k ≤ G.degree v :=
        fun v ↦ (Nat.le_of_lt hdlt).trans_eq (hreg v).symm
      obtain ⟨D, hD, hcard⟩ := G.exists_isOneTDominatingSet_card_eq_oneTDominationNumber hdeg
      have hlim : G.IsKLimitedDominatingSet k (D : Set V) :=
        (hreg.isKLimitedDominatingSet_iff_isOneTDominatingSet
          (Nat.le_of_lt hkd) (D : Set V)).mpr hD
      exact (G.kLimitedDominationNumber_le_of_isKLimitedDominatingSet hlim).trans_eq hcard
  · obtain ⟨D, hD, hcard⟩ := G.exists_isKLimitedDominatingSet_card_eq_kLimitedDominationNumber k
    have hone : G.IsOneTDominatingSet (d - k) (D : Set V) :=
      (hreg.isKLimitedDominatingSet_iff_isOneTDominatingSet
        (Nat.le_of_lt hkd) (D : Set V)).mp hD
    exact (G.oneTDominationNumber_le_of_isOneTDominatingSet hone).trans_eq hcard

/-- For every finite bipartite graph `G`, the total domination number of the prism `G □ K₂`
equals twice the domination number of `G`. -/
theorem theorem_prism_bipartite [Fintype V] {G : SimpleGraph V} (hG : G.IsBipartite) :
    (G □ (⊤ : SimpleGraph (Fin 2))).totalDominationNumber = 2 * G.dominationNumber := by
  change PaperLib.SimpleGraph.totalDominationNumber (G □ (⊤ : SimpleGraph (Fin 2))) =
    2 * G.dominationNumber
  rw [← oneTDominationNumber_one_eq_totalDominationNumber]
  exact hG.oneTDominationNumber_one_boxProd_top_fin_two

/-- For every finite connected `d`-regular bipartite graph `G`, the `d`-limited domination number
of the prism `G □ K₂` equals twice the domination number of `G`. -/
theorem corollary_prism_regular [Fintype V] {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ}
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree d) (hG : G.IsBipartite) :
    (G □ (⊤ : SimpleGraph (Fin 2))).kLimitedDominationNumber d = 2 * G.dominationNumber := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : Subsingleton V := ⟨fun u v ↦ by
      obtain ⟨p⟩ := hconn u v
      cases p with
      | nil => rfl
      | @cons _ w _ hadj _ =>
        have hcard0 : (G.neighborFinset u).card = 0 := by
          rw [G.card_neighborFinset_eq_degree u, hreg u]
        have hw : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr hadj
        simp [Finset.card_eq_zero.mp hcard0] at hw⟩
    have _ : Nonempty V := hconn.nonempty
    have hcardV : Fintype.card V = 1 :=
      le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hsub) Fintype.card_pos
    have hcardP : Fintype.card (V × Fin 2) = 2 := by
      rw [Fintype.card_prod, hcardV, Fintype.card_fin]
    have hdom1 : 1 ≤ G.dominationNumber := G.one_le_dominationNumber_of_nonempty
    have hdom2 : G.dominationNumber ≤ Fintype.card V := G.dominationNumber_le_card
    rw [kLimitedDominationNumber_zero, hcardP]
    omega
  · have hconnK2 : (⊤ : SimpleGraph (Fin 2)).Connected := connected_top
    have hconnP : (G □ (⊤ : SimpleGraph (Fin 2))).Connected := hconn.boxProd hconnK2
    have hnP : 3 ≤ Fintype.card (V × Fin 2) := by
      classical
      obtain ⟨v₀⟩ := hconn.nonempty
      have hsub : G.neighborFinset v₀ ⊆ Finset.univ.erase v₀ := fun u hu ↦
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v₀ u).mp hu).ne', Finset.mem_univ u⟩
      have hle : d ≤ Fintype.card V - 1 := by
        calc d = (G.neighborFinset v₀).card := by rw [G.card_neighborFinset_eq_degree v₀, hreg v₀]
          _ ≤ (Finset.univ.erase v₀).card := Finset.card_le_card hsub
          _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v₀),
              Finset.card_univ]
      have hvpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
      rw [Fintype.card_prod, Fintype.card_fin]
      omega
    have hregP : (G □ (⊤ : SimpleGraph (Fin 2))).IsRegularOfDegree (d + 1) := fun p ↦ by
      rw [degree_boxProd, hreg p.1]
      have htop : (⊤ : SimpleGraph (Fin 2)).degree p.2 = 1 := by simp
      omega
    rw [proposition_d_regular hconnP hnP hregP hd (Nat.lt_succ_self d),
      Nat.add_sub_cancel_left, oneTDominationNumber_one_eq_totalDominationNumber]
    exact theorem_prism_bipartite hG

end RegularAndPrism

/-! ### 2. `k`-Limited Domination on Hypercubes -/

section Hypercubes

/-- For every integer `1 ≤ d`, the `d`-limited domination number of `hypercubeGraph (d + 1)`
coincides with its total domination number and equals twice the domination number of
`hypercubeGraph d`. -/
theorem corollary_total_hypercube {d : ℕ} (hd : 1 ≤ d) :
    (hypercubeGraph (d + 1)).kLimitedDominationNumber d =
      (hypercubeGraph (d + 1)).totalDominationNumber ∧
    (hypercubeGraph (d + 1)).totalDominationNumber =
      2 * (hypercubeGraph d).dominationNumber := by
  refine ⟨?_, ?_⟩
  · have hn : 3 ≤ Fintype.card (Fin (d + 1) → Bool) := by
      have hpow : 2 ^ 2 ≤ 2 ^ (d + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hd)
      have hcard : Fintype.card (Fin (d + 1) → Bool) = 2 ^ (d + 1) := by
        simp [Fintype.card_pi]
      omega
    rw [proposition_d_regular (connected_hypercubeGraph (d + 1)) hn
      (isRegularOfDegree_hypercubeGraph (d + 1)) hd (Nat.lt_succ_self d),
      Nat.add_sub_cancel_left, oneTDominationNumber_one_eq_totalDominationNumber]
  · change PaperLib.SimpleGraph.totalDominationNumber (hypercubeGraph (d + 1)) =
      2 * (hypercubeGraph d).dominationNumber
    rw [← oneTDominationNumber_one_eq_totalDominationNumber,
      (hypercubeGraphSuccIsoBoxProdTopFinTwo d).oneTDominationNumber_eq 1,
      oneTDominationNumber_one_eq_totalDominationNumber]
    exact theorem_prism_bipartite (isBipartite_hypercubeGraph d)

/-- For every integer `1 ≤ r` and dimension `d = 2 ^ r`, the `(d - 1)`-limited domination number
of `hypercubeGraph d` equals `2 ^ (2 ^ r - r)`. -/
theorem corollary_hypercube_pow_two {r d : ℕ} (hr : 1 ≤ r) (hd : d = 2 ^ r) :
    (hypercubeGraph d).kLimitedDominationNumber (d - 1) = 2 ^ (2 ^ r - r) := by
  subst hd
  have h2 : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hm : 1 ≤ 2 ^ r - 1 := by omega
  have hsucc : 2 ^ r - 1 + 1 = 2 ^ r := by omega
  have htot := corollary_total_hypercube hm
  calc (hypercubeGraph (2 ^ r)).kLimitedDominationNumber (2 ^ r - 1)
      = (hypercubeGraph (2 ^ r - 1 + 1)).kLimitedDominationNumber (2 ^ r - 1) := by rw [hsucc]
    _ = 2 * (hypercubeGraph (2 ^ r - 1)).dominationNumber := htot.1.trans htot.2
    _ = 2 * 2 ^ (2 ^ r - r - 1) := by rw [dominationNumber_hypercubeGraph_pow_two_sub_one r hr]
    _ = 2 ^ (2 ^ r - r) := by
        rw [← pow_succ']
        congr 1
        have hlt := r.lt_two_pow_self
        omega

/-- For every integer `1 ≤ r` and dimension `d = 2 ^ r + 1`, the `(d - 1)`-limited domination
number of `hypercubeGraph d` equals `2 ^ (2 ^ r - r + 1)`. -/
theorem corollary_hypercube_pow_two_succ {r d : ℕ} (hr : 1 ≤ r) (hd : d = 2 ^ r + 1) :
    (hypercubeGraph d).kLimitedDominationNumber (d - 1) = 2 ^ (2 ^ r - r + 1) := by
  subst hd
  have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have htot := corollary_total_hypercube hpos
  rw [Nat.add_sub_cancel, htot.1, htot.2, dominationNumber_hypercubeGraph_pow_two r hr,
    ← pow_succ']

/-- For every integer `1 ≤ d`, the `1`-limited domination number of the `d`-dimensional hypercube
`hypercubeGraph d` equals `2 ^ (d - 1)`. -/
theorem proposition_one_limited_hypercube {d : ℕ} (hd : 1 ≤ d) :
    (hypercubeGraph d).kLimitedDominationNumber 1 = 2 ^ (d - 1) := by
  refine le_antisymm ?_ ?_
  · let i₀ : Fin d := ⟨0, hd⟩
    let D : Finset (Fin d → Bool) := Finset.univ.filter fun x ↦ x i₀ = false
    let D' : Finset (Fin d → Bool) := Finset.univ.filter fun x ↦ ¬ x i₀ = false
    have hlim : (hypercubeGraph d).IsKLimitedDominatingSet 1 (D : Set (Fin d → Bool)) := by
      rw [isKLimitedDominatingSet_coe_iff, isDominatingSet_iff]
      refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_⟩
      · have hy0 : y i₀ ≠ false := by simpa [D] using hy
        have hytrue : y i₀ = true := by cases hyi : y i₀ <;> simp_all
        let x : Fin d → Bool := Function.update y i₀ (!y i₀)
        have hxD : x ∈ (D : Set (Fin d → Bool)) := by
          simp [D, x, hytrue]
        exact ⟨x, hxD, hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i₀, rfl⟩⟩
      · have hx0 : x i₀ = false := (Finset.mem_filter.mp hx).2
        have hsub : (hypercubeGraph d).neighborFinset x \ D ⊆
            {Function.update x i₀ true} := by
          intro y hy
          obtain ⟨hyN, hyD⟩ := Finset.mem_sdiff.mp hy
          obtain ⟨i, rfl⟩ :=
            hypercubeGraph_adj_iff_exists_update_not.mp ((mem_neighborFinset _ _ _).mp hyN)
          by_cases hii₀ : i = i₀
          · subst hii₀
            simp [hx0]
          · exfalso
            apply hyD
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Function.update_of_ne
              (Ne.symm hii₀), hx0]⟩
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    have hbij : D.card = D'.card := by
      refine Finset.card_bij (fun x _ ↦ Function.update x i₀ (!x i₀))
        (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) (fun y hy ↦ ?_)
      · have hx0 : x i₀ = false := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hx0]⟩
      · ext j
        by_cases hji₀ : j = i₀
        · subst hji₀
          have hval := congrFun h i₀
          simp only [Function.update_self] at hval
          cases hx1 : x₁ i₀ <;> cases hx2 : x₂ i₀ <;> simp_all
        · have hval := congrFun h j
          simpa [Function.update_of_ne hji₀] using hval
      · have hy0 : ¬ y i₀ = false := (Finset.mem_filter.mp hy).2
        have hytrue : y i₀ = true := by cases hyi : y i₀ <;> simp_all
        refine ⟨Function.update y i₀ (!y i₀),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hytrue]⟩, ?_⟩
        ext j
        by_cases hji₀ : j = i₀
        · subst hji₀; simp
        · simp [Function.update_of_ne hji₀]
    have hsum : D.card + D'.card = 2 * 2 ^ (d - 1) := by
      rw [Finset.card_filter_add_card_filter_not]
      have huniv : (Finset.univ : Finset (Fin d → Bool)).card = 2 ^ d := by
        simp [Fintype.card_pi]
      rw [huniv]
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
    have hDcard : D.card = 2 ^ (d - 1) := by omega
    exact ((hypercubeGraph d).kLimitedDominationNumber_le_of_isKLimitedDominatingSet
      hlim).trans_eq hDcard
  · have hlb := (hypercubeGraph d).card_le_mul_kLimitedDominationNumber 1
    have hcard : Fintype.card (Fin d → Bool) = 2 * 2 ^ (d - 1) := by
      have hc : Fintype.card (Fin d → Bool) = 2 ^ d := by simp [Fintype.card_pi]
      rw [hc]
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
    rw [hcard] at hlb
    exact Nat.le_of_mul_le_mul_left hlb (by decide)

end Hypercubes

/-! ### 3. Strict Upper-Bound Counterexample for `k = 2` and Open `k = 1` Product Problem -/

section Conclusion

/-- On `K₂ □ K₁,₃`, the `2`-limited domination number equals `3`, strictly below the general
fiber-replication upper bound `min (γ₂^L(K₂) * |V(K₁,₃)|) (γ₂^L(K₁,₃) * |V(K₂)|) = 4`. -/
theorem example_k2_boxProd_k13 :
    ((⊤ : SimpleGraph (Fin 2)) □
      starGraph (none : Option (Fin 3))).kLimitedDominationNumber 2 = 3 ∧
    3 < min
      ((⊤ : SimpleGraph (Fin 2)).kLimitedDominationNumber 2 *
        Fintype.card (Option (Fin 3)))
      ((starGraph (none : Option (Fin 3))).kLimitedDominationNumber 2 *
        Fintype.card (Fin 2)) := by
  have hprod : ((⊤ : SimpleGraph (Fin 2)) □
      starGraph (none : Option (Fin 3))).kLimitedDominationNumber 2 = 3 := by
    refine le_antisymm ?_ ?_
    · let _ : DecidableRel ((⊤ : SimpleGraph (Fin 2)) □
          starGraph (none : Option (Fin 3))).Adj :=
        fun p q ↦ decidable_of_iff' _ boxProd_adj
      let W : Finset (Fin 2 × Option (Fin 3)) := {(0, some 0), (0, some 1), (1, some 2)}
      have hW : ((⊤ : SimpleGraph (Fin 2)) □
          starGraph (none : Option (Fin 3))).IsKLimitedDominatingSet 2
          (W : Set (Fin 2 × Option (Fin 3))) := by decide
      have hWcard : W.card = 3 := by decide
      exact (((⊤ : SimpleGraph (Fin 2)) □
        starGraph (none : Option (Fin 3))).kLimitedDominationNumber_le_of_isKLimitedDominatingSet
        hW).trans_eq hWcard
    · have hlb := ((⊤ : SimpleGraph (Fin 2)) □
        starGraph (none : Option (Fin 3))).card_le_mul_kLimitedDominationNumber 2
      have hcard : Fintype.card (Fin 2 × Option (Fin 3)) = 8 := by decide
      omega
  have hK2 : (⊤ : SimpleGraph (Fin 2)).kLimitedDominationNumber 2 = 1 := by
    refine le_antisymm ?_
      ((⊤ : SimpleGraph (Fin 2)).one_le_kLimitedDominationNumber_of_nonempty 2)
    let W : Finset (Fin 2) := {0}
    have hW : (⊤ : SimpleGraph (Fin 2)).IsKLimitedDominatingSet 2 (W : Set (Fin 2)) := by decide
    exact ((⊤ : SimpleGraph (Fin 2)).kLimitedDominationNumber_le_of_isKLimitedDominatingSet
      hW).trans_eq rfl
  have hK13 : (starGraph (none : Option (Fin 3))).kLimitedDominationNumber 2 = 2 := by
    refine le_antisymm ?_ ?_
    · let W : Finset (Option (Fin 3)) := {none, some 0}
      have hW : (starGraph (none : Option (Fin 3))).IsKLimitedDominatingSet 2
          (W : Set (Option (Fin 3))) := by decide
      have hWcard : W.card = 2 := by decide
      have hstar :=
        (starGraph (none : Option (Fin 3))).kLimitedDominationNumber_le_of_isKLimitedDominatingSet
          hW
      exact hstar.trans_eq hWcard
    · have hlb := (starGraph (none : Option (Fin 3))).card_le_mul_kLimitedDominationNumber 2
      have hcard : Fintype.card (Option (Fin 3)) = 4 := by decide
      omega
  refine ⟨hprod, ?_⟩
  have hc1 : Fintype.card (Option (Fin 3)) = 4 := by decide
  have hc2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [hK2, hK13, hc1, hc2]
  decide

/-- Open problem asking whether for all finite connected graphs `G` and `H`, the `1`-limited
domination number of their Cartesian product `G □ H` equals the fiber-replication upper bound
`min (γ₁^L(G) * |V(H)|) (γ₁^L(H) * |V(G)|)`. -/
def BoxProdOneLimitedProblem : Prop :=
  ∀ (V : Type u) (W : Type v) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    G.Connected → H.Connected →
      (G □ H).kLimitedDominationNumber 1 =
        min (G.kLimitedDominationNumber 1 * Fintype.card W)
          (H.kLimitedDominationNumber 1 * Fintype.card V)

/-- Definitional unfolding of `BoxProdOneLimitedProblem`. -/
theorem boxProdOneLimitedProblem_def :
    BoxProdOneLimitedProblem.{u, v} =
      ∀ (V : Type u) (W : Type v) [Fintype V] [Fintype W]
        (G : SimpleGraph V) (H : SimpleGraph W),
        G.Connected → H.Connected →
          (G □ H).kLimitedDominationNumber 1 =
            min (G.kLimitedDominationNumber 1 * Fintype.card W)
              (H.kLimitedDominationNumber 1 * Fintype.card V) := by
  rfl

/-- Logical equivalence unfolding `BoxProdOneLimitedProblem`. -/
@[grind =]
theorem boxProdOneLimitedProblem_iff :
    BoxProdOneLimitedProblem.{u, v} ↔
      ∀ (V : Type u) (W : Type v) [Fintype V] [Fintype W]
        (G : SimpleGraph V) (H : SimpleGraph W),
        G.Connected → H.Connected →
          (G □ H).kLimitedDominationNumber 1 =
            min (G.kLimitedDominationNumber 1 * Fintype.card W)
              (H.kLimitedDominationNumber 1 * Fintype.card V) := by
  rfl

/-- Conditional elimination of `BoxProdOneLimitedProblem` on any finite connected graphs `G` and
`H`. -/
theorem kLimitedDominationNumber_one_boxProd_of_boxProdOneLimitedProblem
    (hprob : BoxProdOneLimitedProblem.{u, v}) {V : Type u} {W : Type v}
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) :
    (G □ H).kLimitedDominationNumber 1 =
      min (G.kLimitedDominationNumber 1 * Fintype.card W)
        (H.kLimitedDominationNumber 1 * Fintype.card V) := by
  exact hprob V W G H hG hH

/-- Unconditional verification of the `BoxProdOneLimitedProblem` identity on every pair of
positive-dimensional hypercube graphs `hypercubeGraph m` and `hypercubeGraph n`. -/
theorem kLimitedDominationNumber_one_hypercubeGraph_boxProd {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (hypercubeGraph m □ hypercubeGraph n).kLimitedDominationNumber 1 =
      min ((hypercubeGraph m).kLimitedDominationNumber 1 * Fintype.card (Fin n → Bool))
        ((hypercubeGraph n).kLimitedDominationNumber 1 * Fintype.card (Fin m → Bool)) := by
  rw [← (hypercubeGraphAddIsoBoxProd m n).kLimitedDominationNumber_eq 1,
    proposition_one_limited_hypercube (by omega : 1 ≤ m + n),
    proposition_one_limited_hypercube hm,
    proposition_one_limited_hypercube hn]
  have hcm : Fintype.card (Fin m → Bool) = 2 ^ m := by simp [Fintype.card_pi]
  have hcn : Fintype.card (Fin n → Bool) = 2 ^ n := by simp [Fintype.card_pi]
  rw [hcm, hcn, ← pow_add, ← pow_add]
  have heq1 : m - 1 + n = m + n - 1 := by omega
  have heq2 : n - 1 + m = m + n - 1 := by omega
  rw [heq1, heq2, min_self]

end Conclusion

end Papers.arxiv_2606_22428
