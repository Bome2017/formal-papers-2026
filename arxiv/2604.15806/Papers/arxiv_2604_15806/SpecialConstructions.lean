module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ping Hu, Ting Lan, "On the Turán number of
   double stars", arXiv:2604.15806, https://arxiv.org/abs/2604.15806. Original paper copyright
   (c) 2026 Ping Hu, Ting Lan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15806.Defs
import PaperLib.Combinatorics.Ramsey.DoubleStar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Special Extremal Double-Star-Free Constructions $H_2$ and $H_3$

This module constructs the connected $S_{3,b}$-free graphs $H_2$ (of order $2b + 1$) and $H_3$
(of order $2b + 2$) for $b \ge 11$ from Ping Hu and Ting Lan, *On the Turán number of double
stars*, `arXiv:2604.15806`, and proves their degree distributions, induced subgraph structures,
connectedness, $S_{3,b}$-freeness, edge counts, and resulting Turán lower bounds under standard
Lean axioms.

## Source correspondence (`main0417.tex`)

* Section 3, Claim `\label{clm:n=2b+1}` and Figure `\label{fig:H2}` (`main0417.tex:456–625`):
  - Construction `graphH2 b` of order $2b + 1$ (`card_verts_graphH2`), with odd-$b$ ($K_{2,2}$)
    and even-$b$ ($K_{2,2}$ plus $C_6$) cross matchings, $H_2[V_2] \cong K_{b-1}$, and induced
    Harary subgraph on $\{v_1, \dots, v_{b-1}\}$.
  - Degree formulas, maximum degree $\Delta(H_2) = b + 1$, connectedness, $S_{3,b}$-freeness,
    exact edge count $e(H_2) = \lfloor (b(2b + 1) + 3) / 2 \rfloor$, and Turán lower bound
    `le_extremalNumber_two_b_add_one`.
* Section 3, Claim `\label{clm:n=2b+2}` and Figure `\label{fig:H3}` (`main0417.tex:648–795`):
  - Construction `graphH3 b` of order $2b + 2$ (`card_verts_graphH3`), pairing cross edges
    $v_i \sim u_{2i-1}, u_{2i}$ ($1 \le i \le \lfloor b / 2 \rfloor$), $H_3[V_2] \cong K_b$, and
    induced Harary subgraph on $\{v_1, \dots, v_{\lfloor b / 2 \rfloor}\}$.
  - Degree bounds, maximum degree $\Delta(H_3) = b + 1$, connectedness, $S_{3,b}$-freeness,
    exact edge count $e(H_3) = \lfloor (b(2b + 2) + 2 + \lfloor b / 2 \rfloor) / 2 \rfloor$, and
    Turán lower bound `le_extremalNumber_two_b_add_two`.
-/

public section

namespace Papers.arxiv_2604_15806

open SimpleGraph Finset

/-! ### 1. Shared Three-Part Graph Helpers -/

private lemma degree_eq_sum_three {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (G : SimpleGraph ((A ⊕ B) ⊕ C)) [DecidableRel G.Adj] (v : (A ⊕ B) ⊕ C) :
    G.degree v =
      (Finset.univ.filter fun x : A ↦ G.Adj v (.inl (.inl x))).card +
        (Finset.univ.filter fun y : B ↦ G.Adj v (.inl (.inr y))).card +
        (Finset.univ.filter fun z : C ↦ G.Adj v (.inr z)).card := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  have hnb : G.neighborFinset v = Finset.univ.filter (G.Adj v) := by
    ext w; simp [G.mem_neighborFinset]
  rw [hnb, card_eq_sum_ones, sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [← sum_filter, ← card_eq_sum_ones]

private lemma card_filter_ne {n : ℕ} (x : Fin n) :
    (Finset.univ.filter fun y : Fin n ↦ x ≠ y).card = n - 1 := by
  have h : (Finset.univ.filter fun y : Fin n ↦ x ≠ y) = Finset.univ.erase x := by
    ext y; simp [ne_comm]
  simp [h]

private lemma card_filter_univ_eq_two {α : Type*} [Fintype α] {P : α → Prop} [DecidablePred P]
    {a c : α} (hac : a ≠ c) (hiff : ∀ x, P x ↔ x = a ∨ x = c) :
    (Finset.univ.filter P).card = 2 := by
  classical
  have h : Finset.univ.filter P = {a, c} := by ext x; simp [hiff x]
  rw [h, card_pair hac]

private lemma degreeOn_image_eq {V α : Type*} [Fintype V] [DecidableEq V] [Fintype α]
    (G : SimpleGraph V) [DecidableRel G.Adj] {f : α → V} (hf : Function.Injective f) (u : V) :
    degreeOn G (Finset.univ.image f) u = (Finset.univ.filter fun a ↦ G.Adj u (f a)).card := by
  classical
  rw [degreeOn_eq_card_filter]
  have himg : (Finset.univ.image f).filter (G.Adj u) =
      (Finset.univ.filter fun a ↦ G.Adj u (f a)).image f := by
    ext v; simp only [mem_filter, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨⟨a, ha⟩, hadj⟩ ↦ ⟨a, ha ▸ hadj, ha⟩, fun ⟨a, hadj, ha⟩ ↦ ⟨⟨a, ha⟩, ha ▸ hadj⟩⟩
  rw [himg, card_image_of_injective _ hf]

private noncomputable def induceRangeIso {V α : Type*} (G : SimpleGraph V) (H : SimpleGraph α)
    {f : α → V} (hf : Function.Injective f) (hadj : ∀ a b, G.Adj (f a) (f b) ↔ H.Adj a b) :
    G.induce (Set.range f) ≃g H := by
  let e := (Equiv.ofInjective f hf).symm
  have hfe : ∀ x : Set.range f, f (e x) = x.1 := fun x ↦
    congrArg Subtype.val (e.symm_apply_apply x)
  exact { toEquiv := e, map_rel_iff' := fun {x y} ↦ by rw [← hadj, hfe x, hfe y]; rfl }

private lemma degree_inl_inl_of_adj {m s t : ℕ} {G : SimpleGraph ((Fin m ⊕ Fin s) ⊕ Fin t)}
    [DecidableRel G.Adj] (htop : ∀ x y, G.Adj (.inl (.inl x)) (.inl (.inl y)) ↔ x ≠ y)
    (hmid : ∀ x i, G.Adj (.inl (.inl x)) (.inl (.inr i)))
    (hbot : ∀ x j, ¬ G.Adj (.inl (.inl x)) (.inr j)) (x : Fin m) :
    G.degree (.inl (.inl x)) = m - 1 + s := by
  rw [degree_eq_sum_three]
  have h1 : (Finset.univ.filter fun y ↦ G.Adj (.inl (.inl x)) (.inl (.inl y))).card = m - 1 := by
    simp only [htop]; exact card_filter_ne x
  simp [h1, hmid, hbot]

private lemma degree_inl_inr_of_adj {m s d t : ℕ} {G : SimpleGraph ((Fin m ⊕ Fin s) ⊕ Fin t)}
    [DecidableRel G.Adj] (htop : ∀ i x, G.Adj (.inl (.inr i)) (.inl (.inl x)))
    (hmid : ∀ i j, G.Adj (.inl (.inr i)) (.inl (.inr j)) ↔ (hararyGraph d s).Adj i j)
    (i : Fin s) : G.degree (.inl (.inr i)) = m + (hararyGraph d s).degree i +
      (Finset.univ.filter fun j ↦ G.Adj (.inl (.inr i)) (.inr j)).card := by
  rw [degree_eq_sum_three]
  have h2 : (Finset.univ.filter fun j ↦ G.Adj (.inl (.inr i)) (.inl (.inr j))).card =
      (hararyGraph d s).degree i := by
    rw [← (hararyGraph d s).card_neighborFinset_eq_degree]; congr 1; ext j
    simp only [mem_filter, mem_univ, true_and, hmid, mem_neighborFinset]
  simp [htop, h2]

private lemma degree_inr_of_adj {m s t : ℕ} {G : SimpleGraph ((Fin m ⊕ Fin s) ⊕ Fin t)}
    [DecidableRel G.Adj] (htop : ∀ j x, ¬ G.Adj (.inr j) (.inl (.inl x)))
    (hbot : ∀ j k, G.Adj (.inr j) (.inr k) ↔ j ≠ k) (j : Fin t) :
    G.degree (.inr j) =
      (Finset.univ.filter fun i ↦ G.Adj (.inr j) (.inl (.inr i))).card + (t - 1) := by
  rw [degree_eq_sum_three]
  have h3 : (Finset.univ.filter fun k ↦ G.Adj (.inr j) (.inr k)).card = t - 1 := by
    simp only [hbot]; exact card_filter_ne j
  simp [htop, h3]

private lemma two_mul_card_edgeFinset_of_three {m s d t b : ℕ}
    {G : SimpleGraph ((Fin m ⊕ Fin s) ⊕ Fin t)} [DecidableRel G.Adj] (hds : d + 1 ≤ s)
    (htop : ∀ x, G.degree (.inl (.inl x)) = b + 1)
    (hmid : ∀ i, G.degree (.inl (.inr i)) = (m + 2) + (hararyGraph d s).degree i)
    (hbot : ∀ j, G.degree (.inr j) =
      (Finset.univ.filter fun i ↦ G.Adj (.inr j) (.inl (.inr i))).card + (t - 1))
    (hcross : ∀ i, (Finset.univ.filter fun j ↦ G.Adj (.inl (.inr i)) (.inr j)).card = 2) :
    2 * #G.edgeFinset =
      m * (b + 1) + (s * (m + 2) + 2 * (d * s / 2)) + (2 * s + t * (t - 1)) := by
  have hhand := G.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hhand
  have hs1 : ∑ x : Fin m, G.degree (.inl (.inl x)) = m * (b + 1) := by simp [htop]
  have hs2 : ∑ i : Fin s, G.degree (.inl (.inr i)) = s * (m + 2) + 2 * (d * s / 2) := by
    rw [sum_congr rfl fun i _ ↦ hmid i, sum_add_distrib,
      (hararyGraph d s).sum_degrees_eq_twice_card_edges,
      (isNearlyRegular_hararyGraph hds).card_edgeFinset]; simp
  have hs3 : ∑ j : Fin t, G.degree (.inr j) = 2 * s + t * (t - 1) := by
    have hc : (∑ j : Fin t, (Finset.univ.filter fun i ↦ G.Adj (.inr j) (.inl (.inr i))).card) =
        2 * s := by
      simp only [card_eq_sum_ones, sum_filter]; rw [sum_comm]
      have hrow : ∀ i : Fin s, (∑ j : Fin t, if G.Adj (.inr j) (.inl (.inr i)) then 1 else 0) =
          2 := fun i ↦ by
        rw [← sum_filter, ← card_eq_sum_ones]
        exact (congrArg Finset.card (by ext j; simp [G.adj_comm])).trans (hcross i)
      simp only [hrow, sum_const, card_univ, Fintype.card_fin]; ring
    rw [sum_congr rfl fun j _ ↦ hbot j, sum_add_distrib, hc]; simp
  omega

private lemma isRegular_of_iso_harary {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {d m : ℕ} (e : H ≃g hararyGraph d m) (hd : d + 1 ≤ m)
    (heven : Even (d * m)) : H.IsRegularOfDegree d := by
  have hnear := e.isNearlyRegular_iff.mpr (isNearlyRegular_hararyGraph hd)
  have hcard : Fintype.card W = m := Fintype.card_congr e.toEquiv |>.trans (Fintype.card_fin m)
  have hev : Even (d * Fintype.card W) := hcard ▸ heven
  rwa [isNearlyRegular_iff_even_or_odd, ite_eq_left_iff.mpr fun h ↦ absurd hev h] at hnear

private lemma card_degree_of_iso_harary {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {d m : ℕ} (e : H ≃g hararyGraph d m) (hd1 : 1 ≤ d) (hd : d + 1 ≤ m)
    (hnot : ¬ Even (d * m)) :
    (Finset.univ.filter fun w : W ↦ H.degree w = d).card = m - 1 ∧
      (Finset.univ.filter fun w : W ↦ H.degree w = d - 1).card = 1 := by
  classical
  have hcard : Fintype.card W = m := Fintype.card_congr e.toEquiv |>.trans (Fintype.card_fin m)
  have hnear := e.isNearlyRegular_iff.mpr (isNearlyRegular_hararyGraph hd)
  rw [isNearlyRegular_iff_even_or_odd,
    ite_eq_right_iff.mpr fun h ↦ (hnot (hcard ▸ h)).elim] at hnear
  obtain ⟨hdeg, hcard1⟩ := hnear
  have heq1 : (Finset.univ.filter fun w : W ↦ H.degree w = d - 1) =
      Finset.univ.filter fun w : W ↦ H.degree w + 1 = d := by
    ext w; simp only [mem_filter, mem_univ, true_and]; have := hdeg w; omega
  have heqr : (Finset.univ.filter fun w : W ↦ H.degree w = d) =
      Finset.univ \ Finset.univ.filter fun w : W ↦ H.degree w + 1 = d := by
    ext w; simp only [mem_filter, mem_sdiff, mem_univ, true_and]; have := hdeg w; omega
  rw [heq1, heqr, card_sdiff_of_subset (subset_univ _), card_univ, hcard, hcard1]
  exact ⟨rfl, rfl⟩

private lemma maxDegree_eq_of_three {m s t d : ℕ} {G : SimpleGraph ((Fin m ⊕ Fin s) ⊕ Fin t)}
    [DecidableRel G.Adj] (hm : 0 < m) (htop : ∀ x, G.degree (.inl (.inl x)) = d)
    (hmid : ∀ i, G.degree (.inl (.inr i)) ≤ d) (hbot : ∀ j, G.degree (.inr j) ≤ d) :
    G.maxDegree = d := by
  let v₀ : Fin m := ⟨0, hm⟩
  have : Nonempty ((Fin m ⊕ Fin s) ⊕ Fin t) := ⟨.inl (.inl v₀)⟩
  apply le_antisymm
  · obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex; rw [hu]
    rcases u with (x | i) | j; exacts [(htop x).le, hmid i, hbot j]
  · exact (htop v₀).symm.trans_le (G.degree_le_maxDegree (.inl (.inl v₀)))

private lemma connected_of_three {m s t : ℕ} {G : SimpleGraph ((Fin m ⊕ Fin s) ⊕ Fin t)}
    (hm : 0 < m) (hs : 0 < s) (ht : 0 < t)
    (htop : ∀ x y, x ≠ y → G.Adj (.inl (.inl x)) (.inl (.inl y)))
    (hmid : ∀ x i, G.Adj (.inl (.inl x)) (.inl (.inr i)))
    (hlink : G.Adj (.inl (.inr ⟨0, hs⟩)) (.inr ⟨0, ht⟩))
    (hbot : ∀ j k, j ≠ k → G.Adj (.inr j) (.inr k)) : G.Connected := by
  let v₀ : Fin m := ⟨0, hm⟩; let i₀ : Fin s := ⟨0, hs⟩; let j₀ : Fin t := ⟨0, ht⟩
  have : Nonempty ((Fin m ⊕ Fin s) ⊕ Fin t) := ⟨.inl (.inl v₀)⟩
  refine Connected.mk ?_
  have hreach : ∀ v, G.Reachable (.inl (.inl v₀)) v := by
    rintro ((x | i) | j)
    · by_cases hx : x = v₀; · subst hx; exact Reachable.refl _
      · exact (htop v₀ x (Ne.symm hx)).reachable
    · exact (hmid v₀ i).reachable
    · have h0 : G.Reachable (.inl (.inl v₀)) (.inr j₀) :=
        (hmid v₀ i₀).reachable.trans hlink.reachable
      by_cases hj : j = j₀; · subst hj; exact h0
      · exact h0.trans (hbot j₀ j (Ne.symm hj)).reachable
  exact fun u v ↦ (hreach u).symm.trans (hreach v)

private lemma free_doubleStar_three_sum {m s t b : ℕ}
    {G : SimpleGraph ((Fin m ⊕ Fin s) ⊕ Fin t)} [DecidableRel G.Adj] (hms : m + s = b + 2)
    (hno_top : ∀ x j, ¬ G.Adj (.inl (.inl x)) (.inr j))
    (hdeg_mid : ∀ i, G.degree (.inl (.inr i)) ≤ b) (hdeg_bot : ∀ j, G.degree (.inr j) ≤ b)
    (hcross : ∀ i, degreeOn G (Finset.univ.image Sum.inr) (.inl (.inr i)) ≤ 2) :
    (doubleStar 3 b).Free G := by
  rw [SimpleGraph.Free, doubleStar_isContained_iff_exists_adj_degree_card_union]
  rintro ⟨u, v, hadj, _, hdv, hunion⟩
  rcases v with (x | i) | j
  · rcases u with w | j
    · let V₁ : Finset ((Fin m ⊕ Fin s) ⊕ Fin t) := Finset.univ.image Sum.inl
      have hsub : G.neighborFinset (.inl w) ∪ G.neighborFinset (.inl (.inl x)) ⊆
          V₁ ∪ (G.neighborFinset (.inl w) ∩ Finset.univ.image Sum.inr) := fun z hz ↦ by
        rcases z with w' | k
        · exact mem_union_left _ (mem_image_of_mem _ (mem_univ w'))
        · rcases mem_union.mp hz with hzw | hzx
          · exact mem_union_right _ (mem_inter.mpr ⟨hzw, mem_image_of_mem _ (mem_univ k)⟩)
          · exact False.elim (hno_top x k ((G.mem_neighborFinset _ _).mp hzx))
      have hle := (card_le_card hsub).trans (card_union_le _ _)
      have hV₁ : V₁.card = b + 2 := by
        rw [card_image_of_injective _ Sum.inl_injective, card_univ]; simp [hms]
      have hcw : degreeOn G (Finset.univ.image Sum.inr) (.inl w) ≤ 2 := by
        rcases w with y | i
        · rw [degreeOn_image_eq _ Sum.inr_injective,
            show (Finset.univ.filter fun k ↦ G.Adj (.inl (.inl y)) (.inr k)) = ∅ from
              filter_eq_empty_iff.mpr fun k _ ↦ hno_top y k, card_empty]; omega
        · exact hcross i
      rw [← degreeOn_apply, hV₁] at hle; omega
    · exact False.elim (hno_top x j hadj.symm)
  · have := hdeg_mid i; omega
  · have := hdeg_bot j; omega

/-! ### 2. Construction $H_2$ on $2b + 1$ Vertices -/

/-- The special $(2b + 1)$-vertex graph $H_2$ on `(Fin 3 ⊕ Fin (b - 1)) ⊕ Fin (b - 1)`, where
`Fin 3` represents $\{v_0, v_b, v_{b+1}\}$, the left `Fin (b - 1)` carries
`hararyGraph (b - 5) (b - 1)`, and the right `Fin (b - 1)` represents $V_2 \cong K_{b-1}$. -/
def graphH2 (b : ℕ) : SimpleGraph ((Fin 3 ⊕ Fin (b - 1)) ⊕ Fin (b - 1)) where
  Adj u v := match u, v with
    | .inl (.inl x), .inl (.inl y) => x ≠ y
    | .inl (.inl _), .inl (.inr _) | .inl (.inr _), .inl (.inl _) => True
    | .inl (.inl _), .inr _ | .inr _, .inl (.inl _) => False
    | .inl (.inr i), .inl (.inr j) => (hararyGraph (b - 5) (b - 1)).Adj i j
    | .inl (.inr i), .inr j | .inr j, .inl (.inr i) =>
        if Even b then (i.1 < b - 4 ∧ j.1 < b - 4 ∧ i.1 / 2 = j.1 / 2) ∨
          (b - 4 ≤ i.1 ∧ b - 4 ≤ j.1 ∧ i.1 + j.1 ≠ 2 * b - 6) else i.1 / 2 = j.1 / 2
    | .inr j, .inr k => j ≠ k
  symm := ⟨fun u v huv ↦ by
    rcases u with (x | i) | j <;> rcases v with (y | i') | j' <;>
      first | exact huv.symm | exact huv⟩
  loopless := ⟨by rintro ((x | i) | j); exacts [fun h ↦ h rfl,
    (hararyGraph (b - 5) (b - 1)).loopless.irrefl i, fun h ↦ h rfl]⟩

/-- Unapplied definitional characterization of `(graphH2 b).Adj`. -/
theorem graphH2_def (b : ℕ) : (graphH2 b).Adj = fun u v ↦ match u, v with
    | .inl (.inl x), .inl (.inl y) => x ≠ y
    | .inl (.inl _), .inl (.inr _) | .inl (.inr _), .inl (.inl _) => True
    | .inl (.inl _), .inr _ | .inr _, .inl (.inl _) => False
    | .inl (.inr i), .inl (.inr j) => (hararyGraph (b - 5) (b - 1)).Adj i j
    | .inl (.inr i), .inr j | .inr j, .inl (.inr i) =>
        if Even b then (i.1 < b - 4 ∧ j.1 < b - 4 ∧ i.1 / 2 = j.1 / 2) ∨
          (b - 4 ≤ i.1 ∧ b - 4 ≤ j.1 ∧ i.1 + j.1 ≠ 2 * b - 6) else i.1 / 2 = j.1 / 2
    | .inr j, .inr k => j ≠ k := by rfl

/-- Decidable adjacency for `graphH2 b`. -/
instance instDecidableRelGraphH2Adj (b : ℕ) : DecidableRel (graphH2 b).Adj := by
  rw [graphH2_def]; intro u v
  rcases u with (x | i) | j <;> rcases v with (y | i') | j' <;> dsimp <;> infer_instance

/-- Adjacency within `Fin 3` in `graphH2 b`. -/
@[simp] theorem graphH2_adj_inl_inl {b : ℕ} {x y : Fin 3} :
    (graphH2 b).Adj (.inl (.inl x)) (.inl (.inl y)) ↔ x ≠ y := by rfl

/-- Adjacency from `Fin 3` to middle vertices in `graphH2 b`. -/
@[simp] theorem graphH2_adj_inl_inl_inl_inr (b : ℕ) (x : Fin 3) (i : Fin (b - 1)) :
    (graphH2 b).Adj (.inl (.inl x)) (.inl (.inr i)) := trivial

/-- Adjacency from middle vertices to `Fin 3` in `graphH2 b`. -/
@[simp] theorem graphH2_adj_inl_inr_inl_inl (b : ℕ) (i : Fin (b - 1)) (x : Fin 3) :
    (graphH2 b).Adj (.inl (.inr i)) (.inl (.inl x)) := trivial

/-- Absence of edges from `Fin 3` to $V_2$ in `graphH2 b`. -/
@[simp] theorem not_graphH2_adj_inl_inl_inr (b : ℕ) (x : Fin 3) (j : Fin (b - 1)) :
    ¬ (graphH2 b).Adj (.inl (.inl x)) (.inr j) := id

/-- Absence of edges from $V_2$ to `Fin 3` in `graphH2 b`. -/
@[simp] theorem not_graphH2_adj_inr_inl_inl (b : ℕ) (j : Fin (b - 1)) (x : Fin 3) :
    ¬ (graphH2 b).Adj (.inr j) (.inl (.inl x)) := id

/-- Adjacency between middle vertices in `graphH2 b` follows `hararyGraph (b - 5) (b - 1)`. -/
theorem graphH2_adj_inl_inr {b : ℕ} {i j : Fin (b - 1)} :
    (graphH2 b).Adj (.inl (.inr i)) (.inl (.inr j)) ↔
      (hararyGraph (b - 5) (b - 1)).Adj i j := by rfl

/-- Cross-edge adjacency from middle vertices to $V_2$ in `graphH2 b`. -/
@[simp] theorem graphH2_adj_inl_inr_inr {b : ℕ} {i j : Fin (b - 1)} :
    (graphH2 b).Adj (.inl (.inr i)) (.inr j) ↔
      if Even b then
        (i.1 < b - 4 ∧ j.1 < b - 4 ∧ i.1 / 2 = j.1 / 2) ∨
          (b - 4 ≤ i.1 ∧ b - 4 ≤ j.1 ∧ i.1 + j.1 ≠ 2 * b - 6)
      else i.1 / 2 = j.1 / 2 := by rfl

/-- Cross-edge adjacency from $V_2$ to middle vertices in `graphH2 b`. -/
@[simp] theorem graphH2_adj_inr_inl_inr {b : ℕ} {j i : Fin (b - 1)} :
    (graphH2 b).Adj (.inr j) (.inl (.inr i)) ↔
      if Even b then
        (i.1 < b - 4 ∧ j.1 < b - 4 ∧ i.1 / 2 = j.1 / 2) ∨
          (b - 4 ≤ i.1 ∧ b - 4 ≤ j.1 ∧ i.1 + j.1 ≠ 2 * b - 6)
      else i.1 / 2 = j.1 / 2 := by rfl

/-- Adjacency within $V_2$ in `graphH2 b` forms $K_{b-1}$. -/
@[simp] theorem graphH2_adj_inr {b : ℕ} {j k : Fin (b - 1)} :
    (graphH2 b).Adj (.inr j) (.inr k) ↔ j ≠ k := by rfl

/-- Vertex count of `graphH2 b` for $b \ge 11$. -/
theorem card_verts_graphH2 {b : ℕ} (hb : 11 ≤ b) :
    Fintype.card ((Fin 3 ⊕ Fin (b - 1)) ⊕ Fin (b - 1)) = 2 * b + 1 := by simp; omega

private lemma card_cross_graphH2_mid {b : ℕ} (hb : 11 ≤ b) (i : Fin (b - 1)) :
    (Finset.univ.filter fun j : Fin (b - 1) ↦ (graphH2 b).Adj (.inl (.inr i)) (.inr j)).card =
      2 := by
  by_cases heven : Even b
  · have hb2 : b % 2 = 0 := Nat.even_iff.mp heven
    have hpair (p q : ℕ) (hp : p < b - 1) (hq : q < b - 1) (hpq : p ≠ q)
        (hiff : ∀ j : Fin (b - 1), (graphH2 b).Adj (.inl (.inr i)) (.inr j) ↔
          j.1 = p ∨ j.1 = q) : (Finset.univ.filter fun j : Fin (b - 1) ↦
            (graphH2 b).Adj (.inl (.inr i)) (.inr j)).card = 2 :=
      card_filter_univ_eq_two (a := ⟨p, hp⟩) (c := ⟨q, hq⟩) (by simp [Fin.ext_iff, hpq])
        fun j ↦ by simp [Fin.ext_iff, hiff j]
    by_cases hi : i.1 < b - 4
    · exact hpair (2 * (i.1 / 2)) (2 * (i.1 / 2) + 1) (by omega) (by omega) (by omega) fun j ↦ by
        simp only [graphH2_adj_inl_inr_inr, heven, ↓reduceIte]; omega
    · rcases (by omega : i.1 = b - 4 ∨ i.1 = b - 3 ∨ i.1 = b - 2) with hi4 | hi3 | hi2
      · exact hpair (b - 4) (b - 3) (by omega) (by omega) (by omega) fun j ↦ by
          simp only [graphH2_adj_inl_inr_inr, heven, ↓reduceIte]; omega
      · exact hpair (b - 4) (b - 2) (by omega) (by omega) (by omega) fun j ↦ by
          simp only [graphH2_adj_inl_inr_inr, heven, ↓reduceIte]; omega
      · exact hpair (b - 3) (b - 2) (by omega) (by omega) (by omega) fun j ↦ by
          simp only [graphH2_adj_inl_inr_inr, heven, ↓reduceIte]; omega
  · have hb2 : b % 2 = 1 := by rw [Nat.even_iff] at heven; omega
    refine card_filter_univ_eq_two (a := ⟨2 * (i.1 / 2), by omega⟩)
      (c := ⟨2 * (i.1 / 2) + 1, by omega⟩) (by simp [Fin.ext_iff]) fun j ↦ ?_
    simp only [graphH2_adj_inl_inr_inr, heven, ↓reduceIte, Fin.ext_iff]; omega

private lemma card_cross_graphH2_bot {b : ℕ} (hb : 11 ≤ b) (j : Fin (b - 1)) :
    (Finset.univ.filter fun i : Fin (b - 1) ↦ (graphH2 b).Adj (.inr j) (.inl (.inr i))).card =
      2 := by
  have hsymm : (Finset.univ.filter fun i : Fin (b - 1) ↦
      (graphH2 b).Adj (.inr j) (.inl (.inr i))) =
      Finset.univ.filter fun i : Fin (b - 1) ↦ (graphH2 b).Adj (.inl (.inr j)) (.inr i) := by
    ext i; simp only [mem_filter, mem_univ, true_and, graphH2_adj_inr_inl_inr,
      graphH2_adj_inl_inr_inr]; split_ifs <;> omega
  rw [hsymm, card_cross_graphH2_mid hb j]

/-- Each middle vertex $v_i$ ($1 \le i \le b - 1$) has exact degree $2$ into $V_2$ in
`graphH2 b`. -/
theorem degreeOn_v2_graphH2_mid {b : ℕ} (hb : 11 ≤ b) (i : Fin (b - 1)) :
    degreeOn (graphH2 b) (Finset.univ.image Sum.inr) (.inl (.inr i)) = 2 := by
  rw [degreeOn_image_eq _ Sum.inr_injective, card_cross_graphH2_mid hb i]

/-- Each vertex in `Fin 3` ($\{v_0, v_b, v_{b+1}\}$) has degree $b + 1$ in `graphH2 b`. -/
theorem degree_graphH2_top {b : ℕ} (hb : 11 ≤ b) (x : Fin 3) :
    (graphH2 b).degree (.inl (.inl x)) = b + 1 := by
  have := degree_inl_inl_of_adj (G := graphH2 b) (fun _ _ ↦ graphH2_adj_inl_inl)
    (graphH2_adj_inl_inl_inl_inr b) (not_graphH2_adj_inl_inl_inr b) x; omega

private lemma degree_graphH2_mid_eq {b : ℕ} (hb : 11 ≤ b) (i : Fin (b - 1)) :
    (graphH2 b).degree (.inl (.inr i)) = 5 + (hararyGraph (b - 5) (b - 1)).degree i := by
  have h := degree_inl_inr_of_adj (G := graphH2 b) (graphH2_adj_inl_inr_inl_inl b)
    (fun _ _ ↦ graphH2_adj_inl_inr) i
  rw [h, card_cross_graphH2_mid hb i]; omega

/-- Every middle vertex $v_i$ ($1 \le i \le b - 1$) has degree at most $b$ in `graphH2 b`. -/
theorem degree_graphH2_mid_le {b : ℕ} (hb : 11 ≤ b) (i : Fin (b - 1)) :
    (graphH2 b).degree (.inl (.inr i)) ≤ b := by
  rw [degree_graphH2_mid_eq hb i]
  have := (isNearlyRegular_hararyGraph (d := b - 5) (m := b - 1) (by omega)).degree_le i; omega

/-- Every vertex $u_j \in V_2$ has exact degree $b$ in `graphH2 b`. -/
theorem degree_graphH2_bot {b : ℕ} (hb : 11 ≤ b) (j : Fin (b - 1)) :
    (graphH2 b).degree (.inr j) = b := by
  rw [degree_inr_of_adj (not_graphH2_adj_inr_inl_inl b) (fun _ _ ↦ graphH2_adj_inr) j,
    card_cross_graphH2_bot hb j]; omega

/-- Induced subgraph isomorphism $H_2[V_2] \cong K_{b-1}$. -/
noncomputable def graphH2InduceV2Iso (b : ℕ) :
    (graphH2 b).induce (Set.range Sum.inr) ≃g (⊤ : SimpleGraph (Fin (b - 1))) :=
  induceRangeIso (graphH2 b) ⊤ Sum.inr_injective fun _ _ ↦ by simp

/-- Induced subgraph isomorphism between $H_2[\{v_1, \dots, v_{b-1}\}]$ and
`hararyGraph (b - 5) (b - 1)`. -/
noncomputable def graphH2InduceMidIso (b : ℕ) :
    (graphH2 b).induce (Set.range (Sum.inl ∘ Sum.inr)) ≃g hararyGraph (b - 5) (b - 1) :=
  induceRangeIso (graphH2 b) (hararyGraph (b - 5) (b - 1))
    (Sum.inl_injective.comp Sum.inr_injective) fun _ _ ↦ graphH2_adj_inl_inr

/-- $H_2[\{v_1, \dots, v_{b-1}\}]$ is nearly $(b - 5)$-regular for $b \ge 11$. -/
theorem isNearlyRegular_induce_mid_graphH2 {b : ℕ} (hb : 11 ≤ b) :
    ((graphH2 b).induce (Set.range (Sum.inl ∘ Sum.inr))).IsNearlyRegular (b - 5) :=
  (graphH2InduceMidIso b).isNearlyRegular_iff.mpr (isNearlyRegular_hararyGraph (by omega))

/-- When $b$ is odd, $H_2[\{v_1, \dots, v_{b-1}\}]$ is $(b - 5)$-regular. -/
theorem isRegularOfDegree_induce_mid_graphH2_of_odd {b : ℕ} (hb : 11 ≤ b) (hodd : Odd b) :
    ((graphH2 b).induce (Set.range (Sum.inl ∘ Sum.inr))).IsRegularOfDegree (b - 5) :=
  isRegular_of_iso_harary (graphH2InduceMidIso b) (by omega)
    (by rcases hodd with ⟨k, rfl⟩; exact Even.mul_right ⟨k - 2, by omega⟩ _)

/-- When $b$ is even, $H_2[\{v_1, \dots, v_{b-1}\}]$ has $b - 2$ vertices of degree $b - 5$ and
one vertex of degree $b - 6$. -/
theorem card_degree_induce_mid_graphH2_of_even {b : ℕ} (hb : 11 ≤ b) (heven : Even b) :
    let H := (graphH2 b).induce (Set.range (Sum.inl ∘ Sum.inr));
    (Finset.univ.filter fun w ↦ H.degree w = b - 5).card = b - 2 ∧
      (Finset.univ.filter fun w ↦ H.degree w = b - 6).card = 1 := by
  have hnot : ¬ Even ((b - 5) * (b - 1)) := by
    rw [Nat.even_iff]; rcases heven with ⟨k, rfl⟩
    rw [Nat.mul_mod, show (k + k - 5) % 2 = 1 by omega, show (k + k - 1) % 2 = 1 by omega]; decide
  have hdeg := card_degree_of_iso_harary (graphH2InduceMidIso b) (by omega) (by omega) hnot
  dsimp only
  rwa [show b - 1 - 1 = b - 2 by omega, show b - 5 - 1 = b - 6 by omega] at hdeg

/-- Maximum degree of `graphH2 b` for $b \ge 11$. -/
theorem maxDegree_graphH2 {b : ℕ} (hb : 11 ≤ b) : (graphH2 b).maxDegree = b + 1 :=
  maxDegree_eq_of_three (by omega) (degree_graphH2_top hb)
    (fun i ↦ (degree_graphH2_mid_le hb i).trans (Nat.le_succ b))
    (fun j ↦ (degree_graphH2_bot hb j).le.trans (Nat.le_succ b))

/-- Connectedness of `graphH2 b` for $b \ge 11$. -/
theorem connected_graphH2 {b : ℕ} (hb : 11 ≤ b) : (graphH2 b).Connected :=
  connected_of_three (by omega) (by omega) (by omega) (fun _ _ h ↦ h)
    (graphH2_adj_inl_inl_inl_inr b) (by
      simp only [graphH2_adj_inl_inr_inr]
      by_cases h : Even b
      · simp [h]; omega
      · simp [h]) (fun _ _ h ↦ h)

/-- `graphH2 b` is `(doubleStar 3 b)`-free for $b \ge 11$. -/
theorem free_doubleStar_graphH2 {b : ℕ} (hb : 11 ≤ b) : (doubleStar 3 b).Free (graphH2 b) :=
  free_doubleStar_three_sum (by omega) (not_graphH2_adj_inl_inl_inr b)
    (degree_graphH2_mid_le hb) (fun j ↦ (degree_graphH2_bot hb j).le)
    (fun i ↦ (degreeOn_v2_graphH2_mid hb i).le)

/-- Exact edge count of `graphH2 b` for $b \ge 11$. -/
theorem card_edgeFinset_graphH2 {b : ℕ} (hb : 11 ≤ b) :
    #(graphH2 b).edgeFinset = (b * (2 * b + 1) + 3) / 2 := by
  have h2 := two_mul_card_edgeFinset_of_three (G := graphH2 b) (d := b - 5) (b := b) (by omega)
    (degree_graphH2_top hb) (degree_graphH2_mid_eq hb)
    (degree_inr_of_adj (not_graphH2_adj_inr_inl_inl b) fun _ _ ↦ graphH2_adj_inr)
    (card_cross_graphH2_mid hb)
  have hpoly : 3 * (b + 1) + (b - 1) * (3 + 2) + (b - 5) * (b - 1) +
      (2 * (b - 1) + (b - 1) * (b - 1 - 1)) = b * (2 * b + 1) + 3 := by
    zify [show 1 ≤ b by omega, show 1 ≤ b - 1 by omega, show 5 ≤ b by omega]; ring
  omega

/-- Partitioned edge-count identity for `graphH2 b`. -/
theorem card_edgeFinset_graphH2_eq_add {b : ℕ} (hb : 11 ≤ b) :
    #(graphH2 b).edgeFinset =
      ((b + 2) * (b + 1) + b - 1) / 2 + (b - 1) * (b - 2) / 2 := by
  rw [card_edgeFinset_graphH2 hb]
  have heven : (b - 1) * (b - 2) % 2 = 0 := by
    rw [show b - 1 = (b - 2) + 1 by omega, mul_comm]
    exact Nat.even_iff.mp (Nat.even_mul_succ_self (b - 2))
  have hpoly : ((b + 2) * (b + 1) + b - 1) + (b - 1) * (b - 2) = b * (2 * b + 1) + 3 := by
    zify [show 1 ≤ (b + 2) * (b + 1) + b by omega, show 1 ≤ b by omega, show 2 ≤ b by omega]; ring
  omega

/-- Lower bound $\lfloor (b(2b + 1) + 3) / 2 \rfloor \le \mathrm{ex}(2b + 1, S_{3,b})$ for
$b \ge 11$ witnessed by `graphH2 b`. -/
theorem le_extremalNumber_two_b_add_one {b : ℕ} (hb : 11 ≤ b) :
    (b * (2 * b + 1) + 3) / 2 ≤ extremalNumber (2 * b + 1) (doubleStar 3 b) := by
  have h := card_edgeFinset_le_extremalNumber (free_doubleStar_graphH2 hb)
  rwa [card_verts_graphH2 hb, card_edgeFinset_graphH2 hb] at h

/-! ### 3. Construction $H_3$ on $2b + 2$ Vertices -/

/-- The special $(2b + 2)$-vertex graph $H_3$ on
`(Fin (b + 2 - b / 2) ⊕ Fin (b / 2)) ⊕ Fin b`, where `Fin (b + 2 - b / 2)` represents
$\{v_0, v_{\lfloor b/2 \rfloor + 1}, \dots, v_{b+1}\}$, `Fin (b / 2)` carries
`hararyGraph (b / 2 - 4) (b / 2)`, and `Fin b` represents $V_2 \cong K_b$. -/
def graphH3 (b : ℕ) : SimpleGraph ((Fin (b + 2 - b / 2) ⊕ Fin (b / 2)) ⊕ Fin b) where
  Adj u v := match u, v with
    | .inl (.inl x), .inl (.inl y) => x ≠ y
    | .inl (.inl _), .inl (.inr _) | .inl (.inr _), .inl (.inl _) => True
    | .inl (.inl _), .inr _ | .inr _, .inl (.inl _) => False
    | .inl (.inr i), .inl (.inr j) => (hararyGraph (b / 2 - 4) (b / 2)).Adj i j
    | .inl (.inr i), .inr j | .inr j, .inl (.inr i) => j.1 = 2 * i.1 ∨ j.1 = 2 * i.1 + 1
    | .inr j, .inr k => j ≠ k
  symm := ⟨fun u v huv ↦ by
    rcases u with (x | i) | j <;> rcases v with (y | i') | j' <;>
      first | exact huv.symm | exact huv⟩
  loopless := ⟨by rintro ((x | i) | j); exacts [fun h ↦ h rfl,
    (hararyGraph (b / 2 - 4) (b / 2)).loopless.irrefl i, fun h ↦ h rfl]⟩

/-- Unapplied definitional characterization of `(graphH3 b).Adj`. -/
theorem graphH3_def (b : ℕ) : (graphH3 b).Adj = fun u v ↦ match u, v with
    | .inl (.inl x), .inl (.inl y) => x ≠ y
    | .inl (.inl _), .inl (.inr _) | .inl (.inr _), .inl (.inl _) => True
    | .inl (.inl _), .inr _ | .inr _, .inl (.inl _) => False
    | .inl (.inr i), .inl (.inr j) => (hararyGraph (b / 2 - 4) (b / 2)).Adj i j
    | .inl (.inr i), .inr j | .inr j, .inl (.inr i) => j.1 = 2 * i.1 ∨ j.1 = 2 * i.1 + 1
    | .inr j, .inr k => j ≠ k := by rfl

/-- Decidable adjacency for `graphH3 b`. -/
instance instDecidableRelGraphH3Adj (b : ℕ) : DecidableRel (graphH3 b).Adj := by
  rw [graphH3_def]; intro u v
  rcases u with (x | i) | j <;> rcases v with (y | i') | j' <;> dsimp <;> infer_instance

/-- Adjacency within `Fin (b + 2 - b / 2)` in `graphH3 b`. -/
@[simp] theorem graphH3_adj_inl_inl {b : ℕ} {x y : Fin (b + 2 - b / 2)} :
    (graphH3 b).Adj (.inl (.inl x)) (.inl (.inl y)) ↔ x ≠ y := by rfl

/-- Adjacency from `Fin (b + 2 - b / 2)` to middle vertices in `graphH3 b`. -/
@[simp] theorem graphH3_adj_inl_inl_inl_inr (b : ℕ) (x : Fin (b + 2 - b / 2)) (i : Fin (b / 2)) :
    (graphH3 b).Adj (.inl (.inl x)) (.inl (.inr i)) := trivial

/-- Adjacency from middle vertices to `Fin (b + 2 - b / 2)` in `graphH3 b`. -/
@[simp] theorem graphH3_adj_inl_inr_inl_inl (b : ℕ) (i : Fin (b / 2)) (x : Fin (b + 2 - b / 2)) :
    (graphH3 b).Adj (.inl (.inr i)) (.inl (.inl x)) := trivial

/-- Absence of edges from `Fin (b + 2 - b / 2)` to $V_2$ in `graphH3 b`. -/
@[simp] theorem not_graphH3_adj_inl_inl_inr (b : ℕ) (x : Fin (b + 2 - b / 2)) (j : Fin b) :
    ¬ (graphH3 b).Adj (.inl (.inl x)) (.inr j) := id

/-- Absence of edges from $V_2$ to `Fin (b + 2 - b / 2)` in `graphH3 b`. -/
@[simp] theorem not_graphH3_adj_inr_inl_inl (b : ℕ) (j : Fin b) (x : Fin (b + 2 - b / 2)) :
    ¬ (graphH3 b).Adj (.inr j) (.inl (.inl x)) := id

/-- Adjacency between middle vertices in `graphH3 b` follows `hararyGraph (b / 2 - 4) (b / 2)`. -/
theorem graphH3_adj_inl_inr {b : ℕ} {i j : Fin (b / 2)} :
    (graphH3 b).Adj (.inl (.inr i)) (.inl (.inr j)) ↔
      (hararyGraph (b / 2 - 4) (b / 2)).Adj i j := by rfl

/-- Cross-edge adjacency from middle vertices to $V_2$ in `graphH3 b`. -/
@[simp] theorem graphH3_adj_inl_inr_inr {b : ℕ} {i : Fin (b / 2)} {j : Fin b} :
    (graphH3 b).Adj (.inl (.inr i)) (.inr j) ↔ j.1 = 2 * i.1 ∨ j.1 = 2 * i.1 + 1 := by rfl

/-- Cross-edge adjacency from $V_2$ to middle vertices in `graphH3 b`. -/
@[simp] theorem graphH3_adj_inr_inl_inr {b : ℕ} {j : Fin b} {i : Fin (b / 2)} :
    (graphH3 b).Adj (.inr j) (.inl (.inr i)) ↔ j.1 = 2 * i.1 ∨ j.1 = 2 * i.1 + 1 := by rfl

/-- Adjacency within $V_2$ in `graphH3 b` forms $K_b$. -/
@[simp] theorem graphH3_adj_inr {b : ℕ} {j k : Fin b} :
    (graphH3 b).Adj (.inr j) (.inr k) ↔ j ≠ k := by rfl

/-- Vertex count of `graphH3 b`. -/
theorem card_verts_graphH3 (b : ℕ) :
    Fintype.card ((Fin (b + 2 - b / 2) ⊕ Fin (b / 2)) ⊕ Fin b) = 2 * b + 2 := by simp; omega

private lemma card_cross_graphH3_mid (b : ℕ) (i : Fin (b / 2)) :
    (Finset.univ.filter fun j : Fin b ↦ (graphH3 b).Adj (.inl (.inr i)) (.inr j)).card = 2 :=
  card_filter_univ_eq_two (a := ⟨2 * i.1, by omega⟩) (c := ⟨2 * i.1 + 1, by omega⟩)
    (by simp [Fin.ext_iff]) fun j ↦ by simp [Fin.ext_iff]

/-- Each middle vertex $v_i$ ($1 \le i \le \lfloor b / 2 \rfloor$) has exact degree $2$ into
$V_2$ in `graphH3 b`. -/
theorem degreeOn_v2_graphH3_mid (b : ℕ) (i : Fin (b / 2)) :
    degreeOn (graphH3 b) (Finset.univ.image Sum.inr) (.inl (.inr i)) = 2 := by
  rw [degreeOn_image_eq _ Sum.inr_injective, card_cross_graphH3_mid b i]

/-- Each vertex in `Fin (b + 2 - b / 2)` has exact degree $b + 1$ in `graphH3 b`. -/
theorem degree_graphH3_top (b : ℕ) (x : Fin (b + 2 - b / 2)) :
    (graphH3 b).degree (.inl (.inl x)) = b + 1 := by
  have := degree_inl_inl_of_adj (G := graphH3 b) (fun _ _ ↦ graphH3_adj_inl_inl)
    (graphH3_adj_inl_inl_inl_inr b) (not_graphH3_adj_inl_inl_inr b) x; omega

private lemma degree_graphH3_mid_eq (b : ℕ) (i : Fin (b / 2)) :
    (graphH3 b).degree (.inl (.inr i)) =
      (b + 2 - b / 2 + 2) + (hararyGraph (b / 2 - 4) (b / 2)).degree i := by
  have h := degree_inl_inr_of_adj (G := graphH3 b) (graphH3_adj_inl_inr_inl_inl b)
    (fun _ _ ↦ graphH3_adj_inl_inr) i
  rw [h, card_cross_graphH3_mid b i]; omega

/-- Every middle vertex $v_i$ ($1 \le i \le \lfloor b / 2 \rfloor$) has degree at most $b$ in
`graphH3 b` for $b \ge 11$. -/
theorem degree_graphH3_mid_le {b : ℕ} (hb : 11 ≤ b) (i : Fin (b / 2)) :
    (graphH3 b).degree (.inl (.inr i)) ≤ b := by
  rw [degree_graphH3_mid_eq b i]
  have := (isNearlyRegular_hararyGraph (d := b / 2 - 4) (m := b / 2) (by omega)).degree_le i
  omega

/-- Every vertex $u_j \in V_2$ has degree at most $b$ in `graphH3 b`. -/
theorem degree_graphH3_bot_le (b : ℕ) (j : Fin b) :
    (graphH3 b).degree (.inr j) ≤ b := by
  rw [degree_inr_of_adj (not_graphH3_adj_inr_inl_inl b) (fun _ _ ↦ graphH3_adj_inr) j]
  have hle : (Finset.univ.filter fun i : Fin (b / 2) ↦
      (graphH3 b).Adj (.inr j) (.inl (.inr i))).card ≤ 1 := by
    rw [card_le_one_iff]; intro i₁ i₂ hi₁ hi₂
    simp only [mem_filter, mem_univ, true_and, graphH3_adj_inr_inl_inr] at hi₁ hi₂
    exact Fin.ext (by omega)
  have := j.isLt; omega

/-- Induced subgraph isomorphism $H_3[V_2] \cong K_b$. -/
noncomputable def graphH3InduceV2Iso (b : ℕ) :
    (graphH3 b).induce (Set.range Sum.inr) ≃g (⊤ : SimpleGraph (Fin b)) :=
  induceRangeIso (graphH3 b) ⊤ Sum.inr_injective fun _ _ ↦ by simp

/-- Induced subgraph isomorphism between $H_3[\{v_1, \dots, v_{\lfloor b/2 \rfloor}\}]$ and
`hararyGraph (b / 2 - 4) (b / 2)`. -/
noncomputable def graphH3InduceMidIso (b : ℕ) :
    (graphH3 b).induce (Set.range (Sum.inl ∘ Sum.inr)) ≃g hararyGraph (b / 2 - 4) (b / 2) :=
  induceRangeIso (graphH3 b) (hararyGraph (b / 2 - 4) (b / 2))
    (Sum.inl_injective.comp Sum.inr_injective) fun _ _ ↦ graphH3_adj_inl_inr

/-- The induced subgraph of `graphH3 b` on $\{v_1, \dots, v_{\lfloor b/2 \rfloor}\}$ is nearly
$(\lfloor b / 2 \rfloor - 4)$-regular for $b \ge 11$. -/
theorem isNearlyRegular_induce_mid_graphH3 {b : ℕ} (hb : 11 ≤ b) :
    ((graphH3 b).induce (Set.range (Sum.inl ∘ Sum.inr))).IsNearlyRegular (b / 2 - 4) :=
  (graphH3InduceMidIso b).isNearlyRegular_iff.mpr (isNearlyRegular_hararyGraph (by omega))

/-- When $\lfloor b / 2 \rfloor$ is even, $H_3[\{v_1, \dots, v_{\lfloor b/2 \rfloor}\}]$ is
$(\lfloor b / 2 \rfloor - 4)$-regular. -/
theorem isRegularOfDegree_induce_mid_graphH3_of_even {b : ℕ} (hb : 11 ≤ b)
    (heven : Even (b / 2)) :
    ((graphH3 b).induce (Set.range (Sum.inl ∘ Sum.inr))).IsRegularOfDegree (b / 2 - 4) :=
  isRegular_of_iso_harary (graphH3InduceMidIso b) (by omega) (heven.mul_left _)

/-- When $\lfloor b / 2 \rfloor$ is odd, $H_3[\{v_1, \dots, v_{\lfloor b/2 \rfloor}\}]$ has
$\lfloor b / 2 \rfloor - 1$ vertices of degree $\lfloor b / 2 \rfloor - 4$ and one vertex of
degree $\lfloor b / 2 \rfloor - 5$. -/
theorem card_degree_induce_mid_graphH3_of_odd {b : ℕ} (hb : 11 ≤ b) (hodd : Odd (b / 2)) :
    let H := (graphH3 b).induce (Set.range (Sum.inl ∘ Sum.inr));
    (Finset.univ.filter fun w ↦ H.degree w = b / 2 - 4).card = b / 2 - 1 ∧
      (Finset.univ.filter fun w ↦ H.degree w = b / 2 - 5).card = 1 := by
  have hnot : ¬ Even ((b / 2 - 4) * (b / 2)) := by
    rw [Nat.even_iff]; rcases hodd with ⟨k, hk⟩
    rw [Nat.mul_mod, show (b / 2 - 4) % 2 = 1 by omega, show (b / 2) % 2 = 1 by omega]; decide
  have hdeg := card_degree_of_iso_harary (graphH3InduceMidIso b) (by omega) (by omega) hnot
  dsimp only; rwa [show b / 2 - 4 - 1 = b / 2 - 5 by omega] at hdeg

/-- Maximum degree of `graphH3 b` for $b \ge 11$. -/
theorem maxDegree_graphH3 {b : ℕ} (hb : 11 ≤ b) : (graphH3 b).maxDegree = b + 1 :=
  maxDegree_eq_of_three (by omega) (degree_graphH3_top b)
    (fun i ↦ (degree_graphH3_mid_le hb i).trans (Nat.le_succ b))
    (fun j ↦ (degree_graphH3_bot_le b j).trans (Nat.le_succ b))

/-- Connectedness of `graphH3 b` for $b \ge 11$. -/
theorem connected_graphH3 {b : ℕ} (hb : 11 ≤ b) : (graphH3 b).Connected :=
  connected_of_three (by omega) (by omega) (by omega) (fun _ _ h ↦ h)
    (graphH3_adj_inl_inl_inl_inr b) (by simp) (fun _ _ h ↦ h)

/-- `graphH3 b` is `(doubleStar 3 b)`-free for $b \ge 11$. -/
theorem free_doubleStar_graphH3 {b : ℕ} (hb : 11 ≤ b) : (doubleStar 3 b).Free (graphH3 b) :=
  free_doubleStar_three_sum (by omega) (not_graphH3_adj_inl_inl_inr b)
    (degree_graphH3_mid_le hb) (degree_graphH3_bot_le b)
    (fun i ↦ (degreeOn_v2_graphH3_mid b i).le)

/-- Exact edge count of `graphH3 b` for $b \ge 11$. -/
theorem card_edgeFinset_graphH3 {b : ℕ} (hb : 11 ≤ b) :
    #(graphH3 b).edgeFinset = (b * (2 * b + 2) + 2 + b / 2) / 2 := by
  let s := b / 2; let m := b + 2 - s
  have h2 := two_mul_card_edgeFinset_of_three (G := graphH3 b) (d := s - 4) (b := b) (by omega)
    (degree_graphH3_top b) (degree_graphH3_mid_eq b)
    (degree_inr_of_adj (not_graphH3_adj_inr_inl_inl b) fun _ _ ↦ graphH3_adj_inr)
    (card_cross_graphH3_mid b)
  change 2 * #(graphH3 b).edgeFinset =
      m * (b + 1) + (s * (m + 2) + 2 * ((s - 4) * s / 2)) + (2 * s + b * (b - 1)) at h2
  have hpoly : m * (b + 1) + s * (m + 2) + 2 * s + b * (b - 1) + (s - 4) * s =
      b * (2 * b + 2) + 2 + s := by
    zify [show 4 ≤ s by omega, show 1 ≤ b by omega]
    rw [show (m : ℤ) = (b : ℤ) + 2 - (s : ℤ) by omega]; ring
  dsimp [s] at h2 hpoly; omega

/-- Partitioned edge-count identity for `graphH3 b`. -/
theorem card_edgeFinset_graphH3_eq_add {b : ℕ} (hb : 11 ≤ b) :
    #(graphH3 b).edgeFinset =
      ((b + 2) * (b + 1) + b / 2) / 2 + b * (b - 1) / 2 := by
  rw [card_edgeFinset_graphH3 hb]
  have heven : b * (b - 1) % 2 = 0 := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega]
    rw [mul_comm]; exact Nat.even_iff.mp (Nat.even_mul_succ_self (b - 1))
  have hpoly : ((b + 2) * (b + 1) + b / 2) + b * (b - 1) = b * (2 * b + 2) + 2 + b / 2 := by
    zify [show 1 ≤ b by omega]; ring
  omega

/-- Lower bound $\lfloor (b(2b + 2) + 2 + \lfloor b / 2 \rfloor) / 2 \rfloor \le
\mathrm{ex}(2b + 2, S_{3,b})$ for $b \ge 11$ witnessed by `graphH3 b`. -/
theorem le_extremalNumber_two_b_add_two {b : ℕ} (hb : 11 ≤ b) :
    (b * (2 * b + 2) + 2 + b / 2) / 2 ≤ extremalNumber (2 * b + 2) (doubleStar 3 b) := by
  have h := card_edgeFinset_le_extremalNumber (free_doubleStar_graphH3 hb)
  rwa [card_verts_graphH3 b, card_edgeFinset_graphH3 hb] at h

end Papers.arxiv_2604_15806
