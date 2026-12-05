module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Jakovac, Michael S. Lang, "Sequence
   b-colorings in graphs", arXiv:2609.08484, https://arxiv.org/abs/2609.08484. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08484.Basic
public import Papers.arxiv_2609_08484.CyclesBasic
public import Papers.arxiv_2609_08484.CyclesMod12
public import Papers.arxiv_2609_08484.ChiThreeCases
public import Papers.arxiv_2609_08484.ChiThreeComplCases
public import Papers.arxiv_2609_08484.CliqueObstruction
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Tactic.FinCases

/-!
# One Additional Color-Dominating Vertex and 3-Chromatic Characterization

Formalizes the main results of Section 6 of `arXiv:2609.08484` on the
sequence `(2, 1^∞)`:
- Complete graphs `K_1`, `K_2` and connected graphs on fewer than `3` vertices do not realize
  `(2, 1^∞)`.
- Connected bipartite graphs on at least `3` vertices realize `(2, 1)` and `(2, 1^∞)`.
- The family `triangleWithLeaves r s t` (`T_{r,s,t}`) has `χ = φ = 3` and does not realize
  `(2, 1, 1)` or `(2, 1^∞)`.
- The `5`-cycle `C_5` has `χ = φ = 3` and does not realize `(2, 1, 1)` or `(2, 1^∞)`.
- Case `1` (`K_3`, `chi3_case_k3`) and Theorem `\label{t:chi3}`
  (`realizes_twoOneInf_iff_of_connected_of_chromaticNumber_eq_three`), plus the non-vacuity
  witness `C_7`.

## Main declarations

- `not_realizesInfSeq_twoOneInf_completeGraph_one`,
  `not_realizesInfSeq_twoOneInf_completeGraph_two`,
  `not_realizesInfSeq_twoOneInf_of_connected_of_card_lt_three`.
- `realizesFinSeq2_twoOne_of_connected_of_isBipartite`,
  `realizesInfSeq_twoOneInf_of_connected_of_isBipartite`.
- `triangleWithLeaves`, `triangleWithLeaves_connected`, `triangleWithLeaves_chromaticNumber`,
  `triangleWithLeaves_bChromaticNumber`, `triangleWithLeaves_not_realizes_twoOneOne`,
  `triangleWithLeaves_not_realizes_twoOneInf`.
- `chromaticNumber_cycleGraph_five`, `bChromaticNumber_cycleGraph_five`,
  `cycleGraph_five_not_realizes_twoOneOne`, `cycleGraph_five_not_realizes_twoOneInf`.
- `chi3_case_k3`, `realizes_twoOneInf_iff_of_connected_of_chromaticNumber_eq_three`,
  `exists_connected_chromaticThree_realizes_twoOneInf`.

## Source correspondence

- `s-b-colorings-final.tex` (`arXiv:2609.08484`), Section 6
  (`\label{s:oneAdd}`, lines 753–798, 930):
  - Line 755: `not_realizesInfSeq_twoOneInf_completeGraph_one`,
    `not_realizesInfSeq_twoOneInf_completeGraph_two`,
    `not_realizesInfSeq_twoOneInf_of_connected_of_card_lt_three`.
  - Line 759: `realizesFinSeq2_twoOne_of_connected_of_isBipartite`,
    `realizesInfSeq_twoOneInf_of_connected_of_isBipartite`.
  - Line 761: `triangleWithLeaves` and its properties.
  - Line 763: `C_5` properties.
  - Lines 767–798, 930: `chi3_case_k3`,
    `realizes_twoOneInf_iff_of_connected_of_chromaticNumber_eq_three`.
-/

public section

namespace Papers.arxiv_2609_08484

open scoped Finset
open SimpleGraph

/-! ### 1. Small Graphs (`|V| < 3`) and Connected Bipartite Graphs -/

section SmallAndBipartite

private lemma prefixSeq_twoOneInf_two :
    prefixSeq (consSeq 2 (constSeq 1)) 2 = finSeq2 2 1 := by
  ext i; fin_cases i <;> simp

private lemma prefixSeq_twoOneInf_three :
    prefixSeq (consSeq 2 (constSeq 1)) 3 = finSeq3 2 1 1 := by
  ext i; fin_cases i <;> simp

/-- Every connected graph on fewer than `3` vertices does not realize `(2, 1^∞)`. -/
theorem not_realizesInfSeq_twoOneInf_of_connected_of_card_lt_three
    {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : Nat.card V < 3) : ¬ RealizesInfSeq G (consSeq 2 (constSeq 1)) := by
  rintro hreal
  obtain ⟨k, hk, hfin⟩ := realizesInfSeq_iff.mp hreal
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · have h2 : 2 ≤ prefixSeq (consSeq 2 (constSeq 1)) 1 0 := by simp
    exact not_realizesFinSeq_one_ge_two_of_connected hconn h2 hfin
  · have hpos : ∀ i : Fin k, 1 ≤ prefixSeq (consSeq 2 (constSeq 1)) k i := fun i ↦ by
      cases hi : i.1 with
      | zero => simp [hi]
      | succ m => simp [hi]
    have hsum_le := sum_le_numDegGe_of_realizesFinSeq hpos hfin
    have hsum_ge : k + 1 ≤ ∑ i : Fin k, prefixSeq (consSeq 2 (constSeq 1)) k i := by
      have hsub : ∀ i : Fin k,
          (if i = ⟨0, hk⟩ then 2 else 1) ≤ prefixSeq (consSeq 2 (constSeq 1)) k i := by
        intro i
        split_ifs with hi
        · simp [hi]
        · exact hpos i
      calc k + 1 = ∑ i : Fin k, (1 + if i = ⟨0, hk⟩ then 1 else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one, Finset.sum_ite_eq']
            simp
        _ = ∑ i : Fin k, (if i = ⟨0, hk⟩ then 2 else 1) :=
            Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl
        _ ≤ ∑ i : Fin k, prefixSeq (consSeq 2 (constSeq 1)) k i :=
            Finset.sum_le_sum fun i _ ↦ hsub i
    have hle_card := numDegGe_le_card G k
    omega

/-- `K_1` does not realize `(2, 1^∞)`. -/
theorem not_realizesInfSeq_twoOneInf_completeGraph_one :
    ¬ RealizesInfSeq (completeGraph (Fin 1)) (consSeq 2 (constSeq 1)) :=
  not_realizesInfSeq_twoOneInf_of_connected_of_card_lt_three SimpleGraph.connected_top (by simp)

/-- `K_2` does not realize `(2, 1^∞)`. -/
theorem not_realizesInfSeq_twoOneInf_completeGraph_two :
    ¬ RealizesInfSeq (completeGraph (Fin 2)) (consSeq 2 (constSeq 1)) :=
  not_realizesInfSeq_twoOneInf_of_connected_of_card_lt_three SimpleGraph.connected_top (by simp)

/-- Every connected bipartite graph on at least `3` vertices realizes `(2, 1)`. -/
theorem realizesFinSeq2_twoOne_of_connected_of_isBipartite
    {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hbip : G.IsBipartite) (hcard : 3 ≤ Nat.card V) :
    RealizesFinSeq G (finSeq2 2 1) := by
  classical
  cases nonempty_fintype V
  have hcard' : 3 ≤ Fintype.card V := by simpa using hcard
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c⟩ := hbip
  have hadj_ex : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
    obtain ⟨u, huv⟩ := exists_ne v
    obtain ⟨wk⟩ := hconn v u
    cases wk with
    | nil => exact absurd rfl huv
    | cons hadj _ => exact ⟨_, hadj⟩
  have hcdv_all : ∀ v : V, IsCDV G c v := fun v ↦ by
    obtain ⟨w, hvw⟩ := hadj_ex v
    have hne : c w ≠ c v := (c.valid hvw).symm
    rw [isCDV_iff]
    intro a _
    by_cases hav : a = c v
    · exact Or.inl hav
    · refine Or.inr ⟨w, hvw, ?_⟩
      obtain ⟨cv, hcv⟩ : ∃ cv, c v = cv := ⟨_, rfl⟩
      obtain ⟨cw, hcw⟩ : ∃ cw, c w = cw := ⟨_, rfl⟩
      fin_cases a <;> fin_cases cv <;> fin_cases cw <;> simp_all
  obtain ⟨v₀⟩ := hnt.to_nonempty
  obtain ⟨w₀, hvw₀⟩ := hadj_ex v₀
  have hne₀ : c v₀ ≠ c w₀ := c.valid hvw₀
  let S0 : Finset V := Finset.univ.filter fun v : V ↦ c v = 0
  let S1 : Finset V := Finset.univ.filter fun v : V ↦ c v = 1
  have hS1_eq : S1 = Finset.univ.filter fun v : V ↦ c v ≠ 0 := by
    ext v; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨h, hh⟩ : ∃ h, c v = h := ⟨_, rfl⟩
    fin_cases h <;> simp [hh]
  have hsum : S0.card + S1.card = Fintype.card V := by
    rw [hS1_eq]
    simpa [S0] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (p := fun v ↦ c v = 0)
  have hS0_pos : 1 ≤ S0.card := Finset.card_pos.mpr (by
    by_cases h0 : c v₀ = 0
    · exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
    · have hw0 : c w₀ = 0 := by
        obtain ⟨cv, hcv⟩ : ∃ cv, c v₀ = cv := ⟨_, rfl⟩
        obtain ⟨cw, hcw⟩ : ∃ cw, c w₀ = cw := ⟨_, rfl⟩
        fin_cases cv <;> fin_cases cw <;> simp_all
      exact ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩⟩)
  have hS1_pos : 1 ≤ S1.card := Finset.card_pos.mpr (by
    by_cases h1 : c v₀ = 1
    · exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
    · have hw1 : c w₀ = 1 := by
        obtain ⟨cv, hcv⟩ : ∃ cv, c v₀ = cv := ⟨_, rfl⟩
        obtain ⟨cw, hcw⟩ : ∃ cw, c w₀ = cw := ⟨_, rfl⟩
        fin_cases cv <;> fin_cases cw <;> simp_all
      exact ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩⟩)
  have hcdv0 : cdvCount G c 0 = S0.card := by
    rw [cdvCount_eq_finset_card]
    congr 1; ext v
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro _; exact hcdv_all v
  have hcdv1 : cdvCount G c 1 = S1.card := by
    rw [cdvCount_eq_finset_card]
    congr 1; ext v
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro _; exact hcdv_all v
  by_cases h0 : 2 ≤ S0.card
  · refine realizesFinSeq_iff.mpr ⟨c, coloringRealizes_iff.mpr fun i ↦ ?_⟩
    fin_cases i
    · simpa [hcdv0] using h0
    · simpa [hcdv1] using hS1_pos
  · have h1 : 2 ≤ S1.card := by omega
    let e : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let c' := G.recolorOfEquiv e c
    refine realizesFinSeq_iff.mpr ⟨c', coloringRealizes_iff.mpr fun i ↦ ?_⟩
    have hc'0 : cdvCount G c' 0 = cdvCount G c 1 := by
      simpa [c', e] using cdvCount_recolorOfEquiv (G := G) (c := c) e 1
    have hc'1 : cdvCount G c' 1 = cdvCount G c 0 := by
      simpa [c', e] using cdvCount_recolorOfEquiv (G := G) (c := c) e 0
    fin_cases i
    · simpa [hc'0, hcdv1] using h1
    · simpa [hc'1, hcdv0] using hS0_pos

/-- Every connected bipartite graph on at least `3` vertices realizes `(2, 1^∞)`. -/
theorem realizesInfSeq_twoOneInf_of_connected_of_isBipartite
    {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hbip : G.IsBipartite) (hcard : 3 ≤ Nat.card V) :
    RealizesInfSeq G (consSeq 2 (constSeq 1)) :=
  realizesInfSeq_iff.mpr ⟨2, by decide, by
    rw [prefixSeq_twoOneInf_two]
    exact realizesFinSeq2_twoOne_of_connected_of_isBipartite hconn hbip hcard⟩

end SmallAndBipartite

/-! ### 2. The Families `T_{r,s,t}` and `C_5` -/

section ForbiddenFamilies

/-- The graph `T_{r,s,t}` obtained from a triangle `K_3` (`Sum.inl 0`, `Sum.inl 1`, `Sum.inl 2`)
by attaching `r`, `s`, and `t` pendant leaves to its three vertices, respectively. -/
def triangleWithLeaves (r s t : ℕ) : SimpleGraph (Fin 3 ⊕ Fin r ⊕ Fin s ⊕ Fin t) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl 0, Sum.inr (Sum.inl _) => True
    | Sum.inr (Sum.inl _), Sum.inl 0 => True
    | Sum.inl 1, Sum.inr (Sum.inr (Sum.inl _)) => True
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl 1 => True
    | Sum.inl 2, Sum.inr (Sum.inr (Sum.inr _)) => True
    | Sum.inr (Sum.inr (Sum.inr _)), Sum.inl 2 => True
    | _, _ => False
  symm := ⟨fun {x y} h ↦ by
    rcases x with i | (a | b | c) <;> rcases y with j | (a' | b' | c')
    · exact h.symm
    · fin_cases i <;> exact h
    · fin_cases i <;> exact h
    · fin_cases i <;> exact h
    · fin_cases j <;> exact h
    · exact h
    · exact h
    · exact h
    · fin_cases j <;> exact h
    · exact h
    · exact h
    · exact h
    · fin_cases j <;> exact h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with i | (a | b | c)
    · exact h rfl
    · exact h
    · exact h
    · exact h⟩

@[simp, grind =]
lemma triangleWithLeaves_adj (r s t : ℕ) (x y : Fin 3 ⊕ Fin r ⊕ Fin s ⊕ Fin t) :
    (triangleWithLeaves r s t).Adj x y ↔ match x, y with
      | Sum.inl i, Sum.inl j => i ≠ j
      | Sum.inl 0, Sum.inr (Sum.inl _) => True
      | Sum.inr (Sum.inl _), Sum.inl 0 => True
      | Sum.inl 1, Sum.inr (Sum.inr (Sum.inl _)) => True
      | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl 1 => True
      | Sum.inl 2, Sum.inr (Sum.inr (Sum.inr _)) => True
      | Sum.inr (Sum.inr (Sum.inr _)), Sum.inl 2 => True
      | _, _ => False := by
  rfl

/-- `triangleWithLeaves r s t` is connected for all `r, s, t : ℕ`. -/
theorem triangleWithLeaves_connected (r s t : ℕ) : (triangleWithLeaves r s t).Connected := by
  have hr : ∀ x : Fin 3 ⊕ Fin r ⊕ Fin s ⊕ Fin t,
      (triangleWithLeaves r s t).Reachable (Sum.inl 0) x := by
    rintro (i | (a | b | c))
    · fin_cases i
      · exact Reachable.rfl
      · exact Adj.reachable (by simp)
      · exact Adj.reachable (by simp)
    · exact Adj.reachable (by simp)
    · exact (Adj.reachable (by simp : (triangleWithLeaves r s t).Adj (Sum.inl 0) (Sum.inl 1))).trans
        (Adj.reachable (by simp))
    · exact (Adj.reachable (by simp : (triangleWithLeaves r s t).Adj (Sum.inl 0) (Sum.inl 2))).trans
        (Adj.reachable (by simp))
  exact ⟨fun x y ↦ (hr x).symm.trans (hr y)⟩

/-- `T_{r,s,t}` has chromatic number `3`. -/
theorem triangleWithLeaves_chromaticNumber (r s t : ℕ) :
    (triangleWithLeaves r s t).chromaticNumber = 3 := by
  have hle : (triangleWithLeaves r s t).chromaticNumber ≤ 3 := by
    let c : (triangleWithLeaves r s t).Coloring (Fin 3) :=
      Coloring.mk (fun
        | Sum.inl i => i
        | Sum.inr (Sum.inl _) => 1
        | Sum.inr (Sum.inr (Sum.inl _)) => 2
        | Sum.inr (Sum.inr (Sum.inr _)) => 0) fun {x y} hadj ↦ by
        rcases x with i | (a | b | c) <;> rcases y with j | (a' | b' | c') <;>
          simp only [triangleWithLeaves_adj] at hadj
        · exact hadj
        · fin_cases i <;> simp_all
        · fin_cases i <;> simp_all [Fin.ext_iff]
        · fin_cases i <;> simp_all [Fin.ext_iff]
        · fin_cases j <;> simp_all
        · fin_cases j <;> simp_all [Fin.ext_iff]
        · fin_cases j <;> simp_all [Fin.ext_iff]
    exact c.colorable.chromaticNumber_le
  have hge : (3 : ℕ∞) ≤ (triangleWithLeaves r s t).chromaticNumber := by
    let emb : completeGraph (Fin 3) →g triangleWithLeaves r s t :=
      ⟨Sum.inl, fun {i j} h ↦ by simpa using h⟩
    have hcol :
        (triangleWithLeaves r s t).Colorable (triangleWithLeaves r s t).chromaticNumber.toNat :=
      (triangleWithLeaves r s t).colorable_chromaticNumber_of_fintype
    have h3 : (completeGraph (Fin 3)).Colorable (triangleWithLeaves r s t).chromaticNumber.toNat :=
      hcol.of_hom emb
    have hle' := h3.chromaticNumber_le
    simp only [SimpleGraph.chromaticNumber_top, Fintype.card_fin] at hle'
    have hcoe : ((triangleWithLeaves r s t).chromaticNumber.toNat : ℕ∞) =
        (triangleWithLeaves r s t).chromaticNumber :=
      ENat.natCast_toNat (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr ⟨_, hcol⟩)
    rwa [hcoe] at hle'
  exact le_antisymm hle hge

private def triangleLeavesCore (r s t : ℕ) : Finset (Fin 3 ⊕ Fin r ⊕ Fin s ⊕ Fin t) :=
  {Sum.inl 0, Sum.inl 1, Sum.inl 2}

private lemma triangleLeavesCore_card (r s t : ℕ) :
    (triangleLeavesCore r s t).card = 3 := by
  simp [triangleLeavesCore]

private lemma triangleLeavesCore_isClique (r s t : ℕ) :
    (triangleWithLeaves r s t).IsClique (triangleLeavesCore r s t : Set _) := by
  intro x hx y hy hne
  simp only [triangleLeavesCore, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first
    | exact absurd rfl hne
    | simp

private lemma triangleWithLeaves_outside_ncard (r s t : ℕ)
    {v : Fin 3 ⊕ Fin r ⊕ Fin s ⊕ Fin t} (hv : v ∉ triangleLeavesCore r s t) :
    ((triangleWithLeaves r s t).neighborSet v).ncard <
      (triangleLeavesCore r s t).card - 1 := by
  rw [triangleLeavesCore_card]
  rcases v with i | (a | b | c)
  · exfalso; apply hv; fin_cases i <;> simp [triangleLeavesCore]
  · have hset : (triangleWithLeaves r s t).neighborSet (Sum.inr (Sum.inl a)) = {Sum.inl 0} := by
      ext y; rcases y with j | (a' | b' | c')
      · fin_cases j <;> simp
      · simp
      · simp
      · simp
    rw [hset, Set.ncard_singleton]; decide
  · have hset : (triangleWithLeaves r s t).neighborSet (Sum.inr (Sum.inr (Sum.inl b))) =
        {Sum.inl 1} := by
      ext y; rcases y with j | (a' | b' | c')
      · fin_cases j <;> simp
      · simp
      · simp
      · simp
    rw [hset, Set.ncard_singleton]; decide
  · have hset : (triangleWithLeaves r s t).neighborSet (Sum.inr (Sum.inr (Sum.inr c))) =
        {Sum.inl 2} := by
      ext y; rcases y with j | (a' | b' | c')
      · fin_cases j <;> simp
      · simp
      · simp
      · simp
    rw [hset, Set.ncard_singleton]; decide

/-- `T_{r,s,t}` has b-chromatic number `3`. -/
theorem triangleWithLeaves_bChromaticNumber (r s t : ℕ) :
    bChromaticNumber (triangleWithLeaves r s t) = 3 := by
  rw [bChromaticNumber_eq_of_clique_degree_lt (triangleWithLeaves r s t) (triangleLeavesCore r s t)
    (triangleLeavesCore_isClique r s t) (fun _ hv ↦ triangleWithLeaves_outside_ncard r s t hv),
    triangleLeavesCore_card]

/-- `T_{r,s,t}` does not realize `(2, 1^∞)`. -/
theorem triangleWithLeaves_not_realizes_twoOneInf (r s t : ℕ) :
    ¬ RealizesInfSeq (triangleWithLeaves r s t) (consSeq 2 (constSeq 1)) :=
  not_realizes_twoOneInf_of_clique_degree_lt (triangleWithLeaves r s t) (triangleLeavesCore r s t)
    (triangleLeavesCore_isClique r s t) (fun _ hv ↦ triangleWithLeaves_outside_ncard r s t hv)

/-- `T_{r,s,t}` does not realize `(2, 1, 1)`. -/
theorem triangleWithLeaves_not_realizes_twoOneOne (r s t : ℕ) :
    ¬ RealizesFinSeq (triangleWithLeaves r s t) (finSeq3 2 1 1) := fun h ↦
  triangleWithLeaves_not_realizes_twoOneInf r s t
    (realizesInfSeq_iff.mpr ⟨3, by decide, by rw [prefixSeq_twoOneInf_three]; exact h⟩)

/-- `C_5` has chromatic number `3`. -/
theorem chromaticNumber_cycleGraph_five : (cycleGraph 5).chromaticNumber = 3 :=
  chromaticNumber_cycleGraph_odd (by decide) (by decide)

/-- `C_5` has b-chromatic number `3`. -/
theorem bChromaticNumber_cycleGraph_five : bChromaticNumber (cycleGraph 5) = 3 :=
  bChromaticNumber_cycleGraph_odd (by decide) (by decide)

/-- `C_5` does not realize `(2, 1, 1)`. -/
theorem cycleGraph_five_not_realizes_twoOneOne :
    ¬ RealizesFinSeq (cycleGraph 5) (finSeq3 2 1 1) := fun hreal ↦ by
  have hle := realizesFinSeq3_cycleGraph_two_mul_add_two_le_of_odd (n := 5) (r := 2) (s := 1)
    (t := 1) (by decide) (by decide) (by decide) hreal ⟨1, by decide⟩
  omega

/-- `C_5` does not realize `(2, 1^∞)`. -/
theorem cycleGraph_five_not_realizes_twoOneInf :
    ¬ RealizesInfSeq (cycleGraph 5) (consSeq 2 (constSeq 1)) := by
  rintro hreal
  obtain ⟨k, hk, hfin⟩ := realizesInfSeq_iff.mp hreal
  obtain ⟨c, hc⟩ := realizesFinSeq_iff.mp hfin
  have hpos : ∀ i : Fin k, 1 ≤ prefixSeq (consSeq 2 (constSeq 1)) k i := fun i ↦ by
    cases hi : i.1 with | zero => simp [hi] | succ m => simp [hi]
  have hchi : (3 : ℕ∞) ≤ (k : ℕ∞) := by
    rw [← chromaticNumber_cycleGraph_five]
    exact (by simpa using c.colorable : (cycleGraph 5).Colorable k).chromaticNumber_le
  have hphi : k ≤ 3 := by
    rw [← bChromaticNumber_cycleGraph_five]
    exact le_bChromaticNumber hk c (hc.surjective hpos) (hc.isBColoring hpos)
  have hchi' : 3 ≤ k := by exact_mod_cast hchi
  have hk3 : k = 3 := by omega
  subst hk3
  rw [prefixSeq_twoOneInf_three] at hfin
  exact cycleGraph_five_not_realizes_twoOneOne hfin

end ForbiddenFamilies

/-! ### 3. Case 1 (`K_3`) and Complete `χ = 3` Characterization (`t:chi3`) -/

section TheoremChi3

private lemma walk_mem_notMem_trichotomy {V : Type*} {G : SimpleGraph V} (A : Set V) :
    ∀ (n : ℕ) {s t : V} (wk : G.Walk s t), wk.length ≤ n → s ∈ A → t ∉ A →
      (∃ w₁ ∈ A, ∃ w₂ ∉ A, ∃ w₃ ∉ A, G.Adj w₁ w₂ ∧ G.Adj w₂ w₃) ∨
        (∃ w₁ ∈ A, G.Adj t w₁)
  | 0, _, _, wk, hlen, hs, ht => by
    cases wk with
    | nil => exact absurd hs ht
    | cons _ _ => simp at hlen
  | n + 1, s, t, wk, hlen, hs, ht => by
    cases wk with
    | nil => exact absurd hs ht
    | cons hadj wk' =>
      rename_i m
      simp only [Walk.length_cons] at hlen
      by_cases hm : m ∈ A
      · exact walk_mem_notMem_trichotomy A n wk' (by omega) hm ht
      · cases wk' with
        | nil => exact Or.inr ⟨s, hs, hadj.symm⟩
        | cons hadj₂ wk'' =>
          rename_i p
          simp only [Walk.length_cons] at hlen
          by_cases hp : p ∈ A
          · exact walk_mem_notMem_trichotomy A n wk'' (by omega) hp ht
          · exact Or.inl ⟨s, hs, m, hm, p, hp, hadj, hadj₂⟩

private lemma exists_adj_in_set_of_no_two_step {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (A : Set V) {a₀ : V} (ha₀ : a₀ ∈ A)
    (hno : ¬ ∃ w₁ ∈ A, ∃ w₂ ∉ A, ∃ w₃ ∉ A, G.Adj w₁ w₂ ∧ G.Adj w₂ w₃) :
    ∀ q ∉ A, ∃ a ∈ A, G.Adj q a := fun q hq ↦ by
  obtain ⟨wk⟩ := hconn a₀ q
  exact (walk_mem_notMem_trichotomy A wk.length wk le_rfl ha₀ hq).resolve_left hno

/-- Case 1 of Theorem `t:chi3`: if the three unique CDVs `x, y, z` induce `K_3`, then either `G`
realizes `(2, 1, 1)` or `G` is isomorphic to `triangleWithLeaves r s t` for some `r, s, t`. -/
theorem chi3_case_k3 {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (c : G.Coloring (Fin 3)) {x y z : V}
    (hx0 : c x = 0) (hy1 : c y = 1) (hz2 : c z = 2)
    (huniq : ∀ w, IsCDV G c w → w = x ∨ w = y ∨ w = z)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    RealizesFinSeq G (finSeq3 2 1 1) ∨
      ∃ r s t : ℕ, Nonempty (G ≃g triangleWithLeaves r s t) := by
  classical
  cases nonempty_fintype V
  let A : Set V := {x, y, z}
  by_cases hnonleaf : ∃ a ∈ A, ∃ u ∉ A, ∃ v : V, v ≠ a ∧ G.Adj a u ∧ G.Adj u v
  · obtain ⟨a, ha, u, huA, v, hva, hau, huv⟩ := hnonleaf
    have hu_not : u ≠ x ∧ u ≠ y ∧ u ≠ z :=
      ⟨fun h ↦ huA (by simp [A, h]), fun h ↦ huA (by simp [A, h]), fun h ↦ huA (by simp [A, h])⟩
    have hv_not_A : v ∉ A := fun hvA ↦ by
      have hne_col : c a ≠ c v := by
        rcases ha with rfl | rfl | rfl <;> rcases hvA with rfl | rfl | rfl <;> first
          | exact absurd rfl hva | simp [hx0, hy1, hz2]
      rcases huniq u (isCDV_fin3_of_witnesses c hau.symm huv hne_col) with rfl | rfl | rfl <;>
        simp at hu_not
    have hv_not : v ≠ x ∧ v ≠ y ∧ v ≠ z :=
      ⟨fun h ↦ hv_not_A (by simp [A, h]), fun h ↦ hv_not_A (by simp [A, h]),
        fun h ↦ hv_not_A (by simp [A, h])⟩
    refine Or.inl (realizes_twoOneOne_of_recolor_step c hx0 hy1 hz2 huniq hau huv
      hu_not hv_not hva ?_ ?_ ?_)
    · intro b hb; fin_cases b
      · exact absurd rfl hb
      · exact ⟨y, hv_not.2.1.symm, hxy, hy1⟩
      · exact ⟨z, hv_not.2.2.symm, hxz, hz2⟩
    · intro b hb; fin_cases b
      · exact ⟨x, hv_not.1.symm, hxy.symm, hx0⟩
      · exact absurd rfl hb
      · exact ⟨z, hv_not.2.2.symm, hyz, hz2⟩
    · intro b hb; fin_cases b
      · exact ⟨x, hv_not.1.symm, hxz.symm, hx0⟩
      · exact ⟨y, hv_not.2.1.symm, hyz.symm, hy1⟩
      · exact absurd rfl hb
  · have hno_two : ¬ ∃ w₁ ∈ A, ∃ w₂ ∉ A, ∃ w₃ ∉ A, G.Adj w₁ w₂ ∧ G.Adj w₂ w₃ := by
      rintro ⟨w₁, hw₁, w₂, hw₂, w₃, hw₃, h12, h23⟩
      exact hnonleaf ⟨w₁, hw₁, w₂, hw₂, w₃, fun h ↦ hw₃ (h ▸ hw₁), h12, h23⟩
    have hA_adj := exists_adj_in_set_of_no_two_step hconn A (a₀ := x) (by simp [A]) hno_two
    have hu_leaf : ∀ u ∉ A, ∃ a ∈ A, G.Adj a u ∧ ∀ v : V, G.Adj u v → v = a := fun u hu ↦ by
      obtain ⟨a, ha, hua⟩ := hA_adj u hu
      exact ⟨a, ha, hua.symm, fun v huv ↦ by
        by_contra hva; exact hnonleaf ⟨a, ha, u, hu, v, hva, hua.symm, huv⟩⟩
    let Lx := {u : V // u ∉ A ∧ G.Adj x u}
    let Ly := {u : V // u ∉ A ∧ G.Adj y u}
    let Lz := {u : V // u ∉ A ∧ G.Adj z u}
    let r := Fintype.card Lx
    let s := Fintype.card Ly
    let t := Fintype.card Lz
    let ex : Lx ≃ Fin r := Fintype.equivFin Lx
    let ey : Ly ≃ Fin s := Fintype.equivFin Ly
    let ez : Lz ≃ Fin t := Fintype.equivFin Lz
    have hxy_ne : x ≠ y := G.ne_of_adj hxy
    have hxz_ne : x ≠ z := G.ne_of_adj hxz
    have hyz_ne : y ≠ z := G.ne_of_adj hyz
    let toF : V → Fin 3 ⊕ Fin r ⊕ Fin s ⊕ Fin t := fun v ↦
      if hvx : v = x then Sum.inl 0
      else if hvy : v = y then Sum.inl 1
      else if hvz : v = z then Sum.inl 2
      else if hax : G.Adj x v then Sum.inr (Sum.inl (ex ⟨v, fun hv ↦ by
        rcases hv with h | h | h
        · exact hvx h
        · exact hvy h
        · exact hvz h, hax⟩))
      else if hay : G.Adj y v then Sum.inr (Sum.inr (Sum.inl (ey ⟨v, fun hv ↦ by
        rcases hv with h | h | h
        · exact hvx h
        · exact hvy h
        · exact hvz h, hay⟩)))
      else Sum.inr (Sum.inr (Sum.inr (ez ⟨v, fun hv ↦ by
        rcases hv with h | h | h
        · exact hvx h
        · exact hvy h
        · exact hvz h, by
        have hvA : v ∉ A := fun hv ↦ by
          rcases hv with h | h | h
          · exact hvx h
          · exact hvy h
          · exact hvz h
        obtain ⟨a, ha, hau, _⟩ := hu_leaf v hvA
        rcases ha with rfl | rfl | rfl
        · exact absurd hau hax
        · exact absurd hau hay
        · exact hau⟩)))
    let ofF : Fin 3 ⊕ Fin r ⊕ Fin s ⊕ Fin t → V
      | Sum.inl 0 => x
      | Sum.inl 1 => y
      | Sum.inl 2 => z
      | Sum.inr (Sum.inl a) => (ex.symm a).1
      | Sum.inr (Sum.inr (Sum.inl b)) => (ey.symm b).1
      | Sum.inr (Sum.inr (Sum.inr c)) => (ez.symm c).1
    have hleft : Function.LeftInverse ofF toF := fun v ↦ by
      dsimp [toF]
      by_cases hvx : v = x
      · subst hvx; simp [ofF]
      · by_cases hvy : v = y
        · subst hvy; simp [ofF, hvx]
        · by_cases hvz : v = z
          · subst hvz; simp [ofF, hvx, hvy]
          · by_cases hax : G.Adj x v
            · simp [ofF, hvx, hvy, hvz, hax]
            · by_cases hay : G.Adj y v
              · simp [ofF, hvx, hvy, hvz, hax, hay]
              · simp [ofF, hvx, hvy, hvz, hax, hay]
    have hright : Function.RightInverse ofF toF := fun w ↦ by
      rcases w with i | (a | b | c)
      · fin_cases i
        · simp [ofF, toF]
        · simp [ofF, toF, hxy_ne.symm]
        · simp [ofF, toF, hxz_ne.symm, hyz_ne.symm]
      · have ha := (ex.symm a).2
        have hnot : (ex.symm a).1 ≠ x ∧ (ex.symm a).1 ≠ y ∧ (ex.symm a).1 ≠ z :=
          ⟨fun h ↦ ha.1 (by simp [A, h]), fun h ↦ ha.1 (by simp [A, h]),
            fun h ↦ ha.1 (by simp [A, h])⟩
        simp [ofF, toF, hnot.1, hnot.2.1, hnot.2.2, ha.2]
      · have hb := (ey.symm b).2
        have hnot : (ey.symm b).1 ≠ x ∧ (ey.symm b).1 ≠ y ∧ (ey.symm b).1 ≠ z :=
          ⟨fun h ↦ hb.1 (by simp [A, h]), fun h ↦ hb.1 (by simp [A, h]),
            fun h ↦ hb.1 (by simp [A, h])⟩
        have hnx : ¬ G.Adj x (ey.symm b).1 := fun hx' ↦ by
          obtain ⟨a₀, ha₀, _, huniq_v⟩ := hu_leaf (ey.symm b).1 hb.1
          exact hxy_ne ((huniq_v x hx'.symm).trans (huniq_v y hb.2.symm).symm)
        simp [ofF, toF, hnot.1, hnot.2.1, hnot.2.2, hnx, hb.2]
      · have hc := (ez.symm c).2
        have hnot : (ez.symm c).1 ≠ x ∧ (ez.symm c).1 ≠ y ∧ (ez.symm c).1 ≠ z :=
          ⟨fun h ↦ hc.1 (by simp [A, h]), fun h ↦ hc.1 (by simp [A, h]),
            fun h ↦ hc.1 (by simp [A, h])⟩
        have hnx : ¬ G.Adj x (ez.symm c).1 := fun hx' ↦ by
          obtain ⟨a₀, ha₀, _, huniq_v⟩ := hu_leaf (ez.symm c).1 hc.1
          exact hxz_ne ((huniq_v x hx'.symm).trans (huniq_v z hc.2.symm).symm)
        have hny : ¬ G.Adj y (ez.symm c).1 := fun hy' ↦ by
          obtain ⟨a₀, ha₀, _, huniq_v⟩ := hu_leaf (ez.symm c).1 hc.1
          exact hyz_ne ((huniq_v y hy'.symm).trans (huniq_v z hc.2.symm).symm)
        simp [ofF, toF, hnot.1, hnot.2.1, hnot.2.2, hnx, hny]
    let e : V ≃ Fin 3 ⊕ Fin r ⊕ Fin s ⊕ Fin t := ⟨toF, ofF, hleft, hright⟩
    have hadj_of : ∀ w₁ w₂ : Fin 3 ⊕ Fin r ⊕ Fin s ⊕ Fin t,
        (triangleWithLeaves r s t).Adj w₁ w₂ ↔ G.Adj (ofF w₁) (ofF w₂) := by
      have leaf_no : ∀ {u v : V}, u ∉ A → v ∉ A → ¬ G.Adj u v := fun {u v} hu hv huv ↦ by
        obtain ⟨a, ha, _, huniq_u⟩ := hu_leaf u hu
        exact hv ((huniq_u v huv).symm ▸ ha)
      have leaf_adj_other : ∀ {u a₁ a₂ : V}, u ∉ A → a₁ ∈ A → a₂ ∈ A → a₁ ≠ a₂ →
          G.Adj a₁ u → ¬ G.Adj a₂ u := fun {u a₁ a₂} hu _ _ hne h1 h2 ↦ by
        obtain ⟨_, _, _, huniq_u⟩ := hu_leaf u hu
        exact hne ((huniq_u a₁ h1.symm).trans (huniq_u a₂ h2.symm).symm)
      intro w₁ w₂
      rcases w₁ with i | (a₁ | b₁ | c₁) <;> rcases w₂ with j | (a₂ | b₂ | c₂)
      · fin_cases i <;> fin_cases j <;> simp [ofF, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
      · have h := (ex.symm a₂).2
        fin_cases i
        · exact ⟨fun _ ↦ h.2, fun _ ↦ by simp⟩
        · simp only [ofF, triangleWithLeaves_adj, false_iff]
          exact leaf_adj_other h.1 (by simp [A]) (by simp [A]) hxy_ne h.2
        · simp only [ofF, triangleWithLeaves_adj, false_iff]
          exact leaf_adj_other h.1 (by simp [A]) (by simp [A]) hxz_ne h.2
      · have h := (ey.symm b₂).2
        fin_cases i
        · simp only [ofF, triangleWithLeaves_adj, false_iff]
          exact leaf_adj_other h.1 (by simp [A]) (by simp [A]) hxy_ne.symm h.2
        · exact ⟨fun _ ↦ h.2, fun _ ↦ by simp⟩
        · simp only [ofF, triangleWithLeaves_adj, false_iff]
          exact leaf_adj_other h.1 (by simp [A]) (by simp [A]) hyz_ne h.2
      · have h := (ez.symm c₂).2
        fin_cases i
        · simp only [ofF, triangleWithLeaves_adj, false_iff]
          exact leaf_adj_other h.1 (by simp [A]) (by simp [A]) hxz_ne.symm h.2
        · simp only [ofF, triangleWithLeaves_adj, false_iff]
          exact leaf_adj_other h.1 (by simp [A]) (by simp [A]) hyz_ne.symm h.2
        · exact ⟨fun _ ↦ h.2, fun _ ↦ by simp⟩
      · have h := (ex.symm a₁).2
        fin_cases j
        · exact ⟨fun _ ↦ h.2.symm, fun _ ↦ by simp⟩
        · simp only [ofF, triangleWithLeaves_adj, false_iff]
          exact fun hadj ↦ leaf_adj_other h.1 (by simp [A]) (by simp [A]) hxy_ne h.2 hadj.symm
        · simp only [ofF, triangleWithLeaves_adj, false_iff]
          exact fun hadj ↦ leaf_adj_other h.1 (by simp [A]) (by simp [A]) hxz_ne h.2 hadj.symm
      · simp only [ofF, triangleWithLeaves_adj, false_iff]
        exact leaf_no (ex.symm a₁).2.1 (ex.symm a₂).2.1
      · simp only [ofF, triangleWithLeaves_adj, false_iff]
        exact leaf_no (ex.symm a₁).2.1 (ey.symm b₂).2.1
      · simp only [ofF, triangleWithLeaves_adj, false_iff]
        exact leaf_no (ex.symm a₁).2.1 (ez.symm c₂).2.1
      · have h := (ey.symm b₁).2
        fin_cases j
        · simp only [ofF, triangleWithLeaves_adj, false_iff]
          exact fun hadj ↦
            leaf_adj_other h.1 (by simp [A]) (by simp [A]) hxy_ne.symm h.2 hadj.symm
        · exact ⟨fun _ ↦ h.2.symm, fun _ ↦ by simp⟩
        · simp only [ofF, triangleWithLeaves_adj, false_iff]
          exact fun hadj ↦ leaf_adj_other h.1 (by simp [A]) (by simp [A]) hyz_ne h.2 hadj.symm
      · simp only [ofF, triangleWithLeaves_adj, false_iff]
        exact leaf_no (ey.symm b₁).2.1 (ex.symm a₂).2.1
      · simp only [ofF, triangleWithLeaves_adj, false_iff]
        exact leaf_no (ey.symm b₁).2.1 (ey.symm b₂).2.1
      · simp only [ofF, triangleWithLeaves_adj, false_iff]
        exact leaf_no (ey.symm b₁).2.1 (ez.symm c₂).2.1
      · have h := (ez.symm c₁).2
        fin_cases j
        · simp only [ofF, triangleWithLeaves_adj, false_iff]
          exact fun hadj ↦
            leaf_adj_other h.1 (by simp [A]) (by simp [A]) hxz_ne.symm h.2 hadj.symm
        · simp only [ofF, triangleWithLeaves_adj, false_iff]
          exact fun hadj ↦
            leaf_adj_other h.1 (by simp [A]) (by simp [A]) hyz_ne.symm h.2 hadj.symm
        · exact ⟨fun _ ↦ h.2.symm, fun _ ↦ by simp⟩
      · simp only [ofF, triangleWithLeaves_adj, false_iff]
        exact leaf_no (ez.symm c₁).2.1 (ex.symm a₂).2.1
      · simp only [ofF, triangleWithLeaves_adj, false_iff]
        exact leaf_no (ez.symm c₁).2.1 (ey.symm b₂).2.1
      · simp only [ofF, triangleWithLeaves_adj, false_iff]
        exact leaf_no (ez.symm c₁).2.1 (ez.symm c₂).2.1
    refine Or.inr ⟨r, s, t, ⟨e, ?_⟩⟩
    intro u v
    simpa [e, hleft u, hleft v] using hadj_of (e u) (e v)

/-- Theorem `t:chi3` (`s-b-colorings-final.tex:767-770`): a finite connected graph `G` with
`χ(G) = 3` realizes `(2, 1^∞)` iff `G` is neither `C_5` nor any `T_{r,s,t}`. -/
theorem realizes_twoOneInf_iff_of_connected_of_chromaticNumber_eq_three
    {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hchi : G.chromaticNumber = 3) :
    RealizesInfSeq G (consSeq 2 (constSeq 1)) ↔
      (¬ Nonempty (G ≃g cycleGraph 5) ∧
        ∀ r s t : ℕ, ¬ Nonempty (G ≃g triangleWithLeaves r s t)) := by
  classical
  cases nonempty_fintype V
  constructor
  · intro hreal
    refine ⟨fun ⟨f⟩ ↦ ?_, fun r s t ⟨f⟩ ↦ ?_⟩
    · rw [iso_realizesInfSeq_iff f] at hreal
      exact cycleGraph_five_not_realizes_twoOneInf hreal
    · rw [iso_realizesInfSeq_iff f] at hreal
      exact triangleWithLeaves_not_realizes_twoOneInf r s t hreal
  · rintro ⟨hnotC5, hnotT⟩
    suffices h211 : RealizesFinSeq G (finSeq3 2 1 1) from
      realizesInfSeq_iff.mpr ⟨3, by decide, by rw [prefixSeq_twoOneInf_three]; exact h211⟩
    have hcol : G.Colorable 3 := by simpa [hchi] using G.colorable_chromaticNumber_of_fintype
    obtain ⟨c⟩ := hcol
    obtain ⟨hsurj, hb⟩ := chromaticNumber_coloring_isBColoring c (by rw [hchi]; rfl)
    have hcdv_pos : ∀ i : Fin 3, 1 ≤ cdvCount G c i := fun i ↦ by
      obtain ⟨v, hv, hvcdv⟩ := (isBColoring_iff.mp hb) i (hsurj.range_eq ▸ Set.mem_univ i)
      rw [cdvCount_def]
      exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv, hvcdv⟩)
    by_cases hgt : ∃ i : Fin 3, 2 ≤ cdvCount G c i
    · obtain ⟨i, hi⟩ := hgt
      let e : Equiv.Perm (Fin 3) := Equiv.swap i 0
      let c' := G.recolorOfEquiv e c
      refine realizesFinSeq_iff.mpr ⟨c', coloringRealizes_iff.mpr fun j ↦ ?_⟩
      fin_cases j
      · have hc'0 : cdvCount G c' 0 = cdvCount G c i := by
          simpa [c', e] using cdvCount_recolorOfEquiv (G := G) (c := c) e i
        simpa [hc'0] using hi
      · have hc'1 : cdvCount G c' 1 = cdvCount G c (e.symm 1) := by
          simpa [c', e] using cdvCount_recolorOfEquiv (G := G) (c := c) e (e.symm 1)
        simpa [hc'1] using hcdv_pos (e.symm 1)
      · have hc'2 : cdvCount G c' 2 = cdvCount G c (e.symm 2) := by
          simpa [c', e] using cdvCount_recolorOfEquiv (G := G) (c := c) e (e.symm 2)
        simpa [hc'2] using hcdv_pos (e.symm 2)
    · push Not at hgt
      obtain ⟨x, hx0, hx_cdv⟩ := (isBColoring_iff.mp hb) 0 (hsurj.range_eq ▸ Set.mem_univ 0)
      obtain ⟨y, hy1, hy_cdv⟩ := (isBColoring_iff.mp hb) 1 (hsurj.range_eq ▸ Set.mem_univ 1)
      obtain ⟨z, hz2, hz_cdv⟩ := (isBColoring_iff.mp hb) 2 (hsurj.range_eq ▸ Set.mem_univ 2)
      let f : Fin 3 → V := fun | 0 => x | 1 => y | 2 => z
      have hf : ∀ i : Fin 3, c (f i) = i ∧ IsCDV G c (f i) := fun i ↦ by
        fin_cases i
        · exact ⟨hx0, hx_cdv⟩
        · exact ⟨hy1, hy_cdv⟩
        · exact ⟨hz2, hz_cdv⟩
      have huniq : ∀ w : V, IsCDV G c w → w = x ∨ w = y ∨ w = z := fun w hw ↦ by
        have hle1 : ({v : V | c v = c w ∧ IsCDV G c v}).ncard ≤ 1 := by
          rw [← cdvCount_def]; exact Nat.lt_succ_iff.mp (hgt (c w))
        have heq : w = f (c w) := (Set.ncard_le_one (Set.toFinite _)).mp hle1
          w ⟨rfl, hw⟩ (f (c w)) (hf (c w))
        obtain ⟨cw, hcw⟩ : ∃ cw, c w = cw := ⟨_, rfl⟩
        fin_cases cw <;> simp [f, hcw] at heq <;> tauto
      have hp3_of : ∀ (e : Equiv.Perm (Fin 3)) {a b d : V},
          c a = e.symm 0 → c b = e.symm 1 → c d = e.symm 2 →
          IsCDV G c a → IsCDV G c b → IsCDV G c d →
          (∀ w, IsCDV G c w → w = a ∨ w = b ∨ w = d) →
          G.Adj b a → G.Adj b d → ¬ G.Adj a d → RealizesFinSeq G (finSeq3 2 1 1) := by
        intro e a b d ha hb' hd ha_cdv _ hd_cdv huniq' hba hbd hnad
        let c' := G.recolorOfEquiv e c
        have hc'a : c' a = 0 := by simp [c', SimpleGraph.coe_recolorOfEquiv, ha]
        have hc'b : c' b = 1 := by simp [c', SimpleGraph.coe_recolorOfEquiv, hb']
        have hc'd : c' d = 2 := by simp [c', SimpleGraph.coe_recolorOfEquiv, hd]
        have ha_cdv' : IsCDV G c' a := (isCDV_recolorOfEquiv e).mpr ha_cdv
        have hd_cdv' : IsCDV G c' d := (isCDV_recolorOfEquiv e).mpr hd_cdv
        have huniq'' : ∀ w, IsCDV G c' w → w = a ∨ w = b ∨ w = d := fun w hw ↦
          huniq' w ((isCDV_recolorOfEquiv e).mp hw)
        exact (chi3_case_p3 hconn hchi c' hc'a hc'b hc'd ha_cdv' hd_cdv' huniq''
          hba hbd hnad).resolve_right hnotC5
      have hp3_compl_of : ∀ (e : Equiv.Perm (Fin 3)) {a b d : V},
          c a = e.symm 0 → c b = e.symm 1 → c d = e.symm 2 →
          IsCDV G c a → IsCDV G c b → IsCDV G c d →
          (∀ w, IsCDV G c w → w = a ∨ w = b ∨ w = d) →
          G.Adj b d → ¬ G.Adj a b → ¬ G.Adj a d → RealizesFinSeq G (finSeq3 2 1 1) := by
        intro e a b d ha hb' hd ha_cdv hb_cdv hd_cdv huniq' hbd hnab hnad
        let c' := G.recolorOfEquiv e c
        have hc'a : c' a = 0 := by simp [c', SimpleGraph.coe_recolorOfEquiv, ha]
        have hc'b : c' b = 1 := by simp [c', SimpleGraph.coe_recolorOfEquiv, hb']
        have hc'd : c' d = 2 := by simp [c', SimpleGraph.coe_recolorOfEquiv, hd]
        have ha_cdv' : IsCDV G c' a := (isCDV_recolorOfEquiv e).mpr ha_cdv
        have hb_cdv' : IsCDV G c' b := (isCDV_recolorOfEquiv e).mpr hb_cdv
        have hd_cdv' : IsCDV G c' d := (isCDV_recolorOfEquiv e).mpr hd_cdv
        have huniq'' : ∀ w, IsCDV G c' w → w = a ∨ w = b ∨ w = d := fun w hw ↦
          huniq' w ((isCDV_recolorOfEquiv e).mp hw)
        exact chi3_case_p3_compl hconn hchi c' hc'a hc'b hc'd ha_cdv' hb_cdv' hd_cdv'
          huniq'' hbd hnab hnad
      by_cases hxy : G.Adj x y <;> by_cases hxz : G.Adj x z <;> by_cases hyz : G.Adj y z
      · rcases chi3_case_k3 hconn c hx0 hy1 hz2 huniq hxy hxz hyz with h | ⟨r, s, t, hT⟩
        · exact h
        · exact (hnotT r s t hT).elim
      · exact hp3_of (Equiv.swap 0 1) (a := y) (b := x) (d := z)
          (by simp [hy1]) (by simp [hx0]) (by rw [hz2]; decide)
          hy_cdv hx_cdv hz_cdv (fun w hw ↦ by rcases huniq w hw with rfl | rfl | rfl <;> tauto)
          hxy hxz hyz
      · exact (chi3_case_p3 hconn hchi c hx0 hy1 hz2 hx_cdv hz_cdv huniq
          hxy.symm hyz hxz).resolve_right hnotC5
      · exact hp3_compl_of (Equiv.swap 0 2 * Equiv.swap 0 1) (a := z) (b := x) (d := y)
          (by rw [hz2]; decide) (by rw [hx0]; decide) (by rw [hy1]; decide)
          hz_cdv hx_cdv hy_cdv (fun w hw ↦ by rcases huniq w hw with rfl | rfl | rfl <;> tauto)
          hxy (fun h ↦ hxz h.symm) (fun h ↦ hyz h.symm)
      · exact hp3_of (Equiv.swap 1 2) (a := x) (b := z) (d := y)
          (by rw [hx0]; decide) (by simp [hz2]) (by simp [hy1])
          hx_cdv hz_cdv hy_cdv (fun w hw ↦ by rcases huniq w hw with rfl | rfl | rfl <;> tauto)
          hxz.symm hyz.symm hxy
      · exact hp3_compl_of (Equiv.swap 0 1) (a := y) (b := x) (d := z)
          (by simp [hy1]) (by simp [hx0]) (by rw [hz2]; decide)
          hy_cdv hx_cdv hz_cdv (fun w hw ↦ by rcases huniq w hw with rfl | rfl | rfl <;> tauto)
          hxz (fun h ↦ hxy h.symm) hyz
      · exact chi3_case_p3_compl hconn hchi c hx0 hy1 hz2 hx_cdv hy_cdv hz_cdv huniq hyz hxy hxz
      · exact chi3_case_k3_compl hconn c hx0 hy1 hz2 hx_cdv hy_cdv hz_cdv huniq hxy hxz hyz

/-- Non-vacuity witness for Theorem `t:chi3`: `C_7` is connected, `3`-chromatic, and realizes
`(2, 1^∞)`. -/
theorem exists_connected_chromaticThree_realizes_twoOneInf :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.Connected ∧ G.chromaticNumber = 3 ∧ RealizesInfSeq G (consSeq 2 (constSeq 1)) := by
  have hconn : (cycleGraph 7).Connected := ⟨fun u v ↦ by
    have hreach : ∀ i : Fin 7, (cycleGraph 7).Reachable 0 i := Fin.induction Reachable.rfl
      fun i ih ↦ ih.trans (Adj.reachable (by fin_cases i <;> decide))
    exact (hreach u).symm.trans (hreach v)⟩
  have hchi : (cycleGraph 7).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_odd (by decide) (by decide)
  have hreal311 : RealizesFinSeq (cycleGraph 7) (finSeq3 3 1 1) :=
    realizes_cycleGraph_four_mul_add_three_mul (r := 1) (s := 1) le_rfl rfl
  have hreal211 : RealizesFinSeq (cycleGraph 7) (finSeq3 2 1 1) :=
    hreal311.mono fun i ↦ by fin_cases i <;> simp
  exact ⟨Fin 7, inferInstance, cycleGraph 7, hconn, hchi,
    realizesInfSeq_iff.mpr ⟨3, by decide, by rw [prefixSeq_twoOneInf_three]; exact hreal211⟩⟩

/-- Negative witness for Theorem `t:chi3`: `C_5` is connected, `3`-chromatic, and does not
realize `(2, 1^∞)`. -/
theorem exists_connected_chromaticThree_not_realizes_twoOneInf :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      G.Connected ∧ G.chromaticNumber = 3 ∧ ¬ RealizesInfSeq G (consSeq 2 (constSeq 1)) := by
  have hconn : (cycleGraph 5).Connected := ⟨fun u v ↦ by
    have hreach : ∀ i : Fin 5, (cycleGraph 5).Reachable 0 i := Fin.induction Reachable.rfl
      fun i ih ↦ ih.trans (Adj.reachable (by fin_cases i <;> decide))
    exact (hreach u).symm.trans (hreach v)⟩
  exact ⟨Fin 5, inferInstance, cycleGraph 5, hconn, chromaticNumber_cycleGraph_five,
    cycleGraph_five_not_realizes_twoOneInf⟩

end TheoremChi3

end Papers.arxiv_2609_08484
