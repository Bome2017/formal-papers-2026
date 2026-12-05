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
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Tactic.FinCases

/-!
# Clique Degree Obstruction and Counterexample to its Converse

Formalizes the clique-degree sufficient condition preventing realization of `(2, 1^∞)` together
with the `6`-vertex counterexample demonstrating that the converse fails.

## Main declarations

- `bChromaticNumber_eq_of_clique_degree_lt`: if `G` has a clique `K` and every vertex outside `K`
  has degree strictly less than `K.card - 1`, then `bChromaticNumber G = K.card`.
- `not_realizes_twoOneInf_of_clique_degree_lt`: such a graph does not realize `(2, 1^∞)`.
- `cliqueCounterexample`: the `6`-vertex graph with a `4`-clique `{0, 1, 2, 3}` and two
  outside vertices `4, 5` of degree `3`.
- `cliqueCounterexample_connected`, `cliqueCounterexample_has_clique_four`,
  `cliqueCounterexample_outside_degree`, `bChromaticNumber_cliqueCounterexample`,
  `not_realizes_twoOneInf_cliqueCounterexample`.

## Source correspondence

- `s-b-colorings-final.tex` (`arXiv:2609.08484`), Section 6
  (`\label{s:oneAdd}`, lines 934–968):
  - Proposition `\label{p:no21}` (lines 937–947): `bChromaticNumber_eq_of_clique_degree_lt`,
    `not_realizes_twoOneInf_of_clique_degree_lt`.
  - Figure `\label{f:clique}` (lines 951–968): `cliqueCounterexample` and its properties.
-/

public section

namespace Papers.arxiv_2609_08484

open SimpleGraph

/-! ### 1. Clique Degree Obstruction (`p:no21`) -/

section CliqueObstruction

private lemma clique_coloring_inj {V α : Type*} {G : SimpleGraph V} {K : Set V}
    (hK : G.IsClique K) (c : G.Coloring α) : Set.InjOn c K := by
  intro u hu v hv heq
  by_contra hne
  exact c.valid (hK hu hv hne) heq

private lemma cdv_mem_clique_of_degree_lt {V : Type*} {G : SimpleGraph V} (K : Finset V)
    (hdeg : ∀ v : V, v ∉ K → (G.neighborSet v).ncard < K.card - 1)
    {q : ℕ} (hq : K.card ≤ q) {c : G.Coloring (Fin q)} (hsurj : Function.Surjective c)
    {v : V} (hfin : (G.neighborSet v).Finite) (hcdv : IsCDV G c v) : v ∈ K := by
  by_contra hvK
  have h1 := hcdv.card_colors_sub_one_le_ncard hsurj hfin
  have h2 := hdeg v hvK
  omega

/-- If `G` contains a clique `K` and every vertex outside `K` has degree strictly less than
`K.card - 1`, then the classical b-chromatic number equals `K.card`. -/
theorem bChromaticNumber_eq_of_clique_degree_lt {V : Type*} [Finite V] (G : SimpleGraph V)
    (K : Finset V) (hK : G.IsClique (K : Set V))
    (hdeg : ∀ v : V, v ∉ K → (G.neighborSet v).ncard < K.card - 1) :
    bChromaticNumber G = K.card := by
  classical
  cases Nat.eq_zero_or_pos K.card with
  | inl hk0 =>
    rw [hk0]
    have hKemp : K = ∅ := Finset.card_eq_zero.mp hk0
    have hemp : IsEmpty V := ⟨fun v ↦ by have := hdeg v (by simp [hKemp]); omega⟩
    refine le_antisymm (bChromaticNumber_le_of_forall fun k hk c hsurj _ ↦ ?_) (Nat.zero_le _)
    exact IsEmpty.false (hsurj ⟨0, hk⟩).choose
  | inr hkpos =>
    apply le_antisymm
    · refine bChromaticNumber_le_of_forall fun q hq c hsurj hb ↦ ?_
      have hcdv_mem : ∀ i : Fin q, ∃ v ∈ K, c v = i := fun i ↦ by
        obtain ⟨v, hcv, hcdv⟩ := (isBColoring_iff.mp hb) i (hsurj.range_eq ▸ Set.mem_univ i)
        exact ⟨v, cdv_mem_clique_of_degree_lt K hdeg hq.le hsurj (Set.toFinite _) hcdv, hcv⟩
      choose f hfK hfc using hcdv_mem
      have hfinj : Function.Injective (fun i : Fin q ↦ (⟨f i, hfK i⟩ : K)) := fun i j hij ↦ by
        have hv : f i = f j := congrArg Subtype.val hij
        have := congrArg c hv
        rwa [hfc i, hfc j] at this
      have hle := Fintype.card_le_of_injective _ hfinj
      simp only [Fintype.card_fin, Fintype.card_coe] at hle
      omega
    · let e : K ≃ Fin ((K.card - 1) + 1) :=
        Fintype.equivFinOfCardEq (by simp [Nat.sub_add_cancel hkpos])
      let col₀ : K → Fin ((K.card - 1) + 1) := fun u ↦ e u
      have hcol₀ : ∀ u v : K, G.Adj u.1 v.1 → col₀ u ≠ col₀ v := fun u v hadj heq ↦
        G.ne_of_adj hadj (congrArg Subtype.val (e.injective heq))
      have hdeg' : ∀ v : V, v ∉ K → (G.neighborSet v).ncard ≤ K.card - 1 :=
        fun v hv ↦ Nat.le_of_lt (hdeg v hv)
      obtain ⟨c₀, hc₀⟩ :=
        exists_coloring_extend_of_degree_le G (K.card - 1) K col₀ hcol₀ hdeg'
      let c : G.Coloring (Fin K.card) :=
        G.recolorOfEquiv (finCongr (Nat.sub_add_cancel hkpos)) c₀
      have hc_apply (u : K) : c u.1 = finCongr (Nat.sub_add_cancel hkpos) (e u) := by
        simp [c, SimpleGraph.coe_recolorOfEquiv, hc₀ u, col₀]
      have hsurj : Function.Surjective c := fun i ↦ by
        let i' : Fin ((K.card - 1) + 1) := (finCongr (Nat.sub_add_cancel hkpos)).symm i
        refine ⟨(e.symm i').1, ?_⟩
        rw [hc_apply (e.symm i')]
        simp [i']
      have hb : IsBColoring G c := by
        rw [isBColoring_iff]
        intro i _
        let i' : Fin ((K.card - 1) + 1) := (finCongr (Nat.sub_add_cancel hkpos)).symm i
        let u : K := e.symm i'
        refine ⟨u.1, ?_, (isCDV_iff_of_surjective hsurj).mpr fun j ↦ ?_⟩
        · rw [hc_apply u]; simp [u, i']
        · by_cases hji : j = c u.1
          · exact Or.inl hji
          · let j' : Fin ((K.card - 1) + 1) := (finCongr (Nat.sub_add_cancel hkpos)).symm j
            let w : K := e.symm j'
            have hne : u.1 ≠ w.1 := fun heq ↦ by
              apply hji
              have hwu : w = u := Subtype.ext heq.symm
              have hji' : j' = i' := by simpa [w, u] using congrArg e hwu
              have hj_eq : j = i := by
                simpa [j', i'] using congrArg (finCongr (Nat.sub_add_cancel hkpos)) hji'
              have hcu : c u.1 = i := by rw [hc_apply u]; simp [u, i']
              exact hj_eq.trans hcu.symm
            refine Or.inr ⟨w.1, hK u.2 w.2 hne, ?_⟩
            rw [hc_apply w]
            simp [w, j']
      exact le_bChromaticNumber hkpos c hsurj hb

/-- If `G` contains a clique `K` and every vertex outside `K` has degree strictly less than
`K.card - 1`, then `G` does not realize `(2, 1^∞)`. -/
theorem not_realizes_twoOneInf_of_clique_degree_lt {V : Type*} [Finite V] (G : SimpleGraph V)
    (K : Finset V) (hK : G.IsClique (K : Set V))
    (hdeg : ∀ v : V, v ∉ K → (G.neighborSet v).ncard < K.card - 1) :
    ¬ RealizesInfSeq G (consSeq 2 (constSeq 1)) := by
  classical
  rintro hreal
  obtain ⟨q, hq, hfin⟩ := realizesInfSeq_iff.mp hreal
  obtain ⟨c, hc⟩ := realizesFinSeq_iff.mp hfin
  have hpos : ∀ i : Fin q, 1 ≤ prefixSeq (consSeq 2 (constSeq 1)) q i := fun i ↦ by
    cases h : i.1 with
    | zero => simp [h]
    | succ m => simp [h]
  have hsurj := hc.surjective hpos
  have hinj : Set.InjOn c (K : Set V) := clique_coloring_inj hK c
  have hKq : K.card ≤ q := by
    have hle := Fintype.card_le_of_injective (fun u : K ↦ c u.1)
      (fun u v h ↦ Subtype.ext (hinj u.2 v.2 h))
    simpa using hle
  let i₀ : Fin q := ⟨0, hq⟩
  have hcdv_sub : {v : V | c v = i₀ ∧ IsCDV G c v} ⊆ {v : V | v ∈ K ∧ c v = i₀} := by
    rintro v ⟨hv, hcdv⟩
    exact ⟨cdv_mem_clique_of_degree_lt K hdeg hKq hsurj (Set.toFinite _) hcdv, hv⟩
  have hle_one : ({v : V | v ∈ K ∧ c v = i₀}).ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).mpr fun u hu v hv ↦ hinj hu.1 hv.1 (hu.2.trans hv.2.symm)
  have h2 : 2 ≤ cdvCount G c i₀ := by
    simpa [i₀] using (coloringRealizes_iff.mp hc) i₀
  rw [cdvCount_def] at h2
  have hle := (Set.ncard_le_ncard hcdv_sub (Set.toFinite _)).trans hle_one
  omega

end CliqueObstruction

/-! ### 2. Counterexample to the Clique-Degree Converse -/

section CliqueCounterexample

/-- The `6`-vertex counterexample to the converse of the clique-degree obstruction: a `4`-clique
on `{0, 1, 2, 3}` together with vertices `4` (adjacent to `0, 2, 5`) and `5` (adjacent to
`1, 3, 4`). -/
def cliqueCounterexample : SimpleGraph (Fin 6) where
  Adj x y :=
    x ≠ y ∧
      ((x.1 < 4 ∧ y.1 < 4) ∨
       (x = 4 ∧ (y = 0 ∨ y = 2 ∨ y = 5)) ∨
       (y = 4 ∧ (x = 0 ∨ x = 2 ∨ x = 5)) ∨
       (x = 5 ∧ (y = 1 ∨ y = 3 ∨ y = 4)) ∨
       (y = 5 ∧ (x = 1 ∨ x = 3 ∨ x = 4)))
  symm := ⟨fun {x y} ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with h | h | h | h | h
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma cliqueCounterexample_def :
    cliqueCounterexample =
      { Adj := fun x y : Fin 6 ↦
          x ≠ y ∧
            ((x.1 < 4 ∧ y.1 < 4) ∨
             (x = 4 ∧ (y = 0 ∨ y = 2 ∨ y = 5)) ∨
             (y = 4 ∧ (x = 0 ∨ x = 2 ∨ x = 5)) ∨
             (x = 5 ∧ (y = 1 ∨ y = 3 ∨ y = 4)) ∨
             (y = 5 ∧ (x = 1 ∨ x = 3 ∨ x = 4)))
        symm := ⟨fun {x y} ⟨hne, h⟩ ↦ ⟨hne.symm, by
          rcases h with h | h | h | h | h
          · exact Or.inl ⟨h.2, h.1⟩
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =]
lemma cliqueCounterexample_adj (x y : Fin 6) :
    cliqueCounterexample.Adj x y ↔
      x ≠ y ∧
        ((x.1 < 4 ∧ y.1 < 4) ∨
         (x = 4 ∧ (y = 0 ∨ y = 2 ∨ y = 5)) ∨
         (y = 4 ∧ (x = 0 ∨ x = 2 ∨ x = 5)) ∨
         (x = 5 ∧ (y = 1 ∨ y = 3 ∨ y = 4)) ∨
         (y = 5 ∧ (x = 1 ∨ x = 3 ∨ x = 4))) := by rfl

instance instDecidableRelCliqueCounterexampleAdj :
    DecidableRel cliqueCounterexample.Adj :=
  fun x y ↦ decidable_of_iff' _ (cliqueCounterexample_adj x y)

/-- `cliqueCounterexample` is connected. -/
theorem cliqueCounterexample_connected : cliqueCounterexample.Connected := by
  have hreach : ∀ v : Fin 6, cliqueCounterexample.Reachable 0 v := by
    intro v
    fin_cases v
    · exact Reachable.rfl
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : cliqueCounterexample.Adj 0 1)).trans
        (Adj.reachable (by decide : cliqueCounterexample.Adj 1 5))
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- `{0, 1, 2, 3}` is a `4`-clique in `cliqueCounterexample`. -/
theorem cliqueCounterexample_has_clique_four :
    cliqueCounterexample.IsNClique 4 ({0, 1, 2, 3} : Finset (Fin 6)) := by
  refine ⟨fun u hu v hv hne ↦ ?_, by decide⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | decide

/-- Both vertices outside the `4`-clique `{0, 1, 2, 3}` have degree `3 = 4 - 1`. -/
theorem cliqueCounterexample_outside_degree :
    (cliqueCounterexample.neighborSet 4).ncard = 3 ∧
      (cliqueCounterexample.neighborSet 5).ncard = 3 := by
  rw [SimpleGraph.ncard_neighborSet, SimpleGraph.ncard_neighborSet]
  exact ⟨by decide, by decide⟩

private lemma cliqueCounterexample_not_cdv_four {α : Type*}
    (c : cliqueCounterexample.Coloring α) : ¬ IsCDV cliqueCounterexample c 4 := by
  intro hcdv
  rw [isCDV_iff] at hcdv
  have h1 : c 1 = c 4 := by
    rcases hcdv (c 1) ⟨1, rfl⟩ with heq | ⟨u, hadj, hu⟩
    · exact heq
    · exfalso
      have hne : u = 0 ∨ u = 2 ∨ u = 5 := by
        fin_cases u <;> simp_all [cliqueCounterexample_adj]
      rcases hne with rfl | rfl | rfl
      · exact c.valid (by decide : cliqueCounterexample.Adj 1 0) hu.symm
      · exact c.valid (by decide : cliqueCounterexample.Adj 1 2) hu.symm
      · exact c.valid (by decide : cliqueCounterexample.Adj 1 5) hu.symm
  have h3 : c 3 = c 4 := by
    rcases hcdv (c 3) ⟨3, rfl⟩ with heq | ⟨u, hadj, hu⟩
    · exact heq
    · exfalso
      have hne : u = 0 ∨ u = 2 ∨ u = 5 := by
        fin_cases u <;> simp_all [cliqueCounterexample_adj]
      rcases hne with rfl | rfl | rfl
      · exact c.valid (by decide : cliqueCounterexample.Adj 3 0) hu.symm
      · exact c.valid (by decide : cliqueCounterexample.Adj 3 2) hu.symm
      · exact c.valid (by decide : cliqueCounterexample.Adj 3 5) hu.symm
  exact c.valid (by decide : cliqueCounterexample.Adj 1 3) (h1.trans h3.symm)

private lemma cliqueCounterexample_not_cdv_five {α : Type*}
    (c : cliqueCounterexample.Coloring α) : ¬ IsCDV cliqueCounterexample c 5 := by
  intro hcdv
  rw [isCDV_iff] at hcdv
  have h0 : c 0 = c 5 := by
    rcases hcdv (c 0) ⟨0, rfl⟩ with heq | ⟨u, hadj, hu⟩
    · exact heq
    · exfalso
      have hne : u = 1 ∨ u = 3 ∨ u = 4 := by
        fin_cases u <;> simp_all [cliqueCounterexample_adj]
      rcases hne with rfl | rfl | rfl
      · exact c.valid (by decide : cliqueCounterexample.Adj 0 1) hu.symm
      · exact c.valid (by decide : cliqueCounterexample.Adj 0 3) hu.symm
      · exact c.valid (by decide : cliqueCounterexample.Adj 0 4) hu.symm
  have h2 : c 2 = c 5 := by
    rcases hcdv (c 2) ⟨2, rfl⟩ with heq | ⟨u, hadj, hu⟩
    · exact heq
    · exfalso
      have hne : u = 1 ∨ u = 3 ∨ u = 4 := by
        fin_cases u <;> simp_all [cliqueCounterexample_adj]
      rcases hne with rfl | rfl | rfl
      · exact c.valid (by decide : cliqueCounterexample.Adj 2 1) hu.symm
      · exact c.valid (by decide : cliqueCounterexample.Adj 2 3) hu.symm
      · exact c.valid (by decide : cliqueCounterexample.Adj 2 4) hu.symm
  exact c.valid (by decide : cliqueCounterexample.Adj 0 2) (h0.trans h2.symm)

private lemma cliqueCounterexample_cdv_lt_four {α : Type*}
    (c : cliqueCounterexample.Coloring α) {v : Fin 6}
    (hcdv : IsCDV cliqueCounterexample c v) : v.1 < 4 := by
  fin_cases v
  · decide
  · decide
  · decide
  · decide
  · exact absurd hcdv (cliqueCounterexample_not_cdv_four c)
  · exact absurd hcdv (cliqueCounterexample_not_cdv_five c)

/-- The b-chromatic number of `cliqueCounterexample` is `4`. -/
theorem bChromaticNumber_cliqueCounterexample : bChromaticNumber cliqueCounterexample = 4 := by
  apply le_antisymm
  · refine bChromaticNumber_le_of_forall fun k hk c hsurj hb ↦ ?_
    have hcdv_lt : ∀ i : Fin k, ∃ v : Fin 6, v.1 < 4 ∧ c v = i := fun i ↦ by
      obtain ⟨v, hcv, hcdv⟩ := (isBColoring_iff.mp hb) i (hsurj.range_eq ▸ Set.mem_univ i)
      exact ⟨v, cliqueCounterexample_cdv_lt_four c hcdv, hcv⟩
    choose f hflt hfc using hcdv_lt
    have hfinj : Function.Injective (fun i : Fin k ↦ (⟨(f i).1, hflt i⟩ : Fin 4)) :=
      fun i j hij ↦ by
        have hv : f i = f j := Fin.ext (congrArg (fun x : Fin 4 ↦ x.1) hij)
        have := congrArg c hv
        rwa [hfc i, hfc j] at this
    have hle := Fintype.card_le_of_injective _ hfinj
    simp only [Fintype.card_fin] at hle
    omega
  · let col : Fin 6 → Fin 4 := fun
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 3
      | 4 => 1
      | 5 => 0
    let c : cliqueCounterexample.Coloring (Fin 4) := Coloring.mk col (by
      intro u v hadj
      fin_cases u <;> fin_cases v <;> revert hadj <;> decide)
    have hsurj : Function.Surjective c := fun i ↦ by
      fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]
    have hb : IsBColoring cliqueCounterexample c := by
      rw [isBColoring_iff]
      intro i _
      refine ⟨⟨i.1, by omega⟩, by fin_cases i <;> rfl,
        (isCDV_iff_of_surjective hsurj).mpr fun j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> first
        | exact Or.inl rfl
        | exact Or.inr ⟨0, by decide, rfl⟩
        | exact Or.inr ⟨1, by decide, rfl⟩
        | exact Or.inr ⟨2, by decide, rfl⟩
        | exact Or.inr ⟨3, by decide, rfl⟩
    exact le_bChromaticNumber (by decide) c hsurj hb

/-- `cliqueCounterexample` does not realize `(2, 1^∞)`, showing that the clique-degree condition
is not necessary for failing to realize `(2, 1^∞)`. -/
theorem not_realizes_twoOneInf_cliqueCounterexample :
    ¬ RealizesInfSeq cliqueCounterexample (consSeq 2 (constSeq 1)) := by
  classical
  rintro hreal
  obtain ⟨q, hq, hfin⟩ := realizesInfSeq_iff.mp hreal
  obtain ⟨c, hc⟩ := realizesFinSeq_iff.mp hfin
  let i₀ : Fin q := ⟨0, hq⟩
  have h2 : 2 ≤ cdvCount cliqueCounterexample c i₀ := by
    simpa [i₀] using (coloringRealizes_iff.mp hc) i₀
  have hsub : {v : Fin 6 | c v = i₀ ∧ IsCDV cliqueCounterexample c v} ⊆
      {v : Fin 6 | v.1 < 4 ∧ c v = i₀} := fun v ⟨hcv, hcdv⟩ ↦
    ⟨cliqueCounterexample_cdv_lt_four c hcdv, hcv⟩
  have hle_one : ({v : Fin 6 | v.1 < 4 ∧ c v = i₀}).ncard ≤ 1 := by
    refine (Set.ncard_le_one (Set.toFinite _)).mpr fun u hu v hv ↦ ?_
    by_contra hne
    have hadj : cliqueCounterexample.Adj u v := by
      rw [cliqueCounterexample_adj]
      exact ⟨hne, Or.inl ⟨hu.1, hv.1⟩⟩
    exact c.valid hadj (hu.2.trans hv.2.symm)
  rw [cdvCount_def] at h2
  have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hle_one
  omega

end CliqueCounterexample

end Papers.arxiv_2609_08484
