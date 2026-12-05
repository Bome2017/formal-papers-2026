module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Shapiro, "A linear upper bound on
   zero-sum Ramsey numbers of $d$-degenerate graphs in $\mathbb{Z}_p$", arXiv:2604.10864,
   https://arxiv.org/abs/2604.10864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10864.Defs
public import Papers.arxiv_2604_10864.Blueprint
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Process Two, Regularity Constancy, and Monochromatic Embedding (`arXiv:2604.10864`)

This module formalizes the second embedding process and monochromatic-embedding conclusion from
Section 3.2 of Andrey Shapiro's paper *"A linear upper bound on zero-sum Ramsey numbers of
$d$-degenerate graphs in $\mathbb{Z}_p$"* (`arXiv:2604.10864`,
`main.tex`):

1. **Single-pass Process Two dichotomy** (`claim_R_star`): given a strongly regular set `R_tau`,
   a subset `P ⊆ R_tau` sharing a common regular coloring index `ρ`, a bijection `f' : U' ≃ P`,
   and an embedding `x : J₁ ↪ R_tau \ P` avoiding the bad sets `L_u (f' u)`, either there exists
   a valid embedding triple `(f, h, h')` with at least `p` distinct star-color sums, or there
   exists a large residual subset `ℛ_P ⊆ R_tau` disjoint from `P` and `x(J₁)` on which every
   regular coloring `C j` (`j ∈ I_u w`, `w ∈ R_tau`) is constant on `(R_tau \ L_u w) ∩ ℛ_P`.
2. **Color-partition minority bound and majority color class**
   (`card_minority_le_two_mul_of_color_partition`, `exists_majority_color_class`): any
   almost-locally-constant vertex coloring on `ℛ` with at most `k'` exceptional neighbors per
   vertex has minority part of size at most `2 * k'` across any color-separating partition, and
   therefore admits a majority color class of size at least `#ℛ - 2 * k'` whenever `6 * k' < #ℛ`.
3. **Double application and monochromatic embedding** (`processTwo_dichotomy`): applying
   `claim_R_star` twice (first in `R_tau` to get `ℛ_A`, then inside `ℛ_A` to get `ℛ_B`),
   stitching constancy across `ℛ = ℛ_A ∪ ℛ_B` via `ℛ_A ∩ ℛ_B`, extracting the majority color
   class `V_H`, and applying `exists_copy_of_isDegenerate_of_card_le_jointNeighbor` yields either
   a monochromatic copy `G ⊑ c.labelGraph g` or the target embedding triple `(f, h, h')`.

## Main declarations

- `Papers.arxiv_2604_10864.claim_R_star`
- `Papers.arxiv_2604_10864.card_minority_le_two_mul_of_color_partition`
- `Papers.arxiv_2604_10864.exists_majority_color_class`
- `Papers.arxiv_2604_10864.processTwo_dichotomy`

## Source correspondence

- `main.tex` (`arXiv:2604.10864`):
  - Section 3.2, Claim `\ref{R_*}` (lines 455–467): `claim_R_star`.
  - Section 3.2, color-partition inequality (line 478):
    `card_minority_le_two_mul_of_color_partition`, `exists_majority_color_class`.
  - Section 3.2, double application of Claim `\ref{R_*}` and monochromatic embedding via
    Lemma `\ref{lem:mono}` (lines 469–480): `processTwo_dichotomy`.

## Formalization Notes

None in this module; `claim_R_star` removes the full image `𝒫` (rather than only `𝒫_*`) so that
`ℛ_P` is simultaneously disjoint from `𝒫` and satisfies the exact sharp cardinality bound
`#R_tau ≤ #ℛ_P + #P + (2 * p - 1) + 2 * d * k'`.
-/

public section

namespace Papers.arxiv_2604_10864

open SimpleGraph
open scoped Finset

/-! ### Regularity, Double-Counting, and Greedy Selection Helpers -/

section Helpers

private lemma C_eq_of_mem_I_u {R : Type*} [DecidableEq R] {p k : ℕ}
    {c : TopEdgeLabeling R (ZMod p)} {R_tau : Finset R} {C : Fin k → R → ZMod p}
    {I_u : R → Finset (Fin k)} {L_u : R → Finset R} {u : R}
    (hconst : ∀ i ∈ I_u u, ∀ w ∈ R_tau \ L_u u, ∀ w' ∈ R_tau \ L_u u,
      edgeColor c w u + C i w = edgeColor c w' u + C i w')
    {i j : Fin k} (hi : i ∈ I_u u) (hj : j ∈ I_u u)
    {w' w'' : R} (hw' : w' ∈ R_tau \ L_u u) (hw'' : w'' ∈ R_tau \ L_u u)
    (hCi : C i w' = C i w'') : C j w' = C j w'' := by
  have h1 := hconst i hi w' hw' w'' hw''
  rw [hCi] at h1
  have hedge : edgeColor c w' u = edgeColor c w'' u := add_right_cancel h1
  have h2 := hconst j hj w' hw' w'' hw''
  rw [hedge] at h2
  exact add_left_cancel h2

private lemma exists_inter_I_u_of_card_gt_half {k : ℕ} {A B : Finset (Fin k)}
    (hA : k < 2 * #A) (hB : k < 2 * #B) : (A ∩ B).Nonempty := by
  have hunion : #(A ∪ B) ≤ k := by
    calc #(A ∪ B) ≤ #(Finset.univ : Finset (Fin k)) := Finset.card_le_univ _
      _ = k := by simp
  have hadd : #(A ∪ B) + #(A ∩ B) = #A + #B := Finset.card_union_add_card_inter A B
  exact Finset.card_pos.mp (by omega)

private lemma exists_popular_index_of_card_gt_half {R : Type*} {k : ℕ}
    {S : Finset R} {I_u : R → Finset (Fin k)} (hk : 1 ≤ k)
    (hI : ∀ u ∈ S, k < 2 * #(I_u u)) :
    ∃ ρ : Fin k, #S ≤ 2 * #(S.filter fun u ↦ ρ ∈ I_u u) := by
  classical
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨ρ, -, hρ_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin k))
      (fun i ↦ #(S.filter fun u ↦ i ∈ I_u u)) hne
  refine ⟨ρ, ?_⟩
  have hdouble :
      ∑ i : Fin k, #(S.filter fun u ↦ i ∈ I_u u) = ∑ u ∈ S, #(I_u u) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp
  have hlower : #S * k ≤ 2 * ∑ u ∈ S, #(I_u u) := by
    calc #S * k = ∑ _u ∈ S, k := by simp
      _ ≤ ∑ u ∈ S, 2 * #(I_u u) := Finset.sum_le_sum fun u hu ↦ Nat.le_of_lt (hI u hu)
      _ = 2 * ∑ u ∈ S, #(I_u u) := by rw [Finset.mul_sum]
  have hupper : ∑ i : Fin k, #(S.filter fun u ↦ i ∈ I_u u) ≤
      k * #(S.filter fun u ↦ ρ ∈ I_u u) := by
    calc ∑ i : Fin k, #(S.filter fun u ↦ i ∈ I_u u)
        ≤ ∑ _i : Fin k, #(S.filter fun u ↦ ρ ∈ I_u u) :=
          Finset.sum_le_sum fun i _ ↦ hρ_max i (Finset.mem_univ i)
      _ = k * #(S.filter fun u ↦ ρ ∈ I_u u) := by simp
  have hmul : k * #S ≤ k * (2 * #(S.filter fun u ↦ ρ ∈ I_u u)) := by
    calc k * #S = #S * k := mul_comm _ _
      _ ≤ 2 * ∑ u ∈ S, #(I_u u) := hlower
      _ = 2 * ∑ i : Fin k, #(S.filter fun u ↦ i ∈ I_u u) := by rw [hdouble]
      _ ≤ 2 * (k * #(S.filter fun u ↦ ρ ∈ I_u u)) := Nat.mul_le_mul_left 2 hupper
      _ = k * (2 * #(S.filter fun u ↦ ρ ∈ I_u u)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hk

private lemma card_biUnion_neighborFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {J₁ : Finset V}
    (hdeg : ∀ v ∈ J₁, G.degree v ≤ 2 * d) :
    #(J₁.biUnion fun v ↦ G.neighborFinset v) ≤ 2 * d * #J₁ := by
  calc #(J₁.biUnion fun v ↦ G.neighborFinset v)
      ≤ ∑ v ∈ J₁, #(G.neighborFinset v) := Finset.card_biUnion_le
    _ = ∑ v ∈ J₁, G.degree v := by simp_rw [G.card_neighborFinset_eq_degree]
    _ ≤ ∑ _v ∈ J₁, (2 * d) := Finset.sum_le_sum hdeg
    _ = #J₁ * (2 * d) := by simp
    _ = 2 * d * #J₁ := mul_comm _ _

private lemma disjoint_biUnion_neighborFinset_of_isIndepSet {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {J J₁ : Finset V}
    (hJ_ind : G.IsIndepSet (J : Set V)) (hJ₁ : J₁ ⊆ J) :
    Disjoint (J₁.biUnion fun v ↦ G.neighborFinset v) J := by
  rw [Finset.disjoint_left]
  intro u hu huJ
  obtain ⟨v, hvJ₁, huv⟩ := Finset.mem_biUnion.mp hu
  have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp huv
  exact G.isIndepSet_iff.mp hJ_ind (hJ₁ hvJ₁) huJ (G.ne_of_adj hadj) hadj

private lemma card_biUnion_L_u_sdiff_le {R : Type*} [DecidableEq R]
    {L_u : R → Finset R} {k' : ℕ} {P N : Finset R}
    (hNP : N ⊆ P) (hL : ∀ u ∈ P, u ∈ L_u u ∧ #(L_u u) = k' + 1) :
    #(N.biUnion L_u \ P) ≤ #N * k' := by
  have hsub : N.biUnion L_u \ P ⊆ N.biUnion fun u ↦ L_u u \ {u} := by
    intro r hr
    rcases Finset.mem_sdiff.mp hr with ⟨hrN, hrP⟩
    obtain ⟨u, huN, hru⟩ := Finset.mem_biUnion.mp hrN
    refine Finset.mem_biUnion.mpr ⟨u, huN, Finset.mem_sdiff.mpr ⟨hru, ?_⟩⟩
    intro hru_eq
    exact hrP (Finset.mem_singleton.mp hru_eq ▸ hNP huN)
  calc #(N.biUnion L_u \ P)
      ≤ #(N.biUnion fun u ↦ L_u u \ {u}) := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ N, #(L_u u \ {u}) := Finset.card_biUnion_le
    _ = ∑ _u ∈ N, k' := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        obtain ⟨huL, hcard⟩ := hL u (hNP hu)
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr huL),
          Finset.card_singleton, hcard]
        omega
    _ = #N * k' := by simp

private lemma exists_good_embedding_into_finset {V R : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq R] {G : SimpleGraph V} [DecidableRel G.Adj] {d p k' : ℕ}
    {J₁ : Finset V} (hJ₁_card : #J₁ = p) (hJ₁_deg : ∀ v ∈ J₁, G.degree v ≤ 2 * d)
    {L_u : R → Finset R} {S P : Finset R}
    (hL : ∀ u ∈ P, u ∈ L_u u ∧ #(L_u u) = k' + 1)
    (f' : ↥(J₁.biUnion fun v ↦ G.neighborFinset v) ≃ ↥P)
    (hScard : #P + 2 * d * k' + p ≤ #S) :
    ∃ x : ↥J₁ ↪ R, (∀ v : ↥J₁, x v ∈ S \ P) ∧
      ∀ (v : ↥J₁) (u : V) (hu : u ∈ G.neighborFinset v.1),
        x v ∉ L_u (f' ⟨u, Finset.mem_biUnion.mpr ⟨v.1, v.2, hu⟩⟩).1 := by
  classical
  let eJ₁ : Fin p ≃ ↥J₁ := (Fintype.equivFinOfCardEq (by simp [hJ₁_card])).symm
  let Nimg : Fin p → Finset R := fun i ↦
    (G.neighborFinset (eJ₁ i).1).attach.image fun u ↦
      (f' ⟨u.1, Finset.mem_biUnion.mpr ⟨(eJ₁ i).1, (eJ₁ i).2, u.2⟩⟩).1
  have hNimg_sub : ∀ i : Fin p, Nimg i ⊆ P := by
    intro i r hr
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hr
    exact (f' _).2
  have hNimg_card : ∀ i : Fin p, #(Nimg i) ≤ 2 * d := by
    intro i
    calc #(Nimg i) ≤ #((G.neighborFinset (eJ₁ i).1).attach) := Finset.card_image_le
      _ = #(G.neighborFinset (eJ₁ i).1) := Finset.card_attach
      _ = G.degree (eJ₁ i).1 := G.card_neighborFinset_eq_degree _
      _ ≤ 2 * d := hJ₁_deg (eJ₁ i).1 (eJ₁ i).2
  have hstep : ∀ m (hm : m ≤ p),
      ∃ y : Fin m ↪ R,
        (∀ j : Fin m, y j ∈ S \ P) ∧
        (∀ j : Fin m, y j ∉ (Nimg ⟨j.val, lt_of_lt_of_le j.isLt hm⟩).biUnion L_u) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Function.Embedding.ofIsEmpty, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨y, hyS, hyGood⟩ := ih (Nat.le_of_succ_le hm)
      let i : Fin p := ⟨m, hm⟩
      let bad : Finset R := (Nimg i).biUnion L_u
      let forb : Finset R := P ∪ bad ∪ Finset.univ.image y
      have hbad_sdiff : #(bad \ P) ≤ 2 * d * k' := by
        calc #(bad \ P) ≤ #(Nimg i) * k' := card_biUnion_L_u_sdiff_le (hNimg_sub i) hL
          _ ≤ 2 * d * k' := Nat.mul_le_mul_right k' (hNimg_card i)
      have hforb_sub : forb ⊆ P ∪ (bad \ P) ∪ Finset.univ.image y := by
        intro r hr
        rcases Finset.mem_union.mp hr with h1 | h2
        · rcases Finset.mem_union.mp h1 with hP | hbad
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hP)
          · by_cases hrP : r ∈ P
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ hrP)
            · exact Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hbad, hrP⟩))
        · exact Finset.mem_union_right _ h2
      have hforb_card : #forb < #S := by
        have h1 : #forb ≤ #(P ∪ (bad \ P) ∪ Finset.univ.image y) := Finset.card_le_card hforb_sub
        have h2 : #(P ∪ (bad \ P) ∪ Finset.univ.image y) ≤
            #P + #(bad \ P) + #(Finset.univ.image y) := by
          calc #(P ∪ (bad \ P) ∪ Finset.univ.image y)
              ≤ #(P ∪ (bad \ P)) + #(Finset.univ.image y) := Finset.card_union_le _ _
            _ ≤ #P + #(bad \ P) + #(Finset.univ.image y) :=
                Nat.add_le_add_right (Finset.card_union_le _ _) _
        have hy_card : #(Finset.univ.image y) = m := by
          rw [Finset.card_image_of_injective _ y.injective, Finset.card_univ, Fintype.card_fin]
        omega
      have hne : (S \ forb).Nonempty := by
        refine Finset.card_pos.mp ?_
        have hle : #(S ∩ forb) ≤ #forb := Finset.card_le_card Finset.inter_subset_right
        have hsplit : #(S \ forb) + #(S ∩ forb) = #S := Finset.card_sdiff_add_card_inter S forb
        omega
      obtain ⟨w, hw⟩ := hne
      rcases Finset.mem_sdiff.mp hw with ⟨hwS, hwForb⟩
      have hwP : w ∉ P := fun h ↦ hwForb (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hwBad : w ∉ bad := fun h ↦
        hwForb (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hwRange : w ∉ Set.range y := by
        rintro ⟨j, rfl⟩
        exact hwForb (Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ j)))
      refine ⟨Fin.Embedding.snoc y hwRange, ?_, ?_⟩
      · intro j
        induction j using Fin.lastCases with
        | last =>
          simpa [Fin.Embedding.snoc_last] using Finset.mem_sdiff.mpr ⟨hwS, hwP⟩
        | cast j' =>
          simpa [Fin.Embedding.snoc_castSucc] using hyS j'
      · intro j
        induction j using Fin.lastCases with
        | last =>
          simpa [Fin.Embedding.snoc_last, i, bad] using hwBad
        | cast j' =>
          simpa [Fin.Embedding.snoc_castSucc] using hyGood j'
  obtain ⟨y, hyS, hyGood⟩ := hstep p le_rfl
  refine ⟨eJ₁.symm.toEmbedding.trans y, ?_, ?_⟩
  · intro v
    exact hyS (eJ₁.symm v)
  · intro v u hu hmem
    have hnot := hyGood (eJ₁.symm v)
    refine hnot (Finset.mem_biUnion.mpr ?_)
    let r : R := (f' ⟨u, Finset.mem_biUnion.mpr ⟨v.1, v.2, hu⟩⟩).1
    have hEq : eJ₁ ⟨(eJ₁.symm v).val, (eJ₁.symm v).isLt⟩ = v := eJ₁.apply_symm_apply v
    refine ⟨r, ?_, hmem⟩
    refine Finset.mem_image.mpr ?_
    have hu' : u ∈ G.neighborFinset (eJ₁ ⟨(eJ₁.symm v).val, (eJ₁.symm v).isLt⟩).1 := by
      simpa [hEq] using hu
    refine ⟨⟨u, hu'⟩, Finset.mem_attach _ _, ?_⟩
    simp only [r]

end Helpers

/-! ### Single-Pass Process Two Dichotomy (`claim_R_star`) -/

section ClaimRStar

/-- Single-pass Process Two dichotomy: given a strongly regular set `R_tau`, a subset `P ⊆ R_tau`
sharing a common regular coloring index `ρ`, a bijection `f'` from `J₁.biUnion G.neighborFinset`
onto `P`, and an embedding `x : J₁ ↪ R_tau \ P` avoiding every bad set `L_u (f' u)`, either there
exist injections `f : {u : V // u ∉ J} ↪ R` and `h, h' : J ↪ R` with disjoint ranges (except
`h v = h' v`) giving at least `p` vertices of `J` with distinct star-color sums, or there exists
a residual subset `ℛ_P ⊆ R_tau` disjoint from `P` and `Finset.univ.image x` with
`#R_tau ≤ #ℛ_P + #P + (2 * p - 1) + 2 * d * k'` on which every regular coloring `C j`
(`w ∈ R_tau`, `j ∈ I_u w`) is constant across `(R_tau \ L_u w) ∩ ℛ_P`. -/
theorem claim_R_star
    {V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq R]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {d p : ℕ} (hp : p.Prime) (h2d : 2 * d < p)
    {J J₁ : Finset V} (hJ_ind : G.IsIndepSet (J : Set V))
    (hJ_card : #J = 2 * p) (hJ₁_sub : J₁ ⊆ J) (hJ₁_card : #J₁ = p)
    (hJ_deg : ∀ v ∈ J, 1 ≤ G.degree v ∧ G.degree v ≤ 2 * d)
    (c : TopEdgeLabeling R (ZMod p))
    (R_tau : Finset R) (k k' : ℕ) (C : Fin k → R → ZMod p)
    (I_u : R → Finset (Fin k)) (L_u : R → Finset R)
    (hR_tau_card : Fintype.card V + p ≤ #R_tau)
    (hreg : ∀ u ∈ R_tau,
      L_u u ⊆ R_tau ∧
      u ∈ L_u u ∧
      #(L_u u) = k' + 1 ∧
      k < 2 * #(I_u u) ∧
      ∀ i ∈ I_u u, ∀ w ∈ R_tau \ L_u u, ∀ w' ∈ R_tau \ L_u u,
        edgeColor c w u + C i w = edgeColor c w' u + C i w')
    {P : Finset R} (hP_sub : P ⊆ R_tau)
    (ρ : Fin k) (hP_rho : ∀ u ∈ P, ρ ∈ I_u u)
    (f' : ↥(J₁.biUnion fun v ↦ G.neighborFinset v) ≃ ↥P)
    (x : ↥J₁ ↪ R) (hx_mem : ∀ v : ↥J₁, x v ∈ R_tau \ P)
    (hx_good : ∀ (v : ↥J₁) (u : V) (hu : u ∈ G.neighborFinset v.1),
      x v ∉ L_u (f' ⟨u, Finset.mem_biUnion.mpr ⟨v.1, v.2, hu⟩⟩).1) :
    (∃ (f : {u : V // u ∉ J} ↪ R) (h h' : ↥J ↪ R),
      (∀ u : {u : V // u ∉ J}, ∀ v : ↥J, f u ≠ h v ∧ f u ≠ h' v) ∧
      (∀ v v' : ↥J, v ≠ v' → h v ≠ h' v') ∧
      p ≤ #(Finset.univ.filter fun v : ↥J ↦
        starColorSum c (h v) (neighborImage G J f v.1) ≠
          starColorSum c (h' v) (neighborImage G J f v.1))) ∨
    (∃ ℛ_P : Finset R,
      ℛ_P ⊆ R_tau ∧
      Disjoint ℛ_P P ∧
      Disjoint ℛ_P (Finset.univ.image x) ∧
      #R_tau ≤ #ℛ_P + #P + (2 * p - 1) + 2 * d * k' ∧
      ∀ w ∈ R_tau, ∀ j ∈ I_u w,
        ∀ w' ∈ (R_tau \ L_u w) ∩ ℛ_P, ∀ w'' ∈ (R_tau \ L_u w) ∩ ℛ_P,
          C j w' = C j w'') := by
  classical
  let U' : Finset V := J₁.biUnion fun v ↦ G.neighborFinset v
  have hP_card : #P = #U' := by
    have hcard := Fintype.card_congr f'
    rw [Fintype.card_coe, Fintype.card_coe] at hcard
    exact hcard.symm
  have hU'_disj : Disjoint U' J := disjoint_biUnion_neighborFinset_of_isIndepSet hJ_ind hJ₁_sub
  let eJ₁ : Fin p ≃ ↥J₁ := (Fintype.equivFinOfCardEq (by simp [hJ₁_card])).symm
  let Nimg : Fin p → Finset R := fun i ↦
    (G.neighborFinset (eJ₁ i).1).attach.image fun u ↦
      (f' ⟨u.1, Finset.mem_biUnion.mpr ⟨(eJ₁ i).1, (eJ₁ i).2, u.2⟩⟩).1
  have hNimg_sub : ∀ i : Fin p, Nimg i ⊆ P := by
    intro i r hr
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hr
    exact (f' _).2
  have hNimg_card : ∀ i : Fin p, #(Nimg i) = G.degree (eJ₁ i).1 := by
    intro i
    have hinj : Function.Injective (fun u : {u : V // u ∈ G.neighborFinset (eJ₁ i).1} ↦
        (f' ⟨u.1, Finset.mem_biUnion.mpr ⟨(eJ₁ i).1, (eJ₁ i).2, u.2⟩⟩).1) := by
      intro u₁ u₂ heq
      exact Subtype.ext (Subtype.mk.inj (f'.injective (Subtype.ext heq)))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach,
      G.card_neighborFinset_eq_degree]
  let X : Finset R := Finset.univ.image x
  have hX_sub : X ⊆ R_tau := by
    intro r hr
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hr
    exact (Finset.mem_sdiff.mp (hx_mem v)).1
  have hX_disj_P : Disjoint X P := by
    rw [Finset.disjoint_left]
    intro r hrX hrP
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hrX
    exact (Finset.mem_sdiff.mp (hx_mem v)).2 hrP
  have hX_card : #X = p := by
    rw [Finset.card_image_of_injective _ x.injective, Finset.card_univ, Fintype.card_coe,
      hJ₁_card]
  have hind : ∀ m (hm : m ≤ p),
      (∃ y : Fin m ↪ R,
        (∀ j : Fin m, y j ∈ R_tau \ (P ∪ X)) ∧
        (∀ j : Fin m,
          starColorSum c (x (eJ₁ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩))
              (Nimg ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) ≠
            starColorSum c (y j) (Nimg ⟨j.val, lt_of_lt_of_le j.isLt hm⟩))) ∨
      (∃ (i_s : Fin p) (y : Fin i_s.val ↪ R),
        (∀ j : Fin i_s.val, y j ∈ R_tau \ (P ∪ X)) ∧
        ∀ w ∈ R_tau \ (P ∪ X ∪ Finset.univ.image y),
          starColorSum c w (Nimg i_s) = starColorSum c (x (eJ₁ i_s)) (Nimg i_s)) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact Or.inl ⟨Function.Embedding.ofIsEmpty, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
    | succ m ih =>
      intro hm
      rcases ih (Nat.le_of_succ_le hm) with ⟨y, hy_mem, hy_ne⟩ | hfail
      · let i_s : Fin p := ⟨m, hm⟩
        by_cases hex : ∃ w ∈ R_tau \ (P ∪ X ∪ Finset.univ.image y),
            starColorSum c (x (eJ₁ i_s)) (Nimg i_s) ≠ starColorSum c w (Nimg i_s)
        · obtain ⟨w, hw_mem, hw_ne⟩ := hex
          rcases Finset.mem_sdiff.mp hw_mem with ⟨hwR, hwNot⟩
          have hw_not_PX : w ∉ P ∪ X := fun h ↦ hwNot (Finset.mem_union_left _ h)
          have hw_not_range : w ∉ Set.range y := by
            rintro ⟨j, rfl⟩
            exact hwNot (Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ j)))
          refine Or.inl ⟨Fin.Embedding.snoc y hw_not_range, ?_, ?_⟩
          · intro j
            induction j using Fin.lastCases with
            | last =>
              simpa [Fin.Embedding.snoc_last] using Finset.mem_sdiff.mpr ⟨hwR, hw_not_PX⟩
            | cast j' =>
              simpa [Fin.Embedding.snoc_castSucc] using hy_mem j'
          · intro j
            induction j using Fin.lastCases with
            | last =>
              simpa [Fin.Embedding.snoc_last, i_s] using hw_ne
            | cast j' =>
              simpa [Fin.Embedding.snoc_castSucc] using hy_ne j'
        · push Not at hex
          exact Or.inr ⟨i_s, y, hy_mem, fun w hw ↦ (hex w hw).symm⟩
      · exact Or.inr hfail
  rcases hind p le_rfl with ⟨y, hy_mem, hy_ne⟩ | ⟨i_s, y, -, hy_eq⟩
  · -- Left branch: all `p` steps succeeded; extend `f'`, `h`, `h'` to all of `V`.
    left
    let X' : Finset R := Finset.univ.image y
    have hX'_sub : X' ⊆ R_tau := by
      intro r hr
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
      exact (Finset.mem_sdiff.mp (hy_mem j)).1
    have hX'_disj_PX : Disjoint X' (P ∪ X) := by
      rw [Finset.disjoint_left]
      intro r hr' hrPX
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr'
      exact (Finset.mem_sdiff.mp (hy_mem j)).2 hrPX
    have hX'_disj_P : Disjoint X' P := hX'_disj_PX.mono_right Finset.subset_union_left
    have hX'_disj_X : Disjoint X' X := hX'_disj_PX.mono_right Finset.subset_union_right
    have hX'_card : #X' = p := by
      rw [Finset.card_image_of_injective _ y.injective, Finset.card_univ, Fintype.card_fin]
    let Rem : Finset R := R_tau \ (P ∪ X ∪ X')
    have hused_sub : P ∪ X ∪ X' ⊆ R_tau :=
      Finset.union_subset (Finset.union_subset hP_sub hX_sub) hX'_sub
    have hused_card : #(P ∪ X ∪ X') = #U' + 2 * p := by
      rw [Finset.card_union_of_disjoint hX'_disj_PX.symm,
        Finset.card_union_of_disjoint hX_disj_P.symm, hP_card, hX_card, hX'_card]
      omega
    have hRem_card : #Rem = #R_tau - (#U' + 2 * p) := by
      rw [Finset.card_sdiff_of_subset hused_sub, hused_card]
    let J₂ : Finset V := J \ J₁
    have hJ₂_card : #J₂ = p := by
      rw [Finset.card_sdiff_of_subset hJ₁_sub, hJ_card, hJ₁_card]
      omega
    let V_rest : Finset V := (Finset.univ \ J) \ U'
    have hU'_sub_compl : U' ⊆ Finset.univ \ J := by
      intro u hu
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hU'_disj hu⟩
    have hU'J_le : #U' + 2 * p ≤ Fintype.card V := by
      have h1 : #(U' ∪ J) ≤ #(Finset.univ : Finset V) := Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hU'_disj, hJ_card, Finset.card_univ] at h1
      exact h1
    have hV_rest_card : #V_rest = Fintype.card V - 2 * p - #U' := by
      rw [Finset.card_sdiff_of_subset hU'_sub_compl,
        Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ, hJ_card]
    have hW_le : #J₂ ≤ #Rem := by omega
    obtain ⟨W, hW_sub, hW_card⟩ := Finset.exists_subset_card_eq hW_le
    have hZ'_le : #V_rest ≤ #(Rem \ W) := by
      rw [Finset.card_sdiff_of_subset hW_sub, hW_card]
      omega
    obtain ⟨Z', hZ'_sub, hZ'_card⟩ := Finset.exists_subset_card_eq hZ'_le
    have hW_disj_used : Disjoint W (P ∪ X ∪ X') :=
      Finset.disjoint_sdiff.symm.mono_left hW_sub
    have hZ'_disj_W : Disjoint Z' W :=
      Finset.disjoint_sdiff.symm.mono_left hZ'_sub
    have hZ'_disj_used : Disjoint Z' (P ∪ X ∪ X') :=
      Finset.disjoint_sdiff.symm.mono_left (hZ'_sub.trans Finset.sdiff_subset)
    let eZ : ↥V_rest ≃ ↥Z' := Fintype.equivOfCardEq (by simp [hZ'_card])
    let eW : ↥J₂ ≃ ↥W := Fintype.equivOfCardEq (by simp [hW_card])
    let f_fn : {u : V // u ∉ J} → R := fun u ↦
      if hu : u.1 ∈ U' then (f' ⟨u.1, hu⟩).1
      else (eZ ⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, u.2⟩, hu⟩⟩).1
    have hf_inj : Function.Injective f_fn := by
      intro u₁ u₂ heq
      dsimp only [f_fn] at heq
      split_ifs at heq with h1 h2 h2
      · exact Subtype.ext (Subtype.mk.inj (f'.injective (Subtype.ext heq)))
      · exfalso
        have hP1 : (f' ⟨u₁.1, h1⟩).1 ∈ P := (f' _).2
        have hZ2 : (f' ⟨u₁.1, h1⟩).1 ∈ Z' := heq ▸ (eZ _).2
        exact Finset.disjoint_left.mp hZ'_disj_used hZ2
          (Finset.mem_union_left _ (Finset.mem_union_left _ hP1))
      · exfalso
        have hP2 : (f' ⟨u₂.1, h2⟩).1 ∈ P := (f' _).2
        have hZ1 : (f' ⟨u₂.1, h2⟩).1 ∈ Z' := heq.symm ▸ (eZ _).2
        exact Finset.disjoint_left.mp hZ'_disj_used hZ1
          (Finset.mem_union_left _ (Finset.mem_union_left _ hP2))
      · exact Subtype.ext (Subtype.mk.inj (eZ.injective (Subtype.ext heq)))
    let h_fn : ↥J → R := fun v ↦
      if hv : v.1 ∈ J₁ then x ⟨v.1, hv⟩
      else (eW ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩).1
    have hh_inj : Function.Injective h_fn := by
      intro v₁ v₂ heq
      dsimp only [h_fn] at heq
      split_ifs at heq with h1 h2 h2
      · exact Subtype.ext (Subtype.mk.inj (x.injective heq))
      · exfalso
        have h1mem : x ⟨v₁.1, h1⟩ ∈ X := Finset.mem_image_of_mem x (Finset.mem_univ _)
        have h2mem : x ⟨v₁.1, h1⟩ ∈ W := heq ▸ (eW _).2
        exact Finset.disjoint_left.mp hW_disj_used h2mem
          (Finset.mem_union_left _ (Finset.mem_union_right _ h1mem))
      · exfalso
        have h2mem : x ⟨v₂.1, h2⟩ ∈ X := Finset.mem_image_of_mem x (Finset.mem_univ _)
        have h1mem : x ⟨v₂.1, h2⟩ ∈ W := heq.symm ▸ (eW _).2
        exact Finset.disjoint_left.mp hW_disj_used h1mem
          (Finset.mem_union_left _ (Finset.mem_union_right _ h2mem))
      · exact Subtype.ext (Subtype.mk.inj (eW.injective (Subtype.ext heq)))
    let h'_fn : ↥J → R := fun v ↦
      if hv : v.1 ∈ J₁ then y (eJ₁.symm ⟨v.1, hv⟩)
      else (eW ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩).1
    have hh'_inj : Function.Injective h'_fn := by
      intro v₁ v₂ heq
      dsimp only [h'_fn] at heq
      split_ifs at heq with h1 h2 h2
      · exact Subtype.ext (Subtype.mk.inj (eJ₁.symm.injective (y.injective heq)))
      · exfalso
        have h1mem : y (eJ₁.symm ⟨v₁.1, h1⟩) ∈ X' := Finset.mem_image_of_mem y (Finset.mem_univ _)
        have h2mem : y (eJ₁.symm ⟨v₁.1, h1⟩) ∈ W := heq ▸ (eW _).2
        exact Finset.disjoint_left.mp hW_disj_used h2mem (Finset.mem_union_right _ h1mem)
      · exfalso
        have h2mem : y (eJ₁.symm ⟨v₂.1, h2⟩) ∈ X' := Finset.mem_image_of_mem y (Finset.mem_univ _)
        have h1mem : y (eJ₁.symm ⟨v₂.1, h2⟩) ∈ W := heq.symm ▸ (eW _).2
        exact Finset.disjoint_left.mp hW_disj_used h1mem (Finset.mem_union_right _ h2mem)
      · exact Subtype.ext (Subtype.mk.inj (eW.injective (Subtype.ext heq)))
    let fEmb : {u : V // u ∉ J} ↪ R := ⟨f_fn, hf_inj⟩
    let hEmb : ↥J ↪ R := ⟨h_fn, hh_inj⟩
    let h'Emb : ↥J ↪ R := ⟨h'_fn, hh'_inj⟩
    have hf_mem : ∀ u, fEmb u ∈ P ∪ Z' := by
      intro u
      change f_fn u ∈ P ∪ Z'
      dsimp only [f_fn]
      split_ifs with hu
      · exact Finset.mem_union_left _ (f' ⟨u.1, hu⟩).2
      · exact Finset.mem_union_right _ (eZ _).2
    have hh_mem : ∀ v, hEmb v ∈ X ∪ W := by
      intro v
      change h_fn v ∈ X ∪ W
      dsimp only [h_fn]
      split_ifs with hv
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ _))
      · exact Finset.mem_union_right _ (eW _).2
    have hh'_mem : ∀ v, h'Emb v ∈ X' ∪ W := by
      intro v
      change h'_fn v ∈ X' ∪ W
      dsimp only [h'_fn]
      split_ifs with hv
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem y (Finset.mem_univ _))
      · exact Finset.mem_union_right _ (eW _).2
    refine ⟨fEmb, hEmb, h'Emb, ?_, ?_, ?_⟩
    · intro u v
      have hdisj1 : Disjoint (P ∪ Z') (X ∪ W) := by
        refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
          ⟨hX_disj_P.symm, (hW_disj_used.mono_right
            (Finset.subset_union_left.trans Finset.subset_union_left)).symm⟩,
          Finset.disjoint_union_right.mpr
          ⟨hZ'_disj_used.mono_right (Finset.subset_union_right.trans Finset.subset_union_left),
            hZ'_disj_W⟩⟩
      have hdisj2 : Disjoint (P ∪ Z') (X' ∪ W) := by
        refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
          ⟨hX'_disj_P.symm, (hW_disj_used.mono_right
            (Finset.subset_union_left.trans Finset.subset_union_left)).symm⟩,
          Finset.disjoint_union_right.mpr
          ⟨hZ'_disj_used.mono_right Finset.subset_union_right, hZ'_disj_W⟩⟩
      exact ⟨Finset.disjoint_iff_ne.mp hdisj1 _ (hf_mem u) _ (hh_mem v),
        Finset.disjoint_iff_ne.mp hdisj2 _ (hf_mem u) _ (hh'_mem v)⟩
    · intro v v' hne heq
      change h_fn v = h'_fn v' at heq
      dsimp only [h_fn, h'_fn] at heq
      split_ifs at heq with h1 h2 h2
      · have hm1 : x ⟨v.1, h1⟩ ∈ X := Finset.mem_image_of_mem x (Finset.mem_univ _)
        have hm2 : y (eJ₁.symm ⟨v'.1, h2⟩) ∈ X' := Finset.mem_image_of_mem y (Finset.mem_univ _)
        exact Finset.disjoint_left.mp hX'_disj_X (heq ▸ hm2) hm1
      · have hm1 : x ⟨v.1, h1⟩ ∈ X := Finset.mem_image_of_mem x (Finset.mem_univ _)
        have hm2 : x ⟨v.1, h1⟩ ∈ W := heq ▸ (eW _).2
        exact Finset.disjoint_left.mp hW_disj_used hm2
          (Finset.mem_union_left _ (Finset.mem_union_right _ hm1))
      · have hm2 : y (eJ₁.symm ⟨v'.1, h2⟩) ∈ X' := Finset.mem_image_of_mem y (Finset.mem_univ _)
        have hm1 : y (eJ₁.symm ⟨v'.1, h2⟩) ∈ W := heq.symm ▸ (eW _).2
        exact Finset.disjoint_left.mp hW_disj_used hm1 (Finset.mem_union_right _ hm2)
      · exact hne (Subtype.ext (Subtype.mk.inj (eW.injective (Subtype.ext heq))))
    · have hcard_sub :
          #J₁.attach ≤ #(Finset.univ.filter fun v : ↥J ↦
            starColorSum c (hEmb v) (neighborImage G J fEmb v.1) ≠
              starColorSum c (h'Emb v) (neighborImage G J fEmb v.1)) := by
        refine Finset.card_le_card_of_injOn (fun v ↦ ⟨v.1, hJ₁_sub v.2⟩) ?_ ?_
        · intro v _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          let i : Fin p := eJ₁.symm v
          have hi_eq : eJ₁ i = v := eJ₁.apply_symm_apply v
          have hNI : neighborImage G J fEmb v.1 = Nimg i := by
            ext r
            rw [mem_neighborImage]
            constructor
            · rintro ⟨u, hadj, rfl⟩
              have huN : u.1 ∈ G.neighborFinset v.1 := (G.mem_neighborFinset v.1 u.1).mpr hadj
              have huU' : u.1 ∈ U' := Finset.mem_biUnion.mpr ⟨v.1, v.2, huN⟩
              have hfval : fEmb u = (f' ⟨u.1, huU'⟩).1 := by
                change f_fn u = _
                simp [f_fn, huU']
              rw [hfval]
              refine Finset.mem_image.mpr ?_
              have huN' : u.1 ∈ G.neighborFinset (eJ₁ i).1 := by rw [hi_eq]; exact huN
              exact ⟨⟨u.1, huN'⟩, Finset.mem_attach _ _, rfl⟩
            · intro hr
              obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hr
              have huN : u.1 ∈ G.neighborFinset v.1 := by rw [← hi_eq]; exact u.2
              have hadj : G.Adj v.1 u.1 := (G.mem_neighborFinset v.1 u.1).mp huN
              have huNotJ : u.1 ∉ J := fun huJ ↦
                G.isIndepSet_iff.mp hJ_ind (hJ₁_sub v.2) huJ (G.ne_of_adj hadj) hadj
              have huU' : u.1 ∈ U' := Finset.mem_biUnion.mpr ⟨v.1, v.2, huN⟩
              refine ⟨⟨u.1, huNotJ⟩, hadj, ?_⟩
              change f_fn ⟨u.1, huNotJ⟩ = _
              simp only [f_fn, huU', ↓reduceDIte]
          have hh_val : hEmb ⟨v.1, hJ₁_sub v.2⟩ = x (eJ₁ i) := by
            change h_fn ⟨v.1, hJ₁_sub v.2⟩ = x (eJ₁ i)
            simp only [h_fn, v.2, ↓reduceDIte, hi_eq]
          have hh'_val : h'Emb ⟨v.1, hJ₁_sub v.2⟩ = y i := by
            change h'_fn ⟨v.1, hJ₁_sub v.2⟩ = y i
            simp only [h'_fn, v.2, ↓reduceDIte, i]
          rw [hNI, hh_val, hh'_val]
          exact hy_ne i
        · intro v₁ _ v₂ _ heq
          exact Subtype.ext (Subtype.mk.inj heq)
      rw [Finset.card_attach, hJ₁_card] at hcard_sub
      exact hcard_sub
  · -- Right branch: stuck at `i_s : Fin p`; construct `ℛ_P` and prove sharp size and constancy.
    right
    let Xs' : Finset R := Finset.univ.image y
    let Nstar : Finset R := Nimg i_s
    let bad : Finset R := Nstar.biUnion L_u
    let ℛ_P : Finset R := R_tau \ (P ∪ X ∪ Xs' ∪ bad)
    have hNstar_sub : Nstar ⊆ P := hNimg_sub i_s
    have hNstar_deg : #Nstar = G.degree (eJ₁ i_s).1 := hNimg_card i_s
    have hNstar_bounds : 1 ≤ #Nstar ∧ #Nstar ≤ 2 * d := by
      rw [hNstar_deg]
      exact hJ_deg (eJ₁ i_s).1 (hJ₁_sub (eJ₁ i_s).2)
    have hℛ_sub : ℛ_P ⊆ R_tau := Finset.sdiff_subset
    have hℛ_disj_P : Disjoint ℛ_P P := by
      rw [Finset.disjoint_left]
      intro r hr hP
      exact (Finset.mem_sdiff.mp hr).2
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hP)))
    have hℛ_disj_X : Disjoint ℛ_P X := by
      rw [Finset.disjoint_left]
      intro r hr hX
      exact (Finset.mem_sdiff.mp hr).2
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hX)))
    have hℛ_card : #R_tau ≤ #ℛ_P + #P + (2 * p - 1) + 2 * d * k' := by
      have hcov : R_tau ⊆ ℛ_P ∪ (P ∪ X ∪ Xs' ∪ (bad \ P)) := by
        intro r hr
        by_cases hmem : r ∈ P ∪ X ∪ Xs' ∪ bad
        · refine Finset.mem_union_right _ ?_
          rcases Finset.mem_union.mp hmem with h1 | hbad
          · exact Finset.mem_union_left _ h1
          · by_cases hrP : r ∈ P
            · exact Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_left _ hrP))
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hbad, hrP⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hr, hmem⟩)
      have hbad_sdiff : #(bad \ P) ≤ 2 * d * k' := by
        have hL_P : ∀ u ∈ P, u ∈ L_u u ∧ #(L_u u) = k' + 1 := fun u hu ↦
          ⟨(hreg u (hP_sub hu)).2.1, (hreg u (hP_sub hu)).2.2.1⟩
        calc #(bad \ P) ≤ #Nstar * k' := card_biUnion_L_u_sdiff_le hNstar_sub hL_P
          _ ≤ 2 * d * k' := Nat.mul_le_mul_right k' hNstar_bounds.2
      have hXs'_card : #Xs' = i_s.val := by
        rw [Finset.card_image_of_injective _ y.injective, Finset.card_univ, Fintype.card_fin]
      have h1 : #R_tau ≤ #ℛ_P + #P + #X + #Xs' + #(bad \ P) := by
        calc #R_tau
            ≤ #(ℛ_P ∪ (P ∪ X ∪ Xs' ∪ (bad \ P))) := Finset.card_le_card hcov
          _ ≤ #ℛ_P + #(P ∪ X ∪ Xs' ∪ (bad \ P)) := Finset.card_union_le _ _
          _ ≤ #ℛ_P + (#(P ∪ X ∪ Xs') + #(bad \ P)) :=
              Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ ≤ #ℛ_P + (#(P ∪ X) + #Xs' + #(bad \ P)) := by
              have := Finset.card_union_le (P ∪ X) Xs'; omega
          _ ≤ #ℛ_P + #P + #X + #Xs' + #(bad \ P) := by
              have := Finset.card_union_le P X; omega
      have his_lt : i_s.val < p := i_s.isLt
      omega
    -- Step 1: `C ρ` is constant across `ℛ_P` (equal to `C ρ (x (eJ₁ i_s))`).
    have hCρ_const : ∀ z ∈ ℛ_P, C ρ z = C ρ (x (eJ₁ i_s)) := by
      intro z hz
      rcases Finset.mem_sdiff.mp hz with ⟨hzR, hzNot⟩
      have hz_avail : z ∈ R_tau \ (P ∪ X ∪ Xs') :=
        Finset.mem_sdiff.mpr ⟨hzR, fun h ↦ hzNot (Finset.mem_union_left _ h)⟩
      have hstar : starColorSum c z Nstar = starColorSum c (x (eJ₁ i_s)) Nstar := hy_eq z hz_avail
      have hpoint : ∀ u ∈ Nstar,
          edgeColor c z u + C ρ z = edgeColor c (x (eJ₁ i_s)) u + C ρ (x (eJ₁ i_s)) := by
        intro u hu
        have huP : u ∈ P := hNstar_sub hu
        have huR : u ∈ R_tau := hP_sub huP
        have hz_not_L : z ∉ L_u u := fun hL ↦
          hzNot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hL⟩))
        have hx_not_L : x (eJ₁ i_s) ∉ L_u u := by
          obtain ⟨v_u, _, rfl⟩ := Finset.mem_image.mp hu
          exact hx_good (eJ₁ i_s) v_u.1 v_u.2
        exact (hreg u huR).2.2.2.2 ρ (hP_rho u huP)
          z (Finset.mem_sdiff.mpr ⟨hzR, hz_not_L⟩) (x (eJ₁ i_s))
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hx_mem (eJ₁ i_s))).1, hx_not_L⟩)
      have hsum :
          ∑ u ∈ Nstar, (edgeColor c z u + C ρ z) =
            ∑ u ∈ Nstar, (edgeColor c (x (eJ₁ i_s)) u + C ρ (x (eJ₁ i_s))) :=
        Finset.sum_congr rfl hpoint
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, ← starColorSum_def, ← starColorSum_def, hstar] at hsum
      have hmul : (#Nstar : ZMod p) * C ρ z = (#Nstar : ZMod p) * C ρ (x (eJ₁ i_s)) :=
        add_left_cancel hsum
      have hunit : IsUnit (#Nstar : ZMod p) := by
        rw [ZMod.isUnit_iff_coprime]
        exact (hp.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt hNstar_bounds.1 (lt_of_le_of_lt hNstar_bounds.2 h2d))).symm
      exact hunit.mul_left_cancel hmul
    -- Step 2: transfer constancy of `C j` to `(R_tau \ L_u w) ∩ ℛ_P` for EVERY `w ∈ R_tau`.
    refine ⟨ℛ_P, hℛ_sub, hℛ_disj_P, hℛ_disj_X, hℛ_card, ?_⟩
    intro w hw j hj w' hw' w'' hw''
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < #Nstar)
    have hu₀P : u₀ ∈ P := hNstar_sub hu₀
    have hu₀R : u₀ ∈ R_tau := hP_sub hu₀P
    rcases Finset.mem_inter.mp hw' with ⟨hw'L, hw'ℛ⟩
    rcases Finset.mem_inter.mp hw'' with ⟨hw''L, hw''ℛ⟩
    have hw'_u₀ : w' ∈ R_tau \ L_u u₀ :=
      Finset.mem_sdiff.mpr ⟨hℛ_sub hw'ℛ, fun hL ↦ (Finset.mem_sdiff.mp hw'ℛ).2
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u₀, hu₀, hL⟩))⟩
    have hw''_u₀ : w'' ∈ R_tau \ L_u u₀ :=
      Finset.mem_sdiff.mpr ⟨hℛ_sub hw''ℛ, fun hL ↦ (Finset.mem_sdiff.mp hw''ℛ).2
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u₀, hu₀, hL⟩))⟩
    obtain ⟨q, hq⟩ := exists_inter_I_u_of_card_gt_half (hreg w hw).2.2.2.1 (hreg u₀ hu₀R).2.2.2.1
    rcases Finset.mem_inter.mp hq with ⟨hqw, hqu₀⟩
    have hCρ_eq : C ρ w' = C ρ w'' := (hCρ_const w' hw'ℛ).trans (hCρ_const w'' hw''ℛ).symm
    have hCq_eq : C q w' = C q w'' :=
      C_eq_of_mem_I_u (hreg u₀ hu₀R).2.2.2.2 (hP_rho u₀ hu₀P) hqu₀ hw'_u₀ hw''_u₀ hCρ_eq
    exact C_eq_of_mem_I_u (hreg w hw).2.2.2.2 hqw hj hw'L hw''L hCq_eq

end ClaimRStar

/-! ### Color-Partition Minority Bound and Majority Color Class -/

section PartitionBound

/-- If `D ∪ D' = ℛ` is a disjoint partition with `#D' ≤ #D` separating a vertex coloring
`C_val : R → Γ` (`C_val x ≠ C_val x'` across `D × D'`), and every vertex `x ∈ ℛ` has at most `k'`
neighbors in `ℛ \ {x}` whose edge color disagrees with `C_val x`, then `#D' ≤ 2 * k'`. -/
theorem card_minority_le_two_mul_of_color_partition
    {R Γ : Type*} [Zero Γ] [DecidableEq R] [DecidableEq Γ]
    (c : TopEdgeLabeling R Γ) (ℛ D D' : Finset R) (C_val : R → Γ) (k' : ℕ)
    (hunion : D ∪ D' = ℛ) (hdisj : Disjoint D D') (hle : #D' ≤ #D)
    (hsep : ∀ x ∈ D, ∀ x' ∈ D', C_val x ≠ C_val x')
    (hbad : ∀ x ∈ ℛ, #(ℛ.filter fun y ↦ y ≠ x ∧ edgeColor c x y ≠ C_val x) ≤ k') :
    #D' ≤ 2 * k' := by
  by_cases hD0 : #D = 0
  · omega
  · have hD_sub : D ⊆ ℛ := hunion ▸ Finset.subset_union_left
    have hD'_sub : D' ⊆ ℛ := hunion ▸ Finset.subset_union_right
    let E₁ : Finset (R × R) :=
      (D ×ˢ D').filter fun p ↦ p.2 ≠ p.1 ∧ edgeColor c p.1 p.2 ≠ C_val p.1
    let E₂ : Finset (R × R) :=
      (D ×ˢ D').filter fun p ↦ p.1 ≠ p.2 ∧ edgeColor c p.2 p.1 ≠ C_val p.2
    have hcov : D ×ˢ D' ⊆ E₁ ∪ E₂ := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have hne : p.1 ≠ p.2 := Finset.disjoint_iff_ne.mp hdisj p.1 hp1 p.2 hp2
      by_cases h1 : edgeColor c p.1 p.2 ≠ C_val p.1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hne.symm, h1⟩)
      · push Not at h1
        have h2 : edgeColor c p.2 p.1 ≠ C_val p.2 := by
          rw [edgeColor_comm, h1]
          exact hsep p.1 hp1 p.2 hp2
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hne, h2⟩)
    have hE₁ : #E₁ ≤ #D * k' := by
      have hsub : E₁ ⊆ D.biUnion fun x ↦
          (ℛ.filter fun y ↦ y ≠ x ∧ edgeColor c x y ≠ C_val x).image fun y ↦ (x, y) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpProd, hne, hcol⟩
        rcases Finset.mem_product.mp hpProd with ⟨hp1, hp2⟩
        exact Finset.mem_biUnion.mpr ⟨p.1, hp1, Finset.mem_image.mpr
          ⟨p.2, Finset.mem_filter.mpr ⟨hD'_sub hp2, hne, hcol⟩, rfl⟩⟩
      calc #E₁
          ≤ #(D.biUnion fun x ↦
              (ℛ.filter fun y ↦ y ≠ x ∧ edgeColor c x y ≠ C_val x).image fun y ↦ (x, y)) :=
            Finset.card_le_card hsub
        _ ≤ ∑ x ∈ D,
              #((ℛ.filter fun y ↦ y ≠ x ∧ edgeColor c x y ≠ C_val x).image fun y ↦ (x, y)) :=
            Finset.card_biUnion_le
        _ ≤ ∑ x ∈ D, #(ℛ.filter fun y ↦ y ≠ x ∧ edgeColor c x y ≠ C_val x) :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ ≤ ∑ _x ∈ D, k' := Finset.sum_le_sum fun x hx ↦ hbad x (hD_sub hx)
        _ = #D * k' := by simp
    have hE₂ : #E₂ ≤ #D' * k' := by
      have hsub : E₂ ⊆ D'.biUnion fun x' ↦
          (ℛ.filter fun y ↦ y ≠ x' ∧ edgeColor c x' y ≠ C_val x').image fun y ↦ (y, x') := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpProd, hne, hcol⟩
        rcases Finset.mem_product.mp hpProd with ⟨hp1, hp2⟩
        exact Finset.mem_biUnion.mpr ⟨p.2, hp2, Finset.mem_image.mpr
          ⟨p.1, Finset.mem_filter.mpr ⟨hD_sub hp1, hne, hcol⟩, rfl⟩⟩
      calc #E₂
          ≤ #(D'.biUnion fun x' ↦
              (ℛ.filter fun y ↦ y ≠ x' ∧ edgeColor c x' y ≠ C_val x').image fun y ↦ (y, x')) :=
            Finset.card_le_card hsub
        _ ≤ ∑ x' ∈ D',
              #((ℛ.filter fun y ↦ y ≠ x' ∧ edgeColor c x' y ≠ C_val x').image fun y ↦ (y, x')) :=
            Finset.card_biUnion_le
        _ ≤ ∑ x' ∈ D', #(ℛ.filter fun y ↦ y ≠ x' ∧ edgeColor c x' y ≠ C_val x') :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ ≤ ∑ _x' ∈ D', k' := Finset.sum_le_sum fun x' hx' ↦ hbad x' (hD'_sub hx')
        _ = #D' * k' := by simp
    have hmul : #D * #D' ≤ #D * (2 * k') := by
      calc #D * #D' = #(D ×ˢ D') := (Finset.card_product D D').symm
        _ ≤ #(E₁ ∪ E₂) := Finset.card_le_card hcov
        _ ≤ #E₁ + #E₂ := Finset.card_union_le E₁ E₂
        _ ≤ #D * k' + #D' * k' := Nat.add_le_add hE₁ hE₂
        _ ≤ #D * k' + #D * k' := Nat.add_le_add_left (Nat.mul_le_mul_right k' hle) _
        _ = #D * (2 * k') := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pos_of_ne_zero hD0)

/-- If every vertex `x ∈ ℛ` has at most `k'` neighbors in `ℛ \ {x}` whose edge color disagrees
with `C_val x`, and `6 * k' < #ℛ`, then there exists a majority color `g` attained by at least
`#ℛ - 2 * k'` vertices of `ℛ`. -/
theorem exists_majority_color_class
    {R Γ : Type*} [Zero Γ] [DecidableEq R] [DecidableEq Γ]
    (c : TopEdgeLabeling R Γ) (ℛ : Finset R) (C_val : R → Γ) (k' : ℕ)
    (hcard : 6 * k' < #ℛ)
    (hbad : ∀ x ∈ ℛ, #(ℛ.filter fun y ↦ y ≠ x ∧ edgeColor c x y ≠ C_val x) ≤ k') :
    ∃ g : Γ, #ℛ - 2 * k' ≤ #(ℛ.filter fun x ↦ C_val x = g) := by
  have hℛ_ne : ℛ.Nonempty := Finset.card_pos.mp (by omega)
  let cols : Finset Γ := ℛ.image C_val
  have hcols_ne : cols.Nonempty := hℛ_ne.image C_val
  let cls : Γ → Finset R := fun g ↦ ℛ.filter fun x ↦ C_val x = g
  obtain ⟨g₀, -, hg₀_max⟩ := Finset.exists_max_image cols (fun g ↦ #(cls g)) hcols_ne
  let D₀ : Finset R := cls g₀
  let D₀' : Finset R := ℛ \ D₀
  have hD₀_sub : D₀ ⊆ ℛ := Finset.filter_subset _ _
  have hD₀_union : D₀ ∪ D₀' = ℛ := Finset.union_sdiff_of_subset hD₀_sub
  have hD₀_disj : Disjoint D₀ D₀' := Finset.disjoint_sdiff
  have hD₀_sep : ∀ x ∈ D₀, ∀ x' ∈ D₀', C_val x ≠ C_val x' := by
    intro x hx x' hx' heq
    have hx_eq : C_val x = g₀ := (Finset.mem_filter.mp hx).2
    rcases Finset.mem_sdiff.mp hx' with ⟨hx'ℛ, hx'not⟩
    exact hx'not (Finset.mem_filter.mpr ⟨hx'ℛ, heq.symm.trans hx_eq⟩)
  by_cases hmaj : #D₀' ≤ #D₀
  · have hbound : #D₀' ≤ 2 * k' :=
      card_minority_le_two_mul_of_color_partition c ℛ D₀ D₀' C_val k'
        hD₀_union hD₀_disj hmaj hD₀_sep hbad
    have hadd : #D₀ + #D₀' = #ℛ := by
      rw [← Finset.card_union_of_disjoint hD₀_disj, hD₀_union]
    exact ⟨g₀, by change #ℛ - 2 * k' ≤ #D₀; omega⟩
  · exfalso
    have hlt : #D₀ < #D₀' := lt_of_not_ge hmaj
    by_cases hthird : #ℛ ≤ 3 * #D₀
    · have hbound : #D₀ ≤ 2 * k' :=
        card_minority_le_two_mul_of_color_partition c ℛ D₀' D₀ C_val k'
          (by rw [Finset.union_comm, hD₀_union]) hD₀_disj.symm (le_of_lt hlt)
          (fun x hx x' hx' ↦ (hD₀_sep x' hx' x hx).symm) hbad
      omega
    · have hsmall : ∀ g ∈ cols, 3 * #(cls g) < #ℛ := fun g hg ↦ by
        have hle : #(cls g) ≤ #D₀ := hg₀_max g hg
        omega
      let blk : Finset Γ → Finset R := fun S ↦ ℛ.filter fun x ↦ C_val x ∈ S
      let ℱ : Finset (Finset Γ) := cols.powerset.filter fun S ↦ #ℛ ≤ 3 * #(blk S)
      have hcols_mem : cols ∈ ℱ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩
        have hblk : blk cols = ℛ := by
          ext x
          simp only [blk, cols, Finset.mem_filter, Finset.mem_image, and_iff_left_iff_imp]
          exact fun hx ↦ ⟨x, hx, rfl⟩
        rw [hblk]
        omega
      obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image ℱ Finset.card ⟨cols, hcols_mem⟩
      rcases Finset.mem_filter.mp hS_mem with ⟨hS_pow, hS_ge⟩
      have hS_sub : S ⊆ cols := Finset.mem_powerset.mp hS_pow
      have hS_ne : S.Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        subst hEmp
        have hblk0 : blk ∅ = ∅ := by ext x; simp [blk]
        rw [hblk0, Finset.card_empty] at hS_ge
        omega
      obtain ⟨g, hgS⟩ := hS_ne
      let S' : Finset Γ := S.erase g
      have hS'_not : S' ∉ ℱ := by
        intro hmem
        have hle := hS_min S' hmem
        have hlt_card : #S' < #S := Finset.card_erase_lt_of_mem hgS
        omega
      have hS'_lt : 3 * #(blk S') < #ℛ := by
        by_contra hge
        push Not at hge
        exact hS'_not (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.erase_subset g S).trans hS_sub), hge⟩)
      have hblk_split : blk S = blk S' ∪ cls g := by
        ext x
        simp only [blk, cls, S', Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hxℛ, hxS⟩
          by_cases hxg : C_val x = g
          · exact Or.inr ⟨hxℛ, hxg⟩
          · exact Or.inl ⟨hxℛ, hxg, hxS⟩
        · rintro (⟨hxℛ, -, hxS⟩ | ⟨hxℛ, rfl⟩)
          · exact ⟨hxℛ, hxS⟩
          · exact ⟨hxℛ, hgS⟩
      have hblk_disj : Disjoint (blk S') (cls g) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_erase.mp (Finset.mem_filter.mp hx1).2).1 (Finset.mem_filter.mp hx2).2
      have hblk_card : #(blk S) = #(blk S') + #(cls g) := by
        rw [hblk_split, Finset.card_union_of_disjoint hblk_disj]
      have hS_upper : 3 * #(blk S) < 2 * #ℛ := by
        have hg_small := hsmall g (hS_sub hgS)
        omega
      let A : Finset R := blk S
      let B : Finset R := ℛ \ A
      have hA_eq : #A = #(blk S) := rfl
      have hA_sub : A ⊆ ℛ := Finset.filter_subset _ _
      have hAB_union : A ∪ B = ℛ := Finset.union_sdiff_of_subset hA_sub
      have hAB_disj : Disjoint A B := Finset.disjoint_sdiff
      have hAB_add : #A + #B = #ℛ := by
        rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
      have hAB_sep : ∀ x ∈ A, ∀ x' ∈ B, C_val x ≠ C_val x' := by
        intro x hx x' hx' heq
        have hxS : C_val x ∈ S := (Finset.mem_filter.mp hx).2
        rcases Finset.mem_sdiff.mp hx' with ⟨hx'ℛ, hx'not⟩
        exact hx'not (Finset.mem_filter.mpr ⟨hx'ℛ, heq ▸ hxS⟩)
      by_cases hAB : #A ≤ #B
      · have hbound : #A ≤ 2 * k' :=
          card_minority_le_two_mul_of_color_partition c ℛ B A C_val k'
            (by rw [Finset.union_comm, hAB_union]) hAB_disj.symm hAB
            (fun x hx x' hx' ↦ (hAB_sep x' hx' x hx).symm) hbad
        omega
      · have hbound : #B ≤ 2 * k' :=
          card_minority_le_two_mul_of_color_partition c ℛ A B C_val k'
            hAB_union hAB_disj (le_of_not_ge hAB) hAB_sep hbad
        omega

end PartitionBound

/-! ### Double Application of Process Two and Monochromatic Embedding -/

section ProcessTwoDichotomy

/-- **Process Two dichotomy**: given a `d`-degenerate graph `G` with `2 * (d + 1)^2 * p ≤ |V(G)|`,
a prime `p > 2 * d`, an independent set `J ⊆ V(G)` of size `2 * p` whose vertices have degrees in
`[1, 2 * d]`, and a strongly regular vertex set `R_tau` of size at least
`|V(G)| + p + (2 + 3 * d) * k'` (with `k' < p`), either `c` contains a monochromatic copy of `G`
in some color `g : ZMod p`, or there exist injections `f : {u : V // u ∉ J} ↪ R` and
`h, h' : J ↪ R` satisfying the disjointness and star-sum diversity conditions for `p` vertices
of `J`. -/
theorem processTwo_dichotomy
    {V R : Type*} [Fintype V] [DecidableEq V] [DecidableEq R]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {d p : ℕ} (hG : G.IsDegenerate d) (hp : p.Prime) (h2d : 2 * d < p)
    (hn : 2 * (d + 1) ^ 2 * p ≤ Fintype.card V)
    {J : Finset V} (hJ_ind : G.IsIndepSet (J : Set V)) (hJ_card : #J = 2 * p)
    (hJ_deg : ∀ v ∈ J, 1 ≤ G.degree v ∧ G.degree v ≤ 2 * d)
    (c : TopEdgeLabeling R (ZMod p))
    (R_tau : Finset R) (k k' : ℕ) (C : Fin k → R → ZMod p)
    (I_u : R → Finset (Fin k)) (L_u : R → Finset R)
    (hk_pos : 1 ≤ k) (hk'_lt : k' < p)
    (hR_tau_card : Fintype.card V + p + (2 + 3 * d) * k' ≤ #R_tau)
    (hreg : ∀ u ∈ R_tau,
      L_u u ⊆ R_tau ∧
      u ∈ L_u u ∧
      #(L_u u) = k' + 1 ∧
      k < 2 * #(I_u u) ∧
      ∀ i ∈ I_u u, ∀ w ∈ R_tau \ L_u u, ∀ w' ∈ R_tau \ L_u u,
        edgeColor c w u + C i w = edgeColor c w' u + C i w') :
    (∃ g : ZMod p, G ⊑ c.labelGraph g) ∨
    (∃ (f : {u : V // u ∉ J} ↪ R) (h h' : ↥J ↪ R),
      (∀ u : {u : V // u ∉ J}, ∀ v : ↥J, f u ≠ h v ∧ f u ≠ h' v) ∧
      (∀ v v' : ↥J, v ≠ v' → h v ≠ h' v') ∧
      p ≤ #(Finset.univ.filter fun v : ↥J ↦
        starColorSum c (h v) (neighborImage G J f v.1) ≠
          starColorSum c (h' v) (neighborImage G J f v.1))) := by
  classical
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hd_pos : 1 ≤ d := by
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < #J)
    have hdeg := hJ_deg v₀ hv₀
    omega
  have hp_ge3 : 3 ≤ p := by omega
  have hdd : d ≤ d * d := Nat.le_mul_self d
  have h2dd : 2 * d ≤ 2 * (d * d) := Nat.mul_le_mul_left 2 hdd
  have hn_exp : (2 * (d * d) + 4 * d + 2) * p ≤ Fintype.card V := by
    have hring : 2 * (d + 1) ^ 2 * p = (2 * (d * d) + 4 * d + 2) * p := by ring
    omega
  -- Fix a subset `J₁ ⊆ J` of size `p` and its neighborhood `U'`.
  obtain ⟨J₁, hJ₁_sub, hJ₁_card⟩ := Finset.exists_subset_card_eq (by omega : p ≤ #J)
  let U' : Finset V := J₁.biUnion fun v ↦ G.neighborFinset v
  have hJ₁_deg : ∀ v ∈ J₁, G.degree v ≤ 2 * d := fun v hv ↦ (hJ_deg v (hJ₁_sub hv)).2
  have hU'_le : #U' ≤ 2 * d * p := by
    simpa [U', hJ₁_card] using card_biUnion_neighborFinset_le hJ₁_deg
  have hL_Rtau : ∀ u ∈ R_tau, u ∈ L_u u ∧ #(L_u u) = k' + 1 := fun u hu ↦
    ⟨(hreg u hu).2.1, (hreg u hu).2.2.1⟩
  -- First application of `claim_R_star` inside `R_tau`.
  obtain ⟨ρ₁, hρ₁⟩ := exists_popular_index_of_card_gt_half hk_pos
    fun u hu ↦ (hreg u hu).2.2.2.1
  let T₁ : Finset R := R_tau.filter fun u ↦ ρ₁ ∈ I_u u
  have hT₁_eq : #T₁ = #(R_tau.filter fun u ↦ ρ₁ ∈ I_u u) := rfl
  have hU'_le_T₁ : #U' ≤ #T₁ := by
    have h4dp : 4 * d * p ≤ (2 * (d * d) + 4 * d + 2) * p :=
      Nat.mul_le_mul_right p (by omega)
    have h2U' : 2 * #U' ≤ #R_tau := by
      calc 2 * #U' ≤ 2 * (2 * d * p) := Nat.mul_le_mul_left 2 hU'_le
        _ = 4 * d * p := by ring
        _ ≤ Fintype.card V := le_trans h4dp hn_exp
        _ ≤ #R_tau := by omega
    have hle : 2 * #U' ≤ 2 * #T₁ := by rw [hT₁_eq]; exact le_trans h2U' hρ₁
    omega
  obtain ⟨A, hA_sub_T₁, hA_card⟩ := Finset.exists_subset_card_eq hU'_le_T₁
  have hA_sub : A ⊆ R_tau := hA_sub_T₁.trans (Finset.filter_subset _ _)
  have hA_rho : ∀ u ∈ A, ρ₁ ∈ I_u u := fun u hu ↦ (Finset.mem_filter.mp (hA_sub_T₁ hu)).2
  let f_a : ↥U' ≃ ↥A := Fintype.equivOfCardEq (by simp [hA_card])
  have hA_greedy_card : #A + 2 * d * k' + p ≤ #R_tau := by
    have h2dp_le : 2 * d * p ≤ (2 * (d * d) + 4 * d + 2) * p :=
      Nat.mul_le_mul_right p (by omega)
    have h2dk_le : 2 * d * k' ≤ (2 + 3 * d) * k' := Nat.mul_le_mul_right k' (by omega)
    omega
  obtain ⟨x_a, hxa_mem, hxa_good⟩ := exists_good_embedding_into_finset hJ₁_card hJ₁_deg
    (fun u hu ↦ hL_Rtau u (hA_sub hu)) f_a hA_greedy_card
  rcases claim_R_star hp h2d hJ_ind hJ_card hJ₁_sub hJ₁_card hJ_deg c R_tau k k' C I_u L_u
      (by omega) hreg hA_sub ρ₁ hA_rho f_a x_a hxa_mem hxa_good with hEmb | hRA
  · exact Or.inr hEmb
  obtain ⟨ℛ_A, hℛA_sub, -, -, hℛA_card_raw, hℛA_const⟩ := hRA
  -- Sharp lower bound on `#ℛ_A`.
  have hℛA_ge_add : Fintype.card V + (2 + d) * k' + 1 ≤ #ℛ_A + (1 + 2 * d) * p := by
    have h1 : (2 + 3 * d) * k' = (2 + d) * k' + 2 * d * k' := by ring
    have h2 : (1 + 2 * d) * p + (p - 1) = 2 * d * p + (2 * p - 1) := by
      have : (1 + 2 * d) * p + p = 2 * d * p + 2 * p := by ring
      omega
    omega
  have hℛA_poly : (2 * (d * d) + 2 * d + 1) * p + (2 + d) * k' + 1 ≤ #ℛ_A := by
    have hsplit : (2 * (d * d) + 4 * d + 2) * p =
        (2 * (d * d) + 2 * d + 1) * p + (1 + 2 * d) * p := by ring
    omega
  -- Second application of `claim_R_star` inside `ℛ_A`.
  obtain ⟨ρ₂, hρ₂⟩ := exists_popular_index_of_card_gt_half hk_pos
    fun u hu ↦ (hreg u (hℛA_sub hu)).2.2.2.1
  let T₂ : Finset R := ℛ_A.filter fun u ↦ ρ₂ ∈ I_u u
  have hT₂_eq : #T₂ = #(ℛ_A.filter fun u ↦ ρ₂ ∈ I_u u) := rfl
  have hU'_le_T₂ : #U' ≤ #T₂ := by
    have h4d_le : 4 * d ≤ 2 * (d * d) + 2 * d + 1 := by omega
    have h4dp : 4 * d * p ≤ (2 * (d * d) + 2 * d + 1) * p := Nat.mul_le_mul_right p h4d_le
    have h2U' : 2 * #U' ≤ #ℛ_A := by
      calc 2 * #U' ≤ 2 * (2 * d * p) := Nat.mul_le_mul_left 2 hU'_le
        _ = 4 * d * p := by ring
        _ ≤ (2 * (d * d) + 2 * d + 1) * p := h4dp
        _ ≤ #ℛ_A := by omega
    have hle : 2 * #U' ≤ 2 * #T₂ := by rw [hT₂_eq]; exact le_trans h2U' hρ₂
    omega
  obtain ⟨B, hB_sub_T₂, hB_card⟩ := Finset.exists_subset_card_eq hU'_le_T₂
  have hB_sub_ℛA : B ⊆ ℛ_A := hB_sub_T₂.trans (Finset.filter_subset _ _)
  have hB_sub : B ⊆ R_tau := hB_sub_ℛA.trans hℛA_sub
  have hB_rho : ∀ u ∈ B, ρ₂ ∈ I_u u := fun u hu ↦ (Finset.mem_filter.mp (hB_sub_T₂ hu)).2
  let f_b : ↥U' ≃ ↥B := Fintype.equivOfCardEq (by simp [hB_card])
  have hB_greedy_card : #B + 2 * d * k' + p ≤ #ℛ_A := by
    have hdk_le : d * k' ≤ 2 * (d * d) * p := by
      calc d * k' ≤ d * p := Nat.mul_le_mul_left d (le_of_lt hk'_lt)
        _ ≤ (2 * (d * d)) * p := Nat.mul_le_mul_right p (by omega)
    have hdk2 : d * k' ≤ (2 + d) * k' := Nat.mul_le_mul_right k' (by omega)
    have hsum1 : 2 * d * p + p + 2 * d * k' = (2 * d + 1) * p + d * k' + d * k' := by ring
    have hsum2 : (2 * (d * d) + 2 * d + 1) * p = (2 * d + 1) * p + 2 * (d * d) * p := by ring
    omega
  obtain ⟨x_b, hxb_mem_ℛA, hxb_good⟩ :=
    exists_good_embedding_into_finset hJ₁_card hJ₁_deg
      (fun u hu ↦ hL_Rtau u (hB_sub hu)) f_b hB_greedy_card
  have hxb_mem_Rtau : ∀ v : ↥J₁, x_b v ∈ R_tau \ B := fun v ↦ by
    rcases Finset.mem_sdiff.mp (hxb_mem_ℛA v) with ⟨hvℛA, hvNotB⟩
    exact Finset.mem_sdiff.mpr ⟨hℛA_sub hvℛA, hvNotB⟩
  rcases claim_R_star hp h2d hJ_ind hJ_card hJ₁_sub hJ₁_card hJ_deg c R_tau k k' C I_u L_u
      (by omega) hreg hB_sub ρ₂ hB_rho f_b x_b hxb_mem_Rtau hxb_good with hEmb | hRB
  · exact Or.inr hEmb
  obtain ⟨ℛ_B, hℛB_sub, hℛB_disj_B, hℛB_disj_ℬ, hℛB_card_raw, hℛB_const⟩ := hRB
  -- Combine `ℛ := ℛ_A ∪ ℛ_B` and bound both `#ℛ` and `#(ℛ_A ∩ ℛ_B)`.
  left
  let ℛ : Finset R := ℛ_A ∪ ℛ_B
  have hℛ_sub : ℛ ⊆ R_tau := Finset.union_subset hℛA_sub hℛB_sub
  let ℬ : Finset R := Finset.univ.image x_b
  have hℬ_sub_ℛA : ℬ ⊆ ℛ_A := by
    intro r hr
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hr
    exact (Finset.mem_sdiff.mp (hxb_mem_ℛA v)).1
  have hℬ_disj_B : Disjoint ℬ B := by
    rw [Finset.disjoint_left]
    intro r hrℬ hrB
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hrℬ
    exact (Finset.mem_sdiff.mp (hxb_mem_ℛA v)).2 hrB
  have hℬ_card : #ℬ = p := by
    rw [Finset.card_image_of_injective _ x_b.injective, Finset.card_univ, Fintype.card_coe,
      hJ₁_card]
  have hℛ_card_ge : Fintype.card V + (2 + d) * k' + 1 ≤ #ℛ := by
    have hsub_ℛ : ℛ_B ∪ (B ∪ ℬ) ⊆ ℛ :=
      Finset.union_subset Finset.subset_union_right
        ((Finset.union_subset hB_sub_ℛA hℬ_sub_ℛA).trans Finset.subset_union_left)
    have hdisj_RB : Disjoint ℛ_B (B ∪ ℬ) :=
      Finset.disjoint_union_right.mpr ⟨hℛB_disj_B, hℛB_disj_ℬ⟩
    have hle1 : #ℛ_B + #B + #ℬ ≤ #ℛ := by
      calc #ℛ_B + #B + #ℬ
          = #ℛ_B + (#B + #ℬ) := by omega
        _ = #ℛ_B + #(B ∪ ℬ) := by rw [Finset.card_union_of_disjoint hℬ_disj_B.symm]
        _ = #(ℛ_B ∪ (B ∪ ℬ)) := (Finset.card_union_of_disjoint hdisj_RB).symm
        _ ≤ #ℛ := Finset.card_le_card hsub_ℛ
    have h1 : (2 + 3 * d) * k' = (2 + d) * k' + 2 * d * k' := by ring
    omega
  have hinter_gt : k' + 1 < #(ℛ_A ∩ ℛ_B) := by
    have hunion_le : #(ℛ_A ∪ ℛ_B) ≤ #R_tau := Finset.card_le_card hℛ_sub
    have hadd_inter : #(ℛ_A ∪ ℛ_B) + #(ℛ_A ∩ ℛ_B) = #ℛ_A + #ℛ_B :=
      Finset.card_union_add_card_inter ℛ_A ℛ_B
    have hRA_le : #R_tau ≤ #ℛ_A + 2 * d * p + (2 * p - 1) + 2 * d * k' := by omega
    have hRB_le : #R_tau ≤ #ℛ_B + 2 * d * p + (2 * p - 1) + 2 * d * k' := by omega
    have hR_sum : 2 * #R_tau ≤ (#ℛ_A + #ℛ_B) + (4 * d + 4) * p - 2 + 4 * d * k' := by
      have hring : 2 * d * p + (2 * p - 1) + (2 * d * p + (2 * p - 1)) =
          (4 * d + 4) * p - 2 := by
        have : 2 * d * p + 2 * p + 2 * d * p + 2 * p = (4 * d + 4) * p := by ring
        omega
      have hk_ring : 2 * d * k' + 2 * d * k' = 4 * d * k' := by ring
      omega
    have hR_bound : #R_tau + 2 ≤ #(ℛ_A ∩ ℛ_B) + (4 * d + 4) * p + 4 * d * k' := by
      have hpos4 : 2 ≤ (4 * d + 4) * p := by
        calc 2 ≤ 8 * 1 := by omega
          _ ≤ (4 * d + 4) * p := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hdm1 : (d - 1) * k' ≤ (d - 1) * p := Nat.mul_le_mul_left (d - 1) (le_of_lt hk'_lt)
    have hdp_le : d * p ≤ 2 * (d * d) * p := Nat.mul_le_mul_right p (by omega)
    have hsplit_k : (4 * d + 1) * k' = (3 * d + 2) * k' + (d - 1) * k' := by
      have h1 : 4 * d + 1 = (3 * d + 2) + (d - 1) := by omega
      rw [h1, Nat.add_mul]
    have hsplit_p : p + (d - 1) * p = d * p := by
      have h1 : 1 + (d - 1) = d := by omega
      calc p + (d - 1) * p = (1 + (d - 1)) * p := by ring
        _ = d * p := by rw [h1]
    have hcomp :
        (4 * d + 4) * p + 4 * d * k' + (k' + 2) ≤
          (2 * (d * d) + 4 * d + 2) * p + p + (2 + 3 * d) * k' + 2 := by
      have hL : (4 * d + 4) * p + 4 * d * k' + (k' + 2) =
          (4 * d + 3) * p + p + (4 * d + 1) * k' + 2 := by ring
      have hR : (2 * (d * d) + 4 * d + 2) * p + p + (2 + 3 * d) * k' + 2 =
          (4 * d + 3) * p + 2 * (d * d) * p + (3 * d + 2) * k' + 2 := by ring
      omega
    omega
  -- Stitch constancy of `edgeColor c w ·` on `ℛ \ L_u w` for every `w ∈ ℛ`.
  have hconst_edge : ∀ w ∈ ℛ, ∃ g_w : ZMod p,
      ∀ w' ∈ ℛ, w' ∉ L_u w → edgeColor c w w' = g_w := by
    intro w hw
    have hwR : w ∈ R_tau := hℛ_sub hw
    have hinter_ne : ((ℛ_A ∩ ℛ_B) \ L_u w).Nonempty := by
      refine Finset.card_pos.mp ?_
      have hLw : #(L_u w) = k' + 1 := (hreg w hwR).2.2.1
      have hle : #((ℛ_A ∩ ℛ_B) ∩ L_u w) ≤ #(L_u w) :=
        Finset.card_le_card Finset.inter_subset_right
      have hsplit := Finset.card_sdiff_add_card_inter (ℛ_A ∩ ℛ_B) (L_u w)
      omega
    obtain ⟨u₀, hu₀⟩ := hinter_ne
    rcases Finset.mem_sdiff.mp hu₀ with ⟨hu₀AB, hu₀_not_Lw⟩
    rcases Finset.mem_inter.mp hu₀AB with ⟨hu₀A, hu₀B⟩
    have hu₀_sdiff : u₀ ∈ R_tau \ L_u w := Finset.mem_sdiff.mpr ⟨hℛA_sub hu₀A, hu₀_not_Lw⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by have := (hreg w hwR).2.2.2.1; omega : 0 < #(I_u w))
    refine ⟨edgeColor c w u₀, fun w' hw' hw'_not_Lw ↦ ?_⟩
    have hw'_sdiff : w' ∈ R_tau \ L_u w := Finset.mem_sdiff.mpr ⟨hℛ_sub hw', hw'_not_Lw⟩
    have hCj_eq : C j w' = C j u₀ := by
      rcases Finset.mem_union.mp hw' with hw'A | hw'B
      · exact hℛA_const w hwR j hj w' (Finset.mem_inter.mpr ⟨hw'_sdiff, hw'A⟩)
          u₀ (Finset.mem_inter.mpr ⟨hu₀_sdiff, hu₀A⟩)
      · exact hℛB_const w hwR j hj w' (Finset.mem_inter.mpr ⟨hw'_sdiff, hw'B⟩)
          u₀ (Finset.mem_inter.mpr ⟨hu₀_sdiff, hu₀B⟩)
    have hreg_eq := (hreg w hwR).2.2.2.2 j hj w' hw'_sdiff u₀ hu₀_sdiff
    rw [hCj_eq] at hreg_eq
    have hedge : edgeColor c w' w = edgeColor c u₀ w := add_right_cancel hreg_eq
    rw [edgeColor_comm c w w', edgeColor_comm c w u₀]
    exact hedge
  let C_val : R → ZMod p := fun w ↦ if hw : w ∈ ℛ then (hconst_edge w hw).choose else 0
  have hC_val_eq : ∀ w ∈ ℛ, ∀ w' ∈ ℛ, w' ∉ L_u w → edgeColor c w w' = C_val w := by
    intro w hw w' hw' hw'_not
    simp only [C_val, hw, ↓reduceDIte]
    exact (hconst_edge w hw).choose_spec w' hw' hw'_not
  have hbad : ∀ x ∈ ℛ, #(ℛ.filter fun y ↦ y ≠ x ∧ edgeColor c x y ≠ C_val x) ≤ k' := by
    intro x hx
    have hsub : (ℛ.filter fun y ↦ y ≠ x ∧ edgeColor c x y ≠ C_val x) ⊆ L_u x \ {x} := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyℛ, hyne, hycol⟩
      refine Finset.mem_sdiff.mpr ⟨?_, by simp [hyne]⟩
      by_contra hy_not_L
      exact hycol (hC_val_eq x hx y hyℛ hy_not_L)
    obtain ⟨hxL, hxcard⟩ := hL_Rtau x (hℛ_sub hx)
    calc #(ℛ.filter fun y ↦ y ≠ x ∧ edgeColor c x y ≠ C_val x)
        ≤ #(L_u x \ {x}) := Finset.card_le_card hsub
      _ = #(L_u x) - 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hxL),
            Finset.card_singleton]
      _ = k' := by omega
  -- Extract the majority color class `V_H` and embed `G` into the monochromatic subgraph.
  have h6k' : 6 * k' < #ℛ := by
    have h8p : 8 * p ≤ (2 * (d * d) + 4 * d + 2) * p :=
      Nat.mul_le_mul_right p (by omega)
    omega
  obtain ⟨g, hg_card⟩ := exists_majority_color_class c ℛ C_val k' h6k' hbad
  let V_H : Finset R := ℛ.filter fun x ↦ C_val x = g
  have hVH_eq : #V_H = #(ℛ.filter fun x ↦ C_val x = g) := rfl
  have hVH_card : Fintype.card V + d * k' ≤ #V_H := by
    have h1 : (2 + d) * k' = 2 * k' + d * k' := by ring
    omega
  let H : SimpleGraph ↥V_H := (c.labelGraph g).induce (V_H : Set R)
  have hjoint : ∀ Y : Finset ↥V_H, #Y ≤ d →
      Fintype.card V - #Y ≤ #(jointNeighborFinset H Y) := by
    intro Y hYd
    let badY : Finset R := Y.biUnion fun y ↦ L_u y.1
    have hbadY_le : #badY ≤ #Y * k' + #Y := by
      calc #badY
          ≤ ∑ y ∈ Y, #(L_u y.1) := Finset.card_biUnion_le
        _ = ∑ _y ∈ Y, (k' + 1) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            exact (hL_Rtau y.1 (hℛ_sub (Finset.mem_filter.mp y.2).1)).2
        _ = #Y * (k' + 1) := by simp
        _ = #Y * k' + #Y := by ring
    have hgood_sub : (Finset.univ.filter fun w : ↥V_H ↦ w.1 ∉ badY) ⊆
        jointNeighborFinset H Y := by
      intro w hw
      have hw_not_bad : w.1 ∉ badY := (Finset.mem_filter.mp hw).2
      refine mem_jointNeighborFinset.mpr fun y hy ↦ ?_
      have hw_not_Ly : w.1 ∉ L_u y.1 := fun hL ↦
        hw_not_bad (Finset.mem_biUnion.mpr ⟨y, hy, hL⟩)
      have hy_mem_ℛ : y.1 ∈ ℛ := (Finset.mem_filter.mp y.2).1
      have hy_col : C_val y.1 = g := (Finset.mem_filter.mp y.2).2
      have hw_mem_ℛ : w.1 ∈ ℛ := (Finset.mem_filter.mp w.2).1
      have hy_in_Ly : y.1 ∈ L_u y.1 := (hL_Rtau y.1 (hℛ_sub hy_mem_ℛ)).1
      have hne_val : y.1 ≠ w.1 := fun heq ↦ hw_not_Ly (heq ▸ hy_in_Ly)
      have hcol : edgeColor c y.1 w.1 = g := by
        rw [hC_val_eq y.1 hy_mem_ℛ w.1 hw_mem_ℛ hw_not_Ly, hy_col]
      change (c.labelGraph g).Adj y.1 w.1
      rw [TopEdgeLabeling.labelGraph_adj]
      exact ⟨hne_val, by rwa [edgeColor_eq_get c hne_val] at hcol⟩
    have hbad_count : #(Finset.univ.filter fun w : ↥V_H ↦ w.1 ∈ badY) ≤ #badY := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro w hw
        exact (Finset.mem_filter.mp hw).2
      · intro w₁ _ w₂ _ heq
        exact Subtype.ext heq
    have hsplit : #(Finset.univ.filter fun w : ↥V_H ↦ w.1 ∈ badY) +
        #(Finset.univ.filter fun w : ↥V_H ↦ w.1 ∉ badY) = #V_H := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_coe]
    have hcard_good : #(Finset.univ.filter fun w : ↥V_H ↦ w.1 ∉ badY) ≤
        #(jointNeighborFinset H Y) := Finset.card_le_card hgood_sub
    have hYk : #Y * k' ≤ d * k' := Nat.mul_le_mul_right k' hYd
    omega
  obtain ⟨φ⟩ := exists_copy_of_isDegenerate_of_card_le_jointNeighbor hG hjoint
  exact ⟨g, ⟨(Copy.induce (c.labelGraph g) (V_H : Set R)).comp φ⟩⟩

end ProcessTwoDichotomy

end Papers.arxiv_2604_10864
