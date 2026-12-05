module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddie Illingworth, Raphael Steiner,
   "Disproof of the dominating Hadwiger conjecture", arXiv:2609.35361,
   https://arxiv.org/abs/2609.35361. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2609_35361.Models

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic
import Papers.arxiv_2609_35361.LineFilling
import Papers.arxiv_2609_35361.RandomSubgraphBounds
import Papers.arxiv_2609_35361.SuzukiTitsNeighborhoods

/-!
# Main Disproof of the Dominating Hadwiger Conjecture (`thm:main` and Corollaries)

This module proves the main theorem of Illingworth and Steiner (`arXiv:2609.35361`), disproving
the dominating Hadwiger conjecture:

1. **Main Theorem (`thm:main`)**: `exists_graph_not_hasDominatingCliqueModel`, showing that there
   exists an absolute constant `δ > 0` (`δ = 1 / 10 ^ 30`) such that for every sufficiently large
   odd integer `m`, there is a simple graph `G` on `N = 16 ^ m` vertices with `G.indepNum ≤ 2`
   (and `N / 2 ≤ G.chromaticNumber`) containing no dominating
   `K_{⌈(1/2 - δ) N⌉}`-model.
2. **Refutation of the Dominating Hadwiger Conjecture**: `not_dominatingHadwigerConjecture`,
   disproving `DominatingHadwigerConjecture` (`con:dom`).
3. **Linear Chromatic-Gap Corollary (Footnote 1)**:
   `exists_graph_chromaticNumber_ge_not_hasDominatingCliqueModel`, adjoining universal vertices to
   establish that for some absolute constant `ε > 0` and all sufficiently large `t : ℕ`, there is
   a finite simple graph `G'` with `⌈(1 + ε) * t⌉ ≤ G'.chromaticNumber` and no dominating
   `K_t`-model.
4. **Non-vacuity check**: `nonvacuity_mainTheorem_witness`.

## Main declarations

- `Papers.arxiv_2609_35361.exists_graph_not_hasDominatingCliqueModel`: main counterexample
  theorem (`thm:main`).
- `Papers.arxiv_2609_35361.not_dominatingHadwigerConjecture`: disproof of `con:dom`.
- `Papers.arxiv_2609_35361.exists_graph_chromaticNumber_ge_not_hasDominatingCliqueModel`:
  universal-vertex corollary (Section 1, Footnote 1).
- `Papers.arxiv_2609_35361.nonvacuity_mainTheorem_witness`: concrete consistency witness.

## Source correspondence

- `main.tex`, Section 1 (`\label{con:dom}`,
  and Footnote 1) and Section 3.2 (`\label{sec:complement}`, proof of `\label{thm:main}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_35361

noncomputable section

private abbrev Vec4 (h : ℕ) := Fin 4 → GaloisField 2 (2 * h + 1)

/-! ### 1. Combinatorial and arithmetic helpers for the complement argument -/

private lemma indepNum_le_of_iso {V₁ V₂ : Type*} [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.indepNum ≤ G₂.indepNum := by
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  obtain ⟨s, hs⟩ := G₁.exists_isNIndepSet_indepNum
  let f : V₁ ↪ V₂ := ⟨e, e.injective⟩
  have hs2 : G₂.IsIndepSet (s.map f : Set V₂) := by
    intro x hx y hy hxy hadj
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    exact hs.isIndepSet ha hb (fun hab ↦ hxy (congrArg e hab)) (e.map_rel_iff.mp hadj)
  calc G₁.indepNum = s.card := hs.card_eq.symm
    _ = (s.map f).card := (Finset.card_map _).symm
    _ ≤ G₂.indepNum := hs2.card_le_indepNum

private lemma card_subgraphs_of_indepNum_compl_lt {V : Type*} [Fintype V]
    {H₀ : SimpleGraph V} {t : ℕ} {T : Fin t → H₀ᶜ.Subgraph}
    (hT : IsDominatingCliqueModel H₀ᶜ t T) :
    let I₁ : Finset (Fin t) := Finset.univ.filter fun i ↦ Nat.card (T i).verts = 1
    let I₂ : Finset (Fin t) := Finset.univ.filter fun i ↦ Nat.card (T i).verts = 2
    let I₃ : Finset (Fin t) := Finset.univ.filter fun i ↦ 3 ≤ Nat.card (T i).verts
    I₁.card + I₂.card + I₃.card = t ∧
      I₁.card + 2 * I₂.card + 3 * I₃.card ≤ Fintype.card V ∧
      I₁.card ≤ H₀.indepNum := by
  classical
  intro I₁ I₂ I₃
  let vertsFin : Fin t → Finset V :=
    fun i ↦ Finset.univ.filter fun x : V ↦ x ∈ (T i).verts
  have hcard_vf : ∀ i, Nat.card (T i).verts = (vertsFin i).card := fun i ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmem_vf : ∀ i x, x ∈ vertsFin i ↔ x ∈ (T i).verts := fun i x ↦ by
    simp [vertsFin]
  have hcard_pos : ∀ i, 1 ≤ Nat.card (T i).verts := fun i ↦ by
    rw [hcard_vf i]
    obtain ⟨x, hx⟩ := (hT.connected i).nonempty
    exact Finset.card_pos.mpr ⟨x, (hmem_vf i x).mpr hx⟩
  have hv1 : ∀ {i}, i ∈ I₁ → Nat.card (T i).verts = 1 := fun hi ↦ (Finset.mem_filter.mp hi).2
  have hv2 : ∀ {i}, i ∈ I₂ → Nat.card (T i).verts = 2 := fun hi ↦ (Finset.mem_filter.mp hi).2
  have hv3 : ∀ {i}, i ∈ I₃ → 3 ≤ Nat.card (T i).verts := fun hi ↦ (Finset.mem_filter.mp hi).2
  have hpart1 : I₁ ∪ I₂ ∪ I₃ = Finset.univ := by
    ext i
    simp only [I₁, I₂, I₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpos := hcard_pos i
    have : Nat.card (T i).verts = 1 ∨ Nat.card (T i).verts = 2 ∨ 3 ≤ Nat.card (T i).verts := by
      omega
    tauto
  have hd12 : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have ha := hv1 h1; have hb := hv2 h2; omega
  have hd13 : Disjoint I₁ I₃ := Finset.disjoint_left.mpr fun i h1 h3 ↦ by
    have ha := hv1 h1; have hb := hv3 h3; omega
  have hd23 : Disjoint I₂ I₃ := Finset.disjoint_left.mpr fun i h2 h3 ↦ by
    have ha := hv2 h2; have hb := hv3 h3; omega
  have hd12_3 : Disjoint (I₁ ∪ I₂) I₃ := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  have hsum_t : I₁.card + I₂.card + I₃.card = t := by
    rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd12_3, hpart1,
      Finset.card_univ, Fintype.card_fin]
  have hdisj_verts : Pairwise (fun i j : Fin t ↦ Disjoint (vertsFin i) (vertsFin j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hv1' hv2'
    exact Set.disjoint_left.mp (hT.disjoint hij) ((hmem_vf i v).mp hv1') ((hmem_vf j v).mp hv2')
  have hsum_verts : ∑ i : Fin t, Nat.card (T i).verts ≤ Fintype.card V := by
    calc ∑ i : Fin t, Nat.card (T i).verts
        = ∑ i : Fin t, (vertsFin i).card := Finset.sum_congr rfl fun i _ ↦ hcard_vf i
      _ = (Finset.univ.biUnion fun i : Fin t ↦ vertsFin i).card := by
            rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj_verts hij)]
      _ ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
      _ = Fintype.card V := Finset.card_univ
  have hlower_verts :
      I₁.card + 2 * I₂.card + 3 * I₃.card ≤ ∑ i : Fin t, Nat.card (T i).verts := by
    have hsplit : ∑ i : Fin t, Nat.card (T i).verts =
        (∑ i ∈ I₁, Nat.card (T i).verts) + (∑ i ∈ I₂, Nat.card (T i).verts) +
          (∑ i ∈ I₃, Nat.card (T i).verts) := by
      rw [← Finset.sum_union hd12, ← Finset.sum_union hd12_3, hpart1]
    have hs1 : I₁.card ≤ ∑ i ∈ I₁, Nat.card (T i).verts := by
      calc I₁.card = ∑ _i ∈ I₁, 1 := by simp
        _ ≤ ∑ i ∈ I₁, Nat.card (T i).verts :=
            Finset.sum_le_sum fun i hi ↦ by have h1 := hv1 hi; omega
    have hs2 : 2 * I₂.card ≤ ∑ i ∈ I₂, Nat.card (T i).verts := by
      calc 2 * I₂.card = ∑ _i ∈ I₂, 2 := by simp [mul_comm]
        _ ≤ ∑ i ∈ I₂, Nat.card (T i).verts :=
            Finset.sum_le_sum fun i hi ↦ by have h2 := hv2 hi; omega
    have hs3 : 3 * I₃.card ≤ ∑ i ∈ I₃, Nat.card (T i).verts := by
      calc 3 * I₃.card = ∑ _i ∈ I₃, 3 := by simp [mul_comm]
        _ ≤ ∑ i ∈ I₃, Nat.card (T i).verts :=
            Finset.sum_le_sum fun i hi ↦ hv3 hi
    rw [hsplit]
    exact Nat.add_le_add (Nat.add_le_add hs1 hs2) hs3
  have hindep : I₁.card ≤ H₀.indepNum := by
    let rep : I₁ → V := fun i ↦ (hT.connected i.1).nonempty.choose
    have hrep_mem : ∀ i : I₁, rep i ∈ (T i.1).verts :=
      fun i ↦ (hT.connected i.1).nonempty.choose_spec
    have hrep_eq : ∀ i : I₁, ∀ v ∈ (T i.1).verts, v = rep i := by
      intro i v hv
      have h1 : (vertsFin i.1).card = 1 := by
        rw [← hcard_vf i.1]
        exact hv1 i.2
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
      have hv_eq : v = w := by
        have hv' : v ∈ vertsFin i.1 := (hmem_vf i.1 v).mpr hv
        rw [hw, Finset.mem_singleton] at hv'
        exact hv'
      have hrep_w : rep i = w := by
        have hr' : rep i ∈ vertsFin i.1 := (hmem_vf i.1 (rep i)).mpr (hrep_mem i)
        rw [hw, Finset.mem_singleton] at hr'
        exact hr'
      exact hv_eq.trans hrep_w.symm
    have hrep_inj : Function.Injective rep := by
      intro i₁ i₂ heq
      apply Subtype.ext
      by_contra hne
      exact Set.disjoint_left.mp (hT.disjoint hne) (hrep_mem i₁) (heq ▸ hrep_mem i₂)
    let S : Finset V := Finset.univ.image rep
    have hScard : S.card = I₁.card := by
      rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_coe]
    have hSind : H₀.IsIndepSet (S : Set V) := by
      intro x hx y hy hxy hadj
      simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
      rcases hx with ⟨i, rfl⟩
      rcases hy with ⟨j, rfl⟩
      have hij : i.1 ≠ j.1 := fun heq ↦ hxy (congrArg rep (Subtype.ext heq))
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · obtain ⟨u, hu, hadj'⟩ := hT.dominates (i := i.1) (j := j.1) hlt (hrep_mem j)
        have hurep : u = rep i := hrep_eq i u hu
        rw [hurep] at hadj'
        exact hadj'.2 hadj
      · obtain ⟨u, hu, hadj'⟩ := hT.dominates (i := j.1) (j := i.1) hgt (hrep_mem i)
        have hurep : u = rep j := hrep_eq j u hu
        rw [hurep] at hadj'
        exact hadj'.2 hadj.symm
    calc I₁.card = S.card := hScard.symm
      _ ≤ H₀.indepNum := hSind.card_le_indepNum
  exact ⟨hsum_t, hlower_verts.trans hsum_verts, hindep⟩

private lemma exists_two_verts_of_card_two {V : Type*} [Finite V]
    {G : SimpleGraph V} {H : G.Subgraph} (hH : H.Connected)
    (h2 : Nat.card H.verts = 2) :
    ∃ u v : V, u ≠ v ∧ H.verts = {u, v} ∧ G.Adj u v := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let vf : Finset V := Finset.univ.filter fun x : V ↦ x ∈ H.verts
  have h2' : vf.card = 2 := by
    rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
    exact h2
  obtain ⟨u, v, huv, hfin⟩ := Finset.card_eq_two.mp h2'
  have hverts : H.verts = {u, v} := by
    ext x
    have hx : x ∈ vf ↔ x ∈ H.verts := by simp [vf]
    rw [← hx, hfin]
    simp
  have hu : u ∈ H.verts := by rw [hverts]; simp
  have hv : v ∈ H.verts := by rw [hverts]; simp
  have huv_adj : G.Adj u v := by
    obtain ⟨w⟩ := hH.preconnected ⟨u, hu⟩ ⟨v, hv⟩
    cases w with
    | nil => exact False.elim (huv rfl)
    | @cons _ z _ hadj _ =>
      have hz : z.1 ∈ ({u, v} : Set V) := hverts ▸ z.2
      rcases hz with hzu | hzv
      · exact absurd hzu (G.ne_of_adj (H.adj_sub hadj)).symm
      · have hzv' : z = ⟨v, hv⟩ := Subtype.ext hzv
        rw [hzv'] at hadj
        exact H.adj_sub hadj
  exact ⟨u, v, huv, hverts, huv_adj⟩

private lemma card_pair_image_eq {α β : Type*} [DecidableEq β] (s : Finset α)
    (u v : α → β)
    (hu_inj : Function.Injective u) (hv_inj : Function.Injective v)
    (hdisj : ∀ a b, u a ≠ v b) :
    ((s.image u) ∪ (s.image v)).card = 2 * s.card := by
  have hdisj_img : Disjoint (s.image u) (s.image v) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, _, hab⟩
    exact hdisj a b hab.symm
  rw [Finset.card_union_of_disjoint hdisj_img, Finset.card_image_of_injective _ hu_inj,
    Finset.card_image_of_injective _ hv_inj, two_mul]

private lemma twentyFour_mul_le_choose_add_four (d : ℕ) :
    d ^ 4 ≤ 24 * Nat.choose (d + 4) 4 := by
  have hdesc : Nat.factorial 4 * Nat.choose (d + 4) 4 = Nat.descFactorial (d + 4) 4 :=
    (Nat.descFactorial_eq_factorial_mul_choose (d + 4) 4).symm
  have hfac : Nat.factorial 4 = 24 := by decide
  rw [hfac, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_one] at hdesc
  have hsub1 : d + 4 - 1 = d + 3 := by omega
  have hsub2 : d + 4 - 2 = d + 2 := by omega
  have hsub3 : d + 4 - 3 = d + 1 := by omega
  rw [hsub1, hsub2, hsub3] at hdesc
  rw [hdesc]
  have h1 : d ≤ d + 4 := by omega
  have h2 : d ≤ d + 3 := by omega
  have h3 : d ≤ d + 2 := by omega
  have h4 : d ≤ d + 1 := by omega
  calc d ^ 4 = d * d * d * d := by ring
    _ ≤ (d + 1) * (d + 2) * (d + 3) * (d + 4) := by gcongr
    _ = (d + 1) * ((d + 2) * ((d + 3) * (d + 4))) := by ring

private lemma cauchy_schwarz_finset_nat {ι : Type*} (s : Finset ι) (c : ι → ℕ) :
    (∑ w ∈ s, c w) ^ 2 ≤ s.card * ∑ w ∈ s, c w ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℕ)) c
  simpa using h

/-! ### 2. Main theorem (`thm:main`), disproof of `con:dom`, and Footnote 1 corollary -/

private lemma lineFilling_antiMatching_claim (h k q : ℕ)
    (H₀ : SimpleGraph (Vec4 h))
    (hH₀_bip : ∀ C ∈ suzukiTitsCliques h, ∃ A B : Finset (Vec4 h),
      Disjoint A B ∧ (∀ x, x ∈ C ↔ x ∈ A ∨ x ∈ B) ∧ q ≤ 3 * A.card ∧ q ≤ 3 * B.card ∧
      ∀ u ∈ C, ∀ v ∈ C, H₀.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (u' v' : Fin k → Vec4 h)
    (hu'_inj : Function.Injective u') (hv'_inj : Function.Injective v')
    (huv'_disj : ∀ a b, u' a ≠ v' b)
    (huv'_not : ∀ i, ¬ H₀.Adj (u' i) (v' i))
    (R : Finset (Vec4 h))
    (hcommon_sub : ∀ (i : Fin k) {w : Vec4 h},
      w ∈ H₀.commonNeighbors (u' i) (v' i) →
      w ∈ R ∨ ∃ j : Fin k, j < i ∧ (w = u' j ∨ w = v' j))
    (hq_eq : q = 2 ^ (2 * h + 1))
    (J : Finset (Fin k))
    (hJ_spec : ∀ j : Fin k, j ∈ J ↔ ∀ C ∈ suzukiTitsCliques h, ¬ (u' j ∈ C ∧ v' j ∈ C))
    {d : ℕ} (hd_pos : 0 < d) (hd_lt : d < q / 3)
    (hY0_lt : R.card + 2 * J.card < Nat.choose (d + 4) 4) :
    2 * k ≤ d * q ^ 3 := by
  classical
  let Y₀ : Finset (Vec4 h) := R ∪ ((J.image u') ∪ (J.image v'))
  let K_fin : Finset (Fin k) := Finset.univ \ J
  let Y : Fin (k + 1) → Finset (Vec4 h) := fun i ↦
    Y₀ ∪ (((Finset.univ.filter fun j : Fin k ↦ j.1 < i.1) ∩ K_fin).image u') ∪
      (((Finset.univ.filter fun j : Fin k ↦ j.1 < i.1) ∩ K_fin).image v')
  have hY0_card : (Y 0).card < Nat.choose (d + 4) 4 := by
    have hY_eq0 : Y 0 = Y₀ := by
      ext x
      simp [Y, Finset.filter_eq_empty_iff.mpr]
    rw [hY_eq0]
    have hcard_le : Y₀.card ≤ R.card + 2 * J.card := by
      calc Y₀.card ≤ R.card + ((J.image u') ∪ (J.image v')).card := Finset.card_union_le _ _
        _ = R.card + 2 * J.card := by
            rw [card_pair_image_eq J u' v' hu'_inj hv'_inj huv'_disj]
    exact lt_of_le_of_lt hcard_le hY0_lt
  have hstep : ∀ i : Fin k, Y i.succ = Y i.castSucc ∨
      ∃ C ∈ suzukiTitsCliques h, Y i.succ ⊆ Y i.castSucc ∪ C ∧ d < (C ∩ Y i.castSucc).card := by
    intro i
    by_cases hiJ : i ∈ J
    · left
      ext x
      have hlt_iff : ∀ j ∈ K_fin, (j.1 < i.1 + 1 ↔ j.1 < i.1) := fun j hj ↦ by
        have hj_ne : j ≠ i := fun hji ↦ (Finset.mem_sdiff.mp hj).2 (hji ▸ hiJ)
        have hval_ne : j.1 ≠ i.1 := Fin.val_ne_of_ne hj_ne
        omega
      simp only [Y, Fin.val_succ, Fin.val_castSucc, Finset.mem_union, Finset.mem_image,
        Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ((hx | ⟨j, ⟨hlt, hjK⟩, rfl⟩) | ⟨j, ⟨hlt, hjK⟩, rfl⟩)
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr ⟨j, ⟨(hlt_iff j hjK).mp hlt, hjK⟩, rfl⟩)
        · exact Or.inr ⟨j, ⟨(hlt_iff j hjK).mp hlt, hjK⟩, rfl⟩
      · rintro ((hx | ⟨j, ⟨hlt, hjK⟩, rfl⟩) | ⟨j, ⟨hlt, hjK⟩, rfl⟩)
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr ⟨j, ⟨(hlt_iff j hjK).mpr hlt, hjK⟩, rfl⟩)
        · exact Or.inr ⟨j, ⟨(hlt_iff j hjK).mpr hlt, hjK⟩, rfl⟩
    · right
      have hi_not : ¬ (∀ C ∈ suzukiTitsCliques h, ¬ (u' i ∈ C ∧ v' i ∈ C)) := fun hall ↦
        hiJ ((hJ_spec i).mpr hall)
      push Not at hi_not
      obtain ⟨C, hC, huC, hvC⟩ := hi_not
      refine ⟨C, hC, ?_, ?_⟩
      · intro x hx
        simp only [Y, Fin.val_succ, Fin.val_castSucc, Finset.mem_union, Finset.mem_image,
          Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with (hx | ⟨j, ⟨hlt, hjK⟩, rfl⟩) | ⟨j, ⟨hlt, hjK⟩, rfl⟩
        · exact Or.inl (Or.inl (Or.inl hx))
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact Or.inl (Or.inl (Or.inr ⟨j, ⟨hlt', hjK⟩, rfl⟩))
          · have hji : j = i := Fin.ext heq
            subst hji
            exact Or.inr huC
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact Or.inl (Or.inr ⟨j, ⟨hlt', hjK⟩, rfl⟩)
          · have hji : j = i := Fin.ext heq
            subst hji
            exact Or.inr hvC
      · obtain ⟨A, B, hAB_disj, hAB_cov, hAq, hBq, hAB_adj⟩ := hH₀_bip C hC
        have hnot_bip : ¬ ((u' i ∈ A ∧ v' i ∈ B) ∨ (u' i ∈ B ∧ v' i ∈ A)) := fun hb ↦
          huv'_not i ((hAB_adj (u' i) huC (v' i) hvC).mpr hb)
        have hcommon_sub_Y : ∀ w, (w ∈ C ∧ H₀.Adj (u' i) w ∧ H₀.Adj (v' i) w) →
            w ∈ C ∩ Y i.castSucc := by
          intro w ⟨hwC, hwu, hwv⟩
          refine Finset.mem_inter.mpr ⟨hwC, ?_⟩
          have hw_cn : w ∈ H₀.commonNeighbors (u' i) (v' i) :=
            (SimpleGraph.mem_commonNeighbors H₀).mpr ⟨hwu, hwv⟩
          rcases hcommon_sub i hw_cn with hwR | ⟨j, hji, hw_eq⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hwR))
          · by_cases hjJ : j ∈ J
            · rcases hw_eq with rfl | rfl
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_union_left _
                    (Finset.mem_image_of_mem u' hjJ))))
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_image_of_mem v' hjJ))))
            · have hjK : j ∈ K_fin := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjJ⟩
              rcases hw_eq with rfl | rfl
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨j, Finset.mem_inter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, hjK⟩, rfl⟩))
              · exact Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨j, Finset.mem_inter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, hjK⟩, rfl⟩)
        have h3div : 3 * (q / 3) ≤ q := Nat.mul_div_le q 3
        rcases (hAB_cov (u' i)).mp huC with huA | huB <;>
          rcases (hAB_cov (v' i)).mp hvC with hvA | hvB
        · have hBsub : B ⊆ C ∩ Y i.castSucc := fun w hwB ↦
            hcommon_sub_Y w ⟨(hAB_cov w).mpr (Or.inr hwB),
              (hAB_adj _ huC _ ((hAB_cov w).mpr (Or.inr hwB))).mpr (Or.inl ⟨huA, hwB⟩),
              (hAB_adj _ hvC _ ((hAB_cov w).mpr (Or.inr hwB))).mpr (Or.inl ⟨hvA, hwB⟩)⟩
          have hle := Finset.card_le_card hBsub
          have hd_B : d < B.card := by omega
          exact lt_of_lt_of_le hd_B hle
        · exact False.elim (hnot_bip (Or.inl ⟨huA, hvB⟩))
        · exact False.elim (hnot_bip (Or.inr ⟨huB, hvA⟩))
        · have hAsub : A ⊆ C ∩ Y i.castSucc := fun w hwA ↦
            hcommon_sub_Y w ⟨(hAB_cov w).mpr (Or.inl hwA),
              (hAB_adj _ huC _ ((hAB_cov w).mpr (Or.inl hwA))).mpr (Or.inr ⟨huB, hwA⟩),
              (hAB_adj _ hvC _ ((hAB_cov w).mpr (Or.inl hwA))).mpr (Or.inr ⟨hvB, hwA⟩)⟩
          have hle := Finset.card_le_card hAsub
          have hd_A : d < A.card := by omega
          exact lt_of_lt_of_le hd_A hle
  have hYk_le : (Y ⟨k, Nat.lt_succ_self k⟩).card ≤ d * q ^ 3 := by
    rw [hq_eq]
    exact card_le_of_lineFilling h d k hd_pos Y hstep hY0_card
  have hsub_Yk : (Finset.univ.image u') ∪ (Finset.univ.image v') ⊆
      Y ⟨k, Nat.lt_succ_self k⟩ := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    · by_cases hjJ : j ∈ J
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem u' hjJ))))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j, Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
             Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjJ⟩⟩, rfl⟩))
    · by_cases hjJ : j ∈ J
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem v' hjJ))))
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j, Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
             Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjJ⟩⟩, rfl⟩)
  have h2k_le : 2 * k ≤ (Y ⟨k, Nat.lt_succ_self k⟩).card := by
    have hpair := card_pair_image_eq Finset.univ u' v' hu'_inj hv'_inj huv'_disj
    rw [Finset.card_univ, Fintype.card_fin] at hpair
    rw [← hpair]
    exact Finset.card_le_card hsub_Yk
  exact h2k_le.trans hYk_le

private lemma commonNeighbors_overlap_bound (h k q : ℕ) (hq_eq : q = 2 ^ (2 * h + 1))
    [DecidableEq (Vec4 h)]
    (H₀ : SimpleGraph (Vec4 h)) (hH₀_le : H₀ ≤ suzukiTitsGraph h)
    (u' v' : Fin k → Vec4 h)
    (hu'_inj : Function.Injective u') (hv'_inj : Function.Injective v')
    (huv'_disj : ∀ a b, u' a ≠ v' b) (huv'_ne : ∀ i, u' i ≠ v' i)
    (J : Finset (Fin k))
    (hJ_spec : ∀ j : Fin k, j ∈ J → ∀ C ∈ suzukiTitsCliques h, ¬ (u' j ∈ C ∧ v' j ∈ C))
    (Γ : Fin k → Finset (Vec4 h))
    (hΓ_sub : ∀ j w, w ∈ Γ j → w ∈ H₀.commonNeighbors (u' j) (v' j))
    (hΓ_upper : ∀ j ∈ J, (Γ j).card ≤ q * (q - 1)) :
    ∑ j ∈ J, ∑ j' ∈ J, (Γ j ∩ Γ j').card ≤ 2500 * J.card ^ 2 + 2 * J.card * q ^ 3 := by
  classical
  have hq_pos : 0 < q := by rw [hq_eq]; positivity
  let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
  let _ : Fintype (Vec4 h) := inferInstance
  have hrow : ∀ j ∈ J, ∑ j' ∈ J, (Γ j ∩ Γ j').card ≤ 2500 * J.card + 2 * q ^ 3 := by
    intro j hj
    have hj_not := hJ_spec j hj
    have hne_uv : u' j ≠ v' j := huv'_ne j
    have hnot_ST : ¬ (suzukiTitsGraph h).Adj (u' j) (v' j) := by
      intro hadj
      obtain ⟨C, ⟨hC, huC, hvC⟩, _⟩ := existsUnique_clique_of_adj h hadj
      exact hj_not C hC ⟨huC, hvC⟩
    obtain ⟨S, hScard, hquad⟩ := exists_finset_card_lt_sq_natCard_commonNeighbors_quad_le h
      hne_uv hnot_ST
    let J_ex : Finset (Fin k) := J.filter fun j' ↦ j' ≠ j ∧ u' j' ∈ S ∧ v' j' ∈ S
    let J_typ : Finset (Fin k) := J.filter fun j' ↦ j' ≠ j ∧ ¬ (u' j' ∈ S ∧ v' j' ∈ S)
    have hsplit : ∑ j' ∈ J, (Γ j ∩ Γ j').card =
        (Γ j ∩ Γ j).card + (∑ j' ∈ J_ex, (Γ j ∩ Γ j').card) +
          (∑ j' ∈ J_typ, (Γ j ∩ Γ j').card) := by
      have hpart : J.erase j = J_ex ∪ J_typ := by
        ext j'
        simp only [J_ex, J_typ, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        tauto
      have hdisj : Disjoint J_ex J_typ := Finset.disjoint_left.mpr fun j' h1 h2 ↦ by
        simp only [J_ex, J_typ, Finset.mem_filter] at h1 h2
        exact h2.2.2 ⟨h1.2.2.1, h1.2.2.2⟩
      have hsum_erase := Finset.add_sum_erase J (fun j' ↦ (Γ j ∩ Γ j').card) hj
      rw [← hsum_erase, hpart, Finset.sum_union hdisj]
      ring
    have hdiag : (Γ j ∩ Γ j).card ≤ q ^ 3 := by
      rw [Finset.inter_self]
      calc (Γ j).card ≤ q * (q - 1) := hΓ_upper j hj
        _ ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
        _ ≤ q * q * q := Nat.le_mul_of_pos_right _ hq_pos
        _ = q ^ 3 := by ring
    have hJex_card : 2 * J_ex.card ≤ S.card := by
      have hincl : (J_ex.image u') ∪ (J_ex.image v') ⊆ S := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx | hx <;>
          rcases Finset.mem_image.mp hx with ⟨j', hj', rfl⟩
        · exact (Finset.mem_filter.mp hj').2.2.1
        · exact (Finset.mem_filter.mp hj').2.2.2
      rw [← card_pair_image_eq J_ex u' v' hu'_inj hv'_inj huv'_disj]
      exact Finset.card_le_card hincl
    have hex_term : ∀ j' ∈ J_ex, (Γ j ∩ Γ j').card ≤ 2 * q := by
      intro j' hj'
      have hj'_ne : j' ≠ j := (Finset.mem_filter.mp hj').2.1
      have hneq1 : u' j ≠ v' j := huv'_ne j
      have hneq2 : u' j ≠ u' j' := fun heq ↦ hj'_ne (hu'_inj heq).symm
      have hneq3 : v' j ≠ u' j' := fun heq ↦ huv'_disj _ _ heq.symm
      have htrip := natCard_commonNeighbors_triple_lt h hneq1 hneq2 hneq3
      let Tset : Finset (Vec4 h) := Finset.univ.filter fun w ↦
        w ∈ (suzukiTitsGraph h).commonNeighbors (u' j) (v' j) ∧
        (suzukiTitsGraph h).Adj (u' j') w
      have hsubT : Γ j ∩ Γ j' ⊆ Tset := by
        intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
        have h1 := (SimpleGraph.mem_commonNeighbors _).mp (hΓ_sub j w hw1)
        have h2 := (SimpleGraph.mem_commonNeighbors _).mp (hΓ_sub j' w hw2)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w,
          ⟨(SimpleGraph.mem_commonNeighbors _).mpr ⟨hH₀_le h1.1, hH₀_le h1.2⟩,
           hH₀_le h2.1⟩⟩
      have hTcard : Tset.card < 2 * q := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at htrip
        rw [hq_eq]
        exact htrip
      exact (Finset.card_le_card hsubT).trans hTcard.le
    have hex_sum : ∑ j' ∈ J_ex, (Γ j ∩ Γ j').card ≤ q ^ 3 := by
      have hScard_le : S.card ≤ q ^ 2 := by rw [hq_eq]; exact hScard.le
      calc ∑ j' ∈ J_ex, (Γ j ∩ Γ j').card
          ≤ ∑ _j' ∈ J_ex, (2 * q) := Finset.sum_le_sum hex_term
        _ = J_ex.card * (2 * q) := by simp
        _ = (2 * J_ex.card) * q := by ring
        _ ≤ S.card * q := Nat.mul_le_mul_right q hJex_card
        _ ≤ q ^ 2 * q := Nat.mul_le_mul_right q hScard_le
        _ = q ^ 3 := by ring
    have htyp_term : ∀ j' ∈ J_typ, (Γ j ∩ Γ j').card ≤ 2500 := by
      intro j' hj'
      have hj'_ne : j' ≠ j := (Finset.mem_filter.mp hj').2.1
      have hnotS : ¬ (u' j' ∈ S ∧ v' j' ∈ S) := (Finset.mem_filter.mp hj').2.2
      have h13 : u' j ≠ u' j' := fun heq ↦ hj'_ne (hu'_inj heq).symm
      have h14 : u' j ≠ v' j' := fun heq ↦ huv'_disj _ _ heq
      have h23 : v' j ≠ u' j' := fun heq ↦ huv'_disj _ _ heq.symm
      have h24 : v' j ≠ v' j' := fun heq ↦ hj'_ne (hv'_inj heq).symm
      have h34 : u' j' ≠ v' j' := huv'_ne j'
      have hq_le := hquad (u' j') (v' j') h13 h14 h23 h24 h34 hnotS
      let Qset : Finset (Vec4 h) := Finset.univ.filter fun w ↦
        w ∈ (suzukiTitsGraph h).commonNeighbors (u' j) (v' j) ∧
        w ∈ (suzukiTitsGraph h).commonNeighbors (u' j') (v' j')
      have hsubQ : Γ j ∩ Γ j' ⊆ Qset := by
        intro w hw
        rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
        have h1 := (SimpleGraph.mem_commonNeighbors _).mp (hΓ_sub j w hw1)
        have h2 := (SimpleGraph.mem_commonNeighbors _).mp (hΓ_sub j' w hw2)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w,
          ⟨(SimpleGraph.mem_commonNeighbors _).mpr ⟨hH₀_le h1.1, hH₀_le h1.2⟩,
           (SimpleGraph.mem_commonNeighbors _).mpr ⟨hH₀_le h2.1, hH₀_le h2.2⟩⟩⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hq_le
      exact (Finset.card_le_card hsubQ).trans hq_le
    have htyp_sum : ∑ j' ∈ J_typ, (Γ j ∩ Γ j').card ≤ 2500 * J.card := by
      calc ∑ j' ∈ J_typ, (Γ j ∩ Γ j').card
          ≤ ∑ _j' ∈ J_typ, 2500 := Finset.sum_le_sum htyp_term
        _ = J_typ.card * 2500 := by simp
        _ = 2500 * J_typ.card := mul_comm _ _
        _ ≤ 2500 * J.card :=
            Nat.mul_le_mul_left 2500 (Finset.card_le_card (Finset.filter_subset _ J))
    rw [hsplit]
    exact Nat.add_le_add (Nat.add_le_add hdiag hex_sum) htyp_sum |>.trans (by omega)
  calc ∑ j ∈ J, ∑ j' ∈ J, (Γ j ∩ Γ j').card
      ≤ ∑ _j ∈ J, (2500 * J.card + 2 * q ^ 3) := Finset.sum_le_sum hrow
    _ = J.card * (2500 * J.card + 2 * q ^ 3) := by simp
    _ = 2500 * J.card ^ 2 + 2 * J.card * q ^ 3 := by ring

/-- Auxiliary explicit-constant version of `exists_graph_not_hasDominatingCliqueModel` with
`δ = 1 / 10 ^ 30`. -/
private lemma exists_graph_not_hasDominatingCliqueModel_const :
    ∃ m₀ : ℕ, ∀ m : ℕ, Odd m → m₀ ≤ m →
      ∃ G : SimpleGraph (Fin (16 ^ m)),
        G.indepNum ≤ 2 ∧
          ¬ HasDominatingCliqueModel G
            (Nat.ceil ((1 / 2 - 1 / (10 ^ 30 : ℝ)) * ((16 ^ m : ℕ) : ℝ))) := by
  classical
  let δ : ℝ := 1 / (10 ^ 30 : ℝ)
  obtain ⟨h₀, hh₀⟩ := exists_triangleFree_subgraph_suzukiTitsGraph
  let m₀ : ℕ := max (2 * h₀ + 1) 121
  refine ⟨m₀, fun m hm hmlarge ↦ ?_⟩
  rcases hm with ⟨h, rfl⟩
  have hh0 : h₀ ≤ h := by
    have : 2 * h₀ + 1 ≤ 2 * h + 1 := (le_max_left _ _).trans hmlarge
    omega
  have hm121 : 121 ≤ 2 * h + 1 := (le_max_right _ _).trans hmlarge
  obtain ⟨H₀, hH₀_le, hH₀_cf, hH₀_bip, hH₀_common, hH₀_indep⟩ := hh₀ h hh0
  let q : ℕ := 2 ^ (2 * h + 1)
  let N : ℕ := 16 ^ (2 * h + 1)
  let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
  let _ : Fintype (Vec4 h) := inferInstance
  have hNq : N = q ^ 4 := by
    dsimp only [N, q]
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, mul_comm 4 (2 * h + 1), pow_mul]
  have hFq : Fintype.card (GaloisField 2 (2 * h + 1)) = q :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 (2 * h + 1) (by omega))
  have hVec : Fintype.card (Vec4 h) = N := by
    rw [Fintype.card_fun, Fintype.card_fin, hFq, hNq]
  let eV : Vec4 h ≃ Fin N := Fintype.equivFinOfCardEq hVec
  let G : SimpleGraph (Fin N) := H₀ᶜ.comap eV.symm
  let iso : G ≃g H₀ᶜ := SimpleGraph.Iso.comap eV.symm H₀ᶜ
  have hG_indep : G.indepNum ≤ 2 :=
    (indepNum_le_of_iso iso).trans (indepNum_compl_le_two_of_cliqueFree hH₀_cf)
  refine ⟨G, hG_indep, fun hdom ↦ ?_⟩
  rw [hasDominatingCliqueModel_congr iso] at hdom
  let t : ℕ := Nat.ceil ((1 / 2 - δ) * (N : ℝ))
  change HasDominatingCliqueModel H₀ᶜ t at hdom
  rcases hdom with ⟨T, hT⟩
  have h10_30_le_q : 10 ^ 30 ≤ q := by
    change 10 ^ 30 ≤ 2 ^ (2 * h + 1)
    calc 10 ^ 30 ≤ 2 ^ 100 := by decide
      _ ≤ 2 ^ (2 * h + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h10_36_le_q : 10 ^ 36 ≤ q := by
    change 10 ^ 36 ≤ 2 ^ (2 * h + 1)
    calc 10 ^ 36 ≤ 2 ^ 120 := by decide
      _ ≤ 2 ^ (2 * h + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hq_pos : 0 < q := by positivity
  have hN_pos : 0 < N := by positivity
  have h10_30_le_N : 10 ^ 30 ≤ N := by
    rw [hNq]
    calc 10 ^ 30 ≤ q := h10_30_le_q
      _ ≤ q ^ 4 := Nat.le_self_pow (by decide) q
  have ht_ge_R : (1 / 2 - δ) * (N : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
  have ht_ge : (10 ^ 30 - 2) * N ≤ 2 * 10 ^ 30 * t := by
    have hreal : ((10 ^ 30 - 2 : ℕ) : ℝ) * (N : ℝ) ≤ 2 * (10 ^ 30 : ℝ) * (t : ℝ) := by
      rw [show ((10 ^ 30 - 2 : ℕ) : ℝ) = (10 ^ 30 : ℝ) - 2 by norm_num]
      dsimp only [δ] at ht_ge_R
      linarith
    exact_mod_cast hreal
  obtain ⟨ht_sum, hverts_sum, ht1_indep⟩ := card_subgraphs_of_indepNum_compl_lt hT
  set I₁ : Finset (Fin t) := Finset.univ.filter fun i ↦ Nat.card (T i).verts = 1
  set I₂ : Finset (Fin t) := Finset.univ.filter fun i ↦ Nat.card (T i).verts = 2
  set I₃ : Finset (Fin t) := Finset.univ.filter fun i ↦ 3 ≤ Nat.card (T i).verts
  change I₁.card + I₂.card + I₃.card = t at ht_sum
  change I₁.card + 2 * I₂.card + 3 * I₃.card ≤ Fintype.card (Vec4 h) at hverts_sum
  change I₁.card ≤ H₀.indepNum at ht1_indep
  rw [hVec] at hverts_sum
  have ht1_le : 10 ^ 30 * I₁.card ≤ N := by
    have hlt : I₁.card < 2 * q ^ 3 := lt_of_le_of_lt ht1_indep hH₀_indep
    calc 10 ^ 30 * I₁.card ≤ 10 ^ 30 * (2 * q ^ 3) := Nat.mul_le_mul_left _ hlt.le
      _ = 2 * 10 ^ 30 * q ^ 3 := by ring
      _ ≤ q * q ^ 3 := by
          gcongr
          calc 2 * 10 ^ 30 ≤ 10 ^ 36 := by decide
            _ ≤ q := h10_36_le_q
      _ = N := by rw [hNq]; ring
  have ht3_le : 10 ^ 30 * I₃.card ≤ 3 * N := by
    have hI3_add : 2 * t + I₃.card ≤ N + I₁.card := by omega
    have hmul : 2 * (10 ^ 30 * t) + 10 ^ 30 * I₃.card ≤ 10 ^ 30 * N + 10 ^ 30 * I₁.card := by
      calc 2 * (10 ^ 30 * t) + 10 ^ 30 * I₃.card
          = 10 ^ 30 * (2 * t + I₃.card) := by ring
        _ ≤ 10 ^ 30 * (N + I₁.card) := Nat.mul_le_mul_left _ hI3_add
        _ = 10 ^ 30 * N + 10 ^ 30 * I₁.card := by ring
    omega
  have ht2_ge : (10 ^ 30 - 10) * N ≤ 2 * 10 ^ 30 * I₂.card := by
    have hsum_mul : 2 * 10 ^ 30 * I₁.card + 2 * 10 ^ 30 * I₂.card + 2 * 10 ^ 30 * I₃.card =
        2 * 10 ^ 30 * t := by
      rw [← mul_add, ← mul_add, ht_sum]
    have hN_mul : (10 ^ 30 - 10) * N = 10 ^ 30 * N - 10 * N := Nat.mul_sub_right_distrib _ _ _
    omega
  let φ : Fin I₂.card ↪ Fin t := (I₂.orderEmbOfFin rfl).toEmbedding
  have hT'_dom : IsDominatingCliqueModel H₀ᶜ I₂.card (T ∘ φ) :=
    hT.comp_strictMono (I₂.orderEmbOfFin rfl).strictMono
  have hpair_ex : ∀ j : Fin I₂.card,
      ∃ u v : Vec4 h, u ≠ v ∧ (T (φ j)).verts = {u, v} ∧ H₀ᶜ.Adj u v := fun j ↦
    exists_two_verts_of_card_two (hT'_dom.connected j)
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem I₂ rfl j)).2
  let u : Fin I₂.card → Vec4 h := fun j ↦ (hpair_ex j).choose
  let v : Fin I₂.card → Vec4 h := fun j ↦ (hpair_ex j).choose_spec.choose
  have huv_ne : ∀ j, u j ≠ v j := fun j ↦ (hpair_ex j).choose_spec.choose_spec.1
  have huv_verts : ∀ j, (T (φ j)).verts = {u j, v j} :=
    fun j ↦ (hpair_ex j).choose_spec.choose_spec.2.1
  have huv_not_adj : ∀ j, ¬ H₀.Adj (u j) (v j) := fun j ↦
    ((hpair_ex j).choose_spec.choose_spec.2.2).2
  have hu_mem : ∀ j, u j ∈ (T (φ j)).verts := fun j ↦ by rw [huv_verts j]; simp
  have hv_mem : ∀ j, v j ∈ (T (φ j)).verts := fun j ↦ by rw [huv_verts j]; simp
  have hu_inj : Function.Injective u := by
    intro j₁ j₂ heq
    by_contra hne
    exact Set.disjoint_left.mp (hT'_dom.disjoint hne) (hu_mem j₁) (heq ▸ hu_mem j₂)
  have hv_inj : Function.Injective v := by
    intro j₁ j₂ heq
    by_contra hne
    exact Set.disjoint_left.mp (hT'_dom.disjoint hne) (hv_mem j₁) (heq ▸ hv_mem j₂)
  have huv_disj : ∀ j₁ j₂, u j₁ ≠ v j₂ := by
    intro j₁ j₂ heq
    by_cases h12 : j₁ = j₂
    · subst h12; exact huv_ne j₁ heq
    · exact Set.disjoint_left.mp (hT'_dom.disjoint h12) (hu_mem j₁) (heq ▸ hv_mem j₂)
  let M_set : Finset (Vec4 h) :=
    (Finset.univ.image u) ∪ (Finset.univ.image v)
  have hM_card : M_set.card = 2 * I₂.card := by
    simpa [M_set] using card_pair_image_eq Finset.univ u v hu_inj hv_inj huv_disj
  let R : Finset (Vec4 h) := Finset.univ \ M_set
  have hR_card : 10 ^ 30 * R.card ≤ 10 * N := by
    have hsdiff : R.card + 2 * I₂.card = N := by
      rw [← hM_card]
      have hs : R.card + M_set.card = (Finset.univ : Finset (Vec4 h)).card :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ M_set)
      simpa [R, Finset.card_univ, hVec] using hs
    have hmulR : 10 ^ 30 * R.card + 2 * 10 ^ 30 * I₂.card = 10 ^ 30 * N := by
      calc 10 ^ 30 * R.card + 2 * 10 ^ 30 * I₂.card
          = 10 ^ 30 * (R.card + 2 * I₂.card) := by ring
        _ = 10 ^ 30 * N := by rw [hsdiff]
    have h10N : (10 ^ 30 - 10) * N = 10 ^ 30 * N - 10 * N := Nat.mul_sub_right_distrib _ _ _
    have hle10N : 10 * N ≤ 10 ^ 30 * N := Nat.mul_le_mul_right _ (by decide)
    omega
  have hcommon_sub : ∀ (i : Fin I₂.card) {w : Vec4 h},
      w ∈ H₀.commonNeighbors (u i) (v i) →
      w ∈ R ∨ ∃ j : Fin I₂.card, j < i ∧ (w = u j ∨ w = v j) := by
    intro i w hw
    rw [SimpleGraph.mem_commonNeighbors] at hw
    by_cases hwM : w ∈ M_set
    · right
      simp only [M_set, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hwM
      have hj_lt : ∀ j : Fin I₂.card, (w = u j ∨ w = v j) → j < i := by
        intro j hwj
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hij
        · rcases hwj with rfl | rfl
          · exact H₀.loopless.irrefl _ hw.1
          · exact H₀.loopless.irrefl _ hw.2
        · have hwT : w ∈ (T (φ j)).verts := by
            rcases hwj with rfl | rfl
            · exact hu_mem j
            · exact hv_mem j
          obtain ⟨x, hx, hadj⟩ := hT'_dom.dominates hij hwT
          change x ∈ (T (φ i)).verts at hx
          rw [huv_verts i] at hx
          rcases hx with rfl | rfl
          · exact hadj.2 hw.1
          · exact hadj.2 hw.2
      rcases hwM with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨j, hj_lt j (Or.inl rfl), Or.inl rfl⟩
      · exact ⟨j, hj_lt j (Or.inr rfl), Or.inr rfl⟩
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwM⟩)
  let k : ℕ := Nat.ceil ((N : ℝ) / (10 ^ 6 : ℝ))
  have hk_lt_real : (k : ℝ) < (N : ℝ) / (10 ^ 6 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk_ge_real : (N : ℝ) / (10 ^ 6 : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_ge : N ≤ 10 ^ 6 * k := by
    have : (N : ℝ) ≤ (10 ^ 6 : ℝ) * (k : ℝ) := by linarith
    exact_mod_cast this
  have hk_le : 10 ^ 6 * k ≤ N + 10 ^ 6 := by
    have : (10 ^ 6 : ℝ) * (k : ℝ) < (N : ℝ) + 10 ^ 6 := by linarith
    have hlt : 10 ^ 6 * k < N + 10 ^ 6 := by exact_mod_cast this
    exact hlt.le
  have hk_le_I2 : k ≤ I₂.card := by
    have h10_10_le_N : 10 ^ 10 ≤ N := le_trans (by decide : 10 ^ 10 ≤ 10 ^ 30) h10_30_le_N
    omega
  let u' : Fin k → Vec4 h := fun j ↦ u (Fin.castLE hk_le_I2 j)
  let v' : Fin k → Vec4 h := fun j ↦ v (Fin.castLE hk_le_I2 j)
  have hu'_inj : Function.Injective u' := hu_inj.comp (Fin.castLE_injective hk_le_I2)
  have hv'_inj : Function.Injective v' := hv_inj.comp (Fin.castLE_injective hk_le_I2)
  have huv'_disj : ∀ a b, u' a ≠ v' b := fun a b ↦ huv_disj _ _
  have huv'_ne : ∀ i, u' i ≠ v' i := fun i ↦ huv_ne _
  have huv'_not : ∀ i, ¬ H₀.Adj (u' i) (v' i) := fun i ↦ huv_not_adj _
  have hcommon_sub' : ∀ (i : Fin k) {w : Vec4 h},
      w ∈ H₀.commonNeighbors (u' i) (v' i) →
      w ∈ R ∨ ∃ j : Fin k, j < i ∧ (w = u' j ∨ w = v' j) := by
    intro i w hw
    rcases hcommon_sub (Fin.castLE hk_le_I2 i) hw with hwR | ⟨j, hj_lt, hw_eq⟩
    · exact Or.inl hwR
    · have hj_val : j.1 < i.1 := hj_lt
      have hjk : j.1 < k := hj_val.trans i.2
      let j' : Fin k := ⟨j.1, hjk⟩
      have hj'_eq : Fin.castLE hk_le_I2 j' = j := Fin.ext rfl
      refine Or.inr ⟨j', hj_val, ?_⟩
      rcases hw_eq with rfl | rfl
      · exact Or.inl (by simp [u', hj'_eq])
      · exact Or.inr (by simp [v', hj'_eq])
  let J : Finset (Fin k) :=
    Finset.univ.filter fun j ↦ ∀ C ∈ suzukiTitsCliques h, ¬ (u' j ∈ C ∧ v' j ∈ C)
  have hJ_spec : ∀ j : Fin k, j ∈ J ↔ ∀ C ∈ suzukiTitsCliques h, ¬ (u' j ∈ C ∧ v' j ∈ C) :=
    fun j ↦ by simp [J]
  have hclaim : ∀ d : ℕ, 0 < d → d < q / 3 →
      R.card + 2 * J.card < Nat.choose (d + 4) 4 → 2 * k ≤ d * q ^ 3 :=
    fun _ hd_pos hd_lt hY0_lt ↦ lineFilling_antiMatching_claim h k q H₀ hH₀_bip u' v'
      hu'_inj hv'_inj huv'_disj huv'_not R hcommon_sub' rfl J hJ_spec hd_pos hd_lt hY0_lt
  let d : ℕ := Nat.ceil ((q : ℝ) / (10 ^ 6 : ℝ))
  have hd_ge_real : (q : ℝ) / (10 ^ 6 : ℝ) ≤ (d : ℝ) := Nat.le_ceil _
  have hd_lt_real : (d : ℝ) < (q : ℝ) / (10 ^ 6 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hd_pos : 0 < d := by
    have : 0 < (d : ℝ) := lt_of_lt_of_le (by positivity) hd_ge_real
    exact_mod_cast this
  have hd_lt_q3 : d < q / 3 := by
    have hlt_R : (d : ℝ) < (q : ℝ) / 3 - 1 := by
      have hq30 : (10 ^ 30 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h10_30_le_q
      linarith
    have hq_div : (q : ℝ) / 3 - 1 < ((q / 3 : ℕ) : ℝ) := by
      have h1 : q < 3 * (q / 3 + 1) := by omega
      have h1R : (q : ℝ) < 3 * (((q / 3 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      linarith
    exact_mod_cast hlt_R.trans hq_div
  have h2k_gt_dq3 : d * q ^ 3 < 2 * k := by
    have h1 : (d : ℝ) * (q : ℝ) ^ 3 < ((q : ℝ) / (10 ^ 6 : ℝ) + 1) * (q : ℝ) ^ 3 := by
      gcongr
    have h2 : ((q : ℝ) / (10 ^ 6 : ℝ) + 1) * (q : ℝ) ^ 3 =
        (N : ℝ) / (10 ^ 6 : ℝ) + (q : ℝ) ^ 3 := by
      rw [hNq]
      push_cast
      ring
    have h3 : (q : ℝ) ^ 3 < (N : ℝ) / (10 ^ 6 : ℝ) := by
      have h10_6 : (10 ^ 6 : ℝ) < (q : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (by decide : 10 ^ 6 < 10 ^ 30) h10_30_le_q
      have hq3_pos : (0 : ℝ) < (q : ℝ) ^ 3 := by positivity
      calc (q : ℝ) ^ 3
          = (10 ^ 6 : ℝ) * (q : ℝ) ^ 3 / (10 ^ 6 : ℝ) := by ring
        _ < (q : ℝ) * (q : ℝ) ^ 3 / (10 ^ 6 : ℝ) := by gcongr
        _ = (N : ℝ) / (10 ^ 6 : ℝ) := by rw [hNq]; push_cast; ring
    have h4 : (N : ℝ) / (10 ^ 6 : ℝ) + (q : ℝ) ^ 3 < 2 * (k : ℝ) := by linarith
    have h5 : (d : ℝ) * (q : ℝ) ^ 3 < 2 * (k : ℝ) := h1.trans (h2 ▸ h4)
    exact_mod_cast h5
  have hJ_lower_choose : Nat.choose (d + 4) 4 ≤ R.card + 2 * J.card := by
    by_contra! hlt
    exact absurd (hclaim d hd_pos hd_lt_q3 hlt) (not_le_of_gt h2k_gt_dq3)
  have hJ_lower : (N : ℝ) / (10 ^ 26 : ℝ) ≤ (J.card : ℝ) := by
    have hch : (d ^ 4 : ℝ) ≤ 24 * (Nat.choose (d + 4) 4 : ℝ) := by
      exact_mod_cast twentyFour_mul_le_choose_add_four d
    have hch2 : (N : ℝ) / ((10 ^ 6 : ℝ) ^ 4 * 24) ≤ (Nat.choose (d + 4) 4 : ℝ) := by
      have hqdiv4 : ((q : ℝ) / (10 ^ 6 : ℝ)) ^ 4 ≤ (d : ℝ) ^ 4 := by
        gcongr
      calc (N : ℝ) / ((10 ^ 6 : ℝ) ^ 4 * 24)
          = ((q : ℝ) / (10 ^ 6 : ℝ)) ^ 4 / 24 := by rw [hNq]; push_cast; ring
        _ ≤ (d : ℝ) ^ 4 / 24 := by gcongr
        _ ≤ (Nat.choose (d + 4) 4 : ℝ) := by linarith
    have hR_R : (R.card : ℝ) ≤ 10 * (N : ℝ) / (10 ^ 30 : ℝ) := by
      have hR' : (10 ^ 30 : ℝ) * (R.card : ℝ) ≤ 10 * (N : ℝ) := by exact_mod_cast hR_card
      linarith
    have hch_R : (Nat.choose (d + 4) 4 : ℝ) ≤ (R.card : ℝ) + 2 * (J.card : ℝ) := by
      exact_mod_cast hJ_lower_choose
    linarith
  let W : Finset (Vec4 h) := R ∪ (Finset.univ.image u') ∪ (Finset.univ.image v')
  have hW_pos : 0 < W.card := by
    have hJ_pos_R : (0 : ℝ) < (J.card : ℝ) := lt_of_lt_of_le (by positivity) hJ_lower
    have hJ_pos : 0 < J.card := by exact_mod_cast hJ_pos_R
    obtain ⟨j, _⟩ := Finset.card_pos.mp hJ_pos
    exact Finset.card_pos.mpr ⟨u' j, Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem u' (Finset.mem_univ j)))⟩
  have hW_upper : (W.card : ℝ) ≤ 4 / (10 ^ 6 : ℝ) * (N : ℝ) := by
    have hW_card_le : W.card ≤ R.card + 2 * k := by
      have h1 : W.card ≤ R.card + ((Finset.univ.image u') ∪ (Finset.univ.image v')).card := by
        simpa only [W, Finset.union_assoc] using
          Finset.card_union_le R ((Finset.univ.image u') ∪ (Finset.univ.image v'))
      have h2 : ((Finset.univ.image u') ∪ (Finset.univ.image v')).card = 2 * k := by
        simpa using card_pair_image_eq Finset.univ u' v' hu'_inj hv'_inj huv'_disj
      omega
    have hW_R : (W.card : ℝ) ≤ (R.card : ℝ) + 2 * (k : ℝ) := by exact_mod_cast hW_card_le
    have hR_R : (R.card : ℝ) ≤ 10 * (N : ℝ) / (10 ^ 30 : ℝ) := by
      have hR' : (10 ^ 30 : ℝ) * (R.card : ℝ) ≤ 10 * (N : ℝ) := by exact_mod_cast hR_card
      linarith
    have hk_R : 2 * (k : ℝ) < 2 * ((N : ℝ) / (10 ^ 6 : ℝ) + 1) := by linarith
    have hN_big : (10 ^ 12 : ℝ) ≤ (N : ℝ) := by
      have : 10 ^ 12 ≤ N := le_trans (by decide : 10 ^ 12 ≤ 10 ^ 30) h10_30_le_N
      exact_mod_cast this
    linarith
  let Γ : Fin k → Finset (Vec4 h) := fun j ↦
    Finset.univ.filter fun w ↦ w ∈ H₀.commonNeighbors (u' j) (v' j)
  have hΓ_sub_W : ∀ j ∈ J, Γ j ⊆ W := fun j _ w hw ↦ by
    have hw_cn : w ∈ H₀.commonNeighbors (u' j) (v' j) := (Finset.mem_filter.mp hw).2
    rcases hcommon_sub' j hw_cn with hwR | ⟨j₀, _, hw_eq⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hwR)
    · rcases hw_eq with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem u' (Finset.mem_univ j₀)))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem v' (Finset.mem_univ j₀))
  have hΓ_lower : ∀ j ∈ J, q ^ 2 ≤ 5 * (Γ j).card := by
    intro j hj
    have hj_not := (Finset.mem_filter.mp hj).2
    have hcard := hH₀_common (u' j) (v' j) hj_not
    have hfin_eq : (Γ j).card = Nat.card (H₀.commonNeighbors (u' j) (v' j)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rwa [hfin_eq]
  have hΓ_upper : ∀ j ∈ J, (Γ j).card ≤ q * (q - 1) := by
    intro j hj
    have hj_not := (Finset.mem_filter.mp hj).2
    have hnot_ST : ¬ (suzukiTitsGraph h).Adj (u' j) (v' j) := by
      intro hadj
      obtain ⟨C, ⟨hC, huC, hvC⟩, _⟩ := existsUnique_clique_of_adj h hadj
      exact hj_not C hC ⟨huC, hvC⟩
    have hsub : Γ j ⊆
        Finset.univ.filter fun w ↦ w ∈ (suzukiTitsGraph h).commonNeighbors (u' j) (v' j) := by
      intro w hw
      have hw_cn := (Finset.mem_filter.mp hw).2
      rw [SimpleGraph.mem_commonNeighbors] at hw_cn
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (SimpleGraph.mem_commonNeighbors _).mpr
        ⟨hH₀_le hw_cn.1, hH₀_le hw_cn.2⟩⟩
    have hne : u' j ≠ v' j := huv'_ne j
    have hST_card := natCard_commonNeighbors_of_not_adj h hne hnot_ST
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hST_card
    exact (Finset.card_le_card hsub).trans_eq hST_card
  let c : Vec4 h → ℕ := fun w ↦ (J.filter fun j ↦ w ∈ Γ j).card
  have hsum_c : ∑ w ∈ W, c w = ∑ j ∈ J, (Γ j).card := by
    calc ∑ w ∈ W, c w
        = ∑ w ∈ W, ∑ j ∈ J, if w ∈ Γ j then 1 else 0 :=
            Finset.sum_congr rfl fun w _ ↦ by
              simp only [c, Finset.card_filter]
      _ = ∑ j ∈ J, ∑ w ∈ W, if w ∈ Γ j then 1 else 0 := Finset.sum_comm
      _ = ∑ j ∈ J, (Γ j).card :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (hΓ_sub_W j hj)]
  have hsum_c_sq : ∑ w ∈ W, c w ^ 2 = ∑ j ∈ J, ∑ j' ∈ J, (Γ j ∩ Γ j').card := by
    have h1 : ∀ w ∈ W, c w ^ 2 = ∑ j ∈ J, ∑ j' ∈ J, if w ∈ Γ j ∩ Γ j' then 1 else 0 := by
      intro w _
      rw [sq]
      simp only [c, Finset.card_filter, Finset.sum_mul, Finset.mul_sum, Finset.mem_inter]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      by_cases h1 : w ∈ Γ j <;> by_cases h2 : w ∈ Γ j' <;> simp [h1, h2]
    calc ∑ w ∈ W, c w ^ 2
        = ∑ w ∈ W, ∑ j ∈ J, ∑ j' ∈ J, if w ∈ Γ j ∩ Γ j' then 1 else 0 :=
            Finset.sum_congr rfl h1
      _ = ∑ j ∈ J, ∑ w ∈ W, ∑ j' ∈ J, if w ∈ Γ j ∩ Γ j' then 1 else 0 := Finset.sum_comm
      _ = ∑ j ∈ J, ∑ j' ∈ J, ∑ w ∈ W, if w ∈ Γ j ∩ Γ j' then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j ∈ J, ∑ j' ∈ J, (Γ j ∩ Γ j').card :=
            Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun j' _ ↦ by
              rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr ((Finset.inter_subset_left).trans (hΓ_sub_W j hj))]
  have hoverlap : ∑ j ∈ J, ∑ j' ∈ J, (Γ j ∩ Γ j').card ≤
      2500 * J.card ^ 2 + 2 * J.card * q ^ 3 :=
    commonNeighbors_overlap_bound h k q rfl H₀ hH₀_le u' v' hu'_inj hv'_inj huv'_disj
      huv'_ne J (fun j hj ↦ (hJ_spec j).mp hj) Γ (fun j w hw ↦ (Finset.mem_filter.mp hw).2)
      hΓ_upper
  have h2q3_le_500J : 2 * q ^ 3 ≤ 500 * J.card := by
    have hq_ge : 10 ^ 29 ≤ q := le_trans (by decide : 10 ^ 29 ≤ 10 ^ 30) h10_30_le_q
    have hnat : 2 * 10 ^ 26 * q ^ 3 ≤ 500 * N := by
      calc 2 * 10 ^ 26 * q ^ 3
          ≤ 500 * 10 ^ 29 * q ^ 3 := Nat.mul_le_mul_right _ (by decide)
        _ = 500 * (10 ^ 29 * q ^ 3) := by ring
        _ ≤ 500 * (q * q ^ 3) := by gcongr
        _ = 500 * N := by rw [hNq]; ring
    have hnatR : (2 : ℝ) * (q : ℝ) ^ 3 ≤ 500 * ((N : ℝ) / (10 ^ 26 : ℝ)) := by
      have h1 : (2 * 10 ^ 26 : ℝ) * (q : ℝ) ^ 3 ≤ 500 * (N : ℝ) := by exact_mod_cast hnat
      linarith
    have hR' : 2 * (q : ℝ) ^ 3 ≤ 500 * (J.card : ℝ) := hnatR.trans (by gcongr)
    exact_mod_cast hR'
  have hoverlap_3000 : ∑ j ∈ J, ∑ j' ∈ J, (Γ j ∩ Γ j').card ≤ 3000 * J.card ^ 2 := by
    calc ∑ j ∈ J, ∑ j' ∈ J, (Γ j ∩ Γ j').card
        ≤ 2500 * J.card ^ 2 + 2 * J.card * q ^ 3 := hoverlap
      _ = 2500 * J.card ^ 2 + (2 * q ^ 3) * J.card := by ring
      _ ≤ 2500 * J.card ^ 2 + (500 * J.card) * J.card := by gcongr
      _ = 3000 * J.card ^ 2 := by ring
  have hcs := cauchy_schwarz_finset_nat W c
  rw [hsum_c, hsum_c_sq] at hcs
  have hlow_sum : q ^ 2 * J.card ≤ 5 * ∑ j ∈ J, (Γ j).card := by
    calc q ^ 2 * J.card = ∑ _j ∈ J, q ^ 2 := by simp [mul_comm]
      _ ≤ ∑ j ∈ J, 5 * (Γ j).card := Finset.sum_le_sum hΓ_lower
      _ = 5 * ∑ j ∈ J, (Γ j).card := (Finset.mul_sum _ _ _).symm
  have hfinal_nat : N * J.card ^ 2 ≤ 75000 * W.card * J.card ^ 2 := by
    calc N * J.card ^ 2
        = (q ^ 2 * J.card) ^ 2 := by rw [hNq]; ring
      _ ≤ (5 * ∑ j ∈ J, (Γ j).card) ^ 2 := Nat.pow_le_pow_left hlow_sum 2
      _ = 25 * (∑ j ∈ J, (Γ j).card) ^ 2 := by ring
      _ ≤ 25 * (W.card * ∑ j ∈ J, ∑ j' ∈ J, (Γ j ∩ Γ j').card) :=
            Nat.mul_le_mul_left 25 hcs
      _ ≤ 25 * (W.card * (3000 * J.card ^ 2)) :=
            Nat.mul_le_mul_left 25 (Nat.mul_le_mul_left W.card hoverlap_3000)
      _ = 75000 * W.card * J.card ^ 2 := by ring
  have hJ_pos_R : (0 : ℝ) < (J.card : ℝ) := lt_of_lt_of_le (by positivity) hJ_lower
  have hJ_pos : 0 < J.card := by exact_mod_cast hJ_pos_R
  have hNW : N ≤ 75000 * W.card :=
    Nat.le_of_mul_le_mul_right hfinal_nat (pow_pos hJ_pos 2)
  have hNW_R : (N : ℝ) ≤ 75000 * (W.card : ℝ) := by exact_mod_cast hNW
  have hNpos_R : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  linarith

/-- **Main Theorem (`thm:main`).** There exists an absolute constant `δ > 0` (`δ = 1 / 10 ^ 30`)
such that for every sufficiently large odd integer `m`, there exists a finite simple graph `G` on
`N = 16 ^ m` vertices with `G.indepNum ≤ 2` containing no dominating
`K_{⌈(1/2 - δ) N⌉}`-model. -/
theorem exists_graph_not_hasDominatingCliqueModel :
    ∃ δ : ℝ, 0 < δ ∧ ∃ m₀ : ℕ, ∀ m : ℕ, Odd m → m₀ ≤ m →
      ∃ G : SimpleGraph (Fin (16 ^ m)),
        G.indepNum ≤ 2 ∧
          ¬ HasDominatingCliqueModel G (Nat.ceil ((1 / 2 - δ) * ((16 ^ m : ℕ) : ℝ))) :=
  ⟨1 / (10 ^ 30 : ℝ), by positivity, exists_graph_not_hasDominatingCliqueModel_const⟩

/-- **Refutation of the Dominating Hadwiger Conjecture (`con:dom`).** There exist finite
simple graphs of arbitrarily high chromatic number `⌈N / 2⌉` containing no dominating
`K_t`-model with `t = ⌈(1 / 2 - δ) N⌉`. -/
theorem not_dominatingHadwigerConjecture : ¬ DominatingHadwigerConjecture := by
  intro hdom
  obtain ⟨δ, hδ, m₀, hm⟩ := exists_graph_not_hasDominatingCliqueModel
  let m : ℕ := max (2 * m₀ + 1) 1
  have hm_odd : Odd m := ⟨max m₀ 0, by omega⟩
  have hm_ge : m₀ ≤ m := by omega
  obtain ⟨G, hG_indep, hG_no⟩ := hm m hm_odd hm_ge
  let N : ℕ := 16 ^ m
  have hN_even : Even N := ⟨8 * 16 ^ (m - 1), by
    have hm1 : 1 ≤ m := by omega
    rw [show N = 16 ^ (m - 1 + 1) by dsimp only [N]; rw [Nat.sub_add_cancel hm1], pow_succ]
    ring⟩
  have hχ : ((N / 2 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
    simpa [Fintype.card_fin] using
      half_card_le_chromaticNumber_of_indepNum_le_two (V := Fin N)
        (by simpa [Fintype.card_fin] using hN_even) hG_indep
  let t : ℕ := Nat.ceil ((1 / 2 - δ) * ((N : ℕ) : ℝ))
  have ht_le : t ≤ N / 2 := by
    have hhalf_R : ((N / 2 : ℕ) : ℝ) = (N : ℝ) / 2 := by
      rcases hN_even with ⟨k, hk⟩
      rw [hk, show k + k = 2 * k by ring, Nat.mul_div_right _ (by decide)]
      push_cast
      ring
    have ht_lt : (1 / 2 - δ) * (N : ℝ) < (N : ℝ) / 2 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      linarith [mul_pos hδ hNpos]
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · simp [ht0]
    · have hnn : 0 ≤ (1 / 2 - δ) * (N : ℝ) := by
        by_contra! hneg
        have h0 : t = 0 := Nat.ceil_eq_zero.mpr hneg.le
        omega
      have hceil_lt : (t : ℝ) < (1 / 2 - δ) * (N : ℝ) + 1 := Nat.ceil_lt_add_one hnn
      have hR : (t : ℝ) ≤ (N : ℝ) / 2 := by
        have hlt1 : (t : ℝ) < (N : ℝ) / 2 + 1 := lt_trans hceil_lt (by linarith)
        rw [← hhalf_R] at hlt1 ⊢
        by_contra! hgt
        have hsucc : N / 2 + 1 ≤ t := Nat.succ_le_of_lt (by exact_mod_cast hgt)
        have hsuccR : ((N / 2 : ℕ) : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hsucc
        linarith
      rw [← hhalf_R] at hR
      exact_mod_cast hR
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · have hno := hG_no
    change ¬ HasDominatingCliqueModel G t at hno
    rw [ht0] at hno
    exact hno (hasDominatingCliqueModel_zero G)
  · have htχ : (t : ℕ∞) ≤ G.chromaticNumber :=
      le_trans (Nat.cast_le.mpr ht_le) hχ
    exact hG_no (hdom N t G htpos htχ)

private lemma exists_k_maximizing_ceil_le (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ < 1 / 4)
    (m₀ t : ℕ) (ht : 16 ^ (2 * (m₀ + Nat.ceil (130 / δ) + 10) + 1) ≤ t) :
    ∃ k : ℕ,
      m₀ + Nat.ceil (130 / δ) + 10 ≤ k ∧
      Nat.ceil ((1 / 2 - δ) * ((16 ^ (2 * k + 1) : ℕ) : ℝ)) ≤ t ∧
      t < Nat.ceil ((1 / 2 - δ) * ((16 ^ (2 * (k + 1) + 1) : ℕ) : ℝ)) := by
  let k₀ : ℕ := m₀ + Nat.ceil (130 / δ) + 10
  let P : ℕ → Prop := fun k ↦ Nat.ceil ((1 / 2 - δ) * ((16 ^ (2 * k + 1) : ℕ) : ℝ)) ≤ t
  have hP0 : P 0 := by
    dsimp only [P]
    have hle : (1 / 2 - δ) * ((16 ^ (2 * 0 + 1) : ℕ) : ℝ) ≤ 16 := by
      have hpos : (0 : ℝ) ≤ ((16 ^ (2 * 0 + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hle1 : 1 / 2 - δ ≤ 1 := by linarith
      have h1 : (1 / 2 - δ) * ((16 ^ (2 * 0 + 1) : ℕ) : ℝ) ≤
          ((16 ^ (2 * 0 + 1) : ℕ) : ℝ) :=
        mul_le_of_le_one_left hpos hle1
      simpa using h1
    have hc : Nat.ceil ((1 / 2 - δ) * ((16 ^ (2 * 0 + 1) : ℕ) : ℝ)) ≤ 16 :=
      Nat.ceil_le.mpr hle
    have h16 : 16 ≤ 16 ^ (2 * k₀ + 1) := Nat.le_self_pow (by omega) 16
    exact hc.trans (h16.trans ht)
  have hP_bdd : ∀ k, P k → k ≤ 4 * t := fun k hk ↦ by
    have hc : (1 / 4 : ℝ) * ((16 ^ (2 * k + 1) : ℕ) : ℝ) ≤ (t : ℝ) := by
      have hpos : (0 : ℝ) ≤ ((16 ^ (2 * k + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      have h0 : (1 / 4 : ℝ) * ((16 ^ (2 * k + 1) : ℕ) : ℝ) ≤
          (1 / 2 - δ) * ((16 ^ (2 * k + 1) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hpos
      have h1 : (1 / 2 - δ) * ((16 ^ (2 * k + 1) : ℕ) : ℝ) ≤
          (Nat.ceil ((1 / 2 - δ) * ((16 ^ (2 * k + 1) : ℕ) : ℝ)) : ℝ) :=
        Nat.le_ceil _
      have h2 : ((Nat.ceil ((1 / 2 - δ) * ((16 ^ (2 * k + 1) : ℕ) : ℝ)) : ℕ) : ℝ) ≤ (t : ℝ) :=
        by exact_mod_cast hk
      exact (h0.trans h1).trans h2
    have hk_pow : k ≤ 16 ^ (2 * k + 1) := by
      have h1 : k ≤ 2 * k + 1 := by omega
      have h2 : 2 * k + 1 ≤ 2 ^ (2 * k + 1) := (Nat.lt_two_pow_self).le
      have h3 : 2 ^ (2 * k + 1) ≤ 16 ^ (2 * k + 1) := Nat.pow_le_pow_left (by decide) _
      omega
    have hpow_le : 16 ^ (2 * k + 1) ≤ 4 * t := by
      have : ((16 ^ (2 * k + 1) : ℕ) : ℝ) ≤ 4 * (t : ℝ) := by linarith
      exact_mod_cast this
    exact hk_pow.trans hpow_le
  have hP_ex : ∃ k, P k ∧ ¬ P (k + 1) := by
    by_contra! hnot
    have hall : ∀ k, P k := fun k ↦ by
      induction k with
      | zero => exact hP0
      | succ k ih => exact hnot k ih
    have := hP_bdd (4 * t + 1) (hall (4 * t + 1))
    omega
  obtain ⟨k, hk_P, hkp1_not⟩ := hP_ex
  have hk_ge_k0 : k₀ ≤ k := by
    by_contra! hlt
    have hk1 : 2 * (k + 1) + 1 ≤ 2 * k₀ + 1 := by omega
    have hpow : 16 ^ (2 * (k + 1) + 1) ≤ 16 ^ (2 * k₀ + 1) :=
      Nat.pow_le_pow_right (by decide) hk1
    have hceil : Nat.ceil ((1 / 2 - δ) * ((16 ^ (2 * (k + 1) + 1) : ℕ) : ℝ)) ≤
        16 ^ (2 * (k + 1) + 1) := Nat.ceil_le.mpr (by
      have hpos : (0 : ℝ) ≤ ((16 ^ (2 * (k + 1) + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hle1 : 1 / 2 - δ ≤ 1 := by linarith
      exact mul_le_of_le_one_left hpos hle1)
    exact hkp1_not (hceil.trans (hpow.trans ht))
  exact ⟨k, hk_ge_k0, hk_P, lt_of_not_ge hkp1_not⟩

/-- **Linear Chromatic-Gap Corollary (Section 1, Footnote 1).** There exists an absolute
constant `ε > 0` (`ε = δ / 130`) such that for every sufficiently large integer `t`, there is
a finite simple graph `G'` with chromatic number at least `⌈(1 + ε) * t⌉` and no dominating
`K_t`-model. -/
theorem exists_graph_chromaticNumber_ge_not_hasDominatingCliqueModel :
    ∃ ε : ℝ, 0 < ε ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∃ (n : ℕ) (G' : SimpleGraph (Fin n)),
        ((Nat.ceil ((1 + ε) * (t : ℝ)) : ℕ) : ℕ∞) ≤ G'.chromaticNumber ∧
          ¬ HasDominatingCliqueModel G' t := by
  let δ : ℝ := 1 / (10 ^ 30 : ℝ)
  have hδ : (0 : ℝ) < δ := by dsimp only [δ]; positivity
  have hδ_lt_quarter : δ < 1 / 4 := by dsimp only [δ]; norm_num
  obtain ⟨m₀, hm⟩ := exists_graph_not_hasDominatingCliqueModel_const
  let ε : ℝ := δ / 130
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let k₀ : ℕ := m₀ + Nat.ceil (130 / δ) + 10
  let t₀ : ℕ := 16 ^ (2 * k₀ + 1)
  refine ⟨ε, hε, t₀, fun t ht ↦ ?_⟩
  obtain ⟨k, hk_ge_k0, hk_P, hkp1_lt⟩ :=
    exists_k_maximizing_ceil_le δ hδ hδ_lt_quarter m₀ t ht
  let m : ℕ := 2 * k + 1
  have hm_odd : Odd m := ⟨k, rfl⟩
  have hm_ge : m₀ ≤ m := by omega
  obtain ⟨G, hG_indep, hG_no⟩ := hm m hm_odd hm_ge
  let N : ℕ := 16 ^ m
  let t' : ℕ := Nat.ceil ((1 / 2 - δ) * (N : ℝ))
  have ht'_le : t' ≤ t := hk_P
  let kuniv : ℕ := t - t'
  let G'0 := addUniversalVertices G kuniv
  let e : (Fin N ⊕ Fin kuniv) ≃ Fin (N + kuniv) := finSumFinEquiv
  let G' : SimpleGraph (Fin (N + kuniv)) := G'0.comap e.symm
  let iso : G' ≃g G'0 := SimpleGraph.Iso.comap e.symm G'0
  have hG'_no : ¬ HasDominatingCliqueModel G' t := by
    rw [hasDominatingCliqueModel_congr iso, show t = t' + kuniv by omega]
    exact not_hasDominatingCliqueModel_addUniversalVertices hG_no
  have hN_even : Even N := ⟨8 * 16 ^ (2 * k), by
    dsimp only [N, m]
    rw [pow_succ]
    ring⟩
  have hG_χ : ((N / 2 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
    simpa [Fintype.card_fin] using
      half_card_le_chromaticNumber_of_indepNum_le_two (V := Fin N)
        (by simpa [Fintype.card_fin] using hN_even) hG_indep
  have hG'_χ : ((N / 2 + kuniv : ℕ) : ℕ∞) ≤ G'.chromaticNumber := by
    rw [SimpleGraph.chromaticNumber_congr iso]
    exact le_chromaticNumber_addUniversalVertices hG_χ
  have ht_lt : t < Nat.ceil ((1 / 2 - δ) * ((256 * N : ℕ) : ℝ)) := by
    have h256 : 16 ^ (2 * (k + 1) + 1) = 256 * N := by
      dsimp only [N, m]
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
      ring
    rw [← h256]
    exact hkp1_lt
  have ht_lt_real : (t : ℝ) < 128 * (N : ℝ) := by
    have hlt' : t < 128 * N := by
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
      have hceil_le : Nat.ceil ((1 / 2 - δ) * ((256 * N : ℕ) : ℝ)) ≤ 128 * N := by
        refine Nat.ceil_le.mpr ?_
        have h1 : (1 / 2 - δ) * ((256 * N : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (256 * (N : ℝ)) := by
          push_cast
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        calc (1 / 2 - δ) * ((256 * N : ℕ) : ℝ)
            ≤ (1 / 2 : ℝ) * (256 * (N : ℝ)) := h1
          _ = ((128 * N : ℕ) : ℝ) := by push_cast; ring
      exact lt_of_lt_of_le ht_lt hceil_le
    have : (t : ℝ) < ((128 * N : ℕ) : ℝ) := Nat.cast_lt.mpr hlt'
    push_cast at this
    exact this
  have hδN_big : 130 / δ ≤ (N : ℝ) := by
    have hN_ge : (2 : ℝ) ^ (2 * k₀ + 1) ≤ (N : ℝ) := by
      have h1 : 2 ^ (2 * k₀ + 1) ≤ 16 ^ (2 * k₀ + 1) := Nat.pow_le_pow_left (by decide) _
      have h2 : 16 ^ (2 * k₀ + 1) ≤ N := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast h1.trans h2
    have hceil : 130 / δ ≤ (Nat.ceil (130 / δ) : ℝ) := Nat.le_ceil _
    have hk0_le : (Nat.ceil (130 / δ) : ℝ) ≤ (2 : ℝ) ^ (2 * k₀ + 1) := by
      have hnat : Nat.ceil (130 / δ) ≤ 2 ^ (2 * k₀ + 1) := by
        have h1 : Nat.ceil (130 / δ) ≤ 2 * k₀ + 1 := by omega
        exact h1.trans (Nat.lt_two_pow_self).le
      exact_mod_cast hnat
    exact (hceil.trans hk0_le).trans hN_ge
  have hgap_real : (1 + ε) * (t : ℝ) ≤ ((N / 2 + kuniv : ℕ) : ℝ) - 1 := by
    have hhalf_R : ((N / 2 : ℕ) : ℝ) = (N : ℝ) / 2 := by
      rcases hN_even with ⟨r, hr⟩
      rw [hr, show r + r = 2 * r by ring, Nat.mul_div_right _ (by decide)]
      push_cast
      ring
    have hkuniv_R : (kuniv : ℝ) = (t : ℝ) - (t' : ℝ) := by
      have : kuniv + t' = t := Nat.sub_add_cancel ht'_le
      have hR : (kuniv : ℝ) + (t' : ℝ) = (t : ℝ) := by exact_mod_cast this
      linarith
    have ht'_lt : (t' : ℝ) < (1 / 2 - δ) * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _))
    have hdiff : ((N / 2 + kuniv : ℕ) : ℝ) ≥ (t : ℝ) + δ * (N : ℝ) - 1 := by
      push_cast
      linarith
    have hεt : ε * (t : ℝ) ≤ (128 / 130 : ℝ) * (δ * (N : ℝ)) := by
      dsimp only [ε]
      calc (δ / 130) * (t : ℝ) ≤ (δ / 130) * (128 * (N : ℝ)) := by gcongr
        _ = (128 / 130 : ℝ) * (δ * (N : ℝ)) := by ring
    have h2 : (2 : ℝ) ≤ (2 / 130 : ℝ) * (δ * (N : ℝ)) := by
      have hprod : 130 ≤ δ * (N : ℝ) := by
        rw [mul_comm]
        exact (div_le_iff₀ hδ).mp hδN_big
      linarith
    linarith
  have hceil_gap : Nat.ceil ((1 + ε) * (t : ℝ)) ≤ N / 2 + kuniv :=
    Nat.ceil_le.mpr (by linarith)
  exact ⟨N + kuniv, G', le_trans (Nat.cast_le.mpr hceil_gap) hG'_χ, hG'_no⟩

/-- Non-vacuity check for `exists_graph_not_hasDominatingCliqueModel`: witnesses that for a
sufficiently large odd integer `m`, the constructed graph on `16 ^ m` vertices simultaneously
satisfies `indepNum ≤ 2`, `chromaticNumber ≥ 16 ^ m / 2`, and has no dominating
`K_{⌈(1/2 - δ) 16^m⌉}`-model. -/
theorem nonvacuity_mainTheorem_witness :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (m : ℕ) (G : SimpleGraph (Fin (16 ^ m))),
      Odd m ∧ G.indepNum ≤ 2 ∧
        ((16 ^ m / 2 : ℕ) : ℕ∞) ≤ G.chromaticNumber ∧
        ¬ HasDominatingCliqueModel G (Nat.ceil ((1 / 2 - δ) * ((16 ^ m : ℕ) : ℝ))) := by
  obtain ⟨δ, hδ, m₀, hm⟩ := exists_graph_not_hasDominatingCliqueModel
  let m : ℕ := max (2 * m₀ + 1) 1
  have hm_odd : Odd m := ⟨max m₀ 0, by omega⟩
  obtain ⟨G, hG_indep, hG_no⟩ := hm m hm_odd (by omega)
  have hN_even : Even (16 ^ m) := ⟨8 * 16 ^ (m - 1), by
    have hm1 : 1 ≤ m := by omega
    rw [show 16 ^ m = 16 ^ (m - 1 + 1) by rw [Nat.sub_add_cancel hm1], pow_succ]
    ring⟩
  have hχ : ((16 ^ m / 2 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
    simpa [Fintype.card_fin] using
      half_card_le_chromaticNumber_of_indepNum_le_two (V := Fin (16 ^ m))
        (by simpa [Fintype.card_fin] using hN_even) hG_indep
  exact ⟨δ, hδ, m, G, hm_odd, hG_indep, hχ, hG_no⟩

end

end Papers.arxiv_2609_35361
