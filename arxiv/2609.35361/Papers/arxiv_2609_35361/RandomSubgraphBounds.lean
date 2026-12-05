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

public import Papers.arxiv_2609_35361.RandomSubgraph
public import Papers.arxiv_2609_35361.SuzukiTitsQuadForm

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Existence of the Pseudorandom Triangle-Free Subgraph of `ST_q`

This module proves Lemma `lem:random` (`exists_triangleFree_subgraph_suzukiTitsGraph`) of
Illingworth and Steiner (`arXiv:2609.35361`): for all sufficiently large `h`, the Suzuki--Tits
graph `suzukiTitsGraph h` on `𝔽_q^4` (`q = 2 ^ (2 * h + 1)`) admits a triangle-free spanning
subgraph `H₀` such that:

1. For every special clique `C ∈ suzukiTitsCliques h`, `H₀ ∩ C` is complete bipartite with both
   bipartition classes of size at least `q / 3`.
2. Any two vertices `u, v` not lying in a common clique of `suzukiTitsCliques h` have at least
   `q ^ 2 / 5` common neighbors in `H₀`.
3. `H₀.indepNum < 2 * q ^ 3`.

## Main declarations

- `Papers.arxiv_2609_35361.exists_triangleFree_subgraph_suzukiTitsGraph`: main existence
  theorem (`lem:random`).
- `Papers.arxiv_2609_35361.nonvacuity_randomSubgraph_h1`: concrete non-vacuity check at `h = 1`.

## Source correspondence

- `main.tex`, Section 3.1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_35361

noncomputable section

private abbrev Vec4 (h : ℕ) := Fin 4 → GaloisField 2 (2 * h + 1)

private lemma exists_unique_clique_pair_of_commonNeighbor (h : ℕ)
    {u v w : Vec4 h} (hno : ∀ C ∈ suzukiTitsCliques h, ¬ (u ∈ C ∧ v ∈ C))
    (hwu : (suzukiTitsGraph h).Adj u w) (hwv : (suzukiTitsGraph h).Adj v w) :
    ∃ (Cu : suzukiTitsCliques h) (Cv : suzukiTitsCliques h),
      Cu ≠ Cv ∧ u ∈ Cu.1 ∧ w ∈ Cu.1 ∧ v ∈ Cv.1 ∧ w ∈ Cv.1 ∧
      (∀ C : suzukiTitsCliques h, u ∈ C.1 → w ∈ C.1 → C = Cu) ∧
      (∀ C : suzukiTitsCliques h, v ∈ C.1 → w ∈ C.1 → C = Cv) := by
  obtain ⟨Cu, ⟨hCu, huCu, hwCu⟩, huniqU⟩ := existsUnique_clique_of_adj h hwu
  obtain ⟨Cv, ⟨hCv, hvCv, hwCv⟩, huniqV⟩ := existsUnique_clique_of_adj h hwv
  refine ⟨⟨Cu, hCu⟩, ⟨Cv, hCv⟩, fun heq ↦ ?_, huCu, hwCu, hvCv, hwCv,
    fun C huC hwC ↦ Subtype.ext (huniqU C.1 ⟨C.2, huC, hwC⟩),
    fun C hvC hwC ↦ Subtype.ext (huniqV C.1 ⟨C.2, hvC, hwC⟩)⟩
  have hCuCv : Cu = Cv := congrArg Subtype.val heq
  exact hno Cu hCu ⟨huCu, hCuCv ▸ hvCv⟩

private lemma commonNeighbor_cliques_pairwise_distinct (h : ℕ)
    {u v w₁ w₂ : Vec4 h} (hno : ∀ C ∈ suzukiTitsCliques h, ¬ (u ∈ C ∧ v ∈ C))
    (hw12 : w₁ ≠ w₂)
    {Cu₁ Cv₁ Cu₂ Cv₂ : suzukiTitsCliques h}
    (hu1 : u ∈ Cu₁.1) (hw1u : w₁ ∈ Cu₁.1)
    (hv1 : v ∈ Cv₁.1) (hw1v : w₁ ∈ Cv₁.1)
    (hu2 : u ∈ Cu₂.1) (hw2u : w₂ ∈ Cu₂.1)
    (hv2 : v ∈ Cv₂.1) (hw2v : w₂ ∈ Cv₂.1) :
    Cu₁ ≠ Cu₂ ∧ Cv₁ ≠ Cv₂ ∧ Cu₁ ≠ Cv₂ ∧ Cv₁ ≠ Cu₂ := by
  classical
  refine ⟨fun h12 ↦ ?_, fun h12 ↦ ?_, fun h12 ↦ ?_, fun h12 ↦ ?_⟩
  · have hCu : Cu₁.1 = Cu₂.1 := congrArg Subtype.val h12
    have htri : (suzukiTitsGraph h).IsNClique 3 ({v, w₁, w₂} : Finset (Vec4 h)) := by
      have hvw1 : (suzukiTitsGraph h).Adj v w₁ :=
        (isNClique_of_mem_suzukiTitsCliques h Cv₁.2).isClique hv1 hw1v
          (fun heq ↦ hno Cu₁ Cu₁.2 ⟨hu1, heq ▸ hw1u⟩)
      have hvw2 : (suzukiTitsGraph h).Adj v w₂ :=
        (isNClique_of_mem_suzukiTitsCliques h Cv₂.2).isClique hv2 hw2v
          (fun heq ↦ hno Cu₂ Cu₂.2 ⟨hu2, heq ▸ hw2u⟩)
      have hw1w2 : (suzukiTitsGraph h).Adj w₁ w₂ :=
        (isNClique_of_mem_suzukiTitsCliques h Cu₁.2).isClique hw1u (hCu ▸ hw2u) hw12
      refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        exacts [(hab rfl).elim, hvw1, hvw2, hvw1.symm, (hab rfl).elim, hw1w2,
          hvw2.symm, hw1w2.symm, (hab rfl).elim]
      · have hvw1_ne : v ≠ w₁ := (suzukiTitsGraph h).ne_of_adj hvw1
        have hvw2_ne : v ≠ w₂ := (suzukiTitsGraph h).ne_of_adj hvw2
        rw [Finset.card_insert_of_notMem, Finset.card_pair hw12]
        simp [hvw1_ne, hvw2_ne]
    obtain ⟨C', hC', hsub⟩ := exists_clique_of_isNClique_three h htri
    obtain ⟨_, _, huniq⟩ := existsUnique_clique_of_adj h
      ((isNClique_of_mem_suzukiTitsCliques h Cu₁.2).isClique hw1u (hCu ▸ hw2u) hw12)
    have hCC' : C' = Cu₁.1 :=
      (huniq C' ⟨hC', hsub (by simp), hsub (by simp)⟩).trans
        (huniq Cu₁.1 ⟨Cu₁.2, hw1u, hCu ▸ hw2u⟩).symm
    exact hno Cu₁ Cu₁.2 ⟨hu1, hCC' ▸ hsub (by simp)⟩
  · have hCv : Cv₁.1 = Cv₂.1 := congrArg Subtype.val h12
    have htri : (suzukiTitsGraph h).IsNClique 3 ({u, w₁, w₂} : Finset (Vec4 h)) := by
      have huw1 : (suzukiTitsGraph h).Adj u w₁ :=
        (isNClique_of_mem_suzukiTitsCliques h Cu₁.2).isClique hu1 hw1u
          (fun heq ↦ hno Cv₁ Cv₁.2 ⟨heq ▸ hw1v, hv1⟩)
      have huw2 : (suzukiTitsGraph h).Adj u w₂ :=
        (isNClique_of_mem_suzukiTitsCliques h Cu₂.2).isClique hu2 hw2u
          (fun heq ↦ hno Cv₂ Cv₂.2 ⟨heq ▸ hw2v, hv2⟩)
      have hw1w2 : (suzukiTitsGraph h).Adj w₁ w₂ :=
        (isNClique_of_mem_suzukiTitsCliques h Cv₁.2).isClique hw1v (hCv ▸ hw2v) hw12
      refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        exacts [(hab rfl).elim, huw1, huw2, huw1.symm, (hab rfl).elim, hw1w2,
          huw2.symm, hw1w2.symm, (hab rfl).elim]
      · have huw1_ne : u ≠ w₁ := (suzukiTitsGraph h).ne_of_adj huw1
        have huw2_ne : u ≠ w₂ := (suzukiTitsGraph h).ne_of_adj huw2
        rw [Finset.card_insert_of_notMem, Finset.card_pair hw12]
        simp [huw1_ne, huw2_ne]
    obtain ⟨C', hC', hsub⟩ := exists_clique_of_isNClique_three h htri
    obtain ⟨_, _, huniq⟩ := existsUnique_clique_of_adj h
      ((isNClique_of_mem_suzukiTitsCliques h Cv₁.2).isClique hw1v (hCv ▸ hw2v) hw12)
    have hCC' : C' = Cv₁.1 :=
      (huniq C' ⟨hC', hsub (by simp), hsub (by simp)⟩).trans
        (huniq Cv₁.1 ⟨Cv₁.2, hw1v, hCv ▸ hw2v⟩).symm
    exact hno Cv₁ Cv₁.2 ⟨hCC' ▸ hsub (by simp), hv1⟩
  · have hC : Cu₁.1 = Cv₂.1 := congrArg Subtype.val h12
    exact hno Cu₁ Cu₁.2 ⟨hu1, hC ▸ hv2⟩
  · have hC : Cv₁.1 = Cu₂.1 := congrArg Subtype.val h12
    exact hno Cv₁ Cv₁.2 ⟨hC ▸ hu2, hv1⟩

private lemma card_bad_bipartite_clique_rat (h : ℕ) [DecidableEq (Vec4 h)]
    (C : suzukiTitsCliques h) :
    let q := 2 ^ (2 * h + 1)
    ((Fintype.card {ω : ColoringSample h //
      ¬ (q ≤ 3 * (Finset.univ.filter fun u : C.1 ↦ ω C u = true).card ∧
         q ≤ 3 * (Finset.univ.filter fun u : C.1 ↦ ω C u = false).card)} : ℕ) : ℚ) ≤
      2 * (∑ k ∈ Finset.range (q / 3 + 1), (Nat.choose q k : ℚ)) *
        (Fintype.card (ColoringSample h) : ℚ) / (2 : ℚ) ^ q := by
  classical
  intro q
  have hCcard : Fintype.card C.1 = q := by
    rw [Fintype.card_coe]
    exact card_of_mem_suzukiTitsCliques h C.2
  have hM : ∀ C' : suzukiTitsCliques h, Fintype.card (C'.1 → Bool) = 2 ^ q := fun C' ↦ by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_of_mem_suzukiTitsCliques h C'.2]
  have hΩ : Fintype.card (ColoringSample h) = (2 ^ q) ^ (suzukiTitsCliques h).card := by
    rw [Fintype.card_pi]
    simp_rw [hM]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  let Ptrue : (C.1 → Bool) → Prop := fun f ↦
    3 * (Finset.univ.filter fun u : C.1 ↦ f u = true).card < q
  let Pfalse : (C.1 → Bool) → Prop := fun f ↦
    3 * (Finset.univ.filter fun u : C.1 ↦ f u = false).card < q
  have htrue_card : Fintype.card {f : C.1 → Bool // Ptrue f} ≤
      ∑ k ∈ Finset.range (q / 3 + 1), Nat.choose q k := by
    let S := (Finset.range (q / 3 + 1)).biUnion fun k ↦
      Finset.univ.filter fun f : C.1 → Bool ↦
        (Finset.univ.filter fun u : C.1 ↦ f u = true).card = k
    have hsub : Finset.univ.filter Ptrue ⊆ S := by
      intro f hf
      rw [Finset.mem_filter] at hf
      rw [Finset.mem_biUnion]
      refine ⟨(Finset.univ.filter fun u : C.1 ↦ f u = true).card,
        Finset.mem_range.mpr (Nat.lt_succ_of_le
          ((Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by omega))),
        Finset.mem_filter.mpr ⟨Finset.mem_univ f, rfl⟩⟩
    calc Fintype.card {f : C.1 → Bool // Ptrue f}
        = (Finset.univ.filter Ptrue).card := Fintype.card_subtype Ptrue
      _ ≤ S.card := Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.range (q / 3 + 1),
            (Finset.univ.filter fun f : C.1 → Bool ↦
              (Finset.univ.filter fun u : C.1 ↦ f u = true).card = k).card :=
          Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range (q / 3 + 1), Nat.choose q k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Fintype.card_subtype]
          exact card_filter_boolFun_true hCcard k
  have hfalse_card : Fintype.card {f : C.1 → Bool // Pfalse f} ≤
      ∑ k ∈ Finset.range (q / 3 + 1), Nat.choose q k := by
    let e : {f : C.1 → Bool // Pfalse f} ≃ {f : C.1 → Bool // Ptrue f} :=
      { toFun := fun f ↦ ⟨fun u ↦ !(f.1 u), by
          dsimp only [Ptrue, Pfalse]
          convert f.2 using 3
          ext u
          cases f.1 u <;> simp⟩
        invFun := fun f ↦ ⟨fun u ↦ !(f.1 u), by
          dsimp only [Ptrue, Pfalse]
          convert f.2 using 3
          ext u
          cases f.1 u <;> simp⟩
        left_inv := fun f ↦ Subtype.ext (funext fun u ↦ Bool.not_not (f.1 u))
        right_inv := fun f ↦ Subtype.ext (funext fun u ↦ Bool.not_not (f.1 u)) }
    rw [Fintype.card_congr e]
    exact htrue_card
  have hpi_true := card_pi_forall_mem_mul_pow ({C} : Finset (suzukiTitsCliques h))
    (fun C' f ↦ 3 * (Finset.univ.filter fun u : C'.1 ↦ f u = true).card < q)
    (2 ^ q) hM (fun _ ↦ Fintype.card {f : C.1 → Bool // Ptrue f}) (fun C' hC' ↦ by
      rcases Finset.mem_singleton.mp hC' with rfl; exact le_rfl)
  have hpi_false := card_pi_forall_mem_mul_pow ({C} : Finset (suzukiTitsCliques h))
    (fun C' f ↦ 3 * (Finset.univ.filter fun u : C'.1 ↦ f u = false).card < q)
    (2 ^ q) hM (fun _ ↦ Fintype.card {f : C.1 → Bool // Pfalse f}) (fun C' hC' ↦ by
      rcases Finset.mem_singleton.mp hC' with rfl; exact le_rfl)
  let Q : ColoringSample h → Prop := fun ω ↦
    q ≤ 3 * (Finset.univ.filter fun u : C.1 ↦ ω C u = true).card ∧
    q ≤ 3 * (Finset.univ.filter fun u : C.1 ↦ ω C u = false).card
  have hbad_le : Fintype.card {ω : ColoringSample h // ¬ Q ω} ≤
      Fintype.card {ω : ColoringSample h // Ptrue (ω C)} +
        Fintype.card {ω : ColoringSample h // Pfalse (ω C)} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
    have hsub : Finset.univ.filter (fun ω ↦ ¬ Q ω) ⊆
        Finset.univ.filter (fun ω ↦ Ptrue (ω C)) ∪
          Finset.univ.filter (fun ω ↦ Pfalse (ω C)) := by
      intro ω hω
      rw [Finset.mem_filter] at hω
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : q ≤ 3 * (Finset.univ.filter fun u : C.1 ↦ ω C u = true).card
      · exact Or.inr ⟨Finset.mem_univ _, Nat.lt_of_not_ge fun h2 ↦ hω.2 ⟨h1, h2⟩⟩
      · exact Or.inl ⟨Finset.mem_univ _, Nat.lt_of_not_ge h1⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hmul_le : Fintype.card {ω : ColoringSample h // ¬ Q ω} * 2 ^ q ≤
      2 * (∑ k ∈ Finset.range (q / 3 + 1), Nat.choose q k) * Fintype.card (ColoringSample h) := by
    rw [Fintype.card_coe] at hpi_true hpi_false
    have hpi_true' : Fintype.card {ω : ColoringSample h // Ptrue (ω C)} * 2 ^ q ≤
        Fintype.card {f : C.1 → Bool // Ptrue f} * Fintype.card (ColoringSample h) := by
      have h1 : Fintype.card {ω : ColoringSample h // Ptrue (ω C)} =
          Fintype.card {ω : ColoringSample h // ∀ C' ∈ ({C} : Finset _),
            3 * (Finset.univ.filter fun u : C'.1 ↦ ω C' u = true).card < q} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [Ptrue])
      rw [h1, hΩ]
      simpa only [Finset.card_singleton, pow_one, Finset.prod_singleton] using hpi_true
    have ht1 : Fintype.card {ω : ColoringSample h // Ptrue (ω C)} * 2 ^ q ≤
        (∑ k ∈ Finset.range (q / 3 + 1), Nat.choose q k) * Fintype.card (ColoringSample h) :=
      hpi_true'.trans (Nat.mul_le_mul_right _ htrue_card)
    have hpi_false' : Fintype.card {ω : ColoringSample h // Pfalse (ω C)} * 2 ^ q ≤
        Fintype.card {f : C.1 → Bool // Pfalse f} * Fintype.card (ColoringSample h) := by
      have h1 : Fintype.card {ω : ColoringSample h // Pfalse (ω C)} =
          Fintype.card {ω : ColoringSample h // ∀ C' ∈ ({C} : Finset _),
            3 * (Finset.univ.filter fun u : C'.1 ↦ ω C' u = false).card < q} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [Pfalse])
      rw [h1, hΩ]
      simpa only [Finset.card_singleton, pow_one, Finset.prod_singleton] using hpi_false
    have hf1 : Fintype.card {ω : ColoringSample h // Pfalse (ω C)} * 2 ^ q ≤
        (∑ k ∈ Finset.range (q / 3 + 1), Nat.choose q k) * Fintype.card (ColoringSample h) :=
      hpi_false'.trans (Nat.mul_le_mul_right _ hfalse_card)
    let S := ∑ k ∈ Finset.range (q / 3 + 1), Nat.choose q k
    calc Fintype.card {ω : ColoringSample h // ¬ Q ω} * 2 ^ q
        ≤ (Fintype.card {ω : ColoringSample h // Ptrue (ω C)} +
            Fintype.card {ω : ColoringSample h // Pfalse (ω C)}) * 2 ^ q :=
            Nat.mul_le_mul_right _ hbad_le
      _ = Fintype.card {ω : ColoringSample h // Ptrue (ω C)} * 2 ^ q +
            Fintype.card {ω : ColoringSample h // Pfalse (ω C)} * 2 ^ q := add_mul _ _ _
      _ ≤ S * Fintype.card (ColoringSample h) + S * Fintype.card (ColoringSample h) :=
            Nat.add_le_add ht1 hf1
      _ = 2 * S * Fintype.card (ColoringSample h) := by ring
  have hmulQ : (Fintype.card {ω : ColoringSample h // ¬ Q ω} : ℚ) * (2 : ℚ) ^ q ≤
      2 * (∑ k ∈ Finset.range (q / 3 + 1), (Nat.choose q k : ℚ)) *
        (Fintype.card (ColoringSample h) : ℚ) := by
    exact_mod_cast hmul_le
  exact (le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ q)).mpr hmulQ

private lemma card_bad_commonNeighbors_pair (h : ℕ) [DecidableEq (Vec4 h)]
    {u v : Vec4 h} (hno : ∀ C ∈ suzukiTitsCliques h, ¬ (u ∈ C ∧ v ∈ C)) :
    let q := 2 ^ (2 * h + 1)
    let n := q * (q - 1)
    (Fintype.card {ω : ColoringSample h //
      ¬ (q ^ 2 ≤ 5 * Nat.card ((randomSubgraph h ω).commonNeighbors u v))} : ℕ) *
      (4 : ℕ) ^ n ≤
      (∑ k ∈ Finset.range (q ^ 2 / 5 + 1), Nat.choose n k * 3 ^ (n - k)) *
        Fintype.card (ColoringSample h) := by
  classical
  intro q n
  let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
  let _ : Fintype (Vec4 h) := inferInstance
  have hne : u ≠ v := by
    rintro rfl
    have hpos : 0 < ((suzukiTitsCliques h).filter (fun C ↦ u ∈ C)).card := by
      have heq : ((suzukiTitsCliques h).filter (fun C ↦ u ∈ C)).card =
          (2 ^ (2 * h + 1)) ^ 2 + 1 := by
        convert card_cliques_containing_vertex h u
      omega
    obtain ⟨C, hC⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hC
    exact hno C hC.1 ⟨hC.2, hC.2⟩
  have hnot_adj : ¬ (suzukiTitsGraph h).Adj u v := by
    intro hadj
    obtain ⟨C, ⟨hC, hu, hv⟩, _⟩ := existsUnique_clique_of_adj h hadj
    exact hno C hC ⟨hu, hv⟩
  let Γ : Finset (Vec4 h) :=
    Finset.univ.filter fun w ↦ w ∈ (suzukiTitsGraph h).commonNeighbors u v
  have hΓ_card : Γ.card = n := by
    dsimp only [Γ, n]
    convert card_commonNeighbors_of_not_adj h hne hnot_adj
  have hpair_ex : ∀ w : Γ, ∃ (Cu Cv : suzukiTitsCliques h),
      Cu ≠ Cv ∧ u ∈ Cu.1 ∧ w.1 ∈ Cu.1 ∧ v ∈ Cv.1 ∧ w.1 ∈ Cv.1 ∧
      (∀ C : suzukiTitsCliques h, u ∈ C.1 → w.1 ∈ C.1 → C = Cu) ∧
      (∀ C : suzukiTitsCliques h, v ∈ C.1 → w.1 ∈ C.1 → C = Cv) := by
    intro w
    have hw := w.2
    rw [Finset.mem_filter, SimpleGraph.mem_commonNeighbors] at hw
    exact exists_unique_clique_pair_of_commonNeighbor h hno hw.2.1 hw.2.2
  let Cu : Γ → suzukiTitsCliques h := fun w ↦ (hpair_ex w).choose
  let Cv : Γ → suzukiTitsCliques h := fun w ↦ (hpair_ex w).choose_spec.choose
  have hCuCv_ne : ∀ w : Γ, Cu w ≠ Cv w := fun w ↦ (hpair_ex w).choose_spec.choose_spec.1
  have huCu : ∀ w : Γ, u ∈ (Cu w).1 :=
    fun w ↦ (hpair_ex w).choose_spec.choose_spec.2.1
  have hwCu : ∀ w : Γ, w.1 ∈ (Cu w).1 :=
    fun w ↦ (hpair_ex w).choose_spec.choose_spec.2.2.1
  have hvCv : ∀ w : Γ, v ∈ (Cv w).1 :=
    fun w ↦ (hpair_ex w).choose_spec.choose_spec.2.2.2.1
  have hwCv : ∀ w : Γ, w.1 ∈ (Cv w).1 :=
    fun w ↦ (hpair_ex w).choose_spec.choose_spec.2.2.2.2.1
  have huniqU : ∀ (w : Γ) (C : suzukiTitsCliques h),
      u ∈ C.1 → w.1 ∈ C.1 → C = Cu w :=
    fun w ↦ (hpair_ex w).choose_spec.choose_spec.2.2.2.2.2.1
  have huniqV : ∀ (w : Γ) (C : suzukiTitsCliques h),
      v ∈ C.1 → w.1 ∈ C.1 → C = Cv w :=
    fun w ↦ (hpair_ex w).choose_spec.choose_spec.2.2.2.2.2.2
  have hdisj : ∀ w₁ w₂ : Γ, w₁ ≠ w₂ →
      Cu w₁ ≠ Cu w₂ ∧ Cv w₁ ≠ Cv w₂ ∧ Cu w₁ ≠ Cv w₂ ∧ Cv w₁ ≠ Cu w₂ :=
    fun w₁ w₂ hw12 ↦ commonNeighbor_cliques_pairwise_distinct h hno (Subtype.coe_ne_coe.mpr hw12)
      (huCu w₁) (hwCu w₁) (hvCv w₁) (hwCv w₁) (huCu w₂) (hwCu w₂) (hvCv w₂) (hwCv w₂)
  have hgood_iff : ∀ (ω : ColoringSample h) (w : Γ),
      w.1 ∈ (randomSubgraph h ω).commonNeighbors u v ↔
        ω (Cu w) ⟨u, huCu w⟩ ≠ ω (Cu w) ⟨w.1, hwCu w⟩ ∧
        ω (Cv w) ⟨v, hvCv w⟩ ≠ ω (Cv w) ⟨w.1, hwCv w⟩ := by
    intro ω w
    rw [SimpleGraph.mem_commonNeighbors]
    constructor
    · rintro ⟨⟨C₁, hu1, hw1, hne1⟩, ⟨C₂, hv2, hw2, hne2⟩⟩
      rcases huniqU w C₁ hu1 hw1 with rfl
      rcases huniqV w C₂ hv2 hw2 with rfl
      exact ⟨hne1, hne2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨Cu w, huCu w, hwCu w, h1⟩, ⟨Cv w, hvCv w, hwCv w, h2⟩⟩
  have hM : ∀ C : suzukiTitsCliques h, Fintype.card (C.1 → Bool) = 2 ^ q := fun C ↦ by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_of_mem_suzukiTitsCliques h C.2]
  let S₁ : Finset (suzukiTitsCliques h) := Finset.univ.image Cu
  let S₂ : Finset (suzukiTitsCliques h) := Finset.univ.image Cv
  have hCu_inj : Function.Injective Cu := fun w₁ w₂ h12 ↦ by
    by_contra hw
    exact (hdisj w₁ w₂ hw).1 h12
  have hCv_inj : Function.Injective Cv := fun w₁ w₂ h12 ↦ by
    by_contra hw
    exact (hdisj w₁ w₂ hw).2.1 h12
  have hS12_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    rintro C hC1 hC2
    rw [Finset.mem_image] at hC1 hC2
    rcases hC1 with ⟨w₁, _, rfl⟩
    rcases hC2 with ⟨w₂, _, h12⟩
    by_cases hw : w₁ = w₂
    · subst hw; exact hCuCv_ne w₁ h12.symm
    · exact (hdisj w₁ w₂ hw).2.2.1 h12.symm
  let γ : Γ → Type := fun w ↦ ((Cu w).1 → Bool) × ((Cv w).1 → Bool)
  have eq_rec_fun : ∀ {C₁ C₂ : suzukiTitsCliques h} (hEq : C₁ = C₂)
      (g : C₁.1 → Bool), (hEq ▸ g : C₂.1 → Bool) = fun x ↦ g ⟨x.1, hEq ▸ x.2⟩ := by
    rintro C₁ C₂ rfl g; rfl
  have app_congr : ∀ {C₁ C₂ : suzukiTitsCliques h} (ω : ColoringSample h)
      (hEq : C₁ = C₂) (x : C₂.1) (hx : x.1 ∈ C₁.1),
      ω C₁ ⟨x.1, hx⟩ = ω C₂ x := by
    rintro C₁ C₂ ω rfl ⟨x, hx⟩ hx'; rfl
  have prod_congr₁ : ∀ (p : (∀ w : Γ, γ w) ×
      (∀ C : {C : suzukiTitsCliques h // C ∉ S₁ ∪ S₂}, C.1.1 → Bool))
      {w₁ w₂ : Γ} (hw : w₁ = w₂) (x : (Cu w₂).1) (hx : x.1 ∈ (Cu w₁).1),
      (p.1 w₁).1 ⟨x.1, hx⟩ = (p.1 w₂).1 x := by
    rintro p w₁ w₂ rfl ⟨x, hx⟩ hx'; rfl
  have prod_congr₂ : ∀ (p : (∀ w : Γ, γ w) ×
      (∀ C : {C : suzukiTitsCliques h // C ∉ S₁ ∪ S₂}, C.1.1 → Bool))
      {w₁ w₂ : Γ} (hw : w₁ = w₂) (x : (Cv w₂).1) (hx : x.1 ∈ (Cv w₁).1),
      (p.1 w₁).2 ⟨x.1, hx⟩ = (p.1 w₂).2 x := by
    rintro p w₁ w₂ rfl ⟨x, hx⟩ hx'; rfl
  let eAll : ColoringSample h ≃ (∀ w : Γ, γ w) ×
      (∀ C : {C : suzukiTitsCliques h // C ∉ S₁ ∪ S₂}, C.1.1 → Bool) :=
    { toFun := fun ω ↦ (fun w ↦ (ω (Cu w), ω (Cv w)), fun C ↦ ω C.1)
      invFun := fun p C ↦
        if h1 : C ∈ S₁ then
          let w := (Finset.mem_image.mp h1).choose
          have hw : Cu w = C := (Finset.mem_image.mp h1).choose_spec.2
          hw ▸ (p.1 w).1
        else if h2 : C ∈ S₂ then
          let w := (Finset.mem_image.mp h2).choose
          have hw : Cv w = C := (Finset.mem_image.mp h2).choose_spec.2
          hw ▸ (p.1 w).2
        else
          p.2 ⟨C, Finset.mem_union.not.mpr (not_or.mpr ⟨h1, h2⟩)⟩
      left_inv := fun ω ↦ funext fun C ↦ by
        by_cases h1 : C ∈ S₁
        · simp only [h1, ↓reduceDIte]
          generalize_proofs hspec
          rw [eq_rec_fun hspec.choose_spec.2]
          exact funext fun x ↦ app_congr ω hspec.choose_spec.2 x _
        · by_cases h2 : C ∈ S₂
          · simp only [h1, h2, ↓reduceDIte]
            generalize_proofs hspec
            rw [eq_rec_fun hspec.choose_spec.2]
            exact funext fun x ↦ app_congr ω hspec.choose_spec.2 x _
          · simp [h1, h2]
      right_inv := fun p ↦ Prod.ext
        (funext fun w ↦ Prod.ext
          (funext fun x ↦ by
            have h1 : Cu w ∈ S₁ := Finset.mem_image_of_mem Cu (Finset.mem_univ w)
            dsimp only
            simp only [h1, ↓reduceDIte]
            generalize_proofs hspec
            rw [eq_rec_fun hspec.choose_spec.2]
            exact prod_congr₁ p (hCu_inj hspec.choose_spec.2) x _)
          (funext fun x ↦ by
            have h1 : Cv w ∉ S₁ := fun hmem ↦ Finset.disjoint_left.mp hS12_disj hmem
              (Finset.mem_image_of_mem Cv (Finset.mem_univ w))
            have h2 : Cv w ∈ S₂ := Finset.mem_image_of_mem Cv (Finset.mem_univ w)
            dsimp only
            simp only [h1, h2, ↓reduceDIte]
            generalize_proofs hspec
            rw [eq_rec_fun hspec.choose_spec.2]
            exact prod_congr₂ p (hCv_inj hspec.choose_spec.2) x _))
        (funext fun C ↦ funext fun x ↦ by
          have hnot : C.1 ∉ S₁ ∪ S₂ := C.2
          have h1 : C.1 ∉ S₁ := fun hmem ↦ hnot (Finset.mem_union_left _ hmem)
          have h2 : C.1 ∉ S₂ := fun hmem ↦ hnot (Finset.mem_union_right _ hmem)
          dsimp only
          simp only [h1, h2, ↓reduceDIte]) }
  let goodPair : ∀ w : Γ, γ w → Prop := fun w p ↦
    p.1 ⟨u, huCu w⟩ ≠ p.1 ⟨w.1, hwCu w⟩ ∧ p.2 ⟨v, hvCv w⟩ ≠ p.2 ⟨w.1, hwCv w⟩
  have hgood_pair_card :
      ∀ w : Γ, 4 * Fintype.card {p : γ w // goodPair w p} = (2 ^ q) ^ 2 := by
    intro w
    have hw_mem := (Finset.mem_filter.mp w.2).2
    rw [SimpleGraph.mem_commonNeighbors] at hw_mem
    have huw : (⟨u, huCu w⟩ : (Cu w).1) ≠ ⟨w.1, hwCu w⟩ :=
      fun heq ↦ (suzukiTitsGraph h).ne_of_adj hw_mem.1 (congrArg Subtype.val heq)
    have hvw : (⟨v, hvCv w⟩ : (Cv w).1) ≠ ⟨w.1, hwCv w⟩ :=
      fun heq ↦ (suzukiTitsGraph h).ne_of_adj hw_mem.2 (congrArg Subtype.val heq)
    have h1 := card_boolFun_ne_pair
      (by rw [Fintype.card_coe]; exact card_of_mem_suzukiTitsCliques h (Cu w).2 :
        Fintype.card (Cu w).1 = q) huw
    have h2 := card_boolFun_ne_pair
      (by rw [Fintype.card_coe]; exact card_of_mem_suzukiTitsCliques h (Cv w).2 :
        Fintype.card (Cv w).1 = q) hvw
    let eP : {p : γ w // goodPair w p} ≃
        {f : (Cu w).1 → Bool // f ⟨u, huCu w⟩ ≠ f ⟨w.1, hwCu w⟩} ×
        {g : (Cv w).1 → Bool // g ⟨v, hvCv w⟩ ≠ g ⟨w.1, hwCv w⟩} :=
      { toFun := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
        invFun := fun q ↦ ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [Fintype.card_congr eP, Fintype.card_prod]
    calc 4 * (Fintype.card {f : (Cu w).1 → Bool // f ⟨u, huCu w⟩ ≠ f ⟨w.1, hwCu w⟩} *
            Fintype.card {g : (Cv w).1 → Bool // g ⟨v, hvCv w⟩ ≠ g ⟨w.1, hwCv w⟩})
        = (2 * Fintype.card {f : (Cu w).1 → Bool // f ⟨u, huCu w⟩ ≠ f ⟨w.1, hwCu w⟩}) *
            (2 * Fintype.card {g : (Cv w).1 → Bool // g ⟨v, hvCv w⟩ ≠ g ⟨w.1, hwCv w⟩}) := by ring
      _ = 2 ^ q * 2 ^ q := by rw [h1, h2]
      _ = (2 ^ q) ^ 2 := (sq _).symm
  have hbad_pair_card : ∀ w : Γ,
      4 * Fintype.card {p : γ w // ¬ goodPair w p} = 3 * (2 ^ q) ^ 2 := by
    intro w
    have htot := Fintype.card_subtype_compl (goodPair w)
    have hγ : Fintype.card (γ w) = (2 ^ q) ^ 2 := by
      rw [Fintype.card_prod, hM (Cu w), hM (Cv w), sq]
    rw [hγ] at htot
    have hg := hgood_pair_card w
    omega
  have hΓ_fin : Fintype.card Γ = n := by
    rw [Fintype.card_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter, hΓ_card]
  have hS_card : (S₁ ∪ S₂).card = 2 * n := by
    rw [Finset.card_union_of_disjoint hS12_disj, Finset.card_image_of_injective _ hCu_inj,
      Finset.card_image_of_injective _ hCv_inj, Finset.card_univ, hΓ_fin]
    ring
  have hS_fin : Fintype.card {C : suzukiTitsCliques h // C ∈ S₁ ∪ S₂} = 2 * n := by
    rw [Fintype.card_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter, hS_card]
  have hRest_card :
      Fintype.card (∀ C : {C : suzukiTitsCliques h // C ∉ S₁ ∪ S₂}, C.1.1 → Bool) =
        (2 ^ q) ^ (Fintype.card (suzukiTitsCliques h) - 2 * n) := by
    rw [Fintype.card_pi]
    simp_rw [hM]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, hS_fin]
  have h2n_le : 2 * n ≤ Fintype.card (suzukiTitsCliques h) :=
    hS_fin ▸ Fintype.card_subtype_le _
  have hΩ_eq : Fintype.card (ColoringSample h) =
      ((2 ^ q) ^ 2) ^ n * (2 ^ q) ^ (Fintype.card (suzukiTitsCliques h) - 2 * n) := by
    rw [Fintype.card_pi]
    simp_rw [hM]
    rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
    have hmul_eq : q * Fintype.card (suzukiTitsCliques h) =
        2 * q * n + q * (Fintype.card (suzukiTitsCliques h) - 2 * n) := by
      rw [show 2 * q * n = q * (2 * n) by ring, ← mul_add, Nat.add_sub_cancel' h2n_le]
    rw [hmul_eq, pow_add, show 2 * q * n = q * (2 * n) by ring, pow_mul 2 q (2 * n),
      pow_mul (2 ^ q) 2 n, pow_mul 2 q]
  have hK_eq : ∀ K : Finset Γ,
      4 ^ n * Fintype.card {ω : ColoringSample h //
        (∀ w ∈ K, goodPair w (ω (Cu w), ω (Cv w))) ∧
        (∀ w ∉ K, ¬ goodPair w (ω (Cu w), ω (Cv w)))} =
      3 ^ (n - K.card) * Fintype.card (ColoringSample h) := by
    intro K
    let P_K : ∀ w : Γ, γ w → Prop := fun w p ↦ if w ∈ K then goodPair w p else ¬ goodPair w p
    let eK : {ω : ColoringSample h //
        (∀ w ∈ K, goodPair w (ω (Cu w), ω (Cv w))) ∧
        (∀ w ∉ K, ¬ goodPair w (ω (Cu w), ω (Cv w)))} ≃
        {p : ∀ w : Γ, γ w // ∀ w ∈ (Finset.univ : Finset Γ), P_K w (p w)} ×
        (∀ C : {C : suzukiTitsCliques h // C ∉ S₁ ∪ S₂}, C.1.1 → Bool) :=
      { toFun := fun ω ↦ (⟨fun w ↦ (ω.1 (Cu w), ω.1 (Cv w)), fun w _ ↦ by
          dsimp only [P_K]
          split_ifs with hw
          · exact ω.2.1 w hw
          · exact ω.2.2 w hw⟩, fun C ↦ ω.1 C.1)
        invFun := fun q ↦ ⟨eAll.symm (q.1.1, q.2), ⟨fun w hw ↦ by
          have hp := q.1.2 w (Finset.mem_univ w)
          simp only [P_K, hw, ↓reduceIte] at hp
          have h1 := congrFun (congrArg Prod.fst (eAll.apply_symm_apply (q.1.1, q.2))) w
          change (eAll.symm (q.1.1, q.2) (Cu w), eAll.symm (q.1.1, q.2) (Cv w)) = q.1.1 w at h1
          rw [h1]
          exact hp, fun w hw ↦ by
          have hp := q.1.2 w (Finset.mem_univ w)
          simp only [P_K, hw, ↓reduceIte] at hp
          have h1 := congrFun (congrArg Prod.fst (eAll.apply_symm_apply (q.1.1, q.2))) w
          change (eAll.symm (q.1.1, q.2) (Cu w), eAll.symm (q.1.1, q.2) (Cv w)) = q.1.1 w at h1
          rw [h1]
          exact hp⟩⟩
        left_inv := fun ω ↦ Subtype.ext (eAll.left_inv ω.1)
        right_inv := fun q ↦ Prod.ext (Subtype.ext (funext fun w ↦
          congrFun (congrArg Prod.fst (eAll.apply_symm_apply (q.1.1, q.2))) w))
          (funext fun C ↦
            congrFun (congrArg Prod.snd (eAll.apply_symm_apply (q.1.1, q.2))) C) }
    have hprodK : 4 ^ n * (∏ w : Γ, Fintype.card {p : γ w // P_K w p}) =
        3 ^ (n - K.card) * ((2 ^ q) ^ 2) ^ n := by
      have hΓu : (Finset.univ : Finset Γ).card = n := by
        rw [Finset.card_univ, hΓ_fin]
      calc 4 ^ n * (∏ w : Γ, Fintype.card {p : γ w // P_K w p})
          = (∏ _w : Γ, (4 : ℕ)) * (∏ w : Γ, Fintype.card {p : γ w // P_K w p}) := by
              rw [Finset.prod_const, hΓu]
        _ = ∏ w : Γ, 4 * Fintype.card {p : γ w // P_K w p} := (Finset.prod_mul_distrib).symm
        _ = ∏ w : Γ, (if w ∈ K then 1 else 3) * (2 ^ q) ^ 2 := by
              refine Finset.prod_congr rfl fun w _ ↦ ?_
              dsimp only [P_K]
              split_ifs with hw
              · rw [one_mul]; exact hgood_pair_card w
              · exact hbad_pair_card w
        _ = (∏ w : Γ, if w ∈ K then (1 : ℕ) else 3) * (∏ _w : Γ, (2 ^ q) ^ 2) :=
              Finset.prod_mul_distrib
        _ = 3 ^ (n - K.card) * ((2 ^ q) ^ 2) ^ n := by
              congr 1
              · rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
                congr 1
                rw [Finset.filter_not]
                simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, hΓ_fin]
              · rw [Finset.prod_const, hΓu]
    have hpiK : Fintype.card {p : ∀ w : Γ, γ w // ∀ w ∈ (Finset.univ : Finset Γ), P_K w (p w)} =
        ∏ w : Γ, Fintype.card {p : γ w // P_K w p} := by
      have h := card_pi_forall_mem_mul_pow_eq (Finset.univ : Finset Γ) P_K ((2 ^ q) ^ 2)
        (fun w ↦ by rw [Fintype.card_prod, hM (Cu w), hM (Cv w), sq])
        (fun w ↦ Fintype.card {p : γ w // P_K w p}) (fun _ _ ↦ rfl)
      simp only [Finset.card_univ, hΓ_fin] at h
      exact Nat.eq_of_mul_eq_mul_right (pow_pos (pow_pos (Nat.two_pow_pos _) 2) n) h
    rw [Fintype.card_congr eK, Fintype.card_prod, hpiK, hRest_card, hΩ_eq]
    calc 4 ^ n * ((∏ w : Γ, Fintype.card {p : γ w // P_K w p}) *
            (2 ^ q) ^ (Fintype.card (suzukiTitsCliques h) - 2 * n))
        = (4 ^ n * (∏ w : Γ, Fintype.card {p : γ w // P_K w p})) *
            (2 ^ q) ^ (Fintype.card (suzukiTitsCliques h) - 2 * n) := by ring
      _ = (3 ^ (n - K.card) * ((2 ^ q) ^ 2) ^ n) *
            (2 ^ q) ^ (Fintype.card (suzukiTitsCliques h) - 2 * n) := by rw [hprodK]
      _ = _ := by ring
  have hk_eq : ∀ k : ℕ,
      4 ^ n * (Finset.univ.filter fun ω : ColoringSample h ↦
        ((Finset.univ : Finset Γ).filter fun w ↦
          goodPair w (ω (Cu w), ω (Cv w))).card = k).card =
      Nat.choose n k * 3 ^ (n - k) * Fintype.card (ColoringSample h) := by
    intro k
    let φ : ColoringSample h → Finset Γ :=
      fun ω ↦ Finset.univ.filter fun w ↦ goodPair w (ω (Cu w), ω (Cv w))
    have hbi : (Finset.univ.filter fun ω : ColoringSample h ↦ (φ ω).card = k) =
        ((Finset.univ : Finset Γ).powersetCard k).biUnion
          (fun K ↦ Finset.univ.filter fun ω : ColoringSample h ↦ φ ω = K) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun hk ↦ ⟨φ ω, hk, rfl⟩, fun ⟨K, hk, hEq⟩ ↦ hEq ▸ hk⟩
    have hdisjK : Set.PairwiseDisjoint
        (((Finset.univ : Finset Γ).powersetCard k : Finset (Finset Γ)) : Set (Finset Γ))
        (fun K ↦ Finset.univ.filter fun ω : ColoringSample h ↦ φ ω = K) := by
      intro K₁ _ K₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro ω h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    rw [hbi, Finset.card_biUnion hdisjK, Finset.mul_sum]
    have htermK : ∀ K ∈ (Finset.univ : Finset Γ).powersetCard k,
        4 ^ n * (Finset.univ.filter fun ω : ColoringSample h ↦ φ ω = K).card =
          3 ^ (n - k) * Fintype.card (ColoringSample h) := by
      intro K hK
      have hKcard : K.card = k := (Finset.mem_powersetCard.mp hK).2
      have hcard_eq : (Finset.univ.filter fun ω : ColoringSample h ↦ φ ω = K).card =
          Fintype.card {ω : ColoringSample h //
            (∀ w ∈ K, goodPair w (ω (Cu w), ω (Cv w))) ∧
            (∀ w ∉ K, ¬ goodPair w (ω (Cu w), ω (Cv w)))} := by
        rw [Fintype.card_subtype]
        congr 1
        ext ω
        simp only [φ, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨fun w hw ↦ (h w).mpr hw, fun w hw hgood ↦ hw ((h w).mp hgood)⟩,
          fun ⟨h1, h2⟩ w ↦ ⟨fun hw ↦ by_contra fun hnot ↦ h2 w hnot hw, fun hw ↦ h1 w hw⟩⟩
      rw [hcard_eq, hK_eq K, hKcard]
    rw [Finset.sum_congr rfl htermK, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, hΓ_fin, smul_eq_mul, mul_assoc]
  have hbad_sub : Finset.univ.filter (fun ω : ColoringSample h ↦
      ¬ (q ^ 2 ≤ 5 * Nat.card ((randomSubgraph h ω).commonNeighbors u v))) ⊆
      (Finset.range (q ^ 2 / 5 + 1)).biUnion fun k ↦
        Finset.univ.filter fun ω : ColoringSample h ↦
          ((Finset.univ : Finset Γ).filter fun w ↦
            goodPair w (ω (Cu w), ω (Cv w))).card = k := by
    intro ω hω
    rw [Finset.mem_filter] at hω
    have hlt : 5 * Nat.card ((randomSubgraph h ω).commonNeighbors u v) < q ^ 2 :=
      Nat.lt_of_not_ge hω.2
    have hnat_eq : Nat.card ((randomSubgraph h ω).commonNeighbors u v) =
        ((Finset.univ : Finset Γ).filter fun w ↦
          goodPair w (ω (Cu w), ω (Cv w))).card := by
      let eCN : (randomSubgraph h ω).commonNeighbors u v ≃
          {w : Γ // goodPair w (ω (Cu w), ω (Cv w))} :=
        { toFun := fun w ↦ ⟨⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨randomSubgraph_le h ω w.2.1, randomSubgraph_le h ω w.2.2⟩⟩⟩,
            (hgood_iff ω ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨randomSubgraph_le h ω w.2.1, randomSubgraph_le h ω w.2.2⟩⟩⟩).mp w.2⟩
          invFun := fun w ↦ ⟨w.1.1, (hgood_iff ω w.1).mpr w.2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      rw [Nat.card_congr eCN, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hnat_eq] at hlt
    rw [Finset.mem_biUnion]
    exact ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr (by omega))),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rw [Fintype.card_subtype]
  calc (Finset.univ.filter fun ω : ColoringSample h ↦
          ¬ (q ^ 2 ≤ 5 * Nat.card ((randomSubgraph h ω).commonNeighbors u v))).card * 4 ^ n
      ≤ ((Finset.range (q ^ 2 / 5 + 1)).biUnion fun k ↦
          Finset.univ.filter fun ω : ColoringSample h ↦
            ((Finset.univ : Finset Γ).filter fun w ↦
              goodPair w (ω (Cu w), ω (Cv w))).card = k).card * 4 ^ n :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hbad_sub)
    _ ≤ (∑ k ∈ Finset.range (q ^ 2 / 5 + 1),
          (Finset.univ.filter fun ω : ColoringSample h ↦
            ((Finset.univ : Finset Γ).filter fun w ↦
              goodPair w (ω (Cu w), ω (Cv w))).card = k).card) * 4 ^ n :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.range (q ^ 2 / 5 + 1),
          4 ^ n * (Finset.univ.filter fun ω : ColoringSample h ↦
            ((Finset.univ : Finset Γ).filter fun w ↦
              goodPair w (ω (Cu w), ω (Cv w))).card = k).card := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    _ = ∑ k ∈ Finset.range (q ^ 2 / 5 + 1),
          Nat.choose n k * 3 ^ (n - k) * Fintype.card (ColoringSample h) :=
          Finset.sum_congr rfl fun k _ ↦ by convert hk_eq k
    _ = (∑ k ∈ Finset.range (q ^ 2 / 5 + 1), Nat.choose n k * 3 ^ (n - k)) *
          Fintype.card (ColoringSample h) := (Finset.sum_mul _ _ _).symm

private lemma card_bad_indepNum (h : ℕ) (hh : 1 ≤ h) [DecidableEq (Vec4 h)] :
    let q := 2 ^ (2 * h + 1)
    4 * (Fintype.card {ω : ColoringSample h //
      ¬ ((randomSubgraph h ω).indepNum < 2 * q ^ 3)} : ℕ) ≤ Fintype.card (ColoringSample h) := by
  classical
  intro q
  let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
  let _ : Fintype (Vec4 h) := inferInstance
  have hM : ∀ C : suzukiTitsCliques h, Fintype.card (C.1 → Bool) = 2 ^ q := fun C ↦ by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_of_mem_suzukiTitsCliques h C.2]
  have hfixed_I : ∀ I : Finset (Vec4 h), I.card = 2 * q ^ 3 →
      2 ^ (suzukiTitsCliques h).card *
        Fintype.card {ω : ColoringSample h // (randomSubgraph h ω).IsIndepSet (I : Set (Vec4 h))} ≤
      Fintype.card (ColoringSample h) := by
    intro I hIcard
    let P_I : ∀ C : suzukiTitsCliques h, (C.1 → Bool) → Prop := fun C f ↦
      ∀ x ∈ C.1.attach.filter (fun u ↦ u.1 ∈ I),
      ∀ y ∈ C.1.attach.filter (fun u ↦ u.1 ∈ I), f x = f y
    let instP : ∀ C, DecidablePred (P_I C) := fun C ↦ Classical.decPred (P_I C)
    have hindep_iff : ∀ ω : ColoringSample h,
        (randomSubgraph h ω).IsIndepSet (I : Set (Vec4 h)) ↔
          ∀ C : suzukiTitsCliques h, P_I C (ω C) := by
      intro ω
      constructor
      · intro hind C x hx y hy
        rw [Finset.mem_filter] at hx hy
        by_contra hne
        have hxy : x.1 ≠ y.1 := fun heq ↦ hne (by congr 1; exact Subtype.ext heq)
        exact hind hx.2 hy.2 hxy ((randomSubgraph_adj_iff_of_mem h ω x.2 y.2).mpr hne)
      · intro hconst u hu v hv huv hadj
        rcases hadj with ⟨C, huC, hvC, hne⟩
        exact hne (hconst C
          ⟨u, huC⟩ (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu⟩)
          ⟨v, hvC⟩ (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv⟩))
    have hcard_eq : Fintype.card {ω : ColoringSample h //
        (randomSubgraph h ω).IsIndepSet (I : Set (Vec4 h))} =
        @Fintype.card {ω : ColoringSample h //
          ∀ C ∈ (Finset.univ : Finset (suzukiTitsCliques h)), P_I C (ω C)}
          (@Subtype.fintype _ _ (fun ω ↦ Fintype.decidableForallFintype) inferInstance) :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun ω ↦ by simp [hindep_iff ω])
    let fiberCard : suzukiTitsCliques h → ℕ := fun C ↦
      @Fintype.card {f : C.1 → Bool // P_I C f} (@Subtype.fintype _ _ (instP C) inferInstance)
    have hpi := @card_pi_forall_mem_mul_pow (suzukiTitsCliques h) _ _
      (fun C ↦ C.1 → Bool) _ (Finset.univ : Finset (suzukiTitsCliques h))
      P_I instP (2 ^ q) hM fiberCard (fun _ _ ↦ le_rfl)
    have hC_bound : ∀ C : suzukiTitsCliques h,
        2 ^ (C.1 ∩ I).card * fiberCard C ≤ 2 * 2 ^ q := by
      intro C
      have hcard_f : (C.1.attach.filter (fun u ↦ u.1 ∈ I)).card = (C.1 ∩ I).card := by
        have hmap : (C.1.attach.filter (fun u ↦ u.1 ∈ I)).map
            ⟨Subtype.val, Subtype.val_injective⟩ = C.1 ∩ I := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
            Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_inter]
          exact ⟨fun ⟨w, hw, hwI, hwx⟩ ↦ ⟨hwx ▸ hw, hwx ▸ hwI⟩,
            fun ⟨hxC, hxI⟩ ↦ ⟨x, hxC, hxI, rfl⟩⟩
        rw [← hmap, Finset.card_map]
      have hbound := card_boolFun_const_on
        (by rw [Fintype.card_coe]; exact card_of_mem_suzukiTitsCliques h C.2 :
          Fintype.card C.1 = q)
        (C.1.attach.filter (fun u ↦ u.1 ∈ I))
      have hcard_fiber :
          fiberCard C =
            @Fintype.card {f : C.1 → Bool //
              ∀ x ∈ C.1.attach.filter (fun u ↦ u.1 ∈ I),
              ∀ y ∈ C.1.attach.filter (fun u ↦ u.1 ∈ I), f x = f y}
              (@Subtype.fintype (C.1 → Bool) _
                (fun _ ↦ Fintype.decidableForallFintype) Pi.instFintype) :=
        @Fintype.card_congr _ _
          (@Subtype.fintype (C.1 → Bool) _ (instP C) Pi.instFintype)
          (@Subtype.fintype (C.1 → Bool) _
            (fun _ ↦ Fintype.decidableForallFintype) Pi.instFintype)
          (Equiv.refl _)
      calc 2 ^ (C.1 ∩ I).card * fiberCard C
          = 2 ^ (C.1.attach.filter (fun u ↦ u.1 ∈ I)).card *
              @Fintype.card {f : C.1 → Bool //
                ∀ x ∈ C.1.attach.filter (fun u ↦ u.1 ∈ I),
                ∀ y ∈ C.1.attach.filter (fun u ↦ u.1 ∈ I), f x = f y}
                (@Subtype.fintype (C.1 → Bool) _
                  (fun _ ↦ Fintype.decidableForallFintype) Pi.instFintype) := by
              rw [hcard_f, hcard_fiber]
        _ ≤ 2 * 2 ^ q := hbound
    have hsum_inter :
        ∑ C : suzukiTitsCliques h, (C.1 ∩ I).card = 2 * (suzukiTitsCliques h).card := by
      calc ∑ C : suzukiTitsCliques h, (C.1 ∩ I).card
          = ∑ C ∈ suzukiTitsCliques h, (I ∩ C).card := by
              rw [← Finset.sum_coe_sort (suzukiTitsCliques h)]
              refine Finset.sum_congr rfl fun C _ ↦ ?_
              rw [Finset.inter_comm]
        _ = ∑ C ∈ suzukiTitsCliques h, ∑ v ∈ I, if v ∈ C then 1 else 0 :=
              Finset.sum_congr rfl fun C _ ↦ by
                rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
        _ = ∑ v ∈ I, ∑ C ∈ suzukiTitsCliques h, if v ∈ C then 1 else 0 := Finset.sum_comm
        _ = ∑ v ∈ I, ((suzukiTitsCliques h).filter fun C ↦ v ∈ C).card :=
              Finset.sum_congr rfl fun v _ ↦ by rw [Finset.card_filter]
        _ = ∑ _v ∈ I, (q ^ 2 + 1) :=
              Finset.sum_congr rfl fun v _ ↦ by
                dsimp only [q]
                convert card_cliques_containing_vertex h v
        _ = I.card * (q ^ 2 + 1) := by simp
        _ = 2 * (q ^ 5 + q ^ 3) := by rw [hIcard]; ring
        _ = 2 * (suzukiTitsCliques h).card := by rw [card_suzukiTitsCliques h]
    have hΩ : Fintype.card (ColoringSample h) = (2 ^ q) ^ (suzukiTitsCliques h).card := by
      rw [Fintype.card_pi]
      simp_rw [hM]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have hprod_bound : 2 ^ (2 * (suzukiTitsCliques h).card) *
        Fintype.card {ω : ColoringSample h //
          (randomSubgraph h ω).IsIndepSet (I : Set (Vec4 h))} *
        (2 ^ q) ^ (suzukiTitsCliques h).card ≤
        2 ^ (suzukiTitsCliques h).card * Fintype.card (ColoringSample h) *
        (2 ^ q) ^ (suzukiTitsCliques h).card := by
      calc 2 ^ (2 * (suzukiTitsCliques h).card) *
              Fintype.card {ω : ColoringSample h //
                (randomSubgraph h ω).IsIndepSet (I : Set (Vec4 h))} *
              (2 ^ q) ^ (suzukiTitsCliques h).card
          = (∏ C : suzukiTitsCliques h, 2 ^ (C.1 ∩ I).card) *
              (@Fintype.card {ω : ColoringSample h //
                ∀ C ∈ (Finset.univ : Finset (suzukiTitsCliques h)), P_I C (ω C)}
                (@Subtype.fintype _ _ (fun ω ↦ Fintype.decidableForallFintype) inferInstance) *
                (2 ^ q) ^ (Finset.univ : Finset (suzukiTitsCliques h)).card) := by
              rw [Finset.prod_pow_eq_pow_sum, hsum_inter, hcard_eq, Finset.card_univ,
                Fintype.card_coe]
              ring
        _ ≤ (∏ C : suzukiTitsCliques h, 2 ^ (C.1 ∩ I).card) *
              ((∏ C ∈ (Finset.univ : Finset (suzukiTitsCliques h)), fiberCard C) *
                (2 ^ q) ^ Fintype.card (suzukiTitsCliques h)) :=
              Nat.mul_le_mul_left _ hpi
        _ = (∏ C : suzukiTitsCliques h, (2 ^ (C.1 ∩ I).card * fiberCard C)) *
              (2 ^ q) ^ Fintype.card (suzukiTitsCliques h) := by
              rw [← mul_assoc, ← Finset.prod_mul_distrib]
        _ ≤ (∏ _C : suzukiTitsCliques h, (2 * 2 ^ q)) *
              (2 ^ q) ^ Fintype.card (suzukiTitsCliques h) :=
              Nat.mul_le_mul_right _
                (Finset.prod_le_prod fun C _ ↦ hC_bound C)
        _ = 2 ^ (suzukiTitsCliques h).card * Fintype.card (ColoringSample h) *
              (2 ^ q) ^ (suzukiTitsCliques h).card := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, mul_pow, hΩ]
    have h1 := Nat.le_of_mul_le_mul_right hprod_bound (pow_pos (Nat.two_pow_pos _) _)
    rw [show 2 ^ (2 * (suzukiTitsCliques h).card) =
        2 ^ (suzukiTitsCliques h).card * 2 ^ (suzukiTitsCliques h).card by
      rw [← pow_add, two_mul], mul_assoc] at h1
    exact Nat.le_of_mul_le_mul_left h1 (pow_pos (by decide : 0 < 2) _)
  let bad3 : Finset (ColoringSample h) :=
    Finset.univ.filter fun ω ↦ ¬ ((randomSubgraph h ω).indepNum < 2 * q ^ 3)
  have hbad3_sub : bad3 ⊆ ((Finset.univ : Finset (Vec4 h)).powersetCard (2 * q ^ 3)).biUnion
      fun I ↦ Finset.univ.filter fun ω : ColoringSample h ↦
        (randomSubgraph h ω).IsIndepSet (I : Set (Vec4 h)) := by
    intro ω hω
    rw [Finset.mem_filter] at hω
    have hge : 2 * q ^ 3 ≤ (randomSubgraph h ω).indepNum := Nat.le_of_not_lt hω.2
    obtain ⟨S, hS⟩ := (randomSubgraph h ω).exists_isNIndepSet_indepNum
    obtain ⟨I, hIS, hIcard⟩ := Finset.exists_subset_card_eq (hS.card_eq ▸ hge)
    rw [Finset.mem_biUnion]
    exact ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIcard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hS.isIndepSet.mono hIS⟩⟩
  have hFq : Fintype.card (GaloisField 2 (2 * h + 1)) = q :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 (2 * h + 1) (by omega))
  have hVec : Fintype.card (Vec4 h) = q ^ 4 := by simp [hFq, q]
  have hpow_card :
      ((Finset.univ : Finset (Vec4 h)).powersetCard (2 * q ^ 3)).card ≤ 2 ^ (q ^ 4) := by
    calc ((Finset.univ : Finset (Vec4 h)).powersetCard (2 * q ^ 3)).card
        ≤ (Finset.univ : Finset (Finset (Vec4 h))).card := Finset.card_le_univ _
      _ = 2 ^ (q ^ 4) := by rw [Finset.card_univ, Fintype.card_finset, hVec]
  have hmul3 :
      2 ^ (q ^ 5 + q ^ 3) * bad3.card ≤ 2 ^ (q ^ 4) * Fintype.card (ColoringSample h) := by
    calc 2 ^ (q ^ 5 + q ^ 3) * bad3.card
        ≤ 2 ^ (q ^ 5 + q ^ 3) *
            (((Finset.univ : Finset (Vec4 h)).powersetCard (2 * q ^ 3)).biUnion
              fun I ↦ Finset.univ.filter fun ω : ColoringSample h ↦
                (randomSubgraph h ω).IsIndepSet (I : Set (Vec4 h))).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hbad3_sub)
      _ ≤ 2 ^ (q ^ 5 + q ^ 3) *
            ∑ I ∈ (Finset.univ : Finset (Vec4 h)).powersetCard (2 * q ^ 3),
              (Finset.univ.filter fun ω : ColoringSample h ↦
                (randomSubgraph h ω).IsIndepSet (I : Set (Vec4 h))).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ I ∈ (Finset.univ : Finset (Vec4 h)).powersetCard (2 * q ^ 3),
            2 ^ (suzukiTitsCliques h).card *
              Fintype.card {ω : ColoringSample h //
                (randomSubgraph h ω).IsIndepSet (I : Set (Vec4 h))} := by
            rw [Finset.mul_sum, card_suzukiTitsCliques h]
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            rw [Fintype.card_subtype]
      _ ≤ ∑ _I ∈ (Finset.univ : Finset (Vec4 h)).powersetCard (2 * q ^ 3),
            Fintype.card (ColoringSample h) :=
            Finset.sum_le_sum fun I hI ↦ hfixed_I I (Finset.mem_powersetCard.mp hI).2
      _ = ((Finset.univ : Finset (Vec4 h)).powersetCard (2 * q ^ 3)).card *
            Fintype.card (ColoringSample h) := by simp
      _ ≤ 2 ^ (q ^ 4) * Fintype.card (ColoringSample h) := Nat.mul_le_mul_right _ hpow_card
  have hq8 : 8 ≤ q := by
    change 2 ^ 3 ≤ 2 ^ (2 * h + 1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hexp : q ^ 4 + 2 ≤ q ^ 5 + q ^ 3 := by
    have hq5 : 8 * q ^ 4 ≤ q ^ 5 := by
      calc 8 * q ^ 4 ≤ q * q ^ 4 := Nat.mul_le_mul_right _ hq8
        _ = q ^ 5 := by ring
    have hq4 : 4096 ≤ q ^ 4 := by
      calc 4096 = 8 ^ 4 := by decide
        _ ≤ q ^ 4 := Nat.pow_le_pow_left hq8 4
    omega
  have h4_le : 4 * 2 ^ (q ^ 4) ≤ 2 ^ (q ^ 5 + q ^ 3) := by
    calc 4 * 2 ^ (q ^ 4) = 2 ^ (q ^ 4 + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ (q ^ 5 + q ^ 3) := Nat.pow_le_pow_right (by decide) hexp
  have hfin :
      4 * bad3.card * 2 ^ (q ^ 4) ≤ Fintype.card (ColoringSample h) * 2 ^ (q ^ 4) := by
    calc 4 * bad3.card * 2 ^ (q ^ 4)
        = (4 * 2 ^ (q ^ 4)) * bad3.card := by ring
      _ ≤ 2 ^ (q ^ 5 + q ^ 3) * bad3.card := Nat.mul_le_mul_right _ h4_le
      _ ≤ 2 ^ (q ^ 4) * Fintype.card (ColoringSample h) := hmul3
      _ = Fintype.card (ColoringSample h) * 2 ^ (q ^ 4) := mul_comm _ _
  rw [Fintype.card_subtype]
  exact Nat.le_of_mul_le_mul_right hfin (pow_pos (by decide : 0 < 2) _)

private lemma pow_19683_div_20000_mul :
    ((19683 : ℚ) / 20000) ^ 1000 * ((10 : ℚ) / 9) ^ 5 ≤ 1 := by
  have hbin : (Nat.choose 1000 2 : ℚ) * ((317 : ℚ) / 19683) ^ 2 ≤
      ((20000 : ℚ) / 19683) ^ 1000 := by
    have hmem : 2 ∈ Finset.range 1001 := Finset.mem_range.mpr (by decide)
    have hle := Finset.single_le_sum
      (f := fun k ↦ (Nat.choose 1000 k : ℚ) * 1 ^ (1000 - k) * ((317 : ℚ) / 19683) ^ k)
      (fun _ _ ↦ by positivity) hmem
    have hle' : (Nat.choose 1000 2 : ℚ) * ((317 : ℚ) / 19683) ^ 2 ≤
        ∑ k ∈ Finset.range 1001,
          (Nat.choose 1000 k : ℚ) * 1 ^ (1000 - k) * ((317 : ℚ) / 19683) ^ k := by
      simpa only [Nat.reduceSub, one_pow, mul_one] using hle
    have hsum : ∑ k ∈ Finset.range 1001,
        (Nat.choose 1000 k : ℚ) * 1 ^ (1000 - k) * ((317 : ℚ) / 19683) ^ k =
        ((20000 : ℚ) / 19683) ^ 1000 := by
      have hadd := add_pow ((317 : ℚ) / 19683) (1 : ℚ) 1000
      have h1 : ((317 : ℚ) / 19683 + 1) = (20000 : ℚ) / 19683 := by norm_num
      rw [h1] at hadd
      rw [show (1001 : ℕ) = 1000 + 1 by rfl, hadd]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    exact hle'.trans_eq hsum
  have hch : (Nat.choose 1000 2 : ℚ) = 499500 := by
    rw [Nat.choose_two_right]
    norm_num
  have hnum : ((10 : ℚ) / 9) ^ 5 ≤ (Nat.choose 1000 2 : ℚ) * ((317 : ℚ) / 19683) ^ 2 := by
    rw [hch]
    norm_num
  have hle2 : ((10 : ℚ) / 9) ^ 5 ≤ ((20000 : ℚ) / 19683) ^ 1000 := hnum.trans hbin
  have hinv : ((19683 : ℚ) / 20000) ^ 1000 = (((20000 : ℚ) / 19683) ^ 1000)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hinv]
  exact inv_mul_le_one_of_le₀ hle2 (by positivity)

private lemma nat_mul_le_of_pow_le {a b k : ℕ} (hk : 0 < k)
    (h : (a : ℚ) ^ k ≤ (b : ℚ) ^ k) : a ≤ b := by
  by_contra! hlt
  have hltQ : (b : ℚ) < (a : ℚ) := Nat.cast_lt.mpr hlt
  exact absurd (pow_lt_pow_left₀ hltQ (Nat.cast_nonneg b) hk.ne') (not_lt.mpr h)

/-- **Existence of pseudorandom triangle-free subgraphs of `ST_q` (`lem:random`).**
For all sufficiently large `h`, setting `q = 2 ^ (2 * h + 1)`, there exists a triangle-free
spanning subgraph `H₀ ≤ suzukiTitsGraph h` such that:
- on every `C ∈ suzukiTitsCliques h`, `H₀ ∩ C` is complete bipartite with both parts of size at
  least `q / 3` (`q ≤ 3 * A.card` and `q ≤ 3 * B.card`);
- any two vertices `u, v` not contained in a common clique of `suzukiTitsCliques h` have at least
  `q ^ 2 / 5` common neighbors in `H₀` (`q ^ 2 ≤ 5 * Nat.card (H₀.commonNeighbors u v)`);
- `H₀.indepNum < 2 * q ^ 3`. -/
theorem exists_triangleFree_subgraph_suzukiTitsGraph :
    ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h →
      ∃ H₀ : SimpleGraph (Fin 4 → GaloisField 2 (2 * h + 1)),
        H₀ ≤ suzukiTitsGraph h ∧
        H₀.CliqueFree 3 ∧
        (∀ C ∈ suzukiTitsCliques h,
          ∃ A B : Finset (Fin 4 → GaloisField 2 (2 * h + 1)),
            Disjoint A B ∧ (∀ x, x ∈ C ↔ x ∈ A ∨ x ∈ B) ∧
            2 ^ (2 * h + 1) ≤ 3 * A.card ∧ 2 ^ (2 * h + 1) ≤ 3 * B.card ∧
            ∀ u ∈ C, ∀ v ∈ C, H₀.Adj u v ↔ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ∧
        (∀ u v : Fin 4 → GaloisField 2 (2 * h + 1),
          (∀ C ∈ suzukiTitsCliques h, ¬ (u ∈ C ∧ v ∈ C)) →
          (2 ^ (2 * h + 1)) ^ 2 ≤ 5 * Nat.card (H₀.commonNeighbors u v)) ∧
        H₀.indepNum < 2 * (2 ^ (2 * h + 1)) ^ 3 := by
  classical
  obtain ⟨q₁, hq₁⟩ := exists_nat_pow_mul_lt 15 (a := 27) (b := 32) (by decide) (by decide)
    (by norm_num : (0 : ℚ) < 1 / 4096)
  obtain ⟨q₂, hq₂⟩ := exists_nat_pow_mul_lt 40 (a := 19683) (b := 20000) (by decide) (by decide)
    (by norm_num : (0 : ℚ) < 1 / 1024)
  refine ⟨max q₁ (max q₂ 1001), fun h hh ↦ ?_⟩
  let q := 2 ^ (2 * h + 1)
  let _ : Fintype (GaloisField 2 (2 * h + 1)) := Fintype.ofFinite _
  let _ : DecidableEq (Vec4 h) := Classical.decEq _
  let _ : Fintype (Vec4 h) := inferInstance
  have hq_ge : h ≤ q := Nat.le_of_lt (lt_of_le_of_lt (by omega : h ≤ 2 * h + 1) Nat.lt_two_pow_self)
  have h1 : 1 ≤ h := by omega
  have hqq₁ : q₁ ≤ q := (le_max_left _ _).trans (hh.trans hq_ge)
  have hqq₂ : q₂ ≤ q := ((le_max_left _ _).trans (le_max_right _ _)).trans (hh.trans hq_ge)
  have hq1001 : 1001 ≤ q := ((le_max_right _ _).trans (le_max_right _ _)).trans (hh.trans hq_ge)
  have hM : ∀ C : suzukiTitsCliques h, Fintype.card (C.1 → Bool) = 2 ^ q := fun C ↦ by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_of_mem_suzukiTitsCliques h C.2]
  have hΩ_pos : 0 < Fintype.card (ColoringSample h) := by
    rw [Fintype.card_pi]
    simp_rw [hM]
    positivity
  let bad1 : Finset (ColoringSample h) :=
    Finset.univ.filter fun ω ↦ ¬ (∀ C : suzukiTitsCliques h,
      q ≤ 3 * (Finset.univ.filter fun u : C.1 ↦ ω C u = true).card ∧
      q ≤ 3 * (Finset.univ.filter fun u : C.1 ↦ ω C u = false).card)
  have hbad1_le : 4 * bad1.card ≤ Fintype.card (ColoringSample h) := by
    have hsub : bad1 ⊆ (Finset.univ : Finset (suzukiTitsCliques h)).biUnion fun C ↦
        Finset.univ.filter fun ω : ColoringSample h ↦
          ¬ (q ≤ 3 * (Finset.univ.filter fun u : C.1 ↦ ω C u = true).card ∧
             q ≤ 3 * (Finset.univ.filter fun u : C.1 ↦ ω C u = false).card) := by
      intro ω hω
      rw [Finset.mem_filter] at hω
      obtain ⟨C, hC⟩ := not_forall.mp hω.2
      exact Finset.mem_biUnion.mpr
        ⟨C, Finset.mem_univ C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩⟩
    let sumQ : ℚ := ∑ k ∈ Finset.range (q / 3 + 1), (Nat.choose q k : ℚ)
    let U₁ : ℚ := 2 * sumQ * (Fintype.card (ColoringSample h) : ℚ) / (2 : ℚ) ^ q
    have hU₁_nonneg : 0 ≤ U₁ := by positivity
    have hbad1Q : (bad1.card : ℚ) ≤ ((suzukiTitsCliques h).card : ℚ) * U₁ := by
      calc (bad1.card : ℚ)
          ≤ ((Finset.univ : Finset (suzukiTitsCliques h)).biUnion fun C ↦
              Finset.univ.filter fun ω : ColoringSample h ↦
                ¬ (q ≤ 3 * (Finset.univ.filter fun u : C.1 ↦ ω C u = true).card ∧
                   q ≤ 3 * (Finset.univ.filter fun u : C.1 ↦ ω C u = false).card)).card :=
              Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ ∑ C : suzukiTitsCliques h,
              ((Finset.univ.filter fun ω : ColoringSample h ↦
                ¬ (q ≤ 3 * (Finset.univ.filter fun u : C.1 ↦ ω C u = true).card ∧
                   q ≤ 3 * (Finset.univ.filter fun u : C.1 ↦ ω C u = false).card)).card : ℚ) := by
              exact_mod_cast (Finset.card_biUnion_le : _ ≤ ∑ _C : suzukiTitsCliques h, _)
        _ ≤ ∑ _C : suzukiTitsCliques h, U₁ := by
              refine Finset.sum_le_sum fun C _ ↦ ?_
              rw [← Fintype.card_subtype]
              exact card_bad_bipartite_clique_rat h C
        _ = ((suzukiTitsCliques h).card : ℚ) * U₁ := by simp
    have hcher : sumQ ^ 3 ≤ ((27 : ℚ) / 4) ^ q := by
      have hle := sum_choose_le_chernoff q (q / 3) (p := 1) (r := 1) (lam := 1 / 2)
        zero_le_one zero_le_one (by norm_num) (by norm_num)
      simp only [one_pow, mul_one, one_div, inv_inv] at hle
      rw [show (2⁻¹ + 1 : ℚ) = 3 / 2 by norm_num] at hle
      have hpow3 : sumQ ^ 3 ≤ (2 ^ (q / 3) * (3 / 2 : ℚ) ^ q) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hle 3
      have h3div : 3 * (q / 3) ≤ q := Nat.mul_div_le q 3
      calc sumQ ^ 3
          ≤ (2 ^ (q / 3) * (3 / 2 : ℚ) ^ q) ^ 3 := hpow3
        _ = (2 : ℚ) ^ (3 * (q / 3)) * ((27 : ℚ) / 8) ^ q := by
            rw [mul_pow, ← pow_mul, mul_comm (q / 3) 3, ← pow_mul, mul_comm q 3,
              pow_mul ((3 / 2 : ℚ)) 3 q, show ((3 / 2 : ℚ) ^ 3) = 27 / 8 by norm_num]
        _ ≤ (2 : ℚ) ^ q * ((27 : ℚ) / 8) ^ q := by gcongr; norm_num
        _ = ((27 : ℚ) / 4) ^ q := by
            rw [← mul_pow]
            norm_num
    have hCcardQ : ((suzukiTitsCliques h).card : ℚ) ≤ 2 * (q : ℚ) ^ 5 := by
      rw [card_suzukiTitsCliques h]
      have hq35 : (q : ℚ) ^ 3 ≤ (q : ℚ) ^ 5 := by
        gcongr
        · exact_mod_cast (by omega : 1 ≤ q)
        · norm_num
      have hcast : ((q ^ 5 + q ^ 3 : ℕ) : ℚ) = (q : ℚ) ^ 5 + (q : ℚ) ^ 3 := by push_cast; ring
      rw [hcast]
      linarith
    have hcube : ((4 * bad1.card : ℕ) : ℚ) ^ 3 ≤ (Fintype.card (ColoringSample h) : ℚ) ^ 3 := by
      calc ((4 * bad1.card : ℕ) : ℚ) ^ 3
          = 64 * (bad1.card : ℚ) ^ 3 := by push_cast; ring
        _ ≤ 64 * (((suzukiTitsCliques h).card : ℚ) * U₁) ^ 3 := by gcongr
        _ = 512 * ((suzukiTitsCliques h).card : ℚ) ^ 3 * sumQ ^ 3 / (8 : ℚ) ^ q *
              (Fintype.card (ColoringSample h) : ℚ) ^ 3 := by
            dsimp only [U₁]
            have h2q : ((2 : ℚ) ^ q) ^ 3 = (8 : ℚ) ^ q := by
              rw [← pow_mul, mul_comm q 3, pow_mul]
              norm_num
            rw [mul_pow, div_pow, h2q]
            ring
        _ ≤ 512 * (2 * (q : ℚ) ^ 5) ^ 3 * ((27 : ℚ) / 4) ^ q / (8 : ℚ) ^ q *
              (Fintype.card (ColoringSample h) : ℚ) ^ 3 := by gcongr
        _ = 4096 * ((q : ℚ) ^ 15 * ((27 : ℚ) / 32) ^ q) *
              (Fintype.card (ColoringSample h) : ℚ) ^ 3 := by
            have hdiv : ((27 : ℚ) / 4) ^ q / (8 : ℚ) ^ q = ((27 : ℚ) / 32) ^ q := by
              rw [← div_pow]
              norm_num
            calc 512 * (2 * (q : ℚ) ^ 5) ^ 3 * ((27 : ℚ) / 4) ^ q / (8 : ℚ) ^ q *
                  (Fintype.card (ColoringSample h) : ℚ) ^ 3
                = 4096 * (q : ℚ) ^ 15 * (((27 : ℚ) / 4) ^ q / (8 : ℚ) ^ q) *
                    (Fintype.card (ColoringSample h) : ℚ) ^ 3 := by ring
              _ = _ := by rw [hdiv]; ring
        _ ≤ 4096 * (1 / 4096 : ℚ) * (Fintype.card (ColoringSample h) : ℚ) ^ 3 := by
            gcongr
            exact (hq₁ q hqq₁).le
        _ = (Fintype.card (ColoringSample h) : ℚ) ^ 3 := by norm_num
    exact nat_mul_le_of_pow_le (by decide) hcube
  let pairs : Finset (Vec4 h × Vec4 h) :=
    Finset.univ.filter fun p ↦ ∀ C ∈ suzukiTitsCliques h, ¬ (p.1 ∈ C ∧ p.2 ∈ C)
  let bad2 : Finset (ColoringSample h) :=
    Finset.univ.filter fun ω ↦ ¬ (∀ p ∈ pairs,
      q ^ 2 ≤ 5 * Nat.card ((randomSubgraph h ω).commonNeighbors p.1 p.2))
  have hbad2_le : 4 * bad2.card ≤ Fintype.card (ColoringSample h) := by
    have hsub : bad2 ⊆ pairs.biUnion fun p ↦
        Finset.univ.filter fun ω : ColoringSample h ↦
          ¬ (q ^ 2 ≤ 5 * Nat.card ((randomSubgraph h ω).commonNeighbors p.1 p.2)) := by
      intro ω hω
      rw [Finset.mem_filter] at hω
      push Not at hω
      obtain ⟨p, hp, hlt⟩ := hω.2
      exact Finset.mem_biUnion.mpr
        ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le_of_gt hlt⟩⟩
    let n := q * (q - 1)
    let U₂ : ℚ := (5 / 3 : ℚ) ^ (q ^ 2 / 5) * (9 / 10 : ℚ) ^ n *
      (Fintype.card (ColoringSample h) : ℚ)
    have hU₂_nonneg : 0 ≤ U₂ := by dsimp only [U₂]; positivity
    have hpair_bound : ∀ p ∈ pairs,
        ((Finset.univ.filter fun ω : ColoringSample h ↦
          ¬ (q ^ 2 ≤ 5 * Nat.card ((randomSubgraph h ω).commonNeighbors p.1 p.2))).card : ℚ) ≤
          U₂ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hnat := card_bad_commonNeighbors_pair h hp.2
      have hrat : ((Finset.univ.filter fun ω : ColoringSample h ↦
            ¬ (q ^ 2 ≤ 5 * Nat.card ((randomSubgraph h ω).commonNeighbors p.1 p.2))).card : ℚ) *
          (4 : ℚ) ^ n ≤
          (∑ k ∈ Finset.range (q ^ 2 / 5 + 1), (Nat.choose n k : ℚ) * 1 ^ k * 3 ^ (n - k)) *
            (Fintype.card (ColoringSample h) : ℚ) := by
        simpa [Fintype.card_subtype] using (by exact_mod_cast hnat :
          ((Fintype.card {ω : ColoringSample h //
            ¬ (q ^ 2 ≤ 5 * Nat.card ((randomSubgraph h ω).commonNeighbors p.1 p.2))} : ℕ) : ℚ) *
            (4 : ℚ) ^ n ≤
            (∑ k ∈ Finset.range (q ^ 2 / 5 + 1), (Nat.choose n k : ℚ) * 3 ^ (n - k)) *
              (Fintype.card (ColoringSample h) : ℚ))
      have hcher := sum_choose_le_chernoff n (q ^ 2 / 5) (p := 1) (r := 3) (lam := 3 / 5)
        zero_le_one zero_le_three (by norm_num) (by norm_num)
      have hcher' : ∑ k ∈ Finset.range (q ^ 2 / 5 + 1),
          (Nat.choose n k : ℚ) * 1 ^ k * 3 ^ (n - k) ≤
          (5 / 3 : ℚ) ^ (q ^ 2 / 5) * (18 / 5 : ℚ) ^ n := by
        rwa [show ((3 / 5 : ℚ)⁻¹) = 5 / 3 by norm_num,
          show (3 / 5 : ℚ) * 1 + 3 = 18 / 5 by norm_num] at hcher
      have h4n : (0 : ℚ) < (4 : ℚ) ^ n := by positivity
      rw [← le_div_iff₀ h4n] at hrat
      calc _ ≤ ((5 / 3 : ℚ) ^ (q ^ 2 / 5) * (18 / 5 : ℚ) ^ n *
              (Fintype.card (ColoringSample h) : ℚ)) / (4 : ℚ) ^ n :=
            hrat.trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcher' (Nat.cast_nonneg _)) h4n.le)
        _ = U₂ := by
            dsimp only [U₂]
            calc (5 / 3 : ℚ) ^ (q ^ 2 / 5) * (18 / 5 : ℚ) ^ n *
                  (Fintype.card (ColoringSample h) : ℚ) / (4 : ℚ) ^ n
                = (5 / 3 : ℚ) ^ (q ^ 2 / 5) * ((18 / 5 : ℚ) ^ n / (4 : ℚ) ^ n) *
                    (Fintype.card (ColoringSample h) : ℚ) := by ring
              _ = _ := by
                  rw [← div_pow, show ((18 / 5 : ℚ) / 4) = 9 / 10 by norm_num]
    have hFq : Fintype.card (GaloisField 2 (2 * h + 1)) = q :=
      Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 (2 * h + 1) (by omega))
    have hpairs_card : (pairs.card : ℚ) ≤ (q : ℚ) ^ 8 := by
      have hle : pairs.card ≤ Fintype.card (Vec4 h × Vec4 h) := by
        simpa [Fintype.card_coe] using Finset.card_le_univ pairs
      have hprod : Fintype.card (Vec4 h × Vec4 h) = q ^ 8 := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hFq]
        ring
      exact_mod_cast hle.trans_eq hprod
    have hbad2Q : (bad2.card : ℚ) ≤ (q : ℚ) ^ 8 * U₂ := by
      calc (bad2.card : ℚ)
          ≤ (pairs.biUnion fun p ↦ Finset.univ.filter fun ω : ColoringSample h ↦
              ¬ (q ^ 2 ≤ 5 * Nat.card ((randomSubgraph h ω).commonNeighbors p.1 p.2))).card :=
              Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ ∑ p ∈ pairs, ((Finset.univ.filter fun ω : ColoringSample h ↦
              ¬ (q ^ 2 ≤
                5 * Nat.card ((randomSubgraph h ω).commonNeighbors p.1 p.2))).card : ℚ) := by
              exact_mod_cast (Finset.card_biUnion_le : _ ≤ ∑ _p ∈ pairs, _)
        _ ≤ ∑ _p ∈ pairs, U₂ := Finset.sum_le_sum hpair_bound
        _ = (pairs.card : ℚ) * U₂ := by simp
        _ ≤ (q : ℚ) ^ 8 * U₂ := mul_le_mul_of_nonneg_right hpairs_card hU₂_nonneg
    have h5div : 5 * (q ^ 2 / 5) ≤ q ^ 2 := Nat.mul_div_le (q ^ 2) 5
    have hnq : n + q = q ^ 2 := by
      dsimp only [n]
      have h1q : 1 ≤ q := by omega
      zify [h1q]
      ring
    have h910 : ((9 / 10 : ℚ) ^ 5) ^ n =
        ((9 / 10 : ℚ) ^ 5) ^ (q ^ 2) * ((10 / 9 : ℚ) ^ 5) ^ q := by
      rw [← hnq, pow_add]
      have hcancel : ((9 / 10 : ℚ) ^ 5) ^ q * ((10 / 9 : ℚ) ^ 5) ^ q = 1 := by
        rw [← mul_pow]
        norm_num
      calc ((9 / 10 : ℚ) ^ 5) ^ n
          = ((9 / 10 : ℚ) ^ 5) ^ n * (((9 / 10 : ℚ) ^ 5) ^ q * ((10 / 9 : ℚ) ^ 5) ^ q) := by
              rw [hcancel, mul_one]
        _ = ((9 / 10 : ℚ) ^ 5) ^ n * ((9 / 10 : ℚ) ^ 5) ^ q * ((10 / 9 : ℚ) ^ 5) ^ q := by ring
    have hbase : (5 / 3 : ℚ) ^ (q ^ 2) * ((9 / 10 : ℚ) ^ 5) ^ (q ^ 2) =
        ((19683 : ℚ) / 20000) ^ (q ^ 2) := by
      rw [← mul_pow]
      norm_num
    have hq2_split : q ^ 2 = q * 1000 + q * (q - 1000) := by
      have h1000 : 1000 ≤ q := by omega
      zify [h1000]
      ring
    have hq_sub : q ≤ q * (q - 1000) := Nat.le_mul_of_pos_right q (by omega)
    have hgeom : ((19683 : ℚ) / 20000) ^ (q ^ 2) * ((10 / 9 : ℚ) ^ 5) ^ q ≤
        ((19683 : ℚ) / 20000) ^ q := by
      have hswap : (((19683 : ℚ) / 20000) ^ q) ^ 1000 = (((19683 : ℚ) / 20000) ^ 1000) ^ q := by
        rw [← pow_mul, mul_comm q 1000, pow_mul]
      calc ((19683 : ℚ) / 20000) ^ (q ^ 2) * ((10 / 9 : ℚ) ^ 5) ^ q
          = (((19683 : ℚ) / 20000) ^ 1000 * ((10 / 9 : ℚ) ^ 5)) ^ q *
              ((19683 : ℚ) / 20000) ^ (q * (q - 1000)) := by
              rw [hq2_split, pow_add, pow_mul, hswap, mul_pow, mul_right_comm]
        _ ≤ 1 ^ q * ((19683 : ℚ) / 20000) ^ q := by
              refine mul_le_mul (pow_le_pow_left₀ (by positivity) pow_19683_div_20000_mul q)
                (pow_le_pow_of_le_one (by positivity) (by norm_num) hq_sub) (by positivity)
                (by positivity)
        _ = ((19683 : ℚ) / 20000) ^ q := by rw [one_pow, one_mul]
    have hpow5 : ((4 * bad2.card : ℕ) : ℚ) ^ 5 ≤ (Fintype.card (ColoringSample h) : ℚ) ^ 5 := by
      calc ((4 * bad2.card : ℕ) : ℚ) ^ 5
          = 1024 * (bad2.card : ℚ) ^ 5 := by push_cast; ring
        _ ≤ 1024 * ((q : ℚ) ^ 8 * U₂) ^ 5 := by gcongr
        _ = 1024 * (q : ℚ) ^ 40 *
              ((5 / 3 : ℚ) ^ (5 * (q ^ 2 / 5)) * ((9 / 10 : ℚ) ^ 5) ^ n) *
              (Fintype.card (ColoringSample h) : ℚ) ^ 5 := by
            dsimp only [U₂]
            simp only [mul_pow, ← pow_mul]
            ring
        _ ≤ 1024 * (q : ℚ) ^ 40 *
              ((5 / 3 : ℚ) ^ (q ^ 2) * ((9 / 10 : ℚ) ^ 5) ^ n) *
              (Fintype.card (ColoringSample h) : ℚ) ^ 5 := by
            gcongr
            norm_num
        _ = 1024 * (q : ℚ) ^ 40 *
              (((19683 : ℚ) / 20000) ^ (q ^ 2) * ((10 / 9 : ℚ) ^ 5) ^ q) *
              (Fintype.card (ColoringSample h) : ℚ) ^ 5 := by
            rw [h910, ← mul_assoc ((5 / 3 : ℚ) ^ (q ^ 2)), hbase]
        _ ≤ 1024 * ((q : ℚ) ^ 40 * ((19683 : ℚ) / 20000) ^ q) *
              (Fintype.card (ColoringSample h) : ℚ) ^ 5 := by
            rw [mul_assoc (1024 : ℚ)]
            gcongr
        _ ≤ 1024 * (1 / 1024 : ℚ) * (Fintype.card (ColoringSample h) : ℚ) ^ 5 := by
            gcongr
            exact (hq₂ q hqq₂).le
        _ = (Fintype.card (ColoringSample h) : ℚ) ^ 5 := by norm_num
    exact nat_mul_le_of_pow_le (by decide) hpow5
  let bad3 : Finset (ColoringSample h) :=
    Finset.univ.filter fun ω ↦ ¬ ((randomSubgraph h ω).indepNum < 2 * q ^ 3)
  have hbad3_le : 4 * bad3.card ≤ Fintype.card (ColoringSample h) := by
    simpa [bad3, Fintype.card_subtype] using card_bad_indepNum h h1
  have hunion_lt :
      (bad1 ∪ bad2 ∪ bad3).card < (Finset.univ : Finset (ColoringSample h)).card := by
    have h123 : (bad1 ∪ bad2 ∪ bad3).card ≤ bad1.card + bad2.card + bad3.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    rw [Finset.card_univ]
    have := hΩ_pos
    omega
  have hsdiff_nonempty :
      (Finset.univ \ (bad1 ∪ bad2 ∪ bad3) : Finset (ColoringSample h)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (ColoringSample h)) ⊆ bad1 ∪ bad2 ∪ bad3 :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hunion_lt)
  obtain ⟨ω, hω⟩ := hsdiff_nonempty
  rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union, not_or, not_or] at hω
  have hnot1 : ω ∉ bad1 := hω.2.1.1
  have hnot2 : ω ∉ bad2 := hω.2.1.2
  have hnot3 : ω ∉ bad3 := hω.2.2
  simp only [bad1, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot1
  simp only [bad2, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot2
  simp only [bad3, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot3
  refine ⟨randomSubgraph h ω, randomSubgraph_le h ω, randomSubgraph_cliqueFree_three h ω,
    fun C hC ↦ ?_, fun u v huv ↦ ?_, hnot3⟩
  · obtain ⟨A, B, hdisj, hunion, hA, hB, hadj⟩ := randomSubgraph_bipartite_on_clique h ω hC
    obtain ⟨hA_ge, hB_ge⟩ := hnot1 ⟨C, hC⟩
    exact ⟨A, B, hdisj, fun x ↦ by rw [← hunion, Finset.mem_union],
      hA ▸ hA_ge, hB ▸ hB_ge, hadj⟩
  · exact hnot2 (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)

/-- Non-vacuity check at `h = 1`: the monochromatic `true`-coloring sample on `ST_8` produces a
triangle-free spanning subgraph of `suzukiTitsGraph 1`, and
`exists_triangleFree_subgraph_suzukiTitsGraph` provides a valid pseudorandom threshold `h₀`. -/
theorem nonvacuity_randomSubgraph_h1 :
    let ω₀ : ColoringSample 1 := fun _ _ ↦ true
    randomSubgraph 1 ω₀ ≤ suzukiTitsGraph 1 ∧
      (randomSubgraph 1 ω₀).CliqueFree 3 ∧
      ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h →
        ∃ H₀ : SimpleGraph (Fin 4 → GaloisField 2 (2 * h + 1)),
          H₀ ≤ suzukiTitsGraph h ∧ H₀.CliqueFree 3 ∧ H₀.indepNum < 2 * (2 ^ (2 * h + 1)) ^ 3 := by
  intro ω₀
  obtain ⟨h₀, hh₀⟩ := exists_triangleFree_subgraph_suzukiTitsGraph
  refine ⟨randomSubgraph_le 1 ω₀, randomSubgraph_cliqueFree_three 1 ω₀, h₀, fun h hh ↦ ?_⟩
  obtain ⟨H₀, hle, hcf, _, _, hind⟩ := hh₀ h hh
  exact ⟨H₀, hle, hcf, hind⟩

end

end Papers.arxiv_2609_35361
