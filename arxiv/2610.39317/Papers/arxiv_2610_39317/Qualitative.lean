module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yue, "Linear hereditary
   quasirandomness", arXiv:2610.39317, https://arxiv.org/abs/2610.39317. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39317.Defs

import PaperLib.Combinatorics.Ramsey.DiagonalBounds
import PaperLib.Combinatorics.Regularity.PartiteCounting
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import TauCeti.Combinatorics.SimpleGraph.Regularity.Uniform

/-!
# Qualitative Hereditary Quasirandomness

Simonovits–Sós qualitative hereditary quasirandomness in cut-discrepancy form (`lem:qualitative`
in Section 4) for Jun Yue's *"Linear hereditary quasirandomness"* (`arXiv:2610.39317`), proved
under standard Lean axioms via Szemerédi's regularity lemma, the dense multipartite counting lemma,
double counting, and multicolor clique Ramsey numbers.

## Main declarations

* `Papers.«arxiv-2610.39317».lemma_qualitative`: Qualitative hereditary quasirandomness
  (`\mathrm{disc}_p(G) \le \varepsilon` from `\mathcal{P}^*_{H,p}(\delta_0)` under either
  counting mode).

## Source correspondence

Lemma `lem:qualitative` in Section 4 of
`linear_quasirandomness_clean.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_39317

open Finset

/-! ### 1. Symmetric Internal-to-Cut Discrepancy Reduction -/

private lemma edgePairCount_eq_sum_boole {V : Type*} [Finite V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    (edgePairCount G A B : ℝ) = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then (1 : ℝ) else 0 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hcard : Nat.card {q : V × V // q.1 ∈ A ∧ q.2 ∈ B ∧ G.Adj q.1 q.2} =
      #((A ×ˢ B).filter fun q : V × V ↦ G.Adj q.1 q.2) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype ((A ×ˢ B).filter fun q : V × V ↦ G.Adj q.1 q.2) fun q ↦ by
      simp [mem_filter, mem_product, and_assoc]
  rw [edgePairCount_def, hcard, card_filter, Nat.cast_sum, sum_product]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by split_ifs <;> simp

private lemma rect_sub_eq_half_internal {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (p : ℝ) (A B : Finset V) :
    (edgePairCount G A B : ℝ) - p * (#A : ℝ) * (#B : ℝ) =
      (1 / 2 : ℝ) *
        (((edgePairCount G (A ∪ B) (A ∪ B) : ℝ) - p * (#(A ∪ B) : ℝ) ^ 2) +
          ((edgePairCount G (A ∩ B) (A ∩ B) : ℝ) - p * (#(A ∩ B) : ℝ) ^ 2) -
          ((edgePairCount G (A \ B) (A \ B) : ℝ) - p * (#(A \ B) : ℝ) ^ 2) -
          ((edgePairCount G (B \ A) (B \ A) : ℝ) - p * (#(B \ A) : ℝ) ^ 2)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let f : V × V → ℝ := fun q ↦ (if G.Adj q.1 q.2 then (1 : ℝ) else 0) - p
  let U₂ : Finset (V × V) := (univ : Finset V) ×ˢ (univ : Finset V)
  have hexp : ∀ S T : Finset V, (edgePairCount G S T : ℝ) - p * (#S : ℝ) * (#T : ℝ) =
      ∑ q ∈ U₂, if q.1 ∈ S ∧ q.2 ∈ T then f q else 0 := fun S T ↦ by
    rw [edgePairCount_eq_sum_boole]
    have h1 : (∑ x ∈ S, ∑ y ∈ T, f (x, y)) =
        (∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then (1 : ℝ) else 0) - p * (#S : ℝ) * (#T : ℝ) := by
      simp only [f, sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
    have hsub : S ×ˢ T = U₂.filter fun q ↦ q.1 ∈ S ∧ q.2 ∈ T := by ext q; simp [U₂, mem_product]
    rw [← h1, ← sum_product', hsub, sum_filter]
  have hsq : ∀ S : Finset V, (edgePairCount G S S : ℝ) - p * (#S : ℝ) ^ 2 =
      (edgePairCount G S S : ℝ) - p * (#S : ℝ) * (#S : ℝ) := fun _ ↦ by ring
  simp_rw [hsq, hexp]
  have hrhs : (1 / 2 : ℝ) * ((∑ q ∈ U₂, if q.1 ∈ A ∪ B ∧ q.2 ∈ A ∪ B then f q else 0) +
      (∑ q ∈ U₂, if q.1 ∈ A ∩ B ∧ q.2 ∈ A ∩ B then f q else 0) -
      (∑ q ∈ U₂, if q.1 ∈ A \ B ∧ q.2 ∈ A \ B then f q else 0) -
      (∑ q ∈ U₂, if q.1 ∈ B \ A ∧ q.2 ∈ B \ A then f q else 0)) =
      ∑ q ∈ U₂, (1 / 2 : ℝ) * ((if q.1 ∈ A ∪ B ∧ q.2 ∈ A ∪ B then f q else 0) +
        (if q.1 ∈ A ∩ B ∧ q.2 ∈ A ∩ B then f q else 0) -
        (if q.1 ∈ A \ B ∧ q.2 ∈ A \ B then f q else 0) -
        (if q.1 ∈ B \ A ∧ q.2 ∈ B \ A then f q else 0)) := by
    simp only [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  have hsymm : (∑ q ∈ U₂, if q.2 ∈ A ∧ q.1 ∈ B then f q else 0) =
      ∑ q ∈ U₂, if q.1 ∈ A ∧ q.2 ∈ B then f q else 0 := by
    simp only [U₂, f, sum_product]; rw [sum_comm]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by simp [G.adj_comm]
  have hswap : (∑ q ∈ U₂, if q.1 ∈ A ∧ q.2 ∈ B then f q else 0) =
      ∑ q ∈ U₂, (1 / 2 : ℝ) * ((if q.1 ∈ A ∧ q.2 ∈ B then f q else 0) +
        (if q.2 ∈ A ∧ q.1 ∈ B then f q else 0)) := by
    rw [← mul_sum, sum_add_distrib, hsymm]; ring
  rw [hrhs, hswap]
  refine sum_congr rfl fun q _ ↦ ?_
  by_cases hxA : q.1 ∈ A <;> by_cases hxB : q.1 ∈ B <;>
    by_cases hyA : q.2 ∈ A <;> by_cases hyB : q.2 ∈ B <;> simp [hxA, hxB, hyA, hyB]

private lemma edgeDiscrepancy_le_of_internal {V : Type*} [Fintype V]
    (G : SimpleGraph V) {p ε : ℝ} (hε : 0 ≤ ε)
    (hint : ∀ S : Finset V,
      |(edgePairCount G S S : ℝ) - p * (#S : ℝ) ^ 2| ≤ (ε / 2) * (Fintype.card V : ℝ) ^ 2) :
    edgeDiscrepancy G p ≤ ε := by
  classical
  rw [edgeDiscrepancy_def]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn0 | hn_pos
  · simp [card_univ, hn0, hε]
  · have hn_rpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn_pos
    have hzpow : ((univ : Finset V).card : ℝ) ^ (-2 : ℤ) = ((Fintype.card V : ℝ) ^ 2)⁻¹ := by
      simp [zpow_neg]
    rw [hzpow]
    have hrect : ∀ A B : Finset V,
        |(edgePairCount G A B : ℝ) - p * (#A : ℝ) * (#B : ℝ)| ≤
          ε * (Fintype.card V : ℝ) ^ 2 := by
      intro A B
      rw [rect_sub_eq_half_internal G p A B, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      set q : Finset V → ℝ := fun S ↦ (edgePairCount G S S : ℝ) - p * (#S : ℝ) ^ 2
      have htri : |q (A ∪ B) + q (A ∩ B) - q (A \ B) - q (B \ A)| ≤
          |q (A ∪ B)| + |q (A ∩ B)| + |q (A \ B)| + |q (B \ A)| := by
        calc |q (A ∪ B) + q (A ∩ B) - q (A \ B) - q (B \ A)|
            ≤ |q (A ∪ B) + q (A ∩ B) - q (A \ B)| + |q (B \ A)| := abs_sub _ _
          _ ≤ |q (A ∪ B) + q (A ∩ B)| + |q (A \ B)| + |q (B \ A)| := by
              linarith [abs_sub (q (A ∪ B) + q (A ∩ B)) (q (A \ B))]
          _ ≤ |q (A ∪ B)| + |q (A ∩ B)| + |q (A \ B)| + |q (B \ A)| := by
              linarith [abs_add_le (q (A ∪ B)) (q (A ∩ B))]
      linarith [hint (A ∪ B), hint (A ∩ B), hint (A \ B), hint (B \ A)]
    have hsup : (⨆ (A : Finset V) (B : Finset V),
        |(edgePairCount G A B : ℝ) - p * (#A : ℝ) * (#B : ℝ)|) ≤
        ε * (Fintype.card V : ℝ) ^ 2 :=
      ciSup_le fun A ↦ ciSup_le fun B ↦ hrect A B
    calc ((Fintype.card V : ℝ) ^ 2)⁻¹ *
          ⨆ (A : Finset V) (B : Finset V),
            |(edgePairCount G A B : ℝ) - p * (#A : ℝ) * (#B : ℝ)|
        ≤ ((Fintype.card V : ℝ) ^ 2)⁻¹ * (ε * (Fintype.card V : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsup (by positivity)
      _ = ε := by field_simp

/-! ### 2. Counting-Mode Conversion and Disjoint-Class Partite Decomposition -/

private lemma card_nonInjective_le {U α : Type*} [Fintype U] [DecidableEq U] [DecidableEq α]
    (T : Finset α) :
    #((Fintype.piFinset fun _ : U ↦ T).filter fun f : U → α ↦ ¬ Function.Injective f) ≤
      (Fintype.card U) ^ 2 * (#T) ^ (Fintype.card U - 1) := by
  have hsub : ((Fintype.piFinset fun _ : U ↦ T).filter fun f : U → α ↦ ¬ Function.Injective f) ⊆
      ((univ : Finset U).offDiag).biUnion fun uv ↦
        (Fintype.piFinset fun _ : U ↦ T).filter fun f ↦ f uv.1 = f uv.2 := fun f hf ↦ by
    rcases mem_filter.mp hf with ⟨hmem, hni⟩
    rw [Function.Injective] at hni; push Not at hni; rcases hni with ⟨u, v, huv_eq, huv_ne⟩
    exact mem_biUnion.mpr ⟨(u, v), mem_offDiag.mpr ⟨mem_univ u, mem_univ v, huv_ne⟩,
      mem_filter.mpr ⟨hmem, huv_eq⟩⟩
  have hterm : ∀ uv ∈ (univ : Finset U).offDiag,
      #((Fintype.piFinset fun _ : U ↦ T).filter fun f : U → α ↦ f uv.1 = f uv.2) ≤
        (#T) ^ (Fintype.card U - 1) := fun uv huv ↦ by
    have hne : uv.1 ≠ uv.2 := (mem_offDiag.mp huv).2.2
    let S₀ := (Fintype.piFinset fun _ : U ↦ T).filter fun f : U → α ↦ f uv.1 = f uv.2
    let S₁ := Fintype.piFinset fun _ : {u : U // u ≠ uv.1} ↦ T
    have hc := Fintype.card_le_of_injective
      (fun f : S₀ ↦ (⟨fun u ↦ f.1 u.1, Fintype.mem_piFinset.mpr fun u ↦
        (Fintype.mem_piFinset.mp (mem_filter.mp f.2).1) u.1⟩ : S₁))
      fun f₁ f₂ h ↦ Subtype.ext <| funext fun u ↦
        if hu : u = uv.1 then by
          subst hu; have h2 := congr_fun (congr_arg Subtype.val h) ⟨uv.2, hne.symm⟩
          exact (mem_filter.mp f₁.2).2.trans (h2.trans (mem_filter.mp f₂.2).2.symm)
        else congr_fun (congr_arg Subtype.val h) ⟨u, hu⟩
    simp only [Fintype.card_coe, S₁, Fintype.card_piFinset, prod_const] at hc
    rwa [card_univ, Fintype.card_of_subtype ((univ : Finset U).erase uv.1)
      (fun u ↦ by simp [mem_erase]), card_erase_of_mem (mem_univ uv.1), card_univ] at hc
  have hoff : #((univ : Finset U).offDiag) ≤ (Fintype.card U) ^ 2 :=
    (card_le_card (s := (univ : Finset U).offDiag) (t := univ ×ˢ univ)
      (fun _ _ ↦ by simp)).trans_eq (by simp [sq])
  exact (card_le_card hsub).trans <| card_biUnion_le.trans <|
    ((sum_le_sum hterm).trans_eq (by rw [sum_const, smul_eq_mul])).trans
      (Nat.mul_le_mul_right _ hoff)

private lemma hereditaryCountWith_hom_eq_partiteCopyCount {U V : Type*} [Fintype U]
    [DecidableEq U] [Finite V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph U) [DecidableRel H.Adj] (S : Finset V) :
    hereditaryCountWith .homomorphism G H S = H.partiteCopyCount G (fun _ ↦ S) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [hereditaryCountWith_def, SimpleGraph.partiteCopyCount_def, ← Fintype.card_coe,
    Nat.card_eq_fintype_card]
  exact Fintype.card_congr
    { toFun := fun φ ↦ ⟨φ.1, (H.mem_partiteCopies G).mpr ⟨φ.2.2, fun _ _ h ↦ φ.1.map_adj h⟩⟩
      invFun := fun x ↦ Subtype.mk ⟨x.1, fun h ↦ ((H.mem_partiteCopies G).mp x.2).2 _ _ h⟩
        ⟨fun h ↦ CountingMode.noConfusion h, ((H.mem_partiteCopies G).mp x.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma hereditaryCountPropWith_hom_of_mode {U V : Type*} [Fintype U] [Fintype V]
    (mode : CountingMode) (H : SimpleGraph U) [DecidableRel H.Adj] (G : SimpleGraph V)
    {p δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : (Fintype.card U : ℝ) ^ 2 ≤ δ * (Fintype.card V : ℝ))
    (hP : HereditaryCountPropWith mode H p δ G) :
    HereditaryCountPropWith .homomorphism H p (2 * δ) G := by
  classical
  cases mode with
  | homomorphism =>
    intro S; linarith [hP S, abs_nonneg ((hereditaryCountWith .homomorphism G H S : ℝ) -
      p ^ #H.edgeFinset * (#S : ℝ) ^ Fintype.card U)]
  | injective =>
    intro S
    set r := Fintype.card U; set n := Fintype.card V
    have hle_nat : hereditaryCountWith .homomorphism G H S ≤
        hereditaryCountWith .injective G H S +
          #((Fintype.piFinset fun _ : U ↦ (univ : Finset V)).filter
            fun f : U → V ↦ ¬ Function.Injective f) := by
      rw [hereditaryCountWith_hom_eq_partiteCopyCount, SimpleGraph.partiteCopyCount_def]
      have hinj_eq : hereditaryCountWith .injective G H S =
          #((H.partiteCopies G fun _ ↦ S).filter fun x : U → V ↦ Function.Injective x) := by
        rw [hereditaryCountWith_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun φ ↦ ⟨φ.1, mem_filter.mpr ⟨(H.mem_partiteCopies G).mpr
              ⟨φ.2.2, fun _ _ h ↦ φ.1.map_adj h⟩, φ.2.1 rfl⟩⟩
            invFun := fun x ↦ Subtype.mk
              ⟨x.1, fun h ↦ ((H.mem_partiteCopies G).mp (mem_filter.mp x.2).1).2 _ _ h⟩
              ⟨fun _ ↦ (mem_filter.mp x.2).2, ((H.mem_partiteCopies G).mp (mem_filter.mp x.2).1).1⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [hinj_eq, ← card_filter_add_card_filter_not (s := H.partiteCopies G fun _ ↦ S)
        (p := fun x : U → V ↦ Function.Injective x)]
      exact Nat.add_le_add_left (card_le_card fun x hx ↦ by
        simp only [mem_filter, Fintype.mem_piFinset, mem_univ, implies_true, true_and] at hx ⊢
        exact hx.2) _
    have hni := card_nonInjective_le (U := U) (univ : Finset V)
    rw [card_univ] at hni
    have hcast : (hereditaryCountWith .homomorphism G H S : ℝ) ≤
        (hereditaryCountWith .injective G H S : ℝ) + (r : ℝ) ^ 2 * (n : ℝ) ^ (r - 1) := by
      exact_mod_cast hle_nat.trans (Nat.add_le_add_left hni _)
    have hge : (hereditaryCountWith .injective G H S : ℝ) ≤
        (hereditaryCountWith .homomorphism G H S : ℝ) := by
      exact_mod_cast (by
        rw [hereditaryCountWith_def, hereditaryCountWith_def, Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective
          (fun φ : {φ : H →g G // (.injective = CountingMode.injective → Function.Injective φ) ∧
              ∀ u, φ u ∈ S} ↦
            (⟨φ.1, fun h ↦ CountingMode.noConfusion h, φ.2.2⟩ :
              {φ : H →g G // (.homomorphism = CountingMode.injective → Function.Injective φ) ∧
                ∀ u, φ u ∈ S}))
          (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)))
    have herr : (r : ℝ) ^ 2 * (n : ℝ) ^ (r - 1) ≤ δ * (n : ℝ) ^ r := by
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · rw [hr0]; simp [hδ0]
      · conv_rhs => rw [← Nat.sub_add_cancel hr_pos, pow_succ', ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hδ (by positivity)
    have hS := hP S; rw [abs_le] at hS ⊢; constructor <;> linarith

private lemma hereditaryCountWith_biUnion_eq_sum_partite {U V ι : Type*} [Fintype U]
    [DecidableEq U] [Finite V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph U) [DecidableRel H.Adj]
    (c : ι → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (c i) (c j)) :
    hereditaryCountWith .homomorphism G H (univ.biUnion c) =
      ∑ τ : U → ι, H.partiteCopyCount G (fun u ↦ c (τ u)) := by
  classical
  rw [hereditaryCountWith_hom_eq_partiteCopyCount]
  simp_rw [SimpleGraph.partiteCopyCount_def]
  have hbi : H.partiteCopies G (fun _ ↦ univ.biUnion c) =
      (univ : Finset (U → ι)).biUnion fun τ ↦ H.partiteCopies G (fun u ↦ c (τ u)) := by
    ext x; simp only [SimpleGraph.mem_partiteCopies, mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨hx, hadj⟩ ↦ ⟨fun u ↦ (Classical.indefiniteDescription _ (hx u)).1,
      fun u ↦ (Classical.indefiniteDescription _ (hx u)).2, hadj⟩,
      fun ⟨τ, hx, hadj⟩ ↦ ⟨fun u ↦ ⟨τ u, hx u⟩, hadj⟩⟩
  rw [hbi, card_biUnion]
  intro τ₁ _ τ₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro x hx₁ hx₂
  exact hne <| funext fun u ↦ Classical.byContradiction fun hu ↦
    (disjoint_left.mp (hdisj hu)) (((H.mem_partiteCopies G).mp hx₁).1 u)
      (((H.mem_partiteCopies G).mp hx₂).1 u)

private lemma card_biUnion_pow_eq_sum_prod {U V ι : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq V] [Fintype ι] (c : ι → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (c i) (c j)) :
    (#(univ.biUnion c) : ℝ) ^ Fintype.card U = ∑ τ : U → ι, ∏ u : U, (#(c (τ u)) : ℝ) := by
  rw [card_biUnion fun i _ j _ hij ↦ hdisj hij, Nat.cast_sum]
  simpa only [prod_const, card_univ, Fintype.piFinset_univ] using
    prod_univ_sum (fun _ : U ↦ (univ : Finset ι)) (fun _ i ↦ (#(c i) : ℝ))

/-! ### 3. Power Inequalities and Multipartite Counting Lower Bounds -/

private lemma pow_sub_pow_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1) :
    ∀ k : ℕ, a ^ k - b ^ k ≤ (k : ℝ) * (a - b)
  | 0 => by simp
  | k + 1 => by
    have hk := pow_sub_pow_le hb hba ha k
    have hpow_le : b ^ k ≤ 1 := pow_le_one₀ hb (hba.trans ha)
    have hpow_sub : 0 ≤ a ^ k - b ^ k := sub_nonneg.mpr (pow_le_pow_left₀ hb hba k)
    rw [show a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + b ^ k * (a - b) by ring,
      Nat.cast_add, Nat.cast_one]
    exact (add_le_add (by gcongr : a * (a ^ k - b ^ k) ≤ 1 * ((k : ℝ) * (a - b)))
      (by gcongr : b ^ k * (a - b) ≤ 1 * (a - b))).trans_eq (by ring)

private lemma card_bridge_injective_ge {U : Type*} [Fintype U] [DecidableEq U]
    {u₀ w₀ : U} (hne : u₀ ≠ w₀) (h2 : 2 ≤ Fintype.card U) {M : ℕ}
    (hM : 2 * Fintype.card U ≤ M) :
    M ^ Fintype.card U ≤
      #((univ : Finset (U → Fin (2 * M))).filter
        fun τ ↦ Function.Injective τ ∧ (τ u₀).1 < M ∧ M ≤ (τ w₀).1) := by
  let U' := {u : U // u ≠ u₀ ∧ u ≠ w₀}
  have hcardU' : Fintype.card U' = Fintype.card U - 2 := by
    rw [Fintype.card_of_subtype (((univ : Finset U).erase u₀).erase w₀)
      (fun u ↦ by simp [mem_erase, and_comm]),
      card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ w₀⟩),
      card_erase_of_mem (mem_univ u₀), card_univ]; omega
  let S : Fin M → Fin M → Finset (Fin (2 * M)) := fun a b ↦
    ((univ : Finset (Fin (2 * M))).erase ⟨a.1, by omega⟩).erase ⟨M + b.1, by omega⟩
  have hcardS : ∀ a b : Fin M, #(S a b) = 2 * M - 2 := fun a b ↦ by
    dsimp [S]; rw [card_erase_of_mem (mem_erase.mpr ⟨by simp; omega, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  let emb : ∀ a b : Fin M, Fin (2 * M - 2) ≃ S a b := fun a b ↦
    (finCongr (hcardS a b).symm).trans (S a b).equivFin.symm
  let Target := (univ : Finset (U → Fin (2 * M))).filter
    fun τ ↦ Function.Injective τ ∧ (τ u₀).1 < M ∧ M ≤ (τ w₀).1
  let Dom := Fin M × Fin M × (U' ↪ Fin (2 * M - 2))
  let Φ : Dom → Target := fun ⟨a, b, g⟩ ↦
    ⟨fun u ↦ if hu : u = u₀ then ⟨a.1, by omega⟩ else if hw : u = w₀ then ⟨M + b.1, by omega⟩
      else (emb a b (g ⟨u, hu, hw⟩)).1, mem_filter.mpr ⟨mem_univ _, fun u₁ u₂ heq ↦ by
        by_cases h10 : u₁ = u₀ <;> by_cases h20 : u₂ = u₀
        · exact h10.trans h20.symm
        · subst h10; simp only [↓reduceDIte, h20] at heq
          by_cases h2w : u₂ = w₀
          · simp only [h2w, ↓reduceDIte, Fin.ext_iff] at heq; omega
          · simp only [h2w, ↓reduceDIte] at heq
            exact False.elim ((mem_erase.mp (mem_erase.mp (emb a b (g ⟨u₂, h20, h2w⟩)).2).2).1
              heq.symm)
        · subst h20; simp only [h10, ↓reduceDIte] at heq
          by_cases h1w : u₁ = w₀
          · simp only [h1w, ↓reduceDIte, Fin.ext_iff] at heq; omega
          · simp only [h1w, ↓reduceDIte] at heq
            exact False.elim ((mem_erase.mp (mem_erase.mp (emb a b (g ⟨u₁, h10, h1w⟩)).2).2).1 heq)
        · simp only [h10, h20, ↓reduceDIte] at heq
          by_cases h1w : u₁ = w₀ <;> by_cases h2w : u₂ = w₀
          · exact h1w.trans h2w.symm
          · subst h1w; simp only [↓reduceDIte, h2w] at heq
            exact False.elim ((mem_erase.mp (emb a b (g ⟨u₂, h20, h2w⟩)).2).1 heq.symm)
          · subst h2w; simp only [h1w, ↓reduceDIte] at heq
            exact False.elim ((mem_erase.mp (emb a b (g ⟨u₁, h10, h1w⟩)).2).1 heq)
          · simp only [h1w, h2w, ↓reduceDIte] at heq
            exact congr_arg Subtype.val (g.injective ((emb a b).injective (Subtype.ext heq))),
        by simp, by simp [hne.symm]⟩⟩
  have hΦ : Function.Injective Φ := by
    rintro ⟨a₁, b₁, g₁⟩ ⟨a₂, b₂, g₂⟩ h
    have hfn := congr_arg Subtype.val h
    have ha : a₁ = a₂ := by
      have hu0 := congr_fun hfn u₀; simp only [Φ, ↓reduceDIte, Fin.ext_iff] at hu0
      exact Fin.ext hu0
    subst ha
    have hb : b₁ = b₂ := by
      have hw0 := congr_fun hfn w₀; simp only [Φ, hne.symm, ↓reduceDIte, Fin.ext_iff] at hw0
      exact Fin.ext (by omega)
    subst hb
    have hg : g₁ = g₂ := by
      ext u; have hu := congr_fun hfn u.1; simp only [Φ, u.2.1, u.2.2, ↓reduceDIte] at hu
      exact congr_arg Fin.val ((emb a₁ b₁).injective (Subtype.ext hu))
    rw [hg]
  have hle := Fintype.card_le_of_injective Φ hΦ
  simp only [Dom, Target, Fintype.card_prod, Fintype.card_fin, Fintype.card_embedding_eq,
    Fintype.card_coe, hcardU'] at hle
  calc M ^ Fintype.card U = M * (M * M ^ (Fintype.card U - 2)) := by
        (conv_lhs => rw [show Fintype.card U = (Fintype.card U - 2) + 2 by omega, pow_add]); ring
    _ ≤ M * (M * (2 * M - 2).descFactorial (Fintype.card U - 2)) := by
        gcongr; rw [Nat.descFactorial_eq_prod_range]
        calc M ^ (Fintype.card U - 2) = ∏ _i ∈ range (Fintype.card U - 2), M := by simp
          _ ≤ ∏ i ∈ range (Fintype.card U - 2), (2 * M - 2 - i) := by
              gcongr with i hi; have := mem_range.mp hi; omega
    _ ≤ _ := hle

/-! ### 4. Ramsey Extraction and Regularity Double Counting -/

private lemma exists_monochromatic_fin3 {α : Type*} {A : Finset α}
    {M : ℕ} (hA : SimpleGraph.multicolorCliqueRamsey ![M, M, M] ≤ #A)
    (c : α → α → Fin 3) (hc : ∀ x y, c x y = c y x) :
    ∃ i : Fin 3, ∃ K ⊆ A, #K = M ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → c x y = i := by
  classical
  set R := SimpleGraph.multicolorCliqueRamsey ![M, M, M]
  obtain ⟨A', hA'sub, hA'card⟩ := exists_subset_card_eq hA
  let eA : Fin R ≃ A' := (finCongr hA'card.symm).trans A'.equivFin.symm
  let C : SimpleGraph.TopEdgeLabeling (Fin R) (Fin 3) :=
    SimpleGraph.EdgeLabeling.mk (fun x y _ ↦ c (eA x).1 (eA y).1)
      (fun x y _ ↦ hc (eA y).1 (eA x).1)
  obtain ⟨i, ⟨f⟩⟩ := (SimpleGraph.isEdgeRamsey_iff.mp
    (SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey ![M, M, M])) C
  have hMi : (![M, M, M] : Fin 3 → ℕ) i = M := by fin_cases i <;> rfl
  let g : Fin M ↪ α :=
    ⟨fun j ↦ (eA (f (finCongr hMi.symm j))).1,
      Subtype.val_injective.comp
        (eA.injective.comp (f.injective.comp (finCongr hMi.symm).injective))⟩
  refine ⟨i, univ.map g, fun x hx ↦ ?_, by simp, fun x hx y hy hxy ↦ ?_⟩
  · rcases mem_map.mp hx with ⟨j, _, rfl⟩; exact hA'sub (eA _).2
  · rcases mem_map.mp hx with ⟨j₁, _, rfl⟩; rcases mem_map.mp hy with ⟨j₂, _, rfl⟩
    have htop : (⊤ : SimpleGraph (Fin ((![M, M, M] : Fin 3 → ℕ) i))).Adj
        (finCongr hMi.symm j₁) (finCongr hMi.symm j₂) :=
      (finCongr hMi.symm).injective.ne fun h ↦ hxy (congr_arg g h)
    have hadj := f.toHom.map_adj htop
    rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hadj
    simpa [C, SimpleGraph.EdgeLabeling.get_mk, g] using hadj.2

private lemma nat_pow_sub_pred_le_factorial_mul_choose {R : ℕ} (d : ℕ) :
    (d - (R - 1)) ^ R ≤ R.factorial * d.choose R := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  exact (by simp : (d - (R - 1)) ^ R = ∏ _i ∈ range R, (d - (R - 1))).trans_le
    (prod_le_prod fun i hi ↦ by have := mem_range.mp hi; omega)

private lemma card_badPowersetCard_le {α : Type*} [DecidableEq α]
    (Parts : Finset α) {R : ℕ} (hR : 1 ≤ R) (U : α → α → Prop) [DecidableRel U]
    {ε_reg : ℝ} (hε0 : 0 ≤ ε_reg)
    (hUnon : (#(Parts.offDiag.filter fun uv ↦ ¬ U uv.1 uv.2) : ℝ) ≤ ε_reg * (#Parts : ℝ) ^ 2) :
    (#((Parts.powersetCard R).filter fun A ↦ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ U x y) : ℝ) ≤
      ε_reg * (#Parts : ℝ) ^ R := by
  set k := #Parts
  set BadSub := (Parts.powersetCard R).filter fun A ↦ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ U x y
  rcases lt_or_ge R 2 with hR1 | hR2
  · have hR_eq : R = 1 := by omega
    have hempty : BadSub = ∅ := by
      ext A; simp only [BadSub, mem_filter, mem_powersetCard, notMem_empty, iff_false, not_and]
      intro ⟨_, hcard⟩ ⟨x, hx, y, hy, hxy, _⟩
      rw [hR_eq, card_eq_one] at hcard; rcases hcard with ⟨z, rfl⟩
      exact hxy ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
    rw [hempty, card_empty, Nat.cast_zero]; exact mul_nonneg hε0 (pow_nonneg (Nat.cast_nonneg k) R)
  · have hcov : BadSub ⊆ (Parts.offDiag.filter fun uv ↦ ¬ U uv.1 uv.2).biUnion
        fun uv ↦ (((Parts.erase uv.1).erase uv.2).powersetCard (R - 2)).image
          (fun C ↦ insert uv.1 (insert uv.2 C)) := fun A hA ↦ by
      rcases mem_filter.mp hA with ⟨hApow, x, hx, y, hy, hxy, hnU⟩
      rcases mem_powersetCard.mp hApow with ⟨hAsub, hAcard⟩
      refine mem_biUnion.mpr ⟨(x, y),
        mem_filter.mpr ⟨mem_offDiag.mpr ⟨hAsub hx, hAsub hy, hxy⟩, hnU⟩,
        mem_image.mpr ⟨(A.erase x).erase y, mem_powersetCard.mpr ⟨fun z hz ↦ ?_, ?_⟩, ?_⟩⟩
      · rcases mem_erase.mp hz with ⟨hzy, hzx'⟩; rcases mem_erase.mp hzx' with ⟨hzx, hzA⟩
        exact mem_erase.mpr ⟨hzy, mem_erase.mpr ⟨hzx, hAsub hzA⟩⟩
      · rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, hy⟩), card_erase_of_mem hx, hAcard]; omega
      · rw [insert_erase (mem_erase.mpr ⟨hxy.symm, hy⟩), insert_erase hx]
    have hterm : ∀ uv ∈ Parts.offDiag.filter (fun uv ↦ ¬ U uv.1 uv.2),
        #((((Parts.erase uv.1).erase uv.2).powersetCard (R - 2)).image
          fun C ↦ insert uv.1 (insert uv.2 C)) ≤ k ^ (R - 2) := fun uv _ ↦
      card_image_le.trans <| (card_powersetCard _ _).trans_le <|
        (Nat.choose_le_choose _ (card_le_card ((erase_subset _ _).trans (erase_subset _ _)))).trans
          <| (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans <|
            (Nat.descFactorial_eq_factorial_mul_choose _ _).symm.trans_le
              (Nat.descFactorial_le_pow _ _)
    have hnat : #BadSub ≤ #(Parts.offDiag.filter fun uv ↦ ¬ U uv.1 uv.2) * k ^ (R - 2) :=
      (card_le_card hcov).trans (card_biUnion_le.trans
        ((sum_le_sum hterm).trans_eq (by rw [sum_const, smul_eq_mul])))
    have hc := Nat.cast_le (α := ℝ).mpr hnat; rw [Nat.cast_mul, Nat.cast_pow] at hc
    exact hc.trans ((mul_le_mul_of_nonneg_right hUnon (pow_nonneg (Nat.cast_nonneg k) _)).trans_eq
      (by rw [mul_assoc, ← pow_add, show 2 + (R - 2) = R by omega]))

private lemma cherry_double_count_ge {α : Type*}
    (Parts : Finset α) {R : ℕ} (B : α → α → Prop) [DecidableRel B]
    {γ : ℝ} (hγ0 : 0 < γ) (hk_pos : 0 < (#Parts : ℝ))
    (hRk4 : 4 * (R : ℝ) ≤ γ * (#Parts : ℝ))
    (hBmany : γ * (#Parts : ℝ) ^ 2 ≤ (#((Parts ×ˢ Parts).filter fun uv ↦ B uv.1 uv.2) : ℝ)) :
    (#Parts : ℝ) * ((γ / 4) ^ R * (#Parts : ℝ) ^ R / (R.factorial : ℝ)) ≤
      ∑ A ∈ Parts.powersetCard R, (#(Parts.filter fun y ↦ ∀ x ∈ A, B x y) : ℝ) := by
  set k := #Parts
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  let degB : α → ℕ := fun y ↦ #(Parts.filter fun x ↦ B x y)
  have hsum_deg : (∑ y ∈ Parts, (degB y : ℝ)) =
      (#((Parts ×ˢ Parts).filter fun uv ↦ B uv.1 uv.2) : ℝ) := by
    rw [← Nat.cast_sum]; congr 1; simp only [degB, card_filter]; rw [sum_product_right]
  let g : α → ℝ := fun y ↦ ((degB y - (R - 1) : ℕ) : ℝ)
  have hsum_g : (γ / 4) * (k : ℝ) ^ 2 ≤ ∑ y ∈ Parts, g y := by
    have h1 : ∀ y ∈ Parts, (degB y : ℝ) ≤ g y + (R : ℝ) := fun y _ ↦ by
      have hc := Nat.cast_le (α := ℝ).mpr (show degB y ≤ (degB y - (R - 1)) + R by omega)
      rwa [Nat.cast_add] at hc
    have h2 : ∑ y ∈ Parts, (degB y : ℝ) ≤ (∑ y ∈ Parts, g y) + (k : ℝ) * (R : ℝ) :=
      (sum_le_sum h1).trans_eq (by rw [sum_add_distrib, sum_const, nsmul_eq_mul])
    linarith [hBmany, hsum_deg, show (k : ℝ) * (R : ℝ) ≤ (3 * γ / 4) * (k : ℝ) ^ 2 by nlinarith]
  have hmean : (γ / 4) * (k : ℝ) ≤ ∑ y ∈ Parts, (k : ℝ)⁻¹ * g y := by
    rw [← mul_sum]
    exact (by field_simp : (γ / 4) * (k : ℝ) = (k : ℝ)⁻¹ * ((γ / 4) * (k : ℝ) ^ 2)).trans_le
      (mul_le_mul_of_nonneg_left hsum_g (inv_nonneg.mpr hk_pos.le))
  have hjensen : (∑ y ∈ Parts, (k : ℝ)⁻¹ * g y) ^ R ≤ ∑ y ∈ Parts, (k : ℝ)⁻¹ * (g y) ^ R :=
    Real.pow_arith_mean_le_arith_mean_pow Parts (fun _ ↦ (k : ℝ)⁻¹) g
      (fun _ _ ↦ inv_nonneg.mpr hk_pos.le)
      (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk_ne]) (fun _ _ ↦ Nat.cast_nonneg _) R
  have hpow_g : (k : ℝ) * ((γ / 4) * (k : ℝ)) ^ R ≤ ∑ y ∈ Parts, (g y) ^ R := by
    have hp := (pow_le_pow_left₀ (mul_nonneg (div_nonneg hγ0.le (by norm_num)) hk_pos.le)
      hmean R).trans hjensen
    rw [← mul_sum] at hp
    exact (mul_le_mul_of_nonneg_left hp hk_pos.le).trans_eq (by field_simp)
  have hsum_ch : ∑ y ∈ Parts, (g y) ^ R ≤
      (R.factorial : ℝ) * ∑ y ∈ Parts, ((degB y).choose R : ℝ) := by
    rw [mul_sum]; refine sum_le_sum fun y _ ↦ ?_
    have hc := Nat.cast_le (α := ℝ).mpr (nat_pow_sub_pred_le_factorial_mul_choose (R := R) (degB y))
    rwa [Nat.cast_pow, Nat.cast_mul] at hc
  have hcherry_eq : (∑ y ∈ Parts, (degB y).choose R) =
      ∑ A ∈ Parts.powersetCard R, #(Parts.filter fun y ↦ ∀ x ∈ A, B x y) := by
    have hrhs : (∑ A ∈ Parts.powersetCard R, #(Parts.filter fun y ↦ ∀ x ∈ A, B x y)) =
        ∑ y ∈ Parts, #((Parts.powersetCard R).filter fun A ↦ ∀ x ∈ A, B x y) := by
      simp_rw [card_filter]; exact sum_comm
    rw [hrhs]; refine sum_congr rfl fun y _ ↦ ?_; rw [← card_powersetCard]; congr 1; ext A
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun ⟨hsub, hR'⟩ ↦ ⟨⟨fun x hx ↦ (mem_filter.mp (hsub hx)).1, hR'⟩,
        fun x hx ↦ (mem_filter.mp (hsub hx)).2⟩,
      fun ⟨⟨hsub, hR'⟩, hB⟩ ↦ ⟨fun x hx ↦ mem_filter.mpr ⟨hsub hx, hB x hx⟩, hR'⟩⟩
  have hfac_pos : (0 : ℝ) < (R.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos R)
  calc (k : ℝ) * ((γ / 4) ^ R * (k : ℝ) ^ R / (R.factorial : ℝ))
      = ((k : ℝ) * ((γ / 4) * (k : ℝ)) ^ R) / (R.factorial : ℝ) := by rw [mul_pow]; ring
    _ ≤ ((R.factorial : ℝ) * ∑ y ∈ Parts, ((degB y).choose R : ℝ)) / (R.factorial : ℝ) :=
        div_le_div_of_nonneg_right (hpow_g.trans hsum_ch) hfac_pos.le
    _ = ∑ A ∈ Parts.powersetCard R, (#(Parts.filter fun y ↦ ∀ x ∈ A, B x y) : ℝ) := by
        rw [mul_div_cancel_left₀ _ hfac_pos.ne', ← Nat.cast_sum, ← Nat.cast_sum, hcherry_eq]

private lemma exists_uniform_pair_of_many_bad {α : Type*}
    (Parts : Finset α) {R : ℕ} (hR : 1 ≤ R) (U : α → α → Prop) [DecidableRel U]
    (B : α → α → Prop) [DecidableRel B] (hB_loopless : ∀ x, ¬ B x x)
    {γ ε_reg : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε0 : 0 ≤ ε_reg)
    (hRk : 2 * (R : ℝ) / ((γ / 4) ^ R / (4 * (R.factorial : ℝ))) ≤ (#Parts : ℝ))
    (hε1 : ε_reg * (R.factorial : ℝ) ≤ (γ / 4) ^ R / 4)
    (hε2 : ε_reg * (R.factorial : ℝ) < ((γ / 4) ^ R / (8 * (R.factorial : ℝ))) ^ R)
    (hUnon : (#(Parts.offDiag.filter fun uv ↦ ¬ U uv.1 uv.2) : ℝ) ≤ ε_reg * (#Parts : ℝ) ^ 2)
    (hBmany : γ * (#Parts : ℝ) ^ 2 ≤ (#((Parts ×ˢ Parts).filter fun uv ↦ B uv.1 uv.2) : ℝ)) :
    ∃ A₀ ⊆ Parts, ∃ B₀ ⊆ Parts, #A₀ = R ∧ #B₀ = R ∧ Disjoint A₀ B₀ ∧
      (∀ x ∈ A₀, ∀ y ∈ A₀, x ≠ y → U x y) ∧
      (∀ x ∈ B₀, ∀ y ∈ B₀, x ≠ y → U x y) ∧
      (∀ x ∈ A₀, ∀ y ∈ B₀, B x y) := by
  let _ : DecidableEq α := Classical.decEq α
  set k := #Parts
  have hfac_pos : (0 : ℝ) < (R.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos R)
  have hγ4_pos : (0 : ℝ) < (γ / 4) ^ R := pow_pos (div_pos hγ0 (by norm_num)) R
  set c : ℝ := (γ / 4) ^ R / (4 * (R.factorial : ℝ))
  have hc_pos : 0 < c := div_pos hγ4_pos (mul_pos (by norm_num) hfac_pos)
  have hck : 2 * (R : ℝ) ≤ c * (k : ℝ) := by linarith [(div_le_iff₀ hc_pos).mp hRk]
  have hk_pos_r : (0 : ℝ) < (k : ℝ) :=
    lt_of_lt_of_le (div_pos (mul_pos two_pos (Nat.cast_pos.mpr hR)) hc_pos) hRk
  have hRk4 : 4 * (R : ℝ) ≤ γ * (k : ℝ) := by
    have hpow_le : (γ / 4) ^ R ≤ γ / 4 := by
      conv_lhs => rw [show R = 1 + (R - 1) by omega, pow_add, pow_one]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (div_nonneg hγ0.le (by norm_num)) (by linarith))
        (div_nonneg hγ0.le (by norm_num))).trans_eq (mul_one _)
    have hfac4 : (4 : ℝ) ≤ 4 * (R.factorial : ℝ) := by
      linarith [Nat.one_le_cast (α := ℝ).mpr (Nat.factorial_pos R)]
    have hc_le : c ≤ γ / 2 := (div_le_div_of_nonneg_right hpow_le (by linarith)).trans
      ((div_le_div_of_nonneg_left (div_nonneg hγ0.le (by norm_num)) (by norm_num) hfac4).trans
        (by linarith))
    nlinarith
  let BadSub := (Parts.powersetCard R).filter fun A ↦ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ U x y
  let GoodSub := (Parts.powersetCard R).filter fun A ↦ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → U x y
  let commN : Finset α → Finset α := fun A ↦ Parts.filter fun y ↦ ∀ x ∈ A, B x y
  have hBadSub := card_badPowersetCard_le Parts hR U hε0 hUnon
  have hcherry_r := cherry_double_count_ge Parts B hγ0 hk_pos_r hRk4 hBmany
  have hpart_sub : Parts.powersetCard R = GoodSub ∪ BadSub := by
    ext A; simp only [GoodSub, BadSub, mem_union, mem_filter]
    by_cases hA : A ∈ Parts.powersetCard R
    · simp only [hA, true_and, true_iff]
      by_cases hall : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → U x y
      · exact Or.inl hall
      · push Not at hall; exact Or.inr hall
    · simp [hA]
  have hk_pow_pos : (0 : ℝ) < (k : ℝ) ^ (R + 1) := pow_pos hk_pos_r (R + 1)
  have hgood_sum : 2 * (c * (k : ℝ) ^ (R + 1)) ≤ ∑ A ∈ GoodSub, (#(commN A) : ℝ) := by
    have htot : ∑ A ∈ Parts.powersetCard R, (#(commN A) : ℝ) ≤
        (∑ A ∈ GoodSub, (#(commN A) : ℝ)) + (∑ A ∈ BadSub, (#(commN A) : ℝ)) := by
      rw [hpart_sub]
      have hc := Nat.cast_le (α := ℝ).mpr (by rw [← sum_union_inter]; exact Nat.le_add_right _ _ :
        ∑ A ∈ GoodSub ∪ BadSub, #(commN A) ≤
          (∑ A ∈ GoodSub, #(commN A)) + (∑ A ∈ BadSub, #(commN A)))
      rwa [Nat.cast_add, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum] at hc
    have hbad_sum : ∑ A ∈ BadSub, (#(commN A) : ℝ) ≤ ε_reg * (k : ℝ) ^ (R + 1) :=
      ((sum_le_sum fun A _ ↦ Nat.cast_le.mpr (card_le_card (filter_subset _ Parts))).trans_eq
        (by rw [sum_const, nsmul_eq_mul])).trans
        ((mul_le_mul_of_nonneg_right hBadSub hk_pos_r.le).trans_eq (by rw [mul_assoc, ← pow_succ]))
    have hε_le_2c : ε_reg ≤ 2 * c := by
      rw [show 2 * c = (γ / 4) ^ R / (2 * (R.factorial : ℝ)) by dsimp [c]; ring,
        le_div_iff₀ (mul_pos two_pos hfac_pos)]; linarith [hε1, hγ4_pos]
    have hbad_le : ε_reg * (k : ℝ) ^ (R + 1) ≤ 2 * (c * (k : ℝ) ^ (R + 1)) :=
      (mul_le_mul_of_nonneg_right hε_le_2c hk_pow_pos.le).trans_eq (by ring)
    have hpowR1 : (k : ℝ) * ((γ / 4) ^ R * (k : ℝ) ^ R / (R.factorial : ℝ)) =
        4 * (c * (k : ℝ) ^ (R + 1)) := by dsimp [c]; rw [pow_succ]; have := hfac_pos.ne'; field_simp
    linarith
  have hGood_le : (#GoodSub : ℝ) ≤ (k : ℝ) ^ R := by
    rw [← Nat.cast_pow]; exact Nat.cast_le.mpr <|
      (card_le_card (filter_subset _ _)).trans <| (card_powersetCard _ _).trans_le <|
        (Nat.le_mul_of_pos_left _ (Nat.factorial_pos R)).trans <|
          (Nat.descFactorial_eq_factorial_mul_choose _ _).symm.trans_le
            (Nat.descFactorial_le_pow _ _)
  obtain ⟨A₀, hA₀Good, hA₀comm⟩ : ∃ A₀ ∈ GoodSub, c * (k : ℝ) ≤ (#(commN A₀) : ℝ) := by
    by_contra! hlt
    have h1 : ∑ A ∈ GoodSub, (#(commN A) : ℝ) ≤ (#GoodSub : ℝ) * (c * (k : ℝ)) :=
      (sum_le_sum fun A hA ↦ (hlt A hA).le).trans_eq (by rw [sum_const, nsmul_eq_mul])
    have h2 : (#GoodSub : ℝ) * (c * (k : ℝ)) ≤ c * (k : ℝ) ^ (R + 1) :=
      (mul_le_mul_of_nonneg_right hGood_le (mul_nonneg hc_pos.le hk_pos_r.le)).trans_eq
        (by rw [pow_succ]; ring)
    linarith [mul_pos hc_pos hk_pow_pos]
  set W := commN A₀
  have hWsub : W ⊆ Parts := filter_subset _ Parts
  have hW_disj : Disjoint A₀ W :=
    disjoint_left.mpr fun x hxA hxW ↦ hB_loopless x ((mem_filter.mp hxW).2 x hxA)
  have hWR : R ≤ #W := Nat.cast_le.mp (by linarith [Nat.cast_nonneg (α := ℝ) R] : (R : ℝ) ≤ #W)
  have hW_choose_gt : #BadSub < #(W.powersetCard R) := by
    suffices hlt_r : (#BadSub : ℝ) < (#(W.powersetCard R) : ℝ) from Nat.cast_lt.mp hlt_r
    have hWsubR : (c / 2) * (k : ℝ) ≤ ((#W - (R - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : R - 1 ≤ #W), Nat.cast_sub hR, Nat.cast_one]; linarith
    have hWpow : ((c / 2) * (k : ℝ)) ^ R ≤ (R.factorial : ℝ) * (#(W.powersetCard R) : ℝ) := by
      have hc := Nat.cast_le (α := ℝ).mpr (nat_pow_sub_pred_le_factorial_mul_choose (R := R) (#W))
      rw [Nat.cast_pow, Nat.cast_mul, ← card_powersetCard] at hc
      exact (pow_le_pow_left₀ (mul_nonneg (half_pos hc_pos).le hk_pos_r.le) hWsubR R).trans hc
    have hstrict : (ε_reg * (k : ℝ) ^ R) * (R.factorial : ℝ) < ((c / 2) * (k : ℝ)) ^ R := by
      rw [mul_pow, show c / 2 = (γ / 4) ^ R / (8 * (R.factorial : ℝ)) by dsimp [c]; ring]
      exact (by ring : (ε_reg * (k : ℝ) ^ R) * (R.factorial : ℝ) =
        (ε_reg * (R.factorial : ℝ)) * (k : ℝ) ^ R).trans_lt
        (mul_lt_mul_of_pos_right hε2 (pow_pos hk_pos_r R))
    exact lt_of_mul_lt_mul_right
      (by linarith [mul_le_mul_of_nonneg_right hBadSub hfac_pos.le]) hfac_pos.le
  obtain ⟨B₀, hB₀W, hB₀notBad⟩ : ∃ B₀ ∈ W.powersetCard R, B₀ ∉ BadSub := by
    by_contra! hsub_bad; exact hW_choose_gt.not_ge (card_le_card hsub_bad)
  have hA₀pow : A₀ ∈ Parts.powersetCard R := (mem_filter.mp hA₀Good).1
  have hB₀pow : B₀ ∈ Parts.powersetCard R :=
    mem_powersetCard.mpr ⟨(mem_powersetCard.mp hB₀W).1.trans hWsub, (mem_powersetCard.mp hB₀W).2⟩
  have hB₀Good : B₀ ∈ GoodSub := by
    have hmem := hB₀pow; rw [hpart_sub, mem_union] at hmem; exact hmem.resolve_right hB₀notBad
  exact ⟨A₀, (mem_powersetCard.mp hA₀pow).1, B₀, (mem_powersetCard.mp hB₀pow).1,
    (mem_powersetCard.mp hA₀pow).2, (mem_powersetCard.mp hB₀pow).2,
    hW_disj.mono_right (mem_powersetCard.mp hB₀W).1,
    (mem_filter.mp hA₀Good).2, (mem_filter.mp hB₀Good).2,
    fun x hx y hy ↦ (mem_filter.mp ((mem_powersetCard.mp hB₀W).1 hy)).2 x hx⟩

/-! ### 5. Cluster Deviation Bounds and Main Qualitative Lemma -/

private lemma biUnion_hom_sum_bounds {U W : Type*} [Fintype U] [DecidableEq U]
    [Finite W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (H : SimpleGraph U) [DecidableRel H.Adj] {L q : ℕ} (c : Fin L → Finset W)
    (hdisj : Pairwise fun i j ↦ Disjoint (c i) (c j))
    (hcard_hi : ∀ i, #(c i) ≤ 2 * q) {p ε_reg : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hunif : ∀ i j, i ≠ j → G.IsUniform ε_reg (c i) (c j)) :
    let term : (U → Fin L) → ℝ := fun τ ↦
      (H.partiteCopyCount G (fun u ↦ c (τ u)) : ℝ) -
        p ^ #H.edgeFinset * ∏ u : U, (#(c (τ u)) : ℝ)
    ((hereditaryCountWith .homomorphism G H (univ.biUnion c) : ℝ) -
        p ^ #H.edgeFinset * (#(univ.biUnion c) : ℝ) ^ Fintype.card U =
      (∑ τ ∈ (univ : Finset (U → Fin L)).filter Function.Injective, term τ) +
        (∑ τ ∈ (univ : Finset (U → Fin L)).filter (fun τ ↦ ¬ Function.Injective τ), term τ)) ∧
    (|∑ τ ∈ (univ : Finset (U → Fin L)).filter (fun τ ↦ ¬ Function.Injective τ), term τ| ≤
      (Fintype.card U : ℝ) ^ 2 * (L : ℝ) ^ (Fintype.card U - 1) *
        ((2 : ℝ) ^ Fintype.card U * (q : ℝ) ^ Fintype.card U)) ∧
    (∀ τ : U → Fin L, Function.Injective τ →
      |term τ - ((∏ e ∈ H.edgeFinset, G.pairEdgeDensity (fun u ↦ c (τ u)) e) -
          p ^ #H.edgeFinset) * ∏ u : U, (#(c (τ u)) : ℝ)| ≤
        (#H.edgeFinset : ℝ) * ε_reg * ∏ u : U, (#(c (τ u)) : ℝ)) := by
  intro term; refine ⟨?_, ?_, fun τ hτ ↦ ?_⟩
  · rw [hereditaryCountWith_biUnion_eq_sum_partite G H c hdisj,
      card_biUnion_pow_eq_sum_prod c hdisj, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
    exact (sum_filter_add_sum_filter_not (univ : Finset (U → Fin L)) Function.Injective term).symm
  · set NonInj := (univ : Finset (U → Fin L)).filter fun τ ↦ ¬ Function.Injective τ
    have hterm_le : ∀ τ ∈ NonInj,
        |term τ| ≤ (2 : ℝ) ^ Fintype.card U * (q : ℝ) ^ Fintype.card U := fun τ _ ↦ by
      set Pτ : ℝ := ∏ u : U, (#(c (τ u)) : ℝ)
      have hPτ_nn : 0 ≤ Pτ := prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hcnt_nn : 0 ≤ (H.partiteCopyCount G (fun u ↦ c (τ u)) : ℝ) := Nat.cast_nonneg _
      have hcnt_le : (H.partiteCopyCount G (fun u ↦ c (τ u)) : ℝ) ≤ Pτ := by
        dsimp [Pτ]; rw [← Nat.cast_prod]
        exact Nat.cast_le.mpr (H.partiteCopyCount_le_prod_card G _)
      have hpm_nn : 0 ≤ p ^ #H.edgeFinset * Pτ := mul_nonneg (pow_nonneg hp0 _) hPτ_nn
      have hpm_le : p ^ #H.edgeFinset * Pτ ≤ Pτ :=
        (mul_le_mul_of_nonneg_right (pow_le_one₀ hp0 hp1) hPτ_nn).trans_eq (one_mul _)
      exact (abs_le.mpr ⟨by dsimp [term]; linarith, by dsimp [term]; linarith⟩).trans <|
        (prod_le_prod₀ (g := fun _ ↦ 2 * (q : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
          fun u _ ↦ by exact_mod_cast hcard_hi (τ u)).trans_eq
          (by rw [prod_const, card_univ, mul_pow])
    have hni_card : #NonInj ≤ (Fintype.card U) ^ 2 * L ^ (Fintype.card U - 1) := by
      rw [show NonInj = (Fintype.piFinset fun _ : U ↦ (univ : Finset (Fin L))).filter
        fun τ ↦ ¬ Function.Injective τ by rw [Fintype.piFinset_univ]]
      exact (card_nonInjective_le (U := U) (univ : Finset (Fin L))).trans_eq
        (by rw [card_univ, Fintype.card_fin])
    exact (abs_sum_le_sum_abs _ _).trans <|
      ((sum_le_sum hterm_le).trans_eq (by rw [sum_const, nsmul_eq_mul])).trans <|
        mul_le_mul_of_nonneg_right (by exact_mod_cast hni_card) (by positivity)
  · have hcount := H.abs_partiteCopyCount_sub_le_of_isUniform G (fun u ↦ c (τ u))
      fun u w hadj ↦ hunif _ _ (hτ.ne (H.ne_of_adj hadj))
    rwa [show term τ - ((∏ e ∈ H.edgeFinset, G.pairEdgeDensity (fun u ↦ c (τ u)) e) -
        p ^ #H.edgeFinset) * ∏ u : U, (#(c (τ u)) : ℝ) =
      (H.partiteCopyCount G (fun u ↦ c (τ u)) : ℝ) - (∏ u : U, (#(c (τ u)) : ℝ)) *
        ∏ e ∈ H.edgeFinset, G.pairEdgeDensity (fun u ↦ c (τ u)) e by dsimp [term]; ring]

private lemma bridge_hom_deviation_ge {U W : Type*} [Fintype U] [Finite W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (H : SimpleGraph U) [DecidableRel H.Adj]
    {u₀ w₀ : U} (hadj₀ : H.Adj u₀ w₀) (hr2 : 2 ≤ Fintype.card U) {M q : ℕ}
    (hM : 2 * Fintype.card U ≤ M) (c : Fin (2 * M) → Finset W)
    (hdisj : Pairwise fun i j ↦ Disjoint (c i) (c j))
    (hcard : ∀ i, q ≤ #(c i) ∧ #(c i) ≤ 2 * q)
    {p η₀ θ ε_reg : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hη0 : 0 < η₀) (hηp : η₀ ≤ p) (hη1p : η₀ ≤ 1 - p)
    (hθ0 : 0 ≤ θ) (hpθ0 : 0 ≤ p - θ) (hpθ1 : p + θ ≤ 1) (hε0 : 0 ≤ ε_reg)
    (hunif : ∀ i j, i ≠ j → G.IsUniform ε_reg (c i) (c j))
    (hθε : (4 : ℝ) ^ Fintype.card U * (#H.edgeFinset : ℝ) * (θ + ε_reg) ≤
      ((η₀ / 8) * p ^ (#H.edgeFinset - 1)) / 4)
    (hM_br : (Fintype.card U : ℝ) ^ 2 * (4 : ℝ) ^ Fintype.card U ≤
      (((η₀ / 8) * p ^ (#H.edgeFinset - 1)) / 4) * (M : ℝ))
    (hbr : ((∀ i j, i ≠ j → p - θ ≤ (G.edgeDensity (c i) (c j) : ℝ)) ∧
        (∀ i j, i.1 < M → M ≤ j.1 → p + η₀ / 4 ≤ (G.edgeDensity (c i) (c j) : ℝ))) ∨
      ((∀ i j, i ≠ j → (G.edgeDensity (c i) (c j) : ℝ) ≤ p + θ) ∧
        (∀ i j, i.1 < M → M ≤ j.1 → (G.edgeDensity (c i) (c j) : ℝ) ≤ p - η₀ / 4))) :
    (((η₀ / 8) * p ^ (#H.edgeFinset - 1)) / 2) *
        (M : ℝ) ^ Fintype.card U * (q : ℝ) ^ Fintype.card U ≤
      |(hereditaryCountWith .homomorphism G H (univ.biUnion c) : ℝ) -
        p ^ #H.edgeFinset * (#(univ.biUnion c) : ℝ) ^ Fintype.card U| := by
  classical
  set r := Fintype.card U
  set m := #H.edgeFinset
  have he₀ : s(u₀, w₀) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj₀
  have hm1 : 1 ≤ m := Finset.card_pos.mpr ⟨s(u₀, w₀), he₀⟩
  set Δ : ℝ := (η₀ / 8) * p ^ (m - 1)
  have hΔ_pos : 0 < Δ := mul_pos (div_pos hη0 (by norm_num)) (pow_pos hp0 _)
  have hmθε_le : (m : ℝ) * (θ + ε_reg) ≤ Δ := by
    have h4r : (1 : ℝ) ≤ (4 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    linarith [mul_le_mul_of_nonneg_right h4r (mul_nonneg (Nat.cast_nonneg m)
      (by linarith : 0 ≤ θ + ε_reg))]
  obtain ⟨hsplit, hni_bound, hinj_term⟩ :=
    biUnion_hom_sum_bounds G H c hdisj (fun i ↦ (hcard i).2) hp0.le hp1.le hunif
  let P : (U → Fin (2 * M)) → ℝ := fun τ ↦ ∏ u : U, (#(c (τ u)) : ℝ)
  let D : (U → Fin (2 * M)) → ℝ := fun τ ↦
    ∏ e ∈ H.edgeFinset, G.pairEdgeDensity (fun u ↦ c (τ u)) e
  let term : (U → Fin (2 * M)) → ℝ := fun τ ↦
    (H.partiteCopyCount G (fun u ↦ c (τ u)) : ℝ) - p ^ m * P τ
  set Inj := (univ : Finset (U → Fin (2 * M))).filter Function.Injective
  set Bridge := (univ : Finset (U → Fin (2 * M))).filter
    fun τ ↦ Function.Injective τ ∧ (τ u₀).1 < M ∧ M ≤ (τ w₀).1
  have hBridge_sub : Bridge ⊆ Inj := fun τ hτ ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hτ).2.1⟩
  have hBridge_card : (M : ℝ) ^ r ≤ (#Bridge : ℝ) := by
    exact_mod_cast card_bridge_injective_ge (H.ne_of_adj hadj₀) hr2 hM
  have hRest_card : (#(Inj \ Bridge) : ℝ) ≤ (2 : ℝ) ^ r * (M : ℝ) ^ r := by
    have hle : #(Inj \ Bridge) ≤ (2 * M) ^ r := (card_le_univ _).trans_eq (by simp [r])
    exact (Nat.cast_le (α := ℝ).mpr hle).trans_eq
      (by rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow])
  have hP_nn : ∀ τ, 0 ≤ P τ := fun _ ↦ prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hPτ_bounds : ∀ τ, (q : ℝ) ^ r ≤ P τ ∧ P τ ≤ (2 : ℝ) ^ r * (q : ℝ) ^ r := fun τ ↦
    ⟨(by rw [prod_const, card_univ] : (q : ℝ) ^ r = ∏ _u : U, (q : ℝ)).trans_le
        (prod_le_prod₀ (g := fun u ↦ (#(c (τ u)) : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) fun u _ ↦ Nat.cast_le.mpr (hcard (τ u)).1),
      (prod_le_prod₀ (g := fun _ ↦ 2 * (q : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
        fun u _ ↦ by exact_mod_cast (hcard (τ u)).2).trans_eq
        (by rw [prod_const, card_univ, mul_pow])⟩
  have hrest_cap : (#(Inj \ Bridge) : ℝ) *
      ((m : ℝ) * (θ + ε_reg) * ((2 : ℝ) ^ r * (q : ℝ) ^ r)) ≤
      (Δ / 4) * (M : ℝ) ^ r * (q : ℝ) ^ r := by
    have h24 : (2 : ℝ) ^ r * (2 : ℝ) ^ r = (4 : ℝ) ^ r := by rw [← mul_pow]; norm_num
    calc (#(Inj \ Bridge) : ℝ) * ((m : ℝ) * (θ + ε_reg) * ((2 : ℝ) ^ r * (q : ℝ) ^ r))
        ≤ ((2 : ℝ) ^ r * (M : ℝ) ^ r) *
            ((m : ℝ) * (θ + ε_reg) * ((2 : ℝ) ^ r * (q : ℝ) ^ r)) :=
          mul_le_mul_of_nonneg_right hRest_card (by positivity)
      _ = ((4 : ℝ) ^ r * (m : ℝ) * (θ + ε_reg)) * ((M : ℝ) ^ r * (q : ℝ) ^ r) := by
          rw [← h24]; ring
      _ ≤ (Δ / 4) * (M : ℝ) ^ r * (q : ℝ) ^ r :=
          (mul_le_mul_of_nonneg_right hθε (by positivity)).trans_eq (by ring)
  have hterm_ge : ∀ {τ} {X : ℝ}, Function.Injective τ → X ≤ D τ →
      (X - p ^ m - (m : ℝ) * ε_reg) * P τ ≤ term τ := fun {τ X} hinj hX ↦ by
    have ht : -((m : ℝ) * ε_reg * P τ) ≤ term τ - (D τ - p ^ m) * P τ :=
      (abs_le.mp (hinj_term τ hinj)).1
    have h1 := mul_le_mul_of_nonneg_right (sub_le_sub_right hX (p ^ m)) (hP_nn τ)
    linarith [show (X - p ^ m) * P τ - (m : ℝ) * ε_reg * P τ =
      (X - p ^ m - (m : ℝ) * ε_reg) * P τ by ring]
  have hterm_le : ∀ {τ} {Y : ℝ}, Function.Injective τ → D τ ≤ Y →
      term τ ≤ (Y - p ^ m + (m : ℝ) * ε_reg) * P τ := fun {τ Y} hinj hY ↦ by
    have ht : term τ - (D τ - p ^ m) * P τ ≤ (m : ℝ) * ε_reg * P τ :=
      (abs_le.mp (hinj_term τ hinj)).2
    have h1 := mul_le_mul_of_nonneg_right (sub_le_sub_right hY (p ^ m)) (hP_nn τ)
    linarith [show (Y - p ^ m) * P τ + (m : ℝ) * ε_reg * P τ =
      (Y - p ^ m + (m : ℝ) * ε_reg) * P τ by ring]
  have hpm_eq : p * p ^ (m - 1) = p ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm1]
  have herase_card : #(H.edgeFinset.erase s(u₀, w₀)) = m - 1 := card_erase_of_mem he₀
  have hsub_le : ((m - 1 : ℕ) : ℝ) * θ ≤ (m : ℝ) * θ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le m 1)) hθ0
  have hinj_ge : (3 * Δ / 4) * (M : ℝ) ^ r * (q : ℝ) ^ r ≤ |∑ τ ∈ Inj, term τ| := by
    rw [← sum_sdiff hBridge_sub, add_comm]
    rcases hbr with ⟨hlo_all, hhi_cross⟩ | ⟨hhi_all, hlo_cross⟩
    · have hbr_term : ∀ τ ∈ Bridge, Δ * (q : ℝ) ^ r ≤ term τ := fun τ hτ ↦ by
        rcases (mem_filter.mp hτ).2 with ⟨hinj, huM, hwM⟩
        have hf0 : p + η₀ / 4 ≤ G.pairEdgeDensity (fun u ↦ c (τ u)) s(u₀, w₀) := by
          rw [SimpleGraph.pairEdgeDensity_mk]; exact hhi_cross _ _ huM hwM
        have hf_rest : (p - θ) ^ (m - 1) ≤
            ∏ e ∈ H.edgeFinset.erase s(u₀, w₀), G.pairEdgeDensity (fun u ↦ c (τ u)) e :=
          (by rw [prod_const, herase_card] :
            (p - θ) ^ (m - 1) = ∏ _e ∈ H.edgeFinset.erase s(u₀, w₀), (p - θ)).trans_le
            (prod_le_prod₀ (fun _ _ ↦ hpθ0) fun e he ↦ by
              rcases e with ⟨u, w⟩; rw [SimpleGraph.pairEdgeDensity_mk]
              exact hlo_all _ _ (hinj.ne (H.ne_of_adj
                (SimpleGraph.mem_edgeFinset.mp (mem_erase.mp he).2))))
        have hprod_ge : p ^ m + 2 * Δ - (m : ℝ) * θ ≤ D τ := by
          dsimp only [D]; rw [← mul_prod_erase H.edgeFinset _ he₀]
          have hmul := mul_le_mul hf0 hf_rest (pow_nonneg hpθ0 _) (by linarith)
          have hpow_sub := pow_sub_pow_le hpθ0 (by linarith) hp1.le (m - 1)
          have h1 := mul_le_mul_of_nonneg_left
            (show p ^ (m - 1) - (m : ℝ) * θ ≤ (p - θ) ^ (m - 1) by linarith)
            (by linarith : 0 ≤ p + η₀ / 4)
          have h2 := mul_le_mul_of_nonneg_right (show p + η₀ / 4 ≤ 1 by linarith)
            (mul_nonneg (Nat.cast_nonneg m) hθ0)
          linarith [show (p + η₀ / 4) * (p ^ (m - 1) - (m : ℝ) * θ) =
            p * p ^ (m - 1) + 2 * Δ - (p + η₀ / 4) * ((m : ℝ) * θ) by dsimp [Δ]; ring]
        exact (mul_le_mul_of_nonneg_left (hPτ_bounds τ).1 hΔ_pos.le).trans
          ((mul_le_mul_of_nonneg_right (by linarith) (hP_nn τ)).trans (hterm_ge hinj hprod_ge))
      have hrest_term : ∀ τ ∈ Inj \ Bridge,
          -((m : ℝ) * (θ + ε_reg) * ((2 : ℝ) ^ r * (q : ℝ) ^ r)) ≤ term τ := fun τ hτ ↦ by
        have hinj : Function.Injective τ := (mem_filter.mp (mem_sdiff.mp hτ).1).2
        have hp1' : p ^ m - (m : ℝ) * θ ≤ D τ := by
          have hd : (p - θ) ^ m ≤ D τ :=
            (by rw [prod_const] : (p - θ) ^ m = ∏ _ ∈ H.edgeFinset, (p - θ)).trans_le
              (prod_le_prod₀ (fun _ _ ↦ hpθ0) fun e he ↦ by
                rcases e with ⟨u, w⟩; rw [SimpleGraph.pairEdgeDensity_mk]
                exact hlo_all _ _ (hinj.ne (H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he))))
          linarith [pow_sub_pow_le hpθ0 (by linarith) hp1.le m]
        have h2 := mul_le_mul_of_nonneg_left (hPτ_bounds τ).2
          (mul_nonneg (Nat.cast_nonneg m) (by linarith : 0 ≤ θ + ε_reg))
        have h3 := mul_le_mul_of_nonneg_right
          (by linarith : -((m : ℝ) * (θ + ε_reg)) ≤ p ^ m - (m : ℝ) * θ - p ^ m - (m : ℝ) * ε_reg)
          (hP_nn τ)
        linarith [hterm_ge hinj hp1', show -((m : ℝ) * (θ + ε_reg)) * P τ =
          -((m : ℝ) * (θ + ε_reg) * P τ) by ring]
      have hsum_br : (M : ℝ) ^ r * (Δ * (q : ℝ) ^ r) ≤ ∑ τ ∈ Bridge, term τ :=
        (mul_le_mul_of_nonneg_right hBridge_card (by positivity)).trans
          ((by rw [sum_const, nsmul_eq_mul] :
            (#Bridge : ℝ) * (Δ * (q : ℝ) ^ r) = ∑ _τ ∈ Bridge, (Δ * (q : ℝ) ^ r)).trans_le
            (sum_le_sum hbr_term))
      have hsum_rest : -((Δ / 4) * (M : ℝ) ^ r * (q : ℝ) ^ r) ≤ ∑ τ ∈ Inj \ Bridge, term τ := by
        let bound := (m : ℝ) * (θ + ε_reg) * ((2 : ℝ) ^ r * (q : ℝ) ^ r)
        have h1 : -((#(Inj \ Bridge) : ℝ) * bound) ≤ ∑ τ ∈ Inj \ Bridge, term τ :=
          (by rw [sum_const, nsmul_eq_mul]; ring :
            -((#(Inj \ Bridge) : ℝ) * bound) = ∑ _τ ∈ Inj \ Bridge, (-bound)).trans_le
            (sum_le_sum hrest_term)
        linarith
      linarith [le_abs_self (∑ τ ∈ Bridge, term τ + ∑ τ ∈ Inj \ Bridge, term τ)]
    · have hbr_term : ∀ τ ∈ Bridge, term τ ≤ -(Δ * (q : ℝ) ^ r) := fun τ hτ ↦ by
        rcases (mem_filter.mp hτ).2 with ⟨hinj, huM, hwM⟩
        have hf0 : G.pairEdgeDensity (fun u ↦ c (τ u)) s(u₀, w₀) ≤ p - η₀ / 4 := by
          rw [SimpleGraph.pairEdgeDensity_mk]; exact hlo_cross _ _ huM hwM
        have hf_rest_nn : 0 ≤
            ∏ e ∈ H.edgeFinset.erase s(u₀, w₀), G.pairEdgeDensity (fun u ↦ c (τ u)) e :=
          prod_nonneg fun e _ ↦ G.pairEdgeDensity_nonneg _ e
        have hf_rest :
            ∏ e ∈ H.edgeFinset.erase s(u₀, w₀), G.pairEdgeDensity (fun u ↦ c (τ u)) e ≤
              (p + θ) ^ (m - 1) :=
          (prod_le_prod₀ (g := fun _ ↦ p + θ) (fun e _ ↦ G.pairEdgeDensity_nonneg _ e)
            fun e he ↦ by
              rcases e with ⟨u, w⟩; rw [SimpleGraph.pairEdgeDensity_mk]
              exact hhi_all _ _ (hinj.ne (H.ne_of_adj
                (SimpleGraph.mem_edgeFinset.mp (mem_erase.mp he).2)))).trans_eq
            (by rw [prod_const, herase_card])
        have hprod_le : D τ ≤ p ^ m - 2 * Δ + (m : ℝ) * θ := by
          dsimp only [D]; rw [← mul_prod_erase H.edgeFinset _ he₀]
          have hmul := mul_le_mul hf0 hf_rest hf_rest_nn (by linarith)
          have hpow_sub := pow_sub_pow_le hp0.le (by linarith) hpθ1 (m - 1)
          have h1 := mul_le_mul_of_nonneg_left
            (show (p + θ) ^ (m - 1) ≤ p ^ (m - 1) + (m : ℝ) * θ by linarith)
            (by linarith : 0 ≤ p - η₀ / 4)
          have h2 := mul_le_mul_of_nonneg_right (show p - η₀ / 4 ≤ 1 by linarith)
            (mul_nonneg (Nat.cast_nonneg m) hθ0)
          linarith [show (p - η₀ / 4) * (p ^ (m - 1) + (m : ℝ) * θ) =
            p * p ^ (m - 1) - 2 * Δ + (p - η₀ / 4) * ((m : ℝ) * θ) by dsimp [Δ]; ring]
        have h1 := (hterm_le hinj hprod_le).trans
          (mul_le_mul_of_nonneg_right (by linarith :
            p ^ m - 2 * Δ + (m : ℝ) * θ - p ^ m + (m : ℝ) * ε_reg ≤ -Δ) (hP_nn τ))
        linarith [mul_le_mul_of_nonneg_left (hPτ_bounds τ).1 hΔ_pos.le]
      have hrest_term : ∀ τ ∈ Inj \ Bridge,
          term τ ≤ (m : ℝ) * (θ + ε_reg) * ((2 : ℝ) ^ r * (q : ℝ) ^ r) := fun τ hτ ↦ by
        have hinj : Function.Injective τ := (mem_filter.mp (mem_sdiff.mp hτ).1).2
        have hp1' : D τ ≤ p ^ m + (m : ℝ) * θ := by
          have hd : D τ ≤ (p + θ) ^ m :=
            (prod_le_prod₀ (g := fun _ ↦ p + θ) (fun e _ ↦ G.pairEdgeDensity_nonneg _ e)
              fun e he ↦ by
                rcases e with ⟨u, w⟩; rw [SimpleGraph.pairEdgeDensity_mk]
                exact hhi_all _ _ (hinj.ne
                  (H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)))).trans_eq
              (by rw [prod_const])
          linarith [pow_sub_pow_le hp0.le (by linarith) hpθ1 m]
        have h1 := (hterm_le hinj hp1').trans
          (mul_le_mul_of_nonneg_right (by linarith :
            p ^ m + (m : ℝ) * θ - p ^ m + (m : ℝ) * ε_reg ≤ (m : ℝ) * (θ + ε_reg)) (hP_nn τ))
        exact h1.trans (mul_le_mul_of_nonneg_left (hPτ_bounds τ).2
          (mul_nonneg (Nat.cast_nonneg m) (by linarith)))
      have hsum_br : ∑ τ ∈ Bridge, term τ ≤ -((M : ℝ) ^ r * (Δ * (q : ℝ) ^ r)) := by
        have h1 : ∑ τ ∈ Bridge, term τ ≤ -((#Bridge : ℝ) * (Δ * (q : ℝ) ^ r)) :=
          (sum_le_sum hbr_term).trans_eq (by rw [sum_const, nsmul_eq_mul]; ring)
        linarith [mul_le_mul_of_nonneg_right hBridge_card (by positivity : 0 ≤ Δ * (q : ℝ) ^ r)]
      have hsum_rest : ∑ τ ∈ Inj \ Bridge, term τ ≤ (Δ / 4) * (M : ℝ) ^ r * (q : ℝ) ^ r :=
        ((sum_le_sum hrest_term).trans_eq (by rw [sum_const, nsmul_eq_mul])).trans hrest_cap
      linarith [neg_le_abs (∑ τ ∈ Bridge, term τ + ∑ τ ∈ Inj \ Bridge, term τ)]
  have hni_le : |∑ τ ∈ (univ : Finset (U → Fin (2 * M))).filter (fun τ ↦ ¬ Function.Injective τ),
      term τ| ≤ (Δ / 4) * (M : ℝ) ^ r * (q : ℝ) ^ r := by
    have hpowM : (M : ℝ) * (M : ℝ) ^ (r - 1) = (M : ℝ) ^ r := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
    have h24 : (2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ r ≤ (4 : ℝ) ^ r :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le r 1))
        (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)
    refine hni_bound.trans ?_
    calc (r : ℝ) ^ 2 * ((2 * M : ℕ) : ℝ) ^ (r - 1) * ((2 : ℝ) ^ r * (q : ℝ) ^ r)
        = (r : ℝ) ^ 2 * ((2 : ℝ) ^ (r - 1) * (2 : ℝ) ^ r) *
            ((M : ℝ) ^ (r - 1) * (q : ℝ) ^ r) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]; ring
      _ ≤ (r : ℝ) ^ 2 * (4 : ℝ) ^ r * ((M : ℝ) ^ (r - 1) * (q : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h24 (by positivity)) (by positivity)
      _ ≤ ((Δ / 4) * (M : ℝ)) * ((M : ℝ) ^ (r - 1) * (q : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_right hM_br (by positivity)
      _ = (Δ / 4) * (M : ℝ) ^ r * (q : ℝ) ^ r := by rw [← hpowM]; ring
  set S_inj := ∑ τ ∈ Inj, term τ
  set S_ni := ∑ τ ∈ (univ : Finset (U → Fin (2 * M))).filter (fun τ ↦ ¬ Function.Injective τ),
    term τ
  have htri := abs_add_le (S_inj + S_ni) (-S_ni)
  rw [add_neg_cancel_right, abs_neg] at htri
  rw [hsplit]; linarith

private lemma equipartition_many_deviant_pairs {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (P : Finpartition (univ : Finset W))
    (hP_eq : P.IsEquipartition) {p η₀ ε_reg : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hP_unif : P.IsUniform G ε_reg) (hq1 : 1 ≤ Fintype.card W / #P.parts)
    (hη0 : 0 < η₀) (hε0 : 0 ≤ ε_reg)
    (hks : 3 * (#P.parts : ℝ) ≤ (η₀ / 2) * (Fintype.card W : ℝ))
    (hkl : (1 : ℝ) ≤ (η₀ / 16) * (#P.parts : ℝ)) (hε_η : ε_reg ≤ η₀ / 16) :
    ((p + η₀) * (Fintype.card W : ℝ) ^ 2 < (edgePairCount G univ univ : ℝ) →
      (η₀ / 8) * (#P.parts : ℝ) ^ 2 ≤
        (#((P.parts ×ˢ P.parts).filter fun uv ↦
          uv.1 ≠ uv.2 ∧ G.IsUniform ε_reg uv.1 uv.2 ∧
            p + η₀ / 4 ≤ (G.edgeDensity uv.1 uv.2 : ℝ)) : ℝ)) ∧
    ((edgePairCount G univ univ : ℝ) < (p - η₀) * (Fintype.card W : ℝ) ^ 2 →
      (η₀ / 8) * (#P.parts : ℝ) ^ 2 ≤
        (#((P.parts ×ˢ P.parts).filter fun uv ↦
          uv.1 ≠ uv.2 ∧ G.IsUniform ε_reg uv.1 uv.2 ∧
            (G.edgeDensity uv.1 uv.2 : ℝ) ≤ p - η₀ / 4) : ℝ)) := by
  let s := Fintype.card W
  let k := #P.parts
  let q := s / k
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by nlinarith
  have hk_pos : 0 < k := Nat.cast_pos.mp hk_rpos
  have hs_pos : 0 < s := by
    have h1 : k * 1 ≤ k * (s / k) := Nat.mul_le_mul_left k hq1
    have h2 : k * (s / k) ≤ s := Nat.mul_div_le s k; omega
  have hs_rpos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have he_part : edgePairCount G univ univ =
      ∑ uv ∈ P.parts ×ˢ P.parts, #(G.interedges uv.1 uv.2) := by
    rw [edgePairCount_def, Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (Rel.interedges G.Adj univ univ)
        (fun x ↦ by simp [Rel.mem_interedges_iff])]
    exact Rel.card_interedges_finpartition G.Adj P P
  let Sd : ℝ := ∑ uv ∈ P.parts ×ˢ P.parts, (G.edgeDensity uv.1 uv.2 : ℝ)
  have hSd_nn : 0 ≤ Sd :=
    sum_nonneg fun uv _ ↦ Rat.cast_nonneg.mpr (G.edgeDensity_nonneg uv.1 uv.2)
  have hSd_le : Sd ≤ (k : ℝ) ^ 2 :=
    (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun uv _ ↦ by
      exact_mod_cast G.edgeDensity_le_one uv.1 uv.2).trans_eq (by simp [k, sq])
  have hcard_p : ∀ X ∈ P.parts, (q : ℝ) ≤ #X ∧ (#X : ℝ) ≤ (q : ℝ) + 1 ∧ (#X : ℝ) ≠ 0 :=
    fun X hX ↦ by
      have hlo : q ≤ #X := by simpa [s, k, q] using hP_eq.average_le_card_part hX
      have hhi : #X ≤ q + 1 := by simpa [s, k, q] using hP_eq.card_part_le_average_add_one hX
      exact ⟨Nat.cast_le.mpr hlo, by exact_mod_cast hhi,
        Nat.cast_ne_zero.mpr (lt_of_lt_of_le Nat.zero_lt_one (hq1.trans hlo)).ne'⟩
  have hpart_bounds : ∀ uv ∈ P.parts ×ˢ P.parts,
      (G.edgeDensity uv.1 uv.2 : ℝ) * (q : ℝ) ^ 2 ≤ (#(G.interedges uv.1 uv.2) : ℝ) ∧
        (#(G.interedges uv.1 uv.2) : ℝ) ≤
          (G.edgeDensity uv.1 uv.2 : ℝ) * (q : ℝ) ^ 2 + 3 * (q : ℝ) := fun uv huv ↦ by
    rcases mem_product.mp huv with ⟨hu, hv⟩
    rcases hcard_p uv.1 hu with ⟨h1, h3, hu_ne⟩
    rcases hcard_p uv.2 hv with ⟨h2, h4, hv_ne⟩
    have hden_eq : (#(G.interedges uv.1 uv.2) : ℝ) =
        (G.edgeDensity uv.1 uv.2 : ℝ) * ((#(uv.1) : ℝ) * (#(uv.2) : ℝ)) := by
      rw [SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_natCast, div_mul_cancel₀ _ (mul_ne_zero hu_ne hv_ne)]
    have hd_nn : 0 ≤ (G.edgeDensity uv.1 uv.2 : ℝ) :=
      Rat.cast_nonneg.mpr (G.edgeDensity_nonneg uv.1 uv.2)
    have hd_le1 : (G.edgeDensity uv.1 uv.2 : ℝ) ≤ 1 := by
      exact_mod_cast G.edgeDensity_le_one uv.1 uv.2
    have hq_r1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq1
    have hhi_mul := mul_le_mul_of_nonneg_left
      (by nlinarith : (#(uv.1) : ℝ) * (#(uv.2) : ℝ) ≤ (q : ℝ) ^ 2 + 3 * (q : ℝ)) hd_nn
    have h3q := mul_le_mul_of_nonneg_right hd_le1 (by positivity : 0 ≤ 3 * (q : ℝ))
    rw [hden_eq]; exact ⟨mul_le_mul_of_nonneg_left (by nlinarith) hd_nn, by linarith⟩
  have hkq_le : (k : ℝ) * (q : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.mul_div_le s k
  have hs_le_kqk : (s : ℝ) ≤ (k : ℝ) * (q : ℝ) + (k : ℝ) := by
    have := Nat.mod_lt s hk_pos; have := Nat.div_add_mod s k
    exact_mod_cast (show s ≤ k * (s / k) + k by omega)
  have hk_le_s : (k : ℝ) ≤ (s : ℝ) := by
    have : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq1; nlinarith
  have hs_sq_le : (s : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * (q : ℝ) ^ 2 + 3 * (k : ℝ) * (s : ℝ) := by nlinarith
  have hkq_sq_le : (k : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := by nlinarith
  have hdiag_le :
      (#((P.parts ×ˢ P.parts).filter fun uv ↦ uv.1 = uv.2) : ℝ) ≤ (η₀ / 16) * (k : ℝ) ^ 2 := by
    have hsub : ((P.parts ×ˢ P.parts).filter fun uv ↦ uv.1 = uv.2) ⊆
        P.parts.image (fun x ↦ (x, x)) := fun ⟨x, y⟩ hxy ↦ by
      rcases mem_filter.mp hxy with ⟨hmem, heq⟩
      dsimp only at heq; subst heq; exact mem_image.mpr ⟨x, (mem_product.mp hmem).1, rfl⟩
    have hc : (#((P.parts ×ˢ P.parts).filter fun uv ↦ uv.1 = uv.2) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_image_le
    nlinarith
  have hnonunif_le :
      (#((P.parts ×ˢ P.parts).filter fun uv ↦ uv ∈ P.nonUniforms G ε_reg) : ℝ) ≤
        (η₀ / 16) * (k : ℝ) ^ 2 := by
    have h1 : (#((P.parts ×ˢ P.parts).filter fun uv ↦ uv ∈ P.nonUniforms G ε_reg) : ℝ) ≤
        (#(P.nonUniforms G ε_reg) : ℝ) :=
      Nat.cast_le.mpr (card_le_card fun _ h ↦ (mem_filter.mp h).2)
    have h2 : ((k * (k - 1) : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast (show k * (k - 1) ≤ k ^ 2 by
        rw [sq]; exact Nat.mul_le_mul_left k (Nat.sub_le k 1))
    exact (h1.trans (hP_unif.trans ((mul_le_mul_of_nonneg_right h2 hε0).trans_eq
      (mul_comm _ _)))).trans (mul_le_mul_of_nonneg_right hε_η (by positivity))
  have he_lo : (q : ℝ) ^ 2 * Sd ≤ (edgePairCount G univ univ : ℝ) := by
    rw [he_part, Nat.cast_sum, mul_comm, sum_mul]
    exact sum_le_sum fun uv huv ↦ (hpart_bounds uv huv).1
  have he_hi :
      (edgePairCount G univ univ : ℝ) ≤ (q : ℝ) ^ 2 * Sd + (k : ℝ) ^ 2 * (3 * (q : ℝ)) := by
    rw [he_part, Nat.cast_sum]
    exact (sum_le_sum fun uv huv ↦ (hpart_bounds uv huv).2).trans_eq (by
      rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul]; simp [Sd, k, sq, mul_comm])
  have hcard_sq : ((#P.parts * #P.parts : ℕ) : ℝ) = (k : ℝ) ^ 2 := by rw [Nat.cast_mul, sq]
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
  · have hSd_gt : (p + η₀ / 2) * (k : ℝ) ^ 2 < Sd := by
      have h1 := mul_lt_mul_of_pos_left (hgt.trans_le he_hi) (pow_pos hk_rpos 2)
      have h2 : (k : ℝ) ^ 2 * ((q : ℝ) ^ 2 * Sd) ≤ (s : ℝ) ^ 2 * Sd :=
        (by ring : (k : ℝ) ^ 2 * ((q : ℝ) ^ 2 * Sd) = ((k : ℝ) ^ 2 * (q : ℝ) ^ 2) * Sd).trans_le
          (mul_le_mul_of_nonneg_right hkq_sq_le hSd_nn)
      have h3 : (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 * (3 * (q : ℝ))) ≤
          (k : ℝ) ^ 2 * ((η₀ / 2) * (s : ℝ) ^ 2) := by
        have hm := mul_le_mul hks hkq_le (by positivity) (by positivity)
        exact (by ring : (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 * (3 * (q : ℝ))) =
          (k : ℝ) ^ 2 * ((3 * (k : ℝ)) * ((k : ℝ) * (q : ℝ)))).trans_le
          ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring))
      nlinarith [pow_pos hs_rpos 2]
    let Bplus : Finset W × Finset W → Prop := fun uv ↦
      uv.1 ≠ uv.2 ∧ G.IsUniform ε_reg uv.1 uv.2 ∧ p + η₀ / 4 ≤ (G.edgeDensity uv.1 uv.2 : ℝ)
    have hpt : ∀ uv ∈ P.parts ×ˢ P.parts, (G.edgeDensity uv.1 uv.2 : ℝ) ≤ (p + η₀ / 4) +
        (if uv.1 = uv.2 then 1 else 0) + (if uv ∈ P.nonUniforms G ε_reg then 1 else 0) +
        (if Bplus uv then 1 else 0) := fun ⟨x, y⟩ huv ↦ by
      rcases mem_product.mp huv with ⟨hu, hv⟩
      have hd1 : (G.edgeDensity x y : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one x y
      have i1 : 0 ≤ (if (x, y) ∈ P.nonUniforms G ε_reg then (1 : ℝ) else 0) :=
        ite_nonneg zero_le_one le_rfl
      have i2 : 0 ≤ (if Bplus (x, y) then (1 : ℝ) else 0) := ite_nonneg zero_le_one le_rfl
      by_cases heq : x = y
      · subst heq; simp only [↓reduceIte] at i1 i2 ⊢; linarith
      · by_cases hun : G.IsUniform ε_reg x y
        · by_cases hden : p + η₀ / 4 ≤ (G.edgeDensity x y : ℝ)
          · have hBp : Bplus (x, y) := ⟨heq, hun, hden⟩
            simp only [heq, hBp, ↓reduceIte] at i1 ⊢; linarith
          · simp only [heq, ↓reduceIte] at i1 i2 ⊢; linarith
        · have hmem : (x, y) ∈ P.nonUniforms G ε_reg :=
            (P.mk_mem_nonUniforms G).mpr ⟨hu, hv, heq, hun⟩
          simp only [heq, hmem, ↓reduceIte] at i2 ⊢; linarith
    have hsum_pt := sum_le_sum hpt
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_boole, card_product, hcard_sq]
      at hsum_pt
    linarith
  · have hSd_lt : Sd < (p - η₀ / 2) * (k : ℝ) ^ 2 := by
      have h1 := mul_lt_mul_of_pos_left (he_lo.trans_lt hlt) (pow_pos hk_rpos 2)
      have h2 : (s : ℝ) ^ 2 * Sd - (3 * (k : ℝ) * (s : ℝ)) * (k : ℝ) ^ 2 ≤
          ((k : ℝ) ^ 2 * (q : ℝ) ^ 2) * Sd := by
        linarith [mul_le_mul_of_nonneg_right hs_sq_le hSd_nn,
          mul_le_mul_of_nonneg_left hSd_le (by positivity : 0 ≤ 3 * (k : ℝ) * (s : ℝ))]
      have h3 : (3 * (k : ℝ) * (s : ℝ)) * (k : ℝ) ^ 2 ≤
          ((η₀ / 2) * (s : ℝ) ^ 2) * (k : ℝ) ^ 2 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hks hs_rpos.le)
          (by positivity)).trans_eq (by ring)
      nlinarith [pow_pos hs_rpos 2]
    let Bminus : Finset W × Finset W → Prop := fun uv ↦
      uv.1 ≠ uv.2 ∧ G.IsUniform ε_reg uv.1 uv.2 ∧ (G.edgeDensity uv.1 uv.2 : ℝ) ≤ p - η₀ / 4
    have hpt : ∀ uv ∈ P.parts ×ˢ P.parts, (p - η₀ / 4) -
        (if uv.1 = uv.2 then 1 else 0) - (if uv ∈ P.nonUniforms G ε_reg then 1 else 0) -
        (if Bminus uv then 1 else 0) ≤ (G.edgeDensity uv.1 uv.2 : ℝ) := fun ⟨x, y⟩ huv ↦ by
      rcases mem_product.mp huv with ⟨hu, hv⟩
      have hd0 : 0 ≤ (G.edgeDensity x y : ℝ) := Rat.cast_nonneg.mpr (G.edgeDensity_nonneg x y)
      have i1 : 0 ≤ (if (x, y) ∈ P.nonUniforms G ε_reg then (1 : ℝ) else 0) :=
        ite_nonneg zero_le_one le_rfl
      have i2 : 0 ≤ (if Bminus (x, y) then (1 : ℝ) else 0) := ite_nonneg zero_le_one le_rfl
      by_cases heq : x = y
      · subst heq; simp only [↓reduceIte] at i1 i2 ⊢; linarith
      · by_cases hun : G.IsUniform ε_reg x y
        · by_cases hden : (G.edgeDensity x y : ℝ) ≤ p - η₀ / 4
          · have hBm : Bminus (x, y) := ⟨heq, hun, hden⟩
            simp only [heq, hBm, ↓reduceIte] at i1 ⊢; linarith
          · have hnu : (x, y) ∉ P.nonUniforms G ε_reg := fun hm ↦
              ((P.mk_mem_nonUniforms G).mp hm).2.2.2 hun
            have hnb : ¬ Bminus (x, y) := fun hb ↦ hden hb.2.2
            simp only [heq, hnu, hnb, ↓reduceIte]; linarith
        · have hmem : (x, y) ∈ P.nonUniforms G ε_reg :=
            (P.mk_mem_nonUniforms G).mpr ⟨hu, hv, heq, hun⟩
          simp only [heq, hmem, ↓reduceIte] at i2 ⊢; linarith
    have hsum_pt := sum_le_sum hpt
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_boole, card_product, hcard_sq]
      at hsum_pt
    linarith

universe u v

private lemma global_density_of_hom_hereditary {U : Type u} [Fintype U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∃ δ₁ > (0 : ℝ), ∃ N₁ ≥ (1 : ℕ),
      ∀ {W : Type v} [Fintype W] (G : SimpleGraph W),
        N₁ ≤ Fintype.card W →
        HereditaryCountPropWith .homomorphism H p δ₁ G →
        |(edgePairCount G univ univ : ℝ) - p * (Fintype.card W : ℝ) ^ 2| ≤
          η * (Fintype.card W : ℝ) ^ 2 := by
  obtain ⟨⟨u₀, w₀⟩, he₀⟩ := hH
  have hadj₀ : H.Adj u₀ w₀ := SimpleGraph.mem_edgeFinset.mp he₀
  have hr2 : 2 ≤ Fintype.card U := two_le_card_of_edgeFinset_nonempty ⟨s(u₀, w₀), he₀⟩
  have hm1 : 1 ≤ #H.edgeFinset := Finset.card_pos.mpr ⟨s(u₀, w₀), he₀⟩
  set r := Fintype.card U
  set m := #H.edgeFinset
  rcases hp with ⟨hp0, hp1⟩
  obtain ⟨η₀, hη0, hη_le, hηp, hη1p⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ η ∧ η₀ ≤ p ∧ η₀ ≤ 1 - p :=
    ⟨min η (min p (1 - p)), lt_min hη (lt_min hp0 (sub_pos.mpr hp1)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hΔ0 : 0 < (η₀ / 8) * p ^ (m - 1) := mul_pos (div_pos hη0 (by norm_num)) (pow_pos hp0 _)
  obtain ⟨θ, hθ0, h4θp, h4θ1p, hθ_Δ⟩ : ∃ θ : ℝ, 0 < θ ∧ 4 * θ ≤ p ∧ 4 * θ ≤ 1 - p ∧
      (4 : ℝ) ^ r * (m : ℝ) * θ ≤ ((η₀ / 8) * p ^ (m - 1)) / 8 := by
    let θ₀ : ℝ := min (min (p / 4) ((1 - p) / 4))
      (((η₀ / 8) * p ^ (m - 1)) / (8 * (4 : ℝ) ^ r * (m : ℝ)))
    refine ⟨θ₀, lt_min (lt_min (div_pos hp0 (by norm_num))
      (div_pos (sub_pos.mpr hp1) (by norm_num))) (div_pos hΔ0 (by positivity)), ?_, ?_, ?_⟩
    · have h : θ₀ ≤ p / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
    · have h : θ₀ ≤ (1 - p) / 4 := (min_le_left _ _).trans (min_le_right _ _); linarith
    · have h : θ₀ ≤ ((η₀ / 8) * p ^ (m - 1)) / (8 * (4 : ℝ) ^ r * (m : ℝ)) := min_le_right _ _
      linarith [(le_div_iff₀ (by positivity : 0 < 8 * (4 : ℝ) ^ r * (m : ℝ))).mp h]
  have hΔ_cl0 : 0 < ((4 * θ) / 8) * p ^ (m - 1) :=
    mul_pos (div_pos (mul_pos (by norm_num) hθ0) (by norm_num)) (pow_pos hp0 _)
  obtain ⟨Δ_min, hΔ_min0, hΔ_min1, hΔ_min2⟩ : ∃ Δ_min : ℝ, 0 < Δ_min ∧
      Δ_min ≤ ((η₀ / 8) * p ^ (m - 1)) / 2 ∧ Δ_min ≤ (((4 * θ) / 8) * p ^ (m - 1)) / 2 :=
    ⟨min (((η₀ / 8) * p ^ (m - 1)) / 2) ((((4 * θ) / 8) * p ^ (m - 1)) / 2),
      lt_min (half_pos hΔ0) (half_pos hΔ_cl0), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨M, hM_2r, hM_pos, hM_min⟩ : ∃ M : ℕ, 2 * r ≤ M ∧ 0 < M ∧
      (r : ℝ) ^ 2 * (4 : ℝ) ^ r ≤ (Δ_min / 2) * (M : ℝ) := by
    let M₀ : ℕ := max (2 * r) (Nat.ceil ((r : ℝ) ^ 2 * (4 : ℝ) ^ r / (Δ_min / 2)))
    have hc : (r : ℝ) ^ 2 * (4 : ℝ) ^ r / (Δ_min / 2) ≤ (M₀ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right (2 * r) _))
    exact ⟨M₀, le_max_left _ _, by omega,
      ((div_le_iff₀ (half_pos hΔ_min0)).mp hc).trans_eq (mul_comm _ _)⟩
  obtain ⟨R, hR1, hR_ram⟩ : ∃ R : ℕ, 1 ≤ R ∧
      SimpleGraph.multicolorCliqueRamsey ![2 * M, 2 * M, 2 * M] ≤ R :=
    ⟨max 1 (SimpleGraph.multicolorCliqueRamsey ![2 * M, 2 * M, 2 * M]),
      le_max_left _ _, le_max_right _ _⟩
  have hRfac_pos : (0 : ℝ) < (R.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos R)
  obtain ⟨ε_reg, hε_reg0, hε_η, hε_Δ, hε1, hε2⟩ : ∃ ε_reg : ℝ, 0 < ε_reg ∧ ε_reg ≤ η₀ / 16 ∧
      (4 : ℝ) ^ r * (m : ℝ) * ε_reg ≤ Δ_min / 4 ∧
      ε_reg * (R.factorial : ℝ) ≤ ((η₀ / 8) / 4) ^ R / 4 ∧
      ε_reg * (R.factorial : ℝ) < (((η₀ / 8) / 4) ^ R / (8 * (R.factorial : ℝ))) ^ R := by
    let c1 : ℝ := ((η₀ / 8) / 4) ^ R / (4 * (R.factorial : ℝ))
    let c2 : ℝ := (((η₀ / 8) / 4) ^ R / (8 * (R.factorial : ℝ))) ^ R
    have hc1 : 0 < c1 := div_pos (pow_pos (div_pos (div_pos hη0 (by norm_num)) (by norm_num)) R)
      (by positivity)
    have hc2 : 0 < c2 := pow_pos
      (div_pos (pow_pos (div_pos (div_pos hη0 (by norm_num)) (by norm_num)) R) (by positivity)) R
    let ε₀ : ℝ := min (min (η₀ / 16) (Δ_min / (4 * (4 : ℝ) ^ r * (m : ℝ))))
      (min c1 (c2 / (2 * (R.factorial : ℝ))))
    refine ⟨ε₀, lt_min (lt_min (div_pos hη0 (by norm_num)) (div_pos hΔ_min0 (by positivity)))
      (lt_min hc1 (div_pos hc2 (by positivity))),
      (min_le_left _ _).trans (min_le_left _ _), ?_, ?_, ?_⟩
    · have hle : ε₀ ≤ Δ_min / (4 * (4 : ℝ) ^ r * (m : ℝ)) :=
        (min_le_left _ _).trans (min_le_right _ _)
      linarith [(le_div_iff₀ (by positivity : 0 < 4 * (4 : ℝ) ^ r * (m : ℝ))).mp hle]
    · have hle : ε₀ ≤ c1 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [(le_div_iff₀ (by positivity : 0 < 4 * (R.factorial : ℝ))).mp hle]
    · have hle : ε₀ ≤ c2 / (2 * (R.factorial : ℝ)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith [(le_div_iff₀ (by positivity : 0 < 2 * (R.factorial : ℝ))).mp hle]
  obtain ⟨l, hl1, hl_η, hl_R⟩ : ∃ l : ℕ, 1 ≤ l ∧ 16 / η₀ ≤ (l : ℝ) ∧
      2 * (R : ℝ) / (((η₀ / 8) / 4) ^ R / (4 * (R.factorial : ℝ))) ≤ (l : ℝ) := by
    let x1 : ℝ := 16 / η₀
    let x2 : ℝ := 2 * (R : ℝ) / (((η₀ / 8) / 4) ^ R / (4 * (R.factorial : ℝ)))
    let l₀ : ℕ := max 1 (Nat.ceil (max x1 x2))
    have hc : max x1 x2 ≤ (l₀ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    exact ⟨l₀, le_max_left _ _, (le_max_left _ _).trans hc, (le_max_right _ _).trans hc⟩
  obtain ⟨K_max, hK_pos, hK_bound⟩ : ∃ K_max : ℕ, 0 < K_max ∧
      SzemerediRegularity.bound ε_reg l ≤ K_max :=
    ⟨max 1 (SzemerediRegularity.bound ε_reg l),
      lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), le_max_right _ _⟩
  obtain ⟨δ₁, hδ₁0, hδ₁_eq⟩ : ∃ δ₁ : ℝ, 0 < δ₁ ∧
      δ₁ * (2 * (K_max : ℝ)) ^ r = (Δ_min * (M : ℝ) ^ r) / 2 := by
    have h2K_pos : 0 < (2 * (K_max : ℝ)) ^ r :=
      pow_pos (mul_pos two_pos (Nat.cast_pos.mpr hK_pos)) r
    refine ⟨(Δ_min * (M : ℝ) ^ r / 2) / (2 * (K_max : ℝ)) ^ r,
      div_pos (half_pos (mul_pos hΔ_min0 (pow_pos (Nat.cast_pos.mpr hM_pos) r))) h2K_pos,
      div_mul_cancel₀ _ h2K_pos.ne'⟩
  obtain ⟨N₁, hN₁_1, hN₁_l, hN₁_2K, hN₁_ks⟩ : ∃ N₁ : ℕ, 1 ≤ N₁ ∧ l ≤ N₁ ∧ 2 * K_max ≤ N₁ ∧
      6 * (K_max : ℝ) ≤ η₀ * (N₁ : ℝ) := by
    let N₀ : ℕ := max (max 1 l) (max (2 * K_max) (Nat.ceil (6 * (K_max : ℝ) / η₀)))
    have hc : 6 * (K_max : ℝ) / η₀ ≤ (N₀ : ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
    exact ⟨N₀, (le_max_left 1 l).trans (le_max_left _ _),
      (le_max_right 1 l).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _),
      ((div_le_iff₀ hη0).mp hc).trans_eq (mul_comm _ _)⟩
  refine ⟨δ₁, hδ₁0, N₁, hN₁_1, fun {W} _ G hs hP ↦ ?_⟩
  classical
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hη_le (sq_nonneg _))
  by_contra! hbad
  set s := Fintype.card W
  have hl_s : l ≤ s := hN₁_l.trans hs
  obtain ⟨P, hP_eq, hl_k, hk_b, hP_unif⟩ := szemeredi_regularity G hε_reg0 hl_s
  set k := #P.parts
  set q := s / k
  have hk1 : 1 ≤ k := hl1.trans hl_k
  have hk_K : k ≤ K_max := hk_b.trans hK_bound
  have h2K_s : 2 * K_max ≤ s := hN₁_2K.trans hs
  have hq1 : 1 ≤ q := Nat.div_pos (by omega) hk1
  have hks : 3 * (k : ℝ) ≤ (η₀ / 2) * (s : ℝ) := by
    have hs_ge : η₀ * (N₁ : ℝ) ≤ η₀ * (s : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) hη0.le
    linarith [hN₁_ks, Nat.cast_le (α := ℝ).mpr hk_K]
  have hkl : (1 : ℝ) ≤ (η₀ / 16) * (k : ℝ) := by
    have hl_le_k : (l : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hl_k
    linarith [(div_le_iff₀ hη0).mp (hl_η.trans hl_le_k)]
  have hRk : 2 * (R : ℝ) / (((η₀ / 8) / 4) ^ R / (4 * (R.factorial : ℝ))) ≤ (k : ℝ) :=
    hl_R.trans (Nat.cast_le.mpr hl_k)
  let isPos : Prop := (p + η₀) * (s : ℝ) ^ 2 < (edgePairCount G univ univ : ℝ)
  let B : Finset W → Finset W → Prop := fun X Y ↦
    X ≠ Y ∧ G.IsUniform ε_reg X Y ∧
      if isPos then p + η₀ / 4 ≤ (G.edgeDensity X Y : ℝ) else (G.edgeDensity X Y : ℝ) ≤ p - η₀ / 4
  have hdev := equipartition_many_deviant_pairs G P hP_eq hp0.le hp1.le hP_unif hq1 hη0
    hε_reg0.le hks hkl hε_η
  have hBmany : (η₀ / 8) * (k : ℝ) ^ 2 ≤
      (#((P.parts ×ˢ P.parts).filter fun uv ↦ B uv.1 uv.2) : ℝ) := by
    by_cases hpos : isPos
    · simpa [B, hpos] using hdev.1 hpos
    · have hlt : (edgePairCount G univ univ : ℝ) < (p - η₀) * (s : ℝ) ^ 2 := by
        rcases lt_or_ge ((edgePairCount G univ univ : ℝ) - p * (s : ℝ) ^ 2) 0 with hneg | hnn
        · rw [abs_of_neg hneg] at hbad; linarith
        · rw [abs_of_nonneg hnn] at hbad; exfalso; exact hpos (by linarith)
      simpa [B, hpos] using hdev.2 hlt
  have hUnon : (#(P.parts.offDiag.filter fun uv ↦ ¬ G.IsUniform ε_reg uv.1 uv.2) : ℝ) ≤
      ε_reg * (k : ℝ) ^ 2 := by
    have heq : (P.parts.offDiag.filter fun uv ↦ ¬ G.IsUniform ε_reg uv.1 uv.2) =
        P.nonUniforms G ε_reg := by
      ext ⟨x, y⟩; simp [Finpartition.mk_mem_nonUniforms, and_assoc]
    have h2 : ((k * (k - 1) : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast (show k * (k - 1) ≤ k ^ 2 by
        rw [sq]; exact Nat.mul_le_mul_left k (Nat.sub_le k 1))
    rw [heq]
    exact hP_unif.trans ((mul_le_mul_of_nonneg_right h2 hε_reg0.le).trans_eq (mul_comm _ _))
  obtain ⟨A₀, hA₀_sub, B₀, hB₀_sub, hA₀_card, hB₀_card, hAB_disj, hA₀_unif, hB₀_unif, hAB_bad⟩ :=
    exists_uniform_pair_of_many_bad P.parts hR1 (G.IsUniform ε_reg) B
      (fun _ h ↦ h.1 rfl) (div_pos hη0 (by norm_num)) (by linarith) hε_reg0.le hRk hε1 hε2
      hUnon hBmany
  let col : Finset W → Finset W → Fin 3 := fun X Y ↦
    if (G.edgeDensity X Y : ℝ) < p - θ then 0
    else if p + θ < (G.edgeDensity X Y : ℝ) then 1 else 2
  have hcol_symm : ∀ X Y, col X Y = col Y X := fun X Y ↦ by simp only [col, G.edgeDensity_comm X Y]
  obtain ⟨iA, KA, hKA_sub, hKA_card, hKA_col⟩ :=
    exists_monochromatic_fin3 (hA₀_card ▸ hR_ram) col hcol_symm
  obtain ⟨iB, KB, hKB_sub, hKB_card, hKB_col⟩ :=
    exists_monochromatic_fin3 (hB₀_card ▸ hR_ram) col hcol_symm
  have hpart_q : ∀ X ∈ P.parts, q ≤ #X ∧ #X ≤ 2 * q := fun X hX ↦ by
    have hlo : q ≤ #X := hP_eq.average_le_card_part hX
    have hhi : #X ≤ q + 1 := hP_eq.card_part_le_average_add_one hX
    exact ⟨hlo, by omega⟩
  have hcliq_contra : ∀ (K : Finset (Finset W)), K ⊆ P.parts → #K = 2 * M →
      (∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.IsUniform ε_reg x y) →
      ((∀ x ∈ K, ∀ y ∈ K, x ≠ y → p + θ ≤ (G.edgeDensity x y : ℝ)) ∨
        (∀ x ∈ K, ∀ y ∈ K, x ≠ y → (G.edgeDensity x y : ℝ) ≤ p - θ)) →
      ∃ T : Finset W, Δ_min * (M : ℝ) ^ r * (q : ℝ) ^ r ≤
        |(hereditaryCountWith .homomorphism G H T : ℝ) - p ^ m * (#T : ℝ) ^ r| :=
    fun K hK_sub hK_card hK_unif hK_den ↦ by
      let eK : Fin (2 * M) ≃ K := (finCongr hK_card.symm).trans K.equivFin.symm
      let c : Fin (2 * M) → Finset W := fun i ↦ (eK i).1
      have hc_ne : ∀ {i j : Fin (2 * M)}, i ≠ j → c i ≠ c j :=
        fun hij ↦ Subtype.val_injective.ne (eK.injective.ne hij)
      have hdisj : Pairwise fun i j ↦ Disjoint (c i) (c j) :=
        fun i j hij ↦ P.disjoint (hK_sub (eK i).2) (hK_sub (eK j).2) (hc_ne hij)
      have hbr_cl : ((∀ i j, i ≠ j → p - 0 ≤ (G.edgeDensity (c i) (c j) : ℝ)) ∧
          (∀ i j : Fin (2 * M), i.1 < M → M ≤ j.1 →
            p + (4 * θ) / 4 ≤ (G.edgeDensity (c i) (c j) : ℝ))) ∨
        ((∀ i j, i ≠ j → (G.edgeDensity (c i) (c j) : ℝ) ≤ p + 0) ∧
          (∀ i j : Fin (2 * M), i.1 < M → M ≤ j.1 →
            (G.edgeDensity (c i) (c j) : ℝ) ≤ p - (4 * θ) / 4)) := by
        rcases hK_den with hhi | hlo
        · exact Or.inl ⟨fun i j hij ↦ by linarith [hhi _ (eK i).2 _ (eK j).2 (hc_ne hij)],
            fun i j hi hj ↦ by
              linarith [hhi _ (eK i).2 _ (eK j).2 (hc_ne (fun h ↦ by subst h; omega))]⟩
        · exact Or.inr ⟨fun i j hij ↦ by linarith [hlo _ (eK i).2 _ (eK j).2 (hc_ne hij)],
            fun i j hi hj ↦ by
              linarith [hlo _ (eK i).2 _ (eK j).2 (hc_ne (fun h ↦ by subst h; omega))]⟩
      have hdev_cl := bridge_hom_deviation_ge G H hadj₀ hr2 hM_2r c hdisj
        (fun i ↦ hpart_q _ (hK_sub (eK i).2)) hp0 hp1 (by linarith only [hθ0]) h4θp h4θ1p le_rfl
        (by linarith only [hp0]) (by linarith only [hp1]) hε_reg0.le
        (fun i j hij ↦ hK_unif _ (eK i).2 _ (eK j).2 (hc_ne hij))
        (by rw [zero_add]; dsimp only [r, m] at *; linarith only [hε_Δ, hΔ_min2, hΔ_min0])
        (hM_min.trans (mul_le_mul_of_nonneg_right
          (by dsimp only [m] at *; linarith only [hΔ_min2]) (Nat.cast_nonneg M)))
        hbr_cl
      exact ⟨univ.biUnion c, (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hΔ_min2 (by positivity)) (by positivity)).trans hdev_cl⟩
  have hcol0 : ∀ {X Y}, col X Y = 0 → (G.edgeDensity X Y : ℝ) ≤ p - θ := fun h ↦ by
    dsimp [col] at h; split_ifs at h with h1 _ <;> first | exact h1.le | simp at h
  have hcol1 : ∀ {X Y}, col X Y = 1 → p + θ ≤ (G.edgeDensity X Y : ℝ) := fun h ↦ by
    dsimp [col] at h; split_ifs at h with _ h2 <;> first | exact h2.le | simp at h
  have hcol2 : ∀ {X Y}, col X Y = 2 →
      p - θ ≤ (G.edgeDensity X Y : ℝ) ∧ (G.edgeDensity X Y : ℝ) ≤ p + θ := fun h ↦ by
    dsimp [col] at h; split_ifs at h with h1 h2 <;>
      first | exact ⟨not_lt.mp h1, not_lt.mp h2⟩ | simp at h
  obtain ⟨T, hT_ge⟩ : ∃ T : Finset W, Δ_min * (M : ℝ) ^ r * (q : ℝ) ^ r ≤
      |(hereditaryCountWith .homomorphism G H T : ℝ) - p ^ m * (#T : ℝ) ^ r| := by
    fin_cases iA
    · exact hcliq_contra KA (hKA_sub.trans hA₀_sub) hKA_card
        (fun x hx y hy ↦ hA₀_unif x (hKA_sub hx) y (hKA_sub hy))
        (Or.inr fun x hx y hy hxy ↦ hcol0 (hKA_col x hx y hy hxy))
    · exact hcliq_contra KA (hKA_sub.trans hA₀_sub) hKA_card
        (fun x hx y hy ↦ hA₀_unif x (hKA_sub hx) y (hKA_sub hy))
        (Or.inl fun x hx y hy hxy ↦ hcol1 (hKA_col x hx y hy hxy))
    · fin_cases iB
      · exact hcliq_contra KB (hKB_sub.trans hB₀_sub) hKB_card
          (fun x hx y hy ↦ hB₀_unif x (hKB_sub hx) y (hKB_sub hy))
          (Or.inr fun x hx y hy hxy ↦ hcol0 (hKB_col x hx y hy hxy))
      · exact hcliq_contra KB (hKB_sub.trans hB₀_sub) hKB_card
          (fun x hx y hy ↦ hB₀_unif x (hKB_sub hx) y (hKB_sub hy))
          (Or.inl fun x hx y hy hxy ↦ hcol1 (hKB_col x hx y hy hxy))
      · obtain ⟨KA', hKA'sub, hKA'card⟩ := exists_subset_card_eq (by omega : M ≤ #KA)
        obtain ⟨KB', hKB'sub, hKB'card⟩ := exists_subset_card_eq (by omega : M ≤ #KB)
        let eA : Fin M ≃ KA' := (finCongr hKA'card.symm).trans KA'.equivFin.symm
        let eB : Fin M ≃ KB' := (finCongr hKB'card.symm).trans KB'.equivFin.symm
        let c : Fin (2 * M) → Finset W := fun i ↦
          if hi : i.1 < M then (eA ⟨i.1, hi⟩).1 else (eB ⟨i.1 - M, by omega⟩).1
        have hcA : ∀ {i : Fin (2 * M)}, i.1 < M → c i ∈ KA' := fun hi ↦ by simp [c, hi, (eA _).2]
        have hcB : ∀ {i : Fin (2 * M)}, ¬ i.1 < M → c i ∈ KB' := fun hi ↦ by simp [c, hi, (eB _).2]
        have hc_parts : ∀ i, c i ∈ P.parts := fun i ↦
          if hi : i.1 < M then hA₀_sub (hKA_sub (hKA'sub (hcA hi)))
          else hB₀_sub (hKB_sub (hKB'sub (hcB hi)))
        have hcross : ∀ {i j : Fin (2 * M)}, i.1 < M → ¬ j.1 < M → B (c i) (c j) :=
          fun hi hj ↦ hAB_bad _ (hKA_sub (hKA'sub (hcA hi))) _ (hKB_sub (hKB'sub (hcB hj)))
        have hc_ne : ∀ {i j : Fin (2 * M)}, i ≠ j → c i ≠ c j := fun {i j} hij heq ↦ by
          by_cases hi : i.1 < M <;> by_cases hj : j.1 < M
          · simp only [c, hi, hj, ↓reduceDIte] at heq
            have hsub := congr_arg Fin.val (eA.injective (Subtype.ext heq))
            exact hij (Fin.ext hsub)
          · exact (hcross hi hj).1 heq
          · exact (hcross hj hi).1 heq.symm
          · simp only [c, hi, hj, ↓reduceDIte] at heq
            have hsub := congr_arg Fin.val (eB.injective (Subtype.ext heq))
            exact hij (Fin.ext (by dsimp at hsub; omega))
        have hdisj : Pairwise fun i j ↦ Disjoint (c i) (c j) :=
          fun i j hij ↦ P.disjoint (hc_parts i) (hc_parts j) (hc_ne hij)
        have hunif : ∀ i j, i ≠ j → G.IsUniform ε_reg (c i) (c j) := fun i j hij ↦ by
          by_cases hi : i.1 < M <;> by_cases hj : j.1 < M
          · exact hA₀_unif _ (hKA_sub (hKA'sub (hcA hi))) _ (hKA_sub (hKA'sub (hcA hj))) (hc_ne hij)
          · exact (hcross hi hj).2.1
          · exact (hcross hj hi).2.1.symm
          · exact hB₀_unif _ (hKB_sub (hKB'sub (hcB hi))) _ (hKB_sub (hKB'sub (hcB hj))) (hc_ne hij)
        have hbr : ((∀ i j, i ≠ j → p - θ ≤ (G.edgeDensity (c i) (c j) : ℝ)) ∧
            (∀ i j : Fin (2 * M), i.1 < M → M ≤ j.1 →
              p + η₀ / 4 ≤ (G.edgeDensity (c i) (c j) : ℝ))) ∨
          ((∀ i j, i ≠ j → (G.edgeDensity (c i) (c j) : ℝ) ≤ p + θ) ∧
            (∀ i j : Fin (2 * M), i.1 < M → M ≤ j.1 →
              (G.edgeDensity (c i) (c j) : ℝ) ≤ p - η₀ / 4)) := by
          by_cases hpos : isPos
          · refine Or.inl ⟨fun i j hij ↦ ?_, fun i j hi hj ↦ ?_⟩
            · by_cases hi : i.1 < M <;> by_cases hj : j.1 < M
              · exact (hcol2 (hKA_col _ (hKA'sub (hcA hi)) _ (hKA'sub (hcA hj)) (hc_ne hij))).1
              · have hb := (hcross hi hj).2.2; simp only [hpos, ↓reduceIte] at hb; linarith
              · have hb := (hcross hj hi).2.2
                simp only [hpos, ↓reduceIte, G.edgeDensity_comm (c j) (c i)] at hb; linarith
              · exact (hcol2 (hKB_col _ (hKB'sub (hcB hi)) _ (hKB'sub (hcB hj)) (hc_ne hij))).1
            · have hb := (@hcross i j hi (not_lt.mpr hj)).2.2
              simpa only [hpos, ↓reduceIte] using hb
          · refine Or.inr ⟨fun i j hij ↦ ?_, fun i j hi hj ↦ ?_⟩
            · by_cases hi : i.1 < M <;> by_cases hj : j.1 < M
              · exact (hcol2 (hKA_col _ (hKA'sub (hcA hi)) _ (hKA'sub (hcA hj)) (hc_ne hij))).2
              · have hb := (hcross hi hj).2.2; simp only [hpos, ↓reduceIte] at hb; linarith
              · have hb := (hcross hj hi).2.2
                simp only [hpos, ↓reduceIte, G.edgeDensity_comm (c j) (c i)] at hb; linarith
              · exact (hcol2 (hKB_col _ (hKB'sub (hcB hi)) _ (hKB'sub (hcB hj)) (hc_ne hij))).2
            · have hb := (@hcross i j hi (not_lt.mpr hj)).2.2
              simpa only [hpos, ↓reduceIte] using hb
        have hdev_br := bridge_hom_deviation_ge G H hadj₀ hr2 hM_2r c hdisj
          (fun i ↦ hpart_q _ (hc_parts i)) hp0 hp1 hη0 hηp hη1p hθ0.le
          (by linarith only [h4θp, hθ0]) (by linarith only [h4θ1p, hθ0]) hε_reg0.le hunif
          (by dsimp only [r, m] at *; rw [mul_add]; linarith only [hθ_Δ, hε_Δ, hΔ_min1])
          (hM_min.trans (mul_le_mul_of_nonneg_right
            (by dsimp only [m] at *; linarith only [hΔ_min1]) (Nat.cast_nonneg M)))
          hbr
        exact ⟨univ.biUnion c, (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hΔ_min1 (by positivity)) (by positivity)).trans hdev_br⟩
  have hs_le : (s : ℝ) ≤ 2 * (K_max : ℝ) * (q : ℝ) := by
    have hmod : s % k < k := Nat.mod_lt s (lt_of_lt_of_le Nat.zero_lt_one hk1)
    have hdiv : k * q + s % k = s := Nat.div_add_mod s k
    have hk_kq : k ≤ k * q := Nat.le_mul_of_pos_right k (by omega)
    have h1 : s ≤ 2 * k * q := by rw [Nat.two_mul, Nat.add_mul]; omega
    exact_mod_cast h1.trans (Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 hk_K))
  have hs_pow : (s : ℝ) ^ r ≤ (2 * (K_max : ℝ)) ^ r * (q : ℝ) ^ r :=
    (pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le r).trans_eq (mul_pow _ _ _)
  have hPT : |(hereditaryCountWith .homomorphism G H T : ℝ) - p ^ m * (#T : ℝ) ^ r| ≤
      (Δ_min * (M : ℝ) ^ r * (q : ℝ) ^ r) / 2 :=
    (hP T).trans ((mul_le_mul_of_nonneg_left hs_pow hδ₁0.le).trans_eq
      (by rw [← mul_assoc, hδ₁_eq, div_mul_eq_mul_div]))
  have hpos_rhs : 0 < Δ_min * (M : ℝ) ^ r * (q : ℝ) ^ r :=
    mul_pos (mul_pos hΔ_min0 (pow_pos (Nat.cast_pos.mpr hM_pos) r))
      (pow_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hq1)) r)
  exact (half_lt_self hpos_rhs).not_ge (hT_ge.trans hPT)

/-- Qualitative hereditary quasirandomness: for any fixed graph `H` with at least one edge,
`p ∈ (0, 1)`, and `ε > 0`, there exist `δ₀ > 0` and `n₀ ≥ 1` (valid simultaneously for both
injective and homomorphism hereditary counts) such that every graph `G` on at least `n₀` vertices
satisfying `HereditaryCountPropWith mode H p δ₀ G` has `edgeDiscrepancy G p ≤ ε`. -/
theorem lemma_qualitative {U : Type u} [Fintype U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (hH : H.edgeFinset.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > (0 : ℝ), ∃ n₀ ≥ (1 : ℕ),
      ∀ (mode : CountingMode) {V : Type v} [Fintype V] (G : SimpleGraph V),
        n₀ ≤ Fintype.card V →
        HereditaryCountPropWith mode H p δ₀ G →
        edgeDiscrepancy G p ≤ ε := by
  rcases hp with ⟨hp0, hp1⟩
  let ε' : ℝ := min ε 1
  have hε'0 : 0 < ε' := lt_min hε zero_lt_one
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  obtain ⟨δ₁, hδ₁0, N₁, _, hglob⟩ :=
    global_density_of_hom_hereditary.{u, v} H hH ⟨hp0, hp1⟩ (half_pos hε'0)
  let r := Fintype.card U
  let δ₀ : ℝ := δ₁ * (ε' / 2) ^ r / 2
  have hδ₀0 : 0 < δ₀ := div_pos (mul_pos hδ₁0 (pow_pos (half_pos hε'0) r)) two_pos
  let n₀ : ℕ := max 1 (Nat.ceil (max ((r : ℝ) ^ 2 / δ₀) ((N₁ : ℝ) / (ε' / 2))))
  refine ⟨δ₀, hδ₀0, n₀, le_max_left _ _, fun mode {V} _ G hn hP ↦ ?_⟩
  classical
  refine (edgeDiscrepancy_le_of_internal G hε'0.le fun S ↦ ?_).trans (min_le_left ε 1)
  by_contra! hS_bad
  let n := Fintype.card V
  have hn_ceil : max ((r : ℝ) ^ 2 / δ₀) ((N₁ : ℝ) / (ε' / 2)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hn))
  have hr_δ : (r : ℝ) ^ 2 ≤ δ₀ * (n : ℝ) :=
    ((div_le_iff₀ hδ₀0).mp ((le_max_left _ _).trans hn_ceil)).trans_eq (mul_comm _ _)
  have hN₁_n : (N₁ : ℝ) ≤ (ε' / 2) * (n : ℝ) :=
    ((div_le_iff₀ (half_pos hε'0)).mp ((le_max_right _ _).trans hn_ceil)).trans_eq (mul_comm _ _)
  have hPhom := hereditaryCountPropWith_hom_of_mode mode H G hδ₀0.le hr_δ hP
  have heS_le : |(edgePairCount G S S : ℝ) - p * (#S : ℝ) ^ 2| ≤ (#S : ℝ) ^ 2 := by
    have h0 : 0 ≤ (edgePairCount G S S : ℝ) := Nat.cast_nonneg _
    have h1 : (edgePairCount G S S : ℝ) ≤ (#S : ℝ) ^ 2 := by
      rw [edgePairCount_eq_sum_boole]
      exact (sum_le_sum (g := fun _ ↦ ∑ _y ∈ S, (1 : ℝ)) fun _ _ ↦
        sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by split_ifs <;> norm_num).trans_eq
        (by simp [sq])
    have hpS0 : 0 ≤ p * (#S : ℝ) ^ 2 := by positivity
    have hpS1 := (mul_le_mul_of_nonneg_right hp1.le (sq_nonneg (#S : ℝ))).trans_eq (one_mul _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hSn_lt : (ε' / 2) * (n : ℝ) < (#S : ℝ) := by
    have hsq_lt : ((ε' / 2) * (n : ℝ)) ^ 2 < (#S : ℝ) ^ 2 :=
      (mul_pow _ _ _).trans_lt ((mul_le_mul_of_nonneg_right (by nlinarith : (ε' / 2) ^ 2 ≤ ε' / 2)
        (sq_nonneg _)).trans_lt (hS_bad.trans_le heS_le))
    nlinarith [mul_nonneg (half_pos hε'0).le (Nat.cast_nonneg n), Nat.cast_nonneg (α := ℝ) #S]
  have hN₁_S : N₁ ≤ Fintype.card ↥S := by
    rw [Fintype.card_coe]; exact Nat.cast_le (α := ℝ).mp (hN₁_n.trans hSn_lt.le)
  let G' : SimpleGraph ↥S := G.comap Subtype.val
  have hP_G' : HereditaryCountPropWith .homomorphism H p δ₁ G' := fun T ↦ by
    let T' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hT_hom : hereditaryCountWith .homomorphism G' H T =
        hereditaryCountWith .homomorphism G H T' := by
      rw [hereditaryCountWith_def, hereditaryCountWith_def, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card]
      exact Fintype.card_congr
        { toFun := fun φ ↦ ⟨⟨fun u ↦ (φ.1 u).1, fun h ↦ φ.1.map_adj h⟩,
            fun h ↦ CountingMode.noConfusion h, fun u ↦ mem_map.mpr ⟨φ.1 u, φ.2.2 u, rfl⟩⟩
          invFun := fun ψ ↦
            ⟨⟨fun u ↦ ⟨ψ.1 u, by rcases mem_map.mp (ψ.2.2 u) with ⟨x, _, hx⟩; exact hx ▸ x.2⟩,
              fun h ↦ ψ.1.map_adj h⟩, fun h ↦ CountingMode.noConfusion h, fun u ↦ by
                rcases mem_map.mp (ψ.2.2 u) with ⟨x, hx, heq⟩; convert hx; ext; exact heq.symm⟩
          left_inv := fun _ ↦ by ext u; rfl
          right_inv := fun _ ↦ by ext u; rfl }
    rw [hT_hom, ← card_map ⟨Subtype.val, Subtype.val_injective⟩, Fintype.card_coe]
    have hpow := pow_le_pow_left₀ (mul_nonneg (half_pos hε'0).le (Nat.cast_nonneg n)) hSn_lt.le r
    exact (hPhom T').trans ((by dsimp [δ₀]; rw [mul_pow]; ring :
      2 * δ₀ * (n : ℝ) ^ r = δ₁ * ((ε' / 2) * (n : ℝ)) ^ r).trans_le
      (mul_le_mul_of_nonneg_left hpow hδ₁0.le))
  have he_eq : edgePairCount G' univ univ = edgePairCount G S S := by
    rw [edgePairCount_def, edgePairCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_congr
      { toFun := fun q ↦ ⟨(q.1.1.1, q.1.2.1), q.1.1.2, q.1.2.2, q.2.2.2⟩
        invFun := fun q ↦ ⟨(⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2.1⟩), mem_univ _, mem_univ _, q.2.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hres := hglob G' hN₁_S hP_G'
  rw [he_eq, Fintype.card_coe] at hres
  have hS_le_n : (#S : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_univ S)) 2
  linarith [mul_le_mul_of_nonneg_left hS_le_n (half_pos hε'0).le]

end Papers.arxiv_2610_39317

end
