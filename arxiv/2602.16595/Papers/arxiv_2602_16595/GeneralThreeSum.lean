module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, "Anticoncentration of Random
   Sums in $\mathbb{Z}_p$", arXiv:2602.16595 (v1), https://arxiv.org/abs/2602.16595. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16595.SymmetricThreeSum

/-!
# General Three-Summand Anticoncentration in `ZMod p`

This module formalizes the general uniform and non-uniform three-summand anticoncentration
inequalities in `ZMod p` of Simone Costa, *Anticoncentration of Random Sums in $\mathbb{Z}_p$*
(`arXiv:2602.16595v1`) under standard Lean axioms:

1. **General uniform three-summand constant `c2Const`**: at `ε₃ = 3 / 100000`,
   `c2Const = 1 - ε₃ = 99997 / 100000 = 0.99997 < 0.999986 < 1`, reducing arbitrary subsets
   `A ⊆ ZMod p` (`2 ≤ |A|`, `2 * |A| < p`) to symmetric subsets via translation to a mode of
   `Y₁ + Y₂` and symmetry-core decomposition `A₁ = {x ∈ A | -x ∈ A}`.
2. **Non-uniform three-summand constant `c3Const` and regime-dependent constant `c3LambdaConst`**:
   for i.i.d. random variables `Y₁, Y₂, Y₃` in `ZMod p` with point masses bounded by `λ ≤ 9 / 10`
   and `p > 2 / λ`, `(ε₄, ε₅) = (10⁻⁶, 4 · 10⁻⁶)` yields
   `c3Const = 1 - 4 / 10¹² < 1 - 2.27 · 10⁻¹² < 1 - 1.3 · 10⁻¹² < 1`; for arbitrary `λ ≤ λ₀ < 1`,
   scaling `(ε₄, ε₅)` by `1 - max λ₀ (1 / 2)` yields an explicit `c3LambdaConst λ₀ ∈ (0, 1)`.

## Main declarations

* `Papers.arxiv_2602_16595.c2Const`,
  `Papers.arxiv_2602_16595.c2Const_def`,
  `Papers.arxiv_2602_16595.c2Const_pos`,
  `Papers.arxiv_2602_16595.c2Const_lt`,
  `Papers.arxiv_2602_16595.c2Const_lt_one`,
  `Papers.arxiv_2602_16595.prop_uniform_three`,
  `Papers.arxiv_2602_16595.exists_prop_uniform_three`
* `Papers.arxiv_2602_16595.c3Const`,
  `Papers.arxiv_2602_16595.c3Const_def`,
  `Papers.arxiv_2602_16595.c3Const_pos`,
  `Papers.arxiv_2602_16595.c3Const_lt_one_sub`,
  `Papers.arxiv_2602_16595.c3Const_lt_one_sub_strong`,
  `Papers.arxiv_2602_16595.c3Const_lt_one`,
  `Papers.arxiv_2602_16595.thm_general_three`,
  `Papers.arxiv_2602_16595.exists_thm_general_three`
* `Papers.arxiv_2602_16595.c3LambdaConst`,
  `Papers.arxiv_2602_16595.c3LambdaConst_def`,
  `Papers.arxiv_2602_16595.c3LambdaConst_pos`,
  `Papers.arxiv_2602_16595.c3LambdaConst_lt_one`,
  `Papers.arxiv_2602_16595.rem_general_three_lt_one`

## Source correspondence

* `Anticoncentration.tex`, lines 385–425.
* `Anticoncentration.tex`, lines 427–503 (`\label{General3}`,
  and the `< 1` remark on lines 501–503).

## Formalization Notes

None (in Case 1 of `\label{General3}` when `2 * |A₁| ≥ p`, trimming `A₁` to a subset `S ⊆ A₁` of
size `(p - 1) / 2` preserves `2 * |S| < p` and `(1 - ε₅) / λ ≤ |S|` because `p` is an odd prime
and `1 / p < ε₄ / (1 - ε₄) ≤ ε₅`).
-/

public section

namespace Papers.arxiv_2602_16595

open MeasureTheory ProbabilityTheory Finset

universe u

/-! ### 1. Explicit Constants `C₂`, `C₃`, and `C_{3, λ₀}` -/

/-- Explicit anticoncentration constant `C₂ = 99997 / 100000 = 0.99997 < 0.999986` for
three-summand uniform random sums on arbitrary subsets `A ⊆ ZMod p` (`2 ≤ |A|`, `2 * |A| < p`),
obtained at `ε₃ = 3 / 100000` via `C₂ = 1 - ε₃`. -/
noncomputable def c2Const : ℝ := 99997 / 100000

/-- Definitional unfolding of `c2Const`. -/
theorem c2Const_def : c2Const = 99997 / 100000 := by
  rfl

/-- `c2Const` is strictly positive. -/
theorem c2Const_pos : 0 < c2Const := by
  rw [c2Const_def]
  norm_num

/-- `c2Const` satisfies the numerical bound `C₂ < 0.999986`. -/
theorem c2Const_lt : c2Const < 999986 / 1000000 := by
  rw [c2Const_def]
  norm_num

/-- `c2Const` is strictly less than `1`. -/
theorem c2Const_lt_one : c2Const < 1 := by
  rw [c2Const_def]
  norm_num

/-- Explicit anticoncentration constant `C₃ = 1 - 4 / 10¹²` for three-summand i.i.d. random sums
in `ZMod p` with point masses bounded by `λ ≤ 9 / 10` and `p > 2 / λ`, obtained at
`(ε₄, ε₅) = (10⁻⁶, 4 · 10⁻⁶)` via `C₃ = 1 - ε₄ * ε₅`. -/
noncomputable def c3Const : ℝ := 1 - 4 / 1000000000000

/-- Definitional unfolding of `c3Const`. -/
theorem c3Const_def : c3Const = 1 - 4 / 1000000000000 := by
  rfl

/-- `c3Const` is strictly positive. -/
theorem c3Const_pos : 0 < c3Const := by
  rw [c3Const_def]
  norm_num

/-- `c3Const` satisfies the footnote bound `C₃ < 1 - 1.3 · 10⁻¹²`. -/
theorem c3Const_lt_one_sub : c3Const < 1 - 1.3 * (10 : ℝ) ^ (-12 : ℤ) := by
  rw [c3Const_def]
  norm_num

/-- `c3Const` satisfies the stronger closing bound `C₃ < 1 - 2.27 · 10⁻¹²`. -/
theorem c3Const_lt_one_sub_strong : c3Const < 1 - 2.27 * (10 : ℝ) ^ (-12 : ℤ) := by
  rw [c3Const_def]
  norm_num

/-- `c3Const` is strictly less than `1`. -/
theorem c3Const_lt_one : c3Const < 1 := by
  rw [c3Const_def]
  norm_num

/-- Regime-dependent anticoncentration constant `C_{3, λ₀} = 1 - 4 · 10⁻¹² · (1 - max λ₀ (1/2))²`
for three-summand i.i.d. random sums in `ZMod p` with point masses bounded by `λ ≤ λ₀ < 1`. -/
noncomputable def c3LambdaConst (lam₀ : ℝ) : ℝ :=
  1 - (4 / 1000000000000) * (1 - max lam₀ (1 / 2)) ^ 2

/-- Definitional unfolding of `c3LambdaConst`. -/
theorem c3LambdaConst_def (lam₀ : ℝ) :
    c3LambdaConst lam₀ = 1 - (4 / 1000000000000) * (1 - max lam₀ (1 / 2)) ^ 2 := by
  rfl

/-- For every `λ₀ < 1`, `c3LambdaConst λ₀` is strictly positive. -/
theorem c3LambdaConst_pos {lam₀ : ℝ} (hlam₀ : lam₀ < 1) : 0 < c3LambdaConst lam₀ := by
  rw [c3LambdaConst_def]
  have hmax_lt : max lam₀ (1 / 2) < 1 := max_lt hlam₀ (by norm_num)
  have hmax_ge : (1 / 2 : ℝ) ≤ max lam₀ (1 / 2) := le_max_right _ _
  nlinarith

/-- For every `λ₀ < 1`, `c3LambdaConst λ₀` is strictly less than `1`. -/
theorem c3LambdaConst_lt_one {lam₀ : ℝ} (hlam₀ : lam₀ < 1) : c3LambdaConst lam₀ < 1 := by
  rw [c3LambdaConst_def]
  have hmax_lt : max lam₀ (1 / 2) < 1 := max_lt hlam₀ (by norm_num)
  have hpos : 0 < (1 - max lam₀ (1 / 2)) ^ 2 := sq_pos_of_pos (by linarith)
  linarith

/-! ### 2. Tuple-Translation and Uniform Reduction Helpers -/

private lemma tupleSumCount_image_sub_two {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (s z : G) :
    tupleSumCount (A.image fun v ↦ v - s) 2 z = tupleSumCount A 2 (z + (s + s)) := by
  rw [tupleSumCount_eq_card_tupleSumFinset, tupleSumCount_eq_card_tupleSumFinset]
  refine Finset.card_bij (fun b _ i ↦ b i + s) ?_ ?_ ?_
  · intro b hb
    obtain ⟨hmem, hsum⟩ := mem_tupleSumFinset_iff.mp hb
    rw [mem_tupleSumFinset_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp (hmem i) with ⟨v, hv, hveq⟩
      have : b i + s = v := by rw [← hveq, sub_add_cancel]
      exact this ▸ hv
    · rw [Fin.sum_univ_two] at hsum ⊢
      rw [← hsum]
      abel
  · intro b₁ _ b₂ _ h
    ext i
    exact add_right_cancel (congrFun h i)
  · intro a ha
    obtain ⟨hmem, hsum⟩ := mem_tupleSumFinset_iff.mp ha
    refine ⟨fun i ↦ a i - s, ?_, funext fun i ↦ sub_add_cancel (a i) s⟩
    rw [mem_tupleSumFinset_iff]
    refine ⟨fun i ↦ Finset.mem_image_of_mem _ (hmem i), ?_⟩
    rw [Fin.sum_univ_two] at hsum ⊢
    calc
      (a 0 - s) + (a 1 - s) = (a 0 + a 1) - (s + s) := by abel
      _ = (z + (s + s)) - (s + s) := by rw [hsum]
      _ = z := add_sub_cancel_right z (s + s)

private lemma tupleSumCount_image_sub_three {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (s x : G) :
    tupleSumCount A 3 x = tupleSumCount (A.image fun v ↦ v - s) 3 (x - (s + s + s)) := by
  rw [tupleSumCount_eq_card_tupleSumFinset, tupleSumCount_eq_card_tupleSumFinset]
  refine Finset.card_bij (fun a _ i ↦ a i - s) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hmem, hsum⟩ := mem_tupleSumFinset_iff.mp ha
    rw [mem_tupleSumFinset_iff]
    refine ⟨fun i ↦ Finset.mem_image_of_mem _ (hmem i), ?_⟩
    rw [Fin.sum_univ_three] at hsum ⊢
    rw [← hsum]
    abel
  · intro a₁ _ a₂ _ h
    ext i
    exact sub_left_injective (congrFun h i)
  · intro b hb
    obtain ⟨hmem, hsum⟩ := mem_tupleSumFinset_iff.mp hb
    refine ⟨fun i ↦ b i + s, ?_, funext fun i ↦ add_sub_cancel_right (b i) s⟩
    rw [mem_tupleSumFinset_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp (hmem i) with ⟨v, hv, hveq⟩
      have : b i + s = v := by rw [← hveq, sub_add_cancel]
      exact this ▸ hv
    · rw [Fin.sum_univ_three] at hsum ⊢
      calc
        (b 0 + s) + (b 1 + s) + (b 2 + s) = (b 0 + b 1 + b 2) + (s + s + s) := by abel
        _ = (x - (s + s + s)) + (s + s + s) := by rw [hsum]
        _ = x := sub_add_cancel x (s + s + s)

private lemma tupleSumCount_two_zero_eq_card_symCore {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) :
    tupleSumCount B 2 0 = (B.filter fun v ↦ -v ∈ B).card := by
  rw [tupleSumCount_eq_card_tupleSumFinset]
  refine Finset.card_bij (fun a _ ↦ a 0) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hmem, hsum⟩ := mem_tupleSumFinset_iff.mp ha
    rw [Fin.sum_univ_two] at hsum
    have ha1 : a 1 = -a 0 := eq_neg_of_add_eq_zero_right hsum
    exact Finset.mem_filter.mpr ⟨hmem 0, ha1 ▸ hmem 1⟩
  · intro a ha b hb h0
    have ha_s : a 0 + a 1 = 0 := by
      simpa [Fin.sum_univ_two] using (mem_tupleSumFinset_iff.mp ha).2
    have hb_s : b 0 + b 1 = 0 := by
      simpa [Fin.sum_univ_two] using (mem_tupleSumFinset_iff.mp hb).2
    have h1 : a 1 = b 1 := by
      calc
        a 1 = -a 0 := eq_neg_of_add_eq_zero_right ha_s
        _ = -b 0 := by rw [h0]
        _ = b 1 := (eq_neg_of_add_eq_zero_right hb_s).symm
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · intro u hu
    obtain ⟨huB, hnuB⟩ := Finset.mem_filter.mp hu
    refine ⟨![u, -u], ?_, rfl⟩
    rw [mem_tupleSumFinset_iff]
    refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_two]⟩
    fin_cases i
    · exact huB
    · exact hnuB

private lemma tupleSumCount_three_eq_sum_two_gen {G : Type*} [AddCommGroup G]
    (B : Finset G) (y : G) :
    tupleSumCount B 3 y = ∑ v ∈ B, tupleSumCount B 2 (y - v) := by
  classical
  rw [tupleSumCount_eq_card_tupleSumFinset]
  rw [Finset.card_eq_sum_card_fiberwise
    (s := tupleSumFinset B 3 y) (t := B) (f := fun a ↦ a 2)
    (fun a ha ↦ (mem_tupleSumFinset_iff.mp ha).1 2)]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [tupleSumCount_eq_card_tupleSumFinset]
  refine Finset.card_bij (fun a _ ↦ ![a 0, a 1]) ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha_mem, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨hmem, hsum⟩ := mem_tupleSumFinset_iff.mp ha_mem
    rw [mem_tupleSumFinset_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [hmem], ?_⟩
    rw [Fin.sum_univ_three, ha2] at hsum
    rw [Fin.sum_univ_two]
    exact eq_sub_of_add_eq hsum
  · intro a ha b hb hab
    obtain ⟨_, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hb2⟩ := Finset.mem_filter.mp hb
    ext i
    fin_cases i
    · exact congrFun hab 0
    · exact congrFun hab 1
    · exact ha2.trans hb2.symm
  · intro b hb
    obtain ⟨hmem, hsum⟩ := mem_tupleSumFinset_iff.mp hb
    refine ⟨![b 0, b 1, v], ?_, ?_⟩
    · rw [Finset.mem_filter, mem_tupleSumFinset_iff]
      refine ⟨⟨fun i ↦ ?_, ?_⟩, rfl⟩
      · fin_cases i
        · exact hmem 0
        · exact hmem 1
        · exact hv
      · rw [Fin.sum_univ_two] at hsum
        rw [Fin.sum_univ_three]
        dsimp
        rw [hsum, sub_add_cancel]
    · ext i
      fin_cases i <;> rfl

private lemma tupleSumCount_three_le_subset_add_gen {G : Type*} [AddCommGroup G] [DecidableEq G]
    {B B₁ : Finset G} (y : G) :
    tupleSumCount B 3 y ≤ tupleSumCount B₁ 3 y + 3 * ((B \ B₁).card * B.card) := by
  rw [tupleSumCount_eq_card_tupleSumFinset, tupleSumCount_eq_card_tupleSumFinset]
  let F : Fin 3 → Finset (Fin 3 → G) := fun i ↦
    (tupleSumFinset B 3 y).filter fun a ↦ a i ∈ B \ B₁
  have hsub : tupleSumFinset B 3 y ⊆
      tupleSumFinset B₁ 3 y ∪ (Finset.univ : Finset (Fin 3)).biUnion F := by
    intro a ha
    obtain ⟨hmem, hsum⟩ := mem_tupleSumFinset_iff.mp ha
    by_cases hall : ∀ i : Fin 3, a i ∈ B₁
    · exact Finset.mem_union_left _ (mem_tupleSumFinset_iff.mpr ⟨hall, hsum⟩)
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩)
      exact Finset.mem_filter.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨hmem i, hi⟩⟩
  have hF_le : ∀ i : Fin 3, (F i).card ≤ (B \ B₁).card * B.card := by
    intro i
    let j : Fin 3 := i + 1
    let k : Fin 3 := i + 2
    have hsum_ijk : ∀ a : Fin 3 → G, ∑ r : Fin 3, a r = a i + a j + a k := by
      intro a
      rw [Fin.sum_univ_three]
      fin_cases i <;> dsimp [j, k] <;> abel
    have hmaps : Set.MapsTo (fun a : Fin 3 → G ↦ (a i, a j)) (F i : Set (Fin 3 → G))
        (((B \ B₁) ×ˢ B : Finset (G × G)) : Set (G × G)) := by
      intro a ha
      rw [Finset.mem_coe, Finset.mem_filter] at ha
      rw [Finset.mem_coe, Finset.mem_product]
      exact ⟨ha.2, (mem_tupleSumFinset_iff.mp ha.1).1 j⟩
    have hinj : Set.InjOn (fun a : Fin 3 → G ↦ (a i, a j)) (F i : Set (Fin 3 → G)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      have hi : a i = b i := congrArg Prod.fst hab
      have hj : a j = b j := congrArg Prod.snd hab
      have ha_s : a i + a j + a k = y :=
        (hsum_ijk a).symm.trans (mem_tupleSumFinset_iff.mp ha.1).2
      have hb_s : b i + b j + b k = y :=
        (hsum_ijk b).symm.trans (mem_tupleSumFinset_iff.mp hb.1).2
      have hk : a k = b k := by
        have : (a i + a j) + a k = (a i + a j) + b k := by rw [ha_s, ← hb_s, hi, hj]
        exact add_left_cancel this
      ext r
      fin_cases i <;> fin_cases r <;> assumption
    simpa [Finset.card_product] using Finset.card_le_card_of_injOn _ hmaps hinj
  calc
    (tupleSumFinset B 3 y).card
      ≤ (tupleSumFinset B₁ 3 y ∪ (Finset.univ : Finset (Fin 3)).biUnion F).card :=
          Finset.card_le_card hsub
    _ ≤ (tupleSumFinset B₁ 3 y).card + ((Finset.univ : Finset (Fin 3)).biUnion F).card :=
          Finset.card_union_le _ _
    _ ≤ (tupleSumFinset B₁ 3 y).card + ∑ i : Fin 3, (F i).card :=
          add_le_add le_rfl Finset.card_biUnion_le
    _ ≤ (tupleSumFinset B₁ 3 y).card + ∑ _i : Fin 3, (B \ B₁).card * B.card :=
          add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ hF_le i)
    _ = (tupleSumFinset B₁ 3 y).card + 3 * ((B \ B₁).card * B.card) := by simp

/-! ### 3. General Uniform Three-Summand Bound (`c2Const`) -/

private theorem prop_uniform_three_core {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} [Fact p.Prime]
    (hsym_bound : ∀ {S : Finset (ZMod p)}, 2 ≤ S.card → 2 * S.card < p →
      (∀ v ∈ S, -v ∈ S) →
      sSup (Set.range fun y : ZMod p ↦
        (uniformTupleMeasure S 3).real {ω | ∑ i : Fin 3, uniformTupleCoord 3 i ω = y}) ≤
          c1Const / (S.card : ℝ))
    {A : Finset (ZMod p)} (hn : 2 ≤ A.card) (hp : 2 * A.card < p)
    {Y : Fin 3 → Ω → ZMod p} (hind : iIndepFun Y P)
    (hY : ∀ i : Fin 3, AEMeasurable (Y i) P)
    (hmap : ∀ i : Fin 3, P.map (Y i) = uniformOn (A : Set (ZMod p))) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin 3, Y i ω = x}) ≤
      c2Const / (A.card : ℝ) := by
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [measureReal_sum_eq_card_div_of_uniformOn hA_ne hind hY hmap x]
  rcases eq_or_lt_of_le hn with hn2 | hn3
  · have hp5 : 5 ≤ p := by omega
    have hcnt : (tupleSumCount A 3 x : ℝ) ≤ 3 := by
      exact_mod_cast tupleSumCount_zmod_card_two_three_le hp5 hn2.symm x
    rw [← hn2, c2Const_def]
    push_cast
    linarith
  · have hp7 : 7 ≤ p := by omega
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      have hv2 : ((2 : ℕ) : ZMod p).val = 2 := ZMod.val_natCast_of_lt (by omega)
      change ((2 : ℕ) : ZMod p).val = (0 : ZMod p).val at hv
      rw [hv2, ZMod.val_zero] at hv
      omega
    obtain ⟨x₀, _, hx₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun z : ZMod p ↦ tupleSumCount A 2 z)
        Finset.univ_nonempty
    let s : ZMod p := (2 : ZMod p)⁻¹ * x₀
    have hs_add : s + s = x₀ := by
      dsimp [s]
      rw [← two_mul, ← mul_assoc]
      have hcop : Nat.Coprime 2 p := by
        exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr (fun hdvd ↦ by
          have : (2 : ℕ) = p := ((Nat.dvd_prime Fact.out).mp hdvd).resolve_left (by decide)
          omega)
      have h2inv : ((2 : ℕ) : ZMod p) * ((2 : ℕ) : ZMod p)⁻¹ = 1 :=
        ZMod.coe_mul_inv_eq_one 2 hcop
      norm_cast at h2inv ⊢
      rw [h2inv, one_mul]
    set B : Finset (ZMod p) := A.image fun v ↦ v - s
    have hB_card : B.card = A.card := Finset.card_image_of_injective A sub_left_injective
    have hB_max : ∀ z : ZMod p, tupleSumCount B 2 z ≤ tupleSumCount B 2 0 := by
      intro z
      rw [tupleSumCount_image_sub_two, tupleSumCount_image_sub_two, hs_add, zero_add]
      exact hx₀_max (z + x₀) (Finset.mem_univ _)
    set y : ZMod p := x - (s + s + s)
    rw [tupleSumCount_image_sub_three A s x, ← hB_card]
    have hnB_pos : (0 : ℝ) < (B.card : ℝ) := by
      rw [hB_card]
      exact Nat.cast_pos.mpr hA_ne.card_pos
    have hnB_ne : (B.card : ℝ) ≠ 0 := hnB_pos.ne'
    have hnB3 : 3 ≤ B.card := hB_card.symm ▸ hn3
    have hpB : 2 * B.card < p := hB_card.symm ▸ hp
    by_cases hcase : (tupleSumCount B 2 0 : ℝ) < (1 - 3 / 100000 : ℝ) * (B.card : ℝ)
    · -- Case 2: `P[Y₁ + Y₂ = 0] < (1 - ε₃) / n`
      have hcnt3 : (tupleSumCount B 3 y : ℝ) ≤ (1 - 3 / 100000 : ℝ) * (B.card : ℝ) ^ 2 := by
        rw [tupleSumCount_three_eq_sum_two_gen, Nat.cast_sum]
        calc
          ∑ v ∈ B, (tupleSumCount B 2 (y - v) : ℝ)
            ≤ ∑ _v ∈ B, (1 - 3 / 100000 : ℝ) * (B.card : ℝ) := by
                refine Finset.sum_le_sum fun v _ ↦ ?_
                have hle : (tupleSumCount B 2 (y - v) : ℝ) ≤ (tupleSumCount B 2 0 : ℝ) := by
                  exact_mod_cast hB_max (y - v)
                exact hle.trans hcase.le
          _ = (1 - 3 / 100000 : ℝ) * (B.card : ℝ) ^ 2 := by
                simp
                ring
      have hdiv := div_le_div_of_nonneg_right hcnt3 (pow_nonneg hnB_pos.le 3)
      rw [c2Const_def]
      have hr : (1 - 3 / 100000 : ℝ) * (B.card : ℝ) ^ 2 / (B.card : ℝ) ^ 3 =
          (99997 / 100000 : ℝ) / (B.card : ℝ) := by
        field_simp
        norm_num
      linarith
    · -- Case 1: `(1 - ε₃) / n ≤ P[Y₁ + Y₂ = 0]`
      push Not at hcase
      set B₁ : Finset (ZMod p) := B.filter fun v ↦ -v ∈ B
      have hB₁_sym : ∀ v ∈ B₁, -v ∈ B₁ := by
        intro v hv
        obtain ⟨hvB, hnvB⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hnvB, by simpa using hvB⟩
      have hB₁_card_eq : tupleSumCount B 2 0 = B₁.card := tupleSumCount_two_zero_eq_card_symCore B
      have hB₁_lb : (1 - 3 / 100000 : ℝ) * (B.card : ℝ) ≤ (B₁.card : ℝ) := by
        rwa [← hB₁_card_eq]
      have hB₁_card2 : 2 ≤ B₁.card := by
        have hnB3_r : (3 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hnB3
        have hgt1 : (1 : ℝ) < (B₁.card : ℝ) := by linarith
        have hlt1 : 1 < B₁.card := by exact_mod_cast hgt1
        omega
      have hB₁_le_B : B₁.card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hB₁_lt_p : 2 * B₁.card < p := by omega
      have hB₁_ne : B₁.Nonempty := Finset.card_pos.mp (by omega)
      have hsym_y : (tupleSumCount B₁ 3 y : ℝ) / (B₁.card : ℝ) ^ 3 ≤
          c1Const / (B₁.card : ℝ) := by
        let Q := uniformTupleMeasure B₁ 3
        have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_uniformTupleMeasure hB₁_ne 3
        have hQ_indep : iIndepFun (uniformTupleCoord 3) Q :=
          iIndepFun_uniformTupleCoord hB₁_ne 3
        have hQ_meas : ∀ i : Fin 3, AEMeasurable (uniformTupleCoord 3 i) Q := fun i ↦ by
          have hc : uniformTupleCoord (α := ZMod p) 3 i = fun ω ↦ ω i :=
            funext (uniformTupleCoord_apply 3 i)
          rw [hc]
          exact (measurable_pi_apply i).aemeasurable
        have hQ_map :
            ∀ i : Fin 3, Q.map (uniformTupleCoord 3 i) = uniformOn (B₁ : Set (ZMod p)) :=
          map_uniformTupleCoord hB₁_ne 3
        rw [← measureReal_sum_eq_card_div_of_uniformOn hB₁_ne hQ_indep hQ_meas hQ_map y]
        have hbdd : BddAbove
            (Set.range fun z : ZMod p ↦ Q.real {ω | ∑ i : Fin 3, uniformTupleCoord 3 i ω = z}) :=
          (Set.finite_range _).bddAbove
        exact (le_csSup hbdd ⟨y, rfl⟩).trans (hsym_bound hB₁_card2 hB₁_lt_p hB₁_sym)
      have hB₁_pos : (0 : ℝ) < (B₁.card : ℝ) := by positivity
      have hB₁_ne_r : (B₁.card : ℝ) ≠ 0 := hB₁_pos.ne'
      have hB₁_cnt_le : (tupleSumCount B₁ 3 y : ℝ) ≤ c1Const * (B₁.card : ℝ) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hsym_y (pow_nonneg hB₁_pos.le 3)
        have hl : (tupleSumCount B₁ 3 y : ℝ) / (B₁.card : ℝ) ^ 3 * (B₁.card : ℝ) ^ 3 =
            (tupleSumCount B₁ 3 y : ℝ) := by field_simp
        have hr : c1Const / (B₁.card : ℝ) * (B₁.card : ℝ) ^ 3 =
            c1Const * (B₁.card : ℝ) ^ 2 := by field_simp
        linarith
      have hB₁_le_B_r : (B₁.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB₁_le_B
      have hsdiff_card : ((B \ B₁).card : ℝ) = (B.card : ℝ) - (B₁.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Nat.cast_sub hB₁_le_B]
      have htot_r : (tupleSumCount B 3 y : ℝ) ≤
          (tupleSumCount B₁ 3 y : ℝ) + 3 * (((B.card : ℝ) - (B₁.card : ℝ)) * (B.card : ℝ)) := by
        have hcast : (tupleSumCount B 3 y : ℝ) ≤
            (tupleSumCount B₁ 3 y : ℝ) + 3 * (((B \ B₁).card : ℝ) * (B.card : ℝ)) := by
          exact_mod_cast tupleSumCount_three_le_subset_add_gen (B := B) (B₁ := B₁) y
        rwa [hsdiff_card] at hcast
      have htot_c2 : (tupleSumCount B 3 y : ℝ) ≤ c2Const * (B.card : ℝ) ^ 2 := by
        rw [c1Const_def] at hB₁_cnt_le
        rw [c2Const_def]
        nlinarith [sq_nonneg ((B.card : ℝ) - (B₁.card : ℝ))]
      have hdiv := div_le_div_of_nonneg_right htot_c2 (pow_nonneg hnB_pos.le 3)
      have hr : c2Const * (B.card : ℝ) ^ 2 / (B.card : ℝ) ^ 3 = c2Const / (B.card : ℝ) := by
        field_simp
      linarith

/-! ### 4. Discrete Marginal Identities and General Three-Summand Proof -/

private lemma measureReal_eq_of_identDistrib {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω}
    {U V : Ω → α} (hident : IdentDistrib U V P P) (z : α) :
    P.real {ω | U ω = z} = P.real {ω | V ω = z} := by
  have hmU :=
    Measure.map_apply_of_aemeasurable hident.aemeasurable_fst (measurableSet_singleton z)
  have hmV :=
    Measure.map_apply_of_aemeasurable hident.aemeasurable_snd (measurableSet_singleton z)
  have heq : P (U ⁻¹' {z}) = P (V ⁻¹' {z}) := by rw [← hmU, hident.map_eq, hmV]
  exact congrArg ENNReal.toReal heq

private lemma measureReal_mem_finset_eq_sum {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} (hU : AEMeasurable U P) (S : Finset α) :
    P.real {ω | U ω ∈ S} = ∑ z ∈ S, P.real {ω | U ω = z} := by
  let U' : Ω → α := hU.mk U
  have hU'_meas : Measurable U' := hU.measurable_mk
  have hU'_ae : U =ᵐ[P] U' := hU.ae_eq_mk
  have hset_ae : ({ω | U ω ∈ S} : Set Ω) =ᵐ[P] ⋃ z ∈ S, U' ⁻¹' {z} := by
    filter_upwards [hU'_ae] with ω hω
    simp [hω]
  have hdisj : (S : Set α).PairwiseDisjoint fun z ↦ (U' ⁻¹' {z} : Set Ω) := by
    intro z₁ _ z₂ _ hne
    exact Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  rw [Measure.real, measure_congr hset_ae,
    measure_biUnion_finset hdisj fun z _ ↦ hU'_meas (measurableSet_singleton z),
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [Measure.real]
  exact congrArg ENNReal.toReal
    (measure_congr (hU'_ae.symm.mono fun ω hω ↦ by simp [hω]))

private lemma sum_measureReal_univ {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} (hU : AEMeasurable U P) :
    ∑ z : α, P.real {ω | U ω = z} = 1 := by
  have heq := measureReal_mem_finset_eq_sum hU (Finset.univ : Finset α)
  have huniv : ({ω | U ω ∈ (Finset.univ : Finset α)} : Set Ω) = Set.univ := by
    ext ω
    simp
  rw [← heq, huniv, probReal_univ]

private lemma exists_trimmed_dense_subset {p : ℕ} [Fact p.Prime] {lam e4 e5 : ℝ}
    (hlam_pos : 0 < lam) (hlam_lt_one : lam < 1) (hp : 2 / lam < (p : ℝ))
    (he4_pos : 0 < e4) (he4_lt : e4 < 1 / 2) (he45_trim : e4 / (1 - e4) ≤ e5)
    {A₁ : Finset (ZMod p)} (hA₁_mass : (A₁.card : ℝ) * (lam * (1 - e4)) ≤ 1)
    (hA₁_lb : (1 - e5) / lam ≤ (A₁.card : ℝ)) :
    ∃ S : Finset (ZMod p), S ⊆ A₁ ∧ 2 * S.card < p ∧ (1 - e5) / lam ≤ (S.card : ℝ) := by
  by_cases h2lt : 2 * A₁.card < p
  · exact ⟨A₁, Subset.rfl, h2lt, hA₁_lb⟩
  · push Not at h2lt
    have hp_prime : p.Prime := Fact.out
    have hp_mul_lam : 2 < (p : ℝ) * lam := by
      rwa [div_lt_iff₀ hlam_pos] at hp
    have hp_gt2_r : (2 : ℝ) < (p : ℝ) := by nlinarith
    have hp3 : 3 ≤ p := by
      have hgt2 : 2 < p := by exact_mod_cast hp_gt2_r
      omega
    have hp_odd : p % 2 = 1 := by
      rcases hp_prime.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have hp_le_2card : p + 1 ≤ 2 * A₁.card := by omega
    let m : ℕ := (p - 1) / 2
    have hm_le : m ≤ A₁.card := by omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hm_le
    refine ⟨S, hS_sub, by omega, ?_⟩
    have hm_r : (S.card : ℝ) = ((p : ℝ) - 1) / 2 := by
      have h2m : 2 * S.card + 1 = p := by omega
      have h2m_r : 2 * (S.card : ℝ) + 1 = (p : ℝ) := by exact_mod_cast h2m
      linarith
    have hp1_r : (p : ℝ) + 1 ≤ 2 * (A₁.card : ℝ) := by exact_mod_cast hp_le_2card
    have h1_sub_e4_pos : 0 < 1 - e4 := by linarith
    have hp1_ineq : ((p : ℝ) + 1) * (1 - e4) < (p : ℝ) := by
      have hstep : ((p : ℝ) + 1) * (lam * (1 - e4)) ≤ 2 := by
        calc
          ((p : ℝ) + 1) * (lam * (1 - e4))
            ≤ (2 * (A₁.card : ℝ)) * (lam * (1 - e4)) :=
                mul_le_mul_of_nonneg_right hp1_r (by positivity)
          _ = 2 * ((A₁.card : ℝ) * (lam * (1 - e4))) := by ring
          _ ≤ 2 * 1 := by linarith
          _ = 2 := mul_one 2
      have hdiv : ((p : ℝ) + 1) * (1 - e4) ≤ 2 / lam := by
        rw [le_div_iff₀ hlam_pos]
        linarith
      exact hdiv.trans_lt hp
    have hinv_p_lt_e5 : 1 / (p : ℝ) < e5 := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hlt_trim : 1 / (p : ℝ) < e4 / (1 - e4) := by
        rw [div_lt_div_iff₀ hp_pos h1_sub_e4_pos]
        linarith
      exact hlt_trim.trans_le he45_trim
    rw [div_le_iff₀ hlam_pos, hm_r]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hinv_p_mul : 1 < e5 * (p : ℝ) := by
      rwa [div_lt_iff₀ hp_pos] at hinv_p_lt_e5
    have hprod_gt : ((p : ℝ) - 1) * ((p : ℝ) * lam - 2) > 0 :=
      mul_pos (by linarith) (by linarith)
    nlinarith

private lemma general_three_case1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    (hunif_bound : ∀ {S : Finset (ZMod p)}, 2 ≤ S.card → 2 * S.card < p →
      sSup (Set.range fun y : ZMod p ↦
        (uniformTupleMeasure S 3).real {ω | ∑ i : Fin 3, uniformTupleCoord 3 i ω = y}) ≤
          c2Const / (S.card : ℝ))
    {lam e4 e5 : ℝ} (hlam_pos : 0 < lam)
    (he4_pos : 0 < e4) (he4_lt : e4 < 1 / 2)
    (he5_pos : 0 < e5) (he5_lt : e5 < 1 - lam)
    (hbudget : c2Const / (1 - e4) ^ 2 + 3 * (e4 + e5) ≤ 1 - e4 * e5)
    {Y : Fin 3 → Ω → ZMod p} (hind : iIndepFun Y P)
    (hY : ∀ i : Fin 3, AEMeasurable (Y i) P)
    (hY_prob_eq : ∀ (i : Fin 3) (z : ZMod p), P.real {ω | Y i ω = z} = P.real {ω | Y 0 ω = z})
    (hY_bound : ∀ (i : Fin 3) (z : ZMod p), P.real {ω | Y i ω = z} ≤ lam)
    {S : Finset (ZMod p)} (hS_2lt : 2 * S.card < p) (hS_lb : (1 - e5) / lam ≤ (S.card : ℝ))
    (hS_lower : ∀ z ∈ S, lam * (1 - e4) ≤ P.real {ω | Y 0 ω = z}) (x : ZMod p) :
    P.real {ω | Y 0 ω + Y 1 ω + Y 2 ω = x} ≤ (1 - e4 * e5) * lam := by
  have hS_card2 : 2 ≤ S.card := by
    have hgt1 : (1 : ℝ) < (S.card : ℝ) := by
      have h1_lt : 1 < (1 - e5) / lam := by
        rw [lt_div_iff₀ hlam_pos]
        linarith
      exact h1_lt.trans_le hS_lb
    have hlt1 : 1 < S.card := by exact_mod_cast hgt1
    omega
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hS_mass_lb : (S.card : ℝ) * (lam * (1 - e4)) ≤ ∑ z ∈ S, P.real {ω | Y 0 ω = z} := by
    calc
      (S.card : ℝ) * (lam * (1 - e4))
        = ∑ _z ∈ S, lam * (1 - e4) := by simp
      _ ≤ ∑ z ∈ S, P.real {ω | Y 0 ω = z} := Finset.sum_le_sum hS_lower
  have hS_mass_ub : ∑ z ∈ S, P.real {ω | Y 0 ω = z} ≤ 1 := by
    calc
      ∑ z ∈ S, P.real {ω | Y 0 ω = z}
        ≤ ∑ z : ZMod p, P.real {ω | Y 0 ω = z} :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
      _ = 1 := sum_measureReal_univ (hY 0)
  have hlam_S_le : lam * (S.card : ℝ) ≤ 1 / (1 - e4) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hunif_x : (tupleSumCount S 3 x : ℝ) ≤ c2Const * (S.card : ℝ) ^ 2 := by
    let Q := uniformTupleMeasure S 3
    have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_uniformTupleMeasure hS_ne 3
    have hQ_indep : iIndepFun (uniformTupleCoord 3) Q := iIndepFun_uniformTupleCoord hS_ne 3
    have hQ_meas : ∀ i : Fin 3, AEMeasurable (uniformTupleCoord 3 i) Q := fun i ↦ by
      have hc : uniformTupleCoord (α := ZMod p) 3 i = fun ω ↦ ω i :=
        funext (uniformTupleCoord_apply 3 i)
      rw [hc]
      exact (measurable_pi_apply i).aemeasurable
    have hQ_map : ∀ i : Fin 3, Q.map (uniformTupleCoord 3 i) = uniformOn (S : Set (ZMod p)) :=
      map_uniformTupleCoord hS_ne 3
    have hdiv_le : (tupleSumCount S 3 x : ℝ) / (S.card : ℝ) ^ 3 ≤ c2Const / (S.card : ℝ) := by
      rw [← measureReal_sum_eq_card_div_of_uniformOn hS_ne hQ_indep hQ_meas hQ_map x]
      have hbdd : BddAbove
          (Set.range fun z : ZMod p ↦ Q.real {ω | ∑ i : Fin 3, uniformTupleCoord 3 i ω = z}) :=
        (Set.finite_range _).bddAbove
      exact (le_csSup hbdd ⟨x, rfl⟩).trans (hunif_bound hS_card2 hS_2lt)
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by positivity
    have hS_ne_r : (S.card : ℝ) ≠ 0 := hS_pos.ne'
    have hm := mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg hS_pos.le 3)
    have hl : (tupleSumCount S 3 x : ℝ) / (S.card : ℝ) ^ 3 * (S.card : ℝ) ^ 3 =
        (tupleSumCount S 3 x : ℝ) := by field_simp
    have hr : c2Const / (S.card : ℝ) * (S.card : ℝ) ^ 3 = c2Const * (S.card : ℝ) ^ 2 := by
      field_simp
    linarith
  have hinter_le : P.real {ω | Y 0 ω + Y 1 ω + Y 2 ω = x ∧ ∀ i : Fin 3, Y i ω ∈ S} ≤
      (c2Const / (1 - e4) ^ 2) * lam := by
    rw [measureReal_sum_three_inter_eq hY hind S x]
    have hterm_le : ∀ y₁ ∈ S, ∀ y₂ ∈ S,
        (if x - y₁ - y₂ ∈ S then
          P.real {ω | Y 0 ω = y₁} * P.real {ω | Y 1 ω = y₂} *
            P.real {ω | Y 2 ω = x - y₁ - y₂}
        else 0) ≤ if x - y₁ - y₂ ∈ S then lam ^ 3 else 0 := by
      intro y₁ _ y₂ _
      split_ifs
      · calc
          P.real {ω | Y 0 ω = y₁} * P.real {ω | Y 1 ω = y₂} *
              P.real {ω | Y 2 ω = x - y₁ - y₂}
            ≤ (lam * lam) * lam := by
                refine mul_le_mul (mul_le_mul (hY_bound 0 y₁) (hY_bound 1 y₂)
                  measureReal_nonneg hlam_pos.le) (hY_bound 2 _)
                  measureReal_nonneg (mul_nonneg hlam_pos.le hlam_pos.le)
          _ = lam ^ 3 := by ring
      · exact le_rfl
    have hsum_cnt : (∑ y₁ ∈ S, ∑ y₂ ∈ S, if x - y₁ - y₂ ∈ S then (1 : ℝ) else 0) =
        (tupleSumCount S 3 x : ℝ) := by
      rw [tupleSumCount_eq_card_tupleSumFinset]
      have hbij : (tupleSumFinset S 3 x).card =
          ((S ×ˢ S).filter fun q : ZMod p × ZMod p ↦ x - q.1 - q.2 ∈ S).card := by
        refine Finset.card_bij (fun a _ ↦ (a 0, a 1)) ?_ ?_ ?_
        · intro a ha
          obtain ⟨hm, hs⟩ := mem_tupleSumFinset_iff.mp ha
          rw [Fin.sum_univ_three] at hs
          have ha2 : x - a 0 - a 1 = a 2 := by rw [← hs]; abel
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm 0, hm 1⟩, ha2 ▸ hm 2⟩
        · intro a ha b hb hab
          have ha_s : a 0 + a 1 + a 2 = x := by
            simpa [Fin.sum_univ_three] using (mem_tupleSumFinset_iff.mp ha).2
          have hb_s : b 0 + b 1 + b 2 = x := by
            simpa [Fin.sum_univ_three] using (mem_tupleSumFinset_iff.mp hb).2
          have h0 : a 0 = b 0 := congrArg Prod.fst hab
          have h1 : a 1 = b 1 := congrArg Prod.snd hab
          have h2 : a 2 = b 2 := by
            have : (a 0 + a 1) + a 2 = (a 0 + a 1) + b 2 := by rw [ha_s, ← hb_s, h0, h1]
            exact add_left_cancel this
          ext i
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
        · intro q hq
          obtain ⟨hq_prod, hq3⟩ := Finset.mem_filter.mp hq
          obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_prod
          refine ⟨![q.1, q.2, x - q.1 - q.2], ?_, rfl⟩
          rw [mem_tupleSumFinset_iff]
          refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_three]⟩
          fin_cases i
          · exact hq1
          · exact hq2
          · exact hq3
      rw [hbij, Finset.card_filter, Finset.sum_product]
      push_cast
      rfl
    have hstep1 : (∑ y₁ ∈ S, ∑ y₂ ∈ S,
        if x - y₁ - y₂ ∈ S then
          P.real {ω | Y 0 ω = y₁} * P.real {ω | Y 1 ω = y₂} *
            P.real {ω | Y 2 ω = x - y₁ - y₂}
        else 0) ≤ lam ^ 3 * (tupleSumCount S 3 x : ℝ) := by
      calc
        _ ≤ ∑ y₁ ∈ S, ∑ y₂ ∈ S, if x - y₁ - y₂ ∈ S then lam ^ 3 else 0 :=
            Finset.sum_le_sum fun y₁ hy₁ ↦ Finset.sum_le_sum fun y₂ hy₂ ↦ hterm_le y₁ hy₁ y₂ hy₂
        _ = lam ^ 3 * ∑ y₁ ∈ S, ∑ y₂ ∈ S, if x - y₁ - y₂ ∈ S then (1 : ℝ) else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
            split_ifs <;> ring
        _ = lam ^ 3 * (tupleSumCount S 3 x : ℝ) := by rw [hsum_cnt]
    have hsq_le : (lam * (S.card : ℝ)) ^ 2 ≤ (1 / (1 - e4)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlam_S_le 2
    calc
      _ ≤ lam ^ 3 * (tupleSumCount S 3 x : ℝ) := hstep1
      _ ≤ lam ^ 3 * (c2Const * (S.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hunif_x (by positivity)
      _ = c2Const * (lam * (S.card : ℝ)) ^ 2 * lam := by ring
      _ ≤ c2Const * (1 / (1 - e4)) ^ 2 * lam :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq_le c2Const_pos.le) hlam_pos.le
      _ = (c2Const / (1 - e4) ^ 2) * lam := by
          rw [one_div, inv_pow]
          ring
  have hcompl_prob : ∀ i : Fin 3, P.real {ω | Y i ω ∉ S} ≤ e4 + e5 := by
    intro i
    have hmem_compl : ({ω | Y i ω ∉ S} : Set Ω) = {ω | Y i ω ∈ Sᶜ} := by
      ext ω
      simp
    rw [hmem_compl, measureReal_mem_finset_eq_sum (hY i) Sᶜ]
    have hadd := Finset.sum_add_sum_compl S fun z ↦ P.real {ω | Y i ω = z}
    rw [sum_measureReal_univ (hY i)] at hadd
    have hsum_i : ∑ z ∈ S, P.real {ω | Y i ω = z} = ∑ z ∈ S, P.real {ω | Y 0 ω = z} :=
      Finset.sum_congr rfl fun z _ ↦ hY_prob_eq i z
    have hS_lam_ge : 1 - e5 ≤ (S.card : ℝ) * lam := by
      rwa [div_le_iff₀ hlam_pos] at hS_lb
    have hprod_lb : (1 - e5) * (1 - e4) ≤ (S.card : ℝ) * (lam * (1 - e4)) := by
      have := mul_le_mul_of_nonneg_right hS_lam_ge (by linarith : (0 : ℝ) ≤ 1 - e4)
      linarith
    have he45_prod : 1 - (e4 + e5) ≤ (1 - e5) * (1 - e4) := by
      nlinarith [mul_nonneg he4_pos.le he5_pos.le]
    linarith
  have hcompl_sum : ∑ i : Fin 3, P.real {ω | Y 0 ω + Y 1 ω + Y 2 ω = x ∧ Y i ω ∉ S} ≤
      3 * (e4 + e5) * lam := by
    have h_each : ∀ i : Fin 3,
        P.real {ω | Y 0 ω + Y 1 ω + Y 2 ω = x ∧ Y i ω ∉ S} ≤ lam * (e4 + e5) := by
      intro i
      let k : Fin 3 := i + 1
      have hik : i ≠ k := by fin_cases i <;> decide
      exact (measureReal_sum_three_compl_le hY hind i k hik (hY_bound k) S x).trans
        (mul_le_mul_of_nonneg_left (hcompl_prob i) hlam_pos.le)
    calc
      ∑ i : Fin 3, P.real {ω | Y 0 ω + Y 1 ω + Y 2 ω = x ∧ Y i ω ∉ S}
        ≤ ∑ _i : Fin 3, lam * (e4 + e5) := Finset.sum_le_sum fun i _ ↦ h_each i
      _ = 3 * (e4 + e5) * lam := by
          simp
          ring
  have hunion := measureReal_sum_three_le_inter_add_compl hY S x
  have htot := hunion.trans (add_le_add hinter_le hcompl_sum)
  have hcomb : (c2Const / (1 - e4) ^ 2) * lam + 3 * (e4 + e5) * lam ≤
      (1 - e4 * e5) * lam := by
    have := mul_le_mul_of_nonneg_right hbudget hlam_pos.le
    linarith
  exact htot.trans hcomb

private lemma general_three_case2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {lam e4 e5 : ℝ} (hlam_pos : 0 < lam) (he4_pos : 0 < e4)
    {Y : Fin 3 → Ω → ZMod p} (hind : iIndepFun Y P)
    (hY : ∀ i : Fin 3, AEMeasurable (Y i) P)
    (hbound : ∀ z : ZMod p, P.real {ω | Y 0 ω = z} ≤ lam)
    (hY1_bound : ∀ z : ZMod p, P.real {ω | Y 1 ω = z} ≤ lam)
    {A₁ : Finset (ZMod p)} (hA₁_lt : (A₁.card : ℝ) < (1 - e5) / lam)
    (hA₁_compl : ∀ z : ZMod p, z ∉ A₁ → P.real {ω | Y 0 ω = z} ≤ lam * (1 - e4))
    (x : ZMod p) :
    P.real {ω | Y 0 ω + Y 1 ω + Y 2 ω = x} ≤ (1 - e4 * e5) * lam := by
  have htwo_le : ∀ z : ZMod p, P.real {ω | Y 0 ω + Y 1 ω = z} ≤ (1 - e4 * e5) * lam := by
    intro z
    have hind10 : IndepFun (Y 1) (Y 0) P := hind.indepFun (by decide : (1 : Fin 3) ≠ 0)
    have hswap : ({ω | Y 0 ω + Y 1 ω = z} : Set Ω) = {ω | Y 1 ω + Y 0 ω = z} := by
      ext ω
      simp [add_comm]
    rw [hswap, measureReal_add_eq_sum_mul (hY 1) (hY 0) hind10 z]
    rw [← Finset.sum_add_sum_compl A₁]
    have hsum_A₁ : ∑ v ∈ A₁, P.real {ω | Y 1 ω = z - v} * P.real {ω | Y 0 ω = v} ≤
        lam * ∑ v ∈ A₁, P.real {ω | Y 1 ω = z - v} := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have := mul_le_mul_of_nonneg_left (hbound v)
        (measureReal_nonneg : 0 ≤ P.real {ω | Y 1 ω = z - v})
      linarith
    have hsum_compl : ∑ v ∈ A₁ᶜ, P.real {ω | Y 1 ω = z - v} * P.real {ω | Y 0 ω = v} ≤
        lam * (1 - e4) * ∑ v ∈ A₁ᶜ, P.real {ω | Y 1 ω = z - v} := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have := mul_le_mul_of_nonneg_left (hA₁_compl v (Finset.mem_compl.mp hv))
        (measureReal_nonneg : 0 ≤ P.real {ω | Y 1 ω = z - v})
      linarith
    have hshift_sum1 : ∑ v : ZMod p, P.real {ω | Y 1 ω = z - v} = 1 := by
      have hbij : ∑ v : ZMod p, P.real {ω | Y 1 ω = z - v} =
          ∑ w : ZMod p, P.real {ω | Y 1 ω = w} := by
        refine Finset.sum_bij (fun v _ ↦ z - v) (fun _ _ ↦ Finset.mem_univ _)
          (fun u _ v _ huv ↦ sub_right_injective huv)
          (fun w _ ↦ ⟨z - w, Finset.mem_univ _, sub_sub_cancel z w⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, sum_measureReal_univ (hY 1)]
    have hpart_1 : (∑ v ∈ A₁, P.real {ω | Y 1 ω = z - v}) +
        ∑ v ∈ A₁ᶜ, P.real {ω | Y 1 ω = z - v} = 1 := by
      rw [Finset.sum_add_sum_compl, hshift_sum1]
    have hA₁_shift_ub : ∑ v ∈ A₁, P.real {ω | Y 1 ω = z - v} ≤ 1 - e5 := by
      have h1 : ∑ v ∈ A₁, P.real {ω | Y 1 ω = z - v} ≤ (A₁.card : ℝ) * lam := by
        calc
          ∑ v ∈ A₁, P.real {ω | Y 1 ω = z - v}
            ≤ ∑ _v ∈ A₁, lam := Finset.sum_le_sum fun v _ ↦ hY1_bound (z - v)
          _ = (A₁.card : ℝ) * lam := by simp
      have h2 : (A₁.card : ℝ) * lam < 1 - e5 := by
        rwa [lt_div_iff₀ hlam_pos] at hA₁_lt
      linarith
    have hcompl_lb : e5 ≤ ∑ v ∈ A₁ᶜ, P.real {ω | Y 1 ω = z - v} := by linarith
    have hmul_e45 : lam * e4 * e5 ≤ lam * e4 * ∑ v ∈ A₁ᶜ, P.real {ω | Y 1 ω = z - v} :=
      mul_le_mul_of_nonneg_left hcompl_lb (by positivity)
    have hring : lam * (1 - e4) * ∑ v ∈ A₁ᶜ, P.real {ω | Y 1 ω = z - v} =
        lam * ∑ v ∈ A₁ᶜ, P.real {ω | Y 1 ω = z - v} -
          lam * e4 * ∑ v ∈ A₁ᶜ, P.real {ω | Y 1 ω = z - v} := by ring
    have hring_part : lam * ∑ v ∈ A₁, P.real {ω | Y 1 ω = z - v} +
        lam * ∑ v ∈ A₁ᶜ, P.real {ω | Y 1 ω = z - v} = lam := by
      rw [← mul_add, hpart_1, mul_one]
    linarith
  have hind_01_2 : IndepFun (fun ω ↦ Y 0 ω + Y 1 ω) (Y 2) P := by
    have hp_mk := hind.indepFun_prodMk₀ hY 0 1 2 (by decide) (by decide)
    exact hp_mk.comp (measurable_of_countable fun q : ZMod p × ZMod p ↦ q.1 + q.2) measurable_id
  have hU_meas : AEMeasurable (fun ω ↦ Y 0 ω + Y 1 ω) P := (hY 0).add (hY 1)
  rw [measureReal_add_eq_sum_mul hU_meas (hY 2) hind_01_2 x]
  calc
    ∑ v : ZMod p, P.real {ω | Y 0 ω + Y 1 ω = x - v} * P.real {ω | Y 2 ω = v}
      ≤ ∑ v : ZMod p, ((1 - e4 * e5) * lam) * P.real {ω | Y 2 ω = v} := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (htwo_le (x - v)) measureReal_nonneg
    _ = ((1 - e4 * e5) * lam) * ∑ v : ZMod p, P.real {ω | Y 2 ω = v} :=
          (Finset.mul_sum _ _ _).symm
    _ = (1 - e4 * e5) * lam := by rw [sum_measureReal_univ (hY 2), mul_one]

private theorem general_three_parametric_core {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    (hunif_bound : ∀ {S : Finset (ZMod p)}, 2 ≤ S.card → 2 * S.card < p →
      sSup (Set.range fun y : ZMod p ↦
        (uniformTupleMeasure S 3).real {ω | ∑ i : Fin 3, uniformTupleCoord 3 i ω = y}) ≤
          c2Const / (S.card : ℝ))
    {lam e4 e5 : ℝ} (hp : 2 / lam < (p : ℝ))
    (he4_pos : 0 < e4) (he4_lt : e4 < 1 / 2)
    (he5_pos : 0 < e5) (he5_lt : e5 < 1 - lam)
    (he45_trim : e4 / (1 - e4) ≤ e5)
    (hbudget : c2Const / (1 - e4) ^ 2 + 3 * (e4 + e5) ≤ 1 - e4 * e5)
    {Y : Fin 3 → Ω → ZMod p} (hind : iIndepFun Y P)
    (hident : ∀ i : Fin 3, IdentDistrib (Y i) (Y 0) P P)
    (hbound : ∀ x : ZMod p, P.real {ω | Y 0 ω = x} ≤ lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin 3, Y i ω = x}) ≤
      (1 - e4 * e5) * lam := by
  have hY : ∀ i : Fin 3, AEMeasurable (Y i) P := fun i ↦ (hident i).aemeasurable_fst
  have hY_prob_eq : ∀ (i : Fin 3) (z : ZMod p),
      P.real {ω | Y i ω = z} = P.real {ω | Y 0 ω = z} :=
    fun i z ↦ measureReal_eq_of_identDistrib (hident i) z
  have hY_bound : ∀ (i : Fin 3) (z : ZMod p), P.real {ω | Y i ω = z} ≤ lam := by
    intro i z
    rw [hY_prob_eq i z]
    exact hbound z
  have hlam_pos : 0 < lam := by
    have hsum1 := sum_measureReal_univ (hY 0)
    have hle : (1 : ℝ) ≤ (p : ℝ) * lam := by
      calc
        (1 : ℝ) = ∑ z : ZMod p, P.real {ω | Y 0 ω = z} := hsum1.symm
        _ ≤ ∑ _z : ZMod p, lam := Finset.sum_le_sum fun z _ ↦ hbound z
        _ = (p : ℝ) * lam := by simp [ZMod.card]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    nlinarith
  have hlam_lt_one : lam < 1 := by linarith
  set A₁ : Finset (ZMod p) :=
    Finset.univ.filter fun z : ZMod p ↦ lam * (1 - e4) ≤ P.real {ω | Y 0 ω = z}
  have hA₁_mass : (A₁.card : ℝ) * (lam * (1 - e4)) ≤ 1 := by
    calc
      (A₁.card : ℝ) * (lam * (1 - e4))
        = ∑ _z ∈ A₁, lam * (1 - e4) := by simp
      _ ≤ ∑ z ∈ A₁, P.real {ω | Y 0 ω = z} :=
            Finset.sum_le_sum fun z hz ↦ (Finset.mem_filter.mp hz).2
      _ ≤ ∑ z : ZMod p, P.real {ω | Y 0 ω = z} :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
      _ = 1 := sum_measureReal_univ (hY 0)
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  dsimp only
  have hsum3_eq : ({ω | ∑ i : Fin 3, Y i ω = x} : Set Ω) =
      {ω | Y 0 ω + Y 1 ω + Y 2 ω = x} := by
    ext ω
    simp [Fin.sum_univ_three]
  rw [hsum3_eq]
  by_cases hcase : (1 - e5) / lam ≤ (A₁.card : ℝ)
  · obtain ⟨S, hS_sub, hS_2lt, hS_lb⟩ := exists_trimmed_dense_subset hlam_pos hlam_lt_one hp
      he4_pos he4_lt he45_trim hA₁_mass hcase
    exact general_three_case1 hunif_bound hlam_pos he4_pos he4_lt he5_pos he5_lt hbudget hind hY
      hY_prob_eq hY_bound hS_2lt hS_lb (fun z hz ↦ (Finset.mem_filter.mp (hS_sub hz)).2) x
  · push Not at hcase
    refine general_three_case2 hlam_pos he4_pos hind hY hbound (hY_bound 1) hcase ?_ x
    intro z hz
    simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hz
    exact hz.le

private theorem thm_general_three_core {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    (hunif_bound : ∀ {S : Finset (ZMod p)}, 2 ≤ S.card → 2 * S.card < p →
      sSup (Set.range fun y : ZMod p ↦
        (uniformTupleMeasure S 3).real {ω | ∑ i : Fin 3, uniformTupleCoord 3 i ω = y}) ≤
          c2Const / (S.card : ℝ))
    {lam : ℝ} (hlam : lam ≤ 9 / 10) (hp : 2 / lam < (p : ℝ))
    {Y : Fin 3 → Ω → ZMod p} (hind : iIndepFun Y P)
    (hident : ∀ i : Fin 3, IdentDistrib (Y i) (Y 0) P P)
    (hbound : ∀ x : ZMod p, P.real {ω | Y 0 ω = x} ≤ lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin 3, Y i ω = x}) ≤
      c3Const * lam := by
  have hc3 : c3Const = 1 - (1 / 1000000 : ℝ) * (4 / 1000000 : ℝ) := by
    rw [c3Const_def]
    norm_num
  rw [hc3]
  exact general_three_parametric_core hunif_bound hp
    (by norm_num) (by norm_num) (by norm_num) (by linarith)
    (by norm_num) (by rw [c2Const_def]; norm_num) hind hident hbound

private theorem rem_general_three_lt_one_core {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    (hunif_bound : ∀ {S : Finset (ZMod p)}, 2 ≤ S.card → 2 * S.card < p →
      sSup (Set.range fun y : ZMod p ↦
        (uniformTupleMeasure S 3).real {ω | ∑ i : Fin 3, uniformTupleCoord 3 i ω = y}) ≤
          c2Const / (S.card : ℝ))
    {lam lam₀ : ℝ} (hlam₀ : lam₀ < 1) (hlam : lam ≤ lam₀) (hp : 2 / lam < (p : ℝ))
    {Y : Fin 3 → Ω → ZMod p} (hind : iIndepFun Y P)
    (hident : ∀ i : Fin 3, IdentDistrib (Y i) (Y 0) P P)
    (hbound : ∀ x : ZMod p, P.real {ω | Y 0 ω = x} ≤ lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin 3, Y i ω = x}) ≤
      c3LambdaConst lam₀ * lam := by
  set δ : ℝ := 1 - max lam₀ (1 / 2)
  have hδ_pos : 0 < δ := by
    have : max lam₀ (1 / 2) < 1 := max_lt hlam₀ (by norm_num)
    linarith
  have hδ_le_half : δ ≤ 1 / 2 := by
    have : (1 / 2 : ℝ) ≤ max lam₀ (1 / 2) := le_max_right _ _
    linarith
  have hδ_le_sub : δ ≤ 1 - lam := by
    have : lam ≤ max lam₀ (1 / 2) := hlam.trans (le_max_left _ _)
    linarith
  set e4 : ℝ := (1 / 1000000) * δ
  set e5 : ℝ := (4 / 1000000) * δ
  have he45_eq : c3LambdaConst lam₀ = 1 - e4 * e5 := by
    rw [c3LambdaConst_def]
    dsimp [e4, e5, δ]
    ring
  have he45_trim : e4 / (1 - e4) ≤ e5 := by
    have h1 : 0 < 1 - e4 := by dsimp [e4]; linarith
    rw [div_le_iff₀ h1]
    dsimp [e4, e5]
    nlinarith
  have hbudget : c2Const / (1 - e4) ^ 2 + 3 * (e4 + e5) ≤ 1 - e4 * e5 := by
    have he4_ub : e4 ≤ 1 / 2000000 := by dsimp [e4]; linarith
    have hsq_lb : (99999 / 100000 : ℝ) ^ 2 ≤ (1 - e4) ^ 2 := by nlinarith
    have hdiv_ub : c2Const / (1 - e4) ^ 2 ≤ (99997 / 100000 : ℝ) / (99999 / 100000 : ℝ) ^ 2 := by
      rw [c2Const_def]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq_lb
    dsimp [e4, e5] at hdiv_ub ⊢
    nlinarith
  rw [he45_eq]
  exact general_three_parametric_core hunif_bound hp
    (by dsimp [e4]; positivity) (by dsimp [e4]; linarith)
    (by dsimp [e5]; positivity) (by dsimp [e5]; linarith)
    he45_trim hbudget hind hident hbound

/-! ### 5. Public Three-Summand Anticoncentration Theorems in `ZMod p` -/

private lemma aemeasurable_uniformTupleCoord_three {p : ℕ} (S : Finset (ZMod p)) (i : Fin 3) :
    AEMeasurable (uniformTupleCoord (α := ZMod p) 3 i) (uniformTupleMeasure S 3) := by
  have hc : uniformTupleCoord (α := ZMod p) 3 i = fun ω ↦ ω i :=
    funext (uniformTupleCoord_apply 3 i)
  rw [hc]
  exact (measurable_pi_apply i).aemeasurable

/-- **General uniform three-summand anticoncentration in `ZMod p`**:
for mutually independent random variables `Y : Fin 3 → Ω → ZMod p` uniformly distributed on any
subset `A : Finset (ZMod p)` with `2 ≤ A.card` and `2 * A.card < p`, the supremum over
`x : ZMod p` of `P[Y_0 + Y_1 + Y_2 = x]` is at most `c2Const / |A|` under standard Lean axioms. -/
theorem prop_uniform_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℕ} [Fact p.Prime]
    {A : Finset (ZMod p)} (hn : 2 ≤ A.card) (hp : 2 * A.card < p)
    {Y : Fin 3 → Ω → ZMod p} (hind : iIndepFun Y P)
    (hY : ∀ i : Fin 3, AEMeasurable (Y i) P)
    (hmap : ∀ i : Fin 3, P.map (Y i) = uniformOn (A : Set (ZMod p))) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin 3, Y i ω = x}) ≤
      c2Const / (A.card : ℝ) := by
  refine prop_uniform_three_core (fun {S} hS2 hSp hSsym ↦ ?_) hn hp hind hY hmap
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let _ : IsProbabilityMeasure (uniformTupleMeasure S 3) :=
    isProbabilityMeasure_uniformTupleMeasure hS_ne 3
  exact @lemma_uniformSym _ _ (uniformTupleMeasure S 3) p _ S hS2 hSp hSsym
    (uniformTupleCoord 3) (iIndepFun_uniformTupleCoord hS_ne 3)
    (aemeasurable_uniformTupleCoord_three S) (map_uniformTupleCoord hS_ne 3)

/-- Existential absolute-constant form of the general uniform three-summand anticoncentration
inequality (`0 < C₂ < 0.999986`). -/
theorem exists_prop_uniform_three :
    ∃ C₂ : ℝ, 0 < C₂ ∧ C₂ < 999986 / 1000000 ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)},
        2 ≤ A.card → 2 * A.card < p →
        ∀ (Y : Fin 3 → Ω → ZMod p), iIndepFun Y P →
        (∀ i : Fin 3, AEMeasurable (Y i) P) →
        (∀ i : Fin 3, P.map (Y i) = uniformOn (A : Set (ZMod p))) →
        sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin 3, Y i ω = x}) ≤
          C₂ / (A.card : ℝ) := by
  refine ⟨c2Const, c2Const_pos, c2Const_lt, ?_⟩
  intro Ω _ P _ p _ A hn hp Y hind hY hmap
  exact prop_uniform_three hn hp hind hY hmap

private lemma uniformTupleMeasure_three_sup_le {p : ℕ} [Fact p.Prime]
    {S : Finset (ZMod p)} (hS2 : 2 ≤ S.card) (hSp : 2 * S.card < p) :
    sSup (Set.range fun y : ZMod p ↦
      (uniformTupleMeasure S 3).real {ω | ∑ i : Fin 3, uniformTupleCoord 3 i ω = y}) ≤
        c2Const / (S.card : ℝ) := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let _ : IsProbabilityMeasure (uniformTupleMeasure S 3) :=
    isProbabilityMeasure_uniformTupleMeasure hS_ne 3
  exact @prop_uniform_three _ _ (uniformTupleMeasure S 3) p _ S hS2 hSp
    (uniformTupleCoord 3) (iIndepFun_uniformTupleCoord hS_ne 3)
    (aemeasurable_uniformTupleCoord_three S) (map_uniformTupleCoord hS_ne 3)

/-- **General non-uniform three-summand anticoncentration in `ZMod p`**:
for i.i.d. random variables `Y : Fin 3 → Ω → ZMod p` with point masses bounded by `λ ≤ 9 / 10`
and prime `p > 2 / λ`, the supremum over `x : ZMod p` of `P[Y_0 + Y_1 + Y_2 = x]` is at most
`c3Const * λ` under standard Lean axioms. -/
theorem thm_general_three {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {lam : ℝ} (hlam : lam ≤ 9 / 10) (hp : 2 / lam < (p : ℝ))
    {Y : Fin 3 → Ω → ZMod p} (hind : iIndepFun Y P)
    (hident : ∀ i : Fin 3, IdentDistrib (Y i) (Y 0) P P)
    (hbound : ∀ x : ZMod p, P.real {ω | Y 0 ω = x} ≤ lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin 3, Y i ω = x}) ≤
      c3Const * lam :=
  thm_general_three_core (fun hS2 hSp ↦ uniformTupleMeasure_three_sup_le hS2 hSp)
    hlam hp hind hident hbound

/-- Existential absolute-constant form of the general non-uniform three-summand anticoncentration
theorem (`0 < C₃ < 1 - 1.3 · 10⁻¹²`). -/
theorem exists_thm_general_three :
    ∃ C₃ : ℝ, 0 < C₃ ∧ C₃ < 1 - 1.3 * (10 : ℝ) ^ (-12 : ℤ) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {p : ℕ} [Fact p.Prime] {lam : ℝ},
        lam ≤ 9 / 10 → 2 / lam < (p : ℝ) →
        ∀ (Y : Fin 3 → Ω → ZMod p), iIndepFun Y P →
        (∀ i : Fin 3, IdentDistrib (Y i) (Y 0) P P) →
        (∀ x : ZMod p, P.real {ω | Y 0 ω = x} ≤ lam) →
        sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin 3, Y i ω = x}) ≤
          C₃ * lam := by
  refine ⟨c3Const, c3Const_pos, c3Const_lt_one_sub, ?_⟩
  intro Ω _ P _ p _ lam hlam hp Y hind hident hbound
  exact thm_general_three hlam hp hind hident hbound

/-- **Regime-dependent three-summand anticoncentration for `λ ≤ λ₀ < 1`**:
for every `λ₀ < 1`, any `λ ≤ λ₀`, prime `p > 2 / λ`, and i.i.d. random variables
`Y : Fin 3 → Ω → ZMod p` with point masses bounded by `λ`, the supremum over `x : ZMod p` of
`P[Y_0 + Y_1 + Y_2 = x]` is at most `c3LambdaConst λ₀ * λ` (with `0 < c3LambdaConst λ₀ < 1`)
under standard Lean axioms. -/
theorem rem_general_three_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} [Fact p.Prime]
    {lam lam₀ : ℝ} (hlam₀ : lam₀ < 1) (hlam : lam ≤ lam₀) (hp : 2 / lam < (p : ℝ))
    {Y : Fin 3 → Ω → ZMod p} (hind : iIndepFun Y P)
    (hident : ∀ i : Fin 3, IdentDistrib (Y i) (Y 0) P P)
    (hbound : ∀ x : ZMod p, P.real {ω | Y 0 ω = x} ≤ lam) :
    sSup (Set.range fun x : ZMod p ↦ P.real {ω | ∑ i : Fin 3, Y i ω = x}) ≤
      c3LambdaConst lam₀ * lam :=
  rem_general_three_lt_one_core (fun hS2 hSp ↦ uniformTupleMeasure_three_sup_le hS2 hSp)
    hlam₀ hlam hp hind hident hbound

end Papers.arxiv_2602_16595
