module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende, David Engström,
   Yassine Ghannane, Duri Andrea Janett, Artur Riazanov, "Average-Case Hardness of
   Binary-Encoded Clique in Proof and Communication Complexity", arXiv:2605.10941,
   https://arxiv.org/abs/2605.10941. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10941.RandCommBase
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2 Counterexamples at `γ = 0.9` to Literal Claims 6.4 and 6.5

This module gives compiling counterexamples refuting the literal `γ = 0.9` parameter in Claims 6.4
(`claim:some-unfixed`) and 6.5 (`claim:all-fixed`) of `sec-binCliqueRandComm.tex:52, 70-109`, even
for symmetrically `s`-almost-complete graphs (`IsSymAlmostComplete`).

## Main definitions

* `Papers.arxiv_2605_10941.parityCounterexampleGraph`: symmetrically `16`-almost-complete graph
  on `k = 2`, `h = 5` (`n = 1024`).
* `Papers.arxiv_2605_10941.doubleParityGraph`: symmetrically `1024`-almost-complete graph on
  `k = 2`, `h = 12` (`n = 2^24`).

## Main results

* `Papers.arxiv_2605_10941.not_claim_some_unfixed_gamma_09`: refutes literal Claim 6.4 at
  `γ = 0.9`.
* `Papers.arxiv_2605_10941.not_claim_all_fixed_gamma_09`: refutes literal Claim 6.5 at `γ = 0.9`
  with an explicit valid `0.9`-subcube-like partition tree rooted at `univ × univ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_10941

open scoped BigOperators
open Finset Cslib.Communication Cslib.Communication.Lifting

section Gamma09Counterexamples

/-- Sum of bits modulo 2 of a vector `v : Fin m → Fin 2` over a subset of coordinates. -/
@[expose] def parityOn {m : ℕ} (T : Finset (Fin m)) (v : Fin m → Fin 2) : ZMod 2 :=
  ∑ i ∈ T, ((v i).val : ZMod 2)

/-- Parity coset `{v : Fin m → Fin 2 | parityOn T v = c}`. -/
@[expose] def parityCoset {m : ℕ} (T : Finset (Fin m)) (c : ZMod 2) :
    Finset (Fin m → Fin 2) :=
  Finset.univ.filter fun v ↦ parityOn T v = c

private theorem fin2_eq_of_zmod2 {a b : Fin 2} (h : (a.val : ZMod 2) = (b.val : ZMod 2)) :
    a = b := by
  revert a b; decide

private theorem card_parityCoset_filter_agree_le {m : ℕ} {T S : Finset (Fin m)} (c : ZMod 2)
    (α : Fin m → Fin 2) (hTne : (T \ S).Nonempty) :
    ((parityCoset T c).filter fun v ↦ ∀ i ∈ S, v i = α i).card ≤ 2 ^ (m - S.card - 1) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hTne
  have hi₀T : i₀ ∈ T := (Finset.mem_sdiff.1 hi₀).1
  have hi₀S : i₀ ∉ S := (Finset.mem_sdiff.1 hi₀).2
  let Free : Finset (Fin m) := (Finset.univ \ S).erase i₀
  have hFree_card : Free.card = m - S.card - 1 := by
    have hmem : i₀ ∈ Finset.univ \ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hi₀S⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin]
  have hinj : Set.InjOn (fun v : Fin m → Fin 2 ↦ fun i : Free ↦ v i.1)
      (((parityCoset T c).filter fun v ↦ ∀ i ∈ S, v i = α i) : Set _) := by
    intro v₁ hv₁ v₂ hv₂ heq
    rcases Finset.mem_filter.1 (Finset.mem_coe.1 hv₁) with ⟨hv₁P, hv₁S⟩
    rcases Finset.mem_filter.1 (Finset.mem_coe.1 hv₂) with ⟨hv₂P, hv₂S⟩
    have hagree : ∀ j : Fin m, j ≠ i₀ → v₁ j = v₂ j := by
      intro j hj0
      by_cases hjS : j ∈ S
      · exact (hv₁S j hjS).trans (hv₂S j hjS).symm
      · exact congrFun heq ⟨j, Finset.mem_erase.2
          ⟨hj0, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hjS⟩⟩⟩
    funext i
    by_cases hi0 : i = i₀
    · rw [hi0]
      have hp1 : parityOn T v₁ = c := (Finset.mem_filter.1 hv₁P).2
      have hp2 : parityOn T v₂ = c := (Finset.mem_filter.1 hv₂P).2
      rw [parityOn, ← Finset.add_sum_erase _ _ hi₀T] at hp1 hp2
      have hrest : ∑ j ∈ T.erase i₀, ((v₁ j).val : ZMod 2) =
          ∑ j ∈ T.erase i₀, ((v₂ j).val : ZMod 2) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hagree j (Finset.mem_erase.1 hj).1]
      rw [hrest] at hp1
      exact fin2_eq_of_zmod2 (add_right_cancel (hp1.trans hp2.symm))
    · exact hagree i hi0
  calc ((parityCoset T c).filter fun v ↦ ∀ i ∈ S, v i = α i).card
      = (((parityCoset T c).filter fun v ↦ ∀ i ∈ S, v i = α i).image
          fun v (i : Free) ↦ v i.1).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Free → Fin 2) := Finset.card_le_univ _
    _ = 2 ^ (m - S.card - 1) := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fintype.card_coe, hFree_card]

private theorem card_parityCoset_univ {m : ℕ} (hm : 1 ≤ m) (c : ZMod 2) :
    (parityCoset (Finset.univ : Finset (Fin m)) c).card = 2 ^ (m - 1) := by
  classical
  have hle : ∀ d : ZMod 2, (parityCoset (Finset.univ : Finset (Fin m)) d).card ≤ 2 ^ (m - 1) := by
    intro d
    have hne : ((Finset.univ : Finset (Fin m)) \ ∅).Nonempty := by
      rw [Finset.sdiff_empty]; exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have h := card_parityCoset_filter_agree_le (T := Finset.univ) (S := ∅) d (fun _ ↦ 0) hne
    simpa using h
  have hsum : (parityCoset (Finset.univ : Finset (Fin m)) 0).card +
      (parityCoset (Finset.univ : Finset (Fin m)) 1).card = 2 ^ m := by
    have hdisj : Disjoint (parityCoset (Finset.univ : Finset (Fin m)) 0)
        (parityCoset (Finset.univ : Finset (Fin m)) 1) := by
      rw [Finset.disjoint_left]
      intro v h0 h1
      have ha := (Finset.mem_filter.1 h0).2
      have hb := (Finset.mem_filter.1 h1).2
      exact absurd (ha.symm.trans hb) (by decide)
    have hunion : parityCoset (Finset.univ : Finset (Fin m)) 0 ∪
        parityCoset (Finset.univ : Finset (Fin m)) 1 = Finset.univ := by
      ext v
      simp only [Finset.mem_union, parityCoset, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact hz2 _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_pi]
    simp
  have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    have : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    conv_lhs => rw [this, pow_succ]
    ring
  have h0 := hle 0; have h1 := hle 1
  have hz2 : c = 0 ∨ c = 1 := by revert c; decide
  rcases hz2 with rfl | rfl <;> omega

private theorem parityCoset_univ_10_isSpread (c : ZMod 2) :
    IsSpread (9 / 10 : ℝ) Finset.univ (parityCoset (Finset.univ : Finset (Fin 10)) c) := by
  intro S _ hSne α
  rw [card_parityCoset_univ (by omega)]
  by_cases hSu : S = Finset.univ
  · subst hSu
    have hle1 : ((parityCoset (Finset.univ : Finset (Fin 10)) c).filter
        fun v ↦ ∀ i ∈ Finset.univ, v i = α i).card ≤ 1 := by
      have hsub : (parityCoset (Finset.univ : Finset (Fin 10)) c).filter
          (fun v ↦ ∀ i ∈ Finset.univ, v i = α i) ⊆ {α} := by
        intro v hv
        rw [Finset.mem_singleton]
        funext i
        exact (Finset.mem_filter.1 hv).2 i (Finset.mem_univ _)
      exact (Finset.card_le_card hsub).trans (by simp)
    have h1r : (((parityCoset (Finset.univ : Finset (Fin 10)) c).filter
        fun v ↦ ∀ i ∈ Finset.univ, v i = α i).card : ℝ) ≤ 1 := by exact_mod_cast hle1
    have hpow : ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ (Finset.univ : Finset (Fin 10)).card = (2 ^ 9 : ℝ) := by
      rw [Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hpow]; push_cast; linarith
  · have hne : ((Finset.univ : Finset (Fin 10)) \ S).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hSu (Finset.eq_univ_iff_forall.2 fun i ↦ hsub (Finset.mem_univ i))
    have hle := card_parityCoset_filter_agree_le c α hne
    have hScard_le : S.card ≤ 9 := by
      have h1 : S.card ≤ 10 := by simpa using Finset.card_le_univ S
      have h2 : S.card ≠ 10 := fun heq ↦ hSu (Finset.eq_univ_of_card S (by simpa using heq))
      omega
    have hpow_le : ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ S.card ≤ (2 : ℝ) ^ S.card := by
      apply pow_le_pow_left₀ (by positivity)
      calc (2 : ℝ) ^ (9 / 10 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hler : (((parityCoset (Finset.univ : Finset (Fin 10)) c).filter
        fun v ↦ ∀ i ∈ S, v i = α i).card : ℝ) ≤ ((2 ^ (10 - S.card - 1) : ℕ) : ℝ) := by
      exact_mod_cast hle
    calc (((parityCoset (Finset.univ : Finset (Fin 10)) c).filter
            fun v ↦ ∀ i ∈ S, v i = α i).card : ℝ) * ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ S.card
        ≤ ((2 ^ (10 - S.card - 1) : ℕ) : ℝ) * (2 : ℝ) ^ S.card :=
          mul_le_mul hler hpow_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (10 - S.card - 1 + S.card) := by push_cast; rw [← pow_add]
      _ = ((2 ^ (10 - 1) : ℕ) : ℝ) := by
          have : 10 - S.card - 1 + S.card = 9 := by omega
          rw [this]; norm_num

/-- Parity of an `h`-bit boolean vector `u : Fin h → Bool` in `ZMod 2`. -/
@[expose] def boolParity {h : ℕ} (u : Fin h → Bool) : ZMod 2 :=
  ∑ j : Fin h, ((boolEquivFin2 (u j)).val : ZMod 2)

private theorem card_boolParity_eq {h : ℕ} (hh : 1 ≤ h) (target : ZMod 2) :
    (Finset.univ.filter fun u : Fin h → Bool ↦ boolParity u = target).card = 2 ^ (h - 1) := by
  classical
  let e : (Fin h → Bool) ≃ (Fin h → Fin 2) := Equiv.piCongrRight fun _ ↦ boolEquivFin2
  have heq : (Finset.univ.filter fun u : Fin h → Bool ↦ boolParity u = target).card =
      (parityCoset (Finset.univ : Finset (Fin h)) target).card := by
    refine Finset.card_bij (fun u _ ↦ e u) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hu).2⟩
    · intro u₁ _ u₂ _ h; exact e.injective h
    · intro v hv
      refine ⟨e.symm v, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply v⟩
      simpa [boolParity, parityOn, e] using (Finset.mem_filter.1 hv).2
  exact heq.trans (card_parityCoset_univ hh target)

/-- Counterexample graph `G_parity` on `k = 2` blocks of size `n = 2^10 = 1024` (`h = 5`):
vertices `(0, x₀, y₀)` and `(1, x₁, y₁)` are non-adjacent iff
`parity(x₀) + parity(x₁) + parity(y₀) + parity(y₁) = 0 (mod 2)`. -/
@[expose] def parityCounterexampleGraph : SimpleGraph (Fin 2 × (Fin (2 * 5) → Bool)) where
  Adj u v := u.1 ≠ v.1 ∧
    boolParity (splitHalfEquiv 5 u.2).1 + boolParity (splitHalfEquiv 5 v.2).1 +
    boolParity (splitHalfEquiv 5 u.2).2 + boolParity (splitHalfEquiv 5 v.2).2 ≠ 0
  symm := ⟨fun u v ⟨h1, h2⟩ ↦ ⟨h1.symm, fun h0 ↦ h2 (by linear_combination h0)⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ ↦ h1 rfl⟩

/-- `parityCounterexampleGraph` is symmetrically `16`-almost-complete (`s = 16`). -/
theorem parityCounterexampleGraph_isSymAlmostComplete :
    IsSymAlmostComplete parityCounterexampleGraph 16 := by
  classical
  refine isSymAlmostComplete_of_card_le ?_ ?_
  · intro i j hij x_i y_i x_j _
    have hfilt : (Finset.univ.filter fun y_j : Fin 5 → Bool ↦
        ¬ parityCounterexampleGraph.Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)) =
        Finset.univ.filter fun y_j : Fin 5 → Bool ↦
          boolParity y_j = -(boolParity x_i + boolParity x_j + boolParity y_i) := by
      ext y_j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, parityCounterexampleGraph,
        mkHalfVertex_fst, splitHalfEquiv_mkHalfVertex, not_and, not_not]
      constructor
      · intro h; linear_combination h hij
      · intro h _; linear_combination h
    rw [hfilt, card_boolParity_eq (by omega)]
    norm_num
  · intro i j hij x_i y_i y_j _
    have hfilt : (Finset.univ.filter fun x_j : Fin 5 → Bool ↦
        ¬ parityCounterexampleGraph.Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)) =
        Finset.univ.filter fun x_j : Fin 5 → Bool ↦
          boolParity x_j = -(boolParity x_i + boolParity y_i + boolParity y_j) := by
      ext x_j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, parityCounterexampleGraph,
        mkHalfVertex_fst, splitHalfEquiv_mkHalfVertex, not_and, not_not]
      constructor
      · intro h; linear_combination h hij
      · intro h _; linear_combination h
    rw [hfilt, card_boolParity_eq (by omega)]
    norm_num

private theorem parityOn_univ_eq_add_blocks {h : ℕ} (v : Fin (2 * h) → Fin 2) :
    parityOn Finset.univ v =
      boolParity (decodeBlock (k := 2) (h := h) v 0) +
      boolParity (decodeBlock (k := 2) (h := h) v 1) := by
  simp only [parityOn, boolParity, decodeBlock_apply, Equiv.apply_symm_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- **Counterexample to literal Claim 6.4 (`claim:some-unfixed`) at `γ = 0.9`**
(`sec-binCliqueRandComm.tex:52, 70-81`): even for a **symmetrically** `16`-almost-complete graph
`G` on `k = 2` blocks of size `n = 2^10 = 1024` (`h = 5`), there exists a `0.9`-subcube-like
rectangle `R = X × Y` with `I = J = ∅` (so `D = ∅` and `{0, 1} ⊈ D`) on which **every**
`(x, y) ∈ X × Y` yields a non-edge (`Pr[non-edge | R] = 1`), strictly exceeding the claimed bound
`s / n^0.45 = 16 / 1024^0.45 = 1 / √2 < 1`. -/
theorem not_claim_some_unfixed_gamma_09 :
    let G := parityCounterexampleGraph
    let s : ℝ := 16
    let X := parityCoset (Finset.univ : Finset (Fin (2 * 5))) 0
    let Y := parityCoset (Finset.univ : Finset (Fin (2 * 5))) 0
    IsSymAlmostComplete G s ∧
    IsSubcubeLikeRect (9 / 10 : ℝ) X Y ∅ ∅ ∧
    ((0 : Fin 2) ∉ blocksOf (k := 2) (h := 5) ∅ ∪ blocksOf (k := 2) (h := 5) ∅) ∧
    (∀ x ∈ X, ∀ y ∈ Y,
      ¬ G.Adj (mkHalfVertex 0 (decodeBlock x 0) (decodeBlock y 0))
        (mkHalfVertex 1 (decodeBlock x 1) (decodeBlock y 1))) ∧
    s / (2 ^ (2 * 5) : ℝ) ^ (9 / 20 : ℝ) < 1 := by
  refine ⟨parityCounterexampleGraph_isSymAlmostComplete, ?_,
    by rw [blocksOf_empty]; simp, ?_, ?_⟩
  · refine ⟨Finset.card_pos.1 (by rw [card_parityCoset_univ (by omega)]; norm_num),
      Finset.card_pos.1 (by rw [card_parityCoset_univ (by omega)]; norm_num),
      ⟨fun _ ↦ 0, by simp⟩, ⟨fun _ ↦ 0, by simp⟩, ?_, ?_⟩
    · simpa using parityCoset_univ_10_isSpread 0
    · simpa using parityCoset_univ_10_isSpread 0
  · intro x hx y hy hadj
    have hpx : parityOn Finset.univ x = 0 := (Finset.mem_filter.1 hx).2
    have hpy : parityOn Finset.univ y = 0 := (Finset.mem_filter.1 hy).2
    rw [parityOn_univ_eq_add_blocks] at hpx hpy
    have hne := hadj.2
    simp only [splitHalfEquiv_mkHalfVertex] at hne
    apply hne
    linear_combination hpx + hpy
  · rw [div_lt_one (by positivity)]
    have hpow : (2 ^ (2 * 5) : ℝ) ^ (9 / 20 : ℝ) = (2 : ℝ) ^ (9 / 2 : ℝ) := by
      rw [show (2 ^ (2 * 5) : ℝ) = (2 : ℝ) ^ (10 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hpow, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

/-- Lower 6-bit parity of a 12-bit half-vertex vector. -/
@[expose] def halfParityLo (u : Fin 12 → Bool) : ZMod 2 :=
  ∑ j : Fin 6, ((boolEquivFin2 (u ⟨j.1, by omega⟩)).val : ZMod 2)

/-- Upper 6-bit parity of a 12-bit half-vertex vector. -/
@[expose] def halfParityHi (u : Fin 12 → Bool) : ZMod 2 :=
  ∑ j : Fin 6, ((boolEquivFin2 (u ⟨j.1 + 6, by omega⟩)).val : ZMod 2)

/-- Symmetrically `1024`-almost-complete graph on `k = 2` blocks of size `n = 2^24` (`h = 12`)
defined by two disjoint 6-bit parity equations. -/
@[expose] def doubleParityGraph : SimpleGraph (Fin 2 × (Fin (2 * 12) → Bool)) where
  Adj u v := u.1 ≠ v.1 ∧
    ¬ (halfParityLo (splitHalfEquiv 12 u.2).1 + halfParityLo (splitHalfEquiv 12 v.2).1 +
        halfParityLo (splitHalfEquiv 12 u.2).2 + halfParityLo (splitHalfEquiv 12 v.2).2 = 0 ∧
       halfParityHi (splitHalfEquiv 12 u.2).1 + halfParityHi (splitHalfEquiv 12 v.2).1 +
        halfParityHi (splitHalfEquiv 12 u.2).2 + halfParityHi (splitHalfEquiv 12 v.2).2 = 0)
  symm := ⟨fun u v ⟨h1, h2⟩ ↦ ⟨h1.symm, fun ⟨ha, hb⟩ ↦ h2
    ⟨by linear_combination ha, by linear_combination hb⟩⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ ↦ h1 rfl⟩

private theorem card_doubleHalfParity_eq (t₁ t₂ : ZMod 2) :
    (Finset.univ.filter fun u : Fin 12 → Bool ↦
      halfParityLo u = t₁ ∧ halfParityHi u = t₂).card = 1024 := by
  classical
  let e : (Fin 12 → Bool) ≃ ((Fin 6 → Bool) × (Fin 6 → Bool)) :=
    { toFun := fun u ↦ (fun j ↦ u ⟨j.1, by omega⟩, fun j ↦ u ⟨j.1 + 6, by omega⟩)
      invFun := fun p j ↦ if hj : j.1 < 6 then p.1 ⟨j.1, hj⟩ else p.2 ⟨j.1 - 6, by omega⟩
      left_inv := fun u ↦ by
        funext j; by_cases hj : j.1 < 6
        · simp [hj]
        · simp only [hj, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨u₁, u₂⟩ ↦ by
        apply Prod.ext
        · funext j; simp [j.isLt]
        · funext j
          have hnot : ¬ j.1 + 6 < 6 := by omega
          simp only [hnot, ↓reduceDIte]
          have hsub : (⟨j.1 + 6 - 6, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp only; omega)
          rw [hsub] }
  have hbij : (Finset.univ.filter fun u : Fin 12 → Bool ↦
      halfParityLo u = t₁ ∧ halfParityHi u = t₂).card =
      ((Finset.univ.filter fun u₁ : Fin 6 → Bool ↦ boolParity u₁ = t₁) ×ˢ
        (Finset.univ.filter fun u₂ : Fin 6 → Bool ↦ boolParity u₂ = t₂)).card := by
    refine Finset.card_bij (fun u _ ↦ e u) ?_ ?_ ?_
    · intro u hu
      rcases (Finset.mem_filter.1 hu).2 with ⟨h1, h2⟩
      exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩⟩
    · intro u₁ _ u₂ _ h; exact e.injective h
    · intro p hp
      rcases Finset.mem_product.1 hp with ⟨hp1, hp2⟩
      refine ⟨e.symm p, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply p⟩
      · have h1 := (Finset.mem_filter.1 hp1).2
        simpa [halfParityLo, boolParity, e] using h1
      · have h2 := (Finset.mem_filter.1 hp2).2
        have heq : halfParityHi (e.symm p) = boolParity p.2 := by
          simp only [halfParityHi, boolParity, e, Equiv.coe_fn_symm_mk]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hnot : ¬ j.1 + 6 < 6 := by omega
          simp only [hnot, ↓reduceDIte]
          have hsub : (⟨j.1 + 6 - 6, by omega⟩ : Fin 6) = j := by
            apply Fin.ext; dsimp only; omega
          rw [hsub]
        rwa [heq]
  rw [hbij, Finset.card_product, card_boolParity_eq (by omega), card_boolParity_eq (by omega)]
  norm_num

theorem doubleParityGraph_isSymAlmostComplete :
    IsSymAlmostComplete doubleParityGraph 1024 := by
  classical
  refine isSymAlmostComplete_of_card_le ?_ ?_
  · intro i j hij x_i y_i x_j _
    have hfilt : (Finset.univ.filter fun y_j : Fin 12 → Bool ↦
        ¬ doubleParityGraph.Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)) =
        Finset.univ.filter fun y_j : Fin 12 → Bool ↦
          halfParityLo y_j = -(halfParityLo x_i + halfParityLo x_j + halfParityLo y_i) ∧
          halfParityHi y_j = -(halfParityHi x_i + halfParityHi x_j + halfParityHi y_i) := by
      ext y_j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, doubleParityGraph,
        mkHalfVertex_fst, splitHalfEquiv_mkHalfVertex]
      constructor
      · intro h
        rw [not_and, not_not] at h
        rcases h hij with ⟨h1, h2⟩
        exact ⟨by linear_combination h1, by linear_combination h2⟩
      · rintro ⟨h1, h2⟩ ⟨_, hne⟩
        exact hne ⟨by linear_combination h1, by linear_combination h2⟩
    rw [hfilt, card_doubleHalfParity_eq]; norm_num
  · intro i j hij x_i y_i y_j _
    have hfilt : (Finset.univ.filter fun x_j : Fin 12 → Bool ↦
        ¬ doubleParityGraph.Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)) =
        Finset.univ.filter fun x_j : Fin 12 → Bool ↦
          halfParityLo x_j = -(halfParityLo x_i + halfParityLo y_i + halfParityLo y_j) ∧
          halfParityHi x_j = -(halfParityHi x_i + halfParityHi y_i + halfParityHi y_j) := by
      ext x_j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, doubleParityGraph,
        mkHalfVertex_fst, splitHalfEquiv_mkHalfVertex]
      constructor
      · intro h
        rw [not_and, not_not] at h
        rcases h hij with ⟨h1, h2⟩
        exact ⟨by linear_combination h1, by linear_combination h2⟩
      · rintro ⟨h1, h2⟩ ⟨_, hne⟩
        exact hne ⟨by linear_combination h1, by linear_combination h2⟩
    rw [hfilt, card_doubleHalfParity_eq]; norm_num

private def doubleLoCoords : Finset (Fin (2 * 12)) :=
  Finset.univ.filter fun idx ↦ (finProdFinEquiv.symm idx).2.1 < 6

private def doubleHiCoords : Finset (Fin (2 * 12)) :=
  Finset.univ.filter fun idx ↦ 6 ≤ (finProdFinEquiv.symm idx).2.1

private def doubleCoset (c₁ c₂ : ZMod 2) : Finset (Fin (2 * 12) → Fin 2) :=
  Finset.univ.filter fun v ↦ parityOn doubleLoCoords v = c₁ ∧ parityOn doubleHiCoords v = c₂

private theorem disjoint_doubleLo_doubleHi : Disjoint doubleLoCoords doubleHiCoords := by
  rw [Finset.disjoint_left]
  intro idx h1 h2
  have ha := (Finset.mem_filter.1 h1).2
  have hb := (Finset.mem_filter.1 h2).2
  omega

/-- Direct injectivity bound for double-parity cosets filtered by `AgreeOn S α`. -/
private theorem doubleCoset_card_filter (c₁ c₂ : ZMod 2) (S : Finset (Fin (2 * 12)))
    (α : Fin (2 * 12) → Fin 2) :
    ((doubleCoset c₁ c₂).filter fun v ↦ ∀ i ∈ S, v i = α i).card ≤
      2 ^ (24 - S.card - (if (doubleLoCoords \ S).Nonempty then 1 else 0) -
        (if (doubleHiCoords \ S).Nonempty then 1 else 0)) := by
  classical
  let opt₁ : Finset (Fin (2 * 12)) :=
    if h : (doubleLoCoords \ S).Nonempty then {h.choose} else ∅
  let opt₂ : Finset (Fin (2 * 12)) :=
    if h : (doubleHiCoords \ S).Nonempty then {h.choose} else ∅
  have hopt₁_sub : opt₁ ⊆ doubleLoCoords \ S := by
    dsimp only [opt₁]; split_ifs with h
    · exact Finset.singleton_subset_iff.2 h.choose_spec
    · exact Finset.empty_subset _
  have hopt₂_sub : opt₂ ⊆ doubleHiCoords \ S := by
    dsimp only [opt₂]; split_ifs with h
    · exact Finset.singleton_subset_iff.2 h.choose_spec
    · exact Finset.empty_subset _
  have hdisj₁₂ : Disjoint opt₁ opt₂ :=
    disjoint_doubleLo_doubleHi.mono (hopt₁_sub.trans Finset.sdiff_subset)
      (hopt₂_sub.trans Finset.sdiff_subset)
  have hdisj_S : Disjoint (opt₁ ∪ opt₂) S :=
    Finset.disjoint_union_left.2 ⟨Disjoint.mono_left hopt₁_sub disjoint_sdiff_self_left,
      Disjoint.mono_left hopt₂_sub disjoint_sdiff_self_left⟩
  let Free : Finset (Fin (2 * 12)) := (Finset.univ \ S) \ (opt₁ ∪ opt₂)
  have hopt₁_card : opt₁.card = if (doubleLoCoords \ S).Nonempty then 1 else 0 := by
    dsimp only [opt₁]; split_ifs <;> simp
  have hopt₂_card : opt₂.card = if (doubleHiCoords \ S).Nonempty then 1 else 0 := by
    dsimp only [opt₂]; split_ifs <;> simp
  have hFree_card : Free.card = 24 - S.card - (if (doubleLoCoords \ S).Nonempty then 1 else 0) -
      (if (doubleHiCoords \ S).Nonempty then 1 else 0) := by
    have hsub : opt₁ ∪ opt₂ ⊆ Finset.univ \ S :=
      Finset.union_subset (hopt₁_sub.trans (Finset.sdiff_subset_sdiff (Finset.subset_univ _)
        Finset.Subset.rfl))
        (hopt₂_sub.trans (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl))
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_union_of_disjoint hdisj₁₂, hopt₁_card, hopt₂_card, Finset.card_univ,
      Fintype.card_fin]
    omega
  have hinj : Set.InjOn (fun v : Fin (2 * 12) → Fin 2 ↦ fun i : Free ↦ v i.1)
      (((doubleCoset c₁ c₂).filter fun v ↦ ∀ i ∈ S, v i = α i) : Set _) := by
    intro v₁ hv₁ v₂ hv₂ heq
    rcases Finset.mem_filter.1 (Finset.mem_coe.1 hv₁) with ⟨hv₁C, hv₁S⟩
    rcases Finset.mem_filter.1 (Finset.mem_coe.1 hv₂) with ⟨hv₂C, hv₂S⟩
    rcases (Finset.mem_filter.1 hv₁C).2 with ⟨h1lo, h1hi⟩
    rcases (Finset.mem_filter.1 hv₂C).2 with ⟨h2lo, h2hi⟩
    have hagree_out : ∀ idx : Fin (2 * 12), idx ∉ opt₁ ∪ opt₂ → v₁ idx = v₂ idx := by
      intro idx hnot
      by_cases hS : idx ∈ S
      · exact (hv₁S idx hS).trans (hv₂S idx hS).symm
      · exact congrFun heq ⟨idx, Finset.mem_sdiff.2
          ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hS⟩, hnot⟩⟩
    funext idx
    by_cases hmem : idx ∈ opt₁ ∪ opt₂
    · rcases Finset.mem_union.1 hmem with h1 | h2
      · have hne : (doubleLoCoords \ S).Nonempty := by
          by_contra h; simp [opt₁, h] at h1
        have hidx_eq : idx = hne.choose := by simpa [opt₁, hne] using h1
        subst hidx_eq
        have hlo_mem : hne.choose ∈ doubleLoCoords := (Finset.mem_sdiff.1 hne.choose_spec).1
        rw [parityOn, ← Finset.add_sum_erase _ _ hlo_mem] at h1lo h2lo
        have hrest : ∑ j ∈ doubleLoCoords.erase hne.choose, ((v₁ j).val : ZMod 2) =
            ∑ j ∈ doubleLoCoords.erase hne.choose, ((v₂ j).val : ZMod 2) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_ne : j ≠ hne.choose := (Finset.mem_erase.1 hj).1
          have hj_lo : j ∈ doubleLoCoords := (Finset.mem_erase.1 hj).2
          have hj_not : j ∉ opt₁ ∪ opt₂ := by
            rw [Finset.mem_union, not_or]
            refine ⟨by simp [opt₁, hne, hj_ne], fun hj2 ↦
              Finset.disjoint_left.1 disjoint_doubleLo_doubleHi hj_lo
                (Finset.sdiff_subset (hopt₂_sub hj2))⟩
          rw [hagree_out j hj_not]
        rw [hrest] at h1lo
        exact fin2_eq_of_zmod2 (add_right_cancel (h1lo.trans h2lo.symm))
      · have hne : (doubleHiCoords \ S).Nonempty := by
          by_contra h; simp [opt₂, h] at h2
        have hidx_eq : idx = hne.choose := by simpa [opt₂, hne] using h2
        subst hidx_eq
        have hhi_mem : hne.choose ∈ doubleHiCoords := (Finset.mem_sdiff.1 hne.choose_spec).1
        rw [parityOn, ← Finset.add_sum_erase _ _ hhi_mem] at h1hi h2hi
        have hrest : ∑ j ∈ doubleHiCoords.erase hne.choose, ((v₁ j).val : ZMod 2) =
            ∑ j ∈ doubleHiCoords.erase hne.choose, ((v₂ j).val : ZMod 2) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_ne : j ≠ hne.choose := (Finset.mem_erase.1 hj).1
          have hj_hi : j ∈ doubleHiCoords := (Finset.mem_erase.1 hj).2
          have hj_not : j ∉ opt₁ ∪ opt₂ := by
            rw [Finset.mem_union, not_or]
            refine ⟨fun hj1 ↦ Finset.disjoint_left.1 disjoint_doubleLo_doubleHi
                (Finset.sdiff_subset (hopt₁_sub hj1)) hj_hi, by simp [opt₂, hne, hj_ne]⟩
          rw [hagree_out j hj_not]
        rw [hrest] at h1hi
        exact fin2_eq_of_zmod2 (add_right_cancel (h1hi.trans h2hi.symm))
    · exact hagree_out idx hmem
  calc ((doubleCoset c₁ c₂).filter fun v ↦ ∀ i ∈ S, v i = α i).card
      = (((doubleCoset c₁ c₂).filter fun v ↦ ∀ i ∈ S, v i = α i).image
          fun v (i : Free) ↦ v i.1).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Free → Fin 2) := Finset.card_le_univ _
    _ = 2 ^ (24 - S.card - (if (doubleLoCoords \ S).Nonempty then 1 else 0) -
          (if (doubleHiCoords \ S).Nonempty then 1 else 0)) := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Fintype.card_coe, hFree_card]

private theorem doubleCoset_card_eq (c₁ c₂ : ZMod 2) :
    (doubleCoset c₁ c₂).card = 2 ^ 22 := by
  classical
  have hsum : ∑ p : ZMod 2 × ZMod 2, (doubleCoset p.1 p.2).card = 2 ^ 24 := by
    have hbij : (Finset.univ.biUnion fun p : ZMod 2 × ZMod 2 ↦ doubleCoset p.1 p.2) =
        (Finset.univ : Finset (Fin (2 * 12) → Fin 2)) := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨(parityOn doubleLoCoords v, parityOn doubleHiCoords v),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl⟩⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod 2 × ZMod 2)))
        (fun p : ZMod 2 × ZMod 2 ↦ doubleCoset p.1 p.2) := by
      intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have h1 := (Finset.mem_filter.1 hv₁).2
      have h2 := (Finset.mem_filter.1 hv₂).2
      exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
    rw [← Finset.card_biUnion hdisj, hbij, Finset.card_univ, Fintype.card_pi]
    simp
  have hle : ∀ p : ZMod 2 × ZMod 2, (doubleCoset p.1 p.2).card ≤ 2 ^ 22 := fun ⟨a, b⟩ ↦ by
    have h := doubleCoset_card_filter a b ∅ (fun _ ↦ 0)
    have h1 : (doubleLoCoords \ ∅).Nonempty := ⟨finProdFinEquiv (0, ⟨0, by omega⟩), by
      simp [doubleLoCoords]⟩
    have h2 : (doubleHiCoords \ ∅).Nonempty := ⟨finProdFinEquiv (0, ⟨6, by omega⟩), by
      simp [doubleHiCoords]⟩
    simp only [h1, h2, Finset.card_empty, Nat.sub_zero, ↓reduceIte] at h
    simpa using h
  by_contra hne
  have hlt : (doubleCoset c₁ c₂).card < 2 ^ 22 := lt_of_le_of_ne (hle (c₁, c₂)) hne
  have hsum_lt : ∑ p : ZMod 2 × ZMod 2, (doubleCoset p.1 p.2).card <
      ∑ _p : ZMod 2 × ZMod 2, 2 ^ 22 :=
    Finset.sum_lt_sum (fun p _ ↦ hle p) ⟨(c₁, c₂), Finset.mem_univ _, hlt⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
    smul_eq_mul] at hsum_lt
  omega

private theorem card_doubleLoCoords : doubleLoCoords.card = 12 := by
  have h : doubleLoCoords = (Finset.univ.filter fun q : Fin 2 × Fin 12 ↦ q.2.1 < 6).image
      finProdFinEquiv := by
    ext idx
    simp only [doubleLoCoords, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨finProdFinEquiv.symm idx, h, finProdFinEquiv.apply_symm_apply idx⟩
    · rintro ⟨q, hq, rfl⟩; simpa using hq
  rw [h, Finset.card_image_of_injective _ finProdFinEquiv.injective]
  decide

private theorem card_doubleHiCoords : doubleHiCoords.card = 12 := by
  have h : doubleHiCoords = (Finset.univ.filter fun q : Fin 2 × Fin 12 ↦ 6 ≤ q.2.1).image
      finProdFinEquiv := by
    ext idx
    simp only [doubleHiCoords, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨finProdFinEquiv.symm idx, h, finProdFinEquiv.apply_symm_apply idx⟩
    · rintro ⟨q, hq, rfl⟩; simpa using hq
  rw [h, Finset.card_image_of_injective _ finProdFinEquiv.injective]
  decide

private theorem doubleCoset_isSpread (c₁ c₂ : ZMod 2) :
    IsSpread (9 / 10 : ℝ) Finset.univ (doubleCoset c₁ c₂) := by
  intro S _ hSne α
  rw [doubleCoset_card_eq]
  have hle := doubleCoset_card_filter c₁ c₂ S α
  have hexp : ((24 - S.card - (if (doubleLoCoords \ S).Nonempty then 1 else 0) -
      (if (doubleHiCoords \ S).Nonempty then 1 else 0) : ℕ) : ℝ) +
      (9 / 10 : ℝ) * (S.card : ℝ) ≤ 22 := by
    split_ifs with h1 h2 h2
    · have hS22 : S.card ≤ 22 := by
        obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
        have hab : a ≠ b := fun heq ↦ by
          subst heq
          exact Finset.disjoint_left.1 disjoint_doubleLo_doubleHi
            (Finset.mem_sdiff.1 ha).1 (Finset.mem_sdiff.1 hb).1
        have hsub : S ⊆ (Finset.univ.erase a).erase b := fun x hx ↦
          Finset.mem_erase.2 ⟨fun heq ↦ (Finset.mem_sdiff.1 hb).2 (heq ▸ hx),
            Finset.mem_erase.2 ⟨fun heq ↦ (Finset.mem_sdiff.1 ha).2 (heq ▸ hx), Finset.mem_univ _⟩⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
        exact hc
      have hcast : ((24 - S.card - 1 - 1 : ℕ) : ℝ) = 22 - (S.card : ℝ) := by
        have : 24 - S.card - 1 - 1 + S.card = 22 := by omega
        linarith [show ((24 - S.card - 1 - 1 : ℕ) : ℝ) + (S.card : ℝ) = 22 by exact_mod_cast this]
      linarith
    · have hsub : doubleHiCoords ⊆ S := Finset.sdiff_eq_empty_iff_subset.1
        (Finset.not_nonempty_iff_eq_empty.1 h2)
      have hS12 : 12 ≤ S.card := by
        have := Finset.card_le_card hsub; rwa [card_doubleHiCoords] at this
      have hS23 : S.card ≤ 23 := by
        obtain ⟨a, ha⟩ := h1
        have hsub' : S ⊆ Finset.univ.erase a := fun x hx ↦
          Finset.mem_erase.2 ⟨fun heq ↦ (Finset.mem_sdiff.1 ha).2 (heq ▸ hx), Finset.mem_univ _⟩
        have hc := Finset.card_le_card hsub'
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
        exact hc
      have hcast : ((24 - S.card - 1 - 0 : ℕ) : ℝ) = 23 - (S.card : ℝ) := by
        have : 24 - S.card - 1 - 0 + S.card = 23 := by omega
        linarith [show ((24 - S.card - 1 - 0 : ℕ) : ℝ) + (S.card : ℝ) = 23 by exact_mod_cast this]
      have hS12r : (12 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS12
      linarith
    · have hsub : doubleLoCoords ⊆ S := Finset.sdiff_eq_empty_iff_subset.1
        (Finset.not_nonempty_iff_eq_empty.1 h1)
      have hS12 : 12 ≤ S.card := by
        have := Finset.card_le_card hsub; rwa [card_doubleLoCoords] at this
      have hS23 : S.card ≤ 23 := by
        obtain ⟨b, hb⟩ := h2
        have hsub' : S ⊆ Finset.univ.erase b := fun x hx ↦
          Finset.mem_erase.2 ⟨fun heq ↦ (Finset.mem_sdiff.1 hb).2 (heq ▸ hx), Finset.mem_univ _⟩
        have hc := Finset.card_le_card hsub'
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
        exact hc
      have hcast : ((24 - S.card - 0 - 1 : ℕ) : ℝ) = 23 - (S.card : ℝ) := by
        have : 24 - S.card - 0 - 1 + S.card = 23 := by omega
        linarith [show ((24 - S.card - 0 - 1 : ℕ) : ℝ) + (S.card : ℝ) = 23 by exact_mod_cast this]
      have hS12r : (12 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS12
      linarith
    · have hsub1 : doubleLoCoords ⊆ S := Finset.sdiff_eq_empty_iff_subset.1
        (Finset.not_nonempty_iff_eq_empty.1 h1)
      have hsub2 : doubleHiCoords ⊆ S := Finset.sdiff_eq_empty_iff_subset.1
        (Finset.not_nonempty_iff_eq_empty.1 h2)
      have hSu : S = Finset.univ := by
        ext idx; simp only [Finset.mem_univ, iff_true]
        by_cases hlt : (finProdFinEquiv.symm idx).2.1 < 6
        · exact hsub1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
        · exact hsub2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
      rw [hSu, Finset.card_univ, Fintype.card_fin]; norm_num
  have hler : (((doubleCoset c₁ c₂).filter fun v ↦ ∀ i ∈ S, v i = α i).card : ℝ) ≤
      (2 : ℝ) ^ ((24 - S.card - (if (doubleLoCoords \ S).Nonempty then 1 else 0) -
        (if (doubleHiCoords \ S).Nonempty then 1 else 0) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hle
  calc (((doubleCoset c₁ c₂).filter fun v ↦ ∀ i ∈ S, v i = α i).card : ℝ) *
        ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ S.card
      ≤ (2 : ℝ) ^ ((24 - S.card - (if (doubleLoCoords \ S).Nonempty then 1 else 0) -
          (if (doubleHiCoords \ S).Nonempty then 1 else 0) : ℕ) : ℝ) *
        (2 : ℝ) ^ ((9 / 10 : ℝ) * (S.card : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (9 / 10 : ℝ)), ← Real.rpow_mul (by norm_num)]
        exact mul_le_mul_of_nonneg_right hler (by positivity)
    _ = (2 : ℝ) ^ (((24 - S.card - (if (doubleLoCoords \ S).Nonempty then 1 else 0) -
          (if (doubleHiCoords \ S).Nonempty then 1 else 0) : ℕ) : ℝ) +
          (9 / 10 : ℝ) * (S.card : ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ (2 : ℝ) ^ (22 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 ^ 22 : ℕ) : ℝ) := by norm_num

private def idx00 : Fin (2 * 12) := finProdFinEquiv (0, (0 : Fin 12))
private def idx10 : Fin (2 * 12) := finProdFinEquiv (1, (0 : Fin 12))

private def twoFixIdx : Finset (Fin (2 * 12)) := {idx00, idx10}

private def doubleCosetFixed (c₁ c₂ : ZMod 2) (b₀ b₁ : Fin 2) :
    Finset (Fin (2 * 12) → Fin 2) :=
  (doubleCoset c₁ c₂).filter fun v ↦ v idx00 = b₀ ∧ v idx10 = b₁

private theorem idx00_ne_idx10 : idx00 ≠ idx10 := by
  intro h
  exact absurd (Prod.mk.inj (finProdFinEquiv.injective h)).1 (by decide)

private theorem doubleCosetFixed_card (c₁ c₂ : ZMod 2) (b₀ b₁ : Fin 2) :
    (doubleCosetFixed c₁ c₂ b₀ b₁).card = 2 ^ 20 := by
  classical
  have hsum : ∑ p : Fin 2 × Fin 2, (doubleCosetFixed c₁ c₂ p.1 p.2).card = 2 ^ 22 := by
    have hbij : (Finset.univ.biUnion fun p : Fin 2 × Fin 2 ↦ doubleCosetFixed c₁ c₂ p.1 p.2) =
        doubleCoset c₁ c₂ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, doubleCosetFixed, Finset.mem_filter]
      constructor
      · rintro ⟨_, h, _⟩; exact h
      · intro h; exact ⟨(v idx00, v idx10), h, rfl, rfl⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 2 × Fin 2)))
        (fun p : Fin 2 × Fin 2 ↦ doubleCosetFixed c₁ c₂ p.1 p.2) := by
      intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      have h1 := (Finset.mem_filter.1 hv₁).2
      have h2 := (Finset.mem_filter.1 hv₂).2
      exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
    rw [← Finset.card_biUnion hdisj, hbij, doubleCoset_card_eq]
  have hle : ∀ p : Fin 2 × Fin 2, (doubleCosetFixed c₁ c₂ p.1 p.2).card ≤ 2 ^ 20 := fun ⟨a, b⟩ ↦ by
    let α : Fin (2 * 12) → Fin 2 := fun idx ↦ if idx = idx00 then a else b
    have heq : doubleCosetFixed c₁ c₂ a b =
        (doubleCoset c₁ c₂).filter fun v ↦ ∀ i ∈ twoFixIdx, v i = α i := by
      ext v; simp [doubleCosetFixed, twoFixIdx, α, idx00_ne_idx10.symm]
    rw [heq]
    have h := doubleCoset_card_filter c₁ c₂ twoFixIdx α
    have hcard2 : twoFixIdx.card = 2 := Finset.card_pair idx00_ne_idx10
    have h1 : (doubleLoCoords \ twoFixIdx).Nonempty := by
      refine ⟨finProdFinEquiv (0, (1 : Fin 12)), Finset.mem_sdiff.2 ⟨by simp [doubleLoCoords], ?_⟩⟩
      simp only [twoFixIdx, idx00, idx10, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> intro h
      · exact absurd (Prod.mk.inj (finProdFinEquiv.injective h)).2 (by decide)
      · exact absurd (Prod.mk.inj (finProdFinEquiv.injective h)).1 (by decide)
    have h2 : (doubleHiCoords \ twoFixIdx).Nonempty := by
      refine ⟨finProdFinEquiv (0, (6 : Fin 12)), Finset.mem_sdiff.2 ⟨by simp [doubleHiCoords], ?_⟩⟩
      simp only [twoFixIdx, idx00, idx10, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor <;> intro h
      · exact absurd (Prod.mk.inj (finProdFinEquiv.injective h)).2 (by decide)
      · exact absurd (Prod.mk.inj (finProdFinEquiv.injective h)).1 (by decide)
    simp only [hcard2, h1, h2, ↓reduceIte] at h
    simpa using h
  by_contra hne
  have hlt : (doubleCosetFixed c₁ c₂ b₀ b₁).card < 2 ^ 20 := lt_of_le_of_ne (hle (b₀, b₁)) hne
  have hsum_lt : ∑ p : Fin 2 × Fin 2, (doubleCosetFixed c₁ c₂ p.1 p.2).card <
      ∑ _p : Fin 2 × Fin 2, 2 ^ 20 :=
    Finset.sum_lt_sum (fun p _ ↦ hle p) ⟨(b₀, b₁), Finset.mem_univ _, hlt⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at hsum_lt
  omega

private theorem doubleCosetFixed_isSpread (c₁ c₂ : ZMod 2) (b₀ b₁ : Fin 2) :
    IsSpread (9 / 10 : ℝ) (Finset.univ \ twoFixIdx) (doubleCosetFixed c₁ c₂ b₀ b₁) := by
  intro S hSsub hSne α
  rw [doubleCosetFixed_card]
  have hdisj : Disjoint S twoFixIdx :=
    Disjoint.mono_left hSsub disjoint_sdiff_self_left
  have hcard2 : twoFixIdx.card = 2 := Finset.card_pair idx00_ne_idx10
  let α' : Fin (2 * 12) → Fin 2 := fun idx ↦
    if idx = idx00 then b₀ else if idx = idx10 then b₁ else α idx
  have hsub : (doubleCosetFixed c₁ c₂ b₀ b₁).filter (fun v ↦ ∀ i ∈ S, v i = α i) ⊆
      (doubleCoset c₁ c₂).filter (fun v ↦ ∀ i ∈ S ∪ twoFixIdx, v i = α' i) := by
    intro v hv
    rcases Finset.mem_filter.1 hv with ⟨hvF, hvS⟩
    rcases Finset.mem_filter.1 hvF with ⟨hvC, hv0, hv1⟩
    refine Finset.mem_filter.2 ⟨hvC, fun idx hidx ↦ ?_⟩
    rcases Finset.mem_union.1 hidx with hS | hT
    · have hn0 : idx ≠ idx00 := fun h ↦ Finset.disjoint_left.1 hdisj hS (by simp [twoFixIdx, h])
      have hn1 : idx ≠ idx10 := fun h ↦ Finset.disjoint_left.1 hdisj hS (by simp [twoFixIdx, h])
      simp [α', hn0, hn1, hvS idx hS]
    · simp only [twoFixIdx, Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with rfl | rfl
      · simp [α', hv0]
      · simp [α', idx00_ne_idx10.symm, hv1]
  have hle := (Finset.card_le_card hsub).trans (doubleCoset_card_filter c₁ c₂ (S ∪ twoFixIdx) α')
  have hU_card : (S ∪ twoFixIdx).card = S.card + 2 := by
    rw [Finset.card_union_of_disjoint hdisj, hcard2]
  have h2_in_lo : twoFixIdx ⊆ doubleLoCoords := by
    intro idx hidx
    simp only [twoFixIdx, idx00, idx10, Finset.mem_insert, Finset.mem_singleton] at hidx
    rcases hidx with rfl | rfl <;> simp [doubleLoCoords]
  have hexp : ((24 - (S ∪ twoFixIdx).card -
      (if (doubleLoCoords \ (S ∪ twoFixIdx)).Nonempty then 1 else 0) -
      (if (doubleHiCoords \ (S ∪ twoFixIdx)).Nonempty then 1 else 0) : ℕ) : ℝ) +
      (9 / 10 : ℝ) * (S.card : ℝ) ≤ 20 := by
    rw [hU_card]
    split_ifs with h1 h2 h2
    · have hS20 : S.card ≤ 20 := by
        obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
        have hab : a ≠ b := fun heq ↦ by
          subst heq
          exact Finset.disjoint_left.1 disjoint_doubleLo_doubleHi
            (Finset.mem_sdiff.1 ha).1 (Finset.mem_sdiff.1 hb).1
        have hsub' : S ∪ twoFixIdx ⊆ (Finset.univ.erase a).erase b := fun x hx ↦
          Finset.mem_erase.2 ⟨fun heq ↦ (Finset.mem_sdiff.1 hb).2 (heq ▸ hx),
            Finset.mem_erase.2 ⟨fun heq ↦ (Finset.mem_sdiff.1 ha).2 (heq ▸ hx), Finset.mem_univ _⟩⟩
        have hc := Finset.card_le_card hsub'
        rw [hU_card, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
        omega
      have hcast : ((24 - (S.card + 2) - 1 - 1 : ℕ) : ℝ) = 20 - (S.card : ℝ) := by
        have : 24 - (S.card + 2) - 1 - 1 + S.card = 20 := by omega
        linarith [show ((24 - (S.card + 2) - 1 - 1 : ℕ) : ℝ) + (S.card : ℝ) = 20 by
          exact_mod_cast this]
      linarith
    · have hsubH : doubleHiCoords ⊆ S ∪ twoFixIdx := Finset.sdiff_eq_empty_iff_subset.1
        (Finset.not_nonempty_iff_eq_empty.1 h2)
      have hsubH' : doubleHiCoords ⊆ S := by
        intro x hx
        rcases Finset.mem_union.1 (hsubH hx) with hS | hT
        · exact hS
        · exact absurd hx (Finset.disjoint_left.1 disjoint_doubleLo_doubleHi (h2_in_lo hT))
      have hS12 : 12 ≤ S.card := by
        have := Finset.card_le_card hsubH'; rwa [card_doubleHiCoords] at this
      have hS21 : S.card ≤ 21 := by
        obtain ⟨a, ha⟩ := h1
        have hsub' : S ∪ twoFixIdx ⊆ Finset.univ.erase a := fun x hx ↦
          Finset.mem_erase.2 ⟨fun heq ↦ (Finset.mem_sdiff.1 ha).2 (heq ▸ hx), Finset.mem_univ _⟩
        have hc := Finset.card_le_card hsub'
        rw [hU_card, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin] at hc
        omega
      have hcast : ((24 - (S.card + 2) - 1 - 0 : ℕ) : ℝ) = 21 - (S.card : ℝ) := by
        have : 24 - (S.card + 2) - 1 - 0 + S.card = 21 := by omega
        linarith [show ((24 - (S.card + 2) - 1 - 0 : ℕ) : ℝ) + (S.card : ℝ) = 21 by
          exact_mod_cast this]
      have hS12r : (12 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS12
      linarith
    · have hsubL : doubleLoCoords ⊆ S ∪ twoFixIdx := Finset.sdiff_eq_empty_iff_subset.1
        (Finset.not_nonempty_iff_eq_empty.1 h1)
      have hS10 : 10 ≤ S.card := by
        have hc : doubleLoCoords.card ≤ (S ∪ twoFixIdx).card := Finset.card_le_card hsubL
        rw [card_doubleLoCoords, hU_card] at hc; omega
      have hS21 : S.card ≤ 21 := by
        obtain ⟨b, hb⟩ := h2
        have hsub' : S ∪ twoFixIdx ⊆ Finset.univ.erase b := fun x hx ↦
          Finset.mem_erase.2 ⟨fun heq ↦ (Finset.mem_sdiff.1 hb).2 (heq ▸ hx), Finset.mem_univ _⟩
        have hc := Finset.card_le_card hsub'
        rw [hU_card, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin] at hc
        omega
      have hcast : ((24 - (S.card + 2) - 0 - 1 : ℕ) : ℝ) = 21 - (S.card : ℝ) := by
        have : 24 - (S.card + 2) - 0 - 1 + S.card = 21 := by omega
        linarith [show ((24 - (S.card + 2) - 0 - 1 : ℕ) : ℝ) + (S.card : ℝ) = 21 by
          exact_mod_cast this]
      have hS10r : (10 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS10
      linarith
    · have hsub1 : doubleLoCoords ⊆ S ∪ twoFixIdx := Finset.sdiff_eq_empty_iff_subset.1
        (Finset.not_nonempty_iff_eq_empty.1 h1)
      have hsub2 : doubleHiCoords ⊆ S ∪ twoFixIdx := Finset.sdiff_eq_empty_iff_subset.1
        (Finset.not_nonempty_iff_eq_empty.1 h2)
      have hSu : S ∪ twoFixIdx = Finset.univ := by
        ext idx; simp only [Finset.mem_univ, iff_true]
        by_cases hlt : (finProdFinEquiv.symm idx).2.1 < 6
        · exact hsub1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
        · exact hsub2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
      have hS22 : S.card = 22 := by
        have := congrArg Finset.card hSu
        rw [hU_card, Finset.card_univ, Fintype.card_fin] at this; omega
      rw [hS22]; norm_num
  have hler : (((doubleCosetFixed c₁ c₂ b₀ b₁).filter fun v ↦ ∀ i ∈ S, v i = α i).card : ℝ) ≤
      (2 : ℝ) ^ ((24 - (S ∪ twoFixIdx).card -
        (if (doubleLoCoords \ (S ∪ twoFixIdx)).Nonempty then 1 else 0) -
        (if (doubleHiCoords \ (S ∪ twoFixIdx)).Nonempty then 1 else 0) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hle
  calc (((doubleCosetFixed c₁ c₂ b₀ b₁).filter fun v ↦ ∀ i ∈ S, v i = α i).card : ℝ) *
        ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ S.card
      ≤ (2 : ℝ) ^ ((24 - (S ∪ twoFixIdx).card -
          (if (doubleLoCoords \ (S ∪ twoFixIdx)).Nonempty then 1 else 0) -
          (if (doubleHiCoords \ (S ∪ twoFixIdx)).Nonempty then 1 else 0) : ℕ) : ℝ) *
        (2 : ℝ) ^ ((9 / 10 : ℝ) * (S.card : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (9 / 10 : ℝ)), ← Real.rpow_mul (by norm_num)]
        exact mul_le_mul_of_nonneg_right hler (by positivity)
    _ = (2 : ℝ) ^ (((24 - (S ∪ twoFixIdx).card -
          (if (doubleLoCoords \ (S ∪ twoFixIdx)).Nonempty then 1 else 0) -
          (if (doubleHiCoords \ (S ∪ twoFixIdx)).Nonempty then 1 else 0) : ℕ) : ℝ) +
          (9 / 10 : ℝ) * (S.card : ℝ)) := (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ (2 : ℝ) ^ (20 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 ^ 20 : ℕ) : ℝ) := by norm_num

private theorem doubleLo_parity_eq (v : Fin (2 * 12) → Fin 2) :
    parityOn doubleLoCoords v =
      halfParityLo (decodeBlock (k := 2) (h := 12) v 0) +
      halfParityLo (decodeBlock (k := 2) (h := 12) v 1) := by
  simp only [parityOn, halfParityLo, decodeBlock_apply, Equiv.apply_symm_apply]
  have hlo : doubleLoCoords =
      (Finset.univ.image fun j : Fin 6 ↦
        finProdFinEquiv ((0 : Fin 2), (⟨j.1, by omega⟩ : Fin 12))) ∪
      (Finset.univ.image fun j : Fin 6 ↦
        finProdFinEquiv ((1 : Fin 2), (⟨j.1, by omega⟩ : Fin 12))) := by
    ext idx
    simp only [doubleLoCoords, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image]
    constructor
    · intro hlt
      have h01 : (finProdFinEquiv.symm idx).1 = 0 ∨ (finProdFinEquiv.symm idx).1 = 1 := by
        generalize (finProdFinEquiv.symm idx).1 = a
        fin_cases a <;> simp
      rcases h01 with hfst | hfst
      · left
        refine ⟨⟨(finProdFinEquiv.symm idx).2.1, hlt⟩, ?_⟩
        have hpair : ((0 : Fin 2), (⟨(finProdFinEquiv.symm idx).2.1, by omega⟩ : Fin 12)) =
            finProdFinEquiv.symm idx := Prod.ext hfst.symm (Fin.ext rfl)
        rw [hpair]; exact finProdFinEquiv.apply_symm_apply idx
      · right
        refine ⟨⟨(finProdFinEquiv.symm idx).2.1, hlt⟩, ?_⟩
        have hpair : ((1 : Fin 2), (⟨(finProdFinEquiv.symm idx).2.1, by omega⟩ : Fin 12)) =
            finProdFinEquiv.symm idx := Prod.ext hfst.symm (Fin.ext rfl)
        rw [hpair]; exact finProdFinEquiv.apply_symm_apply idx
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> simp [j.isLt]
  have hdisj : Disjoint
      (Finset.univ.image fun j : Fin 6 ↦
        finProdFinEquiv ((0 : Fin 2), (⟨j.1, by omega⟩ : Fin 12)))
      (Finset.univ.image fun j : Fin 6 ↦
        finProdFinEquiv ((1 : Fin 2), (⟨j.1, by omega⟩ : Fin 12))) := by
    rw [Finset.disjoint_left]
    intro idx h1 h2
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j2, _, h2'⟩ := Finset.mem_image.1 h2
    exact absurd (Prod.mk.inj (finProdFinEquiv.injective h2')).1 (by decide)
  rw [hlo, Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image]
  · intro j₁ _ j₂ _ h
    exact Fin.ext (congrArg (Fin.val : Fin 12 → ℕ) (Prod.mk.inj (finProdFinEquiv.injective h)).2)
  · intro j₁ _ j₂ _ h
    exact Fin.ext (congrArg (Fin.val : Fin 12 → ℕ) (Prod.mk.inj (finProdFinEquiv.injective h)).2)

private theorem doubleHi_parity_eq (v : Fin (2 * 12) → Fin 2) :
    parityOn doubleHiCoords v =
      halfParityHi (decodeBlock (k := 2) (h := 12) v 0) +
      halfParityHi (decodeBlock (k := 2) (h := 12) v 1) := by
  simp only [parityOn, halfParityHi, decodeBlock_apply, Equiv.apply_symm_apply]
  have hhi : doubleHiCoords =
      (Finset.univ.image fun j : Fin 6 ↦
        finProdFinEquiv ((0 : Fin 2), (⟨j.1 + 6, by omega⟩ : Fin 12))) ∪
      (Finset.univ.image fun j : Fin 6 ↦
        finProdFinEquiv ((1 : Fin 2), (⟨j.1 + 6, by omega⟩ : Fin 12))) := by
    ext idx
    simp only [doubleHiCoords, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image]
    constructor
    · intro hge
      have hlt := (finProdFinEquiv.symm idx).2.isLt
      have h01 : (finProdFinEquiv.symm idx).1 = 0 ∨ (finProdFinEquiv.symm idx).1 = 1 := by
        generalize (finProdFinEquiv.symm idx).1 = a
        fin_cases a <;> simp
      rcases h01 with hfst | hfst
      · left
        refine ⟨⟨(finProdFinEquiv.symm idx).2.1 - 6, by omega⟩, ?_⟩
        have hpair : ((0 : Fin 2), (⟨(finProdFinEquiv.symm idx).2.1 - 6 + 6, by omega⟩ : Fin 12)) =
            finProdFinEquiv.symm idx := Prod.ext hfst.symm (Fin.ext (by dsimp only; omega))
        rw [hpair]; exact finProdFinEquiv.apply_symm_apply idx
      · right
        refine ⟨⟨(finProdFinEquiv.symm idx).2.1 - 6, by omega⟩, ?_⟩
        have hpair : ((1 : Fin 2), (⟨(finProdFinEquiv.symm idx).2.1 - 6 + 6, by omega⟩ : Fin 12)) =
            finProdFinEquiv.symm idx := Prod.ext hfst.symm (Fin.ext (by dsimp only; omega))
        rw [hpair]; exact finProdFinEquiv.apply_symm_apply idx
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> simp
  have hdisj : Disjoint
      (Finset.univ.image fun j : Fin 6 ↦
        finProdFinEquiv ((0 : Fin 2), (⟨j.1 + 6, by omega⟩ : Fin 12)))
      (Finset.univ.image fun j : Fin 6 ↦
        finProdFinEquiv ((1 : Fin 2), (⟨j.1 + 6, by omega⟩ : Fin 12))) := by
    rw [Finset.disjoint_left]
    intro idx h1 h2
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j2, _, h2'⟩ := Finset.mem_image.1 h2
    exact absurd (Prod.mk.inj (finProdFinEquiv.injective h2')).1 (by decide)
  rw [hhi, Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image]
  · intro j₁ _ j₂ _ h
    have := congrArg Fin.val (Prod.mk.inj (finProdFinEquiv.injective h)).2
    exact Fin.ext (by dsimp only at this; omega)
  · intro j₁ _ j₂ _ h
    have := congrArg Fin.val (Prod.mk.inj (finProdFinEquiv.injective h)).2
    exact Fin.ext (by dsimp only at this; omega)

/-- **Counterexample to literal Claim 6.5 (`claim:all-fixed`) at `γ = 0.9`**
(`sec-binCliqueRandComm.tex:52, 89-109`): on the symmetrically `1024`-almost-complete graph
`G = doubleParityGraph` (`k = 2, h = 12, n = 2^24, s = 1024`), there exists a valid
`0.9`-subcube-like partition tree `T` rooted at `univ × univ` (`I = J = ∅`) such that:
1. the set of leaves `ℓ ∈ T.leaves` with `{0, 1} ⊆ blocksOf ℓ.I ∪ blocksOf ℓ.J` is nonempty,
2. on **every** such leaf `ℓ` and **every** `(x, y) ∈ ℓ.X × ℓ.Y`, `(0, x₀, y₀)` and `(1, x₁, y₁)`
   are non-adjacent (`Pr[non-edge | {0, 1} ⊆ D_ℓ] = 1`),
3. yet `s / n^0.45 = 1024 / (2^24)^0.45 = 2^(-0.8) < 1`. -/
theorem not_claim_all_fixed_gamma_09 :
    let G := doubleParityGraph
    let s : ℝ := 1024
    IsSymAlmostComplete G s ∧
    ∃ T : SubcubeTree (2 * 12) Unit,
      T.X = Finset.univ ∧ T.Y = Finset.univ ∧ T.I = ∅ ∧ T.J = ∅ ∧
      T.Valid (9 / 10 : ℝ) (fun _ _ ↦ ()) ∧
      (∃ ℓ ∈ T.leaves, (0 : Fin 2) ∈ blocksOf ℓ.I ∪ blocksOf ℓ.J ∧
        (1 : Fin 2) ∈ blocksOf ℓ.I ∪ blocksOf ℓ.J) ∧
      (∀ ℓ ∈ T.leaves, (0 : Fin 2) ∈ blocksOf ℓ.I ∪ blocksOf ℓ.J →
        (1 : Fin 2) ∈ blocksOf ℓ.I ∪ blocksOf ℓ.J →
        ∀ x ∈ ℓ.X, ∀ y ∈ ℓ.Y,
          ¬ G.Adj (mkHalfVertex 0 (decodeBlock x 0) (decodeBlock y 0))
            (mkHalfVertex 1 (decodeBlock x 1) (decodeBlock y 1))) ∧
      s / (2 ^ (2 * 12) : ℝ) ^ (9 / 20 : ℝ) < 1 := by
  refine ⟨doubleParityGraph_isSymAlmostComplete, ?_⟩
  let z2Pairs : List (ZMod 2 × ZMod 2) := [(0, 0), (0, 1), (1, 0), (1, 1)]
  let f2Pairs : List (Fin 2 × Fin 2) := [(0, 0), (0, 1), (1, 0), (1, 1)]
  let aliceChild (c₁ c₂ d₁ d₂ : ZMod 2) : SubcubeTree (2 * 12) Unit :=
    if d₁ = c₁ ∧ d₂ = c₂ then
      .alice (doubleCoset d₁ d₂) (doubleCoset c₁ c₂) ∅ ∅
        (f2Pairs.map fun q ↦
          .leaf (doubleCosetFixed d₁ d₂ q.1 q.2) (doubleCoset c₁ c₂) twoFixIdx ∅ ())
    else
      .leaf (doubleCoset d₁ d₂) (doubleCoset c₁ c₂) ∅ ∅ ()
  let bobChild (c₁ c₂ : ZMod 2) : SubcubeTree (2 * 12) Unit :=
    .alice Finset.univ (doubleCoset c₁ c₂) ∅ ∅
      (z2Pairs.map fun d ↦ aliceChild c₁ c₂ d.1 d.2)
  let T : SubcubeTree (2 * 12) Unit :=
    .bob Finset.univ Finset.univ ∅ ∅ (z2Pairs.map fun c ↦ bobChild c.1 c.2)
  have hcoset_ne : ∀ c₁ c₂ : ZMod 2, (doubleCoset c₁ c₂).Nonempty := fun c₁ c₂ ↦
    Finset.card_pos.1 (by rw [doubleCoset_card_eq]; norm_num)
  have hfixed_ne : ∀ c₁ c₂ b₀ b₁, (doubleCosetFixed c₁ c₂ b₀ b₁).Nonempty := fun c₁ c₂ b₀ b₁ ↦
    Finset.card_pos.1 (by rw [doubleCosetFixed_card]; norm_num)
  have huniv_sp : IsSpread (9 / 10 : ℝ) (Finset.univ \ ∅)
      (Finset.univ : Finset (Fin (2 * 12) → Fin 2)) := by
    intro S _ _ α
    have hcard := card_mul_two_pow_le_of_fixed (m := 24) (I := S) (α := α)
      (X := Finset.univ.filter fun x : Fin 24 → Fin 2 ↦ ∀ i ∈ S, x i = α i)
      (fun _ hx ↦ (Finset.mem_filter.1 hx).2)
    have hpow : ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ S.card ≤ (2 : ℝ) ^ S.card := by
      apply pow_le_pow_left₀ (by positivity)
      calc (2 : ℝ) ^ (9 / 10 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h1 : (((Finset.univ.filter fun x : Fin 24 → Fin 2 ↦ ∀ i ∈ S, x i = α i).card : ℝ) *
        (2 : ℝ) ^ S.card) ≤ (2 ^ 24 : ℝ) := by exact_mod_cast hcard
    have hu : ((Finset.univ : Finset (Fin (2 * 12) → Fin 2)).card : ℝ) = (2 ^ 24 : ℝ) := by
      rw [Finset.card_univ, Fintype.card_pi]; norm_num
    rw [hu]
    exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans h1
  have hz2_pw : z2Pairs.Pairwise (fun p₁ p₂ ↦ Disjoint (doubleCoset p₁.1 p₁.2)
      (doubleCoset p₂.1 p₂.2)) := by
    have hdisj : ∀ a₁ a₂ b₁ b₂ : ZMod 2, (a₁, a₂) ≠ (b₁, b₂) →
        Disjoint (doubleCoset a₁ a₂) (doubleCoset b₁ b₂) := by
      intro a₁ a₂ b₁ b₂ hne
      rw [Finset.disjoint_left]
      intro v h1 h2
      have ha := (Finset.mem_filter.1 h1).2
      have hb := (Finset.mem_filter.1 h2).2
      exact hne (Prod.ext (ha.1.symm.trans hb.1) (ha.2.symm.trans hb.2))
    simp only [z2Pairs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨hdisj 0 0 0 1 (by decide), hdisj 0 0 1 0 (by decide), hdisj 0 0 1 1 (by decide)⟩,
      ⟨hdisj 0 1 1 0 (by decide), hdisj 0 1 1 1 (by decide)⟩,
      ⟨hdisj 1 0 1 1 (by decide), fun _ h ↦ False.elim h⟩⟩
  have hz2_cov : ∀ v : Fin (2 * 12) → Fin 2, ∃ p ∈ z2Pairs, v ∈ doubleCoset p.1 p.2 := by
    intro v
    have hmem : (parityOn doubleLoCoords v, parityOn doubleHiCoords v) ∈ z2Pairs := by
      have hz2 : ∀ x y : ZMod 2, (x, y) ∈ [(0, 0), (0, 1), (1, 0), (1, 1)] := by decide
      exact hz2 _ _
    exact ⟨_, hmem, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl⟩⟩
  have hf2_pw : ∀ d₁ d₂ : ZMod 2, f2Pairs.Pairwise (fun q₁ q₂ ↦
      Disjoint (doubleCosetFixed d₁ d₂ q₁.1 q₁.2) (doubleCosetFixed d₁ d₂ q₂.1 q₂.2)) := by
    intro d₁ d₂
    have hdisj : ∀ a₁ a₂ b₁ b₂ : Fin 2, (a₁, a₂) ≠ (b₁, b₂) →
        Disjoint (doubleCosetFixed d₁ d₂ a₁ a₂) (doubleCosetFixed d₁ d₂ b₁ b₂) := by
      intro a₁ a₂ b₁ b₂ hne
      rw [Finset.disjoint_left]
      intro v h1 h2
      have ha := (Finset.mem_filter.1 h1).2
      have hb := (Finset.mem_filter.1 h2).2
      exact hne (Prod.ext (ha.1.symm.trans hb.1) (ha.2.symm.trans hb.2))
    simp only [f2Pairs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨hdisj 0 0 0 1 (by decide), hdisj 0 0 1 0 (by decide), hdisj 0 0 1 1 (by decide)⟩,
      ⟨hdisj 0 1 1 0 (by decide), hdisj 0 1 1 1 (by decide)⟩,
      ⟨hdisj 1 0 1 1 (by decide), fun _ h ↦ False.elim h⟩⟩
  have hT_valid : T.Valid (9 / 10 : ℝ) (fun _ _ ↦ ()) := by
    refine .bob ⟨Finset.univ_nonempty, Finset.univ_nonempty, ⟨fun _ ↦ 0, by simp⟩,
      ⟨fun _ ↦ 0, by simp⟩, huniv_sp, huniv_sp⟩ ?_ ?_ ?_ ?_
    · intro bc hbc
      rw [List.mem_map] at hbc
      obtain ⟨⟨c₁, c₂⟩, _, rfl⟩ := hbc
      refine .alice ⟨Finset.univ_nonempty, hcoset_ne c₁ c₂, ⟨fun _ ↦ 0, by simp⟩,
        ⟨fun _ ↦ 0, by simp⟩, huniv_sp, by simpa using doubleCoset_isSpread c₁ c₂⟩ ?_ ?_ ?_ ?_
      · intro ac hac
        rw [List.mem_map] at hac
        obtain ⟨⟨d₁, d₂⟩, _, rfl⟩ := hac
        dsimp only [aliceChild]
        split_ifs with heq
        · refine .alice ⟨hcoset_ne d₁ d₂, hcoset_ne c₁ c₂, ⟨fun _ ↦ 0, by simp⟩,
            ⟨fun _ ↦ 0, by simp⟩, by simpa using doubleCoset_isSpread d₁ d₂,
            by simpa using doubleCoset_isSpread c₁ c₂⟩ ?_ ?_ ?_ ?_
          · intro lc hlc
            rw [List.mem_map] at hlc
            obtain ⟨⟨b₀, b₁⟩, _, rfl⟩ := hlc
            refine .leaf ⟨hfixed_ne d₁ d₂ b₀ b₁, hcoset_ne c₁ c₂, ?_,
              ⟨fun _ ↦ 0, by simp⟩, doubleCosetFixed_isSpread d₁ d₂ b₀ b₁,
              by simpa using doubleCoset_isSpread c₁ c₂⟩ (fun _ _ _ _ ↦ rfl)
            refine ⟨fun idx ↦ if idx = idx00 then b₀ else b₁, ?_⟩
            intro x hx i hi
            rcases (Finset.mem_filter.1 hx).2 with ⟨hx0, hx1⟩
            simp only [twoFixIdx, Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl
            · simpa using hx0
            · simpa [idx00_ne_idx10.symm] using hx1
          · intro lc hlc
            rw [List.mem_map] at hlc
            obtain ⟨⟨b₀, b₁⟩, _, rfl⟩ := hlc
            exact ⟨Finset.filter_subset _ _, rfl, Finset.empty_subset _, rfl⟩
          · rw [List.pairwise_map]; exact hf2_pw d₁ d₂
          · intro x hx
            have hmem : (x idx00, x idx10) ∈ f2Pairs := by
              have hf2 : ∀ a b : Fin 2, (a, b) ∈ [(0, 0), (0, 1), (1, 0), (1, 1)] := by decide
              exact hf2 _ _
            exact ⟨_, List.mem_map.2 ⟨_, hmem, rfl⟩, Finset.mem_filter.2 ⟨hx, rfl, rfl⟩⟩
        · exact .leaf ⟨hcoset_ne d₁ d₂, hcoset_ne c₁ c₂, ⟨fun _ ↦ 0, by simp⟩,
            ⟨fun _ ↦ 0, by simp⟩, by simpa using doubleCoset_isSpread d₁ d₂,
            by simpa using doubleCoset_isSpread c₁ c₂⟩ (fun _ _ _ _ ↦ rfl)
      · intro ac hac
        rw [List.mem_map] at hac
        obtain ⟨⟨d₁, d₂⟩, _, rfl⟩ := hac
        dsimp only [aliceChild]
        split_ifs <;> exact ⟨Finset.subset_univ _, rfl, Finset.empty_subset _, rfl⟩
      · rw [List.pairwise_map]
        refine hz2_pw.imp fun {p₁ p₂} hdisj ↦ ?_
        dsimp only [aliceChild]
        split_ifs <;> exact hdisj
      · intro x _
        obtain ⟨d, hd, hxd⟩ := hz2_cov x
        refine ⟨aliceChild c₁ c₂ d.1 d.2, List.mem_map.2 ⟨d, hd, rfl⟩, ?_⟩
        dsimp only [aliceChild]
        split_ifs <;> exact hxd
    · intro bc hbc
      rw [List.mem_map] at hbc
      obtain ⟨⟨c₁, c₂⟩, _, rfl⟩ := hbc
      exact ⟨rfl, Finset.subset_univ _, rfl, Finset.empty_subset _⟩
    · rw [List.pairwise_map]; exact hz2_pw
    · intro y _
      obtain ⟨c, hc, hyc⟩ := hz2_cov y
      exact ⟨bobChild c.1 c.2, List.mem_map.2 ⟨c, hc, rfl⟩, hyc⟩
  refine ⟨T, rfl, rfl, rfl, rfl, hT_valid, ?_, ?_, ?_⟩
  · refine ⟨⟨doubleCosetFixed 0 0 0 0, doubleCoset 0 0, twoFixIdx, ∅, ()⟩, ?_, ?_, ?_⟩
    · simp only [T, SubcubeTree.leaves_bob, List.mem_flatMap, List.mem_map]
      refine ⟨bobChild 0 0, ⟨(0, 0), by simp [z2Pairs], rfl⟩, ?_⟩
      simp only [bobChild, SubcubeTree.leaves_alice, List.mem_flatMap, List.mem_map]
      refine ⟨aliceChild 0 0 0 0, ⟨(0, 0), by simp [z2Pairs], rfl⟩, ?_⟩
      simp only [aliceChild, and_self, ↓reduceIte, SubcubeTree.leaves_alice, List.mem_flatMap,
        List.mem_map]
      exact ⟨_, ⟨(0, 0), by simp [f2Pairs], rfl⟩, by simp [SubcubeTree.leaves_leaf]⟩
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨idx00, by simp [twoFixIdx], by
        simp [idx00]⟩)
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨idx10, by simp [twoFixIdx], by
        simp [idx10]⟩)
  · intro ℓ hℓ h0 _ x hx y hy hadj
    simp only [T, SubcubeTree.leaves_bob, List.mem_flatMap, List.mem_map] at hℓ
    obtain ⟨_, ⟨⟨c₁, c₂⟩, _, rfl⟩, hℓ1⟩ := hℓ
    simp only [bobChild, SubcubeTree.leaves_alice, List.mem_flatMap, List.mem_map] at hℓ1
    obtain ⟨_, ⟨⟨d₁, d₂⟩, _, rfl⟩, hℓ2⟩ := hℓ1
    dsimp only [aliceChild] at hℓ2
    split_ifs at hℓ2 with heq
    · rcases heq with ⟨rfl, rfl⟩
      simp only [SubcubeTree.leaves_alice, List.mem_flatMap, List.mem_map] at hℓ2
      obtain ⟨_, ⟨⟨b₀, b₁⟩, _, rfl⟩, hℓ3⟩ := hℓ2
      rw [SubcubeTree.leaves_leaf, List.mem_singleton] at hℓ3
      subst hℓ3
      have hxC := (Finset.mem_filter.1 hx).1
      rcases (Finset.mem_filter.1 hxC).2 with ⟨hxlo, hxhi⟩
      rcases (Finset.mem_filter.1 hy).2 with ⟨hylo, hyhi⟩
      rw [doubleLo_parity_eq] at hxlo hylo
      rw [doubleHi_parity_eq] at hxhi hyhi
      apply hadj.2
      simp only [splitHalfEquiv_mkHalfVertex]
      have hz2_double : ∀ a : ZMod 2, a + a = 0 := by decide
      refine ⟨?_, ?_⟩
      · calc halfParityLo (decodeBlock x 0) + halfParityLo (decodeBlock x 1) +
            halfParityLo (decodeBlock y 0) + halfParityLo (decodeBlock y 1)
            = (halfParityLo (decodeBlock x 0) + halfParityLo (decodeBlock x 1)) +
              (halfParityLo (decodeBlock y 0) + halfParityLo (decodeBlock y 1)) := by ring
          _ = d₁ + d₁ := by rw [hxlo, hylo]
          _ = 0 := hz2_double d₁
      · calc halfParityHi (decodeBlock x 0) + halfParityHi (decodeBlock x 1) +
            halfParityHi (decodeBlock y 0) + halfParityHi (decodeBlock y 1)
            = (halfParityHi (decodeBlock x 0) + halfParityHi (decodeBlock x 1)) +
              (halfParityHi (decodeBlock y 0) + halfParityHi (decodeBlock y 1)) := by ring
          _ = d₂ + d₂ := by rw [hxhi, hyhi]
          _ = 0 := hz2_double d₂
    · rw [SubcubeTree.leaves_leaf, List.mem_singleton] at hℓ2
      subst hℓ2
      rw [blocksOf_empty] at h0
      simp at h0
  · rw [div_lt_one (by positivity)]
    have hpow : (2 ^ (2 * 12) : ℝ) ^ (9 / 20 : ℝ) = (2 : ℝ) ^ (54 / 5 : ℝ) := by
      rw [show (2 ^ (2 * 12) : ℝ) = (2 : ℝ) ^ (24 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hpow, show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℝ) by norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

end Gamma09Counterexamples

end Papers.arxiv_2605_10941
