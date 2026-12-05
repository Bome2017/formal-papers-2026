module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Enkai Zhang, "Sharp order-preserving integer models for short additive equalities",
arXiv:2609.08915, https://arxiv.org/abs/2609.08915. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_08915.CorankAndLattice
public import Papers.arxiv_2609_08915.L4Formula
public import Papers.arxiv_2609_08915.FiveSupport

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp Order-Preserving Models for Four-Letter Alphabets

Proof of the sharp universal four-letter bound `H_4(q) = q * (q + 1)` for `q ≥ 2` and `H_4(1) = 3`
(`M-thmA`, `M-thm:sharp-four-model`), the non-monotone `[0, 8, 3, 9]` Freiman-`3` witness
(`lines 650–657`), and the exact per-rank maxima `L_4(q)`, `q * (q + 1)`, `q ^ 2` across ranks
`0, 1, 2` (`M-rem:four-ranks`) from Section 5 (`M-sec:four`) of Enkai Zhang,
*Sharp order-preserving integer models for short additive equalities* (`arXiv:2609.08915`).

## Main declarations

- `hasNoShortRel_iff_shortRelRank_eq_zero`, `sharp_four_model`, `universalModelDiam_four_eq`,
  `sharp_four_model_one`, `universalModelDiam_four_one`, `theorem_A`.
- `four_non_monotone_freiman_witness`.
- `maxModelDiamOfRank`, `maxModelDiamOfRank_four_zero`, `maxModelDiamOfRank_four_one`,
  `maxModelDiamOfRank_four_two`, `four_ranks_table_two_to_five`.

## Source correspondence

- `M-thmA`, `M-thm:sharp-four-model` (lines 144–146, 596–648): `sharp_four_model`,
  `universalModelDiam_four_eq`, `sharp_four_model_one`, `universalModelDiam_four_one`, `theorem_A`.
- Section 5 order-reversal remark (lines 650–657): `four_non_monotone_freiman_witness`.
- `M-rem:four-ranks` (lines 659–677): `maxModelDiamOfRank`, `maxModelDiamOfRank_four_zero`,
  `maxModelDiamOfRank_four_one`, `maxModelDiamOfRank_four_two`, `four_ranks_table_two_to_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08915

section FourLetterUniversalBound

/-- For strictly increasing `T : Fin (n + 1) → ℝ`, `HasNoShortRel q T` holds iff
`shortRelRank q T = 0`. -/
theorem hasNoShortRel_iff_shortRelRank_eq_zero {n q : ℕ} {T : Fin (n + 1) → ℝ}
    (hT : StrictMono T) :
    HasNoShortRel q T ↔ shortRelRank q T = 0 := by
  rw [hasNoShortRel_iff, shortRelRank_def]
  refine ⟨fun ⟨_, h0⟩ ↦ ?_, fun hr0 ↦ ⟨hT, fun δ hbal hmass hdot ↦ ?_⟩⟩
  · have hbot : shortRelSubspace q T = ⊥ := by
      rw [shortRelSubspace_def, Submodule.span_eq_bot]
      rintro _ ⟨δ, hδ, rfl⟩
      have hz := h0 δ hδ.1 hδ.2.1 hδ.2.2
      ext i; simp [hz, deleteZero_apply]
    rw [hbot, finrank_bot]
  · by_contra hne
    let u : Fin n → ℚ := fun i ↦ (deleteZero δ i : ℚ)
    have hu_ne : u ≠ 0 := fun hu0 ↦ hne (by
      have hdel : deleteZero δ = 0 := funext fun i ↦ Int.cast_eq_zero.mp (congrFun hu0 i)
      rw [← hbal.restoreZero_deleteZero, hdel]
      ext i; exact Fin.cases (by simp) (fun _ ↦ rfl) i)
    have hmem : u ∈ shortRelSubspace q T :=
      deleteZero_mem_shortRelSubspace ⟨hbal, hmass, hdot⟩
    have h1 : 1 ≤ Module.finrank ℚ (shortRelSubspace q T) := by
      calc 1 = Module.finrank ℚ (Submodule.span ℚ {u}) := (finrank_span_singleton hu_ne).symm
        _ ≤ Module.finrank ℚ (shortRelSubspace q T) :=
          Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
    omega

/-- **`M-thm:sharp-four-model` (`q ≥ 2` model construction)**: every strictly increasing four-letter
real alphabet is order-preservingly `q`-equivalent to a primitive integer alphabet
`S = ![0, a, b, c]` with `0 < S 1 < S 2 < S 3 ≤ q * (q + 1)`. -/
theorem sharp_four_model {q : ℕ} (hq : 2 ≤ q) {T : Fin 4 → ℝ} (hT : StrictMono T) :
    ∃ S : Fin 4 → ℤ,
      S 0 = 0 ∧ IsPrimitiveAlphabet S ∧ IsOrderModel q T S ∧
      0 < S 1 ∧ S 1 < S 2 ∧ S 2 < S 3 ∧ alphabetDiam S ≤ q * (q + 1) := by
  have hlt : shortRelRank q T < 3 := shortRelRank_lt (n := 3) (by omega) q hT
  have mk_bounds : ∀ {S : Fin 4 → ℤ}, IsPrimitiveAlphabet S → IsOrderModel q T S →
      alphabetDiam S ≤ q * (q + 1) →
      S 0 = 0 ∧ IsPrimitiveAlphabet S ∧ IsOrderModel q T S ∧
        0 < S 1 ∧ S 1 < S 2 ∧ S 2 < S 3 ∧ alphabetDiam S ≤ q * (q + 1) :=
    fun {S} hprim hmod hdiam ↦ by
      have h0 : S 0 = 0 := (isPrimitiveAlphabet_iff S).mp hprim |>.1
      have hsm := hmod.strictMono_int
      exact ⟨h0, hprim, hmod, h0 ▸ hsm (by decide : (0 : Fin 4) < 1),
        hsm (by decide : (1 : Fin 4) < 2), hsm (by decide : (2 : Fin 4) < 3), hdiam⟩
  rcases (by omega : shortRelRank q T = 0 ∨ shortRelRank q T = 1 ∨ shortRelRank q T = 2) with
    hr0 | hr1 | hr2
  · have hno : HasNoShortRel q T := (hasNoShortRel_iff_shortRelRank_eq_zero hT).mpr hr0
    exact ⟨rankZeroFourModel q, mk_bounds (isPrimitiveAlphabet_rankZeroFourModel q)
      (hno.isOrderModel_iff.mpr (hasNoShortRelInt_rankZeroFourModel hq))
      (alphabetDiam_rankZeroFourModel_le hq)⟩
  · obtain ⟨w, hw_prim, hw_mod, hdiam⟩ :=
      corank_two_primitive_model (n := 3) (by omega) hq hT hr1
    exact ⟨w, mk_bounds hw_prim hw_mod (by simpa using hdiam)⟩
  · obtain ⟨w, _, hw_prim, _, hw_mod, _, _, hdiam⟩ :=
      max_rank_primitive_model (n := 3) (by omega) hT hr2
    have hpow_le : q ^ (3 - 1) ≤ q * (q + 1) := by change q ^ 2 ≤ q * (q + 1); nlinarith
    exact ⟨w, mk_bounds hw_prim hw_mod (hdiam.trans hpow_le)⟩

/-- **`M-thmA` / `M-thm:sharp-four-model` (`q ≥ 2` exact universal radius)**:
`H_4(q) = q * (q + 1)` for every `q ≥ 2`. -/
theorem universalModelDiam_four_eq {q : ℕ} (hq : 2 ≤ q) :
    universalModelDiam 4 q = q * (q + 1) := by
  refine le_antisymm (universalModelDiam_le fun T hT ↦ ?_) ?_
  · obtain ⟨S, _, _, hmod, _, _, _, hdiam⟩ := sharp_four_model hq hT
    exact (minModelDiam_le hmod).trans hdiam
  · obtain ⟨T, hT, _, hmin⟩ := corank_two_universal_sharp 1 hq
    have hmin' : q * (q + 1) = minModelDiam q T := by simpa using hmin.symm
    exact hmin'.trans_le (minModelDiam_le_universalModelDiam (q := q) hT)

/-- **`M-thm:sharp-four-model` (`q = 1` model construction)**: every strictly increasing four-letter
real alphabet admits `![0, 1, 2, 3]` as a primitive `1`-model of diameter `3`. -/
theorem sharp_four_model_one {T : Fin 4 → ℝ} (hT : StrictMono T) :
    IsPrimitiveAlphabet (![0, 1, 2, 3] : Fin 4 → ℤ) ∧
      IsOrderModel 1 T ![0, 1, 2, 3] ∧
      alphabetDiam (![0, 1, 2, 3] : Fin 4 → ℤ) = 3 ∧
      minModelDiam 1 T = 3 := by
  let S₀ : Fin 4 → ℤ := ![0, 1, 2, 3]
  have hS₀_sm : StrictMono S₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [S₀]
  have hprim : IsPrimitiveAlphabet S₀ := by
    rw [isPrimitiveAlphabet_iff]
    refine ⟨rfl, Nat.dvd_one.mp ?_⟩
    simpa [S₀] using Finset.gcd_dvd (f := fun i : Fin 4 ↦ (S₀ i).natAbs) (Finset.mem_univ 1)
  have hno_one : ∀ {U : Fin 4 → ℝ}, StrictMono U → ∀ δ : Fin 4 → ℤ,
      IsBalanced δ → balancedMass δ ≤ 1 → (dotReal U δ = 0 ↔ δ = 0) :=
    fun {U} hU δ hbal hmass ↦ ⟨fun hdot ↦ by_contra fun hne ↦ by
      have h2 := two_le_balancedMass_of_strictMono hU hbal hne hdot; omega,
      by rintro rfl; simp⟩
  have hmod : IsOrderModel 1 T S₀ := by
    refine isOrderModel_iff_int.mpr ⟨hT, hS₀_sm, fun δ hbal hmass ↦ ?_⟩
    have hR := hno_one hT δ hbal hmass
    have hI := hno_one (fun i j hij ↦ Int.cast_lt.mpr (hS₀_sm hij) :
      StrictMono fun i ↦ (S₀ i : ℝ)) δ hbal hmass
    rw [dotReal_intCast_eq, Int.cast_eq_zero] at hI
    exact hR.trans hI.symm
  have hdiam : alphabetDiam S₀ = 3 := by simp [S₀]
  have hmin : minModelDiam 1 T = 3 := by
    refine le_antisymm (hdiam ▸ minModelDiam_le hmod) (le_minModelDiam ⟨S₀, hmod⟩ fun S hS ↦ ?_)
    have hsm := hS.strictMono_int
    have h01 := hsm (by decide : (0 : Fin 4) < 1)
    have h12 := hsm (by decide : (1 : Fin 4) < 2)
    have h23 := hsm (by decide : (2 : Fin 4) < 3)
    have hcast := intCast_alphabetDiam_succ hsm.monotone
    change (alphabetDiam S : ℤ) = S 3 - S 0 at hcast
    omega
  exact ⟨hprim, hmod, hdiam, hmin⟩

/-- **`M-thmA` (`q = 1`)**: `H_4(1) = 3`. -/
@[simp] theorem universalModelDiam_four_one : universalModelDiam 4 1 = 3 := by
  refine le_antisymm (universalModelDiam_le fun T hT ↦ (sharp_four_model_one hT).2.2.2.le) ?_
  let T₀ : Fin 4 → ℝ := fun i ↦ (i : ℝ)
  have hT₀ : StrictMono T₀ := fun _ _ hij ↦ Nat.cast_lt.mpr hij
  exact (sharp_four_model_one hT₀).2.2.2.symm ▸ minModelDiam_le_universalModelDiam hT₀

/-- **Main Theorem A (`M-thmA`, lines 144–146)**: `H_4(q) = q * (q + 1)` for every `q ≥ 2`, and
`H_4(1) = 3`. -/
theorem theorem_A :
    (∀ q : ℕ, 2 ≤ q → universalModelDiam 4 q = q * (q + 1)) ∧ universalModelDiam 4 1 = 3 :=
  ⟨fun _ hq ↦ universalModelDiam_four_eq hq, universalModelDiam_four_one⟩

end FourLetterUniversalBound

section OrderReversalAndPerRankMaxima

/-- **Section 5 non-monotone Freiman-`3` witness (`lines 650–657`)**: for any irrational
`θ ∈ (0, 1)`, sending `![0, θ, 1, 3]` in label order to `![0, 8, 3, 9]` defines an additive
Freiman `3`-isomorphism (`orderMap`) into `[0, 9]`, while reversing the middle two elements and
staying strictly below the sharp order-preserving minimum diameter `minModelDiam 3 ![0, θ, 1, 3]
= 12`. -/
theorem four_non_monotone_freiman_witness {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hθ : Irrational θ) :
    let T : Fin 4 → ℝ := ![0, θ, 1, 3]
    let S : Fin 4 → ℤ := ![0, 8, 3, 9]
    StrictMono T ∧ ¬ StrictMono S ∧
      (∀ δ : Fin 4 → ℤ, IsBalanced δ → balancedMass δ ≤ 3 →
        (dotReal T δ = 0 ↔ dotInt S δ = 0)) ∧
      IsAddFreimanIso 3 (Set.range T) (Set.range S) (orderMap T S) ∧
      (∀ i : Fin 4, 0 ≤ S i ∧ S i ≤ 9) ∧
      minModelDiam 3 T = 12 := by
  intro T S
  have hT_eq : T = corankTwoWitness 1 3 θ := by
    ext i; fin_cases i
    · simp [T]
    · simp [T]
    · dsimp [T]; exact ((corankTwoWitness_succ_succ 1 3 θ 0).trans (by norm_num)).symm
    · dsimp [T]; exact ((corankTwoWitness_succ_succ 1 3 θ 1).trans (by norm_num)).symm
  have hsharp := corankTwoWitness_sharp 1 (by decide : 2 ≤ 3) hθ0 hθ1 hθ
  have hT : StrictMono T := hT_eq ▸ hsharp.1
  have hnot_sm : ¬ StrictMono S := fun h ↦ by
    have := h (by decide : (1 : Fin 4) < 2); simp [S] at this
  have hprof : ∀ δ : Fin 4 → ℤ, IsBalanced δ → balancedMass δ ≤ 3 →
      (dotReal T δ = 0 ↔ dotInt S δ = 0) := fun δ hbal hmass ↦ by
    have hdotR : dotReal T δ = (δ 1 : ℝ) * θ + ((δ 2 + 3 * δ 3 : ℤ) : ℝ) := by
      rw [dotReal_def, Fin.sum_univ_four]; simp [T]; ring
    have hdotI : dotInt S δ = 8 * δ 1 + 3 * (δ 2 + 3 * δ 3) := by
      rw [dotInt_def, Fin.sum_univ_four]; simp [S]; ring
    rw [hdotR, hdotI]
    refine ⟨fun hR ↦ ?_, fun hI ↦ ?_⟩
    · have hd1 : δ 1 = 0 := by
        by_contra hne
        have hneR : (δ 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
        refine hθ.ne_rational (-(δ 2 + 3 * δ 3)) (δ 1) ?_
        rw [eq_div_iff hneR]; push_cast at hR ⊢; linarith
      have hd23 : δ 2 + 3 * δ 3 = 0 := by
        rw [hd1, Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at hR; exact hR
      omega
    · have no_three : ∀ γ : Fin 4 → ℤ, IsBalanced γ → balancedMass γ ≤ 3 →
          8 * γ 1 + 3 * (γ 2 + 3 * γ 3) = 0 → γ 1 = 3 → False := fun γ hγb hγm hγI hγ1 ↦ by
        have hmpos : (γ 0).toNat + (γ 1).toNat + (γ 2).toNat + (γ 3).toNat ≤ 3 := by
          simpa [balancedMass_def, Fin.sum_univ_four, add_assoc] using hγm
        have hmneg : (-γ 0).toNat + (-γ 1).toNat + (-γ 2).toNat + (-γ 3).toNat ≤ 3 := by
          have := hγb.balancedMass_neg_eq.le.trans hγm
          simpa [balancedMass_def, Fin.sum_univ_four, add_assoc] using this
        rw [hγ1] at hmpos hmneg hγI
        omega
      have habs : (δ 1).natAbs ≤ 3 := (hbal.natAbs_le_balancedMass 1).trans hmass
      have hdvd : (3 : ℤ) ∣ 8 * δ 1 := ⟨-(δ 2 + 3 * δ 3), by linarith⟩
      have hd1 : δ 1 = 0 := by
        rcases (by omega : δ 1 = 0 ∨ δ 1 = 3 ∨ δ 1 = -3) with h0 | h3 | hn3
        · exact h0
        · exact False.elim (no_three δ hbal hmass hI h3)
        · exact False.elim (no_three (-δ) hbal.neg (by rwa [hbal.balancedMass_neg_eq])
            (by simp only [Pi.neg_apply]; linarith) (by simp [hn3]))
      have hd23 : δ 2 + 3 * δ 3 = 0 := by omega
      simp [hd1, hd23]
  have hS_inj : Function.Injective S := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [S]
  have hiso : IsAddFreimanIso 3 (Set.range T) (Set.range S) (orderMap T S) := by
    refine ⟨orderMap_bijOn hT.injective hS_inj, fun s t hsA htA hs ht ↦ ?_⟩
    have lift_range : ∀ u : Multiset ℝ, (∀ x ∈ u, x ∈ Set.range T) →
        ∃ u₀ : Multiset (Fin 4), u₀.map T = u := fun u hu ↦ by
      induction u using Multiset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @cons x u ih =>
        obtain ⟨i, rfl⟩ := hu x (Multiset.mem_cons_self x u)
        obtain ⟨u₀, hu₀⟩ := ih fun y hy ↦ hu y (Multiset.mem_cons_of_mem hy)
        exact ⟨i ::ₘ u₀, by simp [hu₀]⟩
    obtain ⟨s₀, rfl⟩ := lift_range s hsA; obtain ⟨t₀, rfl⟩ := lift_range t htA
    simp only [Multiset.card_map] at hs ht
    let δ : Fin 4 → ℤ := fun i ↦ (s₀.count i : ℤ) - (t₀.count i : ℤ)
    have hcnt : ∀ u : Multiset (Fin 4), ∑ i : Fin 4, u.count i = u.card := fun u ↦ by
      induction u using Multiset.induction_on with
      | empty => simp
      | @cons a u ih =>
        simp only [Multiset.count_cons, Multiset.card_cons, Finset.sum_add_distrib, ih]
        rw [show ∑ x : Fin 4, (if x = a then 1 else 0) = 1 by simp, add_comm]
    have hmap_sum : ∀ {M : Type} [AddCommMonoid M] (u : Multiset (Fin 4)) (f : Fin 4 → M),
        (u.map f).sum = ∑ i : Fin 4, u.count i • f i := fun u f ↦ by
      induction u using Multiset.induction_on with
      | empty => simp
      | @cons a u ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons, add_nsmul,
          Finset.sum_add_distrib]
        rw [show ∑ x : Fin 4, (if x = a then 1 else 0) • f x = f a by simp [ite_smul], add_comm]
    have hbal : IsBalanced δ := by
      rw [isBalanced_iff]; simp only [δ, Finset.sum_sub_distrib]
      have hsc : ∑ i : Fin 4, (s₀.count i : ℤ) = s₀.card := by exact_mod_cast hcnt s₀
      have htc : ∑ i : Fin 4, (t₀.count i : ℤ) = t₀.card := by exact_mod_cast hcnt t₀
      rw [hsc, htc, hs, ht, sub_self]
    have hmass : balancedMass δ ≤ 3 := by
      rw [balancedMass_def]
      exact (Finset.sum_le_sum fun i _ ↦ by dsimp [δ]; omega).trans_eq ((hcnt s₀).trans hs)
    have hsumR : dotReal T δ = (s₀.map T).sum - (t₀.map T).sum := by
      rw [dotReal_def, hmap_sum s₀ T, hmap_sum t₀ T, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [δ, nsmul_eq_mul, sub_mul]
    have hcomp : orderMap T S ∘ T = S := funext (orderMap_apply hT.injective S)
    have hsumI : dotInt S δ =
        ((s₀.map T).map (orderMap T S)).sum - ((t₀.map T).map (orderMap T S)).sum := by
      rw [dotInt_def, Multiset.map_map, hcomp, Multiset.map_map, hcomp,
        hmap_sum s₀ S, hmap_sum t₀ S, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [δ, sub_mul]
    have heqv := hprof δ hbal hmass
    rw [hsumR, hsumI, sub_eq_zero, sub_eq_zero] at heqv; exact heqv.symm
  exact ⟨hT, hnot_sm, hprof, hiso, fun i ↦ by fin_cases i <;> decide,
    by rw [hT_eq, hsharp.2.2.2.2.2]; decide⟩

/-- The maximum of `minModelDiam q T` over all strictly increasing `(n + 1)`-letter real alphabets
of complete short-relation rank `r` (`M-rem:four-ranks`). -/
noncomputable def maxModelDiamOfRank (n q r : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ T : Fin (n + 1) → ℝ, StrictMono T ∧ shortRelRank q T = r ∧ minModelDiam q T = d}

/-- Definitional unfolding of `maxModelDiamOfRank`. -/
theorem maxModelDiamOfRank_def (n q r : ℕ) :
    maxModelDiamOfRank n q r =
      sSup {d : ℕ | ∃ T : Fin (n + 1) → ℝ, StrictMono T ∧
        shortRelRank q T = r ∧ minModelDiam q T = d} := by rfl

private lemma maxModelDiamOfRank_bddAbove (n q r : ℕ) :
    BddAbove {d : ℕ | ∃ T : Fin (n + 1) → ℝ, StrictMono T ∧
      shortRelRank q T = r ∧ minModelDiam q T = d} :=
  (universalModelDiam_bddAbove (n + 1) q).mono fun d h ↦ by
    rcases h with ⟨T, hT, _, hd⟩
    exact ⟨T, hT, hd⟩

/-- **`M-rem:four-ranks` (rank `0`)**: for `q ≥ 2`, the maximum of `M_q(T)` over four-letter
(`n = 3`) rank-zero alphabets is `L_4(q) = (q + 1) * (q + 2) / 2 + [q odd]`. -/
theorem maxModelDiamOfRank_four_zero {q : ℕ} (hq : 2 ≤ q) :
    maxModelDiamOfRank 3 q 0 = minRelFreeDiam 4 q ∧
      minRelFreeDiam 4 q = (q + 1) * (q + 2) / 2 + if q % 2 = 1 then 1 else 0 := by
  let T₀ : Fin 4 → ℝ := fun i ↦ (rankZeroFourModel q i : ℝ)
  have hno : HasNoShortRel q T₀ :=
    (hasNoShortRelInt_iff_hasNoShortRel (rankZeroFourModel q)).mp
      (hasNoShortRelInt_rankZeroFourModel hq)
  have hrank₀ : shortRelRank q T₀ = 0 := (hasNoShortRel_iff_shortRelRank_eq_zero hno.1).mp hno
  refine ⟨le_antisymm ?_ ?_, minRelFreeDiam_four_eq hq⟩
  · refine csSup_le ⟨minModelDiam q T₀, T₀, hno.1, hrank₀, rfl⟩ ?_
    rintro d ⟨T, hT, hr0, rfl⟩
    rw [((hasNoShortRel_iff_shortRelRank_eq_zero hT).mpr hr0).minModelDiam_eq_minRelFreeDiam]
  · exact le_csSup (maxModelDiamOfRank_bddAbove 3 q 0)
      ⟨T₀, hno.1, hrank₀, hno.minModelDiam_eq_minRelFreeDiam⟩

/-- **`M-rem:four-ranks` (rank `1`)**: for `q ≥ 2`, the maximum of `M_q(T)` over four-letter
(`n = 3`) rank-one alphabets is `q * (q + 1)`. -/
theorem maxModelDiamOfRank_four_one {q : ℕ} (hq : 2 ≤ q) :
    maxModelDiamOfRank 3 q 1 = q * (q + 1) := by
  obtain ⟨T₀, hT₀, hr1, hm1⟩ := corank_two_universal_sharp 1 hq
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨minModelDiam q T₀, T₀, hT₀, hr1, rfl⟩ ?_
    rintro d ⟨T, hT, hr, rfl⟩
    obtain ⟨w, _, hw_mod, hdiam⟩ := corank_two_primitive_model (n := 3) (by omega) hq hT hr
    exact (minModelDiam_le hw_mod).trans (by simpa using hdiam)
  · exact le_csSup (maxModelDiamOfRank_bddAbove 3 q 1) ⟨T₀, hT₀, hr1, by simpa using hm1⟩

/-- **`M-rem:four-ranks` (rank `2`)**: for `q ≥ 2`, the maximum of `M_q(T)` over four-letter
(`n = 3`) rank-two alphabets is `q ^ 2`. -/
theorem maxModelDiamOfRank_four_two {q : ℕ} (hq : 2 ≤ q) :
    maxModelDiamOfRank 3 q 2 = q ^ 2 := by
  obtain ⟨hT₀, hr2, hm2⟩ := four_rank_two_sharp q hq
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, _, hT₀, hr2, rfl⟩ ?_
    rintro d ⟨T, hT, hr, rfl⟩
    obtain ⟨w, _, _, _, hw_mod, _, _, hdiam⟩ :=
      max_rank_primitive_model (n := 3) (by omega) hT hr
    exact (minModelDiam_le hw_mod).trans hdiam
  · exact le_csSup (maxModelDiamOfRank_bddAbove 3 q 2) ⟨_, hT₀, hr2, hm2⟩

/-- **`M-rem:four-ranks` numerical per-rank table (`lines 674–677`)**: exact per-rank maxima
`(L_4(q), q * (q + 1), q ^ 2)` for `q = 2, 3, 4, 5` on four-letter (`n = 3`) alphabets. -/
theorem four_ranks_table_two_to_five :
    (maxModelDiamOfRank 3 2 0 = 6 ∧ maxModelDiamOfRank 3 2 1 = 6 ∧
      maxModelDiamOfRank 3 2 2 = 4) ∧
    (maxModelDiamOfRank 3 3 0 = 11 ∧ maxModelDiamOfRank 3 3 1 = 12 ∧
      maxModelDiamOfRank 3 3 2 = 9) ∧
    (maxModelDiamOfRank 3 4 0 = 15 ∧ maxModelDiamOfRank 3 4 1 = 20 ∧
      maxModelDiamOfRank 3 4 2 = 16) ∧
    (maxModelDiamOfRank 3 5 0 = 22 ∧ maxModelDiamOfRank 3 5 1 = 30 ∧
      maxModelDiamOfRank 3 5 2 = 25) := by
  have r0 : ∀ q : ℕ, 2 ≤ q → maxModelDiamOfRank 3 q 0 =
      (q + 1) * (q + 2) / 2 + if q % 2 = 1 then 1 else 0 := fun q hq ↦
    (maxModelDiamOfRank_four_zero hq).1.trans (maxModelDiamOfRank_four_zero hq).2
  exact ⟨⟨by rw [r0 2 (by decide)]; decide,
      maxModelDiamOfRank_four_one (by decide),
      maxModelDiamOfRank_four_two (by decide)⟩,
    ⟨by rw [r0 3 (by decide)]; decide,
      maxModelDiamOfRank_four_one (by decide),
      maxModelDiamOfRank_four_two (by decide)⟩,
    ⟨by rw [r0 4 (by decide)]; decide,
      maxModelDiamOfRank_four_one (by decide),
      maxModelDiamOfRank_four_two (by decide)⟩,
    ⟨by rw [r0 5 (by decide)]; decide,
      maxModelDiamOfRank_four_one (by decide),
      maxModelDiamOfRank_four_two (by decide)⟩⟩

end OrderReversalAndPerRankMaxima

end Papers.arxiv_2609_08915
