module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Cuezva, "Marker endomorphisms for
   complex Hénon maps", arXiv:2609.24449, https://arxiv.org/abs/2609.24449. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2609_24449.Saturated

/-!
# Compound Marker Endomorphisms and Automorphisms

This module formalizes all four compound-marker phenomena over the binary alphabet `Bool`
(`false` for `A`, `true` for `B`) from Section 5 of Ivan Cuezva,
*Marker endomorphisms for complex Hénon maps* (`arXiv:2609.24449`), demonstrating why the
single-marker saturation criterion does not extend straightforwardly to compound markers:

1. **Lipa's involution from non-bijective markers (`[A*BAA, A*BABBA]`)**: both `A*BAA` and
   `A*BABBA` fail to be bijective (`not_bijective_abaa_bool`, `not_bijective_ababba_bool`), yet
   their compound marker endomorphism preserves matching sets
   (`matchesAt_lipaInvolutionMarkers_iff`) and hence is a nontrivial involution in
   `compoundMarkerAutSet` (`lipaInvolutionAut`).
2. **Lipa's non-bijective extension (`[A*BAA, A*BABBA, B*BBA]`)**: appending `B*BBA` to
   `[A*BAA, A*BABBA]` produces a non-injective, non-bijective compound marker endomorphism sending
   both `...ABBABB...` and `...BAABAA...` to `...BABBAB...` (`not_injective_lipaNonBijEndo`,
   `not_bijective_lipaNonBijEndo`), even though `B*BAA` and `[A*BAA, A*BABBA]` are bijective.
3. **Order-`4` compound marker automorphism (`[ABBABA*ABBAB, ABBAB*BABBAB, ABBAB*AABBAB]`)**:
   preserving every `ABBAB` wing (`IsFramedABBAB`) while cycling `(c k, c (k + 1))` through
   `(A, A) ↦ (B, B) ↦ (A, B) ↦ (B, A) ↦ (A, A)` inside framed pairs, yielding an element
   `orderFourAut ∈ compoundMarkerAutSet` of exact group order `4` (`orderOf_orderFourAut`).
4. **Infinite-order compound marker automorphism (`* ∘ AAB*BAA`)**: the `63`-marker compound
   endomorphism `infOrderMarkers` (all length-`(3, 3)` pairs except `AAB*BAA`) equals the
   composition of `*` and `AAB*BAA` (`compoundMarkerEndo_infOrderMarkers_eq_comp`), is bijective
   (`bijective_infOrderEndo`), and advances an explicit piecewise-periodic soliton configuration
   by `6` sites every `6` steps (`orderOf_infOrderAut : orderOf infOrderAut = 0`).

## Main declarations

* `SymbolicDynamics.FullShift.not_isTailSaturatedAt_abaa_last`,
  `SymbolicDynamics.FullShift.not_bijective_abaa_bool`,
  `SymbolicDynamics.FullShift.not_isTailSaturatedAt_ababba_second_b`,
  `SymbolicDynamics.FullShift.not_bijective_ababba_bool`,
  `SymbolicDynamics.FullShift.lipaInvolutionMarkers`,
  `SymbolicDynamics.FullShift.matchesAt_lipaInvolutionMarkers_iff`,
  `SymbolicDynamics.FullShift.involutive_lipaInvolutionEndo`,
  `SymbolicDynamics.FullShift.bijective_lipaInvolutionEndo`,
  `SymbolicDynamics.FullShift.lipaInvolutionAut`, `SymbolicDynamics.FullShift.lipaInvolutionAut_sq`,
  `SymbolicDynamics.FullShift.lipaInvolutionAut_ne_one`,
  `SymbolicDynamics.FullShift.orderOf_lipaInvolutionAut`.
* `SymbolicDynamics.FullShift.lipaNonBijMarkers`, `SymbolicDynamics.FullShift.bijective_bbaa_bool`,
  `SymbolicDynamics.FullShift.lipaNonBijEndo_periodic_abb`,
  `SymbolicDynamics.FullShift.lipaNonBijEndo_periodic_baa`,
  `SymbolicDynamics.FullShift.not_injective_lipaNonBijEndo`,
  `SymbolicDynamics.FullShift.not_bijective_lipaNonBijEndo`.
* `SymbolicDynamics.FullShift.orderFourMarkers`, `SymbolicDynamics.FullShift.HasABBAB`,
  `SymbolicDynamics.FullShift.IsFramedABBAB`,
  `SymbolicDynamics.FullShift.isFramedABBAB_orderFourEndo_iff`,
  `SymbolicDynamics.FullShift.iterate_four_orderFourEndo`,
  `SymbolicDynamics.FullShift.bijective_orderFourEndo`, `SymbolicDynamics.FullShift.orderFourAut`,
  `SymbolicDynamics.FullShift.orderFourAut_pow_four`,
  `SymbolicDynamics.FullShift.orderOf_orderFourAut`.
* `SymbolicDynamics.FullShift.infOrderMarkers`,
  `SymbolicDynamics.FullShift.compoundMarkerEndo_infOrderMarkers_eq_comp`,
  `SymbolicDynamics.FullShift.bijective_infOrderEndo`, `SymbolicDynamics.FullShift.infOrderAut`,
  `SymbolicDynamics.FullShift.infOrderAut_pow_ne_one`,
  `SymbolicDynamics.FullShift.orderOf_infOrderAut`.

## Source correspondence

Corresponds to Section 5 of `main.tex`
(`arXiv:2609.24449`):

* Lipa's involution `[A*BAA, A*BABBA]`: `not_isTailSaturatedAt_abaa_last`,
  `not_bijective_abaa_bool`, `not_isTailSaturatedAt_ababba_second_b`, `not_bijective_ababba_bool`,
  `lipaInvolutionMarkers`, `matchesAt_lipaInvolutionMarkers_iff`, `involutive_lipaInvolutionEndo`,
  `bijective_lipaInvolutionEndo`, `lipaInvolutionAut`, `lipaInvolutionAut_sq`,
  `lipaInvolutionAut_ne_one`, `orderOf_lipaInvolutionAut`.
* Lipa's non-bijective extension `[A*BAA, A*BABBA, B*BBA]`: `lipaNonBijMarkers`,
  `bijective_bbaa_bool`, `lipaNonBijEndo_periodic_abb`, `lipaNonBijEndo_periodic_baa`,
  `not_injective_lipaNonBijEndo`, `not_bijective_lipaNonBijEndo`.
* Order-`4` automorphism `[ABBABA*ABBAB, ABBAB*BABBAB, ABBAB*AABBAB]`: `orderFourMarkers`,
  `HasABBAB`, `IsFramedABBAB`, `isFramedABBAB_orderFourEndo_iff`, `iterate_four_orderFourEndo`,
  `bijective_orderFourEndo`, `orderFourAut`, `orderFourAut_pow_four`, `orderOf_orderFourAut`.
* Infinite-order automorphism `* ∘ AAB*BAA`: `infOrderMarkers`,
  `compoundMarkerEndo_infOrderMarkers_eq_comp`, `bijective_infOrderEndo`, `infOrderAut`,
  `infOrderAut_pow_ne_one`, `orderOf_infOrderAut`.

## Formalization Notes

None.
-/

@[expose] public section

open Dynamics Function

namespace SymbolicDynamics.FullShift

/-! ### 0. Periodic-word equality helpers -/

section PeriodicHelpers

private lemma eq_of_shift_eq_period {A : Type*} {L : ℕ} (hL : 0 < L) {x y : ℤ → A}
    (hx : shift (L : ℤ) x = x) (hy : shift (L : ℤ) y = y)
    (hagree : ∀ t : Fin L, x (t.1 : ℤ) = y (t.1 : ℤ)) : x = y := by
  have step : ∀ z : ℤ → A, shift (L : ℤ) z = z → ∀ (m : ℕ) (r : ℤ),
      z (r + (m : ℤ) * (L : ℤ)) = z r := fun z hz m r ↦ by
    induction m generalizing r with
    | zero => simp
    | succ m ih =>
      rw [show r + ((m + 1 : ℕ) : ℤ) * (L : ℤ) = (r + (L : ℤ)) + (m : ℤ) * (L : ℤ) by
        push_cast; ring, ih (r + (L : ℤ))]
      simpa only [shift_apply, add_comm] using congrFun hz r
  have emod_eq : ∀ z : ℤ → A, shift (L : ℤ) z = z → ∀ k : ℤ, z k = z (k % (L : ℤ)) := by
    intro z hz k
    have hdiv : k = k % (L : ℤ) + (k / (L : ℤ)) * (L : ℤ) := by
      rw [mul_comm, add_comm, Int.mul_ediv_add_emod]
    cases hq : k / (L : ℤ) with
    | ofNat m =>
      conv_lhs => rw [hdiv, hq]
      simpa [Int.ofNat_eq_natCast] using step z hz m (k % (L : ℤ))
    | negSucc m =>
      have hneg := step z hz (m + 1) (k % (L : ℤ) - ((m + 1 : ℕ) : ℤ) * (L : ℤ))
      rw [sub_add_cancel] at hneg
      conv_lhs =>
        rw [hdiv, hq, show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl, neg_mul,
          ← sub_eq_add_neg]
      exact hneg.symm
  funext k
  have hp : (0 : ℤ) < L := Nat.cast_pos.mpr hL
  have hr0 : 0 ≤ k % (L : ℤ) := Int.emod_nonneg k hp.ne'
  have hrlt : k % (L : ℤ) < L := Int.emod_lt_of_pos k hp
  rw [emod_eq x hx k, emod_eq y hy k, ← Int.toNat_of_nonneg hr0]
  exact hagree ⟨(k % (L : ℤ)).toNat, by omega⟩

private lemma map_periodicWord_eq_iff {A : Type*} {Φ : (ℤ → A) → (ℤ → A)}
    (hshift : ∀ (g : ℤ) (c : ℤ → A), Φ (shift g c) = shift g (Φ c))
    {u v : List A} (hu : u ≠ []) (hv : v ≠ []) (hlen : u.length = v.length) :
    Φ (periodicWord u hu) = periodicWord v hv ↔
      ∀ i : Fin v.length, Φ (periodicWord u hu) (i.1 : ℤ) = v[i.1] := by
  refine ⟨fun h i ↦ h ▸ periodicWord_natCast_lt v hv i.2, fun h ↦ ?_⟩
  refine eq_of_shift_eq_period (List.length_pos_of_ne_nil hv) ?_ (periodicWord_shift v hv)
    fun i ↦ (h i).trans (periodicWord_natCast_lt v hv i.2).symm
  rw [← hlen, ← hshift, periodicWord_shift]

end PeriodicHelpers

/-! ### 1. Lipa's involution from non-bijective markers (`[A*BAA, A*BABBA]`) -/

section LipaInvolution

/-- Using `false` for `A` and `true` for `B`, the last `A` of `A*BAA` is unsaturated. -/
theorem not_isTailSaturatedAt_abaa_last :
    ¬ (⟨[false], [true, false, false]⟩ : MarkerPair Bool).IsTailSaturatedAt ⟨2, by decide⟩ := by
  decide

/-- Using `false` for `A` and `true` for `B`, the single marker endomorphism `A*BAA` is not
bijective. -/
theorem not_bijective_abaa_bool :
    ¬ Bijective (singleMarkerEndo (by decide : Fintype.card Bool = 2)
      ⟨[false], [true, false, false]⟩) :=
  not_bijective_singleMarkerEndo_abaa

/-- Using `false` for `A` and `true` for `B`, the second `B` of `A*BABBA` is unsaturated. -/
theorem not_isTailSaturatedAt_ababba_second_b :
    ¬ (⟨[false], [true, false, true, true, false]⟩ : MarkerPair Bool).IsTailSaturatedAt
      ⟨2, by decide⟩ := by
  decide

/-- Using `false` for `A` and `true` for `B`, the single marker pair `A*BABBA` is not saturated. -/
theorem not_isSaturated_ababba_bool :
    ¬ (⟨[false], [true, false, true, true, false]⟩ : MarkerPair Bool).IsSaturated := by
  decide

/-- Using `false` for `A` and `true` for `B`, the single marker endomorphism `A*BABBA` is not
bijective. -/
theorem not_bijective_ababba_bool :
    ¬ Bijective (singleMarkerEndo (by decide : Fintype.card Bool = 2)
      ⟨[false], [true, false, true, true, false]⟩) :=
  (isSaturated_iff_bijective_singleMarkerEndo _ _).not.mp not_isSaturated_ababba_bool

/-- Lipa's compound marker list `[A*BAA, A*BABBA]` over `Bool` (`false` = `A`, `true` = `B`). -/
def lipaInvolutionMarkers : List (MarkerPair Bool) :=
  [⟨[false], [true, false, false]⟩, ⟨[false], [true, false, true, true, false]⟩]

private lemma matchesAt_abaa_iff (c : ℤ → Bool) (l : ℤ) :
    (⟨[false], [true, false, false]⟩ : MarkerPair Bool).MatchesAt c l ↔
      c (l - 1) = false ∧ c (l + 1) = true ∧ c (l + 2) = false ∧ c (l + 3) = false := by
  rw [MarkerPair.matchesAt_iff]; dsimp only [List.length_cons, List.length_nil]
  rw [Fin.forall_fin_one, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [Nat.cast_one, Fin.val_zero, CharP.cast_eq_zero, add_zero, List.getElem_cons_zero,
    Fin.val_succ, Nat.cast_add, List.getElem_cons_succ, zero_add, add_assoc]; rfl

private lemma matchesAt_ababba_iff (c : ℤ → Bool) (l : ℤ) :
    (⟨[false], [true, false, true, true, false]⟩ : MarkerPair Bool).MatchesAt c l ↔
      c (l - 1) = false ∧ c (l + 1) = true ∧ c (l + 2) = false ∧
        c (l + 3) = true ∧ c (l + 4) = true ∧ c (l + 5) = false := by
  rw [MarkerPair.matchesAt_iff]; dsimp only [List.length_cons, List.length_nil]
  rw [Fin.forall_fin_one, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [Nat.cast_one, Fin.val_zero, CharP.cast_eq_zero, add_zero, List.getElem_cons_zero,
    Fin.val_succ, Nat.cast_add, List.getElem_cons_succ, zero_add, add_assoc]; rfl

private lemma matchesAt_lipa_coords_iff (c : ℤ → Bool) (l : ℤ) :
    (∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c l) ↔
      c (l - 1) = false ∧ c (l + 1) = true ∧ c (l + 2) = false ∧
        (c (l + 3) = false ∨ (c (l + 3) = true ∧ c (l + 4) = true ∧ c (l + 5) = false)) := by
  simp only [lipaInvolutionMarkers, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, matchesAt_abaa_iff, matchesAt_ababba_iff]; tauto

private lemma lipaEndo_eq_ite (c : ℤ → Bool) (l : ℤ) :
    compoundMarkerEndo (by decide : Fintype.card Bool = 2) lipaInvolutionMarkers c l =
      have := Classical.propDecidable (∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c l)
      if ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c l then !(c l) else c l := by
  rw [compoundMarkerEndo_apply]; split_ifs with h
  · exact twoSymbolFlip_bool (c l)
  · rfl

private lemma lipaEndo_eq_self_of_not (c : ℤ → Bool) (l : ℤ)
    (h : ¬ ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c l) :
    compoundMarkerEndo (by decide : Fintype.card Bool = 2) lipaInvolutionMarkers c l = c l :=
  compoundMarkerEndo_of_forall_not_matchesAt _ fun m hm hmatch ↦ h ⟨m, hm, hmatch⟩

private lemma lipa_match_fwd (c : ℤ → Bool) (l : ℤ)
    (hl : ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c l) :
    ∃ m ∈ lipaInvolutionMarkers,
      m.MatchesAt (compoundMarkerEndo (by decide : Fintype.card Bool = 2)
        lipaInvolutionMarkers c) l := by
  obtain ⟨hm1, hp1, hp2, htail⟩ := (matchesAt_lipa_coords_iff c l).mp hl
  have hno_m1 : ¬ ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c (l - 1) := fun h ↦ by
    have h2 := (matchesAt_lipa_coords_iff c (l - 1)).mp h |>.2.2.1
    rw [show l - 1 + 2 = l + 1 by omega, hp1] at h2; cases h2
  have hno_p1 : ¬ ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c (l + 1) := fun h ↦ by
    have h2 := (matchesAt_lipa_coords_iff c (l + 1)).mp h |>.2.1
    rw [show l + 1 + 1 = l + 2 by omega, hp2] at h2; cases h2
  have hno_p2 : ¬ ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c (l + 2) := fun h ↦ by
    have h1 := (matchesAt_lipa_coords_iff c (l + 2)).mp h |>.1
    rw [show l + 2 - 1 = l + 1 by omega, hp1] at h1; cases h1
  rw [matchesAt_lipa_coords_iff]
  refine ⟨(lipaEndo_eq_self_of_not c (l - 1) hno_m1).trans hm1,
    (lipaEndo_eq_self_of_not c (l + 1) hno_p1).trans hp1,
    (lipaEndo_eq_self_of_not c (l + 2) hno_p2).trans hp2, ?_⟩
  have hno45 : c (l + 4) = true → c (l + 5) = false →
      compoundMarkerEndo (by decide : Fintype.card Bool = 2) lipaInvolutionMarkers c (l + 4) =
        true ∧
      compoundMarkerEndo (by decide : Fintype.card Bool = 2) lipaInvolutionMarkers c (l + 5) =
        false := fun h4 h5 ↦ by
    have hno5 : ¬ ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c (l + 5) := fun h ↦ by
      have ha := (matchesAt_lipa_coords_iff c (l + 5)).mp h |>.1
      rw [show l + 5 - 1 = l + 4 by omega, h4] at ha; cases ha
    have hno4 : ¬ ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c (l + 4) := fun h ↦ by
      have ha := (matchesAt_lipa_coords_iff c (l + 4)).mp h |>.2.1
      rw [show l + 4 + 1 = l + 5 by omega, h5] at ha; cases ha
    exact ⟨(lipaEndo_eq_self_of_not c (l + 4) hno4).trans h4,
      (lipaEndo_eq_self_of_not c (l + 5) hno5).trans h5⟩
  rcases htail with hp3 | ⟨hp3, hp4, hp5⟩
  · by_cases hm3 : ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c (l + 3)
    · obtain ⟨_, hp4', hp5', _⟩ := (matchesAt_lipa_coords_iff c (l + 3)).mp hm3
      rw [show l + 3 + 1 = l + 4 by omega] at hp4'
      rw [show l + 3 + 2 = l + 5 by omega] at hp5'
      obtain ⟨q4, q5⟩ := hno45 hp4' hp5'
      refine Or.inr ⟨?_, q4, q5⟩
      rw [compoundMarkerEndo_of_exists_matchesAt _ hm3, twoSymbolFlip_bool, hp3]; rfl
    · exact Or.inl ((lipaEndo_eq_self_of_not c (l + 3) hm3).trans hp3)
  · obtain ⟨q4, q5⟩ := hno45 hp4 hp5
    by_cases hm3 : ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c (l + 3)
    · left; rw [compoundMarkerEndo_of_exists_matchesAt _ hm3, twoSymbolFlip_bool, hp3]; rfl
    · exact Or.inr ⟨(lipaEndo_eq_self_of_not c (l + 3) hm3).trans hp3, q4, q5⟩

private lemma lipa_match_bwd (c : ℤ → Bool) (l : ℤ)
    (hl : ∃ m ∈ lipaInvolutionMarkers,
      m.MatchesAt (compoundMarkerEndo (by decide : Fintype.card Bool = 2)
        lipaInvolutionMarkers c) l) :
    ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c l := by
  let φ := compoundMarkerEndo (by decide : Fintype.card Bool = 2) lipaInvolutionMarkers
  obtain ⟨hφ_m1, hφ_p1, hφ_p2, hφ_tail⟩ := (matchesAt_lipa_coords_iff (φ c) l).mp hl
  have hno_p2 : ¬ ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c (l + 2) := fun h2 ↦ by
    obtain ⟨hm1, hp3, _, _⟩ := (matchesAt_lipa_coords_iff c (l + 2)).mp h2
    rw [show l + 2 - 1 = l + 1 by omega] at hm1; rw [show l + 2 + 1 = l + 3 by omega] at hp3
    have hm_p1 : ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c (l + 1) := by
      by_contra hno1
      have heq := (lipaEndo_eq_self_of_not c (l + 1) hno1).trans hm1
      change φ c (l + 1) = false at heq; rw [hφ_p1] at heq; cases heq
    have hp3' := (matchesAt_lipa_coords_iff c (l + 1)).mp hm_p1 |>.2.2.1
    rw [show l + 1 + 2 = l + 3 by omega, hp3] at hp3'; cases hp3'
  have hno_p1 : ¬ ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c (l + 1) := fun h1 ↦ by
    have hp2 := (matchesAt_lipa_coords_iff c (l + 1)).mp h1 |>.2.1
    rw [show l + 1 + 1 = l + 2 by omega] at hp2
    have heq := (lipaEndo_eq_self_of_not c (l + 2) hno_p2).trans hp2
    change φ c (l + 2) = true at heq; rw [hφ_p2] at heq; cases heq
  have hno_m1 : ¬ ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c (l - 1) := fun hm1 ↦ by
    obtain ⟨_, _, hp1, _⟩ := (matchesAt_lipa_coords_iff c (l - 1)).mp hm1
    rw [show l - 1 + 2 = l + 1 by omega] at hp1
    have heq := (lipaEndo_eq_self_of_not c (l + 1) hno_p1).trans hp1
    change φ c (l + 1) = false at heq; rw [hφ_p1] at heq; cases heq
  rw [matchesAt_lipa_coords_iff]
  refine ⟨(lipaEndo_eq_self_of_not c (l - 1) hno_m1).symm.trans hφ_m1,
    (lipaEndo_eq_self_of_not c (l + 1) hno_p1).symm.trans hφ_p1,
    (lipaEndo_eq_self_of_not c (l + 2) hno_p2).symm.trans hφ_p2, ?_⟩
  by_cases hm3 : ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c (l + 3)
  · obtain ⟨_, hp4, hp5, _⟩ := (matchesAt_lipa_coords_iff c (l + 3)).mp hm3
    rw [show l + 3 + 1 = l + 4 by omega] at hp4; rw [show l + 3 + 2 = l + 5 by omega] at hp5
    cases hc3 : c (l + 3) <;> [exact Or.inl rfl; exact Or.inr ⟨rfl, hp4, hp5⟩]
  · have hc3_eq : c (l + 3) = φ c (l + 3) := (lipaEndo_eq_self_of_not c (l + 3) hm3).symm
    rcases hφ_tail with hφ3 | ⟨hφ3, hφ4, hφ5⟩
    · exact Or.inl (hc3_eq.trans hφ3)
    · have hc3 : c (l + 3) = true := hc3_eq.trans hφ3
      have hno4 : ¬ ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c (l + 4) := fun h4 ↦ by
        have h3 := (matchesAt_lipa_coords_iff c (l + 4)).mp h4 |>.1
        rw [show l + 4 - 1 = l + 3 by omega, hc3] at h3; cases h3
      have hc4 : c (l + 4) = true := (lipaEndo_eq_self_of_not c (l + 4) hno4).symm.trans hφ4
      have hno5 : ¬ ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c (l + 5) := fun h5 ↦ by
        have h4 := (matchesAt_lipa_coords_iff c (l + 5)).mp h5 |>.1
        rw [show l + 5 - 1 = l + 4 by omega, hc4] at h4; cases h4
      exact Or.inr ⟨hc3, hc4, (lipaEndo_eq_self_of_not c (l + 5) hno5).symm.trans hφ5⟩

/-- The compound marker endomorphism `[A*BAA, A*BABBA]` preserves matching sites: some marker in
`lipaInvolutionMarkers` matches `φ c` at `l` if and only if some marker in `lipaInvolutionMarkers`
matches `c` at `l`. -/
theorem matchesAt_lipaInvolutionMarkers_iff (c : ℤ → Bool) (l : ℤ) :
    (∃ m ∈ lipaInvolutionMarkers,
      m.MatchesAt (compoundMarkerEndo (by decide : Fintype.card Bool = 2)
        lipaInvolutionMarkers c) l) ↔
      (∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c l) :=
  ⟨lipa_match_bwd c l, lipa_match_fwd c l⟩

/-- Lipa's compound marker endomorphism `[A*BAA, A*BABBA]` is an involution on `ℤ → Bool`. -/
theorem involutive_lipaInvolutionEndo :
    Involutive (compoundMarkerEndo (by decide : Fintype.card Bool = 2) lipaInvolutionMarkers) := by
  intro c; funext l
  let φ := compoundMarkerEndo (by decide : Fintype.card Bool = 2) lipaInvolutionMarkers
  change φ (φ c) l = c l; dsimp only [φ]
  by_cases hl : ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt c l
  · have hl' := (matchesAt_lipaInvolutionMarkers_iff c l).mpr hl
    rw [lipaEndo_eq_ite _ l, ite_eq_left hl', lipaEndo_eq_ite c l, ite_eq_left hl, Bool.not_not]
  · have hl' : ¬ ∃ m ∈ lipaInvolutionMarkers, m.MatchesAt (φ c) l := by
      rwa [matchesAt_lipaInvolutionMarkers_iff c l]
    rw [lipaEndo_eq_ite _ l, ite_eq_right hl', lipaEndo_eq_ite c l, ite_eq_right hl]

/-- Lipa's compound marker endomorphism `[A*BAA, A*BABBA]` is bijective on `ℤ → Bool`. -/
theorem bijective_lipaInvolutionEndo :
    Bijective (compoundMarkerEndo (by decide : Fintype.card Bool = 2) lipaInvolutionMarkers) :=
  involutive_lipaInvolutionEndo.bijective

/-- Lipa's involutive compound marker automorphism `[A*BAA, A*BABBA]` in `FullShiftAut Bool ℤ`. -/
noncomputable def lipaInvolutionAut : FullShiftAut Bool ℤ :=
  ⟨{ toFun := compoundMarkerEndo (by decide : Fintype.card Bool = 2) lipaInvolutionMarkers
     invFun := compoundMarkerEndo (by decide : Fintype.card Bool = 2) lipaInvolutionMarkers
     left_inv := involutive_lipaInvolutionEndo
     right_inv := involutive_lipaInvolutionEndo
     continuous_toFun := continuous_compoundMarkerEndo _ _
     continuous_invFun := continuous_compoundMarkerEndo _ _ },
    compoundMarkerEndo_shift _ _⟩

/-- Action of `lipaInvolutionAut` on `ℤ → Bool` agrees with `compoundMarkerEndo` on
`lipaInvolutionMarkers`. -/
@[simp, grind =]
theorem coe_lipaInvolutionAut (c : ℤ → Bool) :
    lipaInvolutionAut.1 c =
      compoundMarkerEndo (by decide : Fintype.card Bool = 2) lipaInvolutionMarkers c := rfl

/-- `lipaInvolutionAut` belongs to `compoundMarkerAutSet`. -/
theorem lipaInvolutionAut_mem_compoundMarkerAutSet :
    lipaInvolutionAut ∈ compoundMarkerAutSet (by decide : Fintype.card Bool = 2) :=
  ⟨lipaInvolutionMarkers, rfl⟩

/-- `lipaInvolutionAut` satisfies `lipaInvolutionAut ^ 2 = 1`. -/
@[simp]
theorem lipaInvolutionAut_sq : lipaInvolutionAut ^ 2 = 1 :=
  FullShiftAut.ext fun c ↦ by
    rw [FullShiftAut.pow_apply, Function.iterate_succ_apply', Function.iterate_one,
      coe_lipaInvolutionAut, coe_lipaInvolutionAut, involutive_lipaInvolutionEndo c,
      FullShiftAut.one_apply]

/-- `lipaInvolutionAut` is nontrivial (`lipaInvolutionAut ≠ 1`). -/
theorem lipaInvolutionAut_ne_one : lipaInvolutionAut ≠ 1 := by
  intro h
  have h2 := congrFun (congrArg (fun φ : FullShiftAut Bool ℤ ↦
    φ.1 (periodicWord [true, false, false] (by decide))) h) ((2 : ℕ) : ℤ)
  rw [coe_lipaInvolutionAut, FullShiftAut.one_apply,
    compoundMarkerEndo_of_exists_matchesAt _ (by decide), twoSymbolFlip_bool] at h2
  have hper : periodicWord [true, false, false] (by decide) ((2 : ℕ) : ℤ) = false := by
    rw [periodicWord_natCast_lt _ _ (by decide)]; rfl
  rw [hper] at h2; cases h2

/-- `lipaInvolutionAut` has exact group order `2`. -/
theorem orderOf_lipaInvolutionAut : orderOf lipaInvolutionAut = 2 :=
  orderOf_eq_prime lipaInvolutionAut_sq lipaInvolutionAut_ne_one

end LipaInvolution

/-! ### 2. Lipa's non-bijective extension (`[A*BAA, A*BABBA, B*BBA]`) -/

section LipaNonBijective

/-- Lipa's non-bijective compound marker list `[A*BAA, A*BABBA, B*BBA]`. -/
def lipaNonBijMarkers : List (MarkerPair Bool) :=
  lipaInvolutionMarkers ++ [⟨[true], [true, true, false]⟩]

/-- Using `false` for `A` and `true` for `B`, the single marker endomorphism `B*BAA` is bijective
(in contrast to `not_bijective_lipaNonBijEndo`). -/
theorem bijective_bbaa_bool :
    Bijective (singleMarkerEndo (by decide : Fintype.card Bool = 2)
      ⟨[true], [true, false, false]⟩) :=
  bijective_singleMarkerEndo_bbaa_bool

private lemma lipaNonBij_eval_match {u : List Bool} (hu : u ≠ []) {i : ℕ} (hi : i < u.length)
    (hm : ∃ m ∈ lipaNonBijMarkers, m.MatchesAt (periodicWord u hu) (i : ℤ)) :
    compoundMarkerEndo (by decide : Fintype.card Bool = 2) lipaNonBijMarkers
      (periodicWord u hu) (i : ℤ) = !(u[i]) := by
  rw [compoundMarkerEndo_of_exists_matchesAt _ hm, twoSymbolFlip_bool,
    periodicWord_natCast_lt _ _ hi]

private lemma lipaNonBij_eval_not {u : List Bool} (hu : u ≠ []) {i : ℕ} (hi : i < u.length)
    (hm : ∀ m ∈ lipaNonBijMarkers, ¬ m.MatchesAt (periodicWord u hu) (i : ℤ)) :
    compoundMarkerEndo (by decide : Fintype.card Bool = 2) lipaNonBijMarkers
      (periodicWord u hu) (i : ℤ) = u[i] := by
  rw [compoundMarkerEndo_of_forall_not_matchesAt _ hm, periodicWord_natCast_lt _ _ hi]

/-- The compound marker endomorphism `[A*BAA, A*BABBA, B*BBA]` sends `...ABBABB...` to
`...BABBAB...`. -/
theorem lipaNonBijEndo_periodic_abb :
    compoundMarkerEndo (by decide : Fintype.card Bool = 2) lipaNonBijMarkers
      (periodicWord [false, true, true] (by decide)) =
      periodicWord [true, false, true] (by decide) := by
  rw [map_periodicWord_eq_iff (compoundMarkerEndo_shift _ _) _ _ (by decide)]
  intro i
  fin_cases i
  · exact (lipaNonBij_eval_match _ (by decide) (by decide)).trans rfl
  · exact (lipaNonBij_eval_match _ (by decide) (by decide)).trans rfl
  · exact (lipaNonBij_eval_not _ (by decide) (by decide)).trans rfl

/-- The compound marker endomorphism `[A*BAA, A*BABBA, B*BBA]` sends `...BAABAA...` to
`...BABBAB...`. -/
theorem lipaNonBijEndo_periodic_baa :
    compoundMarkerEndo (by decide : Fintype.card Bool = 2) lipaNonBijMarkers
      (periodicWord [true, false, false] (by decide)) =
      periodicWord [true, false, true] (by decide) := by
  rw [map_periodicWord_eq_iff (compoundMarkerEndo_shift _ _) _ _ (by decide)]
  intro i
  fin_cases i
  · exact (lipaNonBij_eval_not _ (by decide) (by decide)).trans rfl
  · exact (lipaNonBij_eval_not _ (by decide) (by decide)).trans rfl
  · exact (lipaNonBij_eval_match _ (by decide) (by decide)).trans rfl

/-- The compound marker endomorphism `[A*BAA, A*BABBA, B*BBA]` is not injective. -/
theorem not_injective_lipaNonBijEndo :
    ¬ Injective (compoundMarkerEndo (by decide : Fintype.card Bool = 2) lipaNonBijMarkers) := by
  intro hinj
  have heq := hinj (lipaNonBijEndo_periodic_abb.trans lipaNonBijEndo_periodic_baa.symm)
  have h0 := congrFun heq ((0 : ℕ) : ℤ)
  rw [periodicWord_natCast_lt _ _ (by decide), periodicWord_natCast_lt _ _ (by decide)] at h0
  cases h0

/-- The compound marker endomorphism `[A*BAA, A*BABBA, B*BBA]` is not bijective. -/
theorem not_bijective_lipaNonBijEndo :
    ¬ Bijective (compoundMarkerEndo (by decide : Fintype.card Bool = 2) lipaNonBijMarkers) :=
  fun h ↦ not_injective_lipaNonBijEndo h.1

end LipaNonBijective

/-! ### 3. Order-`4` compound marker automorphism -/

section OrderFour

/-- The compound marker list `[ABBABA*ABBAB, ABBAB*BABBAB, ABBAB*AABBAB]` over `Bool`. -/
def orderFourMarkers : List (MarkerPair Bool) :=
  [ ⟨[false, true, true, false, true, false], [false, true, true, false, true]⟩,
    ⟨[false, true, true, false, true], [true, false, true, true, false, true]⟩,
    ⟨[false, true, true, false, true], [false, false, true, true, false, true]⟩ ]

/-- Predicate asserting that the `5`-letter word `ABBAB` occurs in `c : ℤ → Bool` starting at
coordinate `p : ℤ` (covering `[p, p + 4]`). -/
def HasABBAB (c : ℤ → Bool) (p : ℤ) : Prop :=
  c p = false ∧ c (p + 1) = true ∧ c (p + 2) = true ∧ c (p + 3) = false ∧ c (p + 4) = true

/-- Definitional expansion of `HasABBAB`. -/
theorem hasABBAB_def (c : ℤ → Bool) (p : ℤ) :
    HasABBAB c p =
      (c p = false ∧ c (p + 1) = true ∧ c (p + 2) = true ∧
        c (p + 3) = false ∧ c (p + 4) = true) := rfl

/-- Characterization of `HasABBAB`. -/
@[simp, grind =]
theorem hasABBAB_iff {c : ℤ → Bool} {p : ℤ} :
    HasABBAB c p ↔
      c p = false ∧ c (p + 1) = true ∧ c (p + 2) = true ∧
        c (p + 3) = false ∧ c (p + 4) = true := Iff.rfl

/-- Predicate asserting that the pair `(k, k + 1)` in `c : ℤ → Bool` is framed by `ABBAB` wings
on `[k - 5, k - 1]` and `[k + 2, k + 6]`. -/
def IsFramedABBAB (c : ℤ → Bool) (k : ℤ) : Prop :=
  HasABBAB c (k - 5) ∧ HasABBAB c (k + 2)

/-- Definitional expansion of `IsFramedABBAB`. -/
theorem isFramedABBAB_def (c : ℤ → Bool) (k : ℤ) :
    IsFramedABBAB c k = (HasABBAB c (k - 5) ∧ HasABBAB c (k + 2)) := rfl

/-- Characterization of `IsFramedABBAB`. -/
@[simp, grind =]
theorem isFramedABBAB_iff {c : ℤ → Bool} {k : ℤ} :
    IsFramedABBAB c k ↔ HasABBAB c (k - 5) ∧ HasABBAB c (k + 2) := Iff.rfl

private lemma matchesAt_abbaba_abbab_iff (c : ℤ → Bool) (l : ℤ) :
    (⟨[false, true, true, false, true, false],
        [false, true, true, false, true]⟩ : MarkerPair Bool).MatchesAt c l ↔
      IsFramedABBAB c (l - 1) ∧ c (l - 1) = false := by
  rw [MarkerPair.matchesAt_iff, isFramedABBAB_iff]
  dsimp only [List.length_cons, List.length_nil]
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one, hasABBAB_iff, hasABBAB_iff]
  simp only [Fin.val_zero, CharP.cast_eq_zero, add_zero, Fin.val_succ, Nat.cast_add,
    Nat.cast_one, List.getElem_cons_zero, List.getElem_cons_succ, zero_add]
  ring_nf; tauto

private lemma matchesAt_abbab_xbabbab_iff (b : Bool) (c : ℤ → Bool) (l : ℤ) :
    (⟨[false, true, true, false, true],
        [b, false, true, true, false, true]⟩ : MarkerPair Bool).MatchesAt c l ↔
      IsFramedABBAB c l ∧ c (l + 1) = b := by
  rw [MarkerPair.matchesAt_iff, isFramedABBAB_iff]
  dsimp only [List.length_cons, List.length_nil]
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_one, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one, hasABBAB_iff, hasABBAB_iff]
  simp only [Fin.val_zero, CharP.cast_eq_zero, add_zero, Fin.val_succ, Nat.cast_add,
    Nat.cast_one, List.getElem_cons_zero, List.getElem_cons_succ, zero_add]
  ring_nf; tauto

/-- Characterization of matching any marker in `orderFourMarkers` at site `l`: either `l` is the
left center of a framed pair (`IsFramedABBAB c l`), or `l - 1` is the left center of a framed
pair with `c (l - 1) = false`. -/
theorem matchesAt_orderFourMarkers_iff (c : ℤ → Bool) (l : ℤ) :
    (∃ m ∈ orderFourMarkers, m.MatchesAt c l) ↔
      IsFramedABBAB c l ∨ (IsFramedABBAB c (l - 1) ∧ c (l - 1) = false) := by
  simp only [orderFourMarkers, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, matchesAt_abbaba_abbab_iff, matchesAt_abbab_xbabbab_iff]
  constructor
  · rintro (h | h | h) <;> [exact Or.inr h; exact Or.inl h.1; exact Or.inl h.1]
  · rintro (h | h)
    · cases hb : c (l + 1)
      · exact Or.inr (Or.inr ⟨h, rfl⟩)
      · exact Or.inr (Or.inl ⟨h, rfl⟩)
    · exact Or.inl h

private lemma hasABBAB_framed_wing_contradiction {c d : ℤ → Bool} {p s : ℤ}
    (hp : HasABBAB d p) (hs1 : p ≤ s) (hs2 : s ≤ p + 4)
    (hc : IsFramedABBAB c s ∨ IsFramedABBAB c (s - 1))
    (hpres : ∀ q : ℤ, IsFramedABBAB c q → IsFramedABBAB d q) : False := by
  obtain ⟨c0, c1, c2, c3, c4⟩ := hp
  obtain ⟨k, hk⟩ : ∃ k : Fin 5, s = p + (k.1 : ℤ) :=
    ⟨⟨(s - p).toNat, by omega⟩, by dsimp only; omega⟩
  rw [hk] at hc
  fin_cases k <;> dsimp only at hc <;> rcases hc with h | h <;> have hq := hpres _ h
  · have ha := hq.2.1; rw [show p + (0 : ℕ) + 2 = p + 2 by omega, c2] at ha; cases ha
  · have ha := hq.2.1; rw [show p + (0 : ℕ) - 1 + 2 = p + 1 by omega, c1] at ha; cases ha
  · have ha := hq.1.2.2.2.2; rw [show p + (1 : ℕ) - 5 + 4 = p by omega, c0] at ha; cases ha
  · have ha := hq.2.1; rw [show p + (1 : ℕ) - 1 + 2 = p + 2 by omega, c2] at ha; cases ha
  · have ha := hq.2.1; rw [show p + (2 : ℕ) + 2 = p + 4 by omega, c4] at ha; cases ha
  · have ha := hq.1.2.2.2.2; rw [show p + (2 : ℕ) - 1 - 5 + 4 = p by omega, c0] at ha; cases ha
  · have ha := hq.1.2.2.2.1; rw [show p + (3 : ℕ) - 5 + 3 = p + 1 by omega, c1] at ha; cases ha
  · have ha := hq.2.1; rw [show p + (3 : ℕ) - 1 + 2 = p + 4 by omega, c4] at ha; cases ha
  · have ha := hq.1.2.2.2.2; rw [show p + (4 : ℕ) - 5 + 4 = p + 3 by omega, c3] at ha; cases ha
  · have ha := hq.1.2.2.1; rw [show p + (4 : ℕ) - 1 - 5 + 2 = p by omega, c0] at ha; cases ha

private lemma hasABBAB_of_agree {c d : ℤ → Bool} {p : ℤ}
    (h : ∀ s : ℤ, p ≤ s → s ≤ p + 4 → c s = d s) (hd : HasABBAB d p) : HasABBAB c p :=
  ⟨(h p (by omega) (by omega)).trans hd.1, (h (p + 1) (by omega) (by omega)).trans hd.2.1,
    (h (p + 2) (by omega) (by omega)).trans hd.2.2.1,
    (h (p + 3) (by omega) (by omega)).trans hd.2.2.2.1,
    (h (p + 4) (by omega) (by omega)).trans hd.2.2.2.2⟩

private lemma hasABBAB_orderFourEndo_of_hasABBAB {c : ℤ → Bool} {p : ℤ} (hp : HasABBAB c p) :
    HasABBAB (compoundMarkerEndo (by decide : Fintype.card Bool = 2) orderFourMarkers c) p :=
  hasABBAB_of_agree (fun s hs1 hs2 ↦
    compoundMarkerEndo_of_forall_not_matchesAt _ fun m hm hmatch ↦
      hasABBAB_framed_wing_contradiction hp hs1 hs2
        (((matchesAt_orderFourMarkers_iff c s).mp ⟨m, hm, hmatch⟩).imp id And.left) fun _ ↦ id) hp

/-- An `ABBAB` block starting at `p` is preserved in both directions by `orderFourMarkers`. -/
theorem hasABBAB_orderFourEndo_iff (c : ℤ → Bool) (p : ℤ) :
    HasABBAB (compoundMarkerEndo (by decide : Fintype.card Bool = 2) orderFourMarkers c) p ↔
      HasABBAB c p := by
  refine ⟨fun hφ ↦ hasABBAB_of_agree (fun s hs1 hs2 ↦ ?_) hφ, hasABBAB_orderFourEndo_of_hasABBAB⟩
  exact (compoundMarkerEndo_of_forall_not_matchesAt _ fun m hm hmatch ↦
    hasABBAB_framed_wing_contradiction hφ hs1 hs2
      (((matchesAt_orderFourMarkers_iff c s).mp ⟨m, hm, hmatch⟩).imp id And.left)
      fun _ hq ↦ ⟨hasABBAB_orderFourEndo_of_hasABBAB hq.1,
        hasABBAB_orderFourEndo_of_hasABBAB hq.2⟩).symm

/-- Framing `IsFramedABBAB c k` is invariant under `orderFourMarkers`. -/
theorem isFramedABBAB_orderFourEndo_iff (c : ℤ → Bool) (k : ℤ) :
    IsFramedABBAB (compoundMarkerEndo (by decide : Fintype.card Bool = 2) orderFourMarkers c) k ↔
      IsFramedABBAB c k := by
  simp only [isFramedABBAB_iff, hasABBAB_orderFourEndo_iff]

private lemma isFramedABBAB_iterate_iff (c : ℤ → Bool) (k : ℤ) (n : ℕ) :
    IsFramedABBAB ((compoundMarkerEndo (by decide : Fintype.card Bool = 2)
        orderFourMarkers)^[n] c) k ↔ IsFramedABBAB c k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', isFramedABBAB_orderFourEndo_iff, ih]

private lemma not_isFramedABBAB_succ_of_isFramedABBAB {c : ℤ → Bool} {k : ℤ}
    (hk : IsFramedABBAB c k) : ¬ IsFramedABBAB c (k + 1) := fun hk1 ↦ by
  have hd := hk1.1.1
  rw [show k + 1 - 5 = k - 5 + 1 by omega, hk.1.2.1] at hd
  cases hd

private def orderFourPairStep (p : Bool × Bool) : Bool × Bool :=
  (!p.1, if p.1 = false then !p.2 else p.2)

private lemma orderFourPairStep_four (p : Bool × Bool) : orderFourPairStep^[4] p = p := by
  rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

private lemma orderFourEndo_pair_of_isFramedABBAB {c : ℤ → Bool} {k : ℤ}
    (hk : IsFramedABBAB c k) :
    (compoundMarkerEndo (by decide : Fintype.card Bool = 2) orderFourMarkers c k,
      compoundMarkerEndo (by decide : Fintype.card Bool = 2) orderFourMarkers c (k + 1)) =
      orderFourPairStep (c k, c (k + 1)) := by
  have hfst : compoundMarkerEndo (by decide : Fintype.card Bool = 2) orderFourMarkers c k =
      !(c k) := by
    rw [compoundMarkerEndo_of_exists_matchesAt _
      ((matchesAt_orderFourMarkers_iff c k).mpr (Or.inl hk)), twoSymbolFlip_bool]
  have hsnd_iff : (∃ m ∈ orderFourMarkers, m.MatchesAt c (k + 1)) ↔ c k = false := by
    rw [matchesAt_orderFourMarkers_iff, show k + 1 - 1 = k by omega]
    exact ⟨fun h ↦ h.elim (fun hk1 ↦ absurd hk1 (not_isFramedABBAB_succ_of_isFramedABBAB hk))
      And.right, fun h ↦ Or.inr ⟨hk, h⟩⟩
  have hsnd : compoundMarkerEndo (by decide : Fintype.card Bool = 2) orderFourMarkers c (k + 1) =
      if c k = false then !(c (k + 1)) else c (k + 1) := by
    by_cases hck : c k = false
    · rw [ite_eq_left hck, compoundMarkerEndo_of_exists_matchesAt _ (hsnd_iff.mpr hck),
        twoSymbolFlip_bool]
    · rw [ite_eq_right hck, compoundMarkerEndo_of_forall_not_matchesAt _ fun m hm hmatch ↦
        hck (hsnd_iff.mp ⟨m, hm, hmatch⟩)]
  exact Prod.ext hfst hsnd

private lemma orderFourEndo_iterate_pair_of_isFramedABBAB {c : ℤ → Bool} {k : ℤ}
    (hk : IsFramedABBAB c k) (n : ℕ) :
    ((compoundMarkerEndo (by decide : Fintype.card Bool = 2) orderFourMarkers)^[n] c k,
      (compoundMarkerEndo (by decide : Fintype.card Bool = 2) orderFourMarkers)^[n] c (k + 1)) =
      orderFourPairStep^[n] (c k, c (k + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      orderFourEndo_pair_of_isFramedABBAB ((isFramedABBAB_iterate_iff c k n).mpr hk), ih]

private lemma orderFourEndo_iterate_eq_of_not_framed {c : ℤ → Bool} {l : ℤ}
    (h0 : ¬ IsFramedABBAB c l) (h1 : ¬ IsFramedABBAB c (l - 1)) (n : ℕ) :
    (compoundMarkerEndo (by decide : Fintype.card Bool = 2) orderFourMarkers)^[n] c l = c l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hno : ∀ m ∈ orderFourMarkers,
        ¬ m.MatchesAt ((compoundMarkerEndo (by decide : Fintype.card Bool = 2)
          orderFourMarkers)^[n] c) l := fun m hm hmatch ↦ by
      have hfr := (matchesAt_orderFourMarkers_iff _ l).mp ⟨m, hm, hmatch⟩
      rw [isFramedABBAB_iterate_iff, isFramedABBAB_iterate_iff] at hfr
      exact hfr.elim h0 (fun h ↦ h1 h.1)
    rw [Function.iterate_succ_apply', compoundMarkerEndo_of_forall_not_matchesAt _ hno, ih]

/-- The `4`-th iterate of the compound marker endomorphism `orderFourMarkers` is the identity on
`ℤ → Bool`. -/
theorem iterate_four_orderFourEndo (c : ℤ → Bool) :
    (compoundMarkerEndo (by decide : Fintype.card Bool = 2) orderFourMarkers)^[4] c = c := by
  funext l
  by_cases h0 : IsFramedABBAB c l
  · have hp := congrArg Prod.fst (orderFourEndo_iterate_pair_of_isFramedABBAB h0 4)
    rwa [orderFourPairStep_four] at hp
  · by_cases h1 : IsFramedABBAB c (l - 1)
    · have hp := congrArg Prod.snd (orderFourEndo_iterate_pair_of_isFramedABBAB h1 4)
      rw [show l - 1 + 1 = l by omega, orderFourPairStep_four] at hp
      exact hp
    · exact orderFourEndo_iterate_eq_of_not_framed h0 h1 4

/-- The compound marker endomorphism `orderFourMarkers` is bijective on `ℤ → Bool`. -/
theorem bijective_orderFourEndo :
    Bijective (compoundMarkerEndo (by decide : Fintype.card Bool = 2) orderFourMarkers) := by
  let φ := compoundMarkerEndo (by decide : Fintype.card Bool = 2) orderFourMarkers
  refine ⟨fun c₁ c₂ h ↦ ?_, fun y ↦ ⟨φ^[3] y, ?_⟩⟩
  · have h3 := congrArg (φ^[3]) h
    have h4₁ : φ^[3] (φ c₁) = φ^[4] c₁ := by rw [← Function.iterate_succ_apply]
    have h4₂ : φ^[3] (φ c₂) = φ^[4] c₂ := by rw [← Function.iterate_succ_apply]
    rw [h4₁, h4₂, iterate_four_orderFourEndo, iterate_four_orderFourEndo] at h3; exact h3
  · change φ (φ^[3] y) = y
    rw [← Function.iterate_succ_apply' φ 3 y]; exact iterate_four_orderFourEndo y

/-- The order-`4` compound marker automorphism `[ABBABA*ABBAB, ABBAB*BABBAB, ABBAB*AABBAB]` in
`FullShiftAut Bool ℤ`. -/
noncomputable def orderFourAut : FullShiftAut Bool ℤ :=
  FullShiftAut.ofContinuousBijective
    (compoundMarkerEndo (by decide : Fintype.card Bool = 2) orderFourMarkers)
    (continuous_compoundMarkerEndo _ _) (compoundMarkerEndo_shift _ _) bijective_orderFourEndo

/-- Action of `orderFourAut` on `ℤ → Bool` agrees with `compoundMarkerEndo` on
`orderFourMarkers`. -/
@[simp, grind =]
theorem coe_orderFourAut (c : ℤ → Bool) :
    orderFourAut.1 c =
      compoundMarkerEndo (by decide : Fintype.card Bool = 2) orderFourMarkers c := rfl

/-- `orderFourAut` belongs to `compoundMarkerAutSet`. -/
theorem orderFourAut_mem_compoundMarkerAutSet :
    orderFourAut ∈ compoundMarkerAutSet (by decide : Fintype.card Bool = 2) :=
  ⟨orderFourMarkers, rfl⟩

/-- `orderFourAut` satisfies `orderFourAut ^ 4 = 1`. -/
@[simp]
theorem orderFourAut_pow_four : orderFourAut ^ 4 = 1 :=
  FullShiftAut.ext fun c ↦ by
    have hcoe : (orderFourAut.1 : (ℤ → Bool) → ℤ → Bool) =
        compoundMarkerEndo (by decide : Fintype.card Bool = 2) orderFourMarkers :=
      funext coe_orderFourAut
    rw [FullShiftAut.pow_apply, hcoe, iterate_four_orderFourEndo c, FullShiftAut.one_apply]

/-- `orderFourAut` has exact group order `4`. -/
theorem orderOf_orderFourAut : orderOf orderFourAut = 4 := by
  rw [orderOf_eq_iff (by decide : 0 < 4)]
  refine ⟨orderFourAut_pow_four, fun m hm4 hm0 heq ↦ ?_⟩
  let c₀ : ℤ → Bool := periodicWord [false, true, true, false, true, false, false] (by decide)
  have hframed : IsFramedABBAB c₀ 5 := by
    rw [isFramedABBAB_iff, hasABBAB_iff, hasABBAB_iff]; decide
  have hpair := orderFourEndo_iterate_pair_of_isFramedABBAB hframed m
  have hc56 : (c₀ 5, c₀ 6) = (false, false) := by decide
  have heqm : (orderFourAut ^ m).1 c₀ = c₀ := by rw [heq, FullShiftAut.one_apply]
  have hcoe : (orderFourAut.1 : (ℤ → Bool) → ℤ → Bool) =
      compoundMarkerEndo (by decide : Fintype.card Bool = 2) orderFourMarkers :=
    funext coe_orderFourAut
  rw [FullShiftAut.pow_apply, hcoe] at heqm
  have h5 := congrFun heqm 5
  have h6 := congrFun heqm 6
  have hpair' : (c₀ 5, c₀ 6) = orderFourPairStep^[m] (false, false) := by
    rw [← h5, ← h6, ← hc56]; exact hpair
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl <;>
    exact absurd hpair' (by decide)

end OrderFour

/-! ### 4. Infinite-order compound marker automorphism (`* ∘ AAB*BAA`) -/

section InfiniteOrder

/-- All length-`(3, 3)` marker pairs over `Bool` except `AAB*BAA`, yielding `63` markers whose
compound marker endomorphism equals `* ∘ AAB*BAA`. -/
def infOrderMarkers : List (MarkerPair Bool) :=
  let words3 : List (List Bool) :=
    [false, true].flatMap fun a ↦
      [false, true].flatMap fun b ↦
        [false, true].map fun c ↦ [a, b, c]
  (words3.flatMap fun α ↦ words3.map fun ω ↦ ⟨α, ω⟩).filter
    fun m ↦ decide (m ≠ ⟨[false, false, true], [true, false, false]⟩)

/-- `infOrderMarkers` consists of exactly `63` marker pairs. -/
theorem infOrderMarkers_length : infOrderMarkers.length = 63 := by
  decide

private lemma mem_words3_iff (w : List Bool) :
    w ∈ ([false, true].flatMap fun a ↦
      [false, true].flatMap fun b ↦
        [false, true].map fun c ↦ [a, b, c]) ↔ w.length = 3 := by
  constructor
  · intro hw
    simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨a, _, b, _, c, _, rfl⟩; rfl
  · intro hlen
    match w with
    | [a, b, c] => cases a <;> cases b <;> cases c <;> decide
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen

/-- Membership characterization for `infOrderMarkers`: `m` belongs to `infOrderMarkers` if and only
if `m.head.length = 3`, `m.tail.length = 3`, and `m ≠ ⟨[false, false, true], [true, false, false]⟩`.
-/
theorem mem_infOrderMarkers_iff (m : MarkerPair Bool) :
    m ∈ infOrderMarkers ↔
      m.head.length = 3 ∧ m.tail.length = 3 ∧
        m ≠ ⟨[false, false, true], [true, false, false]⟩ := by
  cases m with
  | mk mh mt =>
    dsimp only [infOrderMarkers]
    rw [List.mem_filter, List.mem_flatMap]
    simp only [List.mem_map, decide_eq_true_eq, mem_words3_iff, MarkerPair.mk.injEq]
    constructor
    · rintro ⟨⟨α, hα, ω, hω, rfl, rfl⟩, hne⟩; exact ⟨hα, hω, hne⟩
    · rintro ⟨hh, ht, hne⟩; exact ⟨⟨mh, hh, mt, ht, rfl, rfl⟩, hne⟩

private lemma matchesAt_infOrderMarkers_iff (c : ℤ → Bool) (l : ℤ) :
    (∃ m ∈ infOrderMarkers, m.MatchesAt c l) ↔
      ¬ (⟨[false, false, true], [true, false, false]⟩ : MarkerPair Bool).MatchesAt c l := by
  let m₀ : MarkerPair Bool := ⟨[false, false, true], [true, false, false]⟩
  let mc : MarkerPair Bool :=
    ⟨[c (l - 3), c (l - 2), c (l - 1)], [c (l + 1), c (l + 2), c (l + 3)]⟩
  have hmc : ∀ m : MarkerPair Bool, m.head.length = 3 → m.tail.length = 3 →
      (m.MatchesAt c l ↔ m = mc) := by
    intro ⟨mh, mt⟩ hh ht
    match mh, mt, hh, ht with
    | [a0, a1, a2], [b0, b1, b2], _, _ =>
      rw [MarkerPair.matchesAt_iff]; dsimp only [mc, List.length_cons, List.length_nil]
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one,
        Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
      simp only [Fin.val_zero, CharP.cast_eq_zero, add_zero, Fin.val_succ, Nat.cast_add,
        Nat.cast_one, List.getElem_cons_zero, List.getElem_cons_succ, zero_add,
        MarkerPair.mk.injEq, List.cons.injEq, and_true]
      ring_nf; constructor
      · rintro ⟨⟨h0, h1, h2⟩, ⟨t0, t1, t2⟩⟩
        exact ⟨⟨h0.symm, h1.symm, h2.symm⟩, ⟨t0.symm, t1.symm, t2.symm⟩⟩
      · rintro ⟨⟨h0, h1, h2⟩, ⟨t0, t1, t2⟩⟩
        exact ⟨⟨h0.symm, h1.symm, h2.symm⟩, ⟨t0.symm, t1.symm, t2.symm⟩⟩
  constructor
  · rintro ⟨m, hm, hmatch⟩
    obtain ⟨hh, ht, hne⟩ := (mem_infOrderMarkers_iff m).mp hm
    rw [(hmc m hh ht).mp hmatch] at hne; rw [hmc m₀ rfl rfl]; exact hne.symm
  · intro hnot
    rw [hmc m₀ rfl rfl] at hnot
    exact ⟨mc, (mem_infOrderMarkers_iff mc).mpr ⟨rfl, rfl, fun heq ↦ hnot heq.symm⟩,
      (hmc mc rfl rfl).mpr rfl⟩

/-- The compound marker endomorphism `infOrderMarkers` equals the composition of `*` and `AAB*BAA`.
-/
theorem compoundMarkerEndo_infOrderMarkers_eq_comp :
    compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers =
      singleMarkerEndo (by decide : Fintype.card Bool = 2) ⟨[], []⟩ ∘
        singleMarkerEndo (by decide : Fintype.card Bool = 2)
          ⟨[false, false, true], [true, false, false]⟩ := by
  funext c l
  rw [Function.comp_apply, singleMarkerEndo_of_matchesAt _ (by simp), twoSymbolFlip_bool]
  by_cases hm : (⟨[false, false, true], [true, false, false]⟩ : MarkerPair Bool).MatchesAt c l
  · rw [singleMarkerEndo_of_matchesAt _ hm, twoSymbolFlip_bool, Bool.not_not]
    exact compoundMarkerEndo_of_forall_not_matchesAt _ fun m hm' hmatch ↦
      ((matchesAt_infOrderMarkers_iff c l).mp ⟨m, hm', hmatch⟩) hm
  · rw [singleMarkerEndo_of_not_matchesAt _ hm]
    exact (compoundMarkerEndo_of_exists_matchesAt _
      ((matchesAt_infOrderMarkers_iff c l).mpr hm)).trans (twoSymbolFlip_bool (c l))

/-- The single marker pair `AAB*BAA` is saturated. -/
theorem isSaturated_aabbaa_bool :
    (⟨[false, false, true], [true, false, false]⟩ : MarkerPair Bool).IsSaturated := by
  decide

/-- The compound marker endomorphism `infOrderMarkers` is bijective on `ℤ → Bool`. -/
theorem bijective_infOrderEndo :
    Bijective (compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers) := by
  rw [compoundMarkerEndo_infOrderMarkers_eq_comp]
  exact ((isSaturated_iff_bijective_singleMarkerEndo _ _).mp (by decide)).comp
    ((isSaturated_iff_bijective_singleMarkerEndo _ _).mp isSaturated_aabbaa_bool)

/-- The infinite-order compound marker automorphism `* ∘ AAB*BAA` in `FullShiftAut Bool ℤ`. -/
noncomputable def infOrderAut : FullShiftAut Bool ℤ :=
  FullShiftAut.ofContinuousBijective
    (compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers)
    (continuous_compoundMarkerEndo _ _) (compoundMarkerEndo_shift _ _) bijective_infOrderEndo

/-- Action of `infOrderAut` on `ℤ → Bool` agrees with `compoundMarkerEndo` on
`infOrderMarkers`. -/
@[simp, grind =]
theorem coe_infOrderAut (c : ℤ → Bool) :
    infOrderAut.1 c =
      compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers c := rfl

/-- `infOrderAut` belongs to `compoundMarkerAutSet`. -/
theorem infOrderAut_mem_compoundMarkerAutSet :
    infOrderAut ∈ compoundMarkerAutSet (by decide : Fintype.card Bool = 2) :=
  ⟨infOrderMarkers, rfl⟩

private def infStepLocal (c : ℤ → Bool) (l : ℤ) : Bool :=
  if c (l - 3) = false ∧ c (l - 2) = false ∧ c (l - 1) = true ∧
      c (l + 1) = true ∧ c (l + 2) = false ∧ c (l + 3) = false
  then c l else !(c l)

private lemma infOrderEndo_apply_eq_infStepLocal (c : ℤ → Bool) (l : ℤ) :
    compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers c l =
      infStepLocal c l := by
  rw [compoundMarkerEndo_infOrderMarkers_eq_comp, Function.comp_apply,
    singleMarkerEndo_of_matchesAt _ (by simp), twoSymbolFlip_bool]
  have hm :
      (⟨[false, false, true], [true, false, false]⟩ : MarkerPair Bool).MatchesAt c l ↔
        c (l - 3) = false ∧ c (l - 2) = false ∧ c (l - 1) = true ∧
          c (l + 1) = true ∧ c (l + 2) = false ∧ c (l + 3) = false := by
    rw [MarkerPair.matchesAt_iff]; dsimp only [List.length_cons, List.length_nil]
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one,
      Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    simp only [Fin.val_zero, CharP.cast_eq_zero, add_zero, Fin.val_succ, Nat.cast_add,
      Nat.cast_one, List.getElem_cons_zero, List.getElem_cons_succ, zero_add]
    ring_nf; tauto
  by_cases h : (⟨[false, false, true], [true, false, false]⟩ : MarkerPair Bool).MatchesAt c l
  · rw [singleMarkerEndo_of_matchesAt _ h, twoSymbolFlip_bool, Bool.not_not,
      infStepLocal, ite_eq_left (hm.mp h)]
  · rw [singleMarkerEndo_of_not_matchesAt _ h,
      infStepLocal, ite_eq_right (fun h' ↦ h (hm.mpr h'))]

private lemma infStepLocal_congr {c₁ c₂ : ℤ → Bool} {l : ℤ}
    (h : ∀ t : ℤ, l - 3 ≤ t → t ≤ l + 3 → c₁ t = c₂ t) :
    infStepLocal c₁ l = infStepLocal c₂ l := by
  simp only [infStepLocal,
    h (l - 3) (by omega) (by omega), h (l - 2) (by omega) (by omega),
    h (l - 1) (by omega) (by omega), h l (by omega) (by omega),
    h (l + 1) (by omega) (by omega), h (l + 2) (by omega) (by omega),
    h (l + 3) (by omega) (by omega)]

private lemma infOrderEndo_periodic6 {u v : List Bool} (hu : u ≠ []) (hv : v ≠ [])
    (hlen : u.length = v.length) (hv6 : v.length = 6)
    (h6 : ∀ k : Fin 6, infStepLocal (periodicWord u hu) (k.1 : ℤ) = v[k.1]'(by omega)) :
    compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers
      (periodicWord u hu) = periodicWord v hv := by
  rw [map_periodicWord_eq_iff (compoundMarkerEndo_shift _ _) hu hv hlen]
  intro i; rw [infOrderEndo_apply_eq_infStepLocal]; exact h6 ⟨i.1, by omega⟩

private lemma infEndo_cycle6 :
    let φ := compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers
    let u0 := periodicWord [false, false, false, true, false, true] (by decide)
    let u1 := periodicWord [true, true, true, false, false, false] (by decide)
    let u2 := periodicWord [false, true, false, true, true, true] (by decide)
    let u3 := periodicWord [true, false, true, false, false, false] (by decide)
    let u4 := periodicWord [false, false, false, true, true, true] (by decide)
    let u5 := periodicWord [true, true, true, false, true, false] (by decide)
    φ u0 = u1 ∧ φ u1 = u2 ∧ φ u2 = u3 ∧ φ u3 = u4 ∧ φ u4 = u5 ∧ φ u5 = u0 :=
  ⟨infOrderEndo_periodic6 (by decide) (by decide) rfl rfl (by decide),
    infOrderEndo_periodic6 (by decide) (by decide) rfl rfl (by decide),
    infOrderEndo_periodic6 (by decide) (by decide) rfl rfl (by decide),
    infOrderEndo_periodic6 (by decide) (by decide) rfl rfl (by decide),
    infOrderEndo_periodic6 (by decide) (by decide) rfl rfl (by decide),
    infOrderEndo_periodic6 (by decide) (by decide) rfl rfl (by decide)⟩

private lemma six_dvd_of_infOrderAut_pow_eq_one {k : ℕ} (hk : infOrderAut ^ k = 1) : 6 ∣ k := by
  let u0 := periodicWord [false, false, false, true, false, true] (by decide)
  let φ := compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := infEndo_cycle6
  have h6 : φ^[6] u0 = u0 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    change φ (φ (φ (φ (φ (φ u0))))) = u0; dsimp only [φ, u0]; rw [e0, e1, e2, e3, e4, e5]
  have hmul : ∀ q : ℕ, φ^[6 * q] u0 = u0 := fun q ↦ by
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, h6, ih]
  have hrem : φ^[k % 6] u0 = u0 := by
    have heq : (infOrderAut ^ k).1 u0 = u0 := by rw [hk, FullShiftAut.one_apply]
    have hcoe : (infOrderAut.1 : (ℤ → Bool) → ℤ → Bool) = φ := funext coe_infOrderAut
    rw [FullShiftAut.pow_apply, hcoe] at heq
    rw [show k = k % 6 + 6 * (k / 6) by omega, Function.iterate_add_apply, hmul] at heq; exact heq
  have hmod : k % 6 = 0 := by
    rcases (by omega : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨
        k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5) with h | h | h | h | h | h
    · exact h
    · rw [h, Function.iterate_one] at hrem
      dsimp only [φ, u0] at hrem; rw [e0] at hrem; exact absurd (congrFun hrem 0) (by decide)
    · rw [h, Function.iterate_succ_apply', Function.iterate_one] at hrem
      dsimp only [φ, u0] at hrem; rw [e0, e1] at hrem; exact absurd (congrFun hrem 1) (by decide)
    · rw [h, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
        at hrem; dsimp only [φ, u0] at hrem; rw [e0, e1, e2] at hrem
      exact absurd (congrFun hrem 0) (by decide)
    · rw [h, show (4 : ℕ) = 1 + 1 + 1 + 1 by rfl, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one] at hrem
      dsimp only [φ, u0] at hrem; rw [e0, e1, e2, e3] at hrem
      exact absurd (congrFun hrem 4) (by decide)
    · rw [h, show (5 : ℕ) = 1 + 1 + 1 + 1 + 1 by rfl, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_one] at hrem; dsimp only [φ, u0] at hrem
      rw [e0, e1, e2, e3, e4] at hrem; exact absurd (congrFun hrem 0) (by decide)
  exact Nat.dvd_of_mod_eq_zero hmod

private def pw6 (L M R : List Bool) (hL : L ≠ []) (hM : M ≠ []) (hR : R ≠ []) (i : ℤ) : Bool :=
  if i < 0 then periodicWord L hL i else if i < 6 then periodicWord M hM i else periodicWord R hR i

private lemma infOrderEndo_pw6_eq {L M R L' M' R' : List Bool}
    {hL : L ≠ []} {hM : M ≠ []} {hR : R ≠ []} {hL' : L' ≠ []} {hM' : M' ≠ []} {hR' : R' ≠ []}
    (hLeft : compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers
      (periodicWord L hL) = periodicWord L' hL')
    (hRight : compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers
      (periodicWord R hR) = periodicWord R' hR')
    (hMid : ∀ k : Fin 12,
      infStepLocal (pw6 L M R hL hM hR) ((k.1 : ℤ) - 3) =
        pw6 L' M' R' hL' hM' hR' ((k.1 : ℤ) - 3)) :
    compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers
      (pw6 L M R hL hM hR) = pw6 L' M' R' hL' hM' hR' := by
  funext i; rw [infOrderEndo_apply_eq_infStepLocal]
  by_cases hi1 : i < -3
  · have hc : infStepLocal (pw6 L M R hL hM hR) i = infStepLocal (periodicWord L hL) i :=
      infStepLocal_congr fun t _ ht2 ↦ by simp only [pw6, ite_eq_left (by omega : t < 0)]
    rw [hc, ← infOrderEndo_apply_eq_infStepLocal, hLeft, pw6, ite_eq_left (by omega)]
  · by_cases hi2 : 9 ≤ i
    · have hc : infStepLocal (pw6 L M R hL hM hR) i = infStepLocal (periodicWord R hR) i :=
        infStepLocal_congr fun t ht1 _ ↦ by
          simp only [pw6, ite_eq_right (by omega : ¬ t < 0), ite_eq_right (by omega : ¬ t < 6)]
      rw [hc, ← infOrderEndo_apply_eq_infStepLocal, hRight, pw6,
        ite_eq_right (by omega : ¬ i < 0), ite_eq_right (by omega : ¬ i < 6)]
    · have hk : (i + 3).toNat < 12 := by omega
      have hidx : (((i + 3).toNat : ℕ) : ℤ) - 3 = i := by omega
      simpa only [hidx] using hMid ⟨(i + 3).toNat, hk⟩

private def soliton0 : ℤ → Bool :=
  pw6 [false, false, false, true, true, true] [false, false, false, true, false, true]
    [false, false, false, true, false, true] (by decide) (by decide) (by decide)

private lemma infOrderEndo_soliton_six :
    (compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers)^[6] soliton0 =
      shift (-6) soliton0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := infEndo_cycle6
  let s1 := pw6 [true, true, true, false, true, false] [true, true, true, false, false, false]
    [true, true, true, false, false, false] (by decide) (by decide) (by decide)
  let s2 := pw6 [false, false, false, true, false, true] [false, false, false, true, true, true]
    [false, true, false, true, true, true] (by decide) (by decide) (by decide)
  let s3 := pw6 [true, true, true, false, false, false] [true, true, true, false, false, false]
    [true, false, true, false, false, false] (by decide) (by decide) (by decide)
  let s4 := pw6 [false, true, false, true, true, true] [false, true, false, true, true, true]
    [false, false, false, true, true, true] (by decide) (by decide) (by decide)
  let s5 := pw6 [true, false, true, false, false, false] [true, false, true, false, false, false]
    [true, true, true, false, true, false] (by decide) (by decide) (by decide)
  let s6 := pw6 [false, false, false, true, true, true] [false, false, false, true, true, true]
    [false, false, false, true, false, true] (by decide) (by decide) (by decide)
  have hs0 : compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers soliton0 = s1 :=
    infOrderEndo_pw6_eq e4 e0 (by decide)
  have hs1 : compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers s1 = s2 :=
    infOrderEndo_pw6_eq e5 e1 (by decide)
  have hs2 : compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers s2 = s3 :=
    infOrderEndo_pw6_eq e0 e2 (by decide)
  have hs3 : compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers s3 = s4 :=
    infOrderEndo_pw6_eq e1 e3 (by decide)
  have hs4 : compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers s4 = s5 :=
    infOrderEndo_pw6_eq e2 e4 (by decide)
  have hs5 : compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers s5 = s6 :=
    infOrderEndo_pw6_eq e3 e5 (by decide)
  have hshift : s6 = shift (-6) soliton0 := by
    funext i; rw [shift_apply]; simp only [s6, pw6, soliton0]
    have hper : ∀ (w : List Bool) (hw : w ≠ []), w.length = 6 →
        periodicWord w hw (-6 + i) = periodicWord w hw i := fun w hw hw6 ↦ by
      have h := periodicWord_add_length w hw (-6 + i)
      rw [show (-6 + i) + (w.length : ℤ) = i by rw [hw6]; omega] at h; exact h.symm
    split_ifs with h1 h2 h3 h4 h5 <;> first | omega | exact (hper _ _ rfl).symm
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [hs0, hs1, hs2, hs3, hs4, hs5, hshift]

private lemma infOrderEndo_iterate_six_mul_soliton0 (r : ℕ) :
    (compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers)^[6 * r] soliton0 =
      shift (-6 * (r : ℤ)) soliton0 := by
  let φ := compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers
  induction r with
  | zero => simp
  | succ r ih =>
    have hshift : φ^[6] (shift (-6 * (r : ℤ)) soliton0) =
        shift (-6 * (r : ℤ)) (φ^[6] soliton0) :=
      Function.Commute.iterate_left
        (fun c ↦ compoundMarkerEndo_shift _ _ (-6 * (r : ℤ)) c) 6 soliton0
    rw [Nat.mul_succ, add_comm, Function.iterate_add_apply]
    change φ^[6] (φ^[6 * r] soliton0) = _
    rw [ih, hshift, infOrderEndo_soliton_six, ← shift_add]; congr 1; push_cast; ring

private lemma periodicWord_V_four_sub_six_mul (r : ℕ) :
    periodicWord [false, false, false, true, true, true] (by decide) (4 - 6 * (r : ℤ)) = true := by
  induction r with
  | zero => decide
  | succ r ih =>
    have hadd := periodicWord_add_length [false, false, false, true, true, true]
      (by decide) (4 - 6 * ((r + 1 : ℕ) : ℤ))
    have hidx : 4 - 6 * ((r + 1 : ℕ) : ℤ) +
        (([false, false, false, true, true, true] : List Bool).length : ℤ) =
        4 - 6 * (r : ℤ) := by simp only [List.length_cons, List.length_nil]; push_cast; ring
    rw [hidx] at hadd; exact hadd.symm.trans ih

/-- Every positive power `infOrderAut ^ k` (`1 ≤ k`) is distinct from `1`. -/
theorem infOrderAut_pow_ne_one : ∀ k : ℕ, 1 ≤ k → infOrderAut ^ k ≠ 1 := by
  intro k hk hpow
  obtain ⟨r, rfl⟩ := six_dvd_of_infOrderAut_pow_eq_one hpow
  have hr : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ by rw [hr0, mul_zero] at hk; omega
  have h4 := congrFun (congrArg (fun φ : FullShiftAut Bool ℤ ↦ φ.1 soliton0) hpow) 4
  have hcoe : (infOrderAut.1 : (ℤ → Bool) → ℤ → Bool) =
      compoundMarkerEndo (by decide : Fintype.card Bool = 2) infOrderMarkers :=
    funext coe_infOrderAut
  rw [FullShiftAut.pow_apply, hcoe, infOrderEndo_iterate_six_mul_soliton0 r,
    FullShiftAut.one_apply, shift_apply] at h4
  have hneg : -6 * (r : ℤ) + 4 < 0 := by omega
  have hleft : soliton0 (-6 * (r : ℤ) + 4) = true := by
    simp only [soliton0, pw6, ite_eq_left hneg]
    rw [show -6 * (r : ℤ) + 4 = 4 - 6 * (r : ℤ) by ring]
    exact periodicWord_V_four_sub_six_mul r
  have hright : soliton0 4 = false := by decide
  rw [hleft, hright] at h4; cases h4

/-- `infOrderAut` has infinite order (`orderOf infOrderAut = 0`). -/
theorem orderOf_infOrderAut : orderOf infOrderAut = 0 :=
  orderOf_eq_zero_iff'.mpr infOrderAut_pow_ne_one

end InfiniteOrder

end SymbolicDynamics.FullShift
