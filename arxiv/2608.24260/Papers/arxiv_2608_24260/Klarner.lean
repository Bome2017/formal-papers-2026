module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierluigi San Pietro, Stefano Crespi
   Reghizzi, Antonio Restivo, "Guillotine and Tiling Cofiniteness in Unary Picture Languages",
   arXiv:2608.24260, https://arxiv.org/abs/2608.24260, DOI:
   https://doi.org/10.4204/EPTCS.451.19. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2608_24260.FiniteCase
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellQuasiOrder

/-!
# Extension to Arbitrary Tile Sets via the Finite-Basis Theorem for Klarner Systems

This module formalizes Section 4 (`main.tex:866-1120`) of San Pietro, Crespi Reghizzi, and
Restivo, *Guillotine and Tiling Cofiniteness in Unary Picture Languages* (`arXiv:2608.24260`),
including a complete, self-contained proof under standard Lean axioms of the finite-basis
theorem for 2D Klarner systems (Theorem 2.7 of Reid, *Klarner Systems and Tiling Boxes with
Polyominoes*, JCTA 2005).

## Main results

* `IsKlarnerSystem.finite_klarnerPrimes` and `IsKlarnerSystem.guillotineClosure_klarnerPrimes`:
  the finite-basis theorem for 2D Klarner systems (Reid 2005, Theorem 2.7), proved via finite
  generation of additive submonoids of `ℕ` and Dickson's lemma (`WellQuasiOrderedLE (ℕ × ℕ)`).
* `finite_klarner_reduction`: Proposition 8 (`prop:finite-klarner-reduction`, `main.tex:914-928`).
* `klarnerPrimes_guillotineClosure_subset`: `Π(I^{⊖⦶+}) ⊆ I` (`main.tex:936-940`).
* `cofinite_arbitrary_characterization`: Theorem 9 (`thm:cofinite-arbitrary`, `main.tex:949-982`),
  the unified three-way characterization for arbitrary (possibly infinite) tile sets `I ⊆ ℕ+ × ℕ+`.
* `gcd_conditions_transpose_iff`: full height/width symmetry of the gcd criterion for arbitrary
  tile sets.
-/

public section

namespace Papers.arxiv_2608_24260

/-! ### Finite-basis theorem for 2D Klarner systems (Reid 2005, Theorem 2.7) -/

/-- Horizontal positive-integer scaling in a Klarner system. -/
theorem IsKlarnerSystem.mul_width {S : Set (ℕ+ × ℕ+)} (hS : IsKlarnerSystem S) (k : ℕ+)
    {h w : ℕ+} (hm : (h, w) ∈ S) : (h, k * w) ∈ S := by
  induction k using PNat.recOn with
  | one => simpa using hm
  | succ n ih =>
    rw [add_mul, one_mul]
    exact hS.horiz ih hm

/-- Vertical positive-integer scaling in a Klarner system. -/
theorem IsKlarnerSystem.mul_height {S : Set (ℕ+ × ℕ+)} (hS : IsKlarnerSystem S) (k : ℕ+)
    {h w : ℕ+} (hm : (h, w) ∈ S) : (k * h, w) ∈ S := by
  induction k using PNat.recOn with
  | one => simpa using hm
  | succ n ih =>
    rw [add_mul, one_mul]
    exact hS.vert ih hm

/-- Swapping heights and widths preserves the Klarner-system property. -/
theorem IsKlarnerSystem.swap {S : Set (ℕ+ × ℕ+)} (hS : IsKlarnerSystem S) :
    IsKlarnerSystem (Prod.swap '' S) where
  horiz := by
    rintro h w₁ w₂ ⟨⟨a₁, b₁⟩, h₁, heq₁⟩ ⟨⟨a₂, b₂⟩, h₂, heq₂⟩
    rcases Prod.mk.inj heq₁ with ⟨hb₁, ha₁⟩
    rcases Prod.mk.inj heq₂ with ⟨hb₂, ha₂⟩
    dsimp only at hb₁ ha₁ hb₂ ha₂
    subst ha₁ hb₁ ha₂
    rw [hb₂] at h₂
    exact ⟨(a₁ + a₂, b₁), hS.vert h₁ h₂, rfl⟩
  vert := by
    rintro h₁ h₂ w ⟨⟨a₁, b₁⟩, h₁', heq₁⟩ ⟨⟨a₂, b₂⟩, h₂', heq₂⟩
    rcases Prod.mk.inj heq₁ with ⟨hb₁, ha₁⟩
    rcases Prod.mk.inj heq₂ with ⟨hb₂, ha₂⟩
    dsimp only at hb₁ ha₁ hb₂ ha₂
    subst ha₁ hb₁ hb₂
    rw [ha₂] at h₂'
    exact ⟨(a₁, b₁ + b₂), hS.horiz h₁' h₂', rfl⟩

/-- The set of heights occurring in a Klarner system is closed under addition. -/
theorem IsKlarnerSystem.tileHeights_add_mem {S : Set (ℕ+ × ℕ+)} (hS : IsKlarnerSystem S)
    {h₁ h₂ : ℕ+} (hh₁ : h₁ ∈ tileHeights S) (hh₂ : h₂ ∈ tileHeights S) :
    h₁ + h₂ ∈ tileHeights S := by
  rcases mem_tileHeights.mp hh₁ with ⟨w₁, hw₁⟩
  rcases mem_tileHeights.mp hh₂ with ⟨w₂, hw₂⟩
  have h₁' : (h₁, w₁ * w₂) ∈ S := by
    rw [mul_comm]
    exact hS.mul_width w₂ hw₁
  have h₂' : (h₂, w₁ * w₂) ∈ S := hS.mul_width w₁ hw₂
  exact mem_tileHeights.mpr ⟨w₁ * w₂, hS.vert h₁' h₂'⟩

/-- Every Klarner system `S` admits a single common width `L : ℕ+` such that `(h, L) ∈ S` for
every occurring height `h ∈ tileHeights S`. -/
theorem IsKlarnerSystem.exists_common_width {S : Set (ℕ+ × ℕ+)} (hS : IsKlarnerSystem S) :
    ∃ L : ℕ+, ∀ h ∈ tileHeights S, (h, L) ∈ S := by
  classical
  let A : AddSubmonoid ℕ :=
    { carrier := {0} ∪ (fun h : ℕ+ ↦ (h : ℕ)) '' tileHeights S
      zero_mem' := Or.inl rfl
      add_mem' := by
        rintro a b (rfl | ⟨h₁, hh₁, rfl⟩) (rfl | ⟨h₂, hh₂, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨h₂, hh₂, (zero_add _).symm⟩
        · exact Or.inr ⟨h₁, hh₁, (add_zero _).symm⟩
        · exact Or.inr ⟨h₁ + h₂, hS.tileHeights_add_mem hh₁ hh₂, PNat.add_coe h₁ h₂⟩ }
  rcases IsNoetherian.noetherian A.toNatSubmodule with ⟨G₀, hG₀_span⟩
  have hG₀ : AddSubmonoid.closure (G₀ : Set ℕ) = A := by
    have hEq := congrArg Submodule.toAddSubmonoid hG₀_span
    simpa [Submodule.span_nat_eq_addSubmonoidClosure] using hEq
  let G : Finset ℕ := G₀.erase 0
  let wOf : ℕ → ℕ+ := fun n ↦
    if h : ∃ p : ℕ+ × ℕ+, p ∈ S ∧ (p.1 : ℕ) = n then (Classical.choose h).2 else 1
  let L : ℕ+ := ∏ n ∈ G, wOf n
  have hgen_mem : ∀ n ∈ G, ∃ h : ℕ+, (h : ℕ) = n ∧ (h, L) ∈ S := by
    intro n hn
    have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
    have hnG₀ : n ∈ G₀ := (Finset.mem_erase.mp hn).2
    have hnA : n ∈ A := hG₀ ▸ AddSubmonoid.subset_closure (Finset.mem_coe.mpr hnG₀)
    rcases hnA with rfl | ⟨h, hh, rfl⟩
    · exact (hn0 rfl).elim
    rcases mem_tileHeights.mp hh with ⟨w, hwS⟩
    have hex : ∃ p : ℕ+ × ℕ+, p ∈ S ∧ (p.1 : ℕ) = (h : ℕ) := ⟨(h, w), hwS, rfl⟩
    have hspec := Classical.choose_spec hex
    let p := Classical.choose hex
    have hp_h : p.1 = h := PNat.coe_inj.mp hspec.2
    have hp_mem : (h, wOf (h : ℕ)) ∈ S := by
      have hwEq : wOf (h : ℕ) = p.2 := dite_eq_left_of_eq_true (eq_true hex)
      rw [hwEq, ← hp_h]
      exact hspec.1
    have hdvd : wOf (h : ℕ) ∣ L := Finset.dvd_prod_of_mem wOf hn
    rcases hdvd with ⟨q, hq⟩
    refine ⟨h, rfl, ?_⟩
    rw [hq, mul_comm]
    exact hS.mul_width q hp_mem
  let B : AddSubmonoid ℕ :=
    { carrier := {0} ∪ (fun h : ℕ+ ↦ (h : ℕ)) '' { h : ℕ+ | (h, L) ∈ S }
      zero_mem' := Or.inl rfl
      add_mem' := by
        rintro a b (rfl | ⟨h₁, hh₁, rfl⟩) (rfl | ⟨h₂, hh₂, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨h₂, hh₂, (zero_add _).symm⟩
        · exact Or.inr ⟨h₁, hh₁, (add_zero _).symm⟩
        · exact Or.inr ⟨h₁ + h₂, hS.vert hh₁ hh₂, PNat.add_coe h₁ h₂⟩ }
  have hAB : A ≤ B := by
    rw [← hG₀, AddSubmonoid.closure_le]
    intro n hn
    by_cases hn0 : n = 0
    · exact Or.inl hn0
    · rcases hgen_mem n (Finset.mem_erase.mpr ⟨hn0, Finset.mem_coe.mp hn⟩) with ⟨h, rfl, hL⟩
      exact Or.inr ⟨h, hL, rfl⟩
  refine ⟨L, fun h hh ↦ ?_⟩
  have hhA : (h : ℕ) ∈ A := Or.inr ⟨h, hh, rfl⟩
  rcases hAB hhA with h0 | ⟨h', hh', heq⟩
  · exact (h.ne_zero h0).elim
  · exact (PNat.coe_inj.mp heq) ▸ hh'

/-- Every Klarner system `S` admits a single common height `M : ℕ+` such that `(M, w) ∈ S` for
every occurring width `w ∈ tileWidths S`. -/
theorem IsKlarnerSystem.exists_common_height {S : Set (ℕ+ × ℕ+)} (hS : IsKlarnerSystem S) :
    ∃ M : ℕ+, ∀ w ∈ tileWidths S, (M, w) ∈ S := by
  rcases hS.swap.exists_common_width with ⟨M, hM⟩
  refine ⟨M, fun w hw ↦ ?_⟩
  rcases mem_tileWidths.mp hw with ⟨h, hmem⟩
  have hw_swap : w ∈ tileHeights (Prod.swap '' S) :=
    mem_tileHeights.mpr ⟨h, ⟨(h, w), hmem, rfl⟩⟩
  rcases hM w hw_swap with ⟨⟨a, b⟩, hab, heq⟩
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  exact hab

/-- Finite-basis theorem for 2D Klarner systems (Reid 2005, Theorem 2.7, finiteness): the set
`Π(S)` of prime elements of any Klarner system `S ⊆ ℕ+ × ℕ+` is finite. -/
theorem IsKlarnerSystem.finite_klarnerPrimes {S : Set (ℕ+ × ℕ+)} (hS : IsKlarnerSystem S) :
    (klarnerPrimes S).Finite := by
  rcases hS.exists_common_width with ⟨L, hL⟩
  rcases hS.exists_common_height with ⟨M, hM⟩
  let cls : Fin (M : ℕ) × Fin (L : ℕ) → Set (ℕ+ × ℕ+) := fun rs ↦
    { p ∈ klarnerPrimes S | (p.1 : ℕ) % (M : ℕ) = rs.1.1 ∧ (p.2 : ℕ) % (L : ℕ) = rs.2.1 }
  have hcover : klarnerPrimes S ⊆ ⋃ rs : Fin (M : ℕ) × Fin (L : ℕ), cls rs := by
    intro p hp
    refine Set.mem_iUnion.mpr
      ⟨(⟨(p.1 : ℕ) % (M : ℕ), Nat.mod_lt _ M.pos⟩, ⟨(p.2 : ℕ) % (L : ℕ), Nat.mod_lt _ L.pos⟩),
       ⟨hp, rfl, rfl⟩⟩
  refine (Set.finite_iUnion fun rs ↦ ?_).subset hcover
  let f : ℕ+ × ℕ+ → ℕ × ℕ := fun p ↦ ((p.1 : ℕ), (p.2 : ℕ))
  have hf_inj : Function.Injective f := by
    rintro ⟨h₁, w₁⟩ ⟨h₂, w₂⟩ heq
    rcases Prod.mk.inj heq with ⟨hh, hw⟩
    exact Prod.ext (PNat.coe_inj.mp hh) (PNat.coe_inj.mp hw)
  have hanti : IsAntichain (· ≤ ·) (f '' cls rs) := by
    rintro _ ⟨⟨h₁, w₁⟩, ⟨hp₁, hmod₁_h, hmod₁_w⟩, rfl⟩
      _ ⟨⟨h₂, w₂⟩, ⟨hp₂, hmod₂_h, hmod₂_w⟩, rfl⟩ hne hle
    rcases hle with ⟨hle_h, hle_w⟩
    change (h₁ : ℕ) ≤ (h₂ : ℕ) at hle_h
    change (w₁ : ℕ) ≤ (w₂ : ℕ) at hle_w
    have hmod_h : (h₁ : ℕ) % (M : ℕ) = (h₂ : ℕ) % (M : ℕ) := hmod₁_h.trans hmod₂_h.symm
    have hmod_w : (w₁ : ℕ) % (L : ℕ) = (w₂ : ℕ) % (L : ℕ) := hmod₁_w.trans hmod₂_w.symm
    have hdiv_h : (h₁ : ℕ) / (M : ℕ) ≤ (h₂ : ℕ) / (M : ℕ) := Nat.div_le_div_right hle_h
    have hdiv_w : (w₁ : ℕ) / (L : ℕ) ≤ (w₂ : ℕ) / (L : ℕ) := Nat.div_le_div_right hle_w
    let a : ℕ := (h₂ : ℕ) / (M : ℕ) - (h₁ : ℕ) / (M : ℕ)
    let b : ℕ := (w₂ : ℕ) / (L : ℕ) - (w₁ : ℕ) / (L : ℕ)
    have hh_eq : (h₂ : ℕ) = (h₁ : ℕ) + a * (M : ℕ) := by
      have h1 := Nat.div_add_mod (h₁ : ℕ) (M : ℕ)
      have h2 := Nat.div_add_mod (h₂ : ℕ) (M : ℕ)
      have hsub : (h₂ : ℕ) / (M : ℕ) = (h₁ : ℕ) / (M : ℕ) + a := by omega
      rw [hsub, mul_add] at h2
      nlinarith
    have hw_eq : (w₂ : ℕ) = (w₁ : ℕ) + b * (L : ℕ) := by
      have h1 := Nat.div_add_mod (w₁ : ℕ) (L : ℕ)
      have h2 := Nat.div_add_mod (w₂ : ℕ) (L : ℕ)
      have hsub : (w₂ : ℕ) / (L : ℕ) = (w₁ : ℕ) / (L : ℕ) + b := by omega
      rw [hsub, mul_add] at h2
      nlinarith
    have hp₁_S : (h₁, w₁) ∈ S := klarnerPrimes_subset S hp₁
    rcases (mem_klarnerPrimes_iff hS).mp hp₂ with ⟨_, hnoH, hnoV⟩
    by_cases ha : a = 0
    · have hh_same : h₂ = h₁ := PNat.coe_inj.mp (by rw [hh_eq, ha, zero_mul, add_zero])
      have hb_pos : 0 < b := by
        by_contra hb0
        have hb : b = 0 := by omega
        have hw_same : w₂ = w₁ := PNat.coe_inj.mp (by rw [hw_eq, hb, zero_mul, add_zero])
        exact hne (by simp [f, hh_same, hw_same])
      let b' : ℕ+ := ⟨b, hb_pos⟩
      have h₁L : (h₁, L) ∈ S := hL h₁ (mem_tileHeights.mpr ⟨w₁, hp₁_S⟩)
      have h₁bL : (h₁, b' * L) ∈ S := hS.mul_width b' h₁L
      have hw_sum : w₁ + b' * L = w₂ := PNat.coe_inj.mp <| by
        rw [PNat.add_coe, PNat.mul_coe]
        exact hw_eq.symm
      rw [hh_same] at hnoH
      exact hnoH w₁ (b' * L) hw_sum hp₁_S h₁bL
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
      let a' : ℕ+ := ⟨a, ha_pos⟩
      have h₁w₂ : (h₁, w₂) ∈ S := by
        by_cases hb : b = 0
        · have hw_same : w₂ = w₁ := PNat.coe_inj.mp (by rw [hw_eq, hb, zero_mul, add_zero])
          exact hw_same ▸ hp₁_S
        · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
          let b' : ℕ+ := ⟨b, hb_pos⟩
          have h₁L : (h₁, L) ∈ S := hL h₁ (mem_tileHeights.mpr ⟨w₁, hp₁_S⟩)
          have h₁bL : (h₁, b' * L) ∈ S := hS.mul_width b' h₁L
          have hw_sum : w₁ + b' * L = w₂ := PNat.coe_inj.mp <| by
            rw [PNat.add_coe, PNat.mul_coe]
            exact hw_eq.symm
          exact hw_sum ▸ hS.horiz hp₁_S h₁bL
      have hMw₂ : (M, w₂) ∈ S := hM w₂ (mem_tileWidths.mpr ⟨h₁, h₁w₂⟩)
      have haMw₂ : (a' * M, w₂) ∈ S := hS.mul_height a' hMw₂
      have hh_sum : h₁ + a' * M = h₂ := PNat.coe_inj.mp <| by
        rw [PNat.add_coe, PNat.mul_coe]
        exact hh_eq.symm
      exact hnoV h₁ (a' * M) hh_sum h₁w₂ haMw₂
  exact (WellQuasiOrderedLE.finite_of_isAntichain hanti).of_finite_image hf_inj.injOn

/-- Finite-basis theorem for 2D Klarner systems (Reid 2005, Theorem 2.7, generation): every
Klarner system `S` is generated by its prime elements `Π(S)` under horizontal and vertical
composition. -/
theorem IsKlarnerSystem.guillotineClosure_klarnerPrimes {S : Set (ℕ+ × ℕ+)}
    (hS : IsKlarnerSystem S) : guillotineClosure (klarnerPrimes S) = S := by
  refine Set.Subset.antisymm
    (guillotineClosure_subset_of_isKlarnerSystem hS (klarnerPrimes_subset S)) ?_
  have hgen : ∀ n : ℕ, ∀ h w : ℕ+, (h : ℕ) + (w : ℕ) = n → (h, w) ∈ S →
      (h, w) ∈ guillotineClosure (klarnerPrimes S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro h w hsum hm
      by_cases hp : (h, w) ∈ klarnerPrimes S
      · exact subset_guillotineClosure _ hp
      · rw [mem_klarnerPrimes_iff hS] at hp
        by_cases hH : ∃ w₁ w₂ : ℕ+, w₁ + w₂ = w ∧ (h, w₁) ∈ S ∧ (h, w₂) ∈ S
        · rcases hH with ⟨w₁, w₂, hwsum, hw₁, hw₂⟩
          have hwval : (w₁ : ℕ) + (w₂ : ℕ) = (w : ℕ) := by
            simpa [PNat.add_coe] using congrArg (fun x : ℕ+ ↦ (x : ℕ)) hwsum
          have hm₁ : (h, w₁) ∈ guillotineClosure (klarnerPrimes S) :=
            ih ((h : ℕ) + (w₁ : ℕ)) (by linarith [w₂.pos]) h w₁ rfl hw₁
          have hm₂ : (h, w₂) ∈ guillotineClosure (klarnerPrimes S) :=
            ih ((h : ℕ) + (w₂ : ℕ)) (by linarith [w₁.pos]) h w₂ rfl hw₂
          exact hwsum ▸ guillotineClosure_horiz hm₁ hm₂
        · have hV : ∃ h₁ h₂ : ℕ+, h₁ + h₂ = h ∧ (h₁, w) ∈ S ∧ (h₂, w) ∈ S := by
            by_contra hnoV
            apply hp
            refine ⟨hm, ?_, ?_⟩
            · intro w₁ w₂ hwsum hw₁ hw₂
              exact hH ⟨w₁, w₂, hwsum, hw₁, hw₂⟩
            · intro h₁ h₂ hhsum hh₁ hh₂
              exact hnoV ⟨h₁, h₂, hhsum, hh₁, hh₂⟩
          rcases hV with ⟨h₁, h₂, hhsum, hh₁, hh₂⟩
          have hhval : (h₁ : ℕ) + (h₂ : ℕ) = (h : ℕ) := by
            simpa [PNat.add_coe] using congrArg (fun x : ℕ+ ↦ (x : ℕ)) hhsum
          have hm₁ : (h₁, w) ∈ guillotineClosure (klarnerPrimes S) :=
            ih ((h₁ : ℕ) + (w : ℕ)) (by linarith [h₂.pos]) h₁ w rfl hh₁
          have hm₂ : (h₂, w) ∈ guillotineClosure (klarnerPrimes S) :=
            ih ((h₂ : ℕ) + (w : ℕ)) (by linarith [h₁.pos]) h₂ w rfl hh₂
          exact hhsum ▸ guillotineClosure_vert hm₁ hm₂
  rintro ⟨h, w⟩ hm
  exact hgen ((h : ℕ) + (w : ℕ)) h w rfl hm

/-! ### Proposition 8 (`prop:finite-klarner-reduction`) and Remark -/

/-- Proposition 8 (`prop:finite-klarner-reduction`, `main.tex:914-928`, Finite Klarner reduction):
for any (possibly infinite) tile set `I ⊆ ℕ+ × ℕ+`, the prime bases `Π(I^{⊖⦶+})` and `Π(I^{++})`
are finite and generate `I^{⊖⦶+}` and `I^{++}` respectively by horizontal and vertical
composition. -/
theorem finite_klarner_reduction (I : Set (ℕ+ × ℕ+)) :
    (klarnerPrimes (guillotineClosure I)).Finite ∧
    (klarnerPrimes (tilingClosure I)).Finite ∧
    guillotineClosure I = guillotineClosure (klarnerPrimes (guillotineClosure I)) ∧
    tilingClosure I = guillotineClosure (klarnerPrimes (tilingClosure I)) :=
  ⟨(isKlarnerSystem_guillotineClosure I).finite_klarnerPrimes,
   (isKlarnerSystem_tilingClosure I).finite_klarnerPrimes,
   (isKlarnerSystem_guillotineClosure I).guillotineClosure_klarnerPrimes.symm,
   (isKlarnerSystem_tilingClosure I).guillotineClosure_klarnerPrimes.symm⟩

/-- Remark after Proposition 8 (`main.tex:936-940`): every prime element of the guillotine
closure `I^{⊖⦶+}` already belongs to `I`. -/
theorem klarnerPrimes_guillotineClosure_subset (I : Set (ℕ+ × ℕ+)) :
    klarnerPrimes (guillotineClosure I) ⊆ I := by
  rintro ⟨h, w⟩ hp
  rcases (mem_klarnerPrimes_iff (isKlarnerSystem_guillotineClosure I)).mp hp with
    ⟨hm, hnoH, hnoV⟩
  cases mem_guillotineClosure_iff.mp hm with
  | base hI => exact hI
  | horiz hm₁ hm₂ =>
    exact (hnoH _ _ rfl (mem_guillotineClosure_iff.mpr hm₁)
      (mem_guillotineClosure_iff.mpr hm₂)).elim
  | vert hm₁ hm₂ =>
    exact (hnoV _ _ rfl (mem_guillotineClosure_iff.mpr hm₁)
      (mem_guillotineClosure_iff.mpr hm₂)).elim

/-! ### Theorem 9 (`thm:cofinite-arbitrary`): arbitrary (possibly infinite) tile sets -/

/-- If `I ⊆ G^{⊖⦶+}` and `I` satisfies the arithmetic gcd conditions, then `G` also satisfies
the arithmetic gcd conditions (`main.tex:1045-1085`). -/
theorem gcd_conditions_of_subset_guillotineClosure {I G : Set (ℕ+ × ℕ+)}
    (hIG : I ⊆ guillotineClosure G)
    (hH : pnatSetGcd (tileHeights I) = 1)
    (hP : ∀ p ∈ tileWidthPrimes I, pnatSetGcd (tileHeightsAvoid I p) = 1) :
    pnatSetGcd (tileHeights G) = 1 ∧
      ∀ p ∈ tileWidthPrimes G, pnatSetGcd (tileHeightsAvoid G p) = 1 := by
  have hIne : I.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hHemp : tileHeights I = ∅ := by
      ext h
      simp [mem_tileHeights, hemp]
    rw [hHemp, pnatSetGcd_empty] at hH
    omega
  have hGne : G.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rcases hIne with ⟨p, hp⟩
    have hp' := hIG hp
    rw [hemp, guillotineClosure_empty] at hp'
    exact hp'
  have hHG_ne : (tileHeights G).Nonempty := by
    rcases hGne with ⟨⟨h, w⟩, hmem⟩
    exact ⟨h, mem_tileHeights.mpr ⟨w, hmem⟩⟩
  have hHG_gcd : pnatSetGcd (tileHeights G) = 1 := by
    set g := pnatSetGcd (tileHeights G)
    have hallG : ∀ h w : ℕ+, (h, w) ∈ G → g ∣ (h : ℕ) :=
      fun h w hmem ↦ pnatSetGcd_dvd_of_mem (mem_tileHeights.mpr ⟨w, hmem⟩)
    have hallI : ∀ h ∈ tileHeights I, g ∣ (h : ℕ) := by
      intro h hh
      rcases mem_tileHeights.mp hh with ⟨w, hwI⟩
      exact tiling_height_dvd_of_forall_dvd hallG
        (guillotineClosure_subset_tilingClosure G (hIG hwI))
    have hg1 : g ∣ 1 := hH ▸ dvd_pnatSetGcd_iff.mpr hallI
    exact Nat.dvd_one.mp hg1
  refine ⟨hHG_gcd, fun p hpG ↦ ?_⟩
  have hp_prime : Nat.Prime p := (mem_tileWidthPrimes.mp hpG).1
  by_cases hemp : tileHeightsAvoid G p = ∅
  · exfalso
    have hallI_w : ∀ h w : ℕ+, (h, w) ∈ I → p ∣ (w : ℕ) := fun h w hmem ↦
      tiling_width_dvd_of_tileHeightsAvoid_empty hemp
        (guillotineClosure_subset_tilingClosure G (hIG hmem))
    rcases hIne with ⟨⟨h₀, w₀⟩, hmem₀⟩
    have hpI : p ∈ tileWidthPrimes I :=
      mem_tileWidthPrimes.mpr ⟨hp_prime, h₀, w₀, hmem₀, hallI_w h₀ w₀ hmem₀⟩
    have hIp_emp : tileHeightsAvoid I p = ∅ := by
      ext h
      simp only [mem_tileHeightsAvoid, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
        not_not]
      exact fun w hmem ↦ hallI_w h w hmem
    have hgcd := hP p hpI
    rw [hIp_emp, pnatSetGcd_empty] at hgcd
    omega
  · set g := pnatSetGcd (tileHeightsAvoid G p)
    have hbase : ∀ h w : ℕ+, (h, w) ∈ G → p ∣ (w : ℕ) ∨ g ∣ (h : ℕ) := by
      intro h w hmem
      by_cases hpw : p ∣ (w : ℕ)
      · exact Or.inl hpw
      · exact Or.inr (pnatSetGcd_dvd_of_mem (mem_tileHeightsAvoid.mpr ⟨w, hmem, hpw⟩))
    have hobsI : ∀ h w : ℕ+, (h, w) ∈ I → p ∣ (w : ℕ) ∨ g ∣ (h : ℕ) :=
      fun h w hmem ↦ guillotine_divisibility_obstruction hbase (hIG hmem)
    by_cases hpI : p ∈ tileWidthPrimes I
    · have hdvdI : ∀ h ∈ tileHeightsAvoid I p, g ∣ (h : ℕ) := by
        intro h hh
        rcases mem_tileHeightsAvoid.mp hh with ⟨w, hmem, hnpw⟩
        exact (hobsI h w hmem).resolve_left hnpw
      exact Nat.dvd_one.mp (hP p hpI ▸ dvd_pnatSetGcd_iff.mpr hdvdI)
    · have hdvdI : ∀ h ∈ tileHeights I, g ∣ (h : ℕ) := by
        intro h hh
        rcases mem_tileHeights.mp hh with ⟨w, hmem⟩
        have hnpw : ¬ p ∣ (w : ℕ) := fun hdvd ↦
          hpI (mem_tileWidthPrimes.mpr ⟨hp_prime, h, w, hmem, hdvd⟩)
        exact (hobsI h w hmem).resolve_left hnpw
      exact Nat.dvd_one.mp (hH ▸ dvd_pnatSetGcd_iff.mpr hdvdI)

/-- Theorem 9 (`thm:cofinite-arbitrary`, `main.tex:949-982`, Cofiniteness for arbitrary tile
sets): for an arbitrary (possibly infinite) tile set `I ⊆ ℕ+ × ℕ+`, the following are
equivalent:
1. `I^{⊖⦶+}` is asymptotically cofinite;
2. `I^{++}` is asymptotically cofinite;
3. `gcd(H) = 1` and `gcd(H_p) = 1` for every `p ∈ P`.
(Stated without requiring `I.Nonempty`, since all three conditions are false when `I = ∅`.) -/
theorem cofinite_arbitrary_characterization (I : Set (ℕ+ × ℕ+)) :
    List.TFAE
      [ IsAsymptoticallyCofinite (guillotineClosure I),
        IsAsymptoticallyCofinite (tilingClosure I),
        pnatSetGcd (tileHeights I) = 1 ∧
          ∀ p ∈ tileWidthPrimes I, pnatSetGcd (tileHeightsAvoid I p) = 1 ] := by
  tfae_have 1 → 2 := fun h ↦ h.mono (guillotineClosure_subset_tilingClosure I)
  tfae_have 2 → 3 := gcd_conditions_of_tilingClosure_asymptoticallyCofinite
  tfae_have 3 → 1 := by
    rintro ⟨hH, hP⟩
    rcases finite_klarner_reduction I with ⟨hfinC, _, hEqC, _⟩
    let G_C := klarnerPrimes (guillotineClosure I)
    have hIG : I ⊆ guillotineClosure G_C := by
      rw [← hEqC]
      exact subset_guillotineClosure I
    rcases gcd_conditions_of_subset_guillotineClosure hIG hH hP with ⟨hHG, hPG⟩
    rw [hEqC]
    exact guillotineClosure_asymptoticallyCofinite_of_gcd hfinC hHG hPG
  tfae_finish

/-- Full arbitrary-set symmetry of the gcd characterization under exchanging height and width. -/
theorem gcd_conditions_transpose_iff (I : Set (ℕ+ × ℕ+)) :
    (pnatSetGcd (tileHeights I) = 1 ∧
        ∀ p ∈ tileWidthPrimes I, pnatSetGcd (tileHeightsAvoid I p) = 1) ↔
      (pnatSetGcd (tileHeights (Prod.swap '' I)) = 1 ∧
        ∀ p ∈ tileWidthPrimes (Prod.swap '' I),
          pnatSetGcd (tileHeightsAvoid (Prod.swap '' I) p) = 1) := by
  have h₁ : IsAsymptoticallyCofinite (tilingClosure I) ↔
      (pnatSetGcd (tileHeights I) = 1 ∧
        ∀ p ∈ tileWidthPrimes I, pnatSetGcd (tileHeightsAvoid I p) = 1) :=
    (cofinite_arbitrary_characterization I).out 2 3
  have h₂ : IsAsymptoticallyCofinite (tilingClosure (Prod.swap '' I)) ↔
      (pnatSetGcd (tileHeights (Prod.swap '' I)) = 1 ∧
        ∀ p ∈ tileWidthPrimes (Prod.swap '' I),
          pnatSetGcd (tileHeightsAvoid (Prod.swap '' I) p) = 1) :=
    (cofinite_arbitrary_characterization (Prod.swap '' I)).out 2 3
  rw [← h₁, ← h₂, isAsymptoticallyCofinite_iff, isAsymptoticallyCofinite_iff]
  constructor
  · rintro ⟨h₀, w₀, hrect⟩
    refine ⟨w₀, h₀, fun h w hh hw ↦ ?_⟩
    exact mem_tilingClosure_swap_iff.mpr (hrect w h hw hh)
  · rintro ⟨h₀, w₀, hrect⟩
    refine ⟨w₀, h₀, fun h w hh hw ↦ ?_⟩
    exact mem_tilingClosure_swap_iff.mp (hrect w h hw hh)

end Papers.arxiv_2608_24260
