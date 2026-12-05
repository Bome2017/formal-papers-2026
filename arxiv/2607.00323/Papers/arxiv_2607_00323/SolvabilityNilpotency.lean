module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Solvability and
   nilpotency of transposed Novikov-Poisson algebras", arXiv:2607.00323,
   https://arxiv.org/abs/2607.00323. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_00323/README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2607_00323.DialgebraCharacterization
public import Papers.arxiv_2607_00323.TransposedNovikovPoisson

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.NormNum

/-!
# Solvability and Nilpotency of Transposed Novikov–Poisson Algebras (Section 3)

Formalization of Section 3 of *Solvability and nilpotency of transposed Novikov-Poisson algebras*
(`arXiv:2607.00323`, `Jin-Hong-3-7-1-Final.tex`), proved under
standard Lean axioms:

1. **Right nilpotency, nilpotency of `P²`, and solvability**:
   - Inclusion `(P²)^m ≤ P_L^{m+1}` (`lowerPower_square_le_rightPower`), right-nilpotency implies
     nilpotency of `P²` (`Dialgebra.IsRightNilpotent.isNilpotent_square`), and right-nilpotency
     implies solvability (`Dialgebra.IsRightNilpotent.isSolvable`).
   - Bound `(P^{(m)})_L^{3^n} ≤ P^{(m+n)}` (`rightPower_three_pow_derivedSeries_le`) and the
     three-way equivalence (`rightNilpotent_nilpotentSquare_solvable_tfae`).
2. **Concrete 3-dimensional complex witness (`Example34`)**:
   - Explicit transposed Novikov–Poisson algebra over `ℂ` of dimension `3`, with computed derived,
     lower central, and right-power series, together with `(P^2)^1 ≠ ⊥` and `(P^2)^2 = ⊥`.
3. **Annihilators, Engel-type characterizations, and nilpotent radicals**:
   - Minimal ideal containment in `annihilator` and `leftAnnihilator`
     (`isMinimalIdeal_le_annihilator` and `isMinimalIdeal_le_leftAnnihilator`).
   - Finite-dimensional nilpotency (`isNilpotent_iff_assocPart_and_novikovPart`), right-nilpotency
     (`isRightNilpotent_iff_assocPart_and_novikovPart`), and solvability
     (`isSolvable_iff_assocPart_and_novikovPart`) via `AssocPart` and `NovikovPart`.
   - Existence of the greatest nilpotent ideal (`exists_greatest_nilpotent_ideal`), the radicals
     `nilpotentRadical`, `assocNilpotentRadical`, and `novikovNilpotentRadical`, and the equality
     `nilpotentRadical K P = novikovNilpotentRadical K P` in the solvable case.

## Main declarations

- `Papers.arxiv_2607_00323.TransposedNovikovPoisson.lowerPower_square_le_rightPower`,
  `Papers.arxiv_2607_00323.Dialgebra.IsRightNilpotent.isNilpotent_square`,
  `Papers.arxiv_2607_00323.Dialgebra.IsRightNilpotent.isSolvable`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.rightPower_three_pow_derivedSeries_le`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.rightNilpotent_nilpotentSquare_solvable_tfae`
- `Papers.arxiv_2607_00323.TransposedNovikovPoisson.Example34`
- `Papers.arxiv_2607_00323.TransposedNovikovPoisson.annihilator`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.isMinimalIdeal_le_annihilator`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.isNilpotent_iff_assocPart_and_novikovPart`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.exists_greatest_nilpotent_ideal`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.nilpotentRadical`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.assocNilpotentRadical`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.novikovNilpotentRadical`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.nilpotentRadical_isIdeal`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.nilpotentRadical_isNilpotent`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.le_nilpotentRadical`
- `Papers.arxiv_2607_00323.TransposedNovikovPoisson.leftAnnihilator`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.isMinimalIdeal_le_leftAnnihilator`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.`
  `isRightNilpotent_iff_assocPart_and_novikovPart`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.novikovPart_nilpotent_solvable_tfae`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.isSolvable_iff_assocPart_and_novikovPart`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.nilpotentRadical_eq_novikovNilpotentRadical`

## Source correspondence

- `Jin-Hong-3-7-1-Final.tex` (compiled body, Section 3, 3.1–3.13):
  - Lemma 3.1: `lowerPower_square_le_rightPower`,
    `Dialgebra.IsRightNilpotent.isNilpotent_square`, `Dialgebra.IsRightNilpotent.isSolvable`.
  - Lemma 3.2: `rightPower_three_pow_derivedSeries_le`.
  - Theorem 3.3: `rightNilpotent_nilpotentSquare_solvable_tfae`.
  - Example 3.4: `Example34` and its computed series lemmas.
  - Lemma 3.5: `annihilator`, `isMinimalIdeal_le_annihilator`.
  - Theorem 3.6: `isNilpotent_iff_assocPart_and_novikovPart`.
  - Corollary 3.7 & Definition 3.8: `exists_greatest_nilpotent_ideal`, `nilpotentRadical`,
    `assocNilpotentRadical`, `novikovNilpotentRadical`, `nilpotentRadical_isIdeal`,
    `nilpotentRadical_isNilpotent`, `le_nilpotentRadical`.
  - Lemma 3.9: `leftAnnihilator`,
    `isMinimalIdeal_le_leftAnnihilator`.
  - Theorem 3.10: `isRightNilpotent_iff_assocPart_and_novikovPart`.
  - Lemma 3.11: `novikovPart_nilpotent_solvable_tfae`.
  - Theorem 3.12: `isSolvable_iff_assocPart_and_novikovPart`.
  - Corollary 3.13: `nilpotentRadical_eq_novikovNilpotentRadical`.

## Formalization Notes

- **Example 3.4** (`Jin-Hong-3-7-1-Final.tex`, line 526): the source states `$(P^2)^1 = 0$`, which
  is an index typo for `$(P^2)^2 = 0$` since `(P^2)^1 = P^2 = ℂ e₁ ≠ 0`. Formalized with
  `(P^2)^2 = ⊥` and an explicit non-vanishing witness `example34_lowerPower_square_one_ne_bot` for
  `(P^2)^1 ≠ ⊥`.
- **Theorem 3.10** (`Jin-Hong-3-7-1-Final.tex`, line 591): the proof cites
  `Lemma~\ref{minimalideal-Annlem1}` (Lemma 3.5) instead of `Lemma~\ref{minimalideal-Annlem2}`
  (Lemma 3.9). The theorem statement holds as written using Lemma 3.9.
-/

@[expose] public section

namespace Papers.arxiv_2607_00323

open scoped Dialgebra

/-! ### 1. Right nilpotency, nilpotency of `P²`, and solvability -/

namespace TransposedNovikovPoisson

section RightNilpotentAndSolvable
variable (R P : Type*) [CommRing R] [Invertible (2 : R)] [AddCommGroup P] [Module R P]
  [Dialgebra R P] [TransposedNovikovPoisson R P]

/-- For every `m ≥ 1`, the `m`-th lower power of `P²` is contained in `P_L^{m+1}`. -/
theorem lowerPower_square_le_rightPower {m : ℕ} (hm : 1 ≤ m) :
    Dialgebra.lowerPower R P (Dialgebra.mulSubmodule R ⊤ ⊤) m ≤
      Dialgebra.rightPower R P ⊤ (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  induction k with
  | zero =>
    rw [Dialgebra.lowerPower_one, Dialgebra.rightPower_succ R P ⊤ le_rfl,
      Dialgebra.rightPower_one]
  | succ k ih =>
    rw [lowerPower_succ_eq (R := R) (P := P) (A := Dialgebra.mulSubmodule R ⊤ ⊤) (by omega),
      Dialgebra.rightPower_succ R P ⊤ (by omega)]
    have hRideal : Dialgebra.IsIdeal R (Dialgebra.rightPower R P ⊤ (k + 1 + 1)) :=
      isIdeal_rightPower (k + 1 + 1)
    have hdot : Dialgebra.dotSubmodule R (Dialgebra.mulSubmodule R ⊤ ⊤)
        (Dialgebra.lowerPower R P (Dialgebra.mulSubmodule R ⊤ ⊤) (k + 1)) ≤
        Dialgebra.mulSubmodule R (Dialgebra.rightPower R P ⊤ (k + 1 + 1)) ⊤ := by
      refine le_trans (Dialgebra.dotSubmodule_mono le_top ih) ?_
      rw [Dialgebra.dotSubmodule_le_iff]
      intro a _ b hb
      rw [dot_comm (R := R)]
      exact Dialgebra.dotMul_mem_mulSubmodule hb Submodule.mem_top
    have hcircR : Dialgebra.circSubmodule R
        (Dialgebra.lowerPower R P (Dialgebra.mulSubmodule R ⊤ ⊤) (k + 1))
        (Dialgebra.mulSubmodule R ⊤ ⊤) ≤
        Dialgebra.mulSubmodule R (Dialgebra.rightPower R P ⊤ (k + 1 + 1)) ⊤ := by
      refine le_trans (Dialgebra.circSubmodule_mono ih le_top) ?_
      rw [Dialgebra.circSubmodule_le_iff]
      intro b hb a _
      exact Dialgebra.circMul_mem_mulSubmodule hb Submodule.mem_top
    have hcircL : Dialgebra.circSubmodule R (Dialgebra.mulSubmodule R ⊤ ⊤)
        (Dialgebra.lowerPower R P (Dialgebra.mulSubmodule R ⊤ ⊤) (k + 1)) ≤
        Dialgebra.mulSubmodule R (Dialgebra.rightPower R P ⊤ (k + 1 + 1)) ⊤ := by
      refine le_trans (Dialgebra.circSubmodule_mono le_rfl ih) ?_
      rw [Dialgebra.circSubmodule_le_iff, Dialgebra.mulSubmodule_eq_dotSubmodule_sup_circSubmodule]
      intro u hu z hz
      have hsup : Dialgebra.dotSubmodule R ⊤ ⊤ ⊔ Dialgebra.circSubmodule R ⊤ ⊤ ≤
          (Dialgebra.mulSubmodule R (Dialgebra.rightPower R P ⊤ (k + 1 + 1)) ⊤).comap
            (Dialgebra.circRight R z) := by
        refine sup_le ?_ ?_
        · rw [Dialgebra.dotSubmodule_le_iff]; intro a _ b _
          simp only [Submodule.mem_comap, Dialgebra.circRight_apply]
          rw [dot_circ_comm (R := R)]
          exact Dialgebra.circMul_mem_mulSubmodule (hRideal z hz a).2.1 Submodule.mem_top
        · rw [Dialgebra.circSubmodule_le_iff]; intro a _ b _
          simp only [Submodule.mem_comap, Dialgebra.circRight_apply]
          rw [circ_right_comm (R := R)]
          exact Dialgebra.circMul_mem_mulSubmodule (hRideal z hz a).2.2.2 Submodule.mem_top
      exact hsup hu
    exact sup_le (sup_le hdot hcircL) hcircR

end RightNilpotentAndSolvable

end TransposedNovikovPoisson

namespace Dialgebra

section RightNilpotentCorollaries
variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P] [Dialgebra R P]

/-- If `P²` is nilpotent, then `P` is solvable. -/
theorem IsNilpotent.isSolvable_of_square (h : IsNilpotent R P (mulSubmodule R ⊤ ⊤)) :
    IsSolvable R P ⊤ := by
  rcases h with ⟨k, hk, hbot⟩
  have hsub : IsSubalgebra R (mulSubmodule R ⊤ ⊤) :=
    (isSubalgebra_iff R (mulSubmodule R ⊤ ⊤)).mpr
      (mulSubmodule_mono (le_top : mulSubmodule R (⊤ : Submodule R P) ⊤ ≤ ⊤) le_top)
  rcases (IsNilpotent.isSolvable R P hsub ⟨k, hk, hbot⟩) with ⟨m, hm⟩
  refine ⟨m + 1, ?_⟩
  have hshift : ∀ n : ℕ, derivedSeries R P ⊤ (n + 1) =
      derivedSeries R P (mulSubmodule R ⊤ ⊤) n := fun n ↦ by
    induction n with
    | zero => rw [derivedSeries_succ, derivedSeries_zero, derivedSeries_zero]
    | succ n ih =>
      rw [derivedSeries_succ R P (mulSubmodule R ⊤ ⊤) n, ← ih, derivedSeries_succ R P ⊤ n]
      rfl
  rw [hshift m, hm]

/-- Every right-nilpotent transposed Novikov–Poisson algebra has nilpotent square `P²`. -/
theorem IsRightNilpotent.isNilpotent_square [TransposedNovikovPoisson R P] [Invertible (2 : R)]
    (h : IsRightNilpotent R P ⊤) :
    IsNilpotent R P (mulSubmodule R ⊤ ⊤) := by
  rcases h with ⟨m, hm, hbot⟩
  refine ⟨m, hm, le_bot_iff.mp ?_⟩
  have hanti : rightPower R P ⊤ (m + 1) ≤ rightPower R P ⊤ m :=
    rightPower_antitone R P (isIdeal_top_isSubalgebra R) hm (Nat.le_succ m)
  exact le_trans (TransposedNovikovPoisson.lowerPower_square_le_rightPower R P hm)
    (hbot ▸ hanti)

/-- Every right-nilpotent transposed Novikov–Poisson algebra is solvable. -/
theorem IsRightNilpotent.isSolvable [TransposedNovikovPoisson R P] [Invertible (2 : R)]
    (h : IsRightNilpotent R P ⊤) :
    IsSolvable R P ⊤ :=
  h.isNilpotent_square.isSolvable_of_square

end RightNilpotentCorollaries

end Dialgebra

namespace TransposedNovikovPoisson

section DerivedAndTFAE
variable (R P : Type*) [CommRing R] [Invertible (2 : R)] [AddCommGroup P] [Module R P]
  [Dialgebra R P] [TransposedNovikovPoisson R P]

private theorem rightPower_four_derivedSeries_le (m : ℕ) :
    Dialgebra.rightPower R P (Dialgebra.derivedSeries R P ⊤ m) 4 ≤
      Dialgebra.mulSubmodule R (Dialgebra.derivedSeries R P ⊤ m)
        (Dialgebra.derivedSeries R P ⊤ (m + 1)) := by
  let A := Dialgebra.derivedSeries R P ⊤ m
  let A₁ := Dialgebra.derivedSeries R P ⊤ (m + 1)
  let T := Dialgebra.mulSubmodule R A A₁
  have hA₁ideal : Dialgebra.IsIdeal R A₁ := isIdeal_derivedSeries (m + 1)
  have hA₁le : A₁ ≤ A :=
    Dialgebra.derivedSeries_antitone R P (Dialgebra.isIdeal_top_isSubalgebra R) (Nat.le_succ m)
  have hgen : ∀ u ∈ A₁, ∀ c ∈ A, ∀ d ∈ A,
      (u ⋆[R] c) ⋆[R] d ∈ T ∧ (u ⋆[R] c) ⋄[R] d ∈ T ∧
      (u ⋄[R] c) ⋆[R] d ∈ T ∧ (u ⋄[R] c) ⋄[R] d ∈ T := by
    intro u hu c hc d hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [dot_assoc (R := R)]
      exact Dialgebra.dotMul_mem_mulSubmodule (hA₁le hu) (Dialgebra.dotMul_mem_mulSubmodule hc hd)
    · rw [dot_comm (R := R) u c, dot_circ_comm (R := R)]
      exact Dialgebra.circMul_mem_mulSubmodule
        (hA₁le (Dialgebra.dotMul_mem_mulSubmodule hc hd)) hu
    · rw [circ_dot_comm (R := R), dot_comm (R := R)]
      exact Dialgebra.dotMul_mem_mulSubmodule hc (hA₁ideal u hu d).2.2.1
    · have hls := circ_left_symm (R := R) u c d
      have heq : (u ⋄[R] c) ⋄[R] d =
          u ⋄[R] (c ⋄[R] d) + (c ⋄[R] d) ⋄[R] u - c ⋄[R] (u ⋄[R] d) := by
        calc (u ⋄[R] c) ⋄[R] d
            = u ⋄[R] (c ⋄[R] d) + ((u ⋄[R] c) ⋄[R] d - u ⋄[R] (c ⋄[R] d)) := by abel
          _ = u ⋄[R] (c ⋄[R] d) + ((c ⋄[R] u) ⋄[R] d - c ⋄[R] (u ⋄[R] d)) := by rw [hls]
          _ = u ⋄[R] (c ⋄[R] d) + (c ⋄[R] d) ⋄[R] u - c ⋄[R] (u ⋄[R] d) := by
                rw [circ_right_comm (R := R) c u d]; abel
      rw [heq]
      exact T.sub_mem
        (T.add_mem
          (Dialgebra.circMul_mem_mulSubmodule (hA₁le hu)
            (Dialgebra.circMul_mem_mulSubmodule hc hd))
          (Dialgebra.circMul_mem_mulSubmodule
            (hA₁le (Dialgebra.circMul_mem_mulSubmodule hc hd)) hu))
        (Dialgebra.circMul_mem_mulSubmodule hc (hA₁ideal u hu d).2.2.1)
  have h3 : Dialgebra.rightPower R P A 3 = Dialgebra.mulSubmodule R A₁ A := by
    rw [Dialgebra.rightPower_succ R P A (by omega), Dialgebra.rightPower_succ R P A le_rfl,
      Dialgebra.rightPower_one]
    rfl
  rw [Dialgebra.rightPower_succ R P A (by omega), h3, Dialgebra.mulSubmodule_le_iff]
  intro w hw d hd
  have hw' : w ∈ Dialgebra.dotSubmodule R A₁ A ⊔ Dialgebra.circSubmodule R A₁ A := by
    rwa [← Dialgebra.mulSubmodule_eq_dotSubmodule_sup_circSubmodule]
  rcases Submodule.mem_sup.mp hw' with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  rw [Dialgebra.add_dotMul, Dialgebra.add_circMul]
  have hleft : Dialgebra.dotSubmodule R A₁ A ≤
      T.comap (Dialgebra.dotRight R d) ⊓ T.comap (Dialgebra.circRight R d) := by
    refine le_inf ?_ ?_ <;> rw [Dialgebra.dotSubmodule_le_iff] <;> intro u hu c hc
    · exact (hgen u hu c hc d hd).1
    · exact (hgen u hu c hc d hd).2.1
  have hright : Dialgebra.circSubmodule R A₁ A ≤
      T.comap (Dialgebra.dotRight R d) ⊓ T.comap (Dialgebra.circRight R d) := by
    refine le_inf ?_ ?_ <;> rw [Dialgebra.circSubmodule_le_iff] <;> intro u hu c hc
    · exact (hgen u hu c hc d hd).2.2.1
    · exact (hgen u hu c hc d hd).2.2.2
  exact ⟨T.add_mem (hleft hw₁).1 (hright hw₂).1, T.add_mem (hleft hw₁).2 (hright hw₂).2⟩

private theorem rightPower_derivedSeries_le (m : ℕ) {q : ℕ} (hq : 4 ≤ q) :
    Dialgebra.rightPower R P (Dialgebra.derivedSeries R P ⊤ m) q ≤
      Dialgebra.mulSubmodule R
        (Dialgebra.rightPower R P (Dialgebra.derivedSeries R P ⊤ m) (q - 3))
        (Dialgebra.derivedSeries R P ⊤ (m + 1)) := by
  let A := Dialgebra.derivedSeries R P ⊤ m
  let A₁ := Dialgebra.derivedSeries R P ⊤ (m + 1)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq; clear hq
  induction k with
  | zero => simpa using rightPower_four_derivedSeries_le R P m
  | succ k ih =>
    let T := Dialgebra.mulSubmodule R (Dialgebra.rightPower R P A (k + 1 + 4 - 3)) A₁
    rw [show k + 1 + 4 = (k + 4) + 1 by omega, Dialgebra.rightPower_succ R P A (by omega)]
    refine le_trans (Dialgebra.mulSubmodule_mono ih le_rfl) ?_
    rw [Dialgebra.mulSubmodule_le_iff]
    intro u hu c hc
    have hu' : u ∈ Dialgebra.dotSubmodule R (Dialgebra.rightPower R P A (k + 4 - 3)) A₁ ⊔
        Dialgebra.circSubmodule R (Dialgebra.rightPower R P A (k + 4 - 3)) A₁ := by
      rwa [← Dialgebra.mulSubmodule_eq_dotSubmodule_sup_circSubmodule]
    have hstep : ∀ x ∈ Dialgebra.rightPower R P A (k + 4 - 3), ∀ y ∈ A₁,
        (x ⋆[R] y) ⋆[R] c ∈ T ∧ (x ⋆[R] y) ⋄[R] c ∈ T ∧
        (x ⋄[R] y) ⋆[R] c ∈ T ∧ (x ⋄[R] y) ⋄[R] c ∈ T := by
      intro x hx y hy
      have hdot : x ⋆[R] c ∈ Dialgebra.rightPower R P A (k + 1 + 4 - 3) := by
        rw [show k + 1 + 4 - 3 = (k + 4 - 3) + 1 by omega,
          Dialgebra.rightPower_succ R P A (by omega)]
        exact Dialgebra.dotMul_mem_mulSubmodule hx hc
      have hcirc : x ⋄[R] c ∈ Dialgebra.rightPower R P A (k + 1 + 4 - 3) := by
        rw [show k + 1 + 4 - 3 = (k + 4 - 3) + 1 by omega,
          Dialgebra.rightPower_succ R P A (by omega)]
        exact Dialgebra.circMul_mem_mulSubmodule hx hc
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [dot_right_comm (R := R)]; exact Dialgebra.dotMul_mem_mulSubmodule hdot hy
      · rw [dot_circ_comm (R := R)]; exact Dialgebra.circMul_mem_mulSubmodule hdot hy
      · rw [circ_dot_comm (R := R)]; exact Dialgebra.dotMul_mem_mulSubmodule hcirc hy
      · rw [circ_right_comm (R := R)]; exact Dialgebra.circMul_mem_mulSubmodule hcirc hy
    rcases Submodule.mem_sup.mp hu' with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rw [Dialgebra.add_dotMul, Dialgebra.add_circMul]
    have h1 : Dialgebra.dotSubmodule R (Dialgebra.rightPower R P A (k + 4 - 3)) A₁ ≤
        T.comap (Dialgebra.dotRight R c) ⊓ T.comap (Dialgebra.circRight R c) := by
      refine le_inf ?_ ?_ <;> rw [Dialgebra.dotSubmodule_le_iff] <;> intro x hx y hy
      · exact (hstep x hx y hy).1
      · exact (hstep x hx y hy).2.1
    have h2 : Dialgebra.circSubmodule R (Dialgebra.rightPower R P A (k + 4 - 3)) A₁ ≤
        T.comap (Dialgebra.dotRight R c) ⊓ T.comap (Dialgebra.circRight R c) := by
      refine le_inf ?_ ?_ <;> rw [Dialgebra.circSubmodule_le_iff] <;> intro x hx y hy
      · exact (hstep x hx y hy).2.2.1
      · exact (hstep x hx y hy).2.2.2
    exact ⟨T.add_mem (h1 hu₁).1 (h2 hu₂).1, T.add_mem (h1 hu₁).2 (h2 hu₂).2⟩

private theorem rightPower_three_mul_derivedSeries_le (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Dialgebra.rightPower R P (Dialgebra.derivedSeries R P ⊤ m) (3 * n) ≤
      Dialgebra.rightPower R P (Dialgebra.derivedSeries R P ⊤ (m + 1)) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  induction k with
  | zero =>
    rw [Nat.mul_one, Dialgebra.rightPower_one]
    have hA₁ideal : Dialgebra.IsIdeal R (Dialgebra.derivedSeries R P ⊤ (m + 1)) :=
      isIdeal_derivedSeries (m + 1)
    have h2 : Dialgebra.rightPower R P (Dialgebra.derivedSeries R P ⊤ m) 2 =
        Dialgebra.derivedSeries R P ⊤ (m + 1) := by
      rw [Dialgebra.rightPower_succ R P _ le_rfl, Dialgebra.rightPower_one,
        Dialgebra.derivedSeries_succ]
    rw [Dialgebra.rightPower_succ R P _ (by omega), h2, Dialgebra.mulSubmodule_le_iff]
    intro x hx y _
    exact ⟨(hA₁ideal x hx y).1, (hA₁ideal x hx y).2.2.1⟩
  | succ k ih =>
    rw [show 3 * (k + 1 + 1) = 3 * (k + 1) + 3 by omega,
      Dialgebra.rightPower_succ R P (Dialgebra.derivedSeries R P ⊤ (m + 1)) (by omega)]
    refine le_trans (rightPower_derivedSeries_le R P m (by omega)) ?_
    rw [show 3 * (k + 1) + 3 - 3 = 3 * (k + 1) by omega]
    exact Dialgebra.mulSubmodule_mono ih le_rfl

/-- Right powers of derived series terms satisfy `(P^{(m)})_L^{3^n} ≤ P^{(m + n)}`. -/
theorem rightPower_three_pow_derivedSeries_le (m n : ℕ) :
    Dialgebra.rightPower R P (Dialgebra.derivedSeries R P ⊤ m) (3 ^ n) ≤
      Dialgebra.derivedSeries R P ⊤ (m + n) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm, show m + (n + 1) = (m + 1) + n by omega]
    exact le_trans
      (rightPower_three_mul_derivedSeries_le R P m (Nat.one_le_pow _ _ (by omega)))
      (ih (m + 1))

/-- Equivalence of right nilpotency, nilpotency of `P²`, and solvability for a transposed
Novikov–Poisson algebra over a commutative ring with invertible `2`. -/
theorem rightNilpotent_nilpotentSquare_solvable_tfae :
    List.TFAE
      [Dialgebra.IsRightNilpotent R P ⊤,
       Dialgebra.IsNilpotent R P (Dialgebra.mulSubmodule R ⊤ ⊤),
       Dialgebra.IsSolvable R P ⊤] := by
  tfae_have 1 → 2 := fun h ↦ h.isNilpotent_square
  tfae_have 2 → 3 := fun h ↦ h.isSolvable_of_square
  tfae_have 3 → 1 := fun ⟨n, hn⟩ ↦ ⟨3 ^ n, Nat.one_le_pow _ _ (by omega), by
    have h0 := rightPower_three_pow_derivedSeries_le R P 0 n
    rw [Dialgebra.derivedSeries_zero, zero_add, hn] at h0
    exact le_bot_iff.mp h0⟩
  tfae_finish

end DerivedAndTFAE

/-! ### 2. Concrete 3-dimensional complex witness -/

section Example34

/-- Underlying 3-dimensional `ℂ`-vector space for the concrete solvable, right-nilpotent
transposed Novikov–Poisson algebra. -/
abbrev Example34 : Type := ℂ × ℂ × ℂ

namespace Example34

/-- First basis vector `e₁ = (1, 0, 0)`. -/
def e₁ : Example34 := (1, 0, 0)
/-- Second basis vector `e₂ = (0, 1, 0)`. -/
def e₂ : Example34 := (0, 1, 0)
/-- Third basis vector `e₃ = (0, 0, 1)`. -/
def e₃ : Example34 := (0, 0, 1)

instance instDialgebraExample34 : Dialgebra ℂ Example34 where
  dot' :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ((x.2.1 + x.2.2) * (y.2.1 + y.2.2), 0, 0)
          map_add' := fun _ _ ↦ by ext <;> simp; ring
          map_smul' := fun _ _ ↦ by ext <;> simp; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp; ring }
  circ' :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (x.2.1 * y.2.1 + x.2.2 * y.2.2, 0, 0)
          map_add' := fun _ _ ↦ by ext <;> simp; ring
          map_smul' := fun _ _ ↦ by ext <;> simp; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp; ring }

private theorem dotMul_eq (x y : Example34) :
    x ⋆[ℂ] y = ((x.2.1 + x.2.2) * (y.2.1 + y.2.2), 0, 0) := by
  rw [Dialgebra.dotMul_def]; rfl

private theorem circMul_eq (x y : Example34) :
    x ⋄[ℂ] y = (x.2.1 * y.2.1 + x.2.2 * y.2.2, 0, 0) := by
  rw [Dialgebra.circMul_def]; rfl

instance instTransposedNovikovPoissonExample34 : TransposedNovikovPoisson ℂ Example34 where
  dot_comm x y := by simp [dotMul_eq, mul_comm]
  dot_assoc x y z := by simp [dotMul_eq]
  circ_right_comm x y z := by simp [circMul_eq]
  circ_left_symm x y z := by simp [circMul_eq]
  dot_circ_comm x y z := by simp [dotMul_eq, circMul_eq]
  two_dot_circ x y z := by simp [dotMul_eq, circMul_eq]

theorem finrank_eq_three : Module.finrank ℂ Example34 = 3 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]

private theorem e₂_circ_e₂ : e₂ ⋄[ℂ] e₂ = e₁ := by simp [circMul_eq, e₁, e₂]
private theorem e₃_circ_e₃ : e₃ ⋄[ℂ] e₃ = e₁ := by simp [circMul_eq, e₁, e₃]
private theorem e₂_dot_e₂ : e₂ ⋆[ℂ] e₂ = e₁ := by simp [dotMul_eq, e₁, e₂]
private theorem e₂_dot_e₃ : e₂ ⋆[ℂ] e₃ = e₁ := by simp [dotMul_eq, e₁, e₂, e₃]
private theorem e₃_dot_e₂ : e₃ ⋆[ℂ] e₂ = e₁ := by simp [dotMul_eq, e₁, e₂, e₃]
private theorem e₃_dot_e₃ : e₃ ⋆[ℂ] e₃ = e₁ := by simp [dotMul_eq, e₁, e₃]

private theorem mulSubmodule_top_eq :
    Dialgebra.mulSubmodule ℂ (⊤ : Submodule ℂ Example34) ⊤ = Submodule.span ℂ {e₁} := by
  refine le_antisymm ?_ ?_
  · rw [Dialgebra.mulSubmodule_le_iff]; intro x _ y _
    refine ⟨?_, ?_⟩
    · rw [dotMul_eq]
      exact Submodule.mem_span_singleton.mpr ⟨(x.2.1 + x.2.2) * (y.2.1 + y.2.2), by
        ext <;> simp [e₁]⟩
    · rw [circMul_eq]
      exact Submodule.mem_span_singleton.mpr ⟨x.2.1 * y.2.1 + x.2.2 * y.2.2, by
        ext <;> simp [e₁]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← e₂_circ_e₂]
    exact Dialgebra.circMul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top

private theorem mulSubmodule_span_e₁_top :
    Dialgebra.mulSubmodule ℂ (Submodule.span ℂ {e₁}) ⊤ = ⊥ := by
  rw [eq_bot_iff, Dialgebra.mulSubmodule_le_iff]
  intro x hx y _
  rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
  simp [dotMul_eq, circMul_eq, e₁]

private theorem mulSubmodule_span_e₁_self :
    Dialgebra.mulSubmodule ℂ (Submodule.span ℂ {e₁}) (Submodule.span ℂ {e₁}) = ⊥ :=
  le_bot_iff.mp ((Dialgebra.mulSubmodule_mono le_rfl le_top).trans mulSubmodule_span_e₁_top.le)

theorem derivedSeries_one :
    Dialgebra.derivedSeries ℂ Example34 ⊤ 1 = Submodule.span ℂ {e₁} := by
  rw [Dialgebra.derivedSeries_succ, Dialgebra.derivedSeries_zero, mulSubmodule_top_eq]

theorem lowerPower_two :
    Dialgebra.lowerPower ℂ Example34 ⊤ 2 = Submodule.span ℂ {e₁} := by
  rw [Dialgebra.lowerPower_two, mulSubmodule_top_eq]

theorem rightPower_two :
    Dialgebra.rightPower ℂ Example34 ⊤ 2 = Submodule.span ℂ {e₁} := by
  rw [Dialgebra.rightPower_succ ℂ Example34 ⊤ le_rfl, Dialgebra.rightPower_one,
    mulSubmodule_top_eq]

theorem lowerPower_square_two :
    Dialgebra.lowerPower ℂ Example34 (Dialgebra.lowerPower ℂ Example34 ⊤ 2) 2 = ⊥ := by
  rw [lowerPower_two, Dialgebra.lowerPower_two, mulSubmodule_span_e₁_self]

theorem derivedSeries_two : Dialgebra.derivedSeries ℂ Example34 ⊤ 2 = ⊥ := by
  rw [Dialgebra.derivedSeries_succ, derivedSeries_one, mulSubmodule_span_e₁_self]

theorem rightPower_three : Dialgebra.rightPower ℂ Example34 ⊤ 3 = ⊥ := by
  rw [Dialgebra.rightPower_succ ℂ Example34 ⊤ (by omega), rightPower_two,
    mulSubmodule_span_e₁_top]

theorem isSolvable : Dialgebra.IsSolvable ℂ Example34 ⊤ :=
  ⟨2, derivedSeries_two⟩

theorem isRightNilpotent : Dialgebra.IsRightNilpotent ℂ Example34 ⊤ :=
  ⟨3, by omega, rightPower_three⟩

theorem isNilpotent_square :
    Dialgebra.IsNilpotent ℂ Example34 (Dialgebra.mulSubmodule ℂ ⊤ ⊤) :=
  ⟨2, by omega, by rw [← Dialgebra.lowerPower_two ℂ Example34 ⊤]; exact lowerPower_square_two⟩

/-- Witness that `(P^2)^1 = P^2 = ℂ e₁ ≠ ⊥`, correcting the source index typo `(P^2)^1 = 0`. -/
theorem lowerPower_square_one_ne_bot :
    Dialgebra.lowerPower ℂ Example34 (Dialgebra.lowerPower ℂ Example34 ⊤ 2) 1 ≠ ⊥ := by
  rw [Dialgebra.lowerPower_one, lowerPower_two]
  intro hbot
  have he₁ : e₁ ∈ (⊥ : Submodule ℂ Example34) := hbot ▸ Submodule.subset_span rfl
  rw [Submodule.mem_bot] at he₁
  have h1 : (1 : ℂ) = 0 := congrArg Prod.fst he₁
  exact one_ne_zero h1

end Example34

end Example34

end TransposedNovikovPoisson

/-! ### 3. Transport bridges, annihilators, and Engel-type characterizations -/

namespace Dialgebra

section PartHomTransport
variable {R P Q : Type*} [CommRing R] [AddCommGroup P] [AddCommGroup Q] [Module R P] [Module R Q]
  [Dialgebra R P] [Dialgebra R Q]

/-- Functorial non-unital `R`-algebra morphism induced on first-operation parts `AssocPart`. -/
def Hom.toAssocPartHom (f : Hom R P Q) : AssocPart R P →ₙₐ[R] AssocPart R Q where
  toFun x := ⟨f x.val⟩
  map_mul' x y := AssocPart.ext (f.map_dot x.val y.val)
  map_zero' := AssocPart.ext f.map_zero
  map_add' x y := AssocPart.ext (f.map_add x.val y.val)
  map_smul' r x := AssocPart.ext (f.map_smul r x.val)

/-- Functorial non-unital `R`-algebra morphism induced on second-operation parts `NovikovPart`. -/
def Hom.toNovikovPartHom (f : Hom R P Q) : NovikovPart R P →ₙₐ[R] NovikovPart R Q where
  toFun x := ⟨f x.val⟩
  map_mul' x y := NovikovPart.ext (f.map_circ x.val y.val)
  map_zero' := NovikovPart.ext f.map_zero
  map_add' x y := NovikovPart.ext (f.map_add x.val y.val)
  map_smul' r x := NovikovPart.ext (f.map_smul r x.val)

theorem Hom.toAssocPartHom_surjective {f : Hom R P Q} (hf : Function.Surjective f) :
    Function.Surjective f.toAssocPartHom := fun q ↦
  let ⟨p, hp⟩ := hf q.val
  ⟨⟨p⟩, AssocPart.ext hp⟩

theorem Hom.toNovikovPartHom_surjective {f : Hom R P Q} (hf : Function.Surjective f) :
    Function.Surjective f.toNovikovPartHom := fun q ↦
  let ⟨p, hp⟩ := hf q.val
  ⟨⟨p⟩, NovikovPart.ext hp⟩

end PartHomTransport

end Dialgebra

namespace TransposedNovikovPoisson

section SubalgebraTransport

private theorem span_mul_map_eq_mulSubmodule {R B C : Type*} [CommRing R] [AddCommGroup B]
    [Module R B] [NonUnitalNonAssocRing C] [Module R C] (l : B →ₗ[R] C) (op : B → B → B)
    (hop : ∀ x y, l (op x y) = l x * l y) (I J : Submodule R B) :
    (Submodule.span R {z | ∃ x ∈ I, ∃ y ∈ J, z = op x y}).map l =
      NonAssocAlgebra.mulSubmodule R (I.map l) (J.map l) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, hop]
    exact NonAssocAlgebra.mul_mem_mulSubmodule (Submodule.mem_map_of_mem hx)
      (Submodule.mem_map_of_mem hy)
  · rw [NonAssocAlgebra.mulSubmodule_le_iff]
    intro u hu v hv
    rcases Submodule.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases Submodule.mem_map.mp hv with ⟨y, hy, rfl⟩
    exact Submodule.mem_map.mpr
      ⟨op x y, Submodule.subset_span ⟨x, hx, y, hy, rfl⟩, hop x y⟩

private theorem mulSubmodule_map_nonUnitalAlgHom {R B C : Type*} [CommRing R]
    [NonUnitalNonAssocRing B] [NonUnitalNonAssocRing C] [Module R B] [Module R C]
    (g : B →ₙₐ[R] C) (I J : Submodule R B) :
    (NonAssocAlgebra.mulSubmodule R I J).map (NonAssocAlgebra.NonUnitalAlgHom.toLinearMap' R g) =
      NonAssocAlgebra.mulSubmodule R
        (I.map (NonAssocAlgebra.NonUnitalAlgHom.toLinearMap' R g))
        (J.map (NonAssocAlgebra.NonUnitalAlgHom.toLinearMap' R g)) := by
  rw [NonAssocAlgebra.mulSubmodule_def]
  exact span_mul_map_eq_mulSubmodule (NonAssocAlgebra.NonUnitalAlgHom.toLinearMap' R g)
    (· * ·) (fun x y ↦ map_mul g x y) I J

private theorem lowerPower_map_range {R B C : Type*} [CommRing R]
    [NonUnitalNonAssocRing B] [NonUnitalNonAssocRing C] [Module R B] [Module R C]
    (g : B →ₙₐ[R] C) {k : ℕ} (hk : 1 ≤ k) :
    (NonAssocAlgebra.lowerPower R B k).map (NonAssocAlgebra.NonUnitalAlgHom.toLinearMap' R g) =
      NonAssocAlgebra.subLowerPower R
        (LinearMap.range (NonAssocAlgebra.NonUnitalAlgHom.toLinearMap' R g)) k := by
  let l := NonAssocAlgebra.NonUnitalAlgHom.toLinearMap' R g
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · omega
    · rw [NonAssocAlgebra.lowerPower_one, NonAssocAlgebra.subLowerPower_one, Submodule.map_top]
    · rw [NonAssocAlgebra.lowerPower_eq_iSup R B (by omega),
        NonAssocAlgebra.subLowerPower_eq_iSup R _ (by omega), Submodule.map_iSup]
      refine iSup_congr fun i ↦ ?_
      rw [Submodule.map_iSup]
      refine iSup_congr fun hi ↦ ?_
      simp only [Finset.mem_Ico] at hi
      rw [mulSubmodule_map_nonUnitalAlgHom, ih i (by omega) hi.1,
        ih (k + 2 - i) (by omega) (by omega)]

private theorem isNilpotent_iff_subLowerPower_range {R B C : Type*} [CommRing R]
    [NonUnitalNonAssocRing B] [NonUnitalNonAssocRing C] [Module R B] [Module R C]
    (g : B →ₙₐ[R] C) (hg : Function.Injective g) :
    NonAssocAlgebra.IsNilpotent R B ↔
      ∃ k ≥ 1, NonAssocAlgebra.subLowerPower R
        (LinearMap.range (NonAssocAlgebra.NonUnitalAlgHom.toLinearMap' R g)) k = ⊥ := by
  let l := NonAssocAlgebra.NonUnitalAlgHom.toLinearMap' R g
  have hbot_iff : ∀ S : Submodule R B, S.map l = ⊥ ↔ S = ⊥ := fun S ↦ by
    refine ⟨fun h ↦ eq_bot_iff.mpr fun x hx ↦ ?_, fun h ↦ by rw [h, Submodule.map_bot]⟩
    have hm : l x ∈ (⊥ : Submodule R C) := h ▸ Submodule.mem_map_of_mem hx
    rw [Submodule.mem_bot] at hm
    exact hg (by simpa [l] using hm)
  simp only [NonAssocAlgebra.isNilpotent_iff]
  refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
  rw [← lowerPower_map_range g hk, hbot_iff]

private theorem isNilpotent_assocPart_subalgebra_iff {R P : Type*} [CommRing R] [AddCommGroup P]
    [Module R P] [Dialgebra R P] {A : Submodule R P} (hA : Dialgebra.IsSubalgebra R A) :
    let _ := Dialgebra.subalgebraDialgebra R hA
    NonAssocAlgebra.IsNilpotent R (Dialgebra.AssocPart R A) ↔
      ∃ k ≥ 1, NonAssocAlgebra.subLowerPower R
        (A.map (Dialgebra.toAssocPart R P).toLinearMap) k = ⊥ := by
  dsimp only
  let _ := Dialgebra.subalgebraDialgebra R hA
  let g := (Dialgebra.subtypeHom R hA).toAssocPartHom
  have hg : Function.Injective g := fun x y hxy ↦
    Dialgebra.AssocPart.ext (Subtype.ext (congrArg Dialgebra.AssocPart.val hxy))
  have hrange : LinearMap.range (NonAssocAlgebra.NonUnitalAlgHom.toLinearMap' R g) =
      A.map (Dialgebra.toAssocPart R P).toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, NonAssocAlgebra.NonUnitalAlgHom.toLinearMap'_apply,
      Submodule.mem_map, LinearEquiv.toLinearMap_eq_ofClass]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.val.1, x.val.2, hx⟩, fun ⟨a, ha, hay⟩ ↦ ⟨⟨⟨a, ha⟩⟩, hay⟩⟩
  rw [isNilpotent_iff_subLowerPower_range g hg, hrange]

private theorem isNilpotent_novikovPart_subalgebra_iff {R P : Type*} [CommRing R] [AddCommGroup P]
    [Module R P] [Dialgebra R P] {A : Submodule R P} (hA : Dialgebra.IsSubalgebra R A) :
    let _ := Dialgebra.subalgebraDialgebra R hA
    NonAssocAlgebra.IsNilpotent R (Dialgebra.NovikovPart R A) ↔
      ∃ k ≥ 1, NonAssocAlgebra.subLowerPower R
        (A.map (Dialgebra.toNovikovPart R P).toLinearMap) k = ⊥ := by
  dsimp only
  let _ := Dialgebra.subalgebraDialgebra R hA
  let g := (Dialgebra.subtypeHom R hA).toNovikovPartHom
  have hg : Function.Injective g := fun x y hxy ↦
    Dialgebra.NovikovPart.ext (Subtype.ext (congrArg Dialgebra.NovikovPart.val hxy))
  have hrange : LinearMap.range (NonAssocAlgebra.NonUnitalAlgHom.toLinearMap' R g) =
      A.map (Dialgebra.toNovikovPart R P).toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, NonAssocAlgebra.NonUnitalAlgHom.toLinearMap'_apply,
      Submodule.mem_map, LinearEquiv.toLinearMap_eq_ofClass]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.val.1, x.val.2, hx⟩, fun ⟨a, ha, hay⟩ ↦ ⟨⟨⟨a, ha⟩⟩, hay⟩⟩
  rw [isNilpotent_iff_subLowerPower_range g hg, hrange]

private theorem isNilpotent_dialgebra_subalgebra_iff {R P : Type*} [CommRing R] [AddCommGroup P]
    [Module R P] [Dialgebra R P] {A : Submodule R P} (hA : Dialgebra.IsSubalgebra R A) :
    let _ := Dialgebra.subalgebraDialgebra R hA
    Dialgebra.IsNilpotent R A ⊤ ↔ Dialgebra.IsNilpotent R P A := by
  let _ := Dialgebra.subalgebraDialgebra R hA
  let f := Dialgebra.subtypeHom R hA
  have htop : (⊤ : Submodule R A).map f.toLinearMap = A := Submodule.map_subtype_top A
  have hbot_iff : ∀ S : Submodule R A, S.map f.toLinearMap = ⊥ ↔ S = ⊥ := fun S ↦ by
    refine ⟨fun h ↦ eq_bot_iff.mpr fun x hx ↦ ?_, fun h ↦ by rw [h, Submodule.map_bot]⟩
    have hm : f x ∈ (⊥ : Submodule R P) := h ▸ Submodule.mem_map_of_mem hx
    rw [Submodule.mem_bot] at hm
    exact Subtype.ext (by simpa [f] using hm)
  simp only [Dialgebra.isNilpotent_iff]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [← hbot_iff, Dialgebra.lowerPower_map_hom R A f ⊤ k, htop]

end SubalgebraTransport

section Annihilators
variable (R : Type*) {P : Type*} [CommRing R] [AddCommGroup P] [Module R P] [Dialgebra R P]

/-- The two-sided annihilator `{x : P | ∀ n ∈ N, x ⋆ n = 0 ∧ x ⋄ n = 0 ∧ n ⋄ x = 0}` of a
submodule `N` in a dialgebra `P`. -/
def annihilator (N : Submodule R P) : Submodule R P where
  carrier := {x | ∀ n ∈ N, x ⋆[R] n = 0 ∧ x ⋄[R] n = 0 ∧ n ⋄[R] x = 0}
  add_mem' {a b} ha hb n hn :=
    ⟨by rw [Dialgebra.add_dotMul, (ha n hn).1, (hb n hn).1, add_zero],
      by rw [Dialgebra.add_circMul, (ha n hn).2.1, (hb n hn).2.1, add_zero],
      by rw [Dialgebra.circMul_add, (ha n hn).2.2, (hb n hn).2.2, add_zero]⟩
  zero_mem' _ _ := ⟨Dialgebra.zero_dotMul _, Dialgebra.zero_circMul _, Dialgebra.circMul_zero _⟩
  smul_mem' r {x} hx n hn :=
    ⟨by rw [Dialgebra.smul_dotMul, (hx n hn).1, smul_zero],
      by rw [Dialgebra.smul_circMul, (hx n hn).2.1, smul_zero],
      by rw [Dialgebra.circMul_smul, (hx n hn).2.2, smul_zero]⟩

theorem annihilator_def (N : Submodule R P) :
    (annihilator R N : Set P) =
      {x : P | ∀ n ∈ N, x ⋆[R] n = 0 ∧ x ⋄[R] n = 0 ∧ n ⋄[R] x = 0} := rfl

variable {R} in
@[simp, grind =] theorem mem_annihilator_iff {N : Submodule R P} {x : P} :
    x ∈ annihilator R N ↔ ∀ n ∈ N, x ⋆[R] n = 0 ∧ x ⋄[R] n = 0 ∧ n ⋄[R] x = 0 := Iff.rfl

/-- The left annihilator `{x : P | ∀ n ∈ N, x ⋆ n = 0 ∧ x ⋄ n = 0}` of a submodule `N` in a
dialgebra `P`. -/
def leftAnnihilator (N : Submodule R P) : Submodule R P where
  carrier := {x | ∀ n ∈ N, x ⋆[R] n = 0 ∧ x ⋄[R] n = 0}
  add_mem' {a b} ha hb n hn :=
    ⟨by rw [Dialgebra.add_dotMul, (ha n hn).1, (hb n hn).1, add_zero],
      by rw [Dialgebra.add_circMul, (ha n hn).2, (hb n hn).2, add_zero]⟩
  zero_mem' _ _ := ⟨Dialgebra.zero_dotMul _, Dialgebra.zero_circMul _⟩
  smul_mem' r {x} hx n hn :=
    ⟨by rw [Dialgebra.smul_dotMul, (hx n hn).1, smul_zero],
      by rw [Dialgebra.smul_circMul, (hx n hn).2, smul_zero]⟩

theorem leftAnnihilator_def (N : Submodule R P) :
    (leftAnnihilator R N : Set P) = {x : P | ∀ n ∈ N, x ⋆[R] n = 0 ∧ x ⋄[R] n = 0} := rfl

variable {R} in
@[simp, grind =] theorem mem_leftAnnihilator_iff {N : Submodule R P} {x : P} :
    x ∈ leftAnnihilator R N ↔ ∀ n ∈ N, x ⋆[R] n = 0 ∧ x ⋄[R] n = 0 := Iff.rfl

end Annihilators

section MinimalIdealAnnihilators
variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P] [Dialgebra R P]

private theorem circSubmodule_map_toNovikovPart (I J : Submodule R P) :
    (Dialgebra.circSubmodule R I J).map (Dialgebra.toNovikovPart R P).toLinearMap =
      NonAssocAlgebra.mulSubmodule R
        (I.map (Dialgebra.toNovikovPart R P).toLinearMap)
        (J.map (Dialgebra.toNovikovPart R P).toLinearMap) := by
  rw [Dialgebra.circSubmodule_def]
  exact span_mul_map_eq_mulSubmodule (Dialgebra.toNovikovPart R P).toLinearMap
    (Dialgebra.circMul R) (fun _ _ ↦ rfl) I J

private theorem dotSubmodule_map_toAssocPart (I J : Submodule R P) :
    (Dialgebra.dotSubmodule R I J).map (Dialgebra.toAssocPart R P).toLinearMap =
      NonAssocAlgebra.mulSubmodule R
        (I.map (Dialgebra.toAssocPart R P).toLinearMap)
        (J.map (Dialgebra.toAssocPart R P).toLinearMap) := by
  rw [Dialgebra.dotSubmodule_def]
  exact span_mul_map_eq_mulSubmodule (Dialgebra.toAssocPart R P).toLinearMap
    (Dialgebra.dotMul R) (fun _ _ ↦ rfl) I J

variable [TransposedNovikovPoisson R P]

private theorem subLowerPower_step_right {R' B : Type*} [CommRing R'] [NonUnitalNonAssocRing B]
    [Module R' B] (S : Submodule R' B) {m : ℕ} (hm : 1 ≤ m) :
    NonAssocAlgebra.mulSubmodule R' (NonAssocAlgebra.subLowerPower R' S m) S ≤
      NonAssocAlgebra.subLowerPower R' S (m + 1) := by
  have h1 : NonAssocAlgebra.subLowerPower R' S 1 = S := NonAssocAlgebra.subLowerPower_one R' S
  calc NonAssocAlgebra.mulSubmodule R' (NonAssocAlgebra.subLowerPower R' S m) S
      = NonAssocAlgebra.mulSubmodule R' (NonAssocAlgebra.subLowerPower R' S m)
          (NonAssocAlgebra.subLowerPower R' S 1) := by rw [h1]
    _ ≤ NonAssocAlgebra.subLowerPower R' S (m + 1) :=
        NonAssocAlgebra.mulSubmodule_subLowerPower_le hm le_rfl

private theorem subLowerPower_step_left {R' B : Type*} [CommRing R'] [NonUnitalNonAssocRing B]
    [Module R' B] (S : Submodule R' B) {m : ℕ} (hm : 1 ≤ m) :
    NonAssocAlgebra.mulSubmodule R' S (NonAssocAlgebra.subLowerPower R' S m) ≤
      NonAssocAlgebra.subLowerPower R' S (1 + m) := by
  have h1 : NonAssocAlgebra.subLowerPower R' S 1 = S := NonAssocAlgebra.subLowerPower_one R' S
  calc NonAssocAlgebra.mulSubmodule R' S (NonAssocAlgebra.subLowerPower R' S m)
      = NonAssocAlgebra.mulSubmodule R' (NonAssocAlgebra.subLowerPower R' S 1)
          (NonAssocAlgebra.subLowerPower R' S m) := by rw [h1]
    _ ≤ NonAssocAlgebra.subLowerPower R' S (1 + m) :=
        NonAssocAlgebra.mulSubmodule_subLowerPower_le le_rfl hm

private theorem dotSubmodule_eq_bot_of_circSubmodule_eq_bot
    {B N : Submodule R P}
    (hB : Dialgebra.IsMinimalIdeal R B) (hN : Dialgebra.IsIdeal R N)
    (hcirc : Dialgebra.circSubmodule R B N = ⊥)
    (hNa : ∃ k ≥ 1,
      NonAssocAlgebra.subLowerPower R (N.map (Dialgebra.toAssocPart R P).toLinearMap) k = ⊥) :
    Dialgebra.dotSubmodule R B N = ⊥ := by
  let S := Dialgebra.dotSubmodule R B N
  have hSideal : Dialgebra.IsIdeal R S := by
    intro z hz y
    have hmem : ∀ w ∈ S, w ⋆[R] y ∈ S ∧ y ⋆[R] w ∈ S ∧ w ⋄[R] y ∈ S ∧ y ⋄[R] w ∈ S := by
      have hsub : S ≤ (S.comap (Dialgebra.dotRight R y)) ⊓
          (S.comap (Dialgebra.dotLeft R y)) ⊓
          (S.comap (Dialgebra.circRight R y)) ⊓
          (S.comap (Dialgebra.circLeft R y)) := by
        refine le_inf (le_inf (le_inf ?_ ?_) ?_) ?_ <;>
          rw [Dialgebra.dotSubmodule_le_iff] <;> intro b hb n hn
        · simp only [Submodule.mem_comap, Dialgebra.dotRight_apply]
          rw [dot_assoc (R := R)]
          exact Dialgebra.dotMul_mem_dotSubmodule hb (hN n hn y).1
        · simp only [Submodule.mem_comap, Dialgebra.dotLeft_apply]
          rw [dot_comm (R := R) y, dot_assoc (R := R)]
          exact Dialgebra.dotMul_mem_dotSubmodule hb (hN n hn y).1
        · simp only [Submodule.mem_comap, Dialgebra.circRight_apply]
          rw [dot_circ_comm (R := R)]
          have hbn : (b ⋆[R] y) ⋄[R] n ∈ (⊥ : Submodule R P) :=
            hcirc ▸ Dialgebra.circMul_mem_circSubmodule (hB.1 b hb y).1 hn
          rw [Submodule.mem_bot] at hbn; rw [hbn]; exact S.zero_mem
        · simp only [Submodule.mem_comap, Dialgebra.circLeft_apply]
          have h2 := two_dot_circ (R := R) y n b
          have heq : y ⋄[R] (b ⋆[R] n) =
              (2 : ℕ) • (b ⋆[R] (y ⋄[R] n)) - (b ⋆[R] y) ⋄[R] n := by
            rw [h2]; abel
          have hbn : (b ⋆[R] y) ⋄[R] n ∈ (⊥ : Submodule R P) :=
            hcirc ▸ Dialgebra.circMul_mem_circSubmodule (hB.1 b hb y).1 hn
          rw [Submodule.mem_bot] at hbn
          rw [heq, hbn, sub_zero]
          exact S.nsmul_mem (Dialgebra.dotMul_mem_dotSubmodule hb (hN n hn y).2.2.2) 2
      intro w hw
      have h' := hsub hw
      exact ⟨h'.1.1.1, h'.1.1.2, h'.1.2, h'.2⟩
    exact hmem z hz
  have hSB : S ≤ B := Dialgebra.dotSubmodule_le_iff.mpr fun b hb n _ ↦ (hB.1 b hb n).1
  rcases hB.2.2 S hSideal hSB with hbot | heq
  · exact hbot
  · exfalso
    have heq' : Dialgebra.dotSubmodule R B N = B := heq
    rcases hNa with ⟨k, hk, hNk⟩
    have hBN : B ≤ N := by
      rw [← heq', Dialgebra.dotSubmodule_le_iff]; intro _ _ n hn; exact (hN n hn _).2.1
    let NA := N.map (Dialgebra.toAssocPart R P).toLinearMap
    let BA := B.map (Dialgebra.toAssocPart R P).toLinearMap
    have hpow : ∀ m ≥ 1, BA ≤ NonAssocAlgebra.subLowerPower R NA m := by
      intro m hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
      induction d with
      | zero =>
        rw [Nat.zero_add, NonAssocAlgebra.subLowerPower_one]
        exact Submodule.map_mono hBN
      | succ d ih =>
        have hBeq : BA = NonAssocAlgebra.mulSubmodule R BA NA := by
          dsimp only [BA, NA]
          rw [← dotSubmodule_map_toAssocPart, heq']
        rw [hBeq]
        exact le_trans (NonAssocAlgebra.mulSubmodule_mono ih le_rfl)
          (subLowerPower_step_right NA (by omega))
    have hBbot : BA = ⊥ := le_bot_iff.mp (hNk ▸ hpow k hk)
    apply hB.2.1
    rw [eq_bot_iff]; intro b hb
    have hm : Dialgebra.toAssocPart R P b ∈ (⊥ : Submodule R (Dialgebra.AssocPart R P)) :=
      hBbot ▸ Submodule.mem_map_of_mem hb
    rw [Submodule.mem_bot] at hm
    exact (Dialgebra.toAssocPart R P).injective (by simpa using hm)

/-- Any minimal ideal `B` of a transposed Novikov–Poisson algebra is contained in the two-sided
annihilator of every associative- and Novikov-nilpotent ideal `N`. -/
theorem isMinimalIdeal_le_annihilator [Invertible (2 : R)] {B N : Submodule R P}
    (hB : Dialgebra.IsMinimalIdeal R B) (hN : Dialgebra.IsIdeal R N)
    (hNa : ∃ k ≥ 1,
      NonAssocAlgebra.subLowerPower R (N.map (Dialgebra.toAssocPart R P).toLinearMap) k = ⊥)
    (hNn : ∃ k ≥ 1,
      NonAssocAlgebra.subLowerPower R (N.map (Dialgebra.toNovikovPart R P).toLinearMap) k = ⊥) :
    B ≤ annihilator R N := by
  let NN := N.map (Dialgebra.toNovikovPart R P).toLinearMap
  let BN := B.map (Dialgebra.toNovikovPart R P).toLinearMap
  have hBN_circ : Dialgebra.circSubmodule R B N = ⊥ := by
    have hideal : Dialgebra.IsIdeal R (Dialgebra.circSubmodule R B N) := hB.1.circSubmodule hN
    have hle : Dialgebra.circSubmodule R B N ≤ B :=
      Dialgebra.circSubmodule_le_iff.mpr fun b hb n _ ↦ (hB.1 b hb n).2.2.1
    rcases hB.2.2 _ hideal hle with hbot | heq
    · exact hbot
    · exfalso
      rcases hNn with ⟨k, hk, hNk⟩
      have hBN : B ≤ N := by
        rw [← heq, Dialgebra.circSubmodule_le_iff]; intro b _ n hn; exact (hN n hn b).2.2.2
      have hpow : ∀ m ≥ 1, BN ≤ NonAssocAlgebra.subLowerPower R NN m := by
        intro m hm
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
        induction d with
        | zero =>
          rw [Nat.zero_add, NonAssocAlgebra.subLowerPower_one]; exact Submodule.map_mono hBN
        | succ d ih =>
          have hBeq : BN = NonAssocAlgebra.mulSubmodule R BN NN := by
            dsimp only [BN, NN]
            rw [← circSubmodule_map_toNovikovPart, heq]
          rw [hBeq]
          exact le_trans (NonAssocAlgebra.mulSubmodule_mono ih le_rfl)
            (subLowerPower_step_right NN (by omega))
      have hBbot : BN = ⊥ := le_bot_iff.mp (hNk ▸ hpow k hk)
      apply hB.2.1; rw [eq_bot_iff]; intro b hb
      have hm : Dialgebra.toNovikovPart R P b ∈ (⊥ : Submodule R (Dialgebra.NovikovPart R P)) :=
        hBbot ▸ Submodule.mem_map_of_mem hb
      rw [Submodule.mem_bot] at hm
      exact (Dialgebra.toNovikovPart R P).injective (by simpa using hm)
  have hNB_circ : Dialgebra.circSubmodule R N B = ⊥ := by
    have hideal : Dialgebra.IsIdeal R (Dialgebra.circSubmodule R N B) := hN.circSubmodule hB.1
    have hle : Dialgebra.circSubmodule R N B ≤ B :=
      Dialgebra.circSubmodule_le_iff.mpr fun n _ b hb ↦ (hB.1 b hb n).2.2.2
    rcases hB.2.2 _ hideal hle with hbot | heq
    · exact hbot
    · exfalso
      rcases hNn with ⟨k, hk, hNk⟩
      have hBN : B ≤ N := by
        rw [← heq, Dialgebra.circSubmodule_le_iff]; intro n hn b _; exact (hN n hn b).2.2.1
      have hpow : ∀ m ≥ 1, BN ≤ NonAssocAlgebra.subLowerPower R NN m := by
        intro m hm
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
        induction d with
        | zero =>
          rw [Nat.zero_add, NonAssocAlgebra.subLowerPower_one]; exact Submodule.map_mono hBN
        | succ d ih =>
          have hBeq : BN = NonAssocAlgebra.mulSubmodule R NN BN := by
            dsimp only [BN, NN]
            rw [← circSubmodule_map_toNovikovPart, heq]
          rw [hBeq, show d + 1 + 1 = 1 + (d + 1) by omega]
          exact le_trans (NonAssocAlgebra.mulSubmodule_mono le_rfl ih)
            (subLowerPower_step_left NN (by omega))
      have hBbot : BN = ⊥ := le_bot_iff.mp (hNk ▸ hpow k hk)
      apply hB.2.1; rw [eq_bot_iff]; intro b hb
      have hm : Dialgebra.toNovikovPart R P b ∈ (⊥ : Submodule R (Dialgebra.NovikovPart R P)) :=
        hBbot ▸ Submodule.mem_map_of_mem hb
      rw [Submodule.mem_bot] at hm
      exact (Dialgebra.toNovikovPart R P).injective (by simpa using hm)
  have hBN_dot := dotSubmodule_eq_bot_of_circSubmodule_eq_bot hB hN hBN_circ hNa
  intro b hb n hn
  refine ⟨?_, ?_, ?_⟩
  · exact (Submodule.mem_bot R).mp (hBN_dot ▸ Dialgebra.dotMul_mem_dotSubmodule hb hn)
  · exact (Submodule.mem_bot R).mp (hBN_circ ▸ Dialgebra.circMul_mem_circSubmodule hb hn)
  · exact (Submodule.mem_bot R).mp (hNB_circ ▸ Dialgebra.circMul_mem_circSubmodule hn hb)

/-- Any minimal ideal `B` of a transposed Novikov–Poisson algebra is contained in the left
annihilator of every associative-nilpotent and Novikov-right-nilpotent ideal `N`. -/
theorem isMinimalIdeal_le_leftAnnihilator [Invertible (2 : R)] {B N : Submodule R P}
    (hB : Dialgebra.IsMinimalIdeal R B) (hN : Dialgebra.IsIdeal R N)
    (hNa : ∃ k ≥ 1,
      NonAssocAlgebra.subLowerPower R (N.map (Dialgebra.toAssocPart R P).toLinearMap) k = ⊥)
    (hNn : ∃ k ≥ 1,
      NonAssocAlgebra.subRightPower R (N.map (Dialgebra.toNovikovPart R P).toLinearMap) k = ⊥) :
    B ≤ leftAnnihilator R N := by
  have hBN_circ : Dialgebra.circSubmodule R B N = ⊥ := by
    have hideal : Dialgebra.IsIdeal R (Dialgebra.circSubmodule R B N) := hB.1.circSubmodule hN
    have hle : Dialgebra.circSubmodule R B N ≤ B :=
      Dialgebra.circSubmodule_le_iff.mpr fun b hb n _ ↦ (hB.1 b hb n).2.2.1
    rcases hB.2.2 _ hideal hle with hbot | heq
    · exact hbot
    · exfalso
      rcases hNn with ⟨k, hk, hNk⟩
      have hBN : B ≤ N := by
        rw [← heq, Dialgebra.circSubmodule_le_iff]; intro b _ n hn; exact (hN n hn b).2.2.2
      have hpow : ∀ m ≥ 1, B.map (Dialgebra.toNovikovPart R P).toLinearMap ≤
          NonAssocAlgebra.subRightPower R
            (N.map (Dialgebra.toNovikovPart R P).toLinearMap) m := by
        intro m hm
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
        induction d with
        | zero =>
          rw [Nat.zero_add, NonAssocAlgebra.subRightPower_one]; exact Submodule.map_mono hBN
        | succ d ih =>
          have hBeq : B.map (Dialgebra.toNovikovPart R P).toLinearMap =
              NonAssocAlgebra.mulSubmodule R (B.map (Dialgebra.toNovikovPart R P).toLinearMap)
                (N.map (Dialgebra.toNovikovPart R P).toLinearMap) := by
            rw [← circSubmodule_map_toNovikovPart, heq]
          rw [hBeq, NonAssocAlgebra.subRightPower_succ R _ (by omega)]
          exact NonAssocAlgebra.mulSubmodule_mono ih le_rfl
      have hBbot : B.map (Dialgebra.toNovikovPart R P).toLinearMap = ⊥ :=
        le_bot_iff.mp (hNk ▸ hpow k hk)
      apply hB.2.1; rw [eq_bot_iff]; intro b hb
      have hm : Dialgebra.toNovikovPart R P b ∈ (⊥ : Submodule R (Dialgebra.NovikovPart R P)) :=
        hBbot ▸ Submodule.mem_map_of_mem hb
      rw [Submodule.mem_bot] at hm
      exact (Dialgebra.toNovikovPart R P).injective (by simpa using hm)
  have hBN_dot := dotSubmodule_eq_bot_of_circSubmodule_eq_bot hB hN hBN_circ hNa
  intro b hb n hn
  exact ⟨(Submodule.mem_bot R).mp (hBN_dot ▸ Dialgebra.dotMul_mem_dotSubmodule hb hn),
    (Submodule.mem_bot R).mp (hBN_circ ▸ Dialgebra.circMul_mem_circSubmodule hb hn)⟩

end MinimalIdealAnnihilators

section EngelTheorems
universe u

private theorem lowerPower_map_toAssocPart_of_circ_bot {K : Type*} {P : Type u} [Field K]
    [AddCommGroup P] [Module K P] [Dialgebra K P]
    (hcirc : Dialgebra.circSubmodule K (⊤ : Submodule K P) ⊤ = ⊥) {k : ℕ} (hk : 1 ≤ k) :
    (Dialgebra.lowerPower K P ⊤ k).map (Dialgebra.toAssocPart K P).toLinearMap =
      NonAssocAlgebra.lowerPower K (Dialgebra.AssocPart K P) k := by
  have hmul : ∀ I J : Submodule K P,
      (Dialgebra.mulSubmodule K I J).map (Dialgebra.toAssocPart K P).toLinearMap =
        NonAssocAlgebra.mulSubmodule K (I.map (Dialgebra.toAssocPart K P).toLinearMap)
          (J.map (Dialgebra.toAssocPart K P).toLinearMap) := fun I J ↦ by
    have hcircIJ : Dialgebra.circSubmodule K I J = ⊥ :=
      le_bot_iff.mp ((Dialgebra.circSubmodule_mono le_top le_top).trans hcirc.le)
    rw [Dialgebra.mulSubmodule_eq_dotSubmodule_sup_circSubmodule, hcircIJ, sup_bot_eq]
    exact dotSubmodule_map_toAssocPart I J
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · omega
    · rw [Dialgebra.lowerPower_one, NonAssocAlgebra.lowerPower_one, Submodule.map_top,
        LinearEquiv.range]
    · rw [Dialgebra.lowerPower_eq_iSup K P ⊤ (by omega),
        NonAssocAlgebra.lowerPower_eq_iSup K _ (by omega), Submodule.map_iSup]
      refine iSup_congr fun i ↦ ?_
      rw [Submodule.map_iSup]
      refine iSup_congr fun hi ↦ ?_
      simp only [Finset.mem_Ico] at hi
      rw [hmul, ih i (by omega) hi.1, ih (k + 2 - i) (by omega) (by omega)]

private theorem rightPower_map_toAssocPart_of_circ_bot {K : Type*} {P : Type u} [Field K]
    [AddCommGroup P] [Module K P] [Dialgebra K P]
    (hcirc : Dialgebra.circSubmodule K (⊤ : Submodule K P) ⊤ = ⊥) {k : ℕ} (hk : 1 ≤ k) :
    (Dialgebra.rightPower K P ⊤ k).map (Dialgebra.toAssocPart K P).toLinearMap =
      NonAssocAlgebra.rightPower K (Dialgebra.AssocPart K P) k := by
  have hmul : ∀ I J : Submodule K P,
      (Dialgebra.mulSubmodule K I J).map (Dialgebra.toAssocPart K P).toLinearMap =
        NonAssocAlgebra.mulSubmodule K (I.map (Dialgebra.toAssocPart K P).toLinearMap)
          (J.map (Dialgebra.toAssocPart K P).toLinearMap) := fun I J ↦ by
    have hcircIJ : Dialgebra.circSubmodule K I J = ⊥ :=
      le_bot_iff.mp ((Dialgebra.circSubmodule_mono le_top le_top).trans hcirc.le)
    rw [Dialgebra.mulSubmodule_eq_dotSubmodule_sup_circSubmodule, hcircIJ, sup_bot_eq]
    exact dotSubmodule_map_toAssocPart I J
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero =>
    rw [Nat.zero_add, Dialgebra.rightPower_one, NonAssocAlgebra.rightPower_one, Submodule.map_top,
      LinearEquiv.range]
  | succ m ih =>
    rw [Dialgebra.rightPower_succ K P ⊤ (by omega), NonAssocAlgebra.rightPower_succ K _ (by omega),
      hmul, ih, Submodule.map_top, LinearEquiv.range]

private theorem isNilpotent_of_parts_dim (K : Type*) [Field K] [Invertible (2 : K)] :
    ∀ n : ℕ, ∀ (P : Type u) [AddCommGroup P] [Module K P] [Dialgebra K P]
      [TransposedNovikovPoisson K P] [FiniteDimensional K P],
      Module.finrank K P = n →
      NonAssocAlgebra.IsNilpotent K (Dialgebra.AssocPart K P) →
      NonAssocAlgebra.IsNilpotent K (Dialgebra.NovikovPart K P) →
      Dialgebra.IsNilpotent K P ⊤ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P _ _ _ _ _ hdim hA hN
    rcases Nat.eq_zero_or_pos n with rfl | _
    · refine ⟨1, le_rfl, ?_⟩
      rw [Dialgebra.lowerPower_one, eq_bot_iff]
      intro x _
      have htop : (⊤ : Submodule K P) = ⊥ := Submodule.finrank_eq_zero.mp (by simpa using hdim)
      rw [← htop]; exact Submodule.mem_top
    · by_cases hcirc : Dialgebra.circSubmodule K (⊤ : Submodule K P) ⊤ = ⊥
      · rcases hA with ⟨k, hk, hkbot⟩
        refine ⟨k, hk, eq_bot_iff.mpr fun x hx ↦ ?_⟩
        have hm : Dialgebra.toAssocPart K P x ∈
            (Dialgebra.lowerPower K P ⊤ k).map (Dialgebra.toAssocPart K P).toLinearMap :=
          Submodule.mem_map_of_mem hx
        rw [lowerPower_map_toAssocPart_of_circ_bot hcirc hk, hkbot, Submodule.mem_bot] at hm
        rw [Submodule.mem_bot]
        exact (Dialgebra.toAssocPart K P).injective (by simpa using hm)
      · have hcircIdeal : Dialgebra.IsIdeal K (Dialgebra.circSubmodule K (⊤ : Submodule K P) ⊤) :=
          (Dialgebra.isIdeal_top K).circSubmodule (Dialgebra.isIdeal_top K)
        rcases Dialgebra.IsIdeal.exists_isMinimalIdeal_le hcircIdeal hcirc with ⟨B, _, hBmin⟩
        have hBpos : 0 < Module.finrank K B :=
          Nat.pos_of_ne_zero fun h0 ↦ hBmin.2.1 (Submodule.finrank_eq_zero.mp h0)
        have hQlt : Module.finrank K (P ⧸ B) < n := by
          have hsum := Submodule.finrank_quotient_add_finrank B
          omega
        let _ : Dialgebra K (P ⧸ B) := Dialgebra.quotientDialgebra K hBmin.1
        have _ : TransposedNovikovPoisson K (P ⧸ B) :=
          TransposedNovikovPoisson.quotient_transposedNovikovPoisson hBmin.1
        let f := Dialgebra.mkQHom K hBmin.1
        have hf : Function.Surjective f := Submodule.Quotient.mk_surjective B
        have hQA : NonAssocAlgebra.IsNilpotent K (Dialgebra.AssocPart K (P ⧸ B)) :=
          NonAssocAlgebra.IsNilpotent.map_surjective
            (Dialgebra.Hom.toAssocPartHom_surjective hf) hA
        have hQN : NonAssocAlgebra.IsNilpotent K (Dialgebra.NovikovPart K (P ⧸ B)) :=
          NonAssocAlgebra.IsNilpotent.map_surjective
            (Dialgebra.Hom.toNovikovPartHom_surjective hf) hN
        rcases ih (Module.finrank K (P ⧸ B)) hQlt (P ⧸ B) rfl hQA hQN with ⟨m, hm, hmbot⟩
        have hmle : Dialgebra.lowerPower K P ⊤ m ≤ B := by
          have hmap : (Dialgebra.lowerPower K P ⊤ m).map f.toLinearMap = ⊥ := by
            have htop : (⊤ : Submodule K P).map f.toLinearMap = ⊤ :=
              (Submodule.map_top f.toLinearMap).trans (LinearMap.range_eq_top.mpr hf)
            rw [Dialgebra.lowerPower_map_hom K P f ⊤ m, htop, hmbot]
          intro x hx
          have hx' : B.mkQ x ∈ (⊥ : Submodule K (P ⧸ B)) := hmap ▸ Submodule.mem_map_of_mem hx
          rwa [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx'
        have hNa : ∃ k ≥ 1, NonAssocAlgebra.subLowerPower K
            ((⊤ : Submodule K P).map (Dialgebra.toAssocPart K P).toLinearMap) k = ⊥ := by
          rcases hA with ⟨k, hk, hkbot⟩
          have htop : (⊤ : Submodule K P).map (Dialgebra.toAssocPart K P).toLinearMap = ⊤ :=
            (Submodule.map_top _).trans (LinearEquiv.range (Dialgebra.toAssocPart K P))
          exact ⟨k, hk, by rw [htop, NonAssocAlgebra.subLowerPower_top K hk, hkbot]⟩
        have hNn : ∃ k ≥ 1, NonAssocAlgebra.subLowerPower K
            ((⊤ : Submodule K P).map (Dialgebra.toNovikovPart K P).toLinearMap) k = ⊥ := by
          rcases hN with ⟨k, hk, hkbot⟩
          have htop : (⊤ : Submodule K P).map (Dialgebra.toNovikovPart K P).toLinearMap = ⊤ :=
            (Submodule.map_top _).trans (LinearEquiv.range (Dialgebra.toNovikovPart K P))
          exact ⟨k, hk, by rw [htop, NonAssocAlgebra.subLowerPower_top K hk, hkbot]⟩
        have hBann : B ≤ annihilator K (⊤ : Submodule K P) :=
          isMinimalIdeal_le_annihilator hBmin (Dialgebra.isIdeal_top K) hNa hNn
        refine ⟨m + 1, by omega, eq_bot_iff.mpr ?_⟩
        rw [lowerPower_succ_eq (R := K) (P := P) (A := ⊤) hm]
        refine sup_le (sup_le ?_ ?_) ?_
        · rw [Dialgebra.dotSubmodule_le_iff]; intro y _ z hz
          have hzann := hBann (hmle hz) y Submodule.mem_top
          rw [dot_comm (R := K), hzann.1]; exact Submodule.zero_mem _
        · rw [Dialgebra.circSubmodule_le_iff]; intro y _ z hz
          have hzann := hBann (hmle hz) y Submodule.mem_top
          rw [hzann.2.2]; exact Submodule.zero_mem _
        · rw [Dialgebra.circSubmodule_le_iff]; intro z hz y _
          have hzann := hBann (hmle hz) y Submodule.mem_top
          rw [hzann.2.1]; exact Submodule.zero_mem _

/-- A finite-dimensional transposed Novikov–Poisson algebra over a field of characteristic `≠ 2`
is nilpotent iff both `AssocPart K P` and `NovikovPart K P` are nilpotent. -/
theorem isNilpotent_iff_assocPart_and_novikovPart (K P : Type*) [Field K] [Invertible (2 : K)]
    [AddCommGroup P] [Module K P] [Dialgebra K P] [TransposedNovikovPoisson K P]
    [FiniteDimensional K P] :
    NonAssocAlgebra.IsNilpotent K (Dialgebra.AssocPart K P) ∧
      NonAssocAlgebra.IsNilpotent K (Dialgebra.NovikovPart K P) ↔
      Dialgebra.IsNilpotent K P ⊤ :=
  ⟨fun ⟨hA, hN⟩ ↦ isNilpotent_of_parts_dim K (Module.finrank K P) P rfl hA hN,
    fun h ↦ ⟨h.toAssocPart, h.toNovikovPart⟩⟩

private theorem isRightNilpotent_of_parts_dim (K : Type*) [Field K] [Invertible (2 : K)] :
    ∀ n : ℕ, ∀ (P : Type u) [AddCommGroup P] [Module K P] [Dialgebra K P]
      [TransposedNovikovPoisson K P] [FiniteDimensional K P],
      Module.finrank K P = n →
      NonAssocAlgebra.IsNilpotent K (Dialgebra.AssocPart K P) →
      NonAssocAlgebra.IsRightNilpotent K (Dialgebra.NovikovPart K P) →
      Dialgebra.IsRightNilpotent K P ⊤ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P _ _ _ _ _ hdim hA hN
    rcases Nat.eq_zero_or_pos n with rfl | _
    · refine ⟨1, le_rfl, ?_⟩
      rw [Dialgebra.rightPower_one, eq_bot_iff]
      intro x _
      have htop : (⊤ : Submodule K P) = ⊥ := Submodule.finrank_eq_zero.mp (by simpa using hdim)
      rw [← htop]; exact Submodule.mem_top
    · by_cases hcirc : Dialgebra.circSubmodule K (⊤ : Submodule K P) ⊤ = ⊥
      · rcases hA.isRightNilpotent with ⟨k, hk, hkbot⟩
        refine ⟨k, hk, eq_bot_iff.mpr fun x hx ↦ ?_⟩
        have hm : Dialgebra.toAssocPart K P x ∈
            (Dialgebra.rightPower K P ⊤ k).map (Dialgebra.toAssocPart K P).toLinearMap :=
          Submodule.mem_map_of_mem hx
        rw [rightPower_map_toAssocPart_of_circ_bot hcirc hk, hkbot, Submodule.mem_bot] at hm
        rw [Submodule.mem_bot]
        exact (Dialgebra.toAssocPart K P).injective (by simpa using hm)
      · have hcircIdeal : Dialgebra.IsIdeal K (Dialgebra.circSubmodule K (⊤ : Submodule K P) ⊤) :=
          (Dialgebra.isIdeal_top K).circSubmodule (Dialgebra.isIdeal_top K)
        rcases Dialgebra.IsIdeal.exists_isMinimalIdeal_le hcircIdeal hcirc with ⟨B, _, hBmin⟩
        have hBpos : 0 < Module.finrank K B :=
          Nat.pos_of_ne_zero fun h0 ↦ hBmin.2.1 (Submodule.finrank_eq_zero.mp h0)
        have hQlt : Module.finrank K (P ⧸ B) < n := by
          have hsum := Submodule.finrank_quotient_add_finrank B
          omega
        let _ : Dialgebra K (P ⧸ B) := Dialgebra.quotientDialgebra K hBmin.1
        have _ : TransposedNovikovPoisson K (P ⧸ B) :=
          TransposedNovikovPoisson.quotient_transposedNovikovPoisson hBmin.1
        let f := Dialgebra.mkQHom K hBmin.1
        have hf : Function.Surjective f := Submodule.Quotient.mk_surjective B
        have hQA : NonAssocAlgebra.IsNilpotent K (Dialgebra.AssocPart K (P ⧸ B)) :=
          NonAssocAlgebra.IsNilpotent.map_surjective
            (Dialgebra.Hom.toAssocPartHom_surjective hf) hA
        have hQN : NonAssocAlgebra.IsRightNilpotent K (Dialgebra.NovikovPart K (P ⧸ B)) :=
          NonAssocAlgebra.IsRightNilpotent.map_surjective
            (Dialgebra.Hom.toNovikovPartHom_surjective hf) hN
        rcases ih (Module.finrank K (P ⧸ B)) hQlt (P ⧸ B) rfl hQA hQN with ⟨m, hm, hmbot⟩
        have hmle : Dialgebra.rightPower K P ⊤ m ≤ B := by
          have hmap : (Dialgebra.rightPower K P ⊤ m).map f.toLinearMap = ⊥ := by
            have htop : (⊤ : Submodule K P).map f.toLinearMap = ⊤ :=
              (Submodule.map_top f.toLinearMap).trans (LinearMap.range_eq_top.mpr hf)
            rw [Dialgebra.rightPower_map_hom K P f ⊤ m, htop, hmbot]
          intro x hx
          have hx' : B.mkQ x ∈ (⊥ : Submodule K (P ⧸ B)) := hmap ▸ Submodule.mem_map_of_mem hx
          rwa [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx'
        have hNa : ∃ k ≥ 1, NonAssocAlgebra.subLowerPower K
            ((⊤ : Submodule K P).map (Dialgebra.toAssocPart K P).toLinearMap) k = ⊥ := by
          rcases hA with ⟨k, hk, hkbot⟩
          have htop : (⊤ : Submodule K P).map (Dialgebra.toAssocPart K P).toLinearMap = ⊤ :=
            (Submodule.map_top _).trans (LinearEquiv.range (Dialgebra.toAssocPart K P))
          exact ⟨k, hk, by rw [htop, NonAssocAlgebra.subLowerPower_top K hk, hkbot]⟩
        have hNn : ∃ k ≥ 1, NonAssocAlgebra.subRightPower K
            ((⊤ : Submodule K P).map (Dialgebra.toNovikovPart K P).toLinearMap) k = ⊥ := by
          rcases hN with ⟨k, hk, hkbot⟩
          have htop : (⊤ : Submodule K P).map (Dialgebra.toNovikovPart K P).toLinearMap = ⊤ :=
            (Submodule.map_top _).trans (LinearEquiv.range (Dialgebra.toNovikovPart K P))
          exact ⟨k, hk, by rw [htop, NonAssocAlgebra.subRightPower_top K k, hkbot]⟩
        have hBlann : B ≤ leftAnnihilator K (⊤ : Submodule K P) :=
          isMinimalIdeal_le_leftAnnihilator hBmin (Dialgebra.isIdeal_top K) hNa hNn
        refine ⟨m + 1, by omega, eq_bot_iff.mpr ?_⟩
        rw [Dialgebra.rightPower_succ K P ⊤ hm, Dialgebra.mulSubmodule_le_iff]
        intro z hz y _
        have hzann := hBlann (hmle hz) y Submodule.mem_top
        exact ⟨by rw [hzann.1]; exact Submodule.zero_mem _,
          by rw [hzann.2]; exact Submodule.zero_mem _⟩

/-- A finite-dimensional transposed Novikov–Poisson algebra over a field of characteristic `≠ 2`
is right nilpotent iff `AssocPart K P` is nilpotent and `NovikovPart K P` is right nilpotent. -/
theorem isRightNilpotent_iff_assocPart_and_novikovPart (K P : Type*) [Field K] [Invertible (2 : K)]
    [AddCommGroup P] [Module K P] [Dialgebra K P] [TransposedNovikovPoisson K P]
    [FiniteDimensional K P] :
    NonAssocAlgebra.IsNilpotent K (Dialgebra.AssocPart K P) ∧
      NonAssocAlgebra.IsRightNilpotent K (Dialgebra.NovikovPart K P) ↔
      Dialgebra.IsRightNilpotent K P ⊤ :=
  ⟨fun ⟨hA, hN⟩ ↦ isRightNilpotent_of_parts_dim K (Module.finrank K P) P rfl hA hN,
    fun h ↦
      ⟨(NonAssocAlgebra.isSolvable_iff_isNilpotent_of_assoc K (A := Dialgebra.AssocPart K P)).mp
          h.isSolvable.toAssocPart,
        h.toNovikovPart⟩⟩

end EngelTheorems

section NilpotentRadical
variable {K P : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup P] [Module K P]
  [Dialgebra K P] [TransposedNovikovPoisson K P] [FiniteDimensional K P]

private theorem isNilpotent_subalgebra_of_parts {A : Submodule K P}
    (hA : Dialgebra.IsSubalgebra K A)
    (hAa : ∃ k ≥ 1,
      NonAssocAlgebra.subLowerPower K (A.map (Dialgebra.toAssocPart K P).toLinearMap) k = ⊥)
    (hAn : ∃ k ≥ 1,
      NonAssocAlgebra.subLowerPower K (A.map (Dialgebra.toNovikovPart K P).toLinearMap) k = ⊥) :
    Dialgebra.IsNilpotent K P A := by
  let _ := Dialgebra.subalgebraDialgebra K hA
  have _ : TransposedNovikovPoisson K A := subalgebra_transposedNovikovPoisson hA
  have hAA : NonAssocAlgebra.IsNilpotent K (Dialgebra.AssocPart K A) :=
    (isNilpotent_assocPart_subalgebra_iff hA).mpr hAa
  have hAN : NonAssocAlgebra.IsNilpotent K (Dialgebra.NovikovPart K A) :=
    (isNilpotent_novikovPart_subalgebra_iff hA).mpr hAn
  have hAt : Dialgebra.IsNilpotent K A ⊤ :=
    (isNilpotent_iff_assocPart_and_novikovPart K A).mp ⟨hAA, hAN⟩
  exact (isNilpotent_dialgebra_subalgebra_iff hA).mp hAt

private theorem isNilpotent_ideal_sup {I J : Submodule K P}
    (hI : Dialgebra.IsIdeal K I) (hJ : Dialgebra.IsIdeal K J)
    (hInil : Dialgebra.IsNilpotent K P I) (hJnil : Dialgebra.IsNilpotent K P J) :
    Dialgebra.IsNilpotent K P (I ⊔ J) := by
  rcases hInil with ⟨a, ha, hIa⟩
  rcases hJnil with ⟨b, hb, hJb⟩
  have hsupAa : NonAssocAlgebra.subLowerPower K
      ((I ⊔ J).map (Dialgebra.toAssocPart K P).toLinearMap) (a + b - 1) = ⊥ := by
    rw [Submodule.map_sup]
    exact NonAssocAlgebra.isNilpotent_sup_of_assoc K hI.toAssocPart hJ.toAssocPart ha hb
      (Dialgebra.subLowerPower_assocPart_eq_bot_of_lowerPower K P hIa)
      (Dialgebra.subLowerPower_assocPart_eq_bot_of_lowerPower K P hJb)
  have hsupAn : NonAssocAlgebra.subLowerPower K
      ((I ⊔ J).map (Dialgebra.toNovikovPart K P).toLinearMap) (a + b - 1) = ⊥ := by
    rw [Submodule.map_sup]
    exact LeftNovikovAlgebra.isNilpotent_sup hI.toNovikovPart hJ.toNovikovPart ha hb
      (Dialgebra.subLowerPower_novikovPart_eq_bot_of_lowerPower K P hIa)
      (Dialgebra.subLowerPower_novikovPart_eq_bot_of_lowerPower K P hJb)
  exact isNilpotent_subalgebra_of_parts (Dialgebra.IsIdeal.sup K hI hJ).isSubalgebra
    ⟨a + b - 1, by omega, hsupAa⟩ ⟨a + b - 1, by omega, hsupAn⟩

variable (K P) in
/-- Every finite-dimensional transposed Novikov–Poisson algebra over a field of characteristic `≠ 2`
possesses a unique greatest nilpotent ideal. -/
theorem exists_greatest_nilpotent_ideal :
    ∃ M : Submodule K P, Dialgebra.IsIdeal K M ∧ Dialgebra.IsNilpotent K P M ∧
      ∀ I : Submodule K P, Dialgebra.IsIdeal K I → Dialgebra.IsNilpotent K P I → I ≤ M := by
  let S : Set (Submodule K P) := {I | Dialgebra.IsIdeal K I ∧ Dialgebra.IsNilpotent K P I}
  let F : Set ℕ := (fun I : Submodule K P ↦ Module.finrank K I) '' S
  have hbot : (⊥ : Submodule K P) ∈ S :=
    ⟨Dialgebra.isIdeal_bot K, 1, le_rfl, Dialgebra.lowerPower_one K P ⊥⟩
  have hFne : F.Nonempty := ⟨_, ⊥, hbot, rfl⟩
  have hFbd : BddAbove F := ⟨Module.finrank K P, fun _ ⟨I, _, hEq⟩ ↦ hEq ▸ Submodule.finrank_le I⟩
  rcases Nat.sSup_mem hFne hFbd with ⟨M, ⟨hMideal, hMnil⟩, hMrank⟩
  refine ⟨M, hMideal, hMnil, fun I hIideal hInil ↦ ?_⟩
  have hsup : M ⊔ I ∈ S :=
    ⟨Dialgebra.IsIdeal.sup K hMideal hIideal, isNilpotent_ideal_sup hMideal hIideal hMnil hInil⟩
  have hle : Module.finrank K ↥(M ⊔ I) ≤ Module.finrank K ↥M := by
    have hMrank' : Module.finrank K ↥M = sSup F := hMrank
    rw [hMrank']; exact le_csSup hFbd ⟨M ⊔ I, hsup, rfl⟩
  have heq : Module.finrank K ↥M = Module.finrank K ↥(M ⊔ I) :=
    le_antisymm (Submodule.finrank_mono (le_sup_left : M ≤ M ⊔ I)) hle
  exact (le_sup_right : I ≤ M ⊔ I).trans (Submodule.eq_of_le_of_finrank_eq le_sup_left heq).ge

variable (K P) in
/-- The nilpotent radical `Nil(P)` (the greatest nilpotent ideal) of a finite-dimensional
transposed Novikov–Poisson algebra. -/
noncomputable def nilpotentRadical : Submodule K P :=
  Classical.choose (exists_greatest_nilpotent_ideal K P)

variable (K P) in
/-- The associative nilpotent radical `Nil_A(P)` viewed as a submodule of `P`. -/
noncomputable def assocNilpotentRadical : Submodule K P :=
  (NonAssocAlgebra.assocNilpotentRadical K (Dialgebra.AssocPart K P)).map
    (Dialgebra.toAssocPart K P).symm.toLinearMap

variable (K P) in
/-- The Novikov nilpotent radical `Nil_N(P)` viewed as a submodule of `P`. -/
noncomputable def novikovNilpotentRadical : Submodule K P :=
  (LeftNovikovAlgebra.nilpotentRadical K (Dialgebra.NovikovPart K P)).map
    (Dialgebra.toNovikovPart K P).symm.toLinearMap

variable (K P) in
theorem nilpotentRadical_isIdeal : Dialgebra.IsIdeal K (nilpotentRadical K P) :=
  (Classical.choose_spec (exists_greatest_nilpotent_ideal K P)).1

variable (K P) in
theorem nilpotentRadical_isNilpotent : Dialgebra.IsNilpotent K P (nilpotentRadical K P) :=
  (Classical.choose_spec (exists_greatest_nilpotent_ideal K P)).2.1

variable (K P) in
theorem le_nilpotentRadical {I : Submodule K P} (hI : Dialgebra.IsIdeal K I)
    (hnil : Dialgebra.IsNilpotent K P I) : I ≤ nilpotentRadical K P :=
  (Classical.choose_spec (exists_greatest_nilpotent_ideal K P)).2.2 I hI hnil

variable (K P) in
theorem nilpotentRadical_eq_sSup :
    nilpotentRadical K P =
      sSup {I : Submodule K P | Dialgebra.IsIdeal K I ∧ Dialgebra.IsNilpotent K P I} :=
  le_antisymm
    (le_sSup ⟨nilpotentRadical_isIdeal K P, nilpotentRadical_isNilpotent K P⟩)
    (sSup_le fun _ ⟨hI, hnil⟩ ↦ le_nilpotentRadical K P hI hnil)

omit [Invertible (2 : K)] in
@[simp, grind =] theorem mem_assocNilpotentRadical_iff (x : P) :
    x ∈ assocNilpotentRadical K P ↔
      Dialgebra.toAssocPart K P x ∈
        NonAssocAlgebra.assocNilpotentRadical K (Dialgebra.AssocPart K P) := by
  simp only [assocNilpotentRadical, Submodule.mem_map, LinearEquiv.toLinearMap_eq_ofClass]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨Dialgebra.toAssocPart K P x, hx, rfl⟩⟩

omit [Invertible (2 : K)] in
@[simp, grind =] theorem mem_novikovNilpotentRadical_iff (x : P) :
    x ∈ novikovNilpotentRadical K P ↔
      Dialgebra.toNovikovPart K P x ∈
        LeftNovikovAlgebra.nilpotentRadical K (Dialgebra.NovikovPart K P) := by
  simp only [novikovNilpotentRadical, Submodule.mem_map, LinearEquiv.toLinearMap_eq_ofClass]
  exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨Dialgebra.toNovikovPart K P x, hx, rfl⟩⟩

end NilpotentRadical

/-! ### 4. Solvability via underlying parts and radical coincidence -/

section SolvabilityAndRadicals

/-- Equivalence of right nilpotency, nilpotency of the square, and solvability for the underlying
left Novikov algebra `Dialgebra.NovikovPart R P`. -/
theorem novikovPart_nilpotent_solvable_tfae (R P : Type*) [CommRing R] [AddCommGroup P]
    [Module R P] [Dialgebra R P] [TransposedNovikovPoisson R P] :
    List.TFAE
      [NonAssocAlgebra.IsRightNilpotent R (Dialgebra.NovikovPart R P),
       (∃ k ≥ 1, NonAssocAlgebra.subLowerPower R
         (NonAssocAlgebra.squareSubmodule R (Dialgebra.NovikovPart R P)) k = ⊥),
       NonAssocAlgebra.IsSolvable R (Dialgebra.NovikovPart R P)] :=
  LeftNovikovAlgebra.nilpotent_solvable_tfae R (Dialgebra.NovikovPart R P)

/-- A finite-dimensional transposed Novikov–Poisson algebra over a field of characteristic `≠ 2`
is solvable iff both `AssocPart K P` and `NovikovPart K P` are solvable. -/
theorem isSolvable_iff_assocPart_and_novikovPart (K P : Type*) [Field K] [Invertible (2 : K)]
    [AddCommGroup P] [Module K P] [Dialgebra K P] [TransposedNovikovPoisson K P]
    [FiniteDimensional K P] :
    Dialgebra.IsSolvable K P ⊤ ↔
      NonAssocAlgebra.IsSolvable K (Dialgebra.AssocPart K P) ∧
        NonAssocAlgebra.IsSolvable K (Dialgebra.NovikovPart K P) := by
  refine ⟨fun h ↦ ⟨h.toAssocPart, h.toNovikovPart⟩, fun ⟨hAsol, hNsol⟩ ↦ ?_⟩
  have hAnil : NonAssocAlgebra.IsNilpotent K (Dialgebra.AssocPart K P) :=
    (NonAssocAlgebra.isSolvable_iff_isNilpotent_of_assoc K (A := Dialgebra.AssocPart K P)).mp hAsol
  have hNrnil : NonAssocAlgebra.IsRightNilpotent K (Dialgebra.NovikovPart K P) :=
    ((novikovPart_nilpotent_solvable_tfae K P).out 3 1).mp hNsol
  have hrnil : Dialgebra.IsRightNilpotent K P ⊤ :=
    (isRightNilpotent_iff_assocPart_and_novikovPart K P).mp ⟨hAnil, hNrnil⟩
  exact hrnil.isSolvable

/-- In a finite-dimensional solvable transposed Novikov–Poisson algebra over a field of
characteristic `≠ 2`, the nilpotent radical coincides with the Novikov nilpotent radical. -/
theorem nilpotentRadical_eq_novikovNilpotentRadical {K P : Type*} [Field K] [Invertible (2 : K)]
    [AddCommGroup P] [Module K P] [Dialgebra K P] [TransposedNovikovPoisson K P]
    [FiniteDimensional K P] (hsol : Dialgebra.IsSolvable K P ⊤) :
    nilpotentRadical K P = novikovNilpotentRadical K P := by
  let N := novikovNilpotentRadical K P
  have hle : nilpotentRadical K P ≤ N := by
    rcases nilpotentRadical_isNilpotent K P with ⟨k, hk, hbot⟩
    have hNid : NonAssocAlgebra.IsTwoSidedIdealSubmodule K
        ((nilpotentRadical K P).map (Dialgebra.toNovikovPart K P).toLinearMap) :=
      (nilpotentRadical_isIdeal K P).toNovikovPart
    have hNnil : ∃ m ≥ 1, NonAssocAlgebra.subLowerPower K
        ((nilpotentRadical K P).map (Dialgebra.toNovikovPart K P).toLinearMap) m = ⊥ :=
      ⟨k, hk, Dialgebra.subLowerPower_novikovPart_eq_bot_of_lowerPower K P hbot⟩
    have hsub := LeftNovikovAlgebra.le_nilpotentRadical K (Dialgebra.NovikovPart K P) hNid hNnil
    intro x hx
    exact (mem_novikovNilpotentRadical_iff x).mpr (hsub (Submodule.mem_map_of_mem hx))
  have hsq : Dialgebra.mulSubmodule K (⊤ : Submodule K P) ⊤ ≤ nilpotentRadical K P := by
    have hsqNil : Dialgebra.IsNilpotent K P (Dialgebra.mulSubmodule K ⊤ ⊤) :=
      ((rightNilpotent_nilpotentSquare_solvable_tfae K P).out 3 2).mp hsol
    have hsqId : Dialgebra.IsIdeal K (Dialgebra.mulSubmodule K (⊤ : Submodule K P) ⊤) :=
      (Dialgebra.isIdeal_top K).mulSubmodule (Dialgebra.isIdeal_top K)
    exact le_nilpotentRadical K P hsqId hsqNil
  have hNideal : Dialgebra.IsIdeal K N := by
    have hNovId := LeftNovikovAlgebra.nilpotentRadical_isTwoSidedIdeal K (Dialgebra.NovikovPart K P)
    intro x hx y
    have hxy : x ⋆[K] y ∈ N := hle (hsq (Dialgebra.dotMul_mem_mulSubmodule
      (Submodule.mem_top : x ∈ ⊤) Submodule.mem_top))
    have hyx : y ⋆[K] x ∈ N := by rw [dot_comm (R := K)]; exact hxy
    have hxN : Dialgebra.toNovikovPart K P x ∈
        LeftNovikovAlgebra.nilpotentRadical K (Dialgebra.NovikovPart K P) :=
      (mem_novikovNilpotentRadical_iff x).mp hx
    have hcirc1 : x ⋄[K] y ∈ N := (mem_novikovNilpotentRadical_iff (x ⋄[K] y)).mpr
      (hNovId.2 _ hxN (Dialgebra.toNovikovPart K P y))
    have hcirc2 : y ⋄[K] x ∈ N := (mem_novikovNilpotentRadical_iff (y ⋄[K] x)).mpr
      (hNovId.1 (Dialgebra.toNovikovPart K P y) _ hxN)
    exact ⟨hxy, hyx, hcirc1, hcirc2⟩
  have hNnil : Dialgebra.IsNilpotent K P N := by
    have hAsol : NonAssocAlgebra.IsSolvable K (Dialgebra.AssocPart K P) :=
      ((isSolvable_iff_assocPart_and_novikovPart K P).mp hsol).1
    rcases (NonAssocAlgebra.isSolvable_iff_isNilpotent_of_assoc K
      (A := Dialgebra.AssocPart K P)).mp hAsol with ⟨k, hk, hkbot⟩
    have hAa : NonAssocAlgebra.subLowerPower K
        (N.map (Dialgebra.toAssocPart K P).toLinearMap) k = ⊥ := by
      refine le_bot_iff.mp (hkbot ▸ ?_)
      rw [← NonAssocAlgebra.subLowerPower_top K hk]
      exact NonAssocAlgebra.subLowerPower_mono K le_top k
    have hNmap : N.map (Dialgebra.toNovikovPart K P).toLinearMap =
        LeftNovikovAlgebra.nilpotentRadical K (Dialgebra.NovikovPart K P) := by
      ext z
      simp only [Submodule.mem_map, LinearEquiv.toLinearMap_eq_ofClass,
        mem_novikovNilpotentRadical_iff, N]
      exact ⟨fun ⟨a, ha, haz⟩ ↦ haz ▸ ha, fun hz ↦ ⟨z.val, hz, rfl⟩⟩
    have hAn : ∃ m ≥ 1, NonAssocAlgebra.subLowerPower K
        (N.map (Dialgebra.toNovikovPart K P).toLinearMap) m = ⊥ := by
      rw [hNmap]
      exact LeftNovikovAlgebra.nilpotentRadical_isNilpotent K (Dialgebra.NovikovPart K P)
    exact isNilpotent_subalgebra_of_parts hNideal.isSubalgebra ⟨k, hk, hAa⟩ hAn
  exact le_antisymm hle (le_nilpotentRadical K P hNideal hNnil)

end SolvabilityAndRadicals

end TransposedNovikovPoisson

end Papers.arxiv_2607_00323
