module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Jinlong Tang, Guoce Xin, Chen
   Zhang, "Counterexamples to the Minimum Period Conjecture for Restricted Partition Functions",
   arXiv:2608.02085, https://arxiv.org/abs/2608.02085. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.QuasiPolynomial
public import Papers.arxiv_2608_02085.FourierPeriod

/-!
# Degree-Bounded Quasi-Polynomials and Periodic Coefficient Expansions

This module formalizes Section 1.1 of Feihu Liu, Jinlong Tang, Guoce Xin, and Chen Zhang,
*Counterexamples to the Minimum Period Conjecture for Restricted Partition Functions*
(`PeriodCollapseBeck5.tex`, `arXiv:2608.02085`):

1. **Constituent representation over `ℂ` (`IsQuasiPolynomialOfDegLe`, `quasiPolyDegree`)**:
   degree-bounded quasi-polynomials via constituent polynomials of degree at most `d`,
   period-independence of the supremum constituent degree (`constituent_sup_degree_eq`), and the
   canonical degree `quasiPolyDegree`.
2. **Periodic-coefficient polynomial expansion (`quasiPolyCoeff`)**: equivalence between
   `IsQuasiPolynomialOfDegLe d q` and expansions `∑_{j=0}^d w_j(k) k^j` with periodic
   coefficient functions `w_j : ℤ → ℂ`, uniqueness of the periodic coefficients
   `w_j`, exact degree detection, and canonical coefficient extraction `quasiPolyCoeff`.

## Main declarations

* `Papers.arxiv_2608_02085.IsQuasiPolynomialOfDegLe`, `isQuasiPolynomialOfDegLe_def`,
  `isQuasiPolynomialOfDegLe_iff`, `IsQuasiPolynomialOfDegLe.isQuasiPolynomial`: degree-bounded
  quasi-polynomials over `ℂ`.
* `Papers.arxiv_2608_02085.constituent_sup_degree_eq`, `quasiPolyDegree`,
  `quasiPolyDegree_def`, `quasiPolyDegree_eq_sup_degree`: period-independence of constituent
  degrees and canonical quasi-polynomial degree.
* `Papers.arxiv_2608_02085.isQuasiPolynomialOfDegLe_iff_exists_periodic`,
  `periodicCoeff_unique`, `quasiPolyDegree_eq_of_periodic`: periodic-coefficient polynomial
  expansions and coefficient uniqueness.
* `Papers.arxiv_2608_02085.quasiPolyCoeff`, `quasiPolyCoeff_def`,
  `isPeriodicZ_quasiPolyCoeff`, `sum_quasiPolyCoeff_mul_pow_eq`,
  `quasiPolyCoeff_eq_of_expansion`: canonical periodic coefficient extraction and API.

## Source correspondence

Corresponds to `PeriodCollapseBeck5.tex` (Section 1.1, lines
144–162):
* Section 1.1: `IsQuasiPolynomialOfDegLe`, `constituent_sup_degree_eq`, `quasiPolyDegree`,
  `isQuasiPolynomialOfDegLe_iff_exists_periodic`, `periodicCoeff_unique`,
  `quasiPolyDegree_eq_of_periodic`, `quasiPolyCoeff`, `isPeriodicZ_quasiPolyCoeff`,
  `sum_quasiPolyCoeff_mul_pow_eq`, `quasiPolyCoeff_eq_of_expansion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_02085

open scoped Finset
open Polynomial Function

/-- A sequence `q : ℕ → ℂ` is a quasi-polynomial of degree at most `d` if there exists a positive
period `N` and constituent polynomials `P : Fin N → ℂ[X]` of degree at most `d` representing `q`. -/
def IsQuasiPolynomialOfDegLe (d : ℕ) (q : ℕ → ℂ) : Prop :=
  ∃ (N : ℕ) (hN : 0 < N) (P : Fin N → ℂ[X]),
    (∀ r : Fin N, (P r).degree ≤ (d : WithBot ℕ)) ∧
      ∀ k : ℕ, q k = (P ⟨k % N, Nat.mod_lt k hN⟩).eval (k : ℂ)

/-- Definitional equality for `IsQuasiPolynomialOfDegLe`. -/
theorem isQuasiPolynomialOfDegLe_def (d : ℕ) (q : ℕ → ℂ) :
    IsQuasiPolynomialOfDegLe d q =
      (∃ (N : ℕ) (hN : 0 < N) (P : Fin N → ℂ[X]),
        (∀ r : Fin N, (P r).degree ≤ (d : WithBot ℕ)) ∧
          ∀ k : ℕ, q k = (P ⟨k % N, Nat.mod_lt k hN⟩).eval (k : ℂ)) :=
  rfl

/-- Characterization of `IsQuasiPolynomialOfDegLe`. -/
@[simp, grind =]
theorem isQuasiPolynomialOfDegLe_iff (d : ℕ) (q : ℕ → ℂ) :
    IsQuasiPolynomialOfDegLe d q ↔
      ∃ (N : ℕ) (hN : 0 < N) (P : Fin N → ℂ[X]),
        (∀ r : Fin N, (P r).degree ≤ (d : WithBot ℕ)) ∧
          ∀ k : ℕ, q k = (P ⟨k % N, Nat.mod_lt k hN⟩).eval (k : ℂ) :=
  Iff.rfl

/-- Every degree-bounded quasi-polynomial is a quasi-polynomial in the sense of
`IsQuasiPolynomial`. -/
theorem IsQuasiPolynomialOfDegLe.isQuasiPolynomial {d : ℕ} {q : ℕ → ℂ}
    (hq : IsQuasiPolynomialOfDegLe d q) : IsQuasiPolynomial ℂ q :=
  let ⟨N, hN, P, _, hP⟩ := hq
  ⟨N, hN, P, hP⟩

private lemma sup_degree_mod_lift {N T : ℕ} (hN : 0 < N) (hT : 0 < T) (hdvd : N ∣ T)
    (P : Fin N → ℂ[X]) :
    Finset.univ.sup (fun r : Fin T ↦ (P ⟨r.val % N, Nat.mod_lt _ hN⟩).degree) =
      Finset.univ.sup (fun r : Fin N ↦ (P r).degree) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun r _ ↦ ?_
    exact Finset.le_sup (f := fun s : Fin N ↦ (P s).degree)
      (Finset.mem_univ (⟨r.val % N, Nat.mod_lt _ hN⟩ : Fin N))
  · refine Finset.sup_le fun s _ ↦ ?_
    have hNT : N ≤ T := Nat.le_of_dvd hT hdvd
    let r : Fin T := ⟨s.val, lt_of_lt_of_le s.isLt hNT⟩
    have hrs : (⟨r.val % N, Nat.mod_lt _ hN⟩ : Fin N) = s :=
      Fin.ext (Nat.mod_eq_of_lt s.isLt)
    have hle := Finset.le_sup
      (f := fun t : Fin T ↦ (P ⟨t.val % N, Nat.mod_lt _ hN⟩).degree) (Finset.mem_univ r)
    simpa only [hrs] using hle

/-- If `P : Fin N₁ → ℂ[X]` and `Q : Fin N₂ → ℂ[X]` (`N₁, N₂ > 0`) both represent `q : ℕ → ℂ` as
quasi-polynomial constituents, then their supremum degrees agree. -/
theorem constituent_sup_degree_eq {N₁ N₂ : ℕ} {q : ℕ → ℂ}
    (hN₁ : 0 < N₁) (P : Fin N₁ → ℂ[X])
    (hN₂ : 0 < N₂) (Q : Fin N₂ → ℂ[X])
    (hP : ∀ k : ℕ, q k = (P ⟨k % N₁, Nat.mod_lt k hN₁⟩).eval (k : ℂ))
    (hQ : ∀ k : ℕ, q k = (Q ⟨k % N₂, Nat.mod_lt k hN₂⟩).eval (k : ℂ)) :
    Finset.univ.sup (fun r ↦ (P r).degree) = Finset.univ.sup (fun r ↦ (Q r).degree) := by
  have hT : 0 < N₁ * N₂ := Nat.mul_pos hN₁ hN₂
  let P' : Fin (N₁ * N₂) → ℂ[X] := fun r ↦ P ⟨r.val % N₁, Nat.mod_lt _ hN₁⟩
  let Q' : Fin (N₁ * N₂) → ℂ[X] := fun r ↦ Q ⟨r.val % N₂, Nat.mod_lt _ hN₂⟩
  have heq : P' = Q' := EventuallyIsQuasiPolynomialOfPeriod.unique_constituents (N₁ := 0) (N₂ := 0)
    hT P' Q'
    (fun k _ ↦ by
      simpa only [P', Nat.mod_mod_of_dvd k (dvd_mul_right N₁ N₂)] using hP k)
    (fun k _ ↦ by
      simpa only [Q', Nat.mod_mod_of_dvd k (dvd_mul_left N₂ N₁)] using hQ k)
  rw [← sup_degree_mod_lift hN₁ hT (dvd_mul_right N₁ N₂) P,
    ← sup_degree_mod_lift hN₂ hT (dvd_mul_left N₂ N₁) Q]
  exact congrArg (fun F : Fin (N₁ * N₂) → ℂ[X] ↦ Finset.univ.sup fun r ↦ (F r).degree) heq

/-- The degree of a quasi-polynomial `q : ℕ → ℂ`, defined as the supremum of the degrees of its
constituents (defaulting to `⊥` if `q` is not a quasi-polynomial). -/
noncomputable def quasiPolyDegree (q : ℕ → ℂ) : WithBot ℕ := by
  classical
  exact if h : IsQuasiPolynomial ℂ q then
    Finset.univ.sup fun r : Fin (Classical.choose h) ↦
      ((Classical.choose (Classical.choose_spec h).2) r).degree
  else ⊥

/-- Definitional formula for `quasiPolyDegree`. -/
theorem quasiPolyDegree_def (q : ℕ → ℂ) :
    quasiPolyDegree q =
      by classical
         exact if h : IsQuasiPolynomial ℂ q then
           Finset.univ.sup fun r : Fin (Classical.choose h) ↦
             ((Classical.choose (Classical.choose_spec h).2) r).degree
         else ⊥ :=
  rfl

/-- `quasiPolyDegree q` equals the supremum degree of any constituent family representing `q` with
positive period `N`. -/
theorem quasiPolyDegree_eq_sup_degree {N : ℕ} {q : ℕ → ℂ} (hN : 0 < N) (P : Fin N → ℂ[X])
    (hP : ∀ k : ℕ, q k = (P ⟨k % N, Nat.mod_lt k hN⟩).eval (k : ℂ)) :
    quasiPolyDegree q = Finset.univ.sup (fun r ↦ (P r).degree) := by
  have hq : IsQuasiPolynomial ℂ q := ⟨N, hN, P, hP⟩
  classical
  rw [quasiPolyDegree_def, dite_eq_left hq]
  exact constituent_sup_degree_eq (Classical.choose_spec hq).1
    (Classical.choose (Classical.choose_spec hq).2) hN P
    (Classical.choose_spec (Classical.choose_spec hq).2) hP

private lemma int_mod_natAbs_lt {N : ℕ} (hN : 0 < N) (k : ℤ) :
    (k % (N : ℤ)).natAbs < N := by
  have hN_int : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  have hnn : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k hN_int.ne'
  have hlt : k % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos k hN_int
  omega

private lemma periodic_natCast_of_periodic_of_dvd {w : ℤ → ℂ} {T N : ℕ}
    (hT : Periodic w (T : ℤ)) (hdvd : T ∣ N) :
    Periodic w (N : ℤ) := by
  obtain ⟨m, rfl⟩ := hdvd
  intro k
  rw [Nat.cast_mul, mul_comm (T : ℤ) (m : ℤ)]
  exact hT.int_mul (m : ℤ) k

private lemma eval_eq_of_periodic_expansion {d N : ℕ} (w : ℕ → ℤ → ℂ)
    (hw : ∀ j ≤ d, Periodic (w j) (N : ℤ)) (k : ℕ) :
    (∑ j ∈ Finset.range (d + 1),
        Polynomial.C (w j (((k % N : ℕ) : ℤ))) * Polynomial.X ^ j).eval (k : ℂ) =
      ∑ j ∈ Finset.range (d + 1), w j (k : ℤ) * (k : ℂ) ^ j := by
  simp only [Polynomial.eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hper := hw j hjd
  have hk_eq : (k : ℤ) = ((k % N : ℕ) : ℤ) + ((k / N : ℕ) : ℤ) * (N : ℤ) := by
    have hdiv := Nat.div_add_mod k N
    have hdivZ : ((k / N : ℕ) : ℤ) * (N : ℤ) + ((k % N : ℕ) : ℤ) = (k : ℤ) := by
      exact_mod_cast (by simpa [mul_comm] using hdiv)
    linarith
  have hw_eq : w j (k : ℤ) = w j ((k % N : ℕ) : ℤ) := by
    conv_lhs => rw [hk_eq]
    exact hper.int_mul (k / N : ℕ) _
  rw [hw_eq]

private lemma coeff_poly_of_periodic {d : ℕ} (c : ℕ → ℂ) {j : ℕ} (hj : j ≤ d) :
    (∑ i ∈ Finset.range (d + 1), Polynomial.C (c i) * Polynomial.X ^ i).coeff j = c j := by
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]

private lemma degree_poly_of_periodic_le (d : ℕ) (c : ℕ → ℂ) :
    (∑ j ∈ Finset.range (d + 1), Polynomial.C (c j) * Polynomial.X ^ j).degree ≤
      (d : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans ?_
  refine Finset.sup_le fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact (Polynomial.degree_C_mul_X_pow_le j (c j)).trans (WithBot.coe_le_coe.mpr hjd)

/-- A sequence `q : ℕ → ℂ` is a quasi-polynomial of degree at most `d` if and only if there exist
periodic functions `w 0, …, w d : ℤ → ℂ` such that
`q k = ∑ j ∈ Finset.range (d + 1), w j k * (k : ℂ) ^ j` for all `k : ℕ`. -/
theorem isQuasiPolynomialOfDegLe_iff_exists_periodic (d : ℕ) (q : ℕ → ℂ) :
    IsQuasiPolynomialOfDegLe d q ↔
      ∃ w : ℕ → ℤ → ℂ, (∀ j ≤ d, IsPeriodicZ (w j)) ∧
        ∀ k : ℕ, q k = ∑ j ∈ Finset.range (d + 1), w j (k : ℤ) * (k : ℂ) ^ j := by
  constructor
  · rintro ⟨N, hN, P, hdeg, hP⟩
    let w : ℕ → ℤ → ℂ := fun j k ↦ (P ⟨(k % (N : ℤ)).natAbs, int_mod_natAbs_lt hN k⟩).coeff j
    refine ⟨w, fun j _ ↦ ⟨N, hN, fun k ↦ ?_⟩, fun k ↦ ?_⟩
    · simp only [w, Int.add_emod_right]
    · have hk_mod : (⟨((k : ℤ) % (N : ℤ)).natAbs, int_mod_natAbs_lt hN k⟩ : Fin N) =
          ⟨k % N, Nat.mod_lt k hN⟩ := Fin.ext (by
        change ((k : ℤ) % (N : ℤ)).natAbs = k % N
        have hcast : ((k : ℤ) % (N : ℤ)) = ((k % N : ℕ) : ℤ) := rfl
        rw [hcast, Int.natAbs_natCast])
      have hnat : (P ⟨k % N, Nat.mod_lt k hN⟩).natDegree < d + 1 := by
        by_cases hp : P ⟨k % N, Nat.mod_lt k hN⟩ = 0
        · simp [hp]
        · have hle := Polynomial.natDegree_le_of_degree_le (hdeg ⟨k % N, Nat.mod_lt k hN⟩)
          omega
      rw [hP k, Polynomial.eval_eq_sum_range' hnat]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [w, hk_mod]
  · rintro ⟨w, hw_per, hq⟩
    let N : ℕ := ∏ j ∈ Finset.range (d + 1), minPeriodZ (w j)
    have hN_pos : 0 < N := Finset.prod_pos fun j hj ↦ by
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (isLeastPosPeriodZ_minPeriodZ (hw_per j hjd)).pos
    have hw_N : ∀ j ≤ d, Periodic (w j) (N : ℤ) := fun j hjd ↦ by
      have hper := (isLeastPosPeriodZ_minPeriodZ (hw_per j hjd)).periodic
      have hdvd : minPeriodZ (w j) ∣ N :=
        Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hjd))
      exact periodic_natCast_of_periodic_of_dvd hper hdvd
    let P : Fin N → ℂ[X] := fun r ↦
      ∑ j ∈ Finset.range (d + 1), Polynomial.C (w j (r.val : ℤ)) * Polynomial.X ^ j
    refine ⟨N, hN_pos, P, fun r ↦ degree_poly_of_periodic_le d (fun j ↦ w j r.val), fun k ↦ ?_⟩
    rw [hq k]
    exact (eval_eq_of_periodic_expansion w hw_N k).symm

/-- The periodic coefficient functions `w j : ℤ → ℂ` (`j ≤ d`) in a representation
`∑ j ∈ Finset.range (d + 1), w j k * (k : ℂ) ^ j` are uniquely determined. -/
theorem periodicCoeff_unique {d : ℕ} {w₁ w₂ : ℕ → ℤ → ℂ}
    (hw₁ : ∀ j ≤ d, IsPeriodicZ (w₁ j))
    (hw₂ : ∀ j ≤ d, IsPeriodicZ (w₂ j))
    (heq : ∀ k : ℕ, ∑ j ∈ Finset.range (d + 1), w₁ j (k : ℤ) * (k : ℂ) ^ j =
      ∑ j ∈ Finset.range (d + 1), w₂ j (k : ℤ) * (k : ℂ) ^ j) :
    ∀ j ≤ d, ∀ k : ℤ, w₁ j k = w₂ j k := by
  let N₁ : ℕ := ∏ j ∈ Finset.range (d + 1), minPeriodZ (w₁ j)
  let N₂ : ℕ := ∏ j ∈ Finset.range (d + 1), minPeriodZ (w₂ j)
  let N : ℕ := N₁ * N₂
  have hN₁ : 0 < N₁ := Finset.prod_pos fun j hj ↦ (isLeastPosPeriodZ_minPeriodZ
    (hw₁ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))).pos
  have hN₂ : 0 < N₂ := Finset.prod_pos fun j hj ↦ (isLeastPosPeriodZ_minPeriodZ
    (hw₂ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))).pos
  have hN : 0 < N := Nat.mul_pos hN₁ hN₂
  have hw₁_N : ∀ j ≤ d, Periodic (w₁ j) (N : ℤ) := fun j hjd ↦
    periodic_natCast_of_periodic_of_dvd
      (isLeastPosPeriodZ_minPeriodZ (hw₁ j hjd)).periodic
      ((Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hjd))).trans
        (dvd_mul_right N₁ N₂))
  have hw₂_N : ∀ j ≤ d, Periodic (w₂ j) (N : ℤ) := fun j hjd ↦
    periodic_natCast_of_periodic_of_dvd
      (isLeastPosPeriodZ_minPeriodZ (hw₂ j hjd)).periodic
      ((Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hjd))).trans
        (dvd_mul_left N₂ N₁))
  let P₁ : Fin N → ℂ[X] := fun r ↦
    ∑ j ∈ Finset.range (d + 1), Polynomial.C (w₁ j (r.val : ℤ)) * Polynomial.X ^ j
  let P₂ : Fin N → ℂ[X] := fun r ↦
    ∑ j ∈ Finset.range (d + 1), Polynomial.C (w₂ j (r.val : ℤ)) * Polynomial.X ^ j
  have hP_eq : P₁ = P₂ :=
    EventuallyIsQuasiPolynomialOfPeriod.unique_constituents (N₁ := 0) (N₂ := 0) hN P₁ P₂
      (fun k _ ↦ (eval_eq_of_periodic_expansion w₁ hw₁_N k).symm)
      (fun k _ ↦ (heq k).trans (eval_eq_of_periodic_expansion w₂ hw₂_N k).symm)
  intro j hjd k
  let r₀ : Fin N := ⟨(k % (N : ℤ)).natAbs, int_mod_natAbs_lt hN k⟩
  have hN_int : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  have hk_eq : k = (r₀.val : ℤ) + (k / (N : ℤ)) * (N : ℤ) := by
    have hdiv := Int.emod_add_mul_ediv k (N : ℤ)
    have hnn : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k hN_int.ne'
    have hmod_eq : ((k % (N : ℤ)).natAbs : ℤ) = k % (N : ℤ) := Int.natAbs_of_nonneg hnn
    dsimp only [r₀]
    rw [hmod_eq]
    linarith
  have hr₀_eq : w₁ j (r₀.val : ℤ) = w₂ j (r₀.val : ℤ) := by
    have hc := congrArg (fun F : Fin N → ℂ[X] ↦ (F r₀).coeff j) hP_eq
    simpa only [P₁, P₂, coeff_poly_of_periodic _ hjd] using hc
  calc w₁ j k = w₁ j ((r₀.val : ℤ) + (k / (N : ℤ)) * (N : ℤ)) := by rw [← hk_eq]
    _ = w₁ j (r₀.val : ℤ) := (hw₁_N j hjd).int_mul (k / (N : ℤ)) _
    _ = w₂ j (r₀.val : ℤ) := hr₀_eq
    _ = w₂ j ((r₀.val : ℤ) + (k / (N : ℤ)) * (N : ℤ)) :=
        ((hw₂_N j hjd).int_mul (k / (N : ℤ)) _).symm
    _ = w₂ j k := by rw [← hk_eq]

/-- If `q` has a periodic-coefficient expansion of degree `d` with `w d k₀ ≠ 0` at some `k₀ : ℤ`,
then `quasiPolyDegree q = d`. -/
theorem quasiPolyDegree_eq_of_periodic {d : ℕ} {q : ℕ → ℂ} (w : ℕ → ℤ → ℂ)
    (hw : ∀ j ≤ d, IsPeriodicZ (w j))
    (hq : ∀ k : ℕ, q k = ∑ j ∈ Finset.range (d + 1), w j (k : ℤ) * (k : ℂ) ^ j)
    (hne : ∃ k : ℤ, w d k ≠ 0) :
    quasiPolyDegree q = (d : WithBot ℕ) := by
  let N : ℕ := ∏ j ∈ Finset.range (d + 1), minPeriodZ (w j)
  have hN : 0 < N := Finset.prod_pos fun j hj ↦
    (isLeastPosPeriodZ_minPeriodZ (hw j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))).pos
  have hw_N : ∀ j ≤ d, Periodic (w j) (N : ℤ) := fun j hjd ↦
    periodic_natCast_of_periodic_of_dvd
      (isLeastPosPeriodZ_minPeriodZ (hw j hjd)).periodic
      (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hjd)))
  let P : Fin N → ℂ[X] := fun r ↦
    ∑ j ∈ Finset.range (d + 1), Polynomial.C (w j (r.val : ℤ)) * Polynomial.X ^ j
  have hP : ∀ k : ℕ, q k = (P ⟨k % N, Nat.mod_lt k hN⟩).eval (k : ℂ) := fun k ↦ by
    rw [hq k]
    exact (eval_eq_of_periodic_expansion w hw_N k).symm
  rw [quasiPolyDegree_eq_sup_degree hN P hP]
  refine le_antisymm (Finset.sup_le fun r _ ↦ degree_poly_of_periodic_le d _) ?_
  obtain ⟨k₀, hk₀⟩ := hne
  let r₀ : Fin N := ⟨(k₀ % (N : ℤ)).natAbs, int_mod_natAbs_lt hN k₀⟩
  have hN_int : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  have hk₀_eq : k₀ = (r₀.val : ℤ) + (k₀ / (N : ℤ)) * (N : ℤ) := by
    have hdiv := Int.emod_add_mul_ediv k₀ (N : ℤ)
    have hnn : 0 ≤ k₀ % (N : ℤ) := Int.emod_nonneg k₀ hN_int.ne'
    have hmod_eq : ((k₀ % (N : ℤ)).natAbs : ℤ) = k₀ % (N : ℤ) := Int.natAbs_of_nonneg hnn
    dsimp only [r₀]
    rw [hmod_eq]
    linarith
  have hcoeff_ne : (P r₀).coeff d ≠ 0 := by
    rw [coeff_poly_of_periodic _ le_rfl]
    have hper : w d k₀ = w d (r₀.val : ℤ) := by
      conv_lhs => rw [hk₀_eq]
      exact (hw_N d le_rfl).int_mul (k₀ / (N : ℤ)) _
    rwa [← hper]
  exact (Polynomial.le_degree_of_ne_zero hcoeff_ne).trans
    (Finset.le_sup (f := fun r : Fin N ↦ (P r).degree) (Finset.mem_univ r₀))

/-- Canonical extraction of the `j`-th periodic coefficient function `w_j : ℤ → ℂ` of a
degree-bounded quasi-polynomial `q : ℕ → ℂ` of degree at most `d` (defaulting to `0` when
`j > d` or `q` is not a quasi-polynomial of degree at most `d`). -/
noncomputable def quasiPolyCoeff (d : ℕ) (q : ℕ → ℂ) (j : ℕ) : ℤ → ℂ := by
  classical
  exact if h : IsQuasiPolynomialOfDegLe d q then
    if j ≤ d then
      Classical.choose ((isQuasiPolynomialOfDegLe_iff_exists_periodic d q).mp h) j
    else 0
  else 0

/-- Definitional formula for `quasiPolyCoeff`. -/
theorem quasiPolyCoeff_def (d : ℕ) (q : ℕ → ℂ) (j : ℕ) :
    quasiPolyCoeff d q j =
      by classical
         exact if h : IsQuasiPolynomialOfDegLe d q then
           if j ≤ d then
             Classical.choose ((isQuasiPolynomialOfDegLe_iff_exists_periodic d q).mp h) j
           else 0
         else 0 :=
  rfl

/-- Every extracted coefficient function `quasiPolyCoeff d q j` is periodic on `ℤ`. -/
theorem isPeriodicZ_quasiPolyCoeff (d : ℕ) (q : ℕ → ℂ) (j : ℕ) :
    IsPeriodicZ (quasiPolyCoeff d q j) := by
  classical
  by_cases h : IsQuasiPolynomialOfDegLe d q
  · by_cases hj : j ≤ d
    · simpa only [quasiPolyCoeff_def, dite_eq_left h, ite_eq_left hj] using
        (Classical.choose_spec ((isQuasiPolynomialOfDegLe_iff_exists_periodic d q).mp h)).1 j hj
    · simpa only [quasiPolyCoeff_def, dite_eq_left h, ite_eq_right hj] using
        ⟨1, Nat.one_pos, fun _ ↦ rfl⟩
  · simpa only [quasiPolyCoeff_def, dite_eq_right h] using ⟨1, Nat.one_pos, fun _ ↦ rfl⟩

/-- If `q` is a quasi-polynomial of degree at most `d`, then
`q k = ∑ j ∈ Finset.range (d + 1), quasiPolyCoeff d q j k * (k : ℂ) ^ j` for all `k : ℕ`. -/
theorem sum_quasiPolyCoeff_mul_pow_eq {d : ℕ} {q : ℕ → ℂ} (hq : IsQuasiPolynomialOfDegLe d q)
    (k : ℕ) :
    q k = ∑ j ∈ Finset.range (d + 1), quasiPolyCoeff d q j (k : ℤ) * (k : ℂ) ^ j := by
  classical
  have hspec := Classical.choose_spec ((isQuasiPolynomialOfDegLe_iff_exists_periodic d q).mp hq)
  rw [hspec.2 k]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [quasiPolyCoeff_def, dite_eq_left hq, ite_eq_left hjd]

/-- Any periodic-coefficient expansion `q k = ∑ i ∈ Finset.range (d + 1), w i k * (k : ℂ) ^ i`
agrees with `quasiPolyCoeff d q j` for every `j ≤ d` and `k : ℤ`. -/
theorem quasiPolyCoeff_eq_of_expansion {d : ℕ} {q : ℕ → ℂ} (w : ℕ → ℤ → ℂ)
    (hw_per : ∀ i ≤ d, IsPeriodicZ (w i))
    (hq : ∀ k : ℕ, q k = ∑ i ∈ Finset.range (d + 1), w i (k : ℤ) * (k : ℂ) ^ i)
    {j : ℕ} (hj : j ≤ d) (k : ℤ) :
    quasiPolyCoeff d q j k = w j k := by
  have hdeg : IsQuasiPolynomialOfDegLe d q :=
    (isQuasiPolynomialOfDegLe_iff_exists_periodic d q).mpr ⟨w, hw_per, hq⟩
  refine periodicCoeff_unique (fun i _ ↦ isPeriodicZ_quasiPolyCoeff d q i) hw_per ?_ j hj k
  intro n
  rw [← sum_quasiPolyCoeff_mul_pow_eq hdeg n, hq n]

end Papers.arxiv_2608_02085
