module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Aldrich, Daniel Gulbrandsen, Clara
   Keddy, "Enumerating Integral Points on Triangles in $\mathbb{R}^3$", arXiv:2610.20899,
   https://arxiv.org/abs/2610.20899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.QuasiPolynomial
public import PaperLib.NumberTheory.Denumerant.Popoviciu
public import PaperLib.NumberTheory.GeometryOfNumbers.PlanePick
public import Papers.arxiv_2610_20899.ProjectionBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Compiled-Source Statement Discrepancies

This module formalizes compiling counterexamples on canonical lattice, polygon, quasi-polynomial,
and denumerant carriers for all six compiled-source statement discrepancies in Aldrich,
Gulbrandsen, and Keddy (`arXiv:2610.20899`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_20899.erratum_cassels_plane_counterexample`: sublattice inclusion
  counterexample on `ZLattice.planeIntLattice 0 0 1`.
- `Papers.arxiv_2610_20899.erratum_special_triangle_counterexample`: open-edge lattice point
  counterexample for triangles with empty lattice interior.
- `Papers.arxiv_2610_20899.erratum_sum_quasiPolynomial_period`: sum of period-`2`
  quasi-polynomials whose minimal eventual quasi-period is `1 ≠ lcm(2, 2)`.
- `Papers.arxiv_2610_20899.erratum_proj_zero_coeff_infinite`,
  `Papers.arxiv_2610_20899.erratum_proj_strict_two_three_six`: failure of projection upper bound
  equality at `a = 0` and strictness at `a > 1`.
- `Papers.arxiv_2610_20899.erratum_boundN_noncoprime_ab`,
  `Papers.arxiv_2610_20899.erratum_boundU_noncoprime_ac`: coprimality necessity counterexamples
  for `denumerantBoundN` and `denumerantUpperBound`.
- `Papers.arxiv_2610_20899.erratum_frobenius_noncoprime_unbounded`,
  `Papers.arxiv_2610_20899.erratum_frobenius_one_two_three_six_empty`,
  `Papers.arxiv_2610_20899.erratum_frobenius_two_three_five_ten_empty`: unboundedness without
  overall coprimality and empty exact-`k` fibers for pairwise coprime weights.

## Source correspondence

`main.tex` (`arXiv:2610.20899`), lines 46, 110, 223–227, 284–306,
466–471, 694–702, and 811–820.

## Formalization Notes

1. **Cassels sublattice inclusion (`L225`)**: Item ii writes `\Lambda \subseteq \Lambda'`,
   reversing the index annihilation inclusion `[\Lambda : \Lambda'] \Lambda \subseteq \Lambda'
   \subseteq \Lambda` (`Papers.arxiv_2610_20899.erratum_cassels_plane_counterexample`).
2. **Special triangle condition (`L285`, `L296–306`)**: Requiring only empty lattice interior
   allows extra lattice points on open edges, so `Area(T) = \det(\Lambda) / 2` need not hold
   (`Papers.arxiv_2610_20899.erratum_special_triangle_counterexample`).
3. **Period of a sum of quasi-polynomials (`L470`)**: Under the minimal-period definition (`L459`),
   `Q₁ + Q₂` can have minimal period strictly dividing `\mathrm{lcm}(P₁, P₂)`
   (`Papers.arxiv_2610_20899.erratum_sum_quasiPolynomial_period`).
4. **Projection upper bound equality condition (`L701`)**: Equality is stated for `a = 0`, `b ∣ n`,
   and `c ∣ n`, whereas `a = 0` yields an infinite solution set and `a > 1` can be strict
   (`Papers.arxiv_2610_20899.erratum_proj_zero_coeff_infinite`,
   `Papers.arxiv_2610_20899.erratum_proj_strict_two_three_six`; repaired at `a = 1` in
   `Papers.arxiv_2610_20899.denumerant_eq_proj_pick_of_one_dvd`).
5. **Coprimality hypotheses for `N_{\{a,b,c\}}` and `U_{\{a,b,c\}}` (`L811–813`)**: `P ≤ N`
   requires `gcd(a, b) = 1`, while `P ≤ U` requires `gcd(a, c) = gcd(b, c) = 1` in addition to
   `gcd(a, b) = 1` (`Papers.arxiv_2610_20899.erratum_boundN_noncoprime_ab`,
   `Papers.arxiv_2610_20899.erratum_boundU_noncoprime_ac`).
6. **Existence of generalized Frobenius numbers (`L46`, `L110`, `L815–820`)**: Without
   `gcd(a, b, c) = 1`, `{n | P(n) = 0}` is unbounded above; even for pairwise coprime weights,
   the exact fiber `{n | P(n) = k}` can be empty for positive `k`
   (`Papers.arxiv_2610_20899.erratum_frobenius_noncoprime_unbounded`,
   `Papers.arxiv_2610_20899.erratum_frobenius_one_two_three_six_empty`,
   `Papers.arxiv_2610_20899.erratum_frobenius_two_three_five_ten_empty`).
-/

public section

namespace Papers.arxiv_2610_20899

open MeasureTheory ZLattice
open scoped EuclideanGeometry Pointwise

/-! ### Section 1: Plane Lattice and Special Triangle Counterexamples -/

/-- Cassels sublattice inclusion counterexample: on the rank-`2` integer plane lattice
`Λ = planeIntLattice 0 0 1` and its sublattice `Λ' = (2 : ℤ) • Λ`, we have `Λ' ≤ Λ`,
`[Λ : Λ'] = 4`, and `4 • Λ ≤ Λ'`, yet `¬ (Λ ≤ Λ')`. -/
theorem erratum_cassels_plane_counterexample :
    let Λ := planeIntLattice 0 0 1
    let Λ' := (2 : ℤ) • Λ
    Λ' ≤ Λ ∧ Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup = 4 ∧
      ((Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup : ℤ) • Λ) ≤ Λ' ∧ ¬ (Λ ≤ Λ') := by
  intro Λ Λ'
  have hnot := ZLattice.not_stdIntLattice_le_two_smul
  dsimp only at hnot
  have hle : Λ' ≤ Λ := Submodule.smul_le_self_of_tower (2 : ℤ) Λ
  let e : planeSubmodule 0 0 1 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ !₂[(v : EuclideanSpace ℝ (Fin 3)) 0, (v : EuclideanSpace ℝ (Fin 3)) 1]
      invFun := fun w ↦ ⟨!₂[w 0, w 1, 0], by simp⟩
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp
      left_inv := fun v ↦ by
        have hv2 : (v : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
          simpa using mem_planeSubmodule_iff.mp v.2
        ext i; fin_cases i <;> simp [hv2]
      right_inv := fun w ↦ by ext i; fin_cases i <;> simp }
  let eℤ : planeSubmodule 0 0 1 ≃ₗ[ℤ] EuclideanSpace ℝ (Fin 2) := e.restrictScalars ℤ
  have he_map_Λ :
      Submodule.map eℤ.toLinearMap Λ = PaperLib.EuclideanLattice.stdIntLattice 2 := by
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe,
      PaperLib.EuclideanLattice.mem_stdIntLattice_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩ j
      have hv' := PaperLib.EuclideanLattice.mem_stdIntLattice_iff.mp
        (mem_planeIntLattice_iff.mp hv)
      obtain ⟨z, hz⟩ := hv' j.castSucc
      exact ⟨z, by fin_cases j <;> simpa [eℤ, e] using hz⟩
    · intro hx
      choose z hz using hx
      refine ⟨⟨!₂[(z 0 : ℝ), (z 1 : ℝ), 0], by simp⟩, ?_, ?_⟩
      · rw [show (⟨!₂[(z 0 : ℝ), (z 1 : ℝ), 0], by simp⟩ : planeSubmodule 0 0 1) ∈ Λ ↔
            (!₂[(z 0 : ℝ), (z 1 : ℝ), 0] : EuclideanSpace ℝ (Fin 3)) ∈
              PaperLib.EuclideanLattice.stdIntLattice 3 from mem_planeIntLattice_iff,
          PaperLib.EuclideanLattice.mem_stdIntLattice_iff]
        intro i; fin_cases i <;> [exact ⟨z 0, by simp⟩; exact ⟨z 1, by simp⟩; exact ⟨0, by simp⟩]
      · ext j; fin_cases j <;> simp [eℤ, e, hz]
  have he_map_Λ' : Submodule.map eℤ.toLinearMap Λ' =
      (2 : ℤ) • PaperLib.EuclideanLattice.stdIntLattice 2 := by
    rw [show Λ' = (2 : ℤ) • Λ from rfl]
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨eℤ v, ?_, (map_zsmul eℤ (2 : ℤ) v).symm⟩
      rw [← he_map_Λ]; exact Submodule.mem_map_of_mem hv
    · rintro ⟨y, hy, rfl⟩
      rw [← he_map_Λ, Submodule.mem_map] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      exact ⟨(2 : ℤ) • v, ⟨v, hv, rfl⟩, map_zsmul eℤ (2 : ℤ) v⟩
  have hrel : Λ'.toAddSubgroup.relIndex Λ.toAddSubgroup = 4 := by
    let φ : Λ ⧸ Λ'.submoduleOf Λ ≃
        PaperLib.EuclideanLattice.stdIntLattice 2 ⧸
          ((2 : ℤ) • PaperLib.EuclideanLattice.stdIntLattice 2).submoduleOf
            (PaperLib.EuclideanLattice.stdIntLattice 2) := by
      refine Equiv.ofBijective ?_ ⟨?_, ?_⟩
      · refine Quotient.lift
          (fun x : Λ ↦ Quotient.mk'' (⟨eℤ x.1, by
            rw [← he_map_Λ]; exact Submodule.mem_map_of_mem x.2⟩ :
              PaperLib.EuclideanLattice.stdIntLattice 2)) fun x y hxy ↦ ?_
        apply QuotientAddGroup.eq.mpr
        change -(eℤ x.1) + eℤ y.1 ∈ (2 : ℤ) • PaperLib.EuclideanLattice.stdIntLattice 2
        rw [← map_neg, ← map_add, ← he_map_Λ']
        exact Submodule.mem_map_of_mem (QuotientAddGroup.leftRel_apply.mp hxy)
      · intro q₁ q₂ hq
        induction q₁ using Quotient.inductionOn with | h x =>
        induction q₂ using Quotient.inductionOn with | h y =>
        have hmem :
            -(eℤ x.1) + eℤ y.1 ∈ (2 : ℤ) • PaperLib.EuclideanLattice.stdIntLattice 2 :=
          QuotientAddGroup.leftRel_apply.mp (Quotient.exact' hq)
        rw [← map_neg, ← map_add, ← he_map_Λ', Submodule.mem_map] at hmem
        obtain ⟨d, hd, hdeq⟩ := hmem
        have hd_eq : -(x.1) + y.1 = d :=
          eℤ.injective (by simpa [map_add, map_neg] using hdeq.symm)
        exact QuotientAddGroup.eq.mpr (show -(x.1) + y.1 ∈ Λ' from hd_eq ▸ hd)
      · rintro q
        induction q using Quotient.inductionOn with | h y =>
        set y₀ : EuclideanSpace ℝ (Fin 2) := y.1
        have hy : y₀ ∈ Submodule.map eℤ.toLinearMap Λ := by rw [he_map_Λ]; exact y.2
        rw [Submodule.mem_map] at hy
        obtain ⟨x, hx, hxy⟩ := hy
        exact ⟨Quotient.mk'' ⟨x, hx⟩, congrArg Quotient.mk'' (Subtype.ext hxy)⟩
    exact (Nat.card_congr φ).trans hnot.2.1
  refine ⟨hle, hrel, relIndex_smul_le Λ' Λ, fun hcontra ↦ hnot.2.2.2 ?_⟩
  have hsub := Submodule.map_mono (f := eℤ.toLinearMap) hcontra
  rwa [he_map_Λ, he_map_Λ'] at hsub

/-- Open-edge triangle counterexample: inside `planeSubmodule 0 0 1`, the triangle
`conv{(0,0,0), (2,0,0), (0,1,0)}` has empty lattice interior `interior(T) ∩ Λ = ∅`, yet contains
`(1, 0, 0) ∈ Λ` on an open edge and has area `1 ≠ covolume(Λ) / 2`. -/
theorem erratum_special_triangle_counterexample :
    let V := planeSubmodule 0 0 1
    let Λ := planeIntLattice 0 0 1
    let p₀ : V := ⟨!₂[0, 0, 0], by simp [V]⟩
    let p₁ : V := ⟨!₂[2, 0, 0], by simp [V]⟩
    let p₂ : V := ⟨!₂[0, 1, 0], by simp [V]⟩
    let q : V := ⟨!₂[1, 0, 0], by simp [V]⟩
    AffineIndependent ℝ ![p₀, p₁, p₂] ∧
      p₀ ∈ Λ ∧ p₁ ∈ Λ ∧ p₂ ∈ Λ ∧
      interior (convexHull ℝ ({p₀, p₁, p₂} : Set V)) ∩ (Λ : Set V) = ∅ ∧
      q ∈ convexHull ℝ ({p₀, p₁, p₂} : Set V) ∩ (Λ : Set V) ∧
      q ≠ p₀ ∧ q ≠ p₁ ∧ q ≠ p₂ ∧
      μHE[2].real (Subtype.val '' convexHull ℝ ({p₀, p₁, p₂} : Set V)) = 1 ∧
      μHE[2].real (Subtype.val '' convexHull ℝ ({p₀, p₁, p₂} : Set V)) ≠
        ZLattice.covolume Λ / 2 := by
  intro V Λ p₀ p₁ p₂ q
  obtain ⟨haff, hp₀, hp₁, hp₂, hint, harea, hne⟩ := interior_empty_triangle_area_ne_half
  have hq_hull : q ∈ convexHull ℝ ({p₀, p₁, p₂} : Set V) := by
    have hseg : q ∈ segment ℝ p₀ p₁ := by
      refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
      ext i
      fin_cases i <;> simp [p₀, p₁, q]
    rw [← convexHull_pair] at hseg
    exact convexHull_mono (Set.pair_subset (by simp) (by simp)) hseg
  have hq_lat : q ∈ Λ := by
    rw [mem_planeIntLattice_iff, PaperLib.EuclideanLattice.mem_stdIntLattice_iff]
    intro i
    fin_cases i
    · exact ⟨1, by simp [q]⟩
    · exact ⟨0, by simp [q]⟩
    · exact ⟨0, by simp [q]⟩
  have hq0 : q ≠ p₀ := fun h ↦ by
    have h0 := congrArg (fun v : V ↦ (v : EuclideanSpace ℝ (Fin 3)) 0) h; simp [q, p₀] at h0
  have hq1 : q ≠ p₁ := fun h ↦ by
    have h0 := congrArg (fun v : V ↦ (v : EuclideanSpace ℝ (Fin 3)) 0) h; simp [q, p₁] at h0
  have hq2 : q ≠ p₂ := fun h ↦ by
    have h0 := congrArg (fun v : V ↦ (v : EuclideanSpace ℝ (Fin 3)) 0) h; simp [q, p₂] at h0
  exact ⟨haff, hp₀, hp₁, hp₂, hint, ⟨hq_hull, hq_lat⟩, hq0, hq1, hq2, harea, hne⟩

/-! ### Section 2: Quasi-Polynomial Period Counterexample -/

/-- Minimal period of a sum of quasi-polynomials can strictly divide the LCM:
`Q₁(n) = n² + (-1)^n` and `Q₂(n) = n² - (-1)^n` both have minimal eventual quasi-period `2`,
yet `Q₁(n) + Q₂(n) = 2n²` has minimal eventual quasi-period `1 ≠ lcm(2, 2)`. -/
theorem erratum_sum_quasiPolynomial_period :
    let Q₁ : ℕ → ℚ := fun n ↦ (n : ℚ) ^ 2 + (-1 : ℚ) ^ n
    let Q₂ : ℕ → ℚ := fun n ↦ (n : ℚ) ^ 2 - (-1 : ℚ) ^ n
    (IsQuasiPolynomialOfPeriod ℚ 2 Q₁ ∧ minEventualQuasiPeriod ℚ Q₁ = 2) ∧
      (IsQuasiPolynomialOfPeriod ℚ 2 Q₂ ∧ minEventualQuasiPeriod ℚ Q₂ = 2) ∧
      minEventualQuasiPeriod ℚ (fun n ↦ Q₁ n + Q₂ n) = 1 ∧
      minEventualQuasiPeriod ℚ (fun n ↦ Q₁ n + Q₂ n) ≠ Nat.lcm 2 2 := by
  intro Q₁ Q₂
  have hneg_pow : ∀ n : ℕ, (-1 : ℚ) ^ n = if n % 2 = 0 then 1 else -1 := fun n ↦ by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp [pow_mul]
    · simp [pow_add, pow_mul, Nat.add_mod]
  have hpair : ∀ s : ℚ, s ≠ 0 →
      let f : ℕ → ℚ := fun n ↦ (n : ℚ) ^ 2 + s * (-1 : ℚ) ^ n
      IsQuasiPolynomialOfPeriod ℚ 2 f ∧ minEventualQuasiPeriod ℚ f = 2 := by
    intro s hs f
    let P : Fin 2 → Polynomial ℚ :=
      ![Polynomial.X ^ 2 + Polynomial.C s, Polynomial.X ^ 2 - Polynomial.C s]
    have heval : ∀ n : ℕ, f n = (P ⟨n % 2, Nat.mod_lt n (by decide)⟩).eval (n : ℚ) := fun n ↦ by
      have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
      rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hn | hn
      · rw [show (⟨n % 2, hlt⟩ : Fin 2) = 0 from Fin.ext hn]; simp [f, P, hneg_pow, hn]
      · rw [show (⟨n % 2, hlt⟩ : Fin 2) = 1 from Fin.ext hn]
        simp [f, P, hneg_pow, hn, sub_eq_add_neg]
    have hper : IsQuasiPolynomialOfPeriod ℚ 2 f := ⟨by decide, P, heval⟩
    refine ⟨hper, ?_⟩
    have hdvd : minEventualQuasiPeriod ℚ f ∣ 2 :=
      minEventualQuasiPeriod_dvd_of_period hper.eventually
    have hpos : 0 < minEventualQuasiPeriod ℚ f :=
      minEventualQuasiPeriod_pos hper.eventually.eventuallyIsQuasiPolynomial
    rcases (by have := Nat.le_of_dvd (by decide) hdvd; omega :
        minEventualQuasiPeriod ℚ f = 1 ∨ minEventualQuasiPeriod ℚ f = 2) with h1 | h2
    · exfalso
      have hev1 : EventuallyIsQuasiPolynomialOfPeriod ℚ 1 f := by
        simpa [h1] using minEventualQuasiPeriod_spec hper.eventually.eventuallyIsQuasiPolynomial
      obtain ⟨_, N, R, hR⟩ := hev1
      have huniq := EventuallyIsQuasiPolynomialOfPeriod.unique_constituents
        (R := ℚ) (T := 2) (N₁ := N) (N₂ := 0) (f := f) (by decide)
        (fun _ ↦ R ⟨0, by decide⟩) P
        (fun n hn ↦ by simpa [Nat.mod_one] using hR n hn) (fun n _ ↦ heval n)
      have h01 := congrArg (Polynomial.eval (0 : ℚ))
        ((congrFun huniq 0).symm.trans (congrFun huniq 1))
      simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_add,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, zero_sub] at h01
      exact hs (by linarith)
    · exact h2
  have h1 := hpair 1 (by norm_num)
  have h2 := hpair (-1) (by norm_num)
  have hQ₁_eq : Q₁ = fun n : ℕ ↦ (n : ℚ) ^ 2 + 1 * (-1 : ℚ) ^ n := by funext n; simp [Q₁]
  have hQ₂_eq : Q₂ = fun n : ℕ ↦ (n : ℚ) ^ 2 + (-1) * (-1 : ℚ) ^ n := by
    funext n; simp [Q₂, sub_eq_add_neg]
  have hsum_per : IsQuasiPolynomialOfPeriod ℚ 1 (fun n ↦ Q₁ n + Q₂ n) := by
    have hfun : (fun n : ℕ ↦ Q₁ n + Q₂ n) = fun n ↦ (2 * Polynomial.X ^ 2).eval (n : ℚ) := by
      funext n
      simp only [Q₁, Q₂, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
        Polynomial.eval_X]
      ring
    rw [hfun]
    exact isQuasiPolynomialOfPeriod_of_polynomial (2 * Polynomial.X ^ 2)
  have hsum_min : minEventualQuasiPeriod ℚ (fun n ↦ Q₁ n + Q₂ n) = 1 :=
    Nat.dvd_one.mp (minEventualQuasiPeriod_dvd_of_period hsum_per.eventually)
  refine ⟨hQ₁_eq ▸ h1, hQ₂_eq ▸ h2, hsum_min, ?_⟩
  rw [hsum_min]
  decide

/-! ### Section 3: Projection Bound, Quasi-Polynomial Bound, and Frobenius Counterexamples -/

/-- Projection upper bound equality failure at `a = 0`: for `a = 0, b = 1, c = 1, n = 1`
(satisfying `a = 0, b ∣ n, c ∣ n`), the nonnegative integer solution set
`S = {x : Fin 3 → ℕ | 0 * x 0 + 1 * x 1 + 1 * x 2 = 1}` is infinite (in particular `![0, 1, 0]`
and `![1, 1, 0]` are distinct solutions sharing `yz`-projection `(1, 0)`), whereas Pick's `yz`
projection upper bound equals `3`. -/
theorem erratum_proj_zero_coeff_infinite :
    let S : Set (Fin 3 → ℕ) := {x : Fin 3 → ℕ | 0 * x 0 + 1 * x 1 + 1 * x 2 = 1}
    S.Infinite ∧
      (![0, 1, 0] ∈ S ∧ ![1, 1, 0] ∈ S ∧
        (![0, 1, 0] : Fin 3 → ℕ) ≠ ![1, 1, 0] ∧
        (![0, 1, 0] 1, ![0, 1, 0] 2) = (![1, 1, 0] 1, ![1, 1, 0] 2)) ∧
      ((Nat.ceil ((1 : ℝ) / 1) * Nat.ceil ((1 : ℝ) / 1) : ℕ) : ℝ) / 2 +
        ((Nat.ceil ((1 : ℝ) / 1) : ℝ) + Nat.ceil ((1 : ℝ) / 1) +
          Nat.gcd (Nat.ceil ((1 : ℝ) / 1)) (Nat.ceil ((1 : ℝ) / 1))) / 2 + 1 = 3 := by
  intro S
  have hinf : S.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (![k, 1, 0] : Fin 3 → ℕ))
      (fun k₁ k₂ h ↦ by simpa using congrFun h 0) (fun k ↦ by simp [S])
  exact ⟨hinf, ⟨by simp [S], by simp [S], by decide, rfl⟩, by norm_num⟩

/-- Strict projection inequality at `a > 1`: for `a = 2, b = 3, c = 6, n = 6` (`b ∣ n` and
`c ∣ n` both hold), `Nat.denumerant ![2, 3, 6] 6 = 3` while Pick's `yz`-projection upper bound is
`4`. -/
theorem erratum_proj_strict_two_three_six :
    (Nat.denumerant ![2, 3, 6] 6 : ℝ) = 3 ∧
      ((Nat.ceil ((6 : ℝ) / 3) * Nat.ceil ((6 : ℝ) / 6) : ℕ) : ℝ) / 2 +
        ((Nat.ceil ((6 : ℝ) / 3) : ℝ) + Nat.ceil ((6 : ℝ) / 6) +
          Nat.gcd (Nat.ceil ((6 : ℝ) / 3)) (Nat.ceil ((6 : ℝ) / 6))) / 2 + 1 = 4 ∧
      (Nat.denumerant ![2, 3, 6] 6 : ℝ) <
        ((Nat.ceil ((6 : ℝ) / 3) * Nat.ceil ((6 : ℝ) / 6) : ℕ) : ℝ) / 2 +
          ((Nat.ceil ((6 : ℝ) / 3) : ℝ) + Nat.ceil ((6 : ℝ) / 6) +
            Nat.gcd (Nat.ceil ((6 : ℝ) / 3)) (Nat.ceil ((6 : ℝ) / 6))) / 2 + 1 := by
  have h23_6 : Nat.denumerant ![2, 3] 6 = 2 := by
    have h := Nat.denumerant_pair_eq_popoviciu_rat (a := 2) (b := 3) (n := 6)
      (by decide) (by decide) (by decide) (β := 1) (α := 2) (by decide) (by decide)
    norm_num at h; exact_mod_cast h
  have h23_0 : Nat.denumerant ![2, 3] 0 = 1 :=
    Nat.denumerant_zero (fun i ↦ by fin_cases i <;> decide)
  have hden : Nat.denumerant ![2, 3, 6] 6 = 3 := by
    have hs := Nat.denumerant_fin_three_eq_sum 2 3 (c := 6) (by decide) 6
    norm_num [Finset.sum_range_succ, h23_6, h23_0] at hs
    exact hs
  have hden_r : (Nat.denumerant ![2, 3, 6] 6 : ℝ) = 3 := by exact_mod_cast hden
  have hpick : ((Nat.ceil ((6 : ℝ) / 3) * Nat.ceil ((6 : ℝ) / 6) : ℕ) : ℝ) / 2 +
      ((Nat.ceil ((6 : ℝ) / 3) : ℝ) + Nat.ceil ((6 : ℝ) / 6) +
        Nat.gcd (Nat.ceil ((6 : ℝ) / 3)) (Nat.ceil ((6 : ℝ) / 6))) / 2 + 1 = 4 := by norm_num
  exact ⟨hden_r, hpick, by linarith⟩

/-- Counterexample showing `denumerantBoundN` requires `a.Coprime b`: for `a = b = c = 2` and
`n = 4` (where `a, b ∣ c` and `a, b ∣ n`), `Nat.denumerant ![2, 2, 2] 4 = 6`, exceeding
`denumerantBoundN 2 2 2 4 = 9 / 2`. -/
theorem erratum_boundN_noncoprime_ab :
    Nat.denumerant ![2, 2, 2] 4 = 6 ∧
      denumerantBoundN 2 2 2 4 = 9 / 2 ∧
      denumerantBoundN 2 2 2 4 < (Nat.denumerant ![2, 2, 2] 4 : ℚ) := by
  have hred : Nat.denumerant ![2, 2, 2] 4 = Nat.denumerant ![1, 1, 1] 2 := by
    have h := denumerant_gcd_reduction 2 2 2 4
    have hd : Nat.gcd 2 (Nat.gcd 2 2) = 2 := by decide
    dsimp only at h; rw [hd] at h; norm_num at h; exact h
  have h11 : ∀ m : ℕ, Nat.denumerant ![1, 1] (m : ℤ) = m + 1 := fun m ↦ by
    have hp := Nat.denumerant_pair_eq_popoviciu_rat (a := 1) (b := 1) (n := m)
      (by decide) (by decide) (by simp) (β := 0) (α := 0) (by decide) (by decide)
    norm_num at hp; exact_mod_cast hp
  have hden : Nat.denumerant ![2, 2, 2] 4 = 6 := by
    have hs := Nat.denumerant_fin_three_eq_sum 1 1 (c := 1) (by decide) 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h11] at hs
    norm_num at hs
    exact hred.trans hs
  have hN : denumerantBoundN 2 2 2 4 = 9 / 2 := by rw [denumerantBoundN_def]; norm_num
  refine ⟨hden, hN, ?_⟩; rw [hden, hN]; norm_num

/-- Counterexample showing `denumerantUpperBound` requires coprimality with `c`: for
`a = 2, b = 1, c = 2` and `n = 2`, `Nat.Coprime 2 1` holds yet
`Nat.denumerant ![2, 1, 2] 2 = 3 > 5 / 2 = denumerantUpperBound 2 1 2 2`. -/
theorem erratum_boundU_noncoprime_ac :
    Nat.Coprime 2 1 ∧
      Nat.denumerant ![2, 1, 2] 2 = 3 ∧
      denumerantUpperBound 2 1 2 2 = 5 / 2 ∧
      denumerantUpperBound 2 1 2 2 < (Nat.denumerant ![2, 1, 2] 2 : ℚ) := by
  have h21_2 : Nat.denumerant ![2, 1] 2 = 2 := by
    have hp := Nat.denumerant_pair_eq_popoviciu_rat (a := 2) (b := 1) (n := 2)
      (by decide) (by decide) (by decide) (β := 1) (α := 0) (by decide) (by decide)
    norm_num at hp; exact_mod_cast hp
  have h21_0 : Nat.denumerant ![2, 1] 0 = 1 :=
    Nat.denumerant_zero (fun i ↦ by fin_cases i <;> decide)
  have hden : Nat.denumerant ![2, 1, 2] 2 = 3 := by
    have hs := Nat.denumerant_fin_three_eq_sum 2 1 (c := 2) (by decide) 2
    norm_num [Finset.sum_range_succ, h21_2, h21_0] at hs
    exact hs
  have hU : denumerantUpperBound 2 1 2 2 = 5 / 2 := by
    rw [denumerantUpperBound_def, denumerantBoundN_def]; norm_num
  refine ⟨by decide, hden, hU, ?_⟩; rw [hden, hU]; norm_num

/-- Non-coprime Frobenius counterexample: for `{2, 2, 2}`, every odd `n` satisfies
`Nat.denumerant ![2, 2, 2] n = 0`, so `{n : ℕ | Nat.denumerant ![2, 2, 2] n = 0}` is not
bounded above. -/
theorem erratum_frobenius_noncoprime_unbounded :
    ¬ BddAbove {n : ℕ | Nat.denumerant ![2, 2, 2] n = 0} := by
  rintro ⟨M, hM⟩
  have hodd : Nat.denumerant ![2, 2, 2] ((2 * M + 1 : ℕ) : ℤ) = 0 := by
    have h := denumerant_gcd_reduction 2 2 2 (2 * M + 1)
    have hd : Nat.gcd 2 (Nat.gcd 2 2) = 2 := by decide
    have hnd : ¬ 2 ∣ 2 * M + 1 := by omega
    dsimp only at h; rw [hd] at h; simpa [hnd] using h
  have hle : 2 * M + 1 ≤ M := hM hodd
  omega

private lemma denumerant_three_add_le {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (j : Fin 3) (n : ℕ) :
    Nat.denumerant ![a, b, c] (n : ℤ) ≤
      Nat.denumerant ![a, b, c] ((n + ![a, b, c] j : ℕ) : ℤ) := by
  have h := Nat.denumerant_sub_le_of_dvd (a := ![a, b, c])
    (fun i ↦ by fin_cases i <;> assumption) (r := j) (c := ![a, b, c] j) dvd_rfl
    (j := 1) zero_le_one ((n + ![a, b, c] j : ℕ) : ℤ)
  simpa using h

/-- Empty exact-`k` Frobenius fiber witness: even for pairwise coprime weights `{1, 2, 3}`,
the exact fiber `{n : ℕ | Nat.denumerant ![1, 2, 3] n = 6}` is empty. -/
theorem erratum_frobenius_one_two_three_six_empty :
    {n : ℕ | Nat.denumerant ![1, 2, 3] n = 6} = ∅ := by
  have h12 : ∀ m : ℕ, Nat.denumerant ![1, 2] (m : ℤ) = m / 2 + 1 := fun m ↦ by
    have hsnoc : Fin.snoc ![1] 2 = ![1, 2] := by ext i; fin_cases i <;> rfl
    rw [← hsnoc, Nat.denumerant_snoc ![1] (by decide) m]
    have h1 : ∀ k : ℕ, Nat.denumerant ![1] (k : ℤ) = 1 := fun k ↦ by
      simp [Nat.denumerant_fin_one_natCast (a := ![1]) (by decide)]
    simp [h1]
  have hsum : ∀ n : ℕ, Nat.denumerant ![1, 2, 3] (n : ℤ) =
      ∑ i ∈ Finset.range (n / 3 + 1), ((n - 3 * i) / 2 + 1) := fun n ↦ by
    rw [Nat.denumerant_fin_three_eq_sum 1 2 (by decide) n]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h12, mul_comm i 3]
  have hge6 : ∀ n : ℕ, 6 ≤ n → 7 ≤ Nat.denumerant ![1, 2, 3] (n : ℤ) := fun n hn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => rw [add_zero, hsum 6]; decide
    | succ d ih =>
      rw [← add_assoc]
      exact (ih (by omega)).trans
        (denumerant_three_add_le (by decide) (by decide) (by decide) 0 (6 + d))
  ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  by_cases hn : n < 6
  · rw [hsum n]; revert n hn; decide
  · have := hge6 n (Nat.le_of_not_lt hn); omega

/-- Empty exact-`k` Frobenius fiber witness with all weights `≥ 2`: for pairwise coprime weights
`{2, 3, 5}`, the exact fiber `{n : ℕ | Nat.denumerant ![2, 3, 5] n = 10}` is empty. -/
theorem erratum_frobenius_two_three_five_ten_empty :
    {n : ℕ | Nat.denumerant ![2, 3, 5] n = 10} = ∅ := by
  have h23 : ∀ m : ℕ, Nat.denumerant ![2, 3] (m : ℤ) =
      ∑ i ∈ Finset.range (m / 3 + 1), if 2 ∣ m - 3 * i then 1 else 0 := fun m ↦ by
    have hsnoc : Fin.snoc ![2] 3 = ![2, 3] := by ext i; fin_cases i <;> rfl
    rw [← hsnoc, Nat.denumerant_snoc ![2] (by decide) m]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Nat.denumerant_fin_one_natCast (a := ![2]) (by decide), mul_comm i 3]; rfl
  have hsum : ∀ n : ℕ, Nat.denumerant ![2, 3, 5] (n : ℤ) =
      ∑ j ∈ Finset.range (n / 5 + 1),
        ∑ i ∈ Finset.range ((n - 5 * j) / 3 + 1), if 2 ∣ n - 5 * j - 3 * i then 1 else 0 :=
    fun n ↦ by
      rw [Nat.denumerant_fin_three_eq_sum 2 3 (by decide) n]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [h23, mul_comm j 5]
  have hlt20 : ∀ n : ℕ, n < 20 → Nat.denumerant ![2, 3, 5] (n : ℤ) ≠ 10 := fun n hn ↦ by
    rw [hsum n]; revert n hn; decide
  have hbase20 : ∀ n : ℕ, 20 ≤ n → n < 25 → 11 ≤ Nat.denumerant ![2, 3, 5] (n : ℤ) :=
    fun n h1 h2 ↦ by
      rw [hsum n]; revert n h1 h2; decide
  have hge20 : ∀ n : ℕ, 20 ≤ n → 11 ≤ Nat.denumerant ![2, 3, 5] (n : ℤ) := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases hlt : n < 25
      · exact hbase20 n hn hlt
      · calc 11 ≤ Nat.denumerant ![2, 3, 5] ((n - 5 : ℕ) : ℤ) := ih (n - 5) (by omega) (by omega)
          _ ≤ Nat.denumerant ![2, 3, 5] ((n - 5 + 5 : ℕ) : ℤ) :=
              denumerant_three_add_le (by decide) (by decide) (by decide) 2 (n - 5)
          _ = Nat.denumerant ![2, 3, 5] (n : ℤ) := by rw [show n - 5 + 5 = n by omega]
  ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  by_cases hn : n < 20
  · exact hlt20 n hn
  · have := hge20 n (Nat.le_of_not_lt hn); omega

end Papers.arxiv_2610_20899

end
