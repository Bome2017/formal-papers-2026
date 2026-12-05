module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet-Hoang Tran, "A divisorial domain with
   non-Pr\"ufer normalization", arXiv:2611.11357 (v1), https://arxiv.org/abs/2611.11357.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MultiplicativeIdeal.DivisorialDomain
public import Papers.arxiv_2611_11357.Derivation
public import Papers.arxiv_2611_11357.Divisorial

/-!
# An Upper to Zero and Proof of the Main Theorem

This module formalizes Section 4 (`cor:upper`) and Theorem `thm:main` of Viet-Hoang Tran's paper
*"A divisorial domain with non-Prüfer normalization"* (`arXiv:2611.11357v1`).

1. We define `yOverX p : FractionRing (RingR p)` as the fraction $y / x \in \mathrm{Frac}(R)$,
   the evaluation homomorphism `evalYOverX p : (RingR p)[X] →+* FractionRing (RingR p)`, and its
   kernel `upperToZeroQ p : Ideal (RingR p)[X]`.
2. We prove `cor:upper`: `upperToZeroQ p` is an upper to zero (`isUpperToZero_upperToZeroQ`)
   strictly contained in the extension `(maximalIdeal (RingR p)).map Polynomial.C`
   (`upperToZeroQ_lt_map_C_maximalIdeal`), which is a proper $t$-closed ideal
   (`map_C_maximalIdeal_ne_top`, `isTClosed_map_C_maximalIdeal`).
3. We conclude that `RingR p` is not a UMt-domain (`not_isUMtDomain_RingR`), that its
   normalization is not a Prüfer domain (`not_isPruferDomain_integralClosure_RingR`), and prove
   the full main theorem `main_theorem_RingR` and its existential form
   `exists_divisorial_domain_non_prufer_normalization`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11357

open IsLocalRing
open scoped Polynomial nonZeroDivisors

section EvaluationAndUpperToZero

/-- The element $y / x$ in $\mathrm{Frac}(R)$, defined via the canonical $R$-algebra isomorphism
$\mathrm{Frac}(R) \simeq_R \mathrm{Frac}(S)$. -/
def yOverX (p : ℕ) [Fact p.Prime] : FractionRing (RingR p) :=
  let _ := isFractionRing_RingR p
  (FractionRing.algEquiv (RingR p) (FractionRing (powerSeriesRing p))).symm
    (algebraMap (powerSeriesRing p) (FractionRing (powerSeriesRing p)) (yVar p) /
      algebraMap (powerSeriesRing p) (FractionRing (powerSeriesRing p)) (xVar p))

theorem yOverX_def (p : ℕ) [Fact p.Prime] :
    let _ := isFractionRing_RingR p
    yOverX p =
      (FractionRing.algEquiv (RingR p) (FractionRing (powerSeriesRing p))).symm
        (algebraMap (powerSeriesRing p) (FractionRing (powerSeriesRing p)) (yVar p) /
          algebraMap (powerSeriesRing p) (FractionRing (powerSeriesRing p)) (xVar p)) := by
  rfl

/-- Evaluation of polynomials in $R[X]$ at $y / x \in \mathrm{Frac}(R)$. -/
def evalYOverX (p : ℕ) [Fact p.Prime] : (RingR p)[X] →+* FractionRing (RingR p) :=
  Polynomial.eval₂RingHom (algebraMap (RingR p) (FractionRing (RingR p))) (yOverX p)

theorem evalYOverX_def (p : ℕ) [Fact p.Prime] :
    evalYOverX p =
      Polynomial.eval₂RingHom (algebraMap (RingR p) (FractionRing (RingR p))) (yOverX p) := by
  rfl

theorem evalYOverX_apply (p : ℕ) [Fact p.Prime] (f : (RingR p)[X]) :
    evalYOverX p f = f.eval₂ (algebraMap (RingR p) (FractionRing (RingR p))) (yOverX p) := by
  rfl

@[simp]
theorem evalYOverX_C (p : ℕ) [Fact p.Prime] (r : RingR p) :
    evalYOverX p (Polynomial.C r) = algebraMap (RingR p) (FractionRing (RingR p)) r := by
  simp [evalYOverX_apply]

@[simp]
theorem evalYOverX_X (p : ℕ) [Fact p.Prime] :
    evalYOverX p Polynomial.X = yOverX p := by
  simp [evalYOverX_apply]

/-- The kernel $Q = \ker(\mathrm{ev}_{y/x})$ in $R[X]$. -/
def upperToZeroQ (p : ℕ) [Fact p.Prime] : Ideal (RingR p)[X] :=
  RingHom.ker (evalYOverX p)

theorem upperToZeroQ_def (p : ℕ) [Fact p.Prime] :
    upperToZeroQ p = RingHom.ker (evalYOverX p) := by
  rfl

@[simp]
theorem mem_upperToZeroQ_iff (p : ℕ) [Fact p.Prime] {f : (RingR p)[X]} :
    f ∈ upperToZeroQ p ↔ evalYOverX p f = 0 := by
  rw [upperToZeroQ_def, RingHom.mem_ker]

private theorem xVar_ne_zero (p : ℕ) [Fact p.Prime] : xVar p ≠ 0 := by
  intro h
  have := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) h
  rw [xVar_def] at this
  simp at this

private theorem algEquiv_yOverX (p : ℕ) [Fact p.Prime] :
    let _ := isFractionRing_RingR p
    FractionRing.algEquiv (RingR p) (FractionRing (powerSeriesRing p)) (yOverX p) =
      algebraMap (powerSeriesRing p) (FractionRing (powerSeriesRing p)) (yVar p) /
        algebraMap (powerSeriesRing p) (FractionRing (powerSeriesRing p)) (xVar p) := by
  let _ := isFractionRing_RingR p
  rw [yOverX_def]
  exact (FractionRing.algEquiv (RingR p) (FractionRing (powerSeriesRing p))).apply_symm_apply _

private theorem algEquiv_evalYOverX (p : ℕ) [Fact p.Prime] (f : (RingR p)[X]) :
    let _ := isFractionRing_RingR p
    FractionRing.algEquiv (RingR p) (FractionRing (powerSeriesRing p)) (evalYOverX p f) =
      f.eval₂ (algebraMap (RingR p) (FractionRing (powerSeriesRing p)))
        (algebraMap (powerSeriesRing p) (FractionRing (powerSeriesRing p)) (yVar p) /
          algebraMap (powerSeriesRing p) (FractionRing (powerSeriesRing p)) (xVar p)) := by
  let _ := isFractionRing_RingR p
  let e := FractionRing.algEquiv (RingR p) (FractionRing (powerSeriesRing p))
  rw [evalYOverX_apply]
  change (e : FractionRing (RingR p) →+* FractionRing (powerSeriesRing p))
    (f.eval₂ (algebraMap (RingR p) (FractionRing (RingR p))) (yOverX p)) = _
  rw [Polynomial.hom_eval₂]
  have hcomp :
      (e : FractionRing (RingR p) →+* FractionRing (powerSeriesRing p)).comp
          (algebraMap (RingR p) (FractionRing (RingR p))) =
        algebraMap (RingR p) (FractionRing (powerSeriesRing p)) := by
    ext r
    exact e.commutes r
  rw [hcomp]
  change Polynomial.eval₂ _ (e (yOverX p)) f = _
  rw [algEquiv_yOverX]

/-- The ideal `upperToZeroQ p` is an upper to zero in `(RingR p)[X]`. -/
theorem isUpperToZero_upperToZeroQ (p : ℕ) [Fact p.Prime] :
    Polynomial.IsUpperToZero (upperToZeroQ p) := by
  rw [Polynomial.isUpperToZero_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [Submodule.ne_bot_iff]
    let xPow : RingR p := ⟨xVar p ^ p, pow_prime_mem_RingR p (xVar p)⟩
    let yPow : RingR p := ⟨yVar p ^ p, pow_prime_mem_RingR p (yVar p)⟩
    let g : (RingR p)[X] := Polynomial.C xPow * Polynomial.X ^ p - Polynomial.C yPow
    refine ⟨g, ?_, ?_⟩
    · let _ := isFractionRing_RingR p
      let e := FractionRing.algEquiv (RingR p) (FractionRing (powerSeriesRing p))
      rw [mem_upperToZeroQ_iff]
      apply e.injective
      rw [map_zero, algEquiv_evalYOverX]
      simp only [g, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_X]
      have hxK : algebraMap (powerSeriesRing p) (FractionRing (powerSeriesRing p)) (xVar p) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (xVar_ne_zero p)
      have hsub : ∀ r : RingR p,
          algebraMap (RingR p) (FractionRing (powerSeriesRing p)) r =
            algebraMap (powerSeriesRing p) (FractionRing (powerSeriesRing p))
              (r : powerSeriesRing p) := fun r ↦
        IsScalarTower.algebraMap_apply (RingR p) (powerSeriesRing p)
          (FractionRing (powerSeriesRing p)) r
      rw [hsub xPow, hsub yPow]
      dsimp [xPow, yPow]
      rw [map_pow, map_pow, div_pow, mul_div_cancel₀ _ (pow_ne_zero p hxK), sub_self]
    · intro hg0
      have hcoeff := congrArg (fun q : (RingR p)[X] ↦ q.coeff p) hg0
      have hp_pos : 0 < p := (Fact.out (p := Nat.Prime p)).pos
      simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, ite_true,
        Polynomial.coeff_C_of_ne_zero hp_pos.ne', sub_zero, Polynomial.coeff_zero] at hcoeff
      have hval := congrArg Subtype.val hcoeff
      exact pow_ne_zero p (xVar_ne_zero p) hval
  · rw [upperToZeroQ_def]
    exact RingHom.ker_isPrime (evalYOverX p)
  · ext r
    rw [Ideal.mem_comap, mem_upperToZeroQ_iff, evalYOverX_C, Ideal.mem_bot]
    exact ⟨fun h ↦ IsFractionRing.injective (RingR p) (FractionRing (RingR p))
      (h.trans (map_zero _).symm), fun h ↦ by simp [h]⟩

private theorem coeff_mul_x_pow_y_pow_of_le (p : ℕ) (φ : powerSeriesRing p)
    {d i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) :
    MvPowerSeries.coeff (Finsupp.single 0 (d - i) + Finsupp.single 1 i)
        (φ * xVar p ^ (d - j) * yVar p ^ j) =
      if j = i then MvPowerSeries.constantCoeff φ else 0 := by
  have hxy : xVar p ^ (d - j) * yVar p ^ j =
      MvPowerSeries.monomial
        (Finsupp.single 0 (d - j) + Finsupp.single 1 j) (1 : baseField p) := by
    rw [xVar_def, yVar_def]
    simp only [MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, mul_one]
  rw [mul_assoc, hxy, MvPowerSeries.coeff_mul_monomial, mul_one]
  by_cases hji : j = i
  · subst hji
    simp only [ite_true, le_refl, tsub_self]
    exact MvPowerSeries.coeff_zero_eq_constantCoeff_apply φ
  · simp only [hji, ite_false]
    refine ite_eq_right_iff.mpr fun hle ↦ False.elim ?_
    have h0 := hle 0
    have h1 := hle 1
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq,
      ite_true, ite_false, add_zero, zero_add] at h0 h1
    omega

private theorem xPow_mem_maximalIdeal_RingR (p : ℕ) [Fact p.Prime] :
    (⟨xVar p ^ p, pow_prime_mem_RingR p (xVar p)⟩ : RingR p) ∈ maximalIdeal (RingR p) := by
  rw [maximalIdeal_RingR, Ideal.mem_comap, MvPowerSeries.mem_maximalIdeal_iff_constantCoeff]
  have hp_pos : 0 < p := (Fact.out (p := Nat.Prime p)).pos
  change MvPowerSeries.constantCoeff (xVar p ^ p) ∈ maximalIdeal (baseField p)
  rw [map_pow, xVar_def, MvPowerSeries.constantCoeff_X, zero_pow hp_pos.ne']
  exact Ideal.zero_mem _

/-- The upper to zero `upperToZeroQ p` is strictly contained in the extension of the maximal
ideal of `RingR p` to `(RingR p)[X]`. -/
theorem upperToZeroQ_lt_map_C_maximalIdeal (p : ℕ) [Fact p.Prime] :
    upperToZeroQ p < (maximalIdeal (RingR p)).map Polynomial.C := by
  refine lt_iff_le_not_ge.mpr ⟨?_, ?_⟩
  · intro f hf
    rw [Ideal.mem_map_C_iff]
    intro i
    let d := f.natDegree
    by_cases hid : d < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hid]
      exact Ideal.zero_mem _
    have hi : i ≤ d := Nat.le_of_not_lt hid
    let _ := isFractionRing_RingR p
    let K := FractionRing (powerSeriesRing p)
    let e := FractionRing.algEquiv (RingR p) K
    have hev : e (evalYOverX p f) = 0 := by
      rw [(mem_upperToZeroQ_iff p).mp hf, map_zero]
    rw [algEquiv_evalYOverX] at hev
    have hsum := Polynomial.as_sum_range_C_mul_X_pow f
    have hxK : algebraMap (powerSeriesRing p) K (xVar p) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (xVar_ne_zero p)
    have hsum_eval :
        (∑ j ∈ Finset.range (d + 1),
          algebraMap (powerSeriesRing p) K ((f.coeff j : RingR p) : powerSeriesRing p) *
            (algebraMap (powerSeriesRing p) K (yVar p) /
              algebraMap (powerSeriesRing p) K (xVar p)) ^ j) = 0 := by
      have hev' := hev
      conv_lhs at hev' => rw [hsum]
      change (Polynomial.eval₂RingHom (algebraMap (RingR p) K)
        (algebraMap (powerSeriesRing p) K (yVar p) /
          algebraMap (powerSeriesRing p) K (xVar p)))
        (∑ i ∈ Finset.range (d + 1), Polynomial.C (f.coeff i) * Polynomial.X ^ i) = 0 at hev'
      rw [map_sum] at hev'
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_X] at hev'
      simp only [IsScalarTower.algebraMap_apply (RingR p) (powerSeriesRing p) K] at hev'
      exact hev'
    have hclear :
        algebraMap (powerSeriesRing p) K
          (∑ j ∈ Finset.range (d + 1),
            ((f.coeff j : RingR p) : powerSeriesRing p) * xVar p ^ (d - j) * yVar p ^ j) = 0 := by
      calc algebraMap (powerSeriesRing p) K
            (∑ j ∈ Finset.range (d + 1),
              ((f.coeff j : RingR p) : powerSeriesRing p) * xVar p ^ (d - j) * yVar p ^ j)
          = ∑ j ∈ Finset.range (d + 1),
              algebraMap (powerSeriesRing p) K ((f.coeff j : RingR p) : powerSeriesRing p) *
                (algebraMap (powerSeriesRing p) K (xVar p) ^ (d - j) *
                  algebraMap (powerSeriesRing p) K (yVar p) ^ j) := by
            simp only [map_sum, map_mul, map_pow, mul_assoc]
        _ = ∑ j ∈ Finset.range (d + 1),
              algebraMap (powerSeriesRing p) K (xVar p) ^ d *
                (algebraMap (powerSeriesRing p) K ((f.coeff j : RingR p) : powerSeriesRing p) *
                  (algebraMap (powerSeriesRing p) K (yVar p) /
                    algebraMap (powerSeriesRing p) K (xVar p)) ^ j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [div_pow, pow_sub₀ _ hxK hjd, ← div_eq_mul_inv]
            ring
        _ = algebraMap (powerSeriesRing p) K (xVar p) ^ d *
              ∑ j ∈ Finset.range (d + 1),
                algebraMap (powerSeriesRing p) K ((f.coeff j : RingR p) : powerSeriesRing p) *
                  (algebraMap (powerSeriesRing p) K (yVar p) /
                    algebraMap (powerSeriesRing p) K (xVar p)) ^ j := by
            rw [← Finset.mul_sum]
        _ = 0 := by rw [hsum_eval, mul_zero]
    have hS :
        (∑ j ∈ Finset.range (d + 1),
          ((f.coeff j : RingR p) : powerSeriesRing p) * xVar p ^ (d - j) * yVar p ^ j) = 0 :=
      IsFractionRing.injective (powerSeriesRing p) K (hclear.trans (map_zero _).symm)
    have hcoeff_sum := congrArg
      (MvPowerSeries.coeff (Finsupp.single 0 (d - i) + Finsupp.single 1 i)) hS
    rw [map_sum, map_zero] at hcoeff_sum
    have hconst :
        MvPowerSeries.constantCoeff ((f.coeff i : RingR p) : powerSeriesRing p) = 0 := by
      have hterm :
          (∑ j ∈ Finset.range (d + 1),
            MvPowerSeries.coeff (Finsupp.single 0 (d - i) + Finsupp.single 1 i)
              (((f.coeff j : RingR p) : powerSeriesRing p) * xVar p ^ (d - j) * yVar p ^ j)) =
            MvPowerSeries.constantCoeff ((f.coeff i : RingR p) : powerSeriesRing p) := by
        rw [Finset.sum_congr rfl fun j hj ↦
          coeff_mul_x_pow_y_pow_of_le p _ hi (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        simp [Finset.mem_range, hi]
      rw [← hterm, hcoeff_sum]
    rw [maximalIdeal_RingR, Ideal.mem_comap, MvPowerSeries.mem_maximalIdeal_iff_constantCoeff]
    change MvPowerSeries.constantCoeff ((f.coeff i : RingR p) : powerSeriesRing p) ∈
      maximalIdeal (baseField p)
    rw [hconst]
    exact Ideal.zero_mem _
  · intro hle
    let xPow : RingR p := ⟨xVar p ^ p, pow_prime_mem_RingR p (xVar p)⟩
    have hxPow_mem : Polynomial.C xPow ∈ (maximalIdeal (RingR p)).map Polynomial.C :=
      Ideal.mem_map_of_mem Polynomial.C (xPow_mem_maximalIdeal_RingR p)
    have hxPow_ker := hle hxPow_mem
    rw [mem_upperToZeroQ_iff, evalYOverX_C] at hxPow_ker
    have hxPow_zero : xPow = 0 :=
      IsFractionRing.injective (RingR p) (FractionRing (RingR p))
        (hxPow_ker.trans (map_zero _).symm)
    exact pow_ne_zero p (xVar_ne_zero p) (congrArg Subtype.val hxPow_zero)

/-- The polynomial extension $\mathfrak{m}[X] \subset R[X]$ is a proper ideal. -/
theorem map_C_maximalIdeal_ne_top (p : ℕ) [Fact p.Prime] :
    (maximalIdeal (RingR p)).map Polynomial.C ≠ ⊤ :=
  Ideal.map_C_ne_top (IsLocalRing.maximalIdeal.isMaximal (RingR p)).ne_top

/-- The polynomial extension $\mathfrak{m}[X] \subset R[X]$ is $t$-closed. -/
theorem isTClosed_map_C_maximalIdeal (p : ℕ) [Fact p.Prime] :
    FractionalIdeal.IsTClosed
      (FractionalIdeal.coeIdeal (S := (RingR p)[X]⁰) (P := FractionRing (RingR p)[X])
        ((maximalIdeal (RingR p)).map Polynomial.C)) := by
  have hm_ne_bot : maximalIdeal (RingR p) ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    refine ⟨⟨xVar p ^ p, pow_prime_mem_RingR p (xVar p)⟩, xPow_mem_maximalIdeal_RingR p, ?_⟩
    intro h0
    exact pow_ne_zero p (xVar_ne_zero p) (congrArg Subtype.val h0)
  have hm_div : FractionalIdeal.IsDivisorial
      (maximalIdeal (RingR p) : FractionalIdeal (RingR p)⁰ (FractionRing (RingR p))) :=
    isDivisorial_coeIdeal_RingR p hm_ne_bot
  exact (FractionalIdeal.isDivisorial_map_polynomial hm_div).isTClosed

end EvaluationAndUpperToZero

section MainTheorem

/-- The local divisorial domain `RingR p` fails the UMt condition. -/
theorem not_isUMtDomain_RingR (p : ℕ) [Fact p.Prime] : ¬ Ring.IsUMtDomain (RingR p) := by
  intro hUMt
  have heq := hUMt.eq_of_isUpperToZero_le (isUpperToZero_upperToZeroQ p)
    (map_C_maximalIdeal_ne_top p) (upperToZeroQ_lt_map_C_maximalIdeal p).le
    (isTClosed_map_C_maximalIdeal p)
  exact (upperToZeroQ_lt_map_C_maximalIdeal p).ne heq

/-- The integral closure of `RingR p` in `FractionRing (RingR p)` is not a Prüfer domain. -/
theorem not_isPruferDomain_integralClosure_RingR (p : ℕ) [Fact p.Prime] :
    ¬ IsPruferDomain (integralClosure (RingR p) (FractionRing (RingR p))) := by
  intro hPrufer
  have hS : IsPruferDomain (powerSeriesRing p) :=
    (integralClosure_RingR_equiv p).isPruferDomain_iff.mp hPrufer
  exact not_isPruferDomain_powerSeriesRing p hS

/-- Full package of properties for the counterexample `RingR p` at any prime `p`. -/
theorem main_theorem_RingR (p : ℕ) [Fact p.Prime] :
    CharP (RingR p) p ∧
      IsDomain (RingR p) ∧
      IsLocalRing (RingR p) ∧
      ringKrullDim (RingR p) = 2 ∧
      Ring.IsDivisorialDomain (RingR p) ∧
      Nonempty (integralClosure (RingR p) (FractionRing (RingR p)) ≃+* powerSeriesRing p) ∧
      ¬ IsPruferDomain (integralClosure (RingR p) (FractionRing (RingR p))) ∧
      ¬ Ring.IsUMtDomain (RingR p) :=
  ⟨charP_RingR p, isDomain_RingR p, isLocalRing_RingR p, ringKrullDim_RingR p,
    isDivisorialDomain_RingR p, ⟨integralClosure_RingR_equiv p⟩,
    not_isPruferDomain_integralClosure_RingR p, not_isUMtDomain_RingR p⟩

/-- Main theorem of Tran (2026): for every prime $p$, with
$k = \mathbf{F}_p(t_1, t_2, \ldots)$ and $S = k\llbracket x, y \rrbracket$, there exists a
two-dimensional local divisorial domain $R$ of characteristic $p$ with normalization isomorphic to
$S$, such that $\overline{R}$ is not Prüfer and $R$ is not a UMt-domain. -/
theorem exists_divisorial_domain_non_prufer_normalization (p : ℕ) (hp : Nat.Prime p) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R),
      CharP R p ∧
      ringKrullDim R = 2 ∧
      Ring.IsDivisorialDomain R ∧
      Nonempty (integralClosure R (FractionRing R) ≃+*
        MvPowerSeries (Fin 2) (FractionRing (MvPolynomial ℕ (ZMod p)))) ∧
      ¬ IsPruferDomain (integralClosure R (FractionRing R)) ∧
      ¬ Ring.IsUMtDomain R := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨RingR p, inferInstance, isDomain_RingR p, isLocalRing_RingR p, charP_RingR p,
    ringKrullDim_RingR p, isDivisorialDomain_RingR p, ⟨integralClosure_RingR_equiv p⟩,
    not_isPruferDomain_integralClosure_RingR p, not_isUMtDomain_RingR p⟩

end MainTheorem

end Papers.arxiv_2611_11357

end
