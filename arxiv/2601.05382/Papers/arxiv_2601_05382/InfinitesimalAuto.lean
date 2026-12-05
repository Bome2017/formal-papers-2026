module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacky Cresson, Jordy Palafox, "Variance of
   vector fields -- Definition and properties", arXiv:2601.05382,
   https://arxiv.org/abs/2601.05382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Derivation.HigherDerivation
public import Papers.arxiv_2601_05382.OpSeries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Infinitesimal Automorphisms and Conjugation of Formal Vector Fields

Formalizes the formal exponential automorphisms `exp(t B)` and conjugation of derivations
from Section 2 of Jacky Cresson and Jordy Palafox, "Variance of vector fields --
Definition and properties" (`arXiv:2601.05382`).

## Main declarations

- `Papers.arxiv_2601_05382.expDerivFun`, `Papers.arxiv_2601_05382.expDerivHom`,
  `Papers.arxiv_2601_05382.expDerivHom_comp`, `Papers.arxiv_2601_05382.expDeriv`:
  formal `ℂ`-algebra automorphism `exp(t B) : FormalSeries d ≃ₐ[ℂ] FormalSeries d` for any
  degree-raising derivation `B` (`RaisesDeg B`).
- `Papers.arxiv_2601_05382.conjDeriv`, `Papers.arxiv_2601_05382.infConj`,
  `Papers.arxiv_2601_05382.coeff_infConj`:
  conjugation of derivations by `AlgEquiv`, infinitesimal conjugation
  `exp(-t B) ∘ X ∘ exp(t B)`, and its exact finite-polynomial Hadamard expansion at every
  monomial.

## Source correspondence

- `main.tex` (`\label{infini}`, lines 177–196).
- `arXiv:2601.05382` (2026). All proofs run under standard Lean axioms.

## Formalization Notes

- Line 158–163 defines `exp(θ)(Y) = ∑ (1/r!) ad_θ^r(Y)` with `ad_θ(Y) = [Y, θ] = Yθ - θY`,
  which equals `exp(-θ) Y exp(θ)` (proven in `coeff_infConj`), whereas lines 189 and 332 write
  `U_{ε,c} X U_{ε,c}⁻¹` (`exp(ε Bc) X exp(-ε Bc)`, recovered as `infConj (-ε)`) and line 340
  writes `[Bc, X_lin] = ω(c) Bc` (opposite sign of `IsHomogDeriv.lie_linearVF`; witnessed by
  `exists_counterexample_infConj_sign`).
-/

public section

namespace Papers.arxiv_2601_05382

open MvPowerSeries

/-! ### 1. Formal automorphisms `exp(t B)` -/

section DerivationExp

variable {d : ℕ}

private lemma choose_inv_fac (k i : ℕ) (hik : i ≤ k) :
    ((i.factorial : ℂ)⁻¹) * (((k - i).factorial : ℂ)⁻¹) =
      (k.factorial : ℂ)⁻¹ * (k.choose i : ℂ) := by
  have hcb : (k.choose i : ℂ) * (i.factorial : ℂ) * ((k - i).factorial : ℂ) =
      (k.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have hi0 : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hki0 : ((k - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hi0, hki0, hk0]
  linear_combination -hcb

private lemma iterate_map_zero (D : FormalVF d) (k : ℕ) :
    D^[k] (0 : FormalSeries d) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma iterate_smul_eq (c : ℂ) (B : FormalVF d) (r : ℕ) (f : FormalSeries d) :
    (c • B)^[r] f = c ^ r • (B^[r] f) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, smul_apply, B.map_smul, pow_succ, smul_smul,
      mul_comm c (c ^ r), ← Function.iterate_succ_apply' B r f]

private lemma iterate_linearMap_pow (B : FormalVF d) (r : ℕ) (f : FormalSeries d) :
    (B.toLinearMap ^ r) f = B^[r] f := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Derivation.coeFn_coe,
      ← Function.iterate_succ_apply' B r f]

private lemma iterate_raisesDeg {B : FormalVF d} (hB : RaisesDeg B) (r k : ℕ)
    {f : FormalSeries d} (hf : ∀ m : Fin d →₀ ℕ, m.degree < k → coeff m f = 0)
    {e : Fin d →₀ ℕ} (he : e.degree < k + r) :
    coeff e (B^[r] f) = 0 := by
  induction r generalizing e with
  | zero => exact hf e he
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact raisesDeg_iff.mp hB (k + r) (B^[r] f) (fun m hm ↦ ih hm) e (by omega)

private lemma iterate_eq_zero_of_degree_lt {B : FormalVF d} (hB : RaisesDeg B) (r : ℕ)
    (f : FormalSeries d) {e : Fin d →₀ ℕ} (he : e.degree < r) :
    coeff e (B^[r] f) = 0 :=
  iterate_raisesDeg hB r 0 (fun m hm ↦ absurd hm (Nat.not_lt_zero _)) (by omega)

private lemma higherDeriv_exp_one (D : FormalVF d) (r : ℕ) :
    Algebra.HigherDerivation.exp D r (1 : FormalSeries d) = if r = 0 then 1 else 0 := by
  cases r with
  | zero => simp
  | succ r =>
    rw [Algebra.HigherDerivation.exp_apply, Function.iterate_succ_apply, Derivation.map_one_eq_zero,
      iterate_map_zero, smul_zero]
    exact (ite_eq_right (Nat.succ_ne_zero r)).symm

private lemma higherDeriv_exp_algebraMap (D : FormalVF d) (c : ℂ) (r : ℕ) :
    Algebra.HigherDerivation.exp D r (algebraMap ℂ (FormalSeries d) c) =
      if r = 0 then algebraMap ℂ (FormalSeries d) c else 0 := by
  cases r with
  | zero => simp
  | succ r =>
    rw [Algebra.HigherDerivation.exp_apply, Function.iterate_succ_apply, Derivation.map_algebraMap,
      iterate_map_zero, smul_zero]
    exact (ite_eq_right (Nat.succ_ne_zero r)).symm

/-- Underlying coefficient series of `exp(t B) f`. -/
noncomputable def expDerivFun (t : ℂ) (B : FormalVF d) (f : FormalSeries d) : FormalSeries d :=
  ofCoeff fun e ↦ ∑ r ∈ Finset.range (e.degree + 1),
    coeff e (Algebra.HigherDerivation.exp (t • B) r f)

@[simp] theorem coeff_expDerivFun (t : ℂ) (B : FormalVF d) (f : FormalSeries d)
    (e : Fin d →₀ ℕ) :
    coeff e (expDerivFun t B f) =
      ∑ r ∈ Finset.range (e.degree + 1),
        (r.factorial : ℂ)⁻¹ * t ^ r * coeff e (B^[r] f) := by
  rw [expDerivFun, coeff_ofCoeff]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Algebra.HigherDerivation.exp_apply, iterate_smul_eq, coeff_smul, coeff_smul]
  have halg : algebraMap ℚ ℂ (r.factorial : ℚ)⁻¹ = (r.factorial : ℂ)⁻¹ := by
    simp [map_inv₀, map_natCast]
  rw [halg, mul_assoc]

/-- Formal algebra endomorphism `exp(t B) : FormalSeries d →ₐ[ℂ] FormalSeries d` for any
degree-raising derivation `B` (`RaisesDeg B`). -/
noncomputable def expDerivHom (t : ℂ) (B : FormalVF d) (hB : RaisesDeg B) :
    FormalSeries d →ₐ[ℂ] FormalSeries d :=
  let HD := Algebra.HigherDerivation.exp (t • B)
  have hHD : ∀ r (f : FormalSeries d) (e : Fin d →₀ ℕ),
      e.degree < r → coeff e (HD r f) = 0 := by
    intro r f e he
    rw [Algebra.HigherDerivation.exp_apply, iterate_smul_eq, coeff_smul, coeff_smul,
      iterate_eq_zero_of_degree_lt hB r f he, mul_zero, mul_zero]
  { toFun := expDerivFun t B
    map_one' := by
      ext e
      rw [expDerivFun, coeff_ofCoeff]
      by_cases he : e = 0
      · subst he
        simp [higherDeriv_exp_one (t • B)]
      · have h0 : coeff e (1 : FormalSeries d) = 0 := by
          classical rw [coeff_one]; exact ite_eq_right he
        rw [h0]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [higherDeriv_exp_one (t • B) r]
        split_ifs
        · exact h0
        · exact coeff_zero e
    map_mul' := fun f g ↦ by
      classical
      ext e
      rw [expDerivFun, coeff_ofCoeff, coeff_mul]
      have hswap : ∀ r ∈ Finset.range (e.degree + 1),
          coeff e (HD r (f * g)) =
            ∑ ij ∈ Finset.antidiagonal e,
              ∑ p ∈ Finset.range (r + 1),
                coeff ij.1 (HD p f) * coeff ij.2 (HD (r - p) g) := by
        intro r _
        rw [Algebra.HigherDerivation.apply_mul_eq_sum_range, map_sum]
        have hmul : ∀ p ∈ Finset.range (r + 1),
            coeff e (HD p f * HD (r - p) g) =
              ∑ ij ∈ Finset.antidiagonal e, coeff ij.1 (HD p f) * coeff ij.2 (HD (r - p) g) :=
          fun p _ ↦ coeff_mul e (HD p f) (HD (r - p) g)
        rw [Finset.sum_congr rfl hmul, Finset.sum_comm]
      calc ∑ r ∈ Finset.range (e.degree + 1), coeff e (HD r (f * g))
          = ∑ r ∈ Finset.range (e.degree + 1), ∑ ij ∈ Finset.antidiagonal e,
              ∑ p ∈ Finset.range (r + 1),
                coeff ij.1 (HD p f) * coeff ij.2 (HD (r - p) g) :=
              Finset.sum_congr rfl hswap
        _ = ∑ ij ∈ Finset.antidiagonal e, ∑ r ∈ Finset.range (e.degree + 1),
              ∑ p ∈ Finset.range (r + 1),
                coeff ij.1 (HD p f) * coeff ij.2 (HD (r - p) g) := Finset.sum_comm
        _ = ∑ ij ∈ Finset.antidiagonal e,
              coeff ij.1 (expDerivFun t B f) * coeff ij.2 (expDerivFun t B g) := by
            refine Finset.sum_congr rfl fun ij hij ↦ ?_
            rw [Finset.mem_antidiagonal] at hij
            have hdeg_sum : ij.1.degree + ij.2.degree = e.degree := by rw [← map_add, hij]
            rw [expDerivFun, expDerivFun, coeff_ofCoeff, coeff_ofCoeff, Finset.sum_mul_sum]
            let S := (Finset.range (e.degree + 1) ×ˢ Finset.range (e.degree + 1)).filter
              (fun pq : ℕ × ℕ ↦ pq.1 + pq.2 ≤ e.degree)
            have h1 : ∑ r ∈ Finset.range (e.degree + 1), ∑ p ∈ Finset.range (r + 1),
                  coeff ij.1 (HD p f) * coeff ij.2 (HD (r - p) g) =
                ∑ pq ∈ S, coeff ij.1 (HD pq.1 f) * coeff ij.2 (HD pq.2 g) := by
              rw [Finset.sum_sigma' (Finset.range (e.degree + 1)) (fun r ↦ Finset.range (r + 1))
                fun r p ↦ coeff ij.1 (HD p f) * coeff ij.2 (HD (r - p) g)]
              refine Finset.sum_nbij' (fun ⟨r, p⟩ ↦ (p, r - p)) (fun ⟨p, q⟩ ↦ ⟨p + q, p⟩)
                ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
              · rintro ⟨r, p⟩ hrp
                simp only [Finset.mem_sigma, Finset.mem_range] at hrp
                simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
                omega
              · rintro ⟨p, q⟩ hpq
                simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpq
                simp only [Finset.mem_sigma, Finset.mem_range]
                omega
              · rintro ⟨r, p⟩ hrp
                simp only [Finset.mem_sigma, Finset.mem_range] at hrp
                exact Sigma.ext (by dsimp only; omega) HEq.rfl
              · rintro ⟨p, q⟩ _
                exact Prod.ext rfl (by dsimp only; omega)
            have h2 : ∑ pq ∈ S, coeff ij.1 (HD pq.1 f) * coeff ij.2 (HD pq.2 g) =
                ∑ pq ∈ Finset.range (ij.1.degree + 1) ×ˢ Finset.range (ij.2.degree + 1),
                  coeff ij.1 (HD pq.1 f) * coeff ij.2 (HD pq.2 g) := by
              have hsub : Finset.range (ij.1.degree + 1) ×ˢ Finset.range (ij.2.degree + 1) ⊆ S := by
                intro ⟨p, q⟩ hpq
                simp only [Finset.mem_product, Finset.mem_range] at hpq
                simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
                omega
              refine (Finset.sum_subset hsub ?_).symm
              intro ⟨p, q⟩ _ hpq
              simp only [Finset.mem_product, Finset.mem_range, not_and, not_lt] at hpq
              by_cases hp : ij.1.degree < p
              · rw [hHD p f ij.1 hp, zero_mul]
              · have hq : ij.2.degree < q := by omega
                rw [hHD q g ij.2 hq, mul_zero]
            rw [h1, h2, Finset.sum_product]
    map_zero' := by
      ext e
      rw [coeff_expDerivFun]
      simp
    map_add' := fun f g ↦ by
      ext e
      simp [coeff_expDerivFun, map_add, mul_add, Finset.sum_add_distrib]
    commutes' := fun c ↦ by
      ext e
      rw [expDerivFun, coeff_ofCoeff]
      simp_rw [higherDeriv_exp_algebraMap (t • B) c]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro r _ hr
        rw [ite_eq_right hr, coeff_zero]
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0 }

/-- Coefficient formula for `expDerivHom`. -/
@[simp] theorem coeff_expDerivHom (t : ℂ) (B : FormalVF d) (hB : RaisesDeg B)
    (f : FormalSeries d) (e : Fin d →₀ ℕ) :
    coeff e (expDerivHom t B hB f) =
      ∑ r ∈ Finset.range (e.degree + 1),
        (r.factorial : ℂ)⁻¹ * t ^ r * coeff e (B^[r] f) :=
  coeff_expDerivFun t B f e

/-- `expDerivHom 0 B hB` is the identity `AlgHom`. -/
@[simp] theorem expDerivHom_zero (B : FormalVF d) (hB : RaisesDeg B) :
    expDerivHom 0 B hB = AlgHom.id ℂ (FormalSeries d) := by
  ext f e
  rw [coeff_expDerivHom, AlgHom.id_apply, Finset.sum_eq_single 0]
  · simp
  · intro r _ hr
    simp [zero_pow hr]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

/-- Composition of `expDerivHom` adds parameters:
`expDerivHom a B ∘ expDerivHom b B = expDerivHom (a + b) B`. -/
theorem expDerivHom_comp (a b : ℂ) (B : FormalVF d) (hB : RaisesDeg B) :
    (expDerivHom a B hB).comp (expDerivHom b B hB) = expDerivHom (a + b) B hB := by
  ext f e
  rw [AlgHom.comp_apply, coeff_expDerivHom, coeff_expDerivHom]
  let N := e.degree
  let S : FormalSeries d :=
    ∑ s ∈ Finset.range (N + 1), ((s.factorial : ℂ)⁻¹ * b ^ s) • (B^[s] f)
  have hS : ∀ m : Fin d →₀ ℕ, m.degree < N + 1 →
      coeff m (expDerivHom b B hB f - S) = 0 := by
    intro m hm
    rw [map_sub, coeff_expDerivHom, sub_eq_zero, map_sum]
    simp_rw [coeff_smul]
    have hsub : Finset.range (m.degree + 1) ⊆ Finset.range (N + 1) :=
      Finset.range_mono (by omega)
    refine Finset.sum_subset hsub ?_
    intro s _ hs
    have hlt : m.degree < s := by
      simp only [Finset.mem_range, not_lt] at hs; exact hs
    rw [iterate_eq_zero_of_degree_lt hB s f hlt, mul_zero]
  have hterm : ∀ r ∈ Finset.range (N + 1),
      coeff e (B^[r] (expDerivHom b B hB f)) =
        ∑ s ∈ Finset.range (N + 1),
          (s.factorial : ℂ)⁻¹ * b ^ s * coeff e (B^[r + s] f) := by
    intro r _
    have hdiff : coeff e (B^[r] (expDerivHom b B hB f) - B^[r] S) = 0 := by
      rw [← iterate_linearMap_pow, ← iterate_linearMap_pow, ← map_sub, iterate_linearMap_pow]
      exact iterate_raisesDeg hB r (N + 1) hS (by omega)
    rw [map_sub, sub_eq_zero] at hdiff
    rw [hdiff, ← iterate_linearMap_pow, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [LinearMap.map_smul, coeff_smul, iterate_linearMap_pow, Function.iterate_add_apply]
  have hdouble :
      ∑ r ∈ Finset.range (N + 1),
        (r.factorial : ℂ)⁻¹ * a ^ r * coeff e (B^[r] (expDerivHom b B hB f)) =
      ∑ k ∈ Finset.range (N + 1),
        ∑ r ∈ Finset.range (k + 1),
          (r.factorial : ℂ)⁻¹ * ((k - r).factorial : ℂ)⁻¹ * a ^ r * b ^ (k - r) *
            coeff e (B^[k] f) := by
    have hrew :
        (∑ r ∈ Finset.range (N + 1),
            (r.factorial : ℂ)⁻¹ * a ^ r * coeff e (B^[r] (expDerivHom b B hB f))) =
          ∑ r ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N + 1),
            (r.factorial : ℂ)⁻¹ * a ^ r * ((s.factorial : ℂ)⁻¹ * b ^ s * coeff e (B^[r + s] f)) :=
      Finset.sum_congr rfl fun r hr ↦ by rw [hterm r hr, Finset.mul_sum]
    rw [hrew]
    let T := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
      (fun rs : ℕ × ℕ ↦ rs.1 + rs.2 ≤ N)
    have hsub : T ⊆ Finset.range (N + 1) ×ˢ Finset.range (N + 1) := Finset.filter_subset _ _
    have h1 :
        ∑ r ∈ Finset.range (N + 1), ∑ s ∈ Finset.range (N + 1),
          (r.factorial : ℂ)⁻¹ * a ^ r * ((s.factorial : ℂ)⁻¹ * b ^ s * coeff e (B^[r + s] f)) =
        ∑ rs ∈ T,
          (rs.1.factorial : ℂ)⁻¹ * a ^ rs.1 *
            ((rs.2.factorial : ℂ)⁻¹ * b ^ rs.2 * coeff e (B^[rs.1 + rs.2] f)) := by
      rw [← Finset.sum_product']
      refine (Finset.sum_subset hsub ?_).symm
      intro ⟨r, s⟩ hrs_mem hrs
      simp only [Finset.mem_product, Finset.mem_range] at hrs_mem
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at hrs
      have hgt : N < r + s := by
        by_contra hle
        exact absurd (Nat.le_of_not_lt hle) (hrs hrs_mem)
      rw [iterate_eq_zero_of_degree_lt hB (r + s) f hgt, mul_zero, mul_zero]
    rw [h1, Finset.sum_sigma' (Finset.range (N + 1)) (fun k ↦ Finset.range (k + 1))]
    refine Finset.sum_nbij' (fun ⟨r, s⟩ ↦ ⟨r + s, r⟩) (fun ⟨k, r⟩ ↦ (r, k - r))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨r, s⟩ hrs
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hrs
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · rintro ⟨k, r⟩ hkr
      simp only [Finset.mem_sigma, Finset.mem_range] at hkr
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨r, s⟩ hrs
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hrs
      exact Prod.ext rfl (by dsimp only; omega)
    · rintro ⟨k, r⟩ hkr
      simp only [Finset.mem_sigma, Finset.mem_range] at hkr
      exact Sigma.ext (by dsimp only; omega) HEq.rfl
    · rintro ⟨r, s⟩ hrs
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hrs
      have hs : (r + s) - r = s := by omega
      dsimp only
      rw [hs]
      ring
  rw [hdouble]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsumk :
      ∑ r ∈ Finset.range (k + 1),
        (r.factorial : ℂ)⁻¹ * ((k - r).factorial : ℂ)⁻¹ * a ^ r * b ^ (k - r) *
          coeff e (B^[k] f) =
      (k.factorial : ℂ)⁻¹ * (∑ r ∈ Finset.range (k + 1), a ^ r * b ^ (k - r) * (k.choose r : ℂ)) *
        coeff e (B^[k] f) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    calc (r.factorial : ℂ)⁻¹ * ((k - r).factorial : ℂ)⁻¹ * a ^ r * b ^ (k - r) *
          coeff e (B^[k] f)
        = ((r.factorial : ℂ)⁻¹ * ((k - r).factorial : ℂ)⁻¹) *
            (a ^ r * b ^ (k - r)) * coeff e (B^[k] f) := by ring
      _ = ((k.factorial : ℂ)⁻¹ * (k.choose r : ℂ)) *
            (a ^ r * b ^ (k - r)) * coeff e (B^[k] f) := by
            rw [choose_inv_fac k r hrk]
      _ = (k.factorial : ℂ)⁻¹ * (a ^ r * b ^ (k - r) * (k.choose r : ℂ)) *
            coeff e (B^[k] f) := by ring
  rw [hsumk, ← add_pow a b k]

/-- Formal `ℂ`-algebra automorphism `exp(t B) : FormalSeries d ≃ₐ[ℂ] FormalSeries d` for any
degree-raising derivation `B` (`RaisesDeg B`). -/
noncomputable def expDeriv (t : ℂ) (B : FormalVF d) (hB : RaisesDeg B) :
    FormalSeries d ≃ₐ[ℂ] FormalSeries d :=
  AlgEquiv.ofAlgHom (expDerivHom t B hB) (expDerivHom (-t) B hB)
    (by rw [expDerivHom_comp, add_neg_cancel, expDerivHom_zero])
    (by rw [expDerivHom_comp, neg_add_cancel, expDerivHom_zero])

@[simp] theorem expDeriv_apply (t : ℂ) (B : FormalVF d) (hB : RaisesDeg B) (f : FormalSeries d) :
    expDeriv t B hB f = expDerivHom t B hB f := by rfl

@[simp] theorem expDeriv_symm (t : ℂ) (B : FormalVF d) (hB : RaisesDeg B) :
    (expDeriv t B hB).symm = expDeriv (-t) B hB := by
  ext f
  rfl

theorem coeff_expDeriv (t : ℂ) (B : FormalVF d) (hB : RaisesDeg B) (f : FormalSeries d)
    (e : Fin d →₀ ℕ) :
    coeff e (expDeriv t B hB f) =
      ∑ r ∈ Finset.range (e.degree + 1),
        (r.factorial : ℂ)⁻¹ * t ^ r * coeff e (B^[r] f) :=
  coeff_expDerivHom t B hB f e

theorem expDeriv_zero (B : FormalVF d) (hB : RaisesDeg B) :
    expDeriv 0 B hB = AlgEquiv.refl := by
  refine AlgEquiv.ext fun f ↦ ?_
  simp

theorem expDeriv_trans (a b : ℂ) (B : FormalVF d) (hB : RaisesDeg B) :
    (expDeriv b B hB).trans (expDeriv a B hB) = expDeriv (a + b) B hB := by
  refine AlgEquiv.ext fun f ↦ ?_
  have h := AlgHom.congr_fun (expDerivHom_comp a b B hB) f
  simpa [AlgEquiv.trans_apply] using h

end DerivationExp

/-! ### 2. Conjugation of derivations and infinitesimal Hadamard expansion -/

section Conjugation

variable {d : ℕ}

/-- Conjugation `Φ ∘ X ∘ Φ.symm` of a formal derivation `X` by an algebra automorphism `Φ`. -/
noncomputable def conjDeriv (Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d) (X : FormalVF d) :
    FormalVF d where
  toLinearMap := Φ.toLinearMap ∘ₗ X.toLinearMap ∘ₗ Φ.symm.toLinearMap
  map_one_eq_zero' := by simp
  leibniz' f g := by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply,
      Derivation.coeFn_coe, map_mul, Derivation.leibniz, map_add, AlgEquiv.apply_symm_apply,
      smul_eq_mul]

@[simp] theorem conjDeriv_apply (Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d) (X : FormalVF d)
    (f : FormalSeries d) :
    conjDeriv Φ X f = Φ (X (Φ.symm f)) := by rfl

theorem conjDeriv_refl (X : FormalVF d) : conjDeriv AlgEquiv.refl X = X := by
  ext f
  simp

theorem conjDeriv_trans (Φ Ψ : FormalSeries d ≃ₐ[ℂ] FormalSeries d) (X : FormalVF d) :
    conjDeriv (Φ.trans Ψ) X = conjDeriv Ψ (conjDeriv Φ X) := by
  ext f
  simp

theorem conjDeriv_add (Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d) (X Y : FormalVF d) :
    conjDeriv Φ (X + Y) = conjDeriv Φ X + conjDeriv Φ Y := by
  ext f
  simp

theorem conjDeriv_smul (Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d) (c : ℂ) (X : FormalVF d) :
    conjDeriv Φ (c • X) = c • conjDeriv Φ X := by
  ext f
  simp

theorem conjDeriv_lie (Φ : FormalSeries d ≃ₐ[ℂ] FormalSeries d) (X Y : FormalVF d) :
    conjDeriv Φ ⁅X, Y⁆ = ⁅conjDeriv Φ X, conjDeriv Φ Y⁆ := by
  ext f
  simp [Derivation.commutator_apply]

/-- Infinitesimal conjugation `exp(-t B) ∘ X ∘ exp(t B) = ∑_{r ≥ 0} (r!)⁻¹ t^r (ad_B)^r(X)`. -/
noncomputable def infConj (t : ℂ) (B : FormalVF d) (hB : RaisesDeg B) (X : FormalVF d) :
    FormalVF d :=
  conjDeriv (expDeriv (-t) B hB) X

@[simp] theorem infConj_apply (t : ℂ) (B : FormalVF d) (hB : RaisesDeg B) (X : FormalVF d)
    (f : FormalSeries d) :
    infConj t B hB X f = expDeriv (-t) B hB (X (expDeriv t B hB f)) := by
  simp [infConj]

@[simp] theorem infConj_zero (B : FormalVF d) (hB : RaisesDeg B) (X : FormalVF d) :
    infConj 0 B hB X = X := by
  simp [infConj, expDeriv_zero, conjDeriv_refl]

theorem infConj_add (t : ℂ) (B : FormalVF d) (hB : RaisesDeg B) (X Y : FormalVF d) :
    infConj t B hB (X + Y) = infConj t B hB X + infConj t B hB Y :=
  conjDeriv_add _ X Y

theorem infConj_smul (t : ℂ) (B : FormalVF d) (hB : RaisesDeg B) (c : ℂ) (X : FormalVF d) :
    infConj t B hB (c • X) = c • infConj t B hB X :=
  conjDeriv_smul _ c X

theorem infConj_lie (t : ℂ) (B : FormalVF d) (hB : RaisesDeg B) (X Y : FormalVF d) :
    infConj t B hB ⁅X, Y⁆ = ⁅infConj t B hB X, infConj t B hB Y⁆ :=
  conjDeriv_lie _ X Y

private lemma iterate_comp_derivation_eq_zero {B : FormalVF d} (hB : RaisesDeg B)
    (X : FormalVF d) (f : FormalSeries d) {e : Fin d →₀ ℕ} {i j : ℕ}
    (hij : e.degree + 1 < i + j) :
    coeff e (B^[i] (X (B^[j] f))) = 0 := by
  cases j with
  | zero =>
    have hi : e.degree < i := by omega
    exact iterate_eq_zero_of_degree_lt hB i (X f) hi
  | succ j =>
    have hj : ∀ m : Fin d →₀ ℕ, m.degree < j + 1 → coeff m (B^[j + 1] f) = 0 :=
      fun m hm ↦ iterate_eq_zero_of_degree_lt hB (j + 1) f hm
    have hX : ∀ u : Fin d →₀ ℕ, u.degree < j → coeff u (X (B^[j + 1] f)) = 0 :=
      fun u hu ↦ coeff_derivation_eq_zero_of_lt_add_two X hj hu
    exact iterate_raisesDeg hB i j hX (by omega)

/-- Exact finite-polynomial Hadamard expansion of `infConj t B hB X` at any monomial `e`. -/
theorem coeff_infConj (t : ℂ) (B : FormalVF d) (hB : RaisesDeg B) (X : FormalVF d)
    (f : FormalSeries d) (e : Fin d →₀ ℕ) :
    coeff e (infConj t B hB X f) =
      ∑ k ∈ Finset.range (e.degree + 2),
        t ^ k * coeff e ((expAdSeries B.toLinearMap X.toLinearMap).coeff k f) := by
  let N := e.degree
  let S : FormalSeries d :=
    ∑ j ∈ Finset.range (N + 2), ((j.factorial : ℂ)⁻¹ * t ^ j) • (B^[j] f)
  have hS : ∀ m : Fin d →₀ ℕ, m.degree < N + 2 →
      coeff m (expDeriv t B hB f - S) = 0 := by
    intro m hm
    rw [map_sub, coeff_expDeriv, sub_eq_zero, map_sum]
    simp_rw [coeff_smul]
    have hsub : Finset.range (m.degree + 1) ⊆ Finset.range (N + 2) :=
      Finset.range_mono (by omega)
    refine Finset.sum_subset hsub ?_
    intro j _ hj
    have hlt : m.degree < j := by
      simp only [Finset.mem_range, not_lt] at hj; exact hj
    rw [iterate_eq_zero_of_degree_lt hB j f hlt, mul_zero]
  have hXdiff : ∀ u : Fin d →₀ ℕ, u.degree < N + 1 →
      coeff u (X (expDeriv t B hB f - S)) = 0 :=
    fun u hu ↦ coeff_derivation_eq_zero_of_lt_add_two X hS hu
  have hterm : ∀ i ∈ Finset.range (N + 1),
      coeff e (B^[i] (X (expDeriv t B hB f))) =
        ∑ j ∈ Finset.range (N + 2),
          ((j.factorial : ℂ)⁻¹ * t ^ j) * coeff e (B^[i] (X (B^[j] f))) := by
    intro i _
    have hdiff : coeff e (B^[i] (X (expDeriv t B hB f)) - B^[i] (X S)) = 0 := by
      rw [← iterate_linearMap_pow, ← iterate_linearMap_pow, ← map_sub, ← map_sub,
        iterate_linearMap_pow]
      exact iterate_raisesDeg hB i (N + 1) hXdiff (by omega)
    rw [map_sub, sub_eq_zero] at hdiff
    rw [hdiff, ← iterate_linearMap_pow, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [X.map_smul, LinearMap.map_smul, coeff_smul, iterate_linearMap_pow]
  rw [infConj_apply, coeff_expDeriv]
  have hrew :
      (∑ i ∈ Finset.range (N + 1),
          (i.factorial : ℂ)⁻¹ * (-t) ^ i * coeff e (B^[i] (X (expDeriv t B hB f)))) =
        ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 2),
          (i.factorial : ℂ)⁻¹ * (-t) ^ i *
            ((j.factorial : ℂ)⁻¹ * t ^ j * coeff e (B^[i] (X (B^[j] f)))) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hterm i hi, Finset.mul_sum]
  rw [hrew]
  let T := (Finset.range (N + 2) ×ˢ Finset.range (N + 2)).filter
    (fun ij : ℕ × ℕ ↦ ij.1 + ij.2 ≤ N + 1)
  have hsubT :
      Finset.range (N + 1) ×ˢ Finset.range (N + 2) ∩ T ⊆
        Finset.range (N + 1) ×ˢ Finset.range (N + 2) :=
    Finset.inter_subset_left
  have hsum1 :
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 2),
        (i.factorial : ℂ)⁻¹ * (-t) ^ i * ((j.factorial : ℂ)⁻¹ * t ^ j *
          coeff e (B^[i] (X (B^[j] f)))) =
      ∑ ij ∈ T,
        (ij.1.factorial : ℂ)⁻¹ * (-t) ^ ij.1 * ((ij.2.factorial : ℂ)⁻¹ * t ^ ij.2 *
          coeff e (B^[ij.1] (X (B^[ij.2] f)))) := by
    rw [← Finset.sum_product']
    have hA :
        ∑ ij ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 2),
          (ij.1.factorial : ℂ)⁻¹ * (-t) ^ ij.1 * ((ij.2.factorial : ℂ)⁻¹ * t ^ ij.2 *
            coeff e (B^[ij.1] (X (B^[ij.2] f)))) =
        ∑ ij ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 2) ∩ T,
          (ij.1.factorial : ℂ)⁻¹ * (-t) ^ ij.1 * ((ij.2.factorial : ℂ)⁻¹ * t ^ ij.2 *
            coeff e (B^[ij.1] (X (B^[ij.2] f)))) := by
      refine (Finset.sum_subset hsubT ?_).symm
      intro ⟨i, j⟩ hij_mem hij
      simp only [Finset.mem_inter, T, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hij
      simp only [Finset.mem_product, Finset.mem_range] at hij_mem
      have hgt : N + 1 < i + j := by
        by_contra hle
        exact hij ⟨hij_mem, ⟨⟨Nat.lt_succ_of_lt hij_mem.1, hij_mem.2⟩, by omega⟩⟩
      rw [iterate_comp_derivation_eq_zero hB X f hgt, mul_zero, mul_zero]
    rw [hA]
    have hsub2 : Finset.range (N + 1) ×ˢ Finset.range (N + 2) ∩ T ⊆ T := Finset.inter_subset_right
    refine Finset.sum_subset hsub2 ?_
    intro ⟨i, j⟩ hijT hij
    have hi : N < i := by
      have hijT' := hijT
      simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_range] at hij
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hijT'
      by_contra hle
      exact hij ⟨⟨by omega, hijT'.1.2⟩, hijT⟩
    rw [iterate_eq_zero_of_degree_lt hB i (X (B^[j] f)) hi, mul_zero, mul_zero]
  rw [hsum1]
  have hreidx :
      ∑ ij ∈ T,
        (ij.1.factorial : ℂ)⁻¹ * (-t) ^ ij.1 * ((ij.2.factorial : ℂ)⁻¹ * t ^ ij.2 *
          coeff e (B^[ij.1] (X (B^[ij.2] f)))) =
      ∑ x ∈ (Finset.range (N + 2)).sigma (fun k ↦ Finset.range (k + 1)),
        (x.2.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ x.2 * ((x.1 - x.2).factorial : ℂ)⁻¹ *
          coeff e (((B.toLinearMap ^ x.2) ∘ₗ X.toLinearMap ∘ₗ
            (B.toLinearMap ^ (x.1 - x.2))) f) * t ^ x.1 := by
    refine Finset.sum_nbij' (fun ⟨i, j⟩ ↦ ⟨i + j, i⟩) (fun ⟨k, i⟩ ↦ (i, k - i))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hij
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · rintro ⟨k, i⟩ hki
      simp only [Finset.mem_sigma, Finset.mem_range] at hki
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨i, j⟩ hij
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
      exact Prod.ext rfl (by dsimp only; omega)
    · rintro ⟨k, i⟩ hki
      simp only [Finset.mem_sigma, Finset.mem_range] at hki
      exact Sigma.ext (by dsimp only; omega) HEq.rfl
    · rintro ⟨i, j⟩ hij
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
      have hj : (i + j) - i = j := by omega
      dsimp only
      rw [hj, LinearMap.comp_apply, LinearMap.comp_apply, iterate_linearMap_pow,
        iterate_linearMap_pow, Derivation.coeFn_coe, neg_eq_neg_one_mul t, mul_pow]
      have hpow : t ^ i * t ^ j = t ^ (i + j) := (pow_add t i j).symm
      calc (i.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ i * t ^ i) *
            ((j.factorial : ℂ)⁻¹ * t ^ j * coeff e (B^[i] (X (B^[j] f))))
          = (i.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ i * (j.factorial : ℂ)⁻¹ *
              coeff e (B^[i] (X (B^[j] f))) * (t ^ i * t ^ j) := by ring
        _ = _ := by rw [hpow]
  rw [hreidx, ← Finset.sum_sigma' (Finset.range (N + 2)) (fun k ↦ Finset.range (k + 1))
    fun k i ↦ (i.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ i * ((k - i).factorial : ℂ)⁻¹ *
      coeff e (((B.toLinearMap ^ i) ∘ₗ X.toLinearMap ∘ₗ (B.toLinearMap ^ (k - i))) f) * t ^ k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, mul_comm _ (t ^ k)]
  congr 1
  rw [← expNeg_mul_const_mul_exp B.toLinearMap X.toLinearMap, OpSeries.coeff_mul_range,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [OpSeries.coeff_mul_const, coeff_expOp, coeff_expOp,
    (neg_one_smul ℂ B.toLinearMap).symm, smul_pow]
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.smul_apply, coeff_smul,
    LinearMap.comp_apply]
  ring

end Conjugation

section SignCounterexample

/-- Concrete counterexample showing that for `d = 2`, `λ = (1, -1)`, `c = (1, 0)`, and
`Bc = x₀² ∂₀` (a nonzero homogeneous prepared derivation with `weight λ c = 1 ≠ 0`),
`[Bc, X_lin] ≠ ω(c) • Bc` (`main.tex:340`) and the `ε¹`-coefficient of
`exp(ε Bc) ∘ X_lin ∘ exp(-ε Bc)` (`main.tex:189, 332`) disagrees with `expAdSeries Bc X_lin`
(`main.tex:158-163`). -/
theorem exists_counterexample_infConj_sign :
    ∃ (lam : Fin 2 → ℂ) (c : Fin 2 → ℤ) (Bc : FormalVF 2),
      IsPreparedIndex c ∧ IsHomogDeriv c Bc ∧ Bc ≠ 0 ∧ weight lam c ≠ 0 ∧
      ⁅Bc, linearVF lam⁆ ≠ weight lam c • Bc ∧
      (expOp Bc.toLinearMap * OpSeries.const (linearVF lam).toLinearMap *
          expOp (-Bc.toLinearMap)).coeff 1 ≠
        (expAdSeries Bc.toLinearMap (linearVF lam).toLinearMap).coeff 1 := by
  let lam : Fin 2 → ℂ := ![1, -1]
  let c : Fin 2 → ℤ := ![1, 0]
  let Bc : FormalVF 2 := MvPowerSeries.mkDerivation ℂ (Fin 2)
    (fun i ↦ if i = 0 then (MvPowerSeries.X 0 ^ 2 : FormalSeries 2) else 0)
  have hx0sq : (MvPowerSeries.X (0 : Fin 2) ^ 2 : FormalSeries 2) =
      monomial (Finsupp.single 0 2) 1 := by
    rw [sq, X_def, monomial_mul_monomial, mul_one, ← Finsupp.single_add]
  have hBcX0 : coeff (Finsupp.single 0 2) (Bc (MvPowerSeries.X 0)) = 1 := by
    dsimp only [Bc]; rw [mkDerivation_X]; simp [hx0sq]
  have hc_prep : IsPreparedIndex c :=
    isPreparedIndex_iff.mpr
      ⟨⟨0, by simp [c], fun j _ ↦ by fin_cases j <;> simp [c]⟩,
        by simp [totalDeg_def, Fin.sum_univ_two, c]⟩
  have hBc_hom : IsHomogDeriv c Bc := by
    rw [isHomogDeriv_iff]
    intro j e he
    dsimp only [Bc]
    rw [mkDerivation_X]
    fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte, hx0sq, coeff_monomial]
      split_ifs with h
      · exfalso; apply he; subst h; ext k; fin_cases k <;> simp [c]
      · rfl
    · simp
  have hBc_ne : Bc ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun D : FormalVF 2 ↦ coeff (Finsupp.single 0 2) (D (MvPowerSeries.X 0))) h
    simp [hBcX0] at h0
  have hw : weight lam c = 1 := by simp [weight_def, Fin.sum_univ_two, lam, c]
  have hlie_val : (⁅Bc, linearVF lam⁆ : FormalVF 2) = (-1 : ℂ) • Bc := by
    rw [← lie_skew, hBc_hom.lie_linearVF, hw, one_smul, ← neg_one_smul ℂ Bc]
  have hlie_ne : ⁅Bc, linearVF lam⁆ ≠ weight lam c • Bc := by
    intro h
    rw [hlie_val, hw, one_smul] at h
    have h0 := congrArg (fun D : FormalVF 2 ↦ coeff (Finsupp.single 0 2) (D (MvPowerSeries.X 0)))
      h
    simp only [smul_apply, coeff_smul, hBcX0] at h0
    norm_num at h0
  have hser_ne :
      (expOp Bc.toLinearMap * OpSeries.const (linearVF lam).toLinearMap *
          expOp (-Bc.toLinearMap)).coeff 1 ≠
        (expAdSeries Bc.toLinearMap (linearVF lam).toLinearMap).coeff 1 := by
    intro h
    have hc1 :
        (expOp Bc.toLinearMap * OpSeries.const (linearVF lam).toLinearMap *
            expOp (-Bc.toLinearMap)).coeff 1 =
          adRight (-Bc.toLinearMap) (linearVF lam).toLinearMap := by
      have hneg : (expOp (-(-Bc.toLinearMap)) * OpSeries.const (linearVF lam).toLinearMap *
          expOp (-Bc.toLinearMap)).coeff 1 =
          (expAdSeries (-Bc.toLinearMap) (linearVF lam).toLinearMap).coeff 1 := by
        rw [expNeg_mul_const_mul_exp]
      rw [neg_neg] at hneg
      rw [hneg, coeff_expAdSeries, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
        Function.iterate_one]
    have hc2 :
        (expAdSeries Bc.toLinearMap (linearVF lam).toLinearMap).coeff 1 =
          adRight Bc.toLinearMap (linearVF lam).toLinearMap := by
      rw [coeff_expAdSeries, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
        Function.iterate_one]
    rw [hc1, hc2, show (-Bc.toLinearMap : Module.End ℂ (FormalSeries 2)) = (-Bc).toLinearMap from
      rfl, adRight_derivation, adRight_derivation] at h
    have h0 := congrArg (fun T : Module.End ℂ (FormalSeries 2) ↦
      coeff (Finsupp.single 0 2) (T (MvPowerSeries.X 0))) h
    have hneg_lie : (⁅linearVF lam, -Bc⁆ : FormalVF 2) = -Bc := by
      refine Derivation.ext fun f ↦ ?_
      have hpos := congrArg (fun D : FormalVF 2 ↦ D f) (hBc_hom.lie_linearVF lam)
      rw [hw, one_smul, Derivation.commutator_apply] at hpos
      simp only [Derivation.commutator_apply, map_neg, neg_apply]
      calc
        -(linearVF lam) (Bc f) - -Bc ((linearVF lam) f) =
            -((linearVF lam) (Bc f) - Bc ((linearVF lam) f)) := by abel
        _ = -(Bc f) := congrArg Neg.neg hpos
    have hpos_lie : (⁅linearVF lam, Bc⁆ : FormalVF 2) = Bc := by
      rw [hBc_hom.lie_linearVF, hw, one_smul]
    change coeff (Finsupp.single 0 2) ((⁅linearVF lam, -Bc⁆ : FormalVF 2) (MvPowerSeries.X 0)) =
        coeff (Finsupp.single 0 2) ((⁅linearVF lam, Bc⁆ : FormalVF 2) (MvPowerSeries.X 0)) at h0
    rw [hneg_lie, hpos_lie, neg_apply, map_neg, hBcX0] at h0
    norm_num at h0
  exact ⟨lam, c, Bc, hc_prep, hBc_hom, hBc_ne, by rw [hw]; norm_num, hlie_ne, hser_ne⟩

end SignCounterexample

end Papers.arxiv_2601_05382
