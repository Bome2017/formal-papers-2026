module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karsten Müller, "Gain Bounds for Diagonal
   Superelliptic Equations under the Strong ABC Conjecture", arXiv:2602.19061,
   https://arxiv.org/abs/2602.19061. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2602.19061/README.md.
-/

public import Papers.arxiv_2602_19061.QualityAsymptotics
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter

import PaperLib.NumberTheory.Diophantine.AbcExceptional
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quality Lower Bounds, Asymptotics, and Exponent Restrictions

This module formalizes Sections 5 and 8 of Karsten Müller's *Gain Bounds for Diagonal
Superelliptic Equations under the Strong ABC Conjecture* (`arXiv:2602.19061v1`) in Lean with
standard axioms.

## Main declarations

* `lower_bound_superellipticQuality`, `lower_bound_superellipticQuality_unit_coeffs`,
  `one_half_lt_superellipticQuality_sq`, `tendsto_unit_quality_lower_bound`,
  `tendsto_structuralApproxGainMin`, `tendsto_general_quality_lower_bound`,
  `finite_coprime_triples_quality_ge_of_abcConjecture`,
  `finite_diagSuperellipticSol_quality_ge_of_abcConjecture`: unconditional quality lower bounds
  (Theorem 5), `n → ∞` convergence to `1` (§5.1), and qualitative ABC finiteness.
* `exponent_lt_of_approxGain`, `exponent_lt_of_approxGain_unit_coeffs`,
  `exponent_lt_of_approxGain_le`, `exponent_lt_of_approxGain_le_unit_coeffs`,
  `finite_exponents_of_approxGain_le`: exponent bounds and finiteness under `G_a` bounds (§8).

## Source correspondence

* `Power_bound_superelliptic.tex`, lines 137–165 (§5, Theorem 5 and §5.1).
* `Power_bound_superelliptic.tex`, lines 255–258 (§8).
-/

public section

open UniqueFactorizationMonoid

namespace Papers.arxiv_2602_19061

private lemma log_radical_pos_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    0 < Real.log ((radical m : ℕ) : ℝ) :=
  Real.log_pos (by exact_mod_cast (by have := Nat.two_le_radical_iff.mpr hm; omega : 1 < radical m))

private lemma log_termProduct_eq {x y A B k : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hA : 1 ≤ A)
    (hB : 1 ≤ B) (hk : 1 ≤ k) :
    Real.log ((termProduct x y A B k : ℕ) : ℝ) = Real.log (x : ℝ) + Real.log (y : ℝ) +
      Real.log (A : ℝ) + Real.log (B : ℝ) + Real.log (k : ℝ) := by
  simp only [termProduct_def, Nat.cast_mul]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]

private lemma IsPosSuperellipticSol.log_ax_pow_lt {n x y A B k : ℕ}
    (h : IsPosSuperellipticSol n x y A B k) :
    Real.log (A : ℝ) + (n : ℝ) * Real.log (x : ℝ) < Real.log ((B * y ^ n : ℕ) : ℝ) := by
  have hA0 : (A : ℝ) ≠ 0 := by exact_mod_cast (by linarith [h.one_le_A] : A ≠ 0)
  have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast (by linarith [h.one_le_x] : x ≠ 0)
  have hlog := Real.log_lt_log (by exact_mod_cast h.ax_pow_pos)
    (by exact_mod_cast h.ax_pow_lt_by_pow : ((A * x ^ n : ℕ) : ℝ) < ((B * y ^ n : ℕ) : ℝ))
  rwa [Nat.cast_mul, Nat.cast_pow, Real.log_mul hA0 (pow_ne_zero n hx0), Real.log_pow] at hlog

private lemma log_by_pow_eq {n y B : ℕ} (hy : 2 ≤ y) (hB : 1 ≤ B) :
    Real.log ((B * y ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log (y : ℝ) + Real.log (B : ℝ) := by
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  have hy0 : (y : ℝ) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast (by omega : y ≠ 0))
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul hB0 hy0, Real.log_pow]; ring

/-! ### Section 5: Unconditional Lower Bound for `q`, Asymptotics, and ABC Finiteness -/

section QualityLowerBounds
variable {n x y A B k : ℕ}

/-- Unconditional lower bound on `q` (Theorem 5) for any positive solution
`B * y ^ n = A * x ^ n + k` (`y ≥ 2`):
`n / (n + 2 + ((n - 1) * ln(A * B)) / ln(B * y ^ n)) < superellipticQuality`. -/
theorem lower_bound_superellipticQuality (hn : 1 ≤ n) (hx : 1 ≤ x) (hy : 2 ≤ y) (hA : 1 ≤ A)
    (hB : 1 ≤ B) (hk : 1 ≤ k) (heq : B * y ^ n = A * x ^ n + k) :
    (n : ℝ) / ((n : ℝ) + 2 +
        ((n : ℝ) - 1) * Real.log ((A * B : ℕ) : ℝ) / Real.log ((B * y ^ n : ℕ) : ℝ)) <
      superellipticQuality n x y A B k := by
  have hSol : IsPosSuperellipticSol n x y A B k :=
    (isPosSuperellipticSol_iff ..).mpr ⟨hn, hx, hy, hA, hB, hk, heq⟩
  rw [← structuralApproxGainMin_eq_div_log_by_pow hn hy hB]
  exact hSol.structuralApproxGainMin_lt_approxGain.trans_le hSol.approxGain_le_superellipticQuality

/-- Specialization of `lower_bound_superellipticQuality` to coprime superelliptic solutions. -/
theorem IsCoprimeSuperellipticSol.lower_bound_superellipticQuality
    (h : IsCoprimeSuperellipticSol n x y A B k) :
    (n : ℝ) / ((n : ℝ) + 2 +
        ((n : ℝ) - 1) * Real.log ((A * B : ℕ) : ℝ) / Real.log ((B * y ^ n : ℕ) : ℝ)) <
      superellipticQuality n x y A B k :=
  Papers.arxiv_2602_19061.lower_bound_superellipticQuality h.isPosSuperellipticSol.one_le_n
    h.one_le_x h.two_le_y h.one_le_A h.one_le_B h.one_le_k h.eq_pow_add

/-- Specialization of `lower_bound_superellipticQuality` to `IsDiagSuperellipticSol`. -/
theorem IsDiagSuperellipticSol.lower_bound_superellipticQuality
    (h : IsDiagSuperellipticSol n x y A B k) :
    (n : ℝ) / ((n : ℝ) + 2 +
        ((n : ℝ) - 1) * Real.log ((A * B : ℕ) : ℝ) / Real.log ((B * y ^ n : ℕ) : ℝ)) <
      superellipticQuality n x y A B k :=
  h.isCoprimeSuperellipticSol.lower_bound_superellipticQuality

/-- Specialization of `lower_bound_superellipticQuality` to `DiagSuperellipticSol`. -/
theorem DiagSuperellipticSol.lower_bound_superellipticQuality (s : DiagSuperellipticSol) :
    (s.n : ℝ) / ((s.n : ℝ) + 2 +
        ((s.n : ℝ) - 1) * Real.log ((s.A * s.B : ℕ) : ℝ) /
          Real.log ((s.B * s.y ^ s.n : ℕ) : ℝ)) <
      superellipticQuality s.n s.x s.y s.A s.B s.k :=
  s.isDiagSuperellipticSol.lower_bound_superellipticQuality

/-- For `A = B = 1`, every positive solution to `y ^ n = x ^ n + k` (`y ≥ 2`) satisfies
`(n : ℝ) / ((n : ℝ) + 2) < superellipticQuality n x y 1 1 k`. -/
theorem lower_bound_superellipticQuality_unit_coeffs (hn : 1 ≤ n) (hx : 1 ≤ x) (hy : 2 ≤ y)
    (hk : 1 ≤ k) (heq : y ^ n = x ^ n + k) :
    (n : ℝ) / ((n : ℝ) + 2) < superellipticQuality n x y 1 1 k := by
  simpa using lower_bound_superellipticQuality (A := 1) (B := 1) hn hx hy le_rfl le_rfl hk
    (by simpa using heq)

/-- For `n = 2` and `A = B = 1`, every positive solution to `y ^ 2 = x ^ 2 + k` (`y ≥ 2`) satisfies
`1 / 2 < superellipticQuality 2 x y 1 1 k`. -/
theorem one_half_lt_superellipticQuality_sq (hx : 1 ≤ x) (hy : 2 ≤ y) (hk : 1 ≤ k)
    (heq : y ^ 2 = x ^ 2 + k) : (1 : ℝ) / 2 < superellipticQuality 2 x y 1 1 k := by
  have h := lower_bound_superellipticQuality_unit_coeffs (n := 2) (by decide) hx hy hk heq
  norm_num at h; exact h
end QualityLowerBounds

/-- Asymptotic convergence of `(n : ℝ) / ((n : ℝ) + 2) → 1` as `n → ∞` (§5.1). -/
theorem tendsto_unit_quality_lower_bound :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
  have heq : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 2)) = fun n : ℕ ↦ 1 - 2 / ((n : ℝ) + 2) := by
    ext n; have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    field_simp; ring
  rw [heq]
  have hatTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.sub (Filter.Tendsto.const_div_atTop hatTop 2)

/-- For fixed `y ≥ 2` and `A, B ≥ 1`, `structuralApproxGainMin n y A B → 1` as `n → ∞`. -/
theorem tendsto_structuralApproxGainMin {y A B : ℕ} (hy : 2 ≤ y) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    Filter.Tendsto (fun n : ℕ ↦ structuralApproxGainMin n y A B) Filter.atTop (nhds 1) := by
  have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlogB : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have hlogAB := Real.log_nonneg (x := ((A * B : ℕ) : ℝ)) (by exact_mod_cast Nat.mul_pos hA hB)
  have hterm1 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / (n : ℝ)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 2 / (n : ℝ)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (Filter.Tendsto.const_div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) 2)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  have hterm2 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) * Real.log ((A * B : ℕ) : ℝ) /
      ((n : ℝ) * ((n : ℝ) * Real.log (y : ℝ) + Real.log (B : ℝ)))) Filter.atTop (nhds 0) := by
    set K : ℝ := Real.log ((A * B : ℕ) : ℝ) / Real.log (y : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Filter.Tendsto.const_div_atTop tendsto_natCast_atTop_atTop K) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
      exact div_nonneg (mul_nonneg hn1 hlogAB) (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hly0 : Real.log (y : ℝ) ≠ 0 := hlogy.ne'
      calc ((n : ℝ) - 1) * Real.log ((A * B : ℕ) : ℝ) /
            ((n : ℝ) * ((n : ℝ) * Real.log (y : ℝ) + Real.log (B : ℝ)))
          ≤ ((n : ℝ) * Real.log ((A * B : ℕ) : ℝ)) /
              ((n : ℝ) * ((n : ℝ) * Real.log (y : ℝ))) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hlogAB)
              (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le)
        _ = K / (n : ℝ) := by simp only [K]; field_simp
  have hden : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / (n : ℝ) +
      ((n : ℝ) - 1) * Real.log ((A * B : ℕ) : ℝ) /
        ((n : ℝ) * ((n : ℝ) * Real.log (y : ℝ) + Real.log (B : ℝ)))) Filter.atTop (nhds 1) := by
    simpa using hterm1.add hterm2
  have hinv := Filter.Tendsto.div (tendsto_const_nhds (x := (1 : ℝ))) hden one_ne_zero
  simpa only [Pi.div_def, div_one, structuralApproxGainMin_def] using hinv

/-- Asymptotic convergence of the general quality lower bound to `1` as `n → ∞` (`y ≥ 2`,
`A, B ≥ 1`). -/
theorem tendsto_general_quality_lower_bound {y A B : ℕ} (hy : 2 ≤ y) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 2 +
      ((n : ℝ) - 1) * Real.log ((A * B : ℕ) : ℝ) / Real.log ((B * y ^ n : ℕ) : ℝ)))
      Filter.atTop (nhds 1) := by
  refine (tendsto_structuralApproxGainMin hy hA hB).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  exact structuralApproxGainMin_eq_div_log_by_pow hn hy hB

/-- Under the qualitative ABC conjecture (`TauCeti.AbcConjecture`), for every `q₀ > 1` only
finitely many coprime positive triples `(a, b, c)` with `a + b = c` satisfy
`q₀ ≤ abcTripleQuality a b c`. -/
theorem finite_coprime_triples_quality_ge_of_abcConjecture (hAbc : TauCeti.AbcConjecture)
    {q₀ : ℝ} (hq₀ : 1 < q₀) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ a + b = c ∧
      q₀ ≤ abcTripleQuality a b c}.Finite := by
  set ε : ℝ := (q₀ - 1) / (2 * q₀)
  have hε : 0 < ε := by positivity
  refine ((Nat.abcConjecture_iff_finite_abcExceptional.mp hAbc) ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hcop, habc, hq⟩
  refine ⟨ha, hb, hcop, habc, ?_⟩
  have hab1 : 1 ≤ a * b := Nat.mul_pos ha hb
  have hlogR := log_radical_pos_of_two_le (m := a * b * c) (by nlinarith)
  have hR_pos : 0 < ((radical (a * b * c) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.radical_pos _)
  have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 2 ≤ c)
  have hq₀_pos : 0 < q₀ := by linarith
  have hRq_le_c : ((radical (a * b * c) : ℕ) : ℝ) ^ q₀ ≤ (c : ℝ) := by
    rw [abcTripleQuality_def, le_div_iff₀ hlogR] at hq
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hR_pos q₀) (by linarith : (0 : ℝ) < c),
      Real.log_rpow hR_pos]
    exact hq
  have hR_le : ((radical (a * b * c) : ℕ) : ℝ) ≤ (c : ℝ) ^ (1 / q₀) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hR_pos.le q₀) hRq_le_c
      (one_div_nonneg.mpr hq₀_pos.le)
    rwa [← Real.rpow_mul hR_pos.le, mul_one_div_cancel hq₀_pos.ne', Real.rpow_one] at hpow
  have hexp : 1 / q₀ < 1 - ε := by
    dsimp [ε]; rw [← sub_pos]; field_simp; linarith
  exact hR_le.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by linarith) hexp)

/-- Under `TauCeti.AbcConjecture`, for every `q₀ > 1` (in particular `q₀ = 3 / 2` and `q₀ = 2`),
only finitely many non-trivial coprime diagonal superelliptic solutions `s : DiagSuperellipticSol`
have quality `q ≥ q₀`. -/
theorem finite_diagSuperellipticSol_quality_ge_of_abcConjecture (hAbc : TauCeti.AbcConjecture)
    {q₀ : ℝ} (hq₀ : 1 < q₀) :
    {s : DiagSuperellipticSol | q₀ ≤ superellipticQuality s.n s.x s.y s.A s.B s.k}.Finite := by
  let φ : DiagSuperellipticSol → ℕ × ℕ × ℕ := fun s ↦ (s.A * s.x ^ s.n, s.k, s.B * s.y ^ s.n)
  let S : Set DiagSuperellipticSol :=
    {s : DiagSuperellipticSol | q₀ ≤ superellipticQuality s.n s.x s.y s.A s.B s.k}
  have hfin_im : (φ '' S).Finite := by
    refine (finite_coprime_triples_quality_ge_of_abcConjecture hAbc hq₀).subset ?_
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨s.isPosSuperellipticSol.ax_pow_pos, s.one_le_k, s.coprime_ax_pow_k, s.eq.symm, ?_⟩
    rw [s.isPosSuperellipticSol.abcTripleQuality_eq_superellipticQuality]; exact hs
  have hfib : ∀ t ∈ φ '' S, ({s ∈ S | φ s = t}).Finite := by
    rintro ⟨a, b, c⟩ _
    let box : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
      Finset.Icc 0 a ×ˢ Finset.Icc 0 a ×ˢ Finset.Icc 0 c ×ˢ Finset.Icc 0 a ×ˢ Finset.Icc 0 c ×ˢ {b}
    have hinj : Function.Injective
        (fun s : DiagSuperellipticSol ↦ (s.n, s.x, s.y, s.A, s.B, s.k)) := by
      intro s₁ s₂ h; cases s₁; cases s₂
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
    have hpre : ((fun s : DiagSuperellipticSol ↦ (s.n, s.x, s.y, s.A, s.B, s.k)) ⁻¹'
        (box : Set (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))).Finite :=
      box.finite_toSet.preimage hinj.injOn
    refine hpre.subset fun s hs ↦ ?_
    have ha : s.A * s.x ^ s.n = a := congr_arg Prod.fst hs.2
    have hb : s.k = b := congr_arg (fun u ↦ u.2.1) hs.2
    have hc : s.B * s.y ^ s.n = c := congr_arg (fun u ↦ u.2.2) hs.2
    have hn_le : s.n ≤ a :=
      Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left s.two_le_x s.n).trans
        ((Nat.le_mul_of_pos_left _ s.one_le_A).trans ha.le))
    have hx_le : s.x ≤ a :=
      (Nat.le_self_pow (by linarith [s.two_le_n]) s.x).trans
        ((Nat.le_mul_of_pos_left _ s.one_le_A).trans ha.le)
    have hy_le : s.y ≤ c :=
      (Nat.le_self_pow (by linarith [s.two_le_n]) s.y).trans
        ((Nat.le_mul_of_pos_left _ s.one_le_B).trans hc.le)
    have hA_le : s.A ≤ a :=
      (Nat.le_mul_of_pos_right s.A (pow_pos (by linarith [s.two_le_x]) s.n)).trans ha.le
    have hB_le : s.B ≤ c :=
      (Nat.le_mul_of_pos_right s.B (pow_pos (by linarith [s.two_le_y]) s.n)).trans hc.le
    simp [box, hb, hn_le, hx_le, hy_le, hA_le, hB_le]
  exact (hfin_im.biUnion hfib).subset fun s hs ↦ Set.mem_biUnion ⟨s, hs, rfl⟩ ⟨hs, rfl⟩

/-! ### Section 8: Exponent Restrictions from Upper Bounds on `G_a` -/

private lemma exponent_lt_of_approxGain_of_le_y {b n x y A B k : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (hx : 1 ≤ x) (hy : b ≤ y) (hA : 1 ≤ A) (hB : 1 ≤ B) (hk : 1 ≤ k)
    (heq : B * y ^ n = A * x ^ n + k) :
    (n : ℝ) < approxGain n x y A B k * (2 + Real.log ((A * B * k : ℕ) : ℝ) / Real.log (b : ℝ)) := by
  have hy2 : 2 ≤ y := hb.trans hy
  have hSol : IsPosSuperellipticSol n x y A B k :=
    (isPosSuperellipticSol_iff ..).mpr ⟨hn, hx, hy2, hA, hB, hk, heq⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogP_pos := log_termProduct_pos hx hy2 hA hB hk
  have hlogP_sum := log_termProduct_eq hx (by omega : 1 ≤ y) hA hB hk
  have hA0 : (A : ℝ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
  have hB0 : (B : ℝ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hlogABk : Real.log ((A * B * k : ℕ) : ℝ) =
      Real.log (A : ℝ) + Real.log (B : ℝ) + Real.log (k : ℝ) := by
    simp only [Nat.cast_mul]; rw [Real.log_mul (by positivity) hk0, Real.log_mul hA0 hB0]
  have hlogAB_nonneg := add_nonneg (Real.log_nonneg (by exact_mod_cast hA : (1 : ℝ) ≤ A))
    (Real.log_nonneg (by exact_mod_cast hB : (1 : ℝ) ≤ B))
  have hlogABk_nonneg := Real.log_nonneg (x := ((A * B * k : ℕ) : ℝ))
    (by exact_mod_cast Nat.mul_pos (Nat.mul_pos hA hB) hk)
  have hlogC_eq := log_by_pow_eq (n := n) hy2 hB
  have hn_logP_lt : (n : ℝ) * Real.log ((termProduct x y A B k : ℕ) : ℝ) <
      2 * Real.log ((B * y ^ n : ℕ) : ℝ) + (n : ℝ) * Real.log ((A * B * k : ℕ) : ℝ) := by
    nlinarith [hlogP_sum, hlogABk, hSol.log_ax_pow_lt, hlogC_eq, hlogAB_nonneg]
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlogb_le_logy : Real.log (b : ℝ) ≤ Real.log (y : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < b)) (by exact_mod_cast hy)
  have hlogB_nonneg : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB)
  have hn_le_logC : (n : ℝ) ≤ Real.log ((B * y ^ n : ℕ) : ℝ) / Real.log (b : ℝ) := by
    rw [le_div_iff₀ hlogb_pos, hlogC_eq]; nlinarith
  have hn_logABk_le : (n : ℝ) * Real.log ((A * B * k : ℕ) : ℝ) ≤
      (Real.log ((A * B * k : ℕ) : ℝ) / Real.log (b : ℝ)) * Real.log ((B * y ^ n : ℕ) : ℝ) := by
    calc (n : ℝ) * Real.log ((A * B * k : ℕ) : ℝ)
        ≤ (Real.log ((B * y ^ n : ℕ) : ℝ) / Real.log (b : ℝ)) *
            Real.log ((A * B * k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hn_le_logC hlogABk_nonneg
      _ = (Real.log ((A * B * k : ℕ) : ℝ) / Real.log (b : ℝ)) *
            Real.log ((B * y ^ n : ℕ) : ℝ) := by ring
  rw [approxGain_def, hSol.max_eq_by_pow, div_mul_eq_mul_div, lt_div_iff₀ hlogP_pos]; linarith

/-- Intrinsic exponent bound in terms of `approxGain n x y A B k` (§8): any positive solution
`B * y ^ n = A * x ^ n + k` (`y ≥ 2`) satisfies `(n : ℝ) < G_a * (2 + ln(A * B * k) / ln 2)`. -/
theorem exponent_lt_of_approxGain {n x y A B k : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) (hy : 2 ≤ y)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hk : 1 ≤ k) (heq : B * y ^ n = A * x ^ n + k) :
    (n : ℝ) < approxGain n x y A B k * (2 + Real.log ((A * B * k : ℕ) : ℝ) / Real.log 2) := by
  simpa using exponent_lt_of_approxGain_of_le_y le_rfl hn hx hy hA hB hk heq

/-- Sharpened intrinsic exponent bound for `x ≥ 2` and `A = B = 1`: any positive solution
`y ^ n = x ^ n + k` (`x ≥ 2`) satisfies `(n : ℝ) < approxGain n x y 1 1 k * (2 + ln k / ln 3)`. -/
theorem exponent_lt_of_approxGain_unit_coeffs {n x y k : ℕ} (hn : 1 ≤ n) (hx : 2 ≤ x)
    (hk : 1 ≤ k) (heq : y ^ n = x ^ n + k) :
    (n : ℝ) < approxGain n x y 1 1 k * (2 + Real.log (k : ℝ) / Real.log 3) := by
  have hx_lt_y : x < y := by by_contra hxy; have := Nat.pow_le_pow_left (not_lt.mp hxy) n; omega
  simpa using exponent_lt_of_approxGain_of_le_y (b := 3) (A := 1) (B := 1) (by decide) hn
    (by omega) (by omega) le_rfl le_rfl hk (by simpa using heq)

/-- An upper bound `approxGain n x y A B k ≤ gMax` on any positive superelliptic solution restricts
the exponent `n` via `(n : ℝ) < gMax * (2 + ln(A * B * k) / ln 2)`. -/
theorem exponent_lt_of_approxGain_le {n x y A B k : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) (hy : 2 ≤ y)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hk : 1 ≤ k) (heq : B * y ^ n = A * x ^ n + k) {gMax : ℝ}
    (hGa : approxGain n x y A B k ≤ gMax) :
    (n : ℝ) < gMax * (2 + Real.log ((A * B * k : ℕ) : ℝ) / Real.log 2) :=
  (exponent_lt_of_approxGain hn hx hy hA hB hk heq).trans_le
    (mul_le_mul_of_nonneg_right hGa (by positivity))

/-- Sharpened exponent bound for `x ≥ 2` and `A = B = 1`: `approxGain n x y 1 1 k ≤ gMax` implies
`(n : ℝ) < gMax * (2 + ln k / ln 3)`. -/
theorem exponent_lt_of_approxGain_le_unit_coeffs {n x y k : ℕ} (hn : 1 ≤ n) (hx : 2 ≤ x)
    (hk : 1 ≤ k) (heq : y ^ n = x ^ n + k) {gMax : ℝ} (hGa : approxGain n x y 1 1 k ≤ gMax) :
    (n : ℝ) < gMax * (2 + Real.log (k : ℝ) / Real.log 3) :=
  (exponent_lt_of_approxGain_unit_coeffs hn hx hk heq).trans_le
    (mul_le_mul_of_nonneg_right hGa (by positivity))

/-- For fixed `A, B, k` and `gMax`, only finitely many exponents `n` admit a diagonal superelliptic
solution with `approxGain n x y A B k ≤ gMax`. -/
theorem finite_exponents_of_approxGain_le (A B k : ℕ) (gMax : ℝ) :
    {n : ℕ | ∃ x y : ℕ, IsDiagSuperellipticSol n x y A B k ∧
      approxGain n x y A B k ≤ gMax}.Finite := by
  set M : ℝ := gMax * (2 + Real.log ((A * B * k : ℕ) : ℝ) / Real.log 2)
  refine (Set.finite_Iic ⌈M⌉₊).subset fun n ⟨x, y, hSol, hGa⟩ ↦ ?_
  have hlt := exponent_lt_of_approxGain_le hSol.isPosSuperellipticSol.one_le_n
    hSol.isPosSuperellipticSol.one_le_x hSol.two_le_y hSol.one_le_A hSol.one_le_B hSol.one_le_k
    hSol.eq_pow_add hGa
  simp only [Set.mem_Iic]; exact_mod_cast hlt.le.trans (Nat.le_ceil M)

end Papers.arxiv_2602_19061

end
