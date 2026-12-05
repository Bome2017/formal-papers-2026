module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhicong Lin, Yongzhou Wen, Sherry H. F. Yan, "Bijective proofs of several conjectures on
   Jacobi permutations", arXiv:2608.11771, https://arxiv.org/abs/2608.11771. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2608_11771.AndreEquidistribution
public import Papers.arxiv_2608_11771.GeneratingFunction
public import Papers.arxiv_2608_11771.KppForestBijection
public import Papers.arxiv_2608_11771.SimsunPsiBijection

/-!
# Formalization Notes Counterexamples and Repaired Identities (`arXiv:2608.11771`)

Compiling counterexamples on genuine carriers and sharp repaired identities for the three minor
statement discrepancies observed in `Jacobi-V0804.tex`
(`arXiv:2608.11771`), proved under standard Lean axioms.

## Main declarations

- `eta_line1181_offset_counterexample`: disproves the $(n + 1 - \tau_j)$ offset in the proof of
  `lem-Alt` at $n = 4$, $i = 1$, $k = 2$, $\sigma = [2, 3, 1, 4]$ (contrast with `etaEquiv`).
- `foataSchutzenberger_line408_counterexample`: disproves the $n = 0$ constant term of the
  displayed Foata–Schützenberger identity ($t$ on the left vs.\ $1$ on the right) and the
  corresponding $D(t; z) - 1$ formula on line 410.
- `foataSchutzenberger_series_repaired`, `eq_jacobi_D_sub_one_repaired`: exact formal power series
  forms of the Foata–Schützenberger EGF and its relation to `D_series`.

## Source correspondence

`Jacobi-V0804.tex`:
- Section 2, line 1181 (proof of `lem-Alt`): `eta_line1181_offset_counterexample`.
- Section 1, lines 408–410 (Foata–Schützenberger generating function):
  `foataSchutzenberger_line408_counterexample`, `foataSchutzenberger_series_repaired`,
  `eq_jacobi_D_sub_one_repaired`.
- Section 1 & 4.1, lines 385–387, 2796 (`thm-main2` and sign typo in `eq-equidistribution`):
  recorded in `SimsunPsiBijection` (`thetaSimsun_line2796_sign_counterexample`,
  `eq_equidistribution_second_n_one_boundary`) and `AndreEquidistribution` (`thm_main2`,
  `thm_main2_all_pos`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_11771

section ErrataCounterexamples

/-- Counterexample to the offset `n + 1 - τ_j` printed in the proof of `lem-Alt`
(`Jacobi-V0804.tex`, line 1181) at `n = 4, i = 1, k = 2`,
`σ = [2, 3, 1, 4] ∈ altPermsFirstSecond 4 1 2`: decreasing entries `> 2` gives `τ = [2, 1, 3]`, so
the printed formula `4 + 1 - τ_j` produces `[3, 4, 2]`, which does not lie in `altPerms 3` and
does not start with `4 - 2 = 2`, whereas the sharp map `eta 4 2 σ` produces
`[2, 3, 1] ∈ altPerms 3` with first entry `4 - 2 = 2`. -/
theorem eta_line1181_offset_counterexample :
    let n : ℕ := 4
    let k : ℕ := 2
    let σ : List ℕ := [2, 3, 1, 4]
    let τ : List ℕ := σ.tail.map fun x ↦ if k < x then x - 1 else x
    let printedEta : List ℕ := τ.map fun y ↦ n + 1 - y
    σ ∈ altPermsFirstSecond n 1 k ∧
      printedEta = [3, 4, 2] ∧
      printedEta ∉ altPerms (n - 1) ∧
      first? printedEta ≠ some (n - k) ∧
      eta n k σ = [2, 3, 1] ∧
      eta n k σ ∈ altPerms (n - 1) ∧
      first? (eta n k σ) = some (n - k) := by
  dsimp only
  rw [eta_def]
  simp only [mem_altPermsFirstSecond_iff, mem_altPerms_iff]
  decide

/-- The André I descent exponential generating series with constant term `t` (matching the `n = 0`
summand `t ^ (des [] + 1) = t` of the printed sum on line 408) and the closed-form rational
series `ρ (1 + w e^{ρ z}) / (1 - w e^{ρ z})`. -/
noncomputable def andreIDesPlusOneEGF : PowerSeries TSer :=
  PowerSeries.egf fun n ↦
    ((∑ w ∈ andreIPermsN n, (Polynomial.X : Polynomial ℚ) ^ (des w + 1) : Polynomial ℚ) : TSer)

theorem andreIDesPlusOneEGF_def :
    andreIDesPlusOneEGF = PowerSeries.egf fun n ↦
      ((∑ w ∈ andreIPermsN n, (Polynomial.X : Polynomial ℚ) ^ (des w + 1) : Polynomial ℚ) :
        TSer) := by
  rw [andreIDesPlusOneEGF]

/-- Constant-coefficient counterexample to lines 408 and 410 of `Jacobi-V0804.tex`:
at `z^0`, `andreIDesPlusOneEGF` has constant coefficient `tVar` (`≠ 1`), whereas the right-hand
side `ρ (1 + w e^{ρ z}) / (1 - w e^{ρ z})` has constant coefficient `1` (so `(1/t)(RHS - 1)` has
constant coefficient `0`, matching `D(t; z) - 1`, whereas `(1/t)(andreIDesPlusOneEGF - 1)` has
constant coefficient `(t - 1)/t ≠ 0`). -/
theorem foataSchutzenberger_line408_counterexample :
    PowerSeries.constantCoeff andreIDesPlusOneEGF = tVar ∧
      PowerSeries.constantCoeff andreIDesPlusOneEGF ≠ (1 : TSer) ∧
      PowerSeries.constantCoeff D_series = (1 : TSer) ∧
      PowerSeries.constantCoeff (1 + PowerSeries.C tVar * (D_series - 1)) = (1 : TSer) ∧
      PowerSeries.constantCoeff (1 + PowerSeries.C tVar * (D_series - 1)) ≠
        PowerSeries.constantCoeff andreIDesPlusOneEGF := by
  have h0 : PowerSeries.constantCoeff andreIDesPlusOneEGF = tVar := by
    rw [andreIDesPlusOneEGF_def, PowerSeries.constantCoeff_egf, base_perms_eval.2.1,
      Finset.sum_singleton, show des [] = 0 by decide, zero_add, pow_one, Polynomial.coe_X]
    exact tVar_def.symm
  have hne : tVar ≠ (1 : TSer) := fun h ↦ by
    have hc := congrArg PowerSeries.constantCoeff h
    rw [tVar_def, PowerSeries.constantCoeff_X, map_one] at hc
    exact zero_ne_one hc
  have hd : PowerSeries.constantCoeff (1 + PowerSeries.C tVar * (D_series - 1)) = (1 : TSer) := by
    simp
  exact ⟨h0, h0 ▸ hne, constantCoeff_D_series, hd, fun heq ↦ hne (hd ▸ heq.trans h0).symm⟩

/-- Exact relation between the descent-shifted André I EGF (`andreIDesPlusOneEGF`) and `D_series`:
`andreIDesPlusOneEGF + C (1 - t) = 1 + C t * (D_series - 1)` (i.e., after replacing the `n = 0`
term `t` by `1`, `1 + ∑_{n ≥ 1} ∑_{π ∈ A^I_n} t^{des(π)+1} z^n / n! = 1 + t * (D(t; z) - 1)`). -/
theorem andreIDesPlusOneEGF_eq_repaired :
    andreIDesPlusOneEGF + PowerSeries.C (1 - tVar) = 1 + PowerSeries.C tVar * (D_series - 1) := by
  have hcoeff : ∀ n, ((∑ w ∈ andreIPermsN n, (Polynomial.X : Polynomial ℚ) ^ des w :
      Polynomial ℚ) : TSer) = D_coeff n := by
    intro n
    rw [D_coeff_apply, jacobiAscPoly_def]
    rcases n with _ | m
    · simp [jacobiPermsN_zero_eq, base_perms_eval.2.1]
    · have hpoly : ∑ w ∈ andreIPermsN (m + 1), (Polynomial.X : Polynomial ℚ) ^ des w =
          ∑ w ∈ jacobiPermsN (m + 1), (Polynomial.X : Polynomial ℚ) ^ asc w := by
        rw [← Finset.sum_attach (andreIPermsN (m + 1)), ← Finset.sum_attach (jacobiPermsN (m + 1))]
        refine Finset.sum_bij
          (fun w _ ↦
            ⟨((omegaMainEquiv (posRange (m + 1))).symm
              ⟨w.1, by rw [← andreIPermsN_def]; exact w.2⟩).1,
             by rw [jacobiPermsN_def]; exact ((omegaMainEquiv (posRange (m + 1))).symm _).2⟩)
          (fun _ _ ↦ Finset.mem_attach _ _)
          (fun w₁ _ w₂ _ h ↦ by
            have hinj := (omegaMainEquiv (posRange (m + 1))).symm.injective
              (Subtype.ext (congrArg Subtype.val h))
            exact Subtype.ext (congrArg Subtype.val hinj))
          (fun w _ ↦ by
            let y := omegaMainEquiv (posRange (m + 1)) ⟨w.1, by rw [← jacobiPermsN_def]; exact w.2⟩
            refine ⟨⟨y.1, by rw [andreIPermsN_def]; exact y.2⟩, Finset.mem_attach _ _, ?_⟩
            exact Subtype.ext (congrArg Subtype.val
              ((omegaMainEquiv (posRange (m + 1))).symm_apply_apply _)))
          fun w _ ↦ by
            let w' : { x : List ℕ // x ∈ andreIPerms (posRange (m + 1)) } :=
              ⟨w.1, by rw [← andreIPermsN_def]; exact w.2⟩
            let v := (omegaMainEquiv (posRange (m + 1))).symm w'
            have hv : ascbot v.1 = desbot (omegaMainEquiv (posRange (m + 1)) v).1 :=
              congrArg Prod.fst (thm_main (posRange (m + 1)) v)
            have hvw : (omegaMainEquiv (posRange (m + 1)) v).1 = w.1 :=
              congrArg Subtype.val ((omegaMainEquiv (posRange (m + 1))).apply_symm_apply w')
            rw [hvw] at hv
            have hv1 : ((omegaMainEquiv (posRange (m + 1))).symm
                ⟨w.1, by rw [← andreIPermsN_def]; exact w.2⟩).1 = v.1 := rfl
            dsimp only
            rw [asc_def, hv1, hv, ← des_def]
      rw [hpoly]
  ext n
  rcases n with _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add,
      foataSchutzenberger_line408_counterexample.1, PowerSeries.constantCoeff_C,
      foataSchutzenberger_line408_counterexample.2.2.2.1]
    simp
  · have hC : PowerSeries.coeff (m + 1) (PowerSeries.C (1 - tVar)) = 0 := by
      rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]
    have h1 : PowerSeries.coeff (m + 1) (1 : PowerSeries TSer) = 0 := by
      rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]
    rw [map_add, hC, add_zero, andreIDesPlusOneEGF_def, PowerSeries.coeff_egf,
      map_add, h1, zero_add, PowerSeries.coeff_C_mul, map_sub, h1, sub_zero,
      D_series_def, PowerSeries.coeff_egf, ← hcoeff (m + 1)]
    have hsum : (∑ w ∈ andreIPermsN (m + 1),
        (Polynomial.X : Polynomial ℚ) ^ (des w + 1)) =
        Polynomial.X * ∑ w ∈ andreIPermsN (m + 1), (Polynomial.X : Polynomial ℚ) ^ des w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ by rw [pow_succ']
    have hcoe_mul :
        ((Polynomial.X * ∑ w ∈ andreIPermsN (m + 1), (Polynomial.X : Polynomial ℚ) ^ des w :
          Polynomial ℚ) : TSer) =
        tVar * ((∑ w ∈ andreIPermsN (m + 1), (Polynomial.X : Polynomial ℚ) ^ des w :
          Polynomial ℚ) : TSer) := by
      rw [Polynomial.coe_mul, Polynomial.coe_X, ← tVar_def]
    rw [hsum, hcoe_mul, mul_left_comm]

/-- Repaired Foata–Schützenberger closed-form identity (with constant term `1` instead of `t`):
multiplying `(1 + C t * (D_series - 1))` by `M_D = (1 + ρ) + (ρ - 1) e^{ρ z}` equals
`C ρ * ((1 + ρ) + (1 - ρ) e^{ρ z})`, i.e., `ρ (1 + w e^{ρ z}) / (1 - w e^{ρ z})` with
`w = (1 - ρ) / (1 + ρ)`. -/
theorem foataSchutzenberger_series_repaired :
    (andreIDesPlusOneEGF + PowerSeries.C (1 - tVar)) * M_D =
      PowerSeries.C ρ * (PowerSeries.C (1 + ρ) + PowerSeries.C (1 - ρ) * Eρ) := by
  rw [andreIDesPlusOneEGF_eq_repaired, add_mul, one_mul, mul_assoc, sub_mul, one_mul,
    eq_jacobi_D_closed_mul, N_D_def, M_D_def]
  have h2t : (2 : TSer) * tVar = 1 - ρ ^ 2 := by rw [ρ_sq]; ring
  have ht : PowerSeries.C (2 : TSer) * PowerSeries.C tVar = PowerSeries.C (1 - ρ ^ 2) := by
    rw [← map_mul, h2t]
  have h2ρ : PowerSeries.C (2 : TSer) *
      ((PowerSeries.C (1 + ρ) + PowerSeries.C (ρ - 1) * Eρ) +
        PowerSeries.C tVar * ((PowerSeries.C (ρ - 1) + PowerSeries.C (1 + ρ) * Eρ) -
          (PowerSeries.C (1 + ρ) + PowerSeries.C (ρ - 1) * Eρ))) =
      PowerSeries.C (2 : TSer) *
        (PowerSeries.C ρ * (PowerSeries.C (1 + ρ) + PowerSeries.C (1 - ρ) * Eρ)) := by
    calc PowerSeries.C (2 : TSer) *
          ((PowerSeries.C (1 + ρ) + PowerSeries.C (ρ - 1) * Eρ) +
            PowerSeries.C tVar * ((PowerSeries.C (ρ - 1) + PowerSeries.C (1 + ρ) * Eρ) -
              (PowerSeries.C (1 + ρ) + PowerSeries.C (ρ - 1) * Eρ)))
        = PowerSeries.C (2 : TSer) * (PowerSeries.C (1 + ρ) + PowerSeries.C (ρ - 1) * Eρ) +
            (PowerSeries.C (2 : TSer) * PowerSeries.C tVar) *
              ((PowerSeries.C (ρ - 1) + PowerSeries.C (1 + ρ) * Eρ) -
                (PowerSeries.C (1 + ρ) + PowerSeries.C (ρ - 1) * Eρ)) := by ring
      _ = PowerSeries.C (2 : TSer) * (PowerSeries.C (1 + ρ) + PowerSeries.C (ρ - 1) * Eρ) +
            PowerSeries.C (1 - ρ ^ 2) *
              ((PowerSeries.C (ρ - 1) + PowerSeries.C (1 + ρ) * Eρ) -
                (PowerSeries.C (1 + ρ) + PowerSeries.C (ρ - 1) * Eρ)) := by rw [ht]
      _ = PowerSeries.C (2 : TSer) *
            (PowerSeries.C ρ * (PowerSeries.C (1 + ρ) + PowerSeries.C (1 - ρ) * Eρ)) := by
          simp only [map_ofNat, map_sub, map_pow, map_one, map_add]
          ring
  have hinv2 : PowerSeries.C (PowerSeries.C (2⁻¹ : ℚ)) * PowerSeries.C (2 : TSer) = 1 := by
    rw [← map_mul, ← map_ofNat (PowerSeries.C : ℚ →+* TSer) 2, ← map_mul]
    norm_num
  have hc := congrArg (PowerSeries.C (PowerSeries.C (2⁻¹ : ℚ)) * ·) h2ρ
  simpa only [← mul_assoc, hinv2, one_mul] using hc

/-- Equivalent denominator-cleared form of the repaired `D(t; z) - 1` relation:
`C t * (D_series - 1) = (andreIDesPlusOneEGF + C (1 - t)) - 1`. -/
theorem eq_jacobi_D_sub_one_repaired :
    PowerSeries.C tVar * (D_series - 1) =
      (andreIDesPlusOneEGF + PowerSeries.C (1 - tVar)) - 1 := by
  rw [andreIDesPlusOneEGF_eq_repaired]; ring

end ErrataCounterexamples

end Papers.arxiv_2608_11771
