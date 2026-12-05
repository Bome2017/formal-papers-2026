module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swastik Kopparty, "Recovering polynomials
   over finite fields from noisy character values", arXiv:2601.07137 (v1),
   https://arxiv.org/abs/2601.07137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2601_07137.PowerResidueRecovery
public import Papers.arxiv_2601_07137.Pseudopolynomials
public import Papers.arxiv_2601_07137.TwistedRelations
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Formalization Notes Counterexamples (`Section 5.3`, `Section 5.4`, and `Appendix B`)

Constructs explicit finite-field counterexamples demonstrating:
1. On `ZMod 5`, the unguarded statements  (`Section 5.4`, lines 1706–1719) and
    (`Section 5.4`, lines 1792–1807) of Swastik Kopparty, *Recovering
   polynomials over finite fields from noisy character values* (`arXiv:2601.07137v1`), are
   mathematically false without nonzero hypotheses `F ≠ 0` and `G ≠ 0`.
2. On `ZMod 2`, the Section 5.3 error-locator claim (`lines 1643–1646`) is mathematically false
   without the hypothesis `k ≤ Fintype.card F`.
3. On `GaloisField 7 8`, the Appendix B Algorithm `A_m` Step 4 open modular window
   `(-(1/12 - ε)q, (3/12 - ε)q) mod q` (`lines 2157–2158`) and set inclusion claim (`line 2183`)
   fail under all standing hypotheses of Appendix B.

## Main declarations

* `Papers.arxiv_2601_07137.lem_pure2_counterexample`
* `Papers.arxiv_2601_07137.lem_impure_counterexample`
* `Papers.arxiv_2601_07137.error_locator_counterexample`
* `Papers.arxiv_2601_07137.algAm_step4_interval_counterexample`

## Source correspondence

`main.tex` (`arXiv:2601.07137v1`):
* Section 5.4 (, lines 1706–1719): `lem_pure2_counterexample`.
* Section 5.4 (, lines 1792–1807): `lem_impure_counterexample`.
* Section 5.3 (`lines 1643–1646`): `error_locator_counterexample`.
* Appendix B (`lines 2157–2158, 2183`): `algAm_step4_interval_counterexample`.

## Formalization Notes

Documents the counterexamples for the missing `F ≠ 0`, `G ≠ 0` hypotheses in
and , the missing `k ≤ Fintype.card F` hypothesis in Section 5.3 error-locator
existence, and the unshifted `(-(1/12 - ε)q, (3/12 - ε)q)` Step 4 interval in Appendix B. The sharp
repairs are proved in `TwistedRelations.lean`, `Pseudopolynomials.lean`
(`exists_pseudopoly_vanishing_hasseDeriv`), and `PowerResidueRecovery.lean` (`InAlgAmInterval`,
`algAm_eq`).
-/

public section

namespace Papers.arxiv_2601_07137

open Polynomial

section Counterexamples

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma zmod5_zero_isTwistedPseudopoly :
    IsTwistedPseudopoly (ZMod 5) (fun _ : ZMod 5 ↦ (1 : ZMod 5)) 0 4 (0 : (ZMod 5)[X]) :=
  (isTwistedPseudopoly_iff _ _ _ _ _).mpr fun _ _ ↦
    ⟨0, by simp, fun _ ↦ by simp⟩

/-- Explicit counterexample on `ZMod 5` (`c = 1`, `h = 0`, `M = 4`, `k = 3`, `r = 1`, `F = 0`,
`G = 1`) showing that all hypotheses of  (`arXiv:2601.07137v1`, Section 5.4,
lines 1706–1719) hold while the unguarded conclusion requiring both `A ≠ 0` and `B ≠ 0` fails. -/
theorem lem_pure2_counterexample :
    let F_poly : (ZMod 5)[X] := 0
    let G_poly : (ZMod 5)[X] := 1
    let r : ZMod 5 → ZMod 5 := fun _ ↦ 1
    ((1 : ℕ) : ℝ) < ((4 : ℕ) : ℝ) / 2 ∧
      (F_poly.natDegree < 1 * Fintype.card (ZMod 5) ∧
        G_poly.natDegree < 1 * Fintype.card (ZMod 5)) ∧
      IsTwistedPseudopoly (ZMod 5) r 0 4 F_poly ∧
      IsTwistedPseudopoly (ZMod 5) r 0 4 G_poly ∧
      ((4 : ℕ) : ℝ) / (((4 : ℕ) : ℝ) - 2 * ((1 : ℕ) : ℝ)) * (((0 : ℕ) : ℝ) + 1) < (3 : ℕ) ∧
      (3 < Fintype.card (ZMod 5)) ∧
      ¬ ∃ A B : (ZMod 5)[X], A ≠ 0 ∧ B ≠ 0 ∧ pdeg (ZMod 5) A ≤ 3 ∧ pdeg (ZMod 5) B ≤ 3 ∧
        A.natDegree < 4 * Fintype.card (ZMod 5) ∧ B.natDegree < 4 * Fintype.card (ZMod 5) ∧
        A * F_poly = B * G_poly := by
  dsimp only
  refine ⟨by norm_num, ⟨?_, ?_⟩, zmod5_zero_isTwistedPseudopoly, isTwistedPseudopoly_one (ZMod 5) 4,
    by norm_num, ?_, ?_⟩
  · simp [ZMod.card]
  · simp [ZMod.card]
  · rw [ZMod.card]; decide
  · rintro ⟨A, B, -, hB0, -, -, -, -, hrel⟩
    simp only [mul_zero, mul_one] at hrel
    exact hB0 hrel.symm

/-- Explicit counterexample on `ZMod 5` (`c = 1`, `h = 0`, `γ = 0`, `M = 4`, `k = 3`, `r₁ = r₂ = 1`,
`F = 0`, `G = 1`) showing that all hypotheses of  (`arXiv:2601.07137v1`,
Section 5.4, lines 1792–1807) hold while the unguarded conclusion requiring both `A ≠ 0` and
`B ≠ 0` fails. -/
theorem lem_impure_counterexample :
    let F_poly : (ZMod 5)[X] := 0
    let G_poly : (ZMod 5)[X] := 1
    let r : ZMod 5 → ZMod 5 := fun _ ↦ 1
    ((1 : ℕ) : ℝ) < (1 - 2 * (0 : ℝ)) * ((4 : ℕ) : ℝ) / 2 ∧
      (hammingDist r r : ℝ) ≤ (0 : ℝ) * Fintype.card (ZMod 5) ∧
      (F_poly.natDegree < 1 * Fintype.card (ZMod 5) ∧
        G_poly.natDegree < 1 * Fintype.card (ZMod 5)) ∧
      IsTwistedPseudopoly (ZMod 5) r 0 4 F_poly ∧
      IsTwistedPseudopoly (ZMod 5) r 0 4 G_poly ∧
      ((4 : ℕ) : ℝ) / ((1 - 2 * (0 : ℝ)) * ((4 : ℕ) : ℝ) - 2 * ((1 : ℕ) : ℝ)) *
        (((0 : ℕ) : ℝ) + 1) < (3 : ℕ) ∧
      (3 < Fintype.card (ZMod 5)) ∧
      ¬ ∃ A B : (ZMod 5)[X], A ≠ 0 ∧ B ≠ 0 ∧ pdeg (ZMod 5) A ≤ 3 ∧ pdeg (ZMod 5) B ≤ 3 ∧
        A.natDegree < 4 * Fintype.card (ZMod 5) ∧ B.natDegree < 4 * Fintype.card (ZMod 5) ∧
        A * F_poly = B * G_poly := by
  dsimp only
  refine ⟨by norm_num, ?_, ⟨?_, ?_⟩, zmod5_zero_isTwistedPseudopoly,
    isTwistedPseudopoly_one (ZMod 5) 4, by norm_num, ?_, ?_⟩
  · simp
  · simp [ZMod.card]
  · simp [ZMod.card]
  · rw [ZMod.card]; decide
  · rintro ⟨A, B, -, hB0, -, -, -, -, hrel⟩
    simp only [mul_zero, mul_one] at hrel
    exact hB0 hrel.symm

/-- Explicit counterexample on `ZMod 2` (`S = Finset.univ`, `c = 1`, `M = 1`, `k = 3`) showing that
the Section 5.3 error-locator claim (`arXiv:2601.07137v1`, lines 1643–1646) is false without the
hypothesis `k ≤ Fintype.card F`. -/
theorem error_locator_counterexample :
    let S : Finset (ZMod 2) := Finset.univ
    let c : ℕ := 1
    let M : ℕ := 1
    let k : ℕ := 3
    (S.card : ℝ) < (c : ℝ) / (M : ℝ) * (k : ℝ) ∧
      ¬ ∃ A : (ZMod 2)[X], A ≠ 0 ∧ A.natDegree < c * Fintype.card (ZMod 2) ∧
        pdeg (ZMod 2) A < k ∧
        ∀ α ∈ S, ∀ l < M, (hasseDeriv l A).eval α = 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simp [ZMod.card]; norm_num
  · rintro ⟨A, hA0, hAdeg, -, hvan⟩
    have hsub : (Finset.univ : Finset (ZMod 2)) ⊆ A.roots.toFinset := by
      intro α _
      rw [Multiset.mem_toFinset, mem_roots hA0, IsRoot.def]
      simpa using hvan α (Finset.mem_univ α) 0 Nat.zero_lt_one
    have hcard : Fintype.card (ZMod 2) ≤ A.natDegree := by
      calc Fintype.card (ZMod 2) = (Finset.univ : Finset (ZMod 2)).card := Finset.card_univ.symm
        _ ≤ A.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ A.roots.card := Multiset.toFinset_card_le _
        _ ≤ A.natDegree := card_roots' A
    rw [ZMod.card] at hAdeg hcard
    omega

/-- Explicit counterexample on `GF(7 ^ 8)` (`m = 3`, `d = 1`, `e = 0`, `ε = 1 / 12`, `g = X`,
`r = powCharVal F 3 ∘ g.eval`) refuting both the unshifted Appendix B Step 4 modular window
`(-(1 / 12 - ε) q, (3 / 12 - ε) q) mod q` (`arXiv:2601.07137v1`, lines 2157–2158) and the interval
inclusion claim (`line 2183`) under all standing hypotheses of Appendix B. -/
theorem algAm_step4_interval_counterexample :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F),
      Fintype.card F = 7 ^ 8 ∧
      let q := Fintype.card F
      let m : ℕ := 3
      let d : ℕ := 1
      let e : ℕ := 0
      let ε : ℝ := 1 / 12
      let g : F[X] := X
      let r : F → F := fun α ↦ powCharVal F m (g.eval α)
      m.Prime ∧ m ∣ q - 1 ∧ 0 < ε ∧
        (d : ℝ) ≤ ε / (16 * (m : ℝ) ^ 2) * Real.sqrt q ∧
        (e : ℝ) ≤ (1 / 12 - ε) * q ∧
        g.Monic ∧ g.natDegree ≤ d ∧ (∀ H : F[X], Irreducible H → ¬ H ^ m ∣ g) ∧
        (hammingDist r (fun α ↦ powCharVal F m (g.eval α)) : ℝ) ≤ e ∧
        (¬ ∀ x : ℝ, -(e : ℝ) ≤ x → x ≤ 3 * e →
          -((1 / 12 - ε) * q) < x ∧ x < (3 / 12 - ε) * q) ∧
        ∃ Fsol : ℕ → F[X], ∃ Usol : ℕ → ℕ → F[X],
          (∀ ν ∈ Finset.Ico 1 m, IsAlgAmStepSolution F m d e ε r ν (Fsol ν) (Usol ν)) ∧
          ∃ H : F[X], Irreducible H ∧ H.Monic ∧
            (∃ ν ∈ Finset.Ico 1 m,
              H ∈ (UniqueFactorizationMonoid.normalizedFactors (Fsol ν)).toFinset) ∧
            ∀ μ ∈ Finset.range m, ¬ ∀ ν ∈ Finset.Ico 1 m,
              ∃ z : ℤ,
                -((1 / 12 - ε) * (q : ℝ)) <
                  ((((UniqueFactorizationMonoid.normalizedFactors (Fsol ν)).count H : ℤ) -
                    ((ν * μ * ((q - 1) / m) : ℕ) : ℤ) - z * (q : ℤ) : ℤ) : ℝ) ∧
                ((((UniqueFactorizationMonoid.normalizedFactors (Fsol ν)).count H : ℤ) -
                  ((ν * μ * ((q - 1) / m) : ℕ) : ℤ) - z * (q : ℤ) : ℤ) : ℝ) <
                  (3 / 12 - ε) * (q : ℝ) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let F := GaloisField 7 8
  have : Fintype F := Fintype.ofFinite F
  classical
  have hcard : Fintype.card F = 7 ^ 8 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 7 8 (by decide)
  refine ⟨F, inferInstance, inferInstance, inferInstance, hcard, ?_⟩
  dsimp only
  have hM_eq : algAm_M 3 1 (1 / 12 : ℝ) = 576 := by
    rw [algAm_M_def,
      show (2 * ((3 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) / (1 / 12 : ℝ) = ((72 : ℕ) : ℝ) by norm_num,
      Nat.ceil_natCast]
  have hc_eq : algAm_c 3 1 (1 / 12 : ℝ) = 288 := by rw [algAm_c_def, hM_eq]
  have hu_eq : algAm_u 3 1 0 (1 / 12 : ℝ) = 1152 := by rw [algAm_u_def, hM_eq]
  have hD_eq : algAm_D (Fintype.card F) 3 1 (1 / 12 : ℝ) =
      ((Fintype.card F - 1) / 3 * 2 + 576) + 288 * Fintype.card F := by
    rw [algAm_D_def, hM_eq, hc_eq]; ring
  set q := Fintype.card F
  set M := algAm_M 3 1 (1 / 12 : ℝ)
  set w := (q - 1) / 3 + M
  have hq_val : q = 5764801 := hcard.trans (by norm_num)
  have hq_pow : q = 7 ^ 8 := hcard
  have hsqrt : Real.sqrt (q : ℝ) = 2401 := by
    have hq_r : (q : ℝ) = (2401 : ℝ) ^ 2 := by rw [hq_val]; norm_num
    rw [hq_r, Real.sqrt_sq (by norm_num)]
  refine ⟨by decide, by rw [hq_val]; decide, by norm_num, ?_, ?_, monic_X, natDegree_X_le,
    ?_, by simp, ?_, ?_⟩
  · rw [hsqrt]; norm_num
  · norm_num
  · intro H hHirr hH3
    have hdeg_pos : 1 ≤ H.natDegree := hHirr.natDegree_pos
    have hdeg3 : (H ^ 3).natDegree ≤ (X : F[X]).natDegree :=
      Polynomial.natDegree_le_of_dvd hH3 X_ne_zero
    rw [natDegree_pow, natDegree_X] at hdeg3
    omega
  · intro hinc
    have h0 := hinc 0 (by norm_num) (by norm_num)
    norm_num at h0
  · let H : F[X] := X - C (1 : F)
    let Fsol : ℕ → F[X] := fun ν ↦ if ν = 1 then H ^ q * X ^ w else X ^ (2 * w)
    let Usol : ℕ → ℕ → F[X] := fun ν l ↦
      if ν = 1 then H * (C (((w.choose l : ℕ) : F)) * X ^ (M - l))
      else C ((((2 * w).choose l : ℕ) : F)) * X ^ (2 * M - l)
    have hF1_ne0 : Fsol 1 ≠ 0 := by
      simp only [Fsol, ↓reduceIte]
      exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero 1)) (pow_ne_zero _ X_ne_zero)
    have hcnt : (UniqueFactorizationMonoid.normalizedFactors (Fsol 1)).count H = q := by
      refine (count_normalizedFactors_eq_iff hF1_ne0 (irreducible_X_sub_C 1)
        (monic_X_sub_C 1) q).mpr ⟨?_, ?_⟩
      · simp only [Fsol, ↓reduceIte]; exact dvd_mul_right _ _
      · intro hdvd
        simp only [Fsol, ↓reduceIte] at hdvd
        rw [pow_succ] at hdvd
        have hdvdX : H ∣ X ^ w := (mul_dvd_mul_iff_left (pow_ne_zero q
          (X_sub_C_ne_zero 1))).mp hdvd
        have hdvdX1 : H ∣ X := (irreducible_X_sub_C (1 : F)).prime.dvd_of_dvd_pow hdvdX
        obtain ⟨Q, hQ⟩ := hdvdX1
        have hev := congrArg (eval (1 : F)) hQ
        simp only [H, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at hev
        exact one_ne_zero hev
    refine ⟨Fsol, Usol, ?_, H, irreducible_X_sub_C 1, monic_X_sub_C 1, ?_, ?_⟩
    · intro ν hν
      have hν_cases : ν = 1 ∨ ν = 2 := by rw [Finset.mem_Ico] at hν; omega
      have hsub_pow : H ^ q = X ^ q - C (1 : F) := by
        dsimp only [H]
        rw [hq_pow, sub_pow_char_pow (X : F[X]) (C (1 : F)) 8, map_one, one_pow]
      have hhasse_Hq0 : ∀ α : F, (H ^ q).eval α = H.eval α := fun α ↦ by
        rw [hsub_pow, eval_sub, eval_pow, eval_X, eval_C, FiniteField.pow_card]; simp [H]
      have hhasse_Hq_pos : ∀ l : ℕ, 1 ≤ l → l < M → hasseDeriv l (H ^ q) = 0 := fun l hl1 hlM ↦ by
        have hdvd : 7 ∣ (7 ^ 8).choose l :=
          Nat.Prime.dvd_choose_pow (by decide) (by omega) (by omega)
        have hcast : (((7 ^ 8).choose l : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F 7 _).mpr hdvd
        have hc1 : hasseDeriv l (C (1 : F)) = 0 := hasseDeriv_C l (1 : F) (by omega)
        rw [hsub_pow, map_sub, hq_pow, hasseDeriv_X_pow, hcast, C_0, zero_mul, hc1, sub_zero]
      rcases hν_cases with rfl | rfl
      · refine ⟨Or.inl (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero 1)) (pow_ne_zero _ X_ne_zero)),
          ?_, ?_, ?_⟩
        · have hdeg1 : (H ^ q * X ^ w).natDegree ≤ q + w := by
            refine (natDegree_mul_le).trans (add_le_add ?_ ?_)
            · exact (natDegree_pow_le).trans (by rw [natDegree_X_sub_C, mul_one])
            · exact (natDegree_pow_le).trans (by rw [natDegree_X, mul_one])
          simp only [Fsol, ↓reduceIte]; rw [hD_eq]; omega
        · intro l hl
          simp only [Usol, ↓reduceIte]
          have h1 : H.natDegree ≤ 1 := by rw [natDegree_X_sub_C]
          have h2 : (C (((w.choose l : ℕ) : F)) * X ^ (M - l)).natDegree ≤ M - l :=
            (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _))
          rw [hu_eq]; exact (natDegree_mul_le).trans (by omega)
        · intro α l hl
          simp only [Fsol, Usol, ↓reduceIte]
          rw [hasseDeriv_mul]
          have hsum : (∑ ij ∈ Finset.antidiagonal l,
              hasseDeriv ij.1 (H ^ q) * hasseDeriv ij.2 (X ^ w)) =
              H ^ q * hasseDeriv l (X ^ w) := by
            rw [Finset.sum_eq_single (0, l)]
            · rw [hasseDeriv_zero']
            · intro ij hij hne
              rw [Finset.mem_antidiagonal] at hij
              have hij0 : 1 ≤ ij.1 := by
                by_contra h0
                have : ij.1 = 0 := by omega
                exact hne (Prod.ext this (by omega))
              rw [hhasse_Hq_pos ij.1 hij0 (by omega), zero_mul]
            · intro hmem; exact absurd (by simp : (0, l) ∈ Finset.antidiagonal l) hmem
          rw [hsum, eval_mul, hhasse_Hq0 α, hasseDeriv_X_pow,
            show w - l = (q - 1) / 3 + (M - l) by omega, pow_add, powCharVal_def]
          simp only [eval_mul, eval_C, eval_pow, eval_X]
          ring
      · refine ⟨Or.inl (pow_ne_zero _ X_ne_zero), ?_, ?_, ?_⟩
        · have hdeg2 : (X ^ (2 * w) : F[X]).natDegree ≤ 2 * w :=
            (natDegree_pow_le).trans (by rw [natDegree_X, mul_one])
          simp only [Fsol, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; rw [hD_eq]; omega
        · intro l hl
          simp only [Usol, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
          rw [hu_eq]
          exact ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)).trans (by omega)
        · intro α l hl
          simp only [Fsol, Usol, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
          rw [hasseDeriv_X_pow,
            show 2 * w - l = 2 * ((q - 1) / 3) + (2 * M - l) by omega, pow_add,
            pow_mul, powCharVal_def]
          simp only [eval_mul, eval_C, eval_pow, eval_X]
          ring
    · refine ⟨1, by simp, Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))⟩
    · intro μ hμ hforall
      have hν1 := hforall 1 (by simp)
      rcases hν1 with ⟨z, hlo, hhi⟩
      rw [hcnt, one_mul] at hlo hhi
      have hlo' : (0 : ℝ) <
          ((q : ℤ) - ((μ * ((q - 1) / 3) : ℕ) : ℤ) - z * (q : ℤ) : ℤ) := by linarith
      have hhi' : (((q : ℤ) - ((μ * ((q - 1) / 3) : ℕ) : ℤ) - z * (q : ℤ) : ℤ) : ℝ) <
          (q : ℝ) / 6 := by linarith
      have hlo_int : (0 : ℤ) < (q : ℤ) - ((μ * ((q - 1) / 3) : ℕ) : ℤ) - z * (q : ℤ) := by
        exact_mod_cast hlo'
      have h6q_r : ((6 * ((q : ℤ) - ((μ * ((q - 1) / 3) : ℕ) : ℤ) - z * (q : ℤ)) : ℤ) : ℝ) <
          (q : ℝ) := by
        rw [Int.cast_mul, Int.cast_ofNat]; linarith
      have hhi_int : 6 * ((q : ℤ) - ((μ * ((q - 1) / 3) : ℕ) : ℤ) - z * (q : ℤ)) < q := by
        exact_mod_cast h6q_r
      rw [hq_val] at hlo_int hhi_int
      have hμ_lt : μ < 3 := Finset.mem_range.mp hμ
      rcases (by omega : μ = 0 ∨ μ = 1 ∨ μ = 2) with rfl | rfl | rfl <;>
        norm_num at hlo_int hhi_int <;> omega

end Counterexamples

end Papers.arxiv_2601_07137
