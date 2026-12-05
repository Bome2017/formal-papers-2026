module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, "On wall-crossing coordinates
   in Cerf theory", arXiv:2601.07776v1, https://arxiv.org/abs/2601.07776. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07776.ComparisonLemma

/-!
# Counterexamples for Source Discrepancies (E1–E4)

Standard-axiom counterexamples in `ℚ` for discrepancies E1–E4 in `1_Coordinates.tex` and
`2_Examples.tex` of `arXiv:2601.07776v1`:
- **E1** (`1_Coordinates.tex:11, 97`): `longestPinningP` vs `longestDiffEx21` (`n = 2, 3, 4`).
- **E2** (`2_Examples.tex:28, 38-41, 72`): `eq:Bruhat2strands1`, `β₂ = -c⁻¹`, and `sgn₁ = -1`.
- **E3** (`2_Examples.tex:90-110`): `δ⁻¹` on `U₁`, `det (rLit z₂) = 2 ≠ 1`, `u2LitNoPref z₂ 0 1`
  (API: `delta₃_def`, `u1LitNoPref_def`, `u1Lit_def`, `rLit_def`, `u2LitNoPref_def`, `u2Lit_def`).
- **E4** (`2_Examples.tex:123, 147`): `σ₃` strand count and omitted minus signs on `β₂, β₃`.
-/

public section

namespace Papers.arxiv_2601_07776

open Matrix TauCeti

/-! ### Private evaluation helpers -/

private def pinningStep {n : ℕ} (i : Fin (n - 1)) (w : ℚ)
    (M : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun r c ↦
    if r.val = i.val then M ⟨i.val + 1, by omega⟩ c
    else if r.val = i.val + 1 then -M ⟨i.val, by omega⟩ c + w * M ⟨i.val + 1, by omega⟩ c
    else M r c

private theorem pinningP_mul_eq_pinningStep {n : ℕ} (i : Fin (n - 1)) (w : ℚ)
    (M : Matrix (Fin n) (Fin n) ℚ) : pinningP ℚ n i w * M = pinningStep i w M := by
  have hlu := lowerStrand_ne_upperStrand i
  ext r c
  rw [Matrix.mul_apply, pinningStep, Matrix.of_apply]
  split_ifs with h1 h2
  · have hr : r = lowerStrand i := Fin.ext h1
    rw [hr, Finset.sum_eq_single (upperStrand i)]
    · have hup : (⟨i.val + 1, by omega⟩ : Fin n) = upperStrand i := rfl
      simp [pinningP_apply, hlu.symm, hup]
    · intro k _ hk
      by_cases hka : k = lowerStrand i
      · subst hka; simp [pinningP_apply]
      · simp [pinningP_apply, hk, hka, Ne.symm hka]
    · simp
  · have hr : r = upperStrand i := Fin.ext h2
    rw [hr, Finset.sum_eq_add (lowerStrand i) (upperStrand i) hlu]
    · have hlo : (⟨i.val, by omega⟩ : Fin n) = lowerStrand i := rfl
      have hup : (⟨i.val + 1, by omega⟩ : Fin n) = upperStrand i := rfl
      simp [pinningP_apply, hlu.symm, hlo, hup]
    · intro k _ hk; simp [pinningP_apply, hlu.symm, hk.1, hk.2, hk.2.symm]
    · simp
    · simp
  · have ha : r ≠ lowerStrand i := fun h ↦ h1 (congrArg Fin.val h)
    have hb : r ≠ upperStrand i := fun h ↦ h2 (congrArg Fin.val h)
    rw [Finset.sum_eq_single r]
    · simp [pinningP_apply, ha, hb]
    · intro k _ hk; simp [pinningP_apply, ha, hb, hk.symm]
    · simp

private def evalDiff {n : ℕ} (β : PositiveBraidWord n) (z : Fin β.length → ℚ) :
    ℕ → Matrix (Fin n) (Fin n) ℚ
  | 0 => Matrix.of fun r c ↦ if r = Fin.rev c then (-1 : ℚ) ^ (n - 1 - c.val) else 0
  | k + 1 =>
    if hk : k < β.length then pinningStep (β[k]) (z ⟨k, hk⟩) (evalDiff β z k)
    else Matrix.of fun _ _ ↦ 0

private theorem iteratedDifferential_eq_evalDiff {n : ℕ} (β : PositiveBraidWord n)
    (z : Fin β.length → ℚ) {k : ℕ} (hk : k ≤ β.length) :
    iteratedDifferential ℚ β z k = evalDiff β z k := by
  induction k with
  | zero => rw [iteratedDifferential_zero]; ext r c; simp [evalDiff, longestPinningP_apply]
  | succ k ih =>
    rw [iteratedDifferential_succ _ _ hk, pinningP_mul_eq_pinningStep, ih (Nat.le_of_lt hk)]
    simp only [evalDiff]; split_ifs <;> first | rfl | omega

private theorem swMinor_one_eq {n : ℕ} (hm : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℚ) :
    swMinor 1 hm M = M ⟨n - 1, by omega⟩ ⟨0, hm⟩ := by
  rw [swMinor_def, Matrix.det_fin_one]; rfl

private theorem swMinor_two_eq {n : ℕ} (hm : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℚ) :
    swMinor 2 hm M = M ⟨n - 2, by omega⟩ ⟨0, by omega⟩ * M ⟨n - 1, by omega⟩ ⟨1, hm⟩ -
      M ⟨n - 2, by omega⟩ ⟨1, hm⟩ * M ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
  have hs1 : seIdx hm 1 = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
  rw [swMinor_def, Matrix.det_fin_two, submatrix_apply, submatrix_apply, submatrix_apply,
    submatrix_apply, hs1]; rfl

/-! ### E1: Leftmost differential sign in Example 2.1 vs `P_{w₀}(0)` -/

/-- `longestPinningP ℚ n` and `longestDiffEx21 ℚ n` disagree for even `n = 2` and `n = 4`. -/
theorem erratum1_longestPinningP_ne_longestDiffEx21_even :
    longestPinningP ℚ 2 ≠ longestDiffEx21 ℚ 2 ∧
      longestPinningP ℚ 4 ≠ longestDiffEx21 ℚ 4 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 1 0) h
    simp only [longestPinningP_apply, longestDiffEx21_apply] at h10; norm_num at h10
  · have h30 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ ↦ M 3 0) h
    simp only [longestPinningP_apply, longestDiffEx21_apply] at h30; norm_num at h30

/-- For `n = 3`, `(-1)^(n-1) = 1`, so `longestPinningP ℚ 3` and `longestDiffEx21 ℚ 3` coincide. -/
theorem longestPinningP_three_eq_longestDiffEx21 :
    longestPinningP ℚ 3 = longestDiffEx21 ℚ 3 := by
  rw [longestPinningP_eq_smul_longestDiffEx21]; norm_num

/-! ### E2: 2-stranded Bruhat factorization, second Bruhat number, and sign -/

/-- Counterexample to the middle matrix in `eq:Bruhat2strands1`: `M_lit 1 1 = 1 ≠ 0` gives
`(U₁ * M_lit * U₂) 1 1 = 2 ≠ 1 = g 1 1`. -/
theorem erratum2_sl2_middle_matrix_counterexample :
    let g : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 1, 1]
    let U₁ : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
    let M_lit : Matrix (Fin 2) (Fin 2) ℚ := !![0, -1; 1, 1]
    let U₂ : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]
    g.det = 1 ∧ U₁.IsUpperUnitriangular ∧ U₂.IsUpperUnitriangular ∧
      (U₁ * M_lit * U₂) 1 1 = 2 ∧ g 1 1 = 1 ∧
      (U₁ * M_lit * U₂) 1 1 ≠ g 1 1 ∧ M_lit 1 1 ≠ 0 := by
  intro g U₁ M_lit U₂
  have hu1 : U₁.IsUpperUnitriangular := (Matrix.isUpperUnitriangular_def _).mpr
    ⟨fun r c hcr ↦ by fin_cases r <;> fin_cases c <;> simp_all [U₁],
     fun r ↦ by fin_cases r <;> simp [U₁]⟩
  have hprod : (U₁ * M_lit * U₂) 1 1 = 2 := by
    simp [U₁, M_lit, U₂, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hg11 : g 1 1 = 1 := rfl
  refine ⟨by simp [g, Matrix.det_fin_two], hu1, hu1, hprod, hg11, by norm_num [hprod, hg11],
    by simp [M_lit]⟩

/-- For `β = [0]` on 2 strands and `z = ![1]`, `β₂(∂₁) = 1 ≠ -1 = β₁(∂₁)⁻¹` and
`∂₁(z) 1 0 = -1 ≠ 1 = A₁(z)`. -/
theorem erratum2_twoStrand_bruhatNumber_and_sign :
    let β : PositiveBraidWord 2 := [0]
    let z : Fin 1 → ℚ := ![1]
    InOpenBruhatCell (iteratedDifferentialGL β z 1) ∧
      bruhatNumber (iteratedDifferentialGL β z 1) 1 = 1 ∧
      (bruhatNumber (iteratedDifferentialGL β z 1) 0)⁻¹ = -1 ∧
      bruhatNumber (iteratedDifferentialGL β z 1) 1 ≠
        (bruhatNumber (iteratedDifferentialGL β z 1) 0)⁻¹ ∧
      iteratedDifferential ℚ β z 1 1 0 = -1 ∧
      clusterVarEval ℚ β z ⟨0, by decide⟩ = 1 ∧
      iteratedDifferential ℚ β z 1 1 0 ≠ clusterVarEval ℚ β z ⟨0, by decide⟩ := by
  intro β z
  have hdiff : iteratedDifferential ℚ β z 1 = !![-1, 0; -1, -1] := by
    rw [iteratedDifferential_eq_evalDiff β z (by decide)]
    ext r c; fin_cases r <;> fin_cases c <;> simp [evalDiff, pinningStep, β, z]
  have hopen : InOpenBruhatCell (iteratedDifferentialGL β z 1) := by
    rw [inOpenBruhatCell_iteratedDifferentialGL_iff]; intro m hm; interval_cases m
    · simp
    · rw [hdiff, swMinor_one_eq]; norm_num
    · rw [swMinor_self, det_iteratedDifferential]; norm_num
  have hb0 : bruhatNumber (iteratedDifferentialGL β z 1) 0 = -1 := by
    rw [bruhatNumber_eq_swMinor_div hopen, coe_iteratedDifferentialGL, hdiff]
    simp only [Fin.val_zero, zero_add]; rw [swMinor_one_eq, swMinor_zero]; norm_num
  have hb1 : bruhatNumber (iteratedDifferentialGL β z 1) 1 = 1 := by
    rw [bruhatNumber_eq_swMinor_div hopen, coe_iteratedDifferentialGL]
    simp only [Fin.val_one, Nat.reduceAdd]
    rw [swMinor_self, det_iteratedDifferential, hdiff, swMinor_one_eq]; norm_num
  have hA : clusterVarEval ℚ β z ⟨0, by decide⟩ = 1 := by
    rw [clusterVarEval_def, nwMinor_def, Matrix.det_fin_one, Matrix.submatrix_apply]
    change braidMatrix ℚ ([0] : PositiveBraidWord 2) (takeCoords ℚ z 1 (by decide)) 0 0 = 1
    rw [braidMatrix_cons, braidMatrix_nil, Matrix.mul_one]
    simp [pinningB_apply, Fin.ext_iff, takeCoords_apply, z]
  have hd10 : iteratedDifferential ℚ β z 1 1 0 = -1 := by simp [hdiff]
  exact ⟨hopen, hb1, by norm_num [hb0], by norm_num [hb0, hb1], hd10, hA,
    by rw [hd10, hA]; norm_num⟩

/-! ### E3: 3-stranded literal `U₁, R, U₂` factors in §3.2 -/

/-- The 3-stranded positive braid word `σ₁ σ₂ σ₁ σ₂ σ₁² σ₂² σ₁`. -/
abbrev β₃ : PositiveBraidWord 3 := [0, 1, 0, 1, 0, 0, 1, 1, 0]

/-- The polynomial `δ` from §3.2 in 0-indexed coordinates `z : Fin 9 → ℚ`. -/
def delta₃ (z : Fin 9 → ℚ) : ℚ :=
  -z 4 * z 5 * z 1 + z 3 * z 6 * z 1 + z 1 + z 5 - z 2 * z 6

theorem delta₃_def (z : Fin 9 → ℚ) :
    delta₃ z = -z 4 * z 5 * z 1 + z 3 * z 6 * z 1 + z 1 + z 5 - z 2 * z 6 := by rw [delta₃]

/-- Un-prefactored upper-triangular matrix inside `U₁`. -/
def u1LitNoPref (z : Fin 9 → ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, (z 1 * z 4 - 1) * z 6 + z 0 * (z 3 * z 6 - z 2 * z 4 * z 6 + 1), z 1 * z 4 - 1;
     0, 1, z 2 - z 1 * z 3; 0, 0, 1]

/-- Literal `U₁ := δ⁻¹ (⋯)` from §3.2. -/
def u1Lit (z : Fin 9 → ℚ) : Matrix (Fin 3) (Fin 3) ℚ := (delta₃ z)⁻¹ • u1LitNoPref z

/-- Literal `R := δ⁻¹ (⋯)` from §3.2. -/
def rLit (z : Fin 9 → ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  (delta₃ z)⁻¹ • !![0, 0, 1; 0, z 4 * z 5 * z 1 - z 1 + z 0 * z 2 + z 0 * z 3 * z 5 -
    z 0 * z 2 * z 4 * z 5 - z 5, 0; delta₃ z ^ 2, 0, 0]

/-- Un-prefactored upper-triangular matrix inside `U₂`. -/
def u2LitNoPref (z : Fin 9 → ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, z 6 + z 0 * (z 4 * z 5 - z 3 * z 6 - 1), -z 4 * z 5 + z 3 * z 6 + 1;
     0, 1, z 3 * z 5 + z 2 * (1 - z 4 * z 5); 0, 0, 1]

/-- Literal `U₂ := δ⁻¹ (⋯)` from §3.2. -/
def u2Lit (z : Fin 9 → ℚ) : Matrix (Fin 3) (Fin 3) ℚ := (delta₃ z)⁻¹ • u2LitNoPref z

theorem u1LitNoPref_def (z : Fin 9 → ℚ) : u1LitNoPref z =
    !![1, (z 1 * z 4 - 1) * z 6 + z 0 * (z 3 * z 6 - z 2 * z 4 * z 6 + 1), z 1 * z 4 - 1;
       0, 1, z 2 - z 1 * z 3; 0, 0, 1] := by rw [u1LitNoPref]

theorem u1Lit_def (z : Fin 9 → ℚ) : u1Lit z = (delta₃ z)⁻¹ • u1LitNoPref z := by rw [u1Lit]

theorem rLit_def (z : Fin 9 → ℚ) : rLit z = (delta₃ z)⁻¹ •
    !![0, 0, 1; 0, z 4 * z 5 * z 1 - z 1 + z 0 * z 2 + z 0 * z 3 * z 5 -
      z 0 * z 2 * z 4 * z 5 - z 5, 0; delta₃ z ^ 2, 0, 0] := by rw [rLit]

theorem u2LitNoPref_def (z : Fin 9 → ℚ) : u2LitNoPref z =
    !![1, z 6 + z 0 * (z 4 * z 5 - z 3 * z 6 - 1), -z 4 * z 5 + z 3 * z 6 + 1;
       0, 1, z 3 * z 5 + z 2 * (1 - z 4 * z 5); 0, 0, 1] := by rw [u2LitNoPref]

theorem u2Lit_def (z : Fin 9 → ℚ) : u2Lit z = (delta₃ z)⁻¹ • u2LitNoPref z := by rw [u2Lit]

/-- At `z₁ = ![0, 2, 0, 0, 0, 0, 0, 0, 0]` (`δ = 2`), `u1Lit z₁` fails upper unitriangularity
and `(u1Lit z₁ * rLit z₁ * u2Lit z₁) 2 0 = 1/2 ≠ 2 = ∂₇(z₁) 2 0`. -/
theorem erratum3_literal_U1_not_unitriangular :
    let z₁ : Fin 9 → ℚ := ![0, 2, 0, 0, 0, 0, 0, 0, 0]
    delta₃ z₁ = 2 ∧ u1Lit z₁ 0 0 = 1 / 2 ∧ ¬ (u1Lit z₁).IsUpperUnitriangular ∧
      (u1Lit z₁ * rLit z₁ * u2Lit z₁) 2 0 = 1 / 2 ∧
      iteratedDifferential ℚ β₃ z₁ 7 2 0 = 2 ∧
      (u1Lit z₁ * rLit z₁ * u2Lit z₁) 2 0 ≠ iteratedDifferential ℚ β₃ z₁ 7 2 0 := by
  intro z₁
  have hdel : delta₃ z₁ = 2 := by simp [delta₃_def, z₁]
  have hu00 : u1Lit z₁ 0 0 = 1 / 2 := by simp [u1Lit_def, u1LitNoPref_def, hdel]
  have hnotu : ¬ (u1Lit z₁).IsUpperUnitriangular := by
    intro h; have hdiag := (Matrix.isUpperUnitriangular_def _).mp h |>.2 0; norm_num [hu00] at hdiag
  have hprod : (u1Lit z₁ * rLit z₁ * u2Lit z₁) 2 0 = 1 / 2 := by
    simp [u1Lit_def, u1LitNoPref_def, rLit_def, u2Lit_def, u2LitNoPref_def,
      hdel, Matrix.mul_apply, Fin.sum_univ_three, z₁]; norm_num
  have hdiff : iteratedDifferential ℚ β₃ z₁ 7 2 0 = 2 := by
    rw [iteratedDifferential_eq_evalDiff β₃ z₁ (by decide)]; simp [evalDiff, pinningStep, z₁]
  refine ⟨hdel, hu00, hnotu, hprod, hdiff, by norm_num [hprod, hdiff]⟩

/-- At `z₂ = ![0, 1, 1, 0, 0, 1, 1, 0, 0]` (`δ = 1`), `(rLit z₂).det = 2 ≠ 1`,
`rLit z₂ 0 2 = 1 ≠ 1/2 = β₃(∂₇)`, and `u2LitNoPref z₂ 0 1 = 1 ≠ -1 = ∂₇(z₂) 2 1`. -/
theorem erratum3_literal_R_det_and_entry_mismatch :
    let z₂ : Fin 9 → ℚ := ![0, 1, 1, 0, 0, 1, 1, 0, 0]
    delta₃ z₂ = 1 ∧ InOpenBruhatCell (iteratedDifferentialGL β₃ z₂ 7) ∧
      swMinor 2 (by decide) (iteratedDifferential ℚ β₃ z₂ 7) = 2 ∧
      bruhatNumber (iteratedDifferentialGL β₃ z₂ 7) 2 = 1 / 2 ∧
      (rLit z₂).det = 2 ∧ (rLit z₂).det ≠ 1 ∧ rLit z₂ 0 2 = 1 ∧
      rLit z₂ 0 2 ≠ bruhatNumber (iteratedDifferentialGL β₃ z₂ 7) 2 ∧
      u2LitNoPref z₂ 0 1 = 1 ∧ iteratedDifferential ℚ β₃ z₂ 7 2 1 = -1 ∧
      u2LitNoPref z₂ 0 1 ≠ -1 ∧ (u1LitNoPref z₂ * rLit z₂ * u2LitNoPref z₂) 2 1 = 1 ∧
      u1LitNoPref z₂ * rLit z₂ * u2LitNoPref z₂ ≠ iteratedDifferential ℚ β₃ z₂ 7 := by
  intro z₂
  have hdel : delta₃ z₂ = 1 := by simp [delta₃_def, z₂]
  have hdiff : iteratedDifferential ℚ β₃ z₂ 7 = !![-1, 0, 0; -1, -1, 0; 1, -1, 1] := by
    rw [iteratedDifferential_eq_evalDiff β₃ z₂ (by decide)]
    ext r c; fin_cases r <;> fin_cases c <;> simp [evalDiff, pinningStep, z₂]
  have hsw2 : swMinor 2 (by decide) (iteratedDifferential ℚ β₃ z₂ 7) = 2 := by
    rw [hdiff, swMinor_two_eq]; norm_num
  have hopen : InOpenBruhatCell (iteratedDifferentialGL β₃ z₂ 7) := by
    rw [inOpenBruhatCell_iteratedDifferentialGL_iff]; intro m hm
    interval_cases m
    · simp
    · rw [hdiff, swMinor_one_eq]; norm_num
    · rw [hsw2]; norm_num
    · rw [swMinor_self, det_iteratedDifferential]; norm_num
  have hb2 : bruhatNumber (iteratedDifferentialGL β₃ z₂ 7) 2 = 1 / 2 := by
    rw [bruhatNumber_eq_swMinor_div hopen, coe_iteratedDifferentialGL]
    simp only [Fin.val_two, Nat.reduceAdd]
    rw [swMinor_self, det_iteratedDifferential, hsw2]; norm_num
  have hrdet : (rLit z₂).det = 2 := by
    simp [rLit_def, hdel, Matrix.det_fin_three, z₂]; norm_num
  have hr02 : rLit z₂ 0 2 = 1 := by simp [rLit_def, hdel]
  have hu201 : u2LitNoPref z₂ 0 1 = 1 := by simp [u2LitNoPref_def, z₂]
  have hd21 : iteratedDifferential ℚ β₃ z₂ 7 2 1 = -1 := by simp [hdiff]
  have hp21 : (u1LitNoPref z₂ * rLit z₂ * u2LitNoPref z₂) 2 1 = 1 := by
    simp [u1LitNoPref_def, rLit_def, u2LitNoPref_def, hdel, Matrix.mul_apply,
      Fin.sum_univ_three, z₂]
  refine ⟨hdel, hopen, hsw2, hb2, hrdet, by norm_num [hrdet], hr02, by norm_num [hr02, hb2],
    hu201, hd21, by norm_num [hu201], hp21, fun h ↦ ?_⟩
  have h21 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M 2 1) h; norm_num [hp21, hd21] at h21

/-! ### E4: 4-stranded braid word description and Bruhat-number signs in §3.3 -/

/-- The 4-stranded positive braid word `σ₁ σ₂ σ₃ σ₁ σ₃ σ₂ σ₁ σ₃ σ₂² σ₁`. -/
abbrev fourStrandWordLit : PositiveBraidWord 4 := [0, 1, 2, 0, 2, 1, 0, 2, 1, 1, 0]

/-- Generator `2 : Fin 3` (`σ₃`) appears in `fourStrandWordLit` and cannot embed in `Fin 2`. -/
theorem erratum4_fourStrand_cannot_embed_3 :
    (2 : Fin 3) ∈ fourStrandWordLit ∧ (2 : Fin 3).val + 1 = 3 ∧
      3 - 1 < (2 : Fin 3).val + 1 ∧ ¬ (2 : Fin 3).val < 3 - 1 := by
  decide

/-- At `z₄ = ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]` (`δ₁ = 1`, `δ₂ = 1`, `δ₃ = -1`),
`β₂(∂₇) = -1 ≠ 1 = δ₂ / δ₁` and `β₃(∂₇) = 1 ≠ -1 = δ₃ / δ₂`, while their product equals `δ₃`. -/
theorem erratum4_bruhatNumbers_sign_mismatch :
    let z₄ : Fin 11 → ℚ := ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
    let δ₁ : ℚ := 1 - z₄ 2 * z₄ 4
    let δ₂ : ℚ := z₄ 3 * (1 - z₄ 2 * z₄ 4) + z₄ 1 * z₄ 5
    let δ₃ : ℚ := z₄ 2 * z₄ 4 - z₄ 1 * z₄ 6 + z₄ 0 * (z₄ 3 * z₄ 6 - z₄ 5) - 1
    δ₁ = 1 ∧ δ₂ = 1 ∧ δ₃ = -1 ∧
      InOpenBruhatCell (iteratedDifferentialGL fourStrandWordLit z₄ 7) ∧
      bruhatNumber (iteratedDifferentialGL fourStrandWordLit z₄ 7) 1 = -1 ∧ δ₂ / δ₁ = 1 ∧
      bruhatNumber (iteratedDifferentialGL fourStrandWordLit z₄ 7) 1 ≠ δ₂ / δ₁ ∧
      bruhatNumber (iteratedDifferentialGL fourStrandWordLit z₄ 7) 2 = 1 ∧ δ₃ / δ₂ = -1 ∧
      bruhatNumber (iteratedDifferentialGL fourStrandWordLit z₄ 7) 2 ≠ δ₃ / δ₂ ∧
      (∏ j : Fin 3, bruhatNumber (iteratedDifferentialGL fourStrandWordLit z₄ 7)
        (nwIdx (by decide) j)) = δ₃ := by
  intro z₄ δ₁ δ₂ δ₃
  have hδ : δ₁ = 1 ∧ δ₂ = 1 ∧ δ₃ = -1 := by norm_num [δ₁, δ₂, δ₃, z₄]
  have hdiff : iteratedDifferential ℚ fourStrandWordLit z₄ 7 =
      !![0, 0, 0, -1; 0, -1, 0, 0; 0, -1, -1, 0; 1, 0, 0, 0] := by
    rw [iteratedDifferential_eq_evalDiff fourStrandWordLit z₄ (by decide)]
    ext r c; fin_cases r <;> fin_cases c <;> simp [evalDiff, pinningStep, z₄]; norm_num
  have hsw1 : swMinor 1 (by decide) (iteratedDifferential ℚ fourStrandWordLit z₄ 7) = 1 := by
    rw [hdiff, swMinor_one_eq]; norm_num
  have hsw2 : swMinor 2 (by decide) (iteratedDifferential ℚ fourStrandWordLit z₄ 7) = 1 := by
    rw [hdiff, swMinor_two_eq]; norm_num
  have hsw3 : swMinor 3 (by decide) (iteratedDifferential ℚ fourStrandWordLit z₄ 7) = 1 := by
    have hse : seIdx (by decide : 3 ≤ 4) = Fin.succ := funext fun a ↦ Fin.ext (by simp; omega)
    have hnw : nwIdx (by decide : 3 ≤ 4) = Fin.castSucc := funext fun a ↦ Fin.ext (by simp)
    rw [hdiff, swMinor_def, hse, hnw, Matrix.det_fin_three]; norm_num
  have hopen : InOpenBruhatCell (iteratedDifferentialGL fourStrandWordLit z₄ 7) := by
    rw [inOpenBruhatCell_iteratedDifferentialGL_iff]; intro m hm
    interval_cases m <;> simp [hsw1, hsw2, hsw3]
  have hb0 : bruhatNumber (iteratedDifferentialGL fourStrandWordLit z₄ 7) 0 = 1 := by
    rw [bruhatNumber_eq_swMinor_div hopen, coe_iteratedDifferentialGL]
    simp only [Fin.val_zero, zero_add]; rw [hsw1, swMinor_zero]; norm_num
  have hb1 : bruhatNumber (iteratedDifferentialGL fourStrandWordLit z₄ 7) 1 = -1 := by
    rw [bruhatNumber_eq_swMinor_div hopen, coe_iteratedDifferentialGL]
    simp only [Fin.val_one, Nat.reduceAdd]; rw [hsw2, hsw1]; norm_num
  have hb2 : bruhatNumber (iteratedDifferentialGL fourStrandWordLit z₄ 7) 2 = 1 := by
    rw [bruhatNumber_eq_swMinor_div hopen, coe_iteratedDifferentialGL]
    simp only [Fin.val_two, Nat.reduceAdd]; rw [hsw3, hsw2]; norm_num
  have hprod : (∏ j : Fin 3, bruhatNumber (iteratedDifferentialGL fourStrandWordLit z₄ 7)
      (nwIdx (by decide) j)) = δ₃ := by
    rw [Fin.prod_univ_three]
    change bruhatNumber _ 0 * bruhatNumber _ 1 * bruhatNumber _ 2 = δ₃
    norm_num [hb0, hb1, hb2, hδ.2.2]
  refine ⟨hδ.1, hδ.2.1, hδ.2.2, hopen, hb1, by norm_num [hδ], by norm_num [hb1, hδ], hb2,
    by norm_num [hδ], by norm_num [hb2, hδ], hprod⟩

end Papers.arxiv_2601_07776
