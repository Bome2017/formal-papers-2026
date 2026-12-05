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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2601_05382.InfinitesimalAuto
public import Papers.arxiv_2601_05382.VarianceOps

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Variance of Formal Vector Fields and Theorem 1

Formalizes homogeneous component extraction `homogPart`, the infinitesimally conjugated prepared
vector field `X_ε` and its polynomial expansion in `ε`, the variance `varVF` of a vector field
action `Act^{M^•}(X_ε)` (Definition, Eq. 280), and Theorem 1 (Variance of a universal mould,
Eq. 290–323 and Eq. 392) from Section 4 of Jacky Cresson and Jordy
Palafox, "Variance of vector fields -- Definition and properties" (`arXiv:2601.05382`).

## Main declarations

- `Papers.arxiv_2601_05382.homogPart`, `Papers.arxiv_2601_05382.isHomogDeriv_homogPart`,
  `Papers.arxiv_2601_05382.homogPart_preparedVF_totalOp`: multidegree projection on `FormalVF`.
- `Papers.arxiv_2601_05382.infConjOp`, `Papers.arxiv_2601_05382.infConjTerm`,
  `Papers.arxiv_2601_05382.firstOrderTerm`,
  `Papers.arxiv_2601_05382.coeff_infConjTerm_expansion`: perturbation `X_ε` and its expansion.
- `Papers.arxiv_2601_05382.wordOpReplace`, `Papers.arxiv_2601_05382.actEps`,
  `Papers.arxiv_2601_05382.varVF`, `Papers.arxiv_2601_05382.coeff_actEps_expansion`,
  `Papers.arxiv_2601_05382.eq_varVF_of_expansion`: variance operator and uniqueness.
- `Papers.arxiv_2601_05382.coeff_varVF_eq_sum_splits`,
  `Papers.arxiv_2601_05382.varVF_eq_act_varMould`,
  `Papers.arxiv_2601_05382.Mould.varMouldOnce`,
  `Papers.arxiv_2601_05382.varVF_eq_act_varMouldOnce`,
  `Papers.arxiv_2601_05382.exists_counterexample_varVF_notMem_alphabet`: Theorem 1 in general,
  alphabet (`c ∈ A(X)`), and external-letter (`c ∉ A(X)`) forms, plus a 2D counterexample.

## Source correspondence

- `main.tex` (`\label{secvariance}`, lines 272–438).
- `arXiv:2601.05382` (2026). All proofs run under standard Lean axioms.

## Formalization Notes

- Theorem 1 (`\label{secvariance}`, lines 290 and 317–319) states
  `Var_c(X_{M,A}) = ∑_{n ∈ A_c^*} Var_c(M)^n B_n` and `Var_{c,i}(M)^n = 0` when `c ∉ A(X)` and
  `c` occurs at least twice in `n`. `exists_counterexample_varVF_notMem_alphabet` exhibits a 2D
  counterexample; the sharp external-letter identity is `varVF_eq_act_varMouldOnce`.
-/

public section

namespace Papers.arxiv_2601_05382

open MvPowerSeries

/-! ### 1. Homogeneous component extraction `homogPart` -/

section HomogPart

variable {d : ℕ}

/-- Extract the homogeneous derivation component of multidegree `n` from a formal vector field. -/
noncomputable def homogPart (n : Fin d → ℤ) (D : FormalVF d) : FormalVF d :=
  MvPowerSeries.mkDerivation ℂ (Fin d) fun j ↦
    ofCoeff fun e ↦
      if (fun k ↦ (e k : ℤ)) = Pi.single j 1 + n then coeff e (D (MvPowerSeries.X j)) else 0

/-- Defining formula for `homogPart`. -/
theorem homogPart_def (n : Fin d → ℤ) (D : FormalVF d) :
    homogPart n D = MvPowerSeries.mkDerivation ℂ (Fin d) fun j ↦
      ofCoeff fun e ↦
        if (fun k ↦ (e k : ℤ)) = Pi.single j 1 + n then coeff e (D (MvPowerSeries.X j)) else 0 :=
  by rfl

/-- Coefficient evaluation of `homogPart n D` on coordinate `X j`. -/
@[simp] theorem coeff_homogPart_X (n : Fin d → ℤ) (D : FormalVF d) (j : Fin d) (e : Fin d →₀ ℕ) :
    coeff e (homogPart n D (MvPowerSeries.X j)) =
      if (fun k ↦ (e k : ℤ)) = Pi.single j 1 + n then coeff e (D (MvPowerSeries.X j)) else 0 := by
  rw [homogPart_def, mkDerivation_X, coeff_ofCoeff]

/-- The projection `homogPart n D` is homogeneous of multidegree `n`. -/
theorem isHomogDeriv_homogPart (n : Fin d → ℤ) (D : FormalVF d) :
    IsHomogDeriv n (homogPart n D) := by
  rw [isHomogDeriv_iff]; intro j e he
  rw [coeff_homogPart_X, ite_eq_right_iff.mpr fun h ↦ absurd h he]

@[simp] theorem homogPart_zero (n : Fin d → ℤ) : homogPart n (0 : FormalVF d) = 0 :=
  derivation_ext fun j ↦ MvPowerSeries.ext fun e ↦ by simp

@[simp] theorem homogPart_add (n : Fin d → ℤ) (D₁ D₂ : FormalVF d) :
    homogPart n (D₁ + D₂) = homogPart n D₁ + homogPart n D₂ :=
  derivation_ext fun j ↦ MvPowerSeries.ext fun e ↦ by
    simp only [add_apply, map_add, coeff_homogPart_X]; split_ifs <;> simp

@[simp] theorem homogPart_smul (n : Fin d → ℤ) (a : ℂ) (D : FormalVF d) :
    homogPart n (a • D) = a • homogPart n D :=
  derivation_ext fun j ↦ MvPowerSeries.ext fun e ↦ by
    simp only [smul_apply, coeff_smul, coeff_homogPart_X]; split_ifs <;> simp

/-- `homogPart n` fixes any derivation already homogeneous of multidegree `n`. -/
theorem homogPart_eq_self_of_isHomogDeriv {n : Fin d → ℤ} {D : FormalVF d}
    (hD : IsHomogDeriv n D) : homogPart n D = D :=
  derivation_ext fun j ↦ MvPowerSeries.ext fun e ↦ by
    rw [coeff_homogPart_X]; split_ifs with h
    · rfl
    · exact (isHomogDeriv_iff.mp hD j e h).symm

/-- `homogPart n` annihilates any derivation homogeneous of a distinct multidegree `m ≠ n`. -/
theorem homogPart_eq_zero_of_ne {m n : Fin d → ℤ} {D : FormalVF d}
    (hD : IsHomogDeriv m D) (hmn : m ≠ n) : homogPart n D = 0 :=
  derivation_ext fun j ↦ MvPowerSeries.ext fun e ↦ by
    rw [coeff_homogPart_X, zero_apply, coeff_zero]; split_ifs with h
    · exact isHomogDeriv_iff.mp hD j e fun hm ↦ hmn (add_left_cancel (hm.symm.trans h))
    · rfl

/-- The diagonal linear vector field `linearVF lam` is homogeneous of multidegree `0`. -/
theorem isHomogDeriv_linearVF (lam : Fin d → ℂ) : IsHomogDeriv 0 (linearVF lam) := by
  rw [isHomogDeriv_iff]; intro j e he
  rw [linearVF_X, coeff_C_mul, X_def, coeff_monomial]; split_ifs with h
  · exfalso; apply he; subst h; ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [Finsupp.single_eq_of_ne hk, Pi.single_eq_of_ne hk]
  · simp

/-- Extracting multidegree `n` with `1 ≤ totalDeg n` from `X.totalOp` recovers `X.term n`. -/
theorem homogPart_preparedVF_totalOp (X : PreparedVF d) {n : Fin d → ℤ} (hn : 1 ≤ totalDeg n) :
    homogPart n X.totalOp = X.term n := by
  have hn0 : (0 : Fin d → ℤ) ≠ n := fun h0 ↦ by rw [← h0, totalDeg_zero] at hn; omega
  refine derivation_ext fun j ↦ MvPowerSeries.ext fun e ↦ ?_
  rw [coeff_homogPart_X]; split_ifs with he
  · rw [PreparedVF.coeff_totalOp_X, isHomogDeriv_iff.mp (isHomogDeriv_linearVF X.eig) j e
      fun h0 ↦ hn0 (add_left_cancel (h0.symm.trans he)), zero_add]
    by_cases hmem : n ∈ preparedIndexFinset d e.degree
    · exact Finset.sum_eq_single n (fun m _ hmn ↦ isHomogDeriv_iff.mp (X.term_homog m) j e
        fun hm ↦ hmn (add_left_cancel (hm.symm.trans he))) (fun h ↦ absurd hmem h)
    · rw [PreparedVF.coeff_term_X_eq_zero_of_notMem hmem]
      exact Finset.sum_eq_zero fun m hm ↦ isHomogDeriv_iff.mp (X.term_homog m) j e
        fun heq ↦ hmem ((add_left_cancel (heq.symm.trans he)) ▸ hm)
  · exact (isHomogDeriv_iff.mp (X.term_homog n) j e he).symm

end HomogPart

/-! ### 2. Infinitesimal perturbation `X_ε` and polynomial expansion -/

section InfinitesimalPerturbation

variable {d : ℕ}

private lemma zero_lie_vf (B : FormalVF d) : ⁅(0 : FormalVF d), B⁆ = 0 := by
  ext f; simp

private lemma add_lie_vf (D₁ D₂ B : FormalVF d) : ⁅D₁ + D₂, B⁆ = ⁅D₁, B⁆ + ⁅D₂, B⁆ := by
  ext f; simp [Derivation.commutator_apply]

private lemma derivation_sum_apply {ι : Type*} (s : Finset ι) (D : ι → FormalVF d)
    (f : FormalSeries d) : (∑ i ∈ s, D i) f = ∑ i ∈ s, D i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma sum_lie_right {ι : Type*} (s : Finset ι) (D : ι → FormalVF d) (B : FormalVF d) :
    ⁅∑ i ∈ s, D i, B⁆ = ∑ i ∈ s, ⁅D i, B⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_lie_vf, ih, Finset.sum_insert hi]

/-- The infinitesimally conjugated formal vector field `X_ε = exp(-ε B_c) X exp(ε B_c)`. -/
noncomputable def infConjOp (X : PreparedVF d) (c : Fin d → ℤ) (hc : IsPreparedIndex c)
    (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (ε : ℂ) : FormalVF d :=
  infConj ε Bc (hBc.raisesDeg_of_prepared hc) X.totalOp

/-- Defining formula for `infConjOp`. -/
theorem infConjOp_def (X : PreparedVF d) (c : Fin d → ℤ) (hc : IsPreparedIndex c)
    (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (ε : ℂ) :
    infConjOp X c hc Bc hBc ε = infConj ε Bc (hBc.raisesDeg_of_prepared hc) X.totalOp := by rfl

/-- Homogeneous component `B_{ε, n}` of `infConjOp X c hc Bc hBc ε` supported on prepared indices.
-/
noncomputable def infConjTerm (X : PreparedVF d) (c : Fin d → ℤ) (hc : IsPreparedIndex c)
    (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (ε : ℂ) (n : Fin d → ℤ) : FormalVF d :=
  by classical exact if IsPreparedIndex n then homogPart n (infConjOp X c hc Bc hBc ε) else 0

/-- Defining formula for `infConjTerm`. -/
theorem infConjTerm_def (X : PreparedVF d) (c : Fin d → ℤ) (hc : IsPreparedIndex c)
    (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (ε : ℂ) (n : Fin d → ℤ) :
    infConjTerm X c hc Bc hBc ε n =
      by classical exact if IsPreparedIndex n then homogPart n (infConjOp X c hc Bc hBc ε) else 0 :=
  by rfl

/-- At `ε = 0`, `infConjTerm` reduces to the unperturbed family `X.term`. -/
@[simp] theorem infConjTerm_zero (X : PreparedVF d) (c : Fin d → ℤ) (hc : IsPreparedIndex c)
    (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (n : Fin d → ℤ) :
    infConjTerm X c hc Bc hBc 0 n = X.term n := by
  classical
  rw [infConjTerm_def, infConjOp_def, infConj_zero]; split_ifs with hn
  · exact homogPart_preparedVF_totalOp X (isPreparedIndex_iff.mp hn).2
  · by_cases hmem : n ∈ X.alphabet
    · exact absurd (X.alphabet_prepared n hmem) hn
    · exact (X.term_outside n hmem).symm

/-- For every `ε`, `infConjTerm X c hc Bc hBc ε` forms a homogeneous prepared family. -/
theorem isHomogFamily_infConjTerm (X : PreparedVF d) (c : Fin d → ℤ) (hc : IsPreparedIndex c)
    (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (ε : ℂ) :
    IsHomogFamily (infConjTerm X c hc Bc hBc ε) := by
  classical
  rw [isHomogFamily_iff]; intro n; rw [infConjTerm_def]; split_ifs with hn
  · exact ⟨isHomogDeriv_homogPart n _, Or.inr (isPreparedIndex_iff.mp hn).2⟩
  · exact ⟨isHomogDeriv_zero n, Or.inl rfl⟩

/-- Order-one homogeneous term `ω(c) δ_{n,c} B_c + [B_{n - c}, B_c]` in `infConjTerm`. -/
noncomputable def firstOrderTerm (X : PreparedVF d) (c : Fin d → ℤ) (Bc : FormalVF d)
    (n : Fin d → ℤ) : FormalVF d :=
  (if n = c then weight X.eig c • Bc else 0) + ⁅X.term (n - c), Bc⁆

/-- Defining formula for `firstOrderTerm`. -/
theorem firstOrderTerm_def (X : PreparedVF d) (c : Fin d → ℤ) (Bc : FormalVF d)
    (n : Fin d → ℤ) :
    firstOrderTerm X c Bc n =
      (if n = c then weight X.eig c • Bc else 0) + ⁅X.term (n - c), Bc⁆ := by rfl

/-- `firstOrderTerm X c Bc n` is homogeneous of multidegree `n`. -/
theorem isHomogDeriv_firstOrderTerm (X : PreparedVF d) (c : Fin d → ℤ)
    {Bc : FormalVF d} (hBc : IsHomogDeriv c Bc) (n : Fin d → ℤ) :
    IsHomogDeriv n (firstOrderTerm X c Bc n) := by
  rw [firstOrderTerm_def]; refine IsHomogDeriv.add ?_ ?_
  · split_ifs with hnc
    · subst hnc; exact hBc.smul _
    · exact isHomogDeriv_zero n
  · have h := (X.term_homog (n - c)).lie_homog hBc; rwa [sub_add_cancel] at h

/-- `firstOrderTerm X c Bc` vanishes outside prepared indices. -/
theorem firstOrderTerm_eq_zero_of_not_isPreparedIndex (X : PreparedVF d) {c : Fin d → ℤ}
    (hc : IsPreparedIndex c) {Bc : FormalVF d} (hBc : IsHomogDeriv c Bc)
    {n : Fin d → ℤ} (hn : ¬ IsPreparedIndex n) :
    firstOrderTerm X c Bc n = 0 := by
  have hnc : n ≠ c := fun h ↦ hn (h ▸ hc)
  rw [firstOrderTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnc, zero_add]
  by_cases hmem : n - c ∈ X.alphabet
  · have hdeg : 1 ≤ totalDeg n := by
      have := (isPreparedIndex_iff.mp (X.alphabet_prepared (n - c) hmem)).2
      have := (isPreparedIndex_iff.mp hc).2; have := totalDeg_sub n c; omega
    have hhom : IsHomogDeriv n ⁅X.term (n - c), Bc⁆ := by
      have h := (X.term_homog (n - c)).lie_homog hBc; rwa [sub_add_cancel] at h
    by_contra hne; exact hn (hhom.isPreparedIndex_of_ne_zero hdeg hne)
  · rw [X.term_outside (n - c) hmem, zero_lie_vf]

/-- `firstOrderTerm X c Bc` forms a homogeneous prepared family. -/
theorem isHomogFamily_firstOrderTerm (X : PreparedVF d) {c : Fin d → ℤ}
    (hc : IsPreparedIndex c) {Bc : FormalVF d} (hBc : IsHomogDeriv c Bc) :
    IsHomogFamily (firstOrderTerm X c Bc) := by
  rw [isHomogFamily_iff]; intro n; refine ⟨isHomogDeriv_firstOrderTerm X c hBc n, ?_⟩
  by_cases hn : IsPreparedIndex n
  · exact Or.inr (isPreparedIndex_iff.mp hn).2
  · exact Or.inl (firstOrderTerm_eq_zero_of_not_isPreparedIndex X hc hBc hn)

private noncomputable def adDeriv (B Y : FormalVF d) : FormalVF d := ⁅Y, B⁆

private noncomputable def infConjOrder (k : ℕ) (B X : FormalVF d) : FormalVF d :=
  (k.factorial : ℂ)⁻¹ • (adDeriv B)^[k] X

private lemma expAdSeries_coeff_eq_infConjOrder (B X : FormalVF d) (k : ℕ) :
    (expAdSeries B.toLinearMap X.toLinearMap).coeff k = (infConjOrder k B X).toLinearMap := by
  have hiter : ∀ r, ((adDeriv B)^[r] X).toLinearMap = (adRight B.toLinearMap)^[r] X.toLinearMap :=
    fun r ↦ by
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', adDeriv,
          ← adRight_derivation, ih]
  rw [coeff_expAdSeries, ← hiter k, infConjOrder]; rfl

private lemma coeff_adDeriv_iterate_eq_zero {B : FormalVF d} (hB : RaisesDeg B) (X : FormalVF d)
    (k : ℕ) :
    ∀ (m : ℕ) (f : FormalSeries d),
      (∀ u : Fin d →₀ ℕ, u.degree < m → coeff u f = 0) →
      ∀ e : Fin d →₀ ℕ, e.degree + 1 < m + k → coeff e (((adDeriv B)^[k] X) f) = 0 := by
  induction k with
  | zero =>
    intro m f hf e he
    cases m with
    | zero => omega
    | succ m => exact coeff_derivation_eq_zero_of_lt_add_two X hf (by omega)
  | succ k ih =>
    intro m f hf e he
    rw [Function.iterate_succ_apply', adDeriv, Derivation.commutator_apply, map_sub,
      ih (m + 1) (B f) (fun u hu ↦ raisesDeg_iff.mp hB m f hf u hu) e (by omega)]
    have h2 : coeff e (B (((adDeriv B)^[k] X) f)) = 0 := by
      cases hmk : m + k with
      | zero => omega
      | succ r => exact raisesDeg_iff.mp hB r _ (fun u hu ↦ ih m f hf u (by omega)) e (by omega)
    rw [h2, sub_self]

private lemma coeff_derivation_eq_of_coeff_X_eq {D₁ D₂ : FormalVF d} {e : Fin d →₀ ℕ}
    (h : ∀ (j : Fin d) (u : Fin d →₀ ℕ), u.degree ≤ e.degree →
      coeff u (D₁ (MvPowerSeries.X j)) = coeff u (D₂ (MvPowerSeries.X j)))
    (f : FormalSeries d) : coeff e (D₁ f) = coeff e (D₂ f) := by
  rw [coeff_derivation_apply, coeff_derivation_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun uv huv ↦ ?_
  rw [Finset.mem_antidiagonal] at huv
  rw [h j uv.2 (by rw [← huv, map_add]; omega)]

private lemma coeff_homogPart_infConj (t : ℂ) {B : FormalVF d} (hB : RaisesDeg B) (X : FormalVF d)
    (n : Fin d → ℤ) (f : FormalSeries d) (e : Fin d →₀ ℕ) :
    coeff e (homogPart n (infConj t B hB X) f) =
      ∑ k ∈ Finset.range (e.degree + 2), t ^ k * coeff e (homogPart n (infConjOrder k B X) f) := by
  let S : FormalVF d := ∑ k ∈ Finset.range (e.degree + 2), t ^ k • homogPart n (infConjOrder k B X)
  have hX : ∀ (j : Fin d) (u : Fin d →₀ ℕ), u.degree ≤ e.degree →
      coeff u (homogPart n (infConj t B hB X) (MvPowerSeries.X j)) =
        coeff u (S (MvPowerSeries.X j)) := by
    intro j u hu
    rw [derivation_sum_apply, map_sum, coeff_homogPart_X]
    simp_rw [smul_apply, coeff_smul, coeff_homogPart_X]; split_ifs with h
    · rw [coeff_infConj]
      refine (Finset.sum_subset (Finset.range_mono (by omega : u.degree + 2 ≤ e.degree + 2))
        ?_).trans (Finset.sum_congr rfl fun k _ ↦ by
          rw [expAdSeries_coeff_eq_infConjOrder, Derivation.coeFn_coe])
      intro k _ hk
      have hge : u.degree + 2 ≤ k := by simpa [Finset.mem_range] using hk
      rw [expAdSeries_coeff_eq_infConjOrder, Derivation.coeFn_coe, infConjOrder, smul_apply,
        coeff_smul]
      have hXj : ∀ w : Fin d →₀ ℕ, w.degree < 1 →
          coeff w (MvPowerSeries.X j : FormalSeries d) = 0 := fun w hw ↦ by
        rw [X_def, coeff_monomial]; split_ifs with h0
        · subst h0; simp at hw
        · rfl
      rw [coeff_adDeriv_iterate_eq_zero hB X k 1 _ hXj u (by omega), mul_zero, mul_zero]
    · simp
  rw [coeff_derivation_eq_of_coeff_X_eq hX f, derivation_sum_apply, map_sum]
  simp_rw [smul_apply, coeff_smul]

private lemma homogPart_lie_totalOp (X : PreparedVF d) {c : Fin d → ℤ} (hc : IsPreparedIndex c)
    {Bc : FormalVF d} (hBc : IsHomogDeriv c Bc) (n : Fin d → ℤ) :
    homogPart n ⁅X.totalOp, Bc⁆ = firstOrderTerm X c Bc n := by
  rw [PreparedVF.totalOp_def, add_lie_vf, homogPart_add, firstOrderTerm_def]; congr 1
  · rw [hBc.lie_linearVF X.eig]; split_ifs with hnc
    · subst hnc; exact homogPart_eq_self_of_isHomogDeriv (hBc.smul _)
    · exact homogPart_eq_zero_of_ne (hBc.smul _) (Ne.symm hnc)
  · refine derivation_ext fun j ↦ MvPowerSeries.ext fun e ↦ ?_
    rw [coeff_homogPart_X]
    have hhom_rhs : IsHomogDeriv n ⁅X.term (n - c), Bc⁆ := by
      have h := (X.term_homog (n - c)).lie_homog hBc; rwa [sub_add_cancel] at h
    split_ifs with he
    · let K := e.degree + 1
      let SK : FormalVF d := ∑ m ∈ preparedIndexFinset d K, X.term m
      have hSK_X : ∀ (i : Fin d) (u : Fin d →₀ ℕ), u.degree ≤ K →
          coeff u (X.nonlinOp (MvPowerSeries.X i)) = coeff u (SK (MvPowerSeries.X i)) := by
        intro i u hu
        rw [PreparedVF.coeff_nonlinOp_X, derivation_sum_apply, map_sum]
        refine Finset.sum_subset (fun m hm ↦ ?_) fun m _ hm ↦
          PreparedVF.coeff_term_X_eq_zero_of_notMem hm
        rw [mem_preparedIndexFinset] at hm ⊢; exact ⟨hm.1, hm.2.trans (Int.ofNat_le.mpr hu)⟩
      have h1 := coeff_derivation_eq_of_coeff_X_eq (D₁ := X.nonlinOp) (D₂ := SK) (e := e)
        (fun i u hu ↦ hSK_X i u (by dsimp [K]; omega)) (Bc (MvPowerSeries.X j))
      have h2 : coeff e (Bc (X.nonlinOp (MvPowerSeries.X j))) =
          coeff e (Bc (SK (MvPowerSeries.X j))) := by
        have hd := coeff_derivation_eq_zero_of_lt_add_two Bc (k := e.degree + 1)
          (f := X.nonlinOp (MvPowerSeries.X j) - SK (MvPowerSeries.X j))
          (fun u hu ↦ by rw [map_sub, hSK_X j u (by dsimp [K]; omega), sub_self]) (e := e)
          (by omega)
        rw [map_sub, map_sub, sub_eq_zero] at hd; exact hd
      rw [Derivation.commutator_apply, map_sub, h1, h2, ← map_sub, ← Derivation.commutator_apply,
        sum_lie_right, derivation_sum_apply, map_sum]
      by_cases hmem : n - c ∈ preparedIndexFinset d K
      · exact Finset.sum_eq_single (n - c)
          (fun m _ hmn ↦ isHomogDeriv_iff.mp ((X.term_homog m).lie_homog hBc) j e fun hm ↦
            hmn (by rw [← add_left_cancel (hm.symm.trans he), add_sub_cancel_right]))
          (fun h ↦ absurd hmem h)
      · have hzero : X.term (n - c) = 0 := by
          by_cases hA : n - c ∈ X.alphabet
          · exfalso; apply hmem; rw [mem_preparedIndexFinset]
            have htd := congrArg totalDeg he
            rw [totalDeg_finsupp_coe, totalDeg_add, totalDeg_single] at htd
            have := (isPreparedIndex_iff.mp hc).2; have := totalDeg_sub n c
            exact ⟨X.alphabet_prepared (n - c) hA, by dsimp [K]; omega⟩
          · exact X.term_outside (n - c) hA
        rw [hzero, zero_lie_vf, zero_apply, coeff_zero]
        exact Finset.sum_eq_zero fun m hm ↦
          isHomogDeriv_iff.mp ((X.term_homog m).lie_homog hBc) j e fun heq ↦
            hmem (by rw [← add_left_cancel (heq.symm.trans he), add_sub_cancel_right]; exact hm)
    · exact (isHomogDeriv_iff.mp hhom_rhs j e he).symm

private def HasPolyExp (h : ℂ → ℂ) (c₀ c₁ : ℂ) : Prop :=
  ∃ R : Polynomial ℂ, ∀ ε : ℂ, h ε = c₀ + ε * c₁ + ε ^ 2 * R.eval ε

private lemma hasPolyExp_add {h₁ h₂ : ℂ → ℂ} {a₁ b₁ a₂ b₂ : ℂ}
    (h1 : HasPolyExp h₁ a₁ b₁) (h2 : HasPolyExp h₂ a₂ b₂) :
    HasPolyExp (fun ε ↦ h₁ ε + h₂ ε) (a₁ + a₂) (b₁ + b₂) := by
  rcases h1 with ⟨R₁, hR₁⟩; rcases h2 with ⟨R₂, hR₂⟩
  exact ⟨R₁ + R₂, fun ε ↦ by dsimp only; rw [hR₁ ε, hR₂ ε, Polynomial.eval_add]; ring⟩

private lemma hasPolyExp_mul {h₁ h₂ : ℂ → ℂ} {a₁ b₁ a₂ b₂ : ℂ}
    (h1 : HasPolyExp h₁ a₁ b₁) (h2 : HasPolyExp h₂ a₂ b₂) :
    HasPolyExp (fun ε ↦ h₁ ε * h₂ ε) (a₁ * a₂) (a₁ * b₂ + b₁ * a₂) := by
  rcases h1 with ⟨R₁, hR₁⟩; rcases h2 with ⟨R₂, hR₂⟩
  refine ⟨Polynomial.C (b₁ * b₂) + (Polynomial.C a₁ + Polynomial.C b₁ * Polynomial.X) * R₂ +
      (Polynomial.C a₂ + Polynomial.C b₂ * Polynomial.X) * R₁ + Polynomial.X ^ 2 * R₁ * R₂,
      fun ε ↦ ?_⟩
  dsimp only; rw [hR₁ ε, hR₂ ε]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]; ring

private lemma hasPolyExp_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (a b : ι → ℂ)
    (hf : ∀ i ∈ s, HasPolyExp (f i) (a i) (b i)) :
    HasPolyExp (fun ε ↦ ∑ i ∈ s, f i ε) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ ↦ by simp⟩
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using hasPolyExp_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Exact polynomial expansion of `infConjTerm` in `ε` at every monomial `e`. -/
theorem coeff_infConjTerm_expansion (X : PreparedVF d) (c : Fin d → ℤ) (hc : IsPreparedIndex c)
    (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (n : Fin d → ℤ) (f : FormalSeries d)
    (e : Fin d →₀ ℕ) :
    ∃ P : Polynomial ℂ, ∀ ε : ℂ,
      coeff e (infConjTerm X c hc Bc hBc ε n f) =
        coeff e (X.term n f) + ε * coeff e (firstOrderTerm X c Bc n f) + ε ^ 2 * P.eval ε := by
  classical
  by_cases hn : IsPreparedIndex n
  · refine ⟨∑ k ∈ Finset.range e.degree,
        Polynomial.C (coeff e (homogPart n (infConjOrder (k + 2) Bc X.totalOp) f)) *
          Polynomial.X ^ k, fun ε ↦ ?_⟩
    rw [infConjTerm_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h, infConjOp_def,
      coeff_homogPart_infConj ε (hBc.raisesDeg_of_prepared hc) X.totalOp n f e,
      Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : homogPart n (infConjOrder 0 Bc X.totalOp) = X.term n := by
      simpa [infConjOrder] using homogPart_preparedVF_totalOp X (isPreparedIndex_iff.mp hn).2
    have h1 : homogPart n (infConjOrder 1 Bc X.totalOp) = firstOrderTerm X c Bc n := by
      simpa [infConjOrder, adDeriv] using homogPart_lie_totalOp X hc hBc n
    have heval : Polynomial.eval ε (∑ k ∈ Finset.range e.degree,
          Polynomial.C (coeff e (homogPart n (infConjOrder (k + 2) Bc X.totalOp) f)) *
            Polynomial.X ^ k) =
        ∑ k ∈ Finset.range e.degree,
          coeff e (homogPart n (infConjOrder (k + 2) Bc X.totalOp) f) * ε ^ k := by
      change Polynomial.evalRingHom ε _ = _; rw [map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [h0, h1, heval, Finset.mul_sum, pow_zero, one_mul, pow_one]
    have htail :
        (∑ k ∈ Finset.range e.degree,
          ε ^ (k + 1 + 1) * coeff e (homogPart n (infConjOrder (k + 1 + 1) Bc X.totalOp) f)) =
        ∑ k ∈ Finset.range e.degree,
          ε ^ 2 * (coeff e (homogPart n (infConjOrder (k + 2) Bc X.totalOp) f) * ε ^ k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [show k + 1 + 1 = k + 2 from rfl, pow_add]; ring
    rw [htail]; ring
  · refine ⟨0, fun ε ↦ ?_⟩
    have hX0 : X.term n = 0 := by
      by_cases hA : n ∈ X.alphabet
      · exact absurd (X.alphabet_prepared n hA) hn
      · exact X.term_outside n hA
    rw [infConjTerm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn, hX0,
      firstOrderTerm_eq_zero_of_not_isPreparedIndex X hc hBc hn]; simp

end InfinitesimalPerturbation

/-! ### 3. Definition of `varVF` and order-one expansion of `Act^{M^•}(X_ε)` -/

section VarianceDefinition

variable {d : ℕ}

/-- Word operator product with the `j`-th factor `B w[j]` replaced by `C w[j]`. -/
noncomputable def wordOpReplace {α : Type*} (B C : α → FormalVF d) (w : List α)
    (j : Fin w.length) : Module.End ℂ (FormalSeries d) :=
  wordOp B (w.drop (j.val + 1)) ∘ₗ (C w[j]).toLinearMap ∘ₗ wordOp B (w.take j.val)

/-- Defining formula for `wordOpReplace`. -/
theorem wordOpReplace_def {α : Type*} (B C : α → FormalVF d) (w : List α) (j : Fin w.length) :
    wordOpReplace B C w j =
      wordOp B (w.drop (j.val + 1)) ∘ₗ (C w[j]).toLinearMap ∘ₗ wordOp B (w.take j.val) := by rfl

@[simp] theorem wordOpReplace_cons_zero {α : Type*} (B C : α → FormalVF d) (a : α) (w : List α) :
    wordOpReplace B C (a :: w) (0 : Fin (w.length + 1)) = wordOp B w ∘ₗ (C a).toLinearMap := by
  simp [wordOpReplace_def, LinearMap.comp_id]

@[simp] theorem wordOpReplace_cons_succ {α : Type*} (B C : α → FormalVF d) (a : α) (w : List α)
    (j : Fin w.length) :
    wordOpReplace B C (a :: w) j.succ = wordOpReplace B C w j ∘ₗ (B a).toLinearMap := by
  simp [wordOpReplace_def, LinearMap.comp_assoc]

/-- Action `Act^{M^•}(X_ε)` of a mould `M` on the infinitesimally perturbed family. -/
noncomputable def actEps (X : PreparedVF d) (c : Fin d → ℤ) (hc : IsPreparedIndex c)
    (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (M : Mould (Fin d → ℤ)) (ε : ℂ) :
    Module.End ℂ (FormalSeries d) :=
  act (infConjTerm X c hc Bc hBc ε) M

/-- Defining formula for `actEps`. -/
theorem actEps_def (X : PreparedVF d) (c : Fin d → ℤ) (hc : IsPreparedIndex c)
    (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (M : Mould (Fin d → ℤ)) (ε : ℂ) :
    actEps X c hc Bc hBc M ε = act (infConjTerm X c hc Bc hBc ε) M := by rfl

/-- The variance `Var_c(X_{M, A})` of a mould action under the infinitesimal perturbation `B_c`,
defined as the exact order-one linear endomorphism in `ε`. -/
noncomputable def varVF (X : PreparedVF d) (c : Fin d → ℤ) (_hc : IsPreparedIndex c)
    (Bc : FormalVF d) (_hBc : IsHomogDeriv c Bc) (M : Mould (Fin d → ℤ)) :
    Module.End ℂ (FormalSeries d) where
  toFun f := ofCoeff fun e ↦
    ∑ w ∈ wordsUpTo (preparedIndexFinset d e.degree) e.degree,
      M w * ∑ j : Fin w.length, coeff e (wordOpReplace X.term (firstOrderTerm X c Bc) w j f)
  map_add' f g := by ext e; simp only [coeff_ofCoeff, map_add, Finset.sum_add_distrib, mul_add]
  map_smul' a f := by
    ext e
    simp only [coeff_ofCoeff, RingHom.id_apply, map_smul, smul_eq_mul, ← Finset.mul_sum]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Coefficient formula for `varVF`. -/
theorem coeff_varVF (X : PreparedVF d) (c : Fin d → ℤ) (hc : IsPreparedIndex c)
    (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (M : Mould (Fin d → ℤ))
    (f : FormalSeries d) (e : Fin d →₀ ℕ) :
    coeff e (varVF X c hc Bc hBc M f) =
      ∑ w ∈ wordsUpTo (preparedIndexFinset d e.degree) e.degree,
        M w * ∑ j : Fin w.length, coeff e (wordOpReplace X.term (firstOrderTerm X c Bc) w j f) := by
  change coeff e (ofCoeff _) = _; rw [coeff_ofCoeff]

private noncomputable def degLeFinset (d N : ℕ) : Finset (Fin d →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (N + 1)).image
    Finsupp.equivFunOnFinite.symm).filter fun m ↦ m.degree ≤ N

private lemma mem_degLeFinset {N : ℕ} {m : Fin d →₀ ℕ} : m ∈ degLeFinset d N ↔ m.degree ≤ N := by
  simp only [degLeFinset, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hm; refine ⟨fun i ↦ m i, fun i ↦ ?_, by ext i; rfl⟩
  have hle : (m i : ℤ) ≤ (m.degree : ℤ) := by
    rw [← totalDeg_finsupp_coe, totalDeg_def]
    exact Finset.single_le_sum (f := fun k ↦ (m k : ℤ))
      (fun _ _ ↦ Int.natCast_nonneg _) (Finset.mem_univ i)
  change m i < N + 1; omega

private lemma coeff_eq_sum_degLeFinset {T : Module.End ℂ (FormalSeries d)} {e : Fin d →₀ ℕ}
    (hT : ∀ h : FormalSeries d, (∀ m : Fin d →₀ ℕ, m.degree < e.degree + 1 → coeff m h = 0) →
      coeff e (T h) = 0) (g : FormalSeries d) :
    coeff e (T g) = ∑ m ∈ degLeFinset d e.degree, coeff m g * coeff e (T (monomial m 1)) := by
  classical
  let gTrunc : FormalSeries d := ∑ m ∈ degLeFinset d e.degree, coeff m g • monomial m 1
  have hdiff : ∀ u : Fin d →₀ ℕ, u.degree < e.degree + 1 → coeff u (g - gTrunc) = 0 := by
    intro u hu; rw [map_sub, sub_eq_zero]
    simp only [gTrunc, map_sum, coeff_smul, coeff_monomial]
    rw [Finset.sum_eq_single u
      (fun m _ hmu ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hmu, mul_zero])
      (fun h ↦ absurd (mem_degLeFinset.mpr (by omega)) h)]; simp
  have h0 := hT (g - gTrunc) hdiff; rw [map_sub, map_sub, sub_eq_zero] at h0; rw [h0]
  simp only [gTrunc, map_sum, LinearMap.map_smul, smul_eq_mul]

private lemma coeff_wordOpReplace_eq_zero_of_lt {α : Type*} {B C : α → FormalVF d}
    (hB : ∀ a, RaisesDeg (B a)) (hC : ∀ a, RaisesDeg (C a)) (w : List α) (j : Fin w.length)
    {k : ℕ} {h : FormalSeries d} (hh : ∀ m : Fin d →₀ ℕ, m.degree < k → coeff m h = 0)
    {e : Fin d →₀ ℕ} (he : e.degree < k + w.length) :
    coeff e (wordOpReplace B C w j h) = 0 := by
  rw [wordOpReplace_def, LinearMap.comp_apply, LinearMap.comp_apply, Derivation.coeFn_coe]
  have h1 : ∀ m : Fin d →₀ ℕ, m.degree < k + (w.take j.val).length →
      coeff m (wordOp B (w.take j.val) h) = 0 :=
    fun m hm ↦ coeff_wordOp_eq_zero_of_lt_add B hB (w.take j.val) hh hm
  have h2 : ∀ m : Fin d →₀ ℕ, m.degree < k + (w.take j.val).length + 1 →
      coeff m (C w[j] (wordOp B (w.take j.val) h)) = 0 :=
    fun m hm ↦ raisesDeg_iff.mp (hC w[j]) _ _ h1 m hm
  refine coeff_wordOp_eq_zero_of_lt_add B hB (w.drop (j.val + 1)) h2 ?_
  simp only [List.length_take, List.length_drop]; omega

private lemma hasPolyExp_coeff_wordOp (X : PreparedVF d) (c : Fin d → ℤ) (hc : IsPreparedIndex c)
    (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (w : List (Fin d → ℤ)) :
    ∀ (f : FormalSeries d) (e : Fin d →₀ ℕ),
      HasPolyExp (fun ε ↦ coeff e (wordOp (infConjTerm X c hc Bc hBc ε) w f))
        (coeff e (wordOp X.term w f))
        (∑ j : Fin w.length, coeff e (wordOpReplace X.term (firstOrderTerm X c Bc) w j f)) := by
  have hB0 := X.isHomogFamily_term.raisesDeg
  have hC := (isHomogFamily_firstOrderTerm X hc hBc).raisesDeg
  induction w with
  | nil => intro f e; exact ⟨0, fun _ ↦ by simp⟩
  | cons a u ih =>
    intro f e
    have hsplit : (fun ε ↦ coeff e (wordOp (infConjTerm X c hc Bc hBc ε) (a :: u) f)) =
        fun ε ↦ ∑ m ∈ degLeFinset d e.degree,
          coeff m (infConjTerm X c hc Bc hBc ε a f) *
            coeff e (wordOp (infConjTerm X c hc Bc hBc ε) u (monomial m 1)) := funext fun ε ↦ by
      rw [wordOp_cons, LinearMap.comp_apply, Derivation.coeFn_coe]
      exact coeff_eq_sum_degLeFinset (fun h hh ↦ coeff_wordOp_eq_zero_of_lt_add _
        (isHomogFamily_infConjTerm X c hc Bc hBc ε).raisesDeg u hh (by omega)) _
    have hsum := hasPolyExp_sum (degLeFinset d e.degree) _ _ _ fun m _ ↦
      hasPolyExp_mul (coeff_infConjTerm_expansion X c hc Bc hBc a f m) (ih (monomial m 1) e)
    rw [hsplit]
    have hc0 : (∑ m ∈ degLeFinset d e.degree,
          coeff m (X.term a f) * coeff e (wordOp X.term u (monomial m 1))) =
        coeff e (wordOp X.term (a :: u) f) := by
      rw [wordOp_cons, LinearMap.comp_apply, Derivation.coeFn_coe]
      exact (coeff_eq_sum_degLeFinset
        (fun h hh ↦ coeff_wordOp_eq_zero_of_lt_add _ hB0 u hh (by omega)) _).symm
    have hc1 : (∑ m ∈ degLeFinset d e.degree,
          (coeff m (X.term a f) * (∑ k : Fin u.length,
              coeff e (wordOpReplace X.term (firstOrderTerm X c Bc) u k (monomial m 1))) +
            coeff m (firstOrderTerm X c Bc a f) * coeff e (wordOp X.term u (monomial m 1)))) =
        ∑ j : Fin (a :: u).length,
          coeff e (wordOpReplace X.term (firstOrderTerm X c Bc) (a :: u) j f) := by
      rw [Finset.sum_add_distrib, add_comm]
      change _ = ∑ j : Fin (u.length + 1),
        coeff e (wordOpReplace X.term (firstOrderTerm X c Bc) (a :: u) j f)
      rw [Fin.sum_univ_succ]; congr 1
      · rw [wordOpReplace_cons_zero, LinearMap.comp_apply, Derivation.coeFn_coe]
        exact (coeff_eq_sum_degLeFinset
          (fun h hh ↦ coeff_wordOp_eq_zero_of_lt_add _ hB0 u hh (by omega)) _).symm
      · simp only [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [wordOpReplace_cons_succ, LinearMap.comp_apply, Derivation.coeFn_coe]
        exact (coeff_eq_sum_degLeFinset
          (fun h hh ↦ coeff_wordOpReplace_eq_zero_of_lt hB0 hC u k hh (by omega)) _).symm
    rwa [hc0, hc1] at hsum

/-- **Definition of variance**: for every mould `M`, power series `f`, and monomial `e`,
`coeff e (Act^M(X_ε)(f)) = coeff e (Act^M(X)(f)) + ε * coeff e (varVF M f) + ε^2 * R(ε)`. -/
theorem coeff_actEps_expansion (X : PreparedVF d) (c : Fin d → ℤ) (hc : IsPreparedIndex c)
    (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (M : Mould (Fin d → ℤ))
    (f : FormalSeries d) (e : Fin d →₀ ℕ) :
    ∃ R : Polynomial ℂ, ∀ ε : ℂ,
      coeff e (actEps X c hc Bc hBc M ε f) =
        coeff e (act X.term M f) + ε * coeff e (varVF X c hc Bc hBc M f) + ε ^ 2 * R.eval ε := by
  rcases hasPolyExp_sum (wordsUpTo (preparedIndexFinset d e.degree) e.degree)
      (fun w ε ↦ M w * coeff e (wordOp (infConjTerm X c hc Bc hBc ε) w f))
      (fun w ↦ M w * coeff e (wordOp X.term w f))
      (fun w ↦ M w * ∑ j : Fin w.length,
        coeff e (wordOpReplace X.term (firstOrderTerm X c Bc) w j f))
      (fun w _ ↦ by
        rcases hasPolyExp_coeff_wordOp X c hc Bc hBc w f e with ⟨R, hR⟩
        refine ⟨Polynomial.C (M w) * R, fun ε ↦ ?_⟩
        have hRε := hR ε; dsimp only at hRε ⊢
        rw [hRε, Polynomial.eval_mul, Polynomial.eval_C]; ring)
    with ⟨R, hR⟩
  exact ⟨R, fun ε ↦ by rw [actEps_def, coeff_act, coeff_act, coeff_varVF]; exact hR ε⟩

/-- Uniqueness of the order-one coefficient `varVF` in the polynomial `ε`-expansion of `actEps`. -/
theorem eq_varVF_of_expansion (X : PreparedVF d) (c : Fin d → ℤ) (hc : IsPreparedIndex c)
    (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (M : Mould (Fin d → ℤ))
    (f : FormalSeries d) (e : Fin d →₀ ℕ) {a b : ℂ} {R : Polynomial ℂ}
    (h : ∀ ε : ℂ, coeff e (actEps X c hc Bc hBc M ε f) = a + ε * b + ε ^ 2 * R.eval ε) :
    b = coeff e (varVF X c hc Bc hBc M f) := by
  rcases coeff_actEps_expansion X c hc Bc hBc M f e with ⟨R', hR'⟩
  let P : Polynomial ℂ := Polynomial.C (a - coeff e (act X.term M f)) +
    Polynomial.C (b - coeff e (varVF X c hc Bc hBc M f)) * Polynomial.X +
    Polynomial.X ^ 2 * (R - R')
  have hPzero : P = 0 := Polynomial.funext fun ε ↦ by
    have heq := (h ε).symm.trans (hR' ε)
    simp only [P, Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    linear_combination heq
  have hc1 := congrArg (fun Q : Polynomial ℂ ↦ Q.coeff 1) hPzero
  simp only [P, Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow_mul', show (1 : ℕ) ≠ 0 by omega,
    show ¬ (2 : ℕ) ≤ 1 by omega, ↓reduceIte, zero_add, add_zero] at hc1
  exact sub_eq_zero.mp hc1

end VarianceDefinition

/-! ### 4. Theorem 1: General insertion form, alphabet case, and external-letter case -/

section TheoremOne

variable {d : ℕ}

private lemma list_take_append_cons_drop {α : Type*} {w : List α} (j : Fin w.length) :
    w.take j.val ++ w[j] :: w.drop (j.val + 1) = w := by
  change w.take j.val ++ w[j.val]'j.isLt :: w.drop (j.val + 1) = w
  rw [← List.drop_eq_getElem_cons j.isLt, List.take_append_drop]

private lemma sum_wordsUpTo_sigma_fin {α : Type*} [DecidableEq α] (S : Finset α) (K : ℕ)
    (G : List α → α → List α → ℂ) :
    ∑ w ∈ wordsUpTo S K, ∑ j : Fin w.length, G (w.take j.val) w[j] (w.drop (j.val + 1)) =
      ∑ a ∈ wordsUpTo S K, ∑ n ∈ S, ∑ b ∈ wordsUpTo S K,
        if a.length + 1 + b.length ≤ K then G a n b else 0 := by
  let T := ((wordsUpTo S K ×ˢ S) ×ˢ wordsUpTo S K).filter
    fun t ↦ t.1.1.length + 1 + t.2.length ≤ K
  have hR : (∑ a ∈ wordsUpTo S K, ∑ n ∈ S, ∑ b ∈ wordsUpTo S K,
        if a.length + 1 + b.length ≤ K then G a n b else 0) =
      ∑ t ∈ T, G t.1.1 t.1.2 t.2 := by
    rw [← Finset.sum_product', ← Finset.sum_product', Finset.sum_filter]
  rw [hR, ← Finset.sum_sigma (wordsUpTo S K) (fun w ↦ (Finset.univ : Finset (Fin w.length)))
    (fun wj ↦ G (wj.1.take wj.2.val) wj.1[wj.2] (wj.1.drop (wj.2.val + 1)))]
  refine Finset.sum_nbij'
    (fun wj ↦ ((wj.1.take wj.2.val, wj.1[wj.2]), wj.1.drop (wj.2.val + 1)))
    (fun t ↦ ⟨t.1.1 ++ t.1.2 :: t.2, ⟨t.1.1.length, by simp⟩⟩)
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨w, j⟩ hwj
    simp only [Finset.mem_sigma, mem_wordsUpTo_iff, Finset.mem_univ, and_true] at hwj
    simp only [T, Finset.mem_filter, Finset.mem_product, mem_wordsUpTo_iff, List.length_take,
      List.length_drop]
    have hj := j.isLt
    exact ⟨⟨⟨⟨by omega, fun x hx ↦ hwj.2 x (List.mem_of_mem_take hx)⟩,
      hwj.2 _ (List.getElem_mem hj)⟩,
      ⟨by omega, fun x hx ↦ hwj.2 x (List.mem_of_mem_drop hx)⟩⟩, by omega⟩
  · rintro ⟨⟨a, n⟩, b⟩ ht
    simp only [T, Finset.mem_filter, Finset.mem_product, mem_wordsUpTo_iff] at ht
    simp only [Finset.mem_sigma, mem_wordsUpTo_iff, Finset.mem_univ, and_true,
      List.length_append, List.length_cons, List.mem_append, List.mem_cons]
    exact ⟨by omega, fun x hx ↦
      hx.elim (ht.1.1.1.2 x) (fun hx' ↦ hx'.elim (fun h ↦ h ▸ ht.1.1.2) (ht.1.2.2 x))⟩
  · rintro ⟨w, j⟩ _
    refine Sigma.ext (list_take_append_cons_drop j) ?_
    exact (Fin.heq_ext_iff (by simp)).mpr (by simp [Nat.le_of_lt j.isLt])
  · rintro ⟨⟨a, n⟩, b⟩ _
    refine Prod.ext (Prod.ext List.take_left (by simp)) ?_; rw [List.drop_append]; simp

private lemma sum_wordsUpTo_cons {α : Type*} [DecidableEq α] (S : Finset α) (K : ℕ)
    (F : List α → ℂ) (h0 : F [] = 0) :
    ∑ b ∈ wordsUpTo S K, F b =
      ∑ m ∈ S, ∑ b' ∈ wordsUpTo S K, if b'.length + 1 ≤ K then F (m :: b') else 0 := by
  rw [sum_wordsUpTo_eq_sum_range, Finset.sum_range_succ']
  simp only [wordsOfLen_zero, Finset.sum_singleton, h0, add_zero]
  simp_rw [sum_biUnion_wordsOfLen]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sum_wordsUpTo_eq_sum_range, Finset.sum_range_succ]
  have htop : ∑ b' ∈ wordsOfLen S K, (if b'.length + 1 ≤ K then F (m :: b') else 0) = 0 :=
    Finset.sum_eq_zero fun b' hb' ↦ by
      rw [mem_wordsOfLen_iff] at hb'; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
  rw [htop, add_zero]
  refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun b' hb' ↦ ?_
  rw [Finset.mem_range] at hr; rw [mem_wordsOfLen_iff] at hb'
  exact (ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h).symm

private lemma sum_wordsUpTo_concat {α : Type*} [DecidableEq α] (S : Finset α) (K : ℕ)
    (F : List α → ℂ) (h0 : F [] = 0) :
    ∑ a ∈ wordsUpTo S K, F a =
      ∑ a' ∈ wordsUpTo S K, ∑ m ∈ S, if a'.length + 1 ≤ K then F (a' ++ [m]) else 0 := by
  have hrev : ∀ G : List α → ℂ, ∑ w ∈ wordsUpTo S K, G w = ∑ w ∈ wordsUpTo S K, G w.reverse :=
    fun G ↦ Finset.sum_nbij' List.reverse List.reverse
      (fun w hw ↦ by
        simp only [mem_wordsUpTo_iff, List.length_reverse, List.mem_reverse] at hw ⊢; exact hw)
      (fun w hw ↦ by
        simp only [mem_wordsUpTo_iff, List.length_reverse, List.mem_reverse] at hw ⊢; exact hw)
      (fun w _ ↦ List.reverse_reverse w) (fun w _ ↦ List.reverse_reverse w)
      (fun w _ ↦ by rw [List.reverse_reverse])
  rw [hrev F, sum_wordsUpTo_cons S K (fun w ↦ F w.reverse) (by simpa using h0)]
  have h1 : ∀ m ∈ S, (∑ b' ∈ wordsUpTo S K, if b'.length + 1 ≤ K then F (m :: b').reverse else 0) =
      ∑ a' ∈ wordsUpTo S K, if a'.length + 1 ≤ K then F (a' ++ [m]) else 0 := fun m _ ↦ by
    rw [hrev (fun a' ↦ if a'.length + 1 ≤ K then F (m :: a').reverse else 0)]
    exact Finset.sum_congr rfl fun a' _ ↦ by simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]

private lemma coeff_comp_homog_eq_zero_of_lt {B : (Fin d → ℤ) → FormalVF d} (hB : IsHomogFamily B)
    {n : Fin d → ℤ} {D : FormalVF d} (hD : IsHomogDeriv n D) (a b : List (Fin d → ℤ))
    (f : FormalSeries d) {e : Fin d →₀ ℕ} (he : (e.degree : ℤ) < totalDeg n) :
    coeff e ((wordOp B b ∘ₗ D.toLinearMap ∘ₗ wordOp B a) f) = 0 := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Derivation.coeFn_coe]
  exact coeff_wordOp_eq_zero_of_lt_add B hB.raisesDeg b (k := (totalDeg n).toNat)
    (fun m hm ↦ hD.coeff_eq_zero_of_lt_add (k := 0) (fun _ hu ↦ absurd hu (Nat.not_lt_zero _))
      (by omega)) (by omega)

private lemma coeff_comp_raisesDeg_eq_zero_of_lt {B : (Fin d → ℤ) → FormalVF d}
    (hB : IsHomogFamily B) {D : FormalVF d} (hD : RaisesDeg D) (a b : List (Fin d → ℤ))
    (f : FormalSeries d) {e : Fin d →₀ ℕ} (he : e.degree < a.length + 1 + b.length) :
    coeff e ((wordOp B b ∘ₗ D.toLinearMap ∘ₗ wordOp B a) f) = 0 := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Derivation.coeFn_coe]
  have h1 : ∀ m : Fin d →₀ ℕ, m.degree < a.length → coeff m (wordOp B a f) = 0 :=
    fun m hm ↦ coeff_wordOp_eq_zero_of_degree_lt B hB.raisesDeg a f hm
  have h2 : ∀ m : Fin d →₀ ℕ, m.degree < a.length + 1 → coeff m (D (wordOp B a f)) = 0 :=
    fun m hm ↦ raisesDeg_iff.mp hD a.length _ h1 m hm
  exact coeff_wordOp_eq_zero_of_lt_add B hB.raisesDeg b h2 (by omega)

private lemma conf?_eq {α : Type*} [Add α] (w : List α) (i : ℕ) :
    Mould.conf? w i = if h : i + 1 < w.length then
      some (w.take i ++ (w[i] + w[i + 1]) :: w.drop (i + 2)) else none := rfl

private lemma conb?_eq {α : Type*} [Add α] (w : List α) (i : ℕ) :
    Mould.conb? w i = if h : 0 < i ∧ i < w.length then
      some (w.take (i - 1) ++ (w[i - 1] + w[i]) :: w.drop (i + 1)) else none := rfl

private lemma varAt_eq {α : Type*} [Add α] [DecidableEq α] (ω : α → ℂ) (c : α) (M : Mould α)
    (w : List α) (i : Fin w.length) :
    Mould.varAt ω c M w i = if w[i] = c then
      ω c * M w + Mould.evalOpt M (Mould.conf? w i.val) - Mould.evalOpt M (Mould.conb? w i.val)
    else 0 := rfl

private lemma conf?_append_cons {α : Type*} [Add α] (a : List α) (c : α) (b : List α) :
    Mould.conf? (a ++ c :: b) a.length =
      match b with | [] => none | m :: b' => some (a ++ (c + m) :: b') := by
  cases b with
  | nil => exact Mould.conf?_eq_none (by simp)
  | cons m b' =>
    rw [conf?_eq, dite_eq_left (by simp)]; congr 1
    have h0 : (a ++ c :: m :: b')[a.length]'(by simp) = c := by simp
    have h1 : (a ++ c :: m :: b')[a.length + 1]'(by simp) = m := by
      rw [List.getElem_append_right (by omega)]
      simp [show a.length + 1 - a.length = 1 by omega]
    have hdrop : (a ++ c :: m :: b').drop (a.length + 2) = b' := by
      rw [List.drop_append]
      simp [List.drop_eq_nil_of_le (by omega : a.length ≤ a.length + 2),
        show a.length + 2 - a.length = 2 by omega]
    rw [List.take_left, h0, h1, hdrop]

private lemma conb?_append_cons_concat {α : Type*} [Add α] (a' : List α) (m c : α) (b : List α) :
    Mould.conb? ((a' ++ [m]) ++ c :: b) (a' ++ [m]).length = some (a' ++ (m + c) :: b) := by
  rw [conb?_eq, dite_eq_left (by simp)]; congr 1
  have htake : ((a' ++ [m]) ++ c :: b).take ((a' ++ [m]).length - 1) = a' := by
    simp [List.append_assoc]
  have hdrop : ((a' ++ [m]) ++ c :: b).drop ((a' ++ [m]).length + 1) = b := by
    rw [List.drop_append]; simp
  have h0 : ((a' ++ [m]) ++ c :: b)[(a' ++ [m]).length - 1]'(by simp) = m := by
    simp [List.append_assoc]
  have h1 : ((a' ++ [m]) ++ c :: b)[(a' ++ [m]).length]'(by simp) = c := by
    rw [List.getElem_append_right (le_refl _)]; simp
  rw [htake, h0, h1, hdrop]

/-- **Theorem 1 (general insertion form)**: `varVF` expands as a finite sum over word splits
`(a, b)` of `Var_{c, |a|}(M)^{a c b} · (B_b ∘ B_c ∘ B_a)`. -/
theorem coeff_varVF_eq_sum_splits (X : PreparedVF d) (c : Fin d → ℤ) (hc : IsPreparedIndex c)
    (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc) (M : Mould (Fin d → ℤ))
    (f : FormalSeries d) (e : Fin d →₀ ℕ) :
    coeff e (varVF X c hc Bc hBc M f) =
      ∑ ab ∈ wordsUpTo (preparedIndexFinset d e.degree) e.degree ×ˢ
          wordsUpTo (preparedIndexFinset d e.degree) e.degree,
        Mould.varAt (weight X.eig) c M (ab.1 ++ c :: ab.2) ⟨ab.1.length, by simp⟩ *
          coeff e ((wordOp X.term ab.2 ∘ₗ Bc.toLinearMap ∘ₗ wordOp X.term ab.1) f) := by
  let S := preparedIndexFinset d e.degree
  let K := e.degree
  have hB := X.isHomogFamily_term
  have hBc_rd := hBc.raisesDeg_of_prepared hc
  have hF_rd := (isHomogFamily_firstOrderTerm X hc hBc).raisesDeg
  have hLHS : coeff e (varVF X c hc Bc hBc M f) =
      ∑ a ∈ wordsUpTo S K, ∑ n ∈ S, ∑ b ∈ wordsUpTo S K,
        M (a ++ n :: b) * coeff e ((wordOp X.term b ∘ₗ
          (firstOrderTerm X c Bc n).toLinearMap ∘ₗ wordOp X.term a) f) := by
    rw [coeff_varVF]
    have h1 : (∑ w ∈ wordsUpTo S K, M w * ∑ j : Fin w.length,
          coeff e (wordOpReplace X.term (firstOrderTerm X c Bc) w j f)) =
        ∑ w ∈ wordsUpTo S K, ∑ j : Fin w.length,
          M (w.take j.val ++ w[j] :: w.drop (j.val + 1)) *
            coeff e ((wordOp X.term (w.drop (j.val + 1)) ∘ₗ
              (firstOrderTerm X c Bc w[j]).toLinearMap ∘ₗ wordOp X.term (w.take j.val)) f) :=
      Finset.sum_congr rfl fun w _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [list_take_append_cons_drop j, wordOpReplace_def]
    rw [h1, sum_wordsUpTo_sigma_fin S K fun a n b ↦ M (a ++ n :: b) *
      coeff e ((wordOp X.term b ∘ₗ (firstOrderTerm X c Bc n).toLinearMap ∘ₗ wordOp X.term a) f)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs with hlen
    · rfl
    · rw [coeff_comp_raisesDeg_eq_zero_of_lt hB (hF_rd n) a b f (by dsimp [K] at hlen; omega),
        mul_zero]
  have hRHS_split :
      (∑ ab ∈ wordsUpTo S K ×ˢ wordsUpTo S K,
          Mould.varAt (weight X.eig) c M (ab.1 ++ c :: ab.2) ⟨ab.1.length, by simp⟩ *
            coeff e ((wordOp X.term ab.2 ∘ₗ Bc.toLinearMap ∘ₗ wordOp X.term ab.1) f)) =
        (∑ a ∈ wordsUpTo S K, ∑ b ∈ wordsUpTo S K, weight X.eig c * M (a ++ c :: b) *
            coeff e ((wordOp X.term b ∘ₗ Bc.toLinearMap ∘ₗ wordOp X.term a) f)) +
        ((∑ a ∈ wordsUpTo S K, ∑ b ∈ wordsUpTo S K,
          Mould.evalOpt M (Mould.conf? (a ++ c :: b) a.length) *
            coeff e ((wordOp X.term b ∘ₗ Bc.toLinearMap ∘ₗ wordOp X.term a) f)) -
        (∑ a ∈ wordsUpTo S K, ∑ b ∈ wordsUpTo S K,
          Mould.evalOpt M (Mould.conb? (a ++ c :: b) a.length) *
            coeff e ((wordOp X.term b ∘ₗ Bc.toLinearMap ∘ₗ wordOp X.term a) f))) := by
    rw [Finset.sum_product, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hget : (a ++ c :: b)[a.length]'(by simp) = c := by simp
    rw [varAt_eq]; change (if (a ++ c :: b)[a.length]'(by simp) = c then _ else _) * _ = _
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hget h]; ring
  have hconf_sum :
      (∑ a ∈ wordsUpTo S K, ∑ b ∈ wordsUpTo S K,
          Mould.evalOpt M (Mould.conf? (a ++ c :: b) a.length) *
            coeff e ((wordOp X.term b ∘ₗ Bc.toLinearMap ∘ₗ wordOp X.term a) f)) =
        ∑ a ∈ wordsUpTo S K, ∑ m ∈ S, ∑ b' ∈ wordsUpTo S K, M (a ++ (m + c) :: b') *
            coeff e ((wordOp X.term b' ∘ₗ (X.term m).toLinearMap ∘ₗ Bc.toLinearMap ∘ₗ
              wordOp X.term a) f) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [sum_wordsUpTo_cons S K _ (by rw [conf?_append_cons, Mould.evalOpt_none, zero_mul])]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    split_ifs with hlen
    · rw [conf?_append_cons, Mould.evalOpt_some, add_comm c m]
      simp [wordOp_cons, LinearMap.comp_assoc]
    · have h0 := coeff_comp_raisesDeg_eq_zero_of_lt hB hBc_rd a (m :: b') f (e := e)
        (by simp only [List.length_cons]; dsimp [K] at hlen; omega)
      simp only [wordOp_cons, LinearMap.comp_assoc] at h0; rw [h0, mul_zero]
  have hconb_sum :
      (∑ a ∈ wordsUpTo S K, ∑ b ∈ wordsUpTo S K,
          Mould.evalOpt M (Mould.conb? (a ++ c :: b) a.length) *
            coeff e ((wordOp X.term b ∘ₗ Bc.toLinearMap ∘ₗ wordOp X.term a) f)) =
        ∑ a' ∈ wordsUpTo S K, ∑ m ∈ S, ∑ b ∈ wordsUpTo S K, M (a' ++ (m + c) :: b) *
            coeff e ((wordOp X.term b ∘ₗ Bc.toLinearMap ∘ₗ (X.term m).toLinearMap ∘ₗ
              wordOp X.term a') f) := by
    rw [Finset.sum_comm]
    have hcomm : ∀ G : List (Fin d → ℤ) → (Fin d → ℤ) → List (Fin d → ℤ) → ℂ,
        (∑ a' ∈ wordsUpTo S K, ∑ m ∈ S, ∑ b ∈ wordsUpTo S K, G a' m b) =
          ∑ b ∈ wordsUpTo S K, ∑ a' ∈ wordsUpTo S K, ∑ m ∈ S, G a' m b := fun G ↦
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rw [hcomm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [sum_wordsUpTo_concat S K _ (by simp [Mould.conb?_zero])]
    refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with hlen
    · rw [conb?_append_cons_concat, Mould.evalOpt_some, wordOp_append, wordOp_singleton]
    · have h0 := coeff_comp_raisesDeg_eq_zero_of_lt hB hBc_rd (a' ++ [m]) b f (e := e)
        (by simp only [List.length_append, List.length_singleton]; dsimp [K] at hlen; omega)
      simp only [wordOp_append, wordOp_singleton] at h0; rw [h0, mul_zero]
  have hbracket :
      (∑ a ∈ wordsUpTo S K, ∑ m ∈ S, ∑ b ∈ wordsUpTo S K, M (a ++ (m + c) :: b) *
            coeff e ((wordOp X.term b ∘ₗ (X.term m).toLinearMap ∘ₗ Bc.toLinearMap ∘ₗ
              wordOp X.term a) f)) -
      (∑ a ∈ wordsUpTo S K, ∑ m ∈ S, ∑ b ∈ wordsUpTo S K, M (a ++ (m + c) :: b) *
            coeff e ((wordOp X.term b ∘ₗ Bc.toLinearMap ∘ₗ (X.term m).toLinearMap ∘ₗ
              wordOp X.term a) f)) =
      ∑ a ∈ wordsUpTo S K, ∑ n ∈ S, ∑ b ∈ wordsUpTo S K, M (a ++ n :: b) *
          coeff e ((wordOp X.term b ∘ₗ (⁅X.term (n - c), Bc⁆ : FormalVF d).toLinearMap ∘ₗ
            wordOp X.term a) f) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    have hcomb : ∀ m ∈ S,
        (∑ b ∈ wordsUpTo S K, M (a ++ (m + c) :: b) * coeff e ((wordOp X.term b ∘ₗ
            (X.term m).toLinearMap ∘ₗ Bc.toLinearMap ∘ₗ wordOp X.term a) f)) -
        (∑ b ∈ wordsUpTo S K, M (a ++ (m + c) :: b) * coeff e ((wordOp X.term b ∘ₗ
            Bc.toLinearMap ∘ₗ (X.term m).toLinearMap ∘ₗ wordOp X.term a) f)) =
        ∑ b ∈ wordsUpTo S K, M (a ++ (m + c) :: b) * coeff e ((wordOp X.term b ∘ₗ
          (⁅X.term m, Bc⁆ : FormalVF d).toLinearMap ∘ₗ wordOp X.term a) f) := fun m _ ↦ by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← mul_sub, ← map_sub]; congr 2
      simp only [LinearMap.comp_apply, Derivation.coeFn_coe, Derivation.commutator_apply, map_sub]
    rw [Finset.sum_congr rfl hcomb]
    have hm_sub :
        (∑ m ∈ S, ∑ b ∈ wordsUpTo S K, M (a ++ (m + c) :: b) * coeff e ((wordOp X.term b ∘ₗ
            (⁅X.term m, Bc⁆ : FormalVF d).toLinearMap ∘ₗ wordOp X.term a) f)) =
        ∑ m ∈ S.filter (fun m ↦ m + c ∈ S), ∑ b ∈ wordsUpTo S K, M (a ++ (m + c) :: b) *
          coeff e ((wordOp X.term b ∘ₗ (⁅X.term m, Bc⁆ : FormalVF d).toLinearMap ∘ₗ
            wordOp X.term a) f) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot ↦ ?_).symm
      have hmc : m + c ∉ S := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hm, h⟩)
      rw [mem_preparedIndexFinset] at hm hmc
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hprep : IsPreparedIndex (m + c)
      · have hlt : (e.degree : ℤ) < totalDeg (m + c) := by
          by_contra hle; exact hmc ⟨hprep, by omega⟩
        rw [coeff_comp_homog_eq_zero_of_lt hB ((X.term_homog m).lie_homog hBc) a b f hlt, mul_zero]
      · have hzero : ⁅X.term m, Bc⁆ = 0 := by
          by_contra hne
          have hdeg : 1 ≤ totalDeg (m + c) := by
            rw [totalDeg_add]
            have := (isPreparedIndex_iff.mp hm.1).2; have := (isPreparedIndex_iff.mp hc).2; omega
          exact hprep (((X.term_homog m).lie_homog hBc).isPreparedIndex_of_ne_zero hdeg hne)
        simp [hzero]
    have hn_sub :
        (∑ n ∈ S, ∑ b ∈ wordsUpTo S K, M (a ++ n :: b) * coeff e ((wordOp X.term b ∘ₗ
            (⁅X.term (n - c), Bc⁆ : FormalVF d).toLinearMap ∘ₗ wordOp X.term a) f)) =
        ∑ n ∈ S.filter (fun n ↦ n - c ∈ S), ∑ b ∈ wordsUpTo S K, M (a ++ n :: b) *
          coeff e ((wordOp X.term b ∘ₗ (⁅X.term (n - c), Bc⁆ : FormalVF d).toLinearMap ∘ₗ
            wordOp X.term a) f) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot ↦ ?_).symm
      have hnc : n - c ∉ S := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hn, h⟩)
      rw [mem_preparedIndexFinset] at hn hnc
      have hzero : X.term (n - c) = 0 := by
        by_cases hA : n - c ∈ X.alphabet
        · exfalso; apply hnc
          refine ⟨X.alphabet_prepared (n - c) hA, ?_⟩
          rw [totalDeg_sub]; have := (isPreparedIndex_iff.mp hc).2; omega
        · exact X.term_outside (n - c) hA
      rw [hzero, zero_lie_vf]; simp
    rw [hm_sub, hn_sub]
    refine Finset.sum_nbij' (fun m ↦ m + c) (fun n ↦ n - c)
      (fun m hm ↦ by simp only [Finset.mem_filter] at hm ⊢; exact ⟨hm.2, by simpa using hm.1⟩)
      (fun n hn ↦ by simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.2, by simpa using hn.1⟩)
      (fun m _ ↦ add_sub_cancel_right m c) (fun n _ ↦ sub_add_cancel n c) (fun m _ ↦ by simp)
  have hlin :
      (∑ a ∈ wordsUpTo S K, ∑ b ∈ wordsUpTo S K, weight X.eig c * M (a ++ c :: b) *
          coeff e ((wordOp X.term b ∘ₗ Bc.toLinearMap ∘ₗ wordOp X.term a) f)) =
      ∑ a ∈ wordsUpTo S K, ∑ n ∈ S, ∑ b ∈ wordsUpTo S K, M (a ++ n :: b) *
          coeff e ((wordOp X.term b ∘ₗ
            (if n = c then weight X.eig c • Bc else 0).toLinearMap ∘ₗ wordOp X.term a) f) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hcS : c ∈ S
    · rw [Finset.sum_eq_single c (fun n _ hnc ↦ by simp [hnc]) (fun h ↦ absurd hcS h)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [↓reduceIte, LinearMap.comp_apply, Derivation.coeFn_coe, smul_apply,
        LinearMap.map_smul, smul_eq_mul]; ring
    · have hlt : (e.degree : ℤ) < totalDeg c := by
        by_contra hle; exact hcS (mem_preparedIndexFinset.mpr ⟨hc, by omega⟩)
      rw [Finset.sum_eq_zero fun b _ ↦ by
          rw [coeff_comp_homog_eq_zero_of_lt hB hBc a b f hlt, mul_zero],
        Finset.sum_eq_zero fun n hn ↦ by simp [show n ≠ c from fun h ↦ hcS (h ▸ hn)]]
  rw [hLHS, hRHS_split, hconf_sum, hconb_sum, hbracket, hlin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [firstOrderTerm_def, ← mul_add, ← map_add]; congr 2
  simp only [LinearMap.comp_apply, Derivation.coeFn_coe, add_apply, map_add]

private lemma varAt_congr {α : Type*} [Add α] [DecidableEq α] (ω : α → ℂ) (c : α) (M : Mould α)
    {w₁ w₂ : List α} (hw : w₁ = w₂) {i₁ : Fin w₁.length} {i₂ : Fin w₂.length}
    (hi : i₁.val = i₂.val) : Mould.varAt ω c M w₁ i₁ = Mould.varAt ω c M w₂ i₂ := by
  subst hw; congr 1; exact Fin.ext hi

private lemma varAt_congr_decomp {α : Type*} [Add α] [DecidableEq α] (ω : α → ℂ) (c : α)
    (M : Mould α) (w : List α) (i : Fin w.length) :
    Mould.varAt ω c M w i =
      Mould.varAt ω c M (w.take i.val ++ w[i] :: w.drop (i.val + 1))
        ⟨(w.take i.val).length, by simp⟩ :=
  varAt_congr ω c M (list_take_append_cons_drop i).symm
    (List.length_take_of_le (Nat.le_of_lt i.isLt)).symm

/-- **Theorem 1 (alphabet membership case `c ∈ A(X)`)**: when `c ∈ X.alphabet` and
`B_c = X.term c`, the vector-field variance equals `Act^{Var_c(M)}(X)`. -/
theorem varVF_eq_act_varMould (X : PreparedVF d) {c : Fin d → ℤ} (hcA : c ∈ X.alphabet)
    (M : Mould (Fin d → ℤ)) :
    varVF X c (X.alphabet_prepared c hcA) (X.term c) (X.term_homog c) M =
      act X.term (Mould.varMould (weight X.eig) c M) := by
  ext f e
  let S := preparedIndexFinset d e.degree; let K := e.degree
  have hc := X.alphabet_prepared c hcA; have hB := X.isHomogFamily_term
  rw [coeff_varVF_eq_sum_splits, coeff_act]
  have h1 :
      (∑ w ∈ wordsUpTo S K, Mould.varMould (weight X.eig) c M w * coeff e (wordOp X.term w f)) =
      ∑ w ∈ wordsUpTo S K, ∑ i : Fin w.length,
        Mould.varAt (weight X.eig) c M (w.take i.val ++ w[i] :: w.drop (i.val + 1))
          ⟨(w.take i.val).length, by simp⟩ *
          coeff e (wordOp X.term (w.take i.val ++ w[i] :: w.drop (i.val + 1)) f) :=
    Finset.sum_congr rfl fun w _ ↦ by
      rw [Mould.varMould_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← varAt_congr_decomp, list_take_append_cons_drop i]
  rw [h1, sum_wordsUpTo_sigma_fin S K fun a n b ↦
    Mould.varAt (weight X.eig) c M (a ++ n :: b) ⟨a.length, by simp⟩ *
      coeff e (wordOp X.term (a ++ n :: b) f), Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hcS : c ∈ S
  · rw [Finset.sum_eq_single c (fun n _ hnc ↦ Finset.sum_eq_zero fun b _ ↦ by
        split_ifs
        · simp [varAt_eq, hnc]
        · rfl) (fun h ↦ absurd hcS h)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; split_ifs with hlen
    · simp [wordOp_append, wordOp_cons, LinearMap.comp_assoc]
    · rw [coeff_comp_raisesDeg_eq_zero_of_lt hB (hB.raisesDeg c) a b f
        (by dsimp [K] at hlen; omega), mul_zero]
  · have hlt : (e.degree : ℤ) < totalDeg c := by
      by_contra hle; exact hcS (mem_preparedIndexFinset.mpr ⟨hc, by omega⟩)
    rw [Finset.sum_eq_zero fun b _ ↦ by
        rw [coeff_comp_homog_eq_zero_of_lt hB (X.term_homog c) a b f hlt, mul_zero],
      Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun b _ ↦ by
        have hnc : n ≠ c := fun h ↦ hcS (h ▸ hn)
        split_ifs
        · simp [varAt_eq, hnc]
        · rfl]

/-- Mould variance restricted to words in which the letter `c` appears with multiplicity `1`. -/
def Mould.varMouldOnce {α : Type*} [Add α] [DecidableEq α]
    (ω : α → ℂ) (c : α) (M : Mould α) : Mould α :=
  ⟨fun w ↦ if w.count c = 1 then Mould.varMould ω c M w else 0⟩

/-- Evaluation formula for `Mould.varMouldOnce`. -/
@[simp] theorem Mould.varMouldOnce_apply {α : Type*} [Add α] [DecidableEq α]
    (ω : α → ℂ) (c : α) (M : Mould α) (w : List α) :
    Mould.varMouldOnce ω c M w = if w.count c = 1 then Mould.varMould ω c M w else 0 := by rfl

private lemma wordOp_update_eq_of_notMem {α : Type*} [DecidableEq α]
    (B : α → FormalVF d) (c : α) (Bc : FormalVF d) {w : List α} (hw : c ∉ w) :
    wordOp (Function.update B c Bc) w = wordOp B w := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [wordOp_cons, wordOp_cons, Function.update_of_ne (fun h ↦ hw (by simp [h])),
      ih (fun h ↦ hw (List.mem_cons_of_mem a h))]

/-- **Theorem 1 (external letter case `c ∉ A(X)`)**: when `c ∉ X.alphabet`, `varVF` equals the
action of `varMouldOnce (weight X.eig) c M` on the extended family `Function.update X.term c Bc`.
-/
theorem varVF_eq_act_varMouldOnce (X : PreparedVF d) {c : Fin d → ℤ} (hc : IsPreparedIndex c)
    (hcA : c ∉ X.alphabet) (Bc : FormalVF d) (hBc : IsHomogDeriv c Bc)
    (M : Mould (Fin d → ℤ)) :
    varVF X c hc Bc hBc M =
      act (Function.update X.term c Bc) (Mould.varMouldOnce (weight X.eig) c M) := by
  ext f e
  let S := preparedIndexFinset d e.degree; let K := e.degree
  let B' := Function.update X.term c Bc
  have hB := X.isHomogFamily_term; have hBc_rd := hBc.raisesDeg_of_prepared hc
  rw [coeff_varVF_eq_sum_splits, coeff_act]
  have h1 :
      (∑ w ∈ wordsUpTo S K, Mould.varMouldOnce (weight X.eig) c M w * coeff e (wordOp B' w f)) =
      ∑ w ∈ wordsUpTo S K, ∑ i : Fin w.length,
        if (w.take i.val ++ w[i] :: w.drop (i.val + 1)).count c = 1 then
          Mould.varAt (weight X.eig) c M (w.take i.val ++ w[i] :: w.drop (i.val + 1))
            ⟨(w.take i.val).length, by simp⟩ *
            coeff e (wordOp B' (w.take i.val ++ w[i] :: w.drop (i.val + 1)) f)
        else 0 :=
    Finset.sum_congr rfl fun w _ ↦ by
      rw [Mould.varMouldOnce_apply]; split_ifs with hcnt
      · rw [Mould.varMould_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← varAt_congr_decomp, list_take_append_cons_drop i,
          ite_eq_left_iff.mpr fun h ↦ absurd hcnt h]
      · rw [zero_mul]
        refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
        split_ifs with h1
        · exfalso; rw [list_take_append_cons_drop i] at h1; exact hcnt h1
        · rfl
  rw [h1, sum_wordsUpTo_sigma_fin S K fun a n b ↦
    if (a ++ n :: b).count c = 1 then
      Mould.varAt (weight X.eig) c M (a ++ n :: b) ⟨a.length, by simp⟩ *
        coeff e (wordOp B' (a ++ n :: b) f)
    else 0, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hcS : c ∈ S
  · rw [Finset.sum_eq_single c (fun n _ hnc ↦ Finset.sum_eq_zero fun b _ ↦ by
        split_ifs
        · simp [varAt_eq, hnc]
        · rfl
        · rfl) (fun h ↦ absurd hcS h)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hcnt_iff : (a ++ c :: b).count c = 1 ↔ c ∉ a ∧ c ∉ b := by
      simp only [List.count_append, List.count_cons_self]
      constructor
      · intro h; exact ⟨List.count_eq_zero.mp (by omega), List.count_eq_zero.mp (by omega)⟩
      · rintro ⟨ha, hb⟩; rw [List.count_eq_zero.mpr ha, List.count_eq_zero.mpr hb]
    split_ifs with hlen hcnt
    · rcases hcnt_iff.mp hcnt with ⟨ha, hb⟩
      simp only [B', wordOp_append, wordOp_cons, wordOp_update_eq_of_notMem X.term c Bc ha,
        wordOp_update_eq_of_notMem X.term c Bc hb, Function.update_self, LinearMap.comp_assoc]
    · have hnot : c ∈ a ∨ c ∈ b := by tauto
      rcases hnot with ha | hb
      · simp [wordOp_eq_zero_of_mem_eq_zero X.term ⟨c, ha, X.term_outside c hcA⟩]
      · simp [wordOp_eq_zero_of_mem_eq_zero X.term ⟨c, hb, X.term_outside c hcA⟩]
    · rw [coeff_comp_raisesDeg_eq_zero_of_lt hB hBc_rd a b f (by dsimp [K] at hlen; omega),
        mul_zero]
  · have hlt : (e.degree : ℤ) < totalDeg c := by
      by_contra hle; exact hcS (mem_preparedIndexFinset.mpr ⟨hc, by omega⟩)
    rw [Finset.sum_eq_zero fun b _ ↦ by
        rw [coeff_comp_homog_eq_zero_of_lt hB hBc a b f hlt, mul_zero],
      Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun b _ ↦ by
        have hnc : n ≠ c := fun h ↦ hcS (h ▸ hn)
        split_ifs
        · simp [varAt_eq, hnc]
        · rfl
        · rfl]

end TheoremOne

/-! ### 5. Vector-field counterexample when `c ∉ A(X)` -/

section Counterexample

private lemma pderiv_monomial_one {d : ℕ} (j : Fin d) (m : Fin d →₀ ℕ) :
    pderiv j (monomial m (1 : ℂ)) =
      if m j = 0 then 0 else (m j : ℂ) • monomial (m - Finsupp.single j 1) 1 := by
  ext e; rw [coeff_pderiv, coeff_monomial]
  by_cases h0 : m j = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, coeff_zero]; split_ifs with he
    · exfalso; have hj := congrArg (fun f : Fin d →₀ ℕ ↦ f j) he; simp [h0] at hj
    · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, coeff_smul, coeff_monomial]
    by_cases he : e + Finsupp.single j 1 = m
    · have hsub : e = m - Finsupp.single j 1 := by
        ext k; have hk := congrArg (fun f : Fin d →₀ ℕ ↦ f k) he
        by_cases hkj : k = j
        · subst hkj; simp at hk ⊢; omega
        · simp [Finsupp.single_eq_of_ne hkj] at hk ⊢; omega
      have hmj : (e j : ℂ) + 1 = (m j : ℂ) := by
        have hj : e j + 1 = m j := by
          have h := congrArg (fun f : Fin d →₀ ℕ ↦ f j) he
          simpa using h
        exact_mod_cast hj
      rw [ite_eq_left_iff.mpr fun h ↦ absurd he h, ite_eq_left_iff.mpr fun h ↦ absurd hsub h]
      simp [hmj]
    · have hne : e ≠ m - Finsupp.single j 1 := fun hsub ↦ he <| by
        ext k; have hk := congrArg (fun f : Fin d →₀ ℕ ↦ f k) hsub
        by_cases hkj : k = j
        · subst hkj; simp at hk ⊢; omega
        · simp [Finsupp.single_eq_of_ne hkj] at hk ⊢; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h he, ite_eq_right_iff.mpr fun h ↦ absurd h hne]; simp

private lemma deriv_x0x1_monomial (j : Fin 2) (m : Fin 2 →₀ ℕ) :
    MvPowerSeries.mkDerivation ℂ (Fin 2)
        (fun i ↦ if i = j then (MvPowerSeries.X 0 * MvPowerSeries.X 1 : FormalSeries 2) else 0)
        (monomial m (1 : ℂ)) =
      (m j : ℂ) • monomial (m + Finsupp.single (1 - j) 1) 1 := by
  have hX01 : (MvPowerSeries.X (0 : Fin 2) : FormalSeries 2) * MvPowerSeries.X 1 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X_def, X_def, monomial_mul_monomial, mul_one]
  rw [mkDerivation_apply, Fin.sum_univ_two]
  fin_cases j
  · simp only [Fin.zero_eta, ↓reduceIte, one_ne_zero, smul_zero, add_zero,
      pderiv_monomial_one, sub_zero]
    split_ifs with h0
    · simp [h0]
    · rw [smul_eq_mul, hX01, smul_mul_assoc, monomial_mul_monomial, one_mul]
      have hm : m - Finsupp.single 0 1 + (Finsupp.single 0 1 + Finsupp.single 1 1) =
          m + Finsupp.single 1 1 := by ext k; fin_cases k <;> simp; omega
      rw [hm]
  · simp only [Fin.mk_one, zero_ne_one, ↓reduceIte, smul_zero, zero_add,
      pderiv_monomial_one, sub_self]
    split_ifs with h0
    · simp [h0]
    · rw [smul_eq_mul, hX01, smul_mul_assoc, monomial_mul_monomial, one_mul]
      have hm : m - Finsupp.single 1 1 + (Finsupp.single 0 1 + Finsupp.single 1 1) =
          m + Finsupp.single 0 1 := by ext k; fin_cases k <;> simp; omega
      rw [hm]

private lemma isAlternal_counterexample_mould {α : Type*} (ω : α → ℂ) :
    let F : (r : ℕ) → (Fin r → ℂ) → ℂ := fun r x ↦
      if h2 : r = 2 then x ⟨0, by omega⟩ - x ⟨1, by omega⟩
      else if h3 : r = 3 then x ⟨0, by omega⟩ - 2 * x ⟨1, by omega⟩ + x ⟨2, by omega⟩
      else 0
    (Mould.evalUniversal F ω).IsAlternal := by
  intro F; rw [Mould.isAlternal_iff]
  refine ⟨by simp [F], fun u v hu hv ↦ ?_⟩
  have hge4 : ∀ (u' v' : List α), 4 ≤ u'.length + v'.length →
      List.shufSum (Mould.evalUniversal F ω) u' v' = 0 := fun u' v' h4 ↦ by
    rw [List.shufSum_def]; refine List.sum_eq_zero fun z hz ↦ ?_
    rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
    have hlen := List.length_mem_shuffleWords hw
    simp [F, show w.length ≠ 2 by omega, show w.length ≠ 3 by omega]
  match u, v with
  | [], _ => exact absurd rfl hu
  | _, [] => exact absurd rfl hv
  | [_], [_] => simp [F, List.shufSum_def, List.shuffleWords_cons_cons]
  | [_], [_, _] => simp [F, List.shufSum_def, List.shuffleWords_cons_cons]; ring
  | [_, _], [_] => simp [F, List.shufSum_def, List.shuffleWords_cons_cons]; ring
  | [_], _ :: _ :: _ :: _ => exact hge4 _ _ (by simp; omega)
  | [_, _], _ :: _ :: _ => exact hge4 _ _ (by simp; omega)
  | _ :: _ :: _ :: _, _ :: _ => exact hge4 _ _ (by simp; omega)

/-- Concrete 2D vector-field counterexample showing that when `c ∉ A(X)`, `varVF` can strictly
differ from `act (Function.update X.term c Bc) (Mould.varMould (weight X.eig) c M)` even for a
universal alternal mould `M`. -/
theorem exists_counterexample_varVF_notMem_alphabet :
    ∃ (X : PreparedVF 2) (c : Fin 2 → ℤ) (hc : IsPreparedIndex c)
      (Bc : FormalVF 2) (hBc : IsHomogDeriv c Bc) (M : Mould (Fin 2 → ℤ)),
      c ∉ X.alphabet ∧ Mould.IsUniversal (weight X.eig) M ∧ M.IsAlternal ∧
      varVF X c hc Bc hBc M ≠
        act (Function.update X.term c Bc) (Mould.varMould (weight X.eig) c M) := by
  let a : Fin 2 → ℤ := ![0, 1]; let c : Fin 2 → ℤ := ![1, 0]
  have hca : c ≠ a := fun h ↦ by have h0 := congrFun h 0; simp [c, a] at h0
  have ha_prep : IsPreparedIndex a := isPreparedIndex_iff.mpr
    ⟨⟨0, by simp [a], fun j _ ↦ by fin_cases j <;> simp [a]⟩,
      by simp [totalDeg_def, Fin.sum_univ_two, a]⟩
  have hc_prep : IsPreparedIndex c := isPreparedIndex_iff.mpr
    ⟨⟨0, by simp [c], fun j _ ↦ by fin_cases j <;> simp [c]⟩,
      by simp [totalDeg_def, Fin.sum_univ_two, c]⟩
  let Ba : FormalVF 2 := MvPowerSeries.mkDerivation ℂ (Fin 2)
    fun i ↦ if i = 0 then (MvPowerSeries.X 0 * MvPowerSeries.X 1 : FormalSeries 2) else 0
  let Bc : FormalVF 2 := MvPowerSeries.mkDerivation ℂ (Fin 2)
    fun i ↦ if i = 1 then (MvPowerSeries.X 0 * MvPowerSeries.X 1 : FormalSeries 2) else 0
  have hX01 : (MvPowerSeries.X (0 : Fin 2) : FormalSeries 2) * MvPowerSeries.X 1 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X_def, X_def, monomial_mul_monomial, mul_one]
  have hBa_hom : IsHomogDeriv a Ba := by
    rw [isHomogDeriv_iff]; intro j e he; dsimp only [Ba]; rw [mkDerivation_X]
    fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte, hX01, coeff_monomial]; split_ifs with h
      · exfalso; apply he; subst h; ext k; fin_cases k <;> simp [a]
      · rfl
    · simp
  have hBc_hom : IsHomogDeriv c Bc := by
    rw [isHomogDeriv_iff]; intro j e he; dsimp only [Bc]; rw [mkDerivation_X]
    fin_cases j
    · simp
    · simp only [Fin.mk_one, ↓reduceIte, hX01, coeff_monomial]; split_ifs with h
      · exfalso; apply he; subst h; ext k; fin_cases k <;> simp [c]
      · rfl
  let X : PreparedVF 2 :=
    { eig := ![1, 0], alphabet := {a}
      alphabet_prepared := fun n hn ↦ (Set.mem_singleton_iff.mp hn) ▸ ha_prep
      term := fun n ↦ if n = a then Ba else 0
      term_homog := fun n ↦ by
        split_ifs with h
        · subst h; exact hBa_hom
        · exact isHomogDeriv_zero n
      term_outside := fun n hn ↦ by simp [Set.mem_singleton_iff] at hn; simp [hn] }
  let F : (r : ℕ) → (Fin r → ℂ) → ℂ := fun r x ↦
    if h2 : r = 2 then x ⟨0, by omega⟩ - x ⟨1, by omega⟩
    else if h3 : r = 3 then x ⟨0, by omega⟩ - 2 * x ⟨1, by omega⟩ + x ⟨2, by omega⟩
    else 0
  let M : Mould (Fin 2 → ℤ) := Mould.evalUniversal F (weight X.eig)
  have hcA : c ∉ X.alphabet := by simp [X, hca]
  refine ⟨X, c, hc_prep, Bc, hBc_hom, M, hcA, Mould.isUniversal_evalUniversal F _,
    isAlternal_counterexample_mould _, ?_⟩
  rw [varVF_eq_act_varMouldOnce X hc_prep hcA Bc hBc_hom M]
  intro heq
  let B' := Function.update X.term c Bc
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 3 + Finsupp.single 1 1
  have hcoeff := congrArg (fun T : Module.End ℂ (FormalSeries 2) ↦
    coeff e (T (MvPowerSeries.X 0))) heq
  have hBa' : B' a = Ba := by simp [B', X, hca.symm]
  have hBc' : B' c = Bc := Function.update_self c Bc X.term
  have hB'_eq : ∀ w : List (Fin 2 → ℤ), ∀ m : Fin 2 →₀ ℕ, (∀ x ∈ w, x = a ∨ x = c) →
      ∃ r : ℂ, wordOp B' w (monomial m 1) =
        r • monomial (m + w.count c • Finsupp.single 0 1 + w.count a • Finsupp.single 1 1) 1 := by
    intro w; induction w with
    | nil => intro m _; exact ⟨1, by simp⟩
    | cons x u ih =>
      intro m hxu; have hu := fun y hy ↦ hxu y (List.mem_cons_of_mem x hy)
      rcases hxu x List.mem_cons_self with rfl | rfl
      · rw [wordOp_cons, LinearMap.comp_apply, Derivation.coeFn_coe, hBa',
          show Ba (monomial m 1) = (m 0 : ℂ) • monomial (m + Finsupp.single 1 1) 1 from by
            simpa [Ba] using deriv_x0x1_monomial 0 m, LinearMap.map_smul]
        rcases ih (m + Finsupp.single 1 1) hu with ⟨r, hr⟩
        refine ⟨(m 0 : ℂ) * r, ?_⟩
        rw [hr, smul_smul, List.count_cons_of_ne hca.symm, List.count_cons_self]
        have hm : m + Finsupp.single 1 1 + u.count c • Finsupp.single 0 1 +
            u.count a • Finsupp.single 1 1 =
            m + u.count c • Finsupp.single 0 1 + (u.count a + 1) • Finsupp.single 1 1 := by
          ext k; fin_cases k <;> simp; omega
        rw [hm]
      · rw [wordOp_cons, LinearMap.comp_apply, Derivation.coeFn_coe, hBc',
          show Bc (monomial m 1) = (m 1 : ℂ) • monomial (m + Finsupp.single 0 1) 1 from by
            simpa [Bc] using deriv_x0x1_monomial 1 m, LinearMap.map_smul]
        rcases ih (m + Finsupp.single 0 1) hu with ⟨r, hr⟩
        refine ⟨(m 1 : ℂ) * r, ?_⟩
        rw [hr, smul_smul, List.count_cons_self, List.count_cons_of_ne hca]
        have hm : m + Finsupp.single 0 1 + u.count c • Finsupp.single 0 1 +
            u.count a • Finsupp.single 1 1 =
            m + (u.count c + 1) • Finsupp.single 0 1 + u.count a • Finsupp.single 1 1 := by
          ext k; fin_cases k <;> simp; omega
        rw [hm]
  have honly : ∀ w ∈ wordsUpTo (preparedIndexFinset 2 e.degree) e.degree,
      w ≠ [a, c, c] → coeff e (wordOp B' w (MvPowerSeries.X 0)) = 0 := by
    intro w _ hwne
    by_cases hmem : ∀ x ∈ w, x = a ∨ x = c
    · rcases hB'_eq w (Finsupp.single 0 1) hmem with ⟨r, hr⟩
      rw [X_def, hr, coeff_smul, coeff_monomial]; split_ifs with hm
      · have h0 : 1 + w.count c = 3 := by
          have h := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hm; simpa [e] using h.symm
        have h1 : w.count a = 1 := by
          have h := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hm; simpa [e] using h.symm
        have hlen : w.length = 3 := by
          have hsum : ∀ l : List (Fin 2 → ℤ), (∀ x ∈ l, x = a ∨ x = c) →
              l.length = l.count a + l.count c := fun l ↦ by
            induction l with
            | nil => intro _; simp
            | cons y ys ihl =>
              intro hy; rcases hy y List.mem_cons_self with rfl | rfl
              · rw [List.length_cons, List.count_cons_self, List.count_cons_of_ne hca.symm,
                  ihl fun z hz ↦ hy z (List.mem_cons_of_mem _ hz)]; omega
              · rw [List.length_cons, List.count_cons_of_ne hca, List.count_cons_self,
                  ihl fun z hz ↦ hy z (List.mem_cons_of_mem _ hz)]; omega
          rw [hsum w hmem]; omega
        match w with
        | [x1, x2, x3] =>
          rcases hmem x1 (by simp) with rfl | rfl
          · rcases hmem x2 (by simp) with rfl | rfl <;> rcases hmem x3 (by simp) with rfl | rfl
            · simp [List.count_cons_of_ne hca.symm] at h0
            · simp [List.count_cons_of_ne hca.symm] at h0
            · simp [List.count_cons_of_ne hca.symm, List.count_cons_self] at h0
            · exact absurd rfl hwne
          · have h0' : wordOp B' [c, x2, x3] (MvPowerSeries.X 0) = 0 := by
              rw [wordOp_cons, LinearMap.comp_apply, Derivation.coeFn_coe, hBc']; simp [Bc]
            have hce := congrArg (coeff e) h0'
            rw [X_def, hr, coeff_smul, coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
              at hce
            simpa using hce
        | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen
      · rw [mul_zero]
    · push Not at hmem; rcases hmem with ⟨x, hxw, hxa, hxc⟩
      simp [wordOp_eq_zero_of_mem_eq_zero B' ⟨x, hxw, by simp [B', X, hxc, hxa]⟩]
  have hacc_mem : [a, c, c] ∈ wordsUpTo (preparedIndexFinset 2 e.degree) e.degree := by
    have hedeg : e.degree = 4 := by simp [e, map_add, Finsupp.degree_single]
    rw [mem_wordsUpTo_iff]; refine ⟨by simp [hedeg], fun x hx ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_preparedIndexFinset.mpr
        ⟨ha_prep, by simp [totalDeg_def, Fin.sum_univ_two, a, hedeg]⟩
    · exact mem_preparedIndexFinset.mpr
        ⟨hc_prep, by simp [totalDeg_def, Fin.sum_univ_two, c, hedeg]⟩
    · exact mem_preparedIndexFinset.mpr
        ⟨hc_prep, by simp [totalDeg_def, Fin.sum_univ_two, c, hedeg]⟩
  have hacc_val : coeff e (wordOp B' [a, c, c] (MvPowerSeries.X 0)) = 1 := by
    have h1 : Ba (monomial (Finsupp.single 0 1) 1) =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
      simpa [Ba] using deriv_x0x1_monomial 0 (Finsupp.single 0 1)
    have h2 : Bc (monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1) =
        monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 := by
      let m1 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
      have hd := deriv_x0x1_monomial 1 m1
      have heq1 : m1 + Finsupp.single 0 1 = Finsupp.single 0 2 + Finsupp.single 1 1 := by
        ext k; fin_cases k <;> simp [m1]
      have hcoef : (m1 1 : ℂ) = 1 := by simp [m1]
      change Bc (monomial m1 1) = _; dsimp only [Bc]; rw [hd]; simp [heq1, hcoef]
    have h3 : Bc (monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1) = monomial e 1 := by
      let m2 : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
      have hd := deriv_x0x1_monomial 1 m2
      have heq2 : m2 + Finsupp.single 0 1 = e := by ext k; fin_cases k <;> simp [m2, e]
      have hcoef : (m2 1 : ℂ) = 1 := by simp [m2]
      change Bc (monomial m2 1) = _; dsimp only [Bc]; rw [hd]; simp [heq2, hcoef]
    simp only [wordOp_cons, wordOp_nil, LinearMap.id_comp, LinearMap.comp_apply,
      Derivation.coeFn_coe, hBa', hBc', X_def, h1, h2, h3, coeff_monomial, ↓reduceIte]
  rw [coeff_act, coeff_act,
    Finset.sum_eq_single [a, c, c] (fun w hw hne ↦ by rw [honly w hw hne, mul_zero])
      (fun h ↦ absurd hacc_mem h),
    Finset.sum_eq_single [a, c, c] (fun w hw hne ↦ by rw [honly w hw hne, mul_zero])
      (fun h ↦ absurd hacc_mem h), hacc_val, mul_one, mul_one] at hcoeff
  have hL : Mould.varMouldOnce (weight X.eig) c M [a, c, c] = 0 := by
    rw [Mould.varMouldOnce_apply, List.count_cons_of_ne hca.symm, List.count_cons_self,
      List.count_cons_self]; simp
  have hwa : weight X.eig a = 0 := by simp [weight_def, Fin.sum_univ_two, X, a]
  have hwc : weight X.eig c = 1 := by simp [weight_def, Fin.sum_univ_two, X, c]
  have hR : Mould.varMould (weight X.eig) c M [a, c, c] = -2 := by
    rw [Mould.varMould_apply]
    change ∑ i : Fin 3, Mould.varAt (weight X.eig) c M [a, c, c] i = -2
    rw [Fin.sum_univ_three]
    simp [varAt_eq, conf?_eq, conb?_eq, M, F, hwa, hwc, hca.symm]
    norm_num
  rw [hL, hR] at hcoeff; norm_num at hcoeff

end Counterexample

end Papers.arxiv_2601_05382
