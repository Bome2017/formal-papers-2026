module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiqi Cao, Huihua Gao, Sergey Kitaev,
   Yitian Li, "Counting permutations avoiding two flat partially ordered patterns",
   arXiv:2603.03474, https://arxiv.org/abs/2603.03474. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03474.FlatPOP
public import Papers.arxiv_2603_03474.PolyPowerSeries

import PaperLib.Combinatorics.PermutationPattern.SkewSum
import Mathlib.Tactic

/-!
# Section 1 Identities, Initial Expansions, and Base Equations of Theorem 4.2

Formalization of the generating-function identities of Section 1 (`\eqref{inv-com}`,
`\eqref{eq:1.1}`), the low-degree coefficient expansions of the Section 4 Remark, and the base
decomposition and boundary equations (`\eqref{eq:5.1}` and `\eqref{eq:5.4}`) of Theorem 4.2 of
`main.tex`, proved in Lean with standard
axioms.

## Main declarations

- **Permutation classes and six-statistic series**: `SepPred`, `SepTopPred`, `SepBotPred`,
  `SepFlatPred`, `SepFlatLeftPred`, `SepFlatRightPred`, `sepGF`, `sepTopGF`, `sepBotGF`,
  `sepFlatGF`, `sepFlatCountGF`, `sepFlatLeftGF`, `sepFlatRightGF`, and coefficient polynomials
  `sepCoeff`, `sepTopCoeff`, `sepBotCoeff`, `XPoly`, `UPoly`, `VPoly`, `WPoly`, `YPoly`, `ZPoly`.
- **Section 1 identities**: `sepFlatGF_symm`, `sepFlatCountGF_symm`, `seriesSwapUSTV_sepTopGF`,
  `seriesSwapUSTV_sepBotGF` (`\eqref{inv-com}`), and `sepFlatGF_two_left`, `sepFlatGF_two_right`,
  `sepFlatGF_two_left_eq_one_add_mul_inv`, `sepFlatGF_two_right_eq_one_add_mul_inv`
  (`\eqref{eq:1.1}`).
- **Section 4 Remark initial coefficients**: exact degree-`0..3` expansions for `sepBotGF 2`,
  `sepBotGF 3`, `sepBotGF 4`, `sepTopGF 2`, `sepTopGF 3`, `sepTopGF 4`, and `sepGF`.
- **Theorem 4.2 base equations**: `sepFlatGF_eq_one_add_sum` (`\eqref{eq:5.1}`),
  `sepFlatRightGF_zero`, `sepFlatLeftGF_zero`, `sepFlatLeftGF_two_two_zero_mul_one_sub`, and
  `sepFlatLeftGF_two_two_zero` (`\eqref{eq:5.4}`).

## Source correspondence

Corresponds to `main.tex`:
- Section 1: `\eqref{inv-com}` (`sepFlatGF_symm`) and `\eqref{eq:1.1}`
  (`sepFlatGF_two_left_eq_one_add_mul_inv`, `sepFlatGF_two_right_eq_one_add_mul_inv`).
- Section 4: `f_{j,\ell,i}` (`sepFlatLeftGF`), `g_{j,\ell,i}`
  (`sepFlatRightGF`), `G_j` (`sepTopGF`), `\widetilde{G}_\ell` (`sepBotGF`), Theorem~\ref{thm jll}
  base equations `\eqref{eq:5.1}` (`sepFlatGF_eq_one_add_sum`) and `\eqref{eq:5.4}`
  (`sepFlatRightGF_zero`, `sepFlatLeftGF_zero`, `sepFlatLeftGF_two_two_zero`), and the Remark
  initial expansions (where the Remark's `F_2, F_3, F_4` represent `G_2, G_3, G_4` / `sepTopGF`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03474

open Finset

/-! ### 1. Separable flat-POP predicates, generating functions, and coefficients -/

section PredicatesAndSeries

/-- Predicate selecting separable permutations of length `n`. -/
def SepPred (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop := σ.IsSeparablePerm

/-- Predicate selecting separable permutations of length `n` avoiding `P_j`. -/
def SepTopPred (j n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  σ.IsSeparablePerm ∧ AvoidsPOP σ (flatTopPOP j)

/-- Predicate selecting separable permutations of length `n` avoiding `\widetilde{P}_\ell`. -/
def SepBotPred (l n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  σ.IsSeparablePerm ∧ AvoidsPOP σ (flatBotPOP l)

/-- Predicate selecting separable permutations of length `n` simultaneously avoiding `P_j` and
`\widetilde{P}_\ell`. -/
def SepFlatPred (j l n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  σ.IsSeparablePerm ∧ AvoidsPOP σ (flatTopPOP j) ∧ AvoidsPOP σ (flatBotPOP l)

/-- Predicate for `f_{j,\ell,i}`: `SepFlatPred j l n σ` with `n ≥ 1`, `i` elements to the right
of `n`, and `n - 1` (when `n ≥ 2`) to the left of `n`. -/
def SepFlatLeftPred (j l i n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  SepFlatPred j l n σ ∧
    ∃ hn : 0 < n,
      (σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val + 1 + i = n ∧
      ∀ h2 : 2 ≤ n, σ.symm ⟨n - 2, by omega⟩ < σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

/-- Predicate for `g_{j,\ell,i}`: `SepFlatPred j l n σ` with `n ≥ 2`, `i` elements to the right
of `n`, and `n - 1` to the right of `n`. -/
def SepFlatRightPred (j l i n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  SepFlatPred j l n σ ∧
    ∃ h2 : 2 ≤ n,
      (σ.symm ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).val + 1 + i = n ∧
      σ.symm ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ < σ.symm ⟨n - 2, by omega⟩

theorem sepPred_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    SepPred n σ ↔ σ.IsSeparablePerm := Iff.rfl

theorem sepTopPred_def (j n : ℕ) (σ : Equiv.Perm (Fin n)) :
    SepTopPred j n σ ↔ σ.IsSeparablePerm ∧ AvoidsPOP σ (flatTopPOP j) := Iff.rfl

theorem sepBotPred_def (l n : ℕ) (σ : Equiv.Perm (Fin n)) :
    SepBotPred l n σ ↔ σ.IsSeparablePerm ∧ AvoidsPOP σ (flatBotPOP l) := Iff.rfl

theorem sepFlatPred_def (j l n : ℕ) (σ : Equiv.Perm (Fin n)) :
    SepFlatPred j l n σ ↔
      σ.IsSeparablePerm ∧ AvoidsPOP σ (flatTopPOP j) ∧ AvoidsPOP σ (flatBotPOP l) := Iff.rfl

theorem sepFlatLeftPred_def (j l i n : ℕ) (σ : Equiv.Perm (Fin n)) :
    SepFlatLeftPred j l i n σ ↔
      SepFlatPred j l n σ ∧
        ∃ hn : 0 < n,
          (σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val + 1 + i = n ∧
          ∀ h2 : 2 ≤ n, σ.symm ⟨n - 2, by omega⟩ < σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
  Iff.rfl

theorem sepFlatRightPred_def (j l i n : ℕ) (σ : Equiv.Perm (Fin n)) :
    SepFlatRightPred j l i n σ ↔
      SepFlatPred j l n σ ∧
        ∃ h2 : 2 ≤ n,
          (σ.symm ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).val + 1 + i = n ∧
          σ.symm ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ < σ.symm ⟨n - 2, by omega⟩ :=
  Iff.rfl

instance instDecidablePredSepPred (n : ℕ) : DecidablePred (SepPred n) :=
  fun _ ↦ inferInstanceAs (Decidable (Equiv.Perm.IsSeparablePerm _))

instance instDecidablePredSepTopPred (j n : ℕ) : DecidablePred (SepTopPred j n) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance instDecidablePredSepBotPred (l n : ℕ) : DecidablePred (SepBotPred l n) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance instDecidablePredSepFlatPred (j l n : ℕ) : DecidablePred (SepFlatPred j l n) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance instDecidablePredSepFlatLeftPred (j l i n : ℕ) :
    DecidablePred (SepFlatLeftPred j l i n) := fun σ ↦
  if hn : 0 < n then
    decidable_of_iff
      (SepFlatPred j l n σ ∧ (σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val + 1 + i = n ∧
        ∀ h2 : 2 ≤ n, σ.symm ⟨n - 2, by omega⟩ < σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
      ⟨fun h ↦ ⟨h.1, hn, h.2.1, h.2.2⟩, fun h ↦ ⟨h.1, h.2.choose_spec⟩⟩
  else isFalse fun ⟨_, hn', _⟩ ↦ hn hn'

instance instDecidablePredSepFlatRightPred (j l i n : ℕ) :
    DecidablePred (SepFlatRightPred j l i n) := fun σ ↦
  if h2 : 2 ≤ n then
    decidable_of_iff
      (SepFlatPred j l n σ ∧
        (σ.symm ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).val + 1 + i = n ∧
        σ.symm ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ < σ.symm ⟨n - 2, by omega⟩)
      ⟨fun h ↦ ⟨h.1, h2, h.2.1, h.2.2⟩, fun h ↦ ⟨h.1, h.2.choose_spec⟩⟩
  else isFalse fun ⟨_, h2', _⟩ ↦ h2 h2'

/-- Six-statistic generating function `∑_n X_n x^n` for separable permutations. -/
noncomputable def sepGF : StatSeries := permGF SepPred
/-- Six-statistic generating function `G_j` for separable `P_j`-avoiding permutations. -/
noncomputable def sepTopGF (j : ℕ) : StatSeries := permGF (SepTopPred j)
/-- Six-statistic generating function `\widetilde{G}_\ell` for separable
`\widetilde{P}_\ell`-avoiding permutations. -/
noncomputable def sepBotGF (l : ℕ) : StatSeries := permGF (SepBotPred l)
/-- Six-statistic generating function `F_{j,\ell}` for separable `(P_j, \widetilde{P}_\ell)`-
avoiding permutations. -/
noncomputable def sepFlatGF (j l : ℕ) : StatSeries := permGF (SepFlatPred j l)
/-- Ordinary enumerative generating function `F_{j,\ell}(x)` for separable
`(P_j, \widetilde{P}_\ell)`-avoiding permutations. -/
noncomputable def sepFlatCountGF (j l : ℕ) : PowerSeries ℤ := countGF (SepFlatPred j l)
/-- Six-statistic generating function `f_{j,\ell,i}` for `n - 1` left of `n`. -/
noncomputable def sepFlatLeftGF (j l i : ℕ) : StatSeries := permGF (SepFlatLeftPred j l i)
/-- Six-statistic generating function `g_{j,\ell,i}` for `n - 1` right of `n`. -/
noncomputable def sepFlatRightGF (j l i : ℕ) : StatSeries := permGF (SepFlatRightPred j l i)

theorem sepGF_def : sepGF = permGF SepPred := rfl
theorem sepTopGF_def (j : ℕ) : sepTopGF j = permGF (SepTopPred j) := rfl
theorem sepBotGF_def (l : ℕ) : sepBotGF l = permGF (SepBotPred l) := rfl
theorem sepFlatGF_def (j l : ℕ) : sepFlatGF j l = permGF (SepFlatPred j l) := rfl
theorem sepFlatCountGF_def (j l : ℕ) : sepFlatCountGF j l = countGF (SepFlatPred j l) := rfl
theorem sepFlatLeftGF_def (j l i : ℕ) : sepFlatLeftGF j l i = permGF (SepFlatLeftPred j l i) := rfl
theorem sepFlatRightGF_def (j l i : ℕ) :
    sepFlatRightGF j l i = permGF (SepFlatRightPred j l i) := rfl

/-- Coefficient `[x^n] sepGF`. -/
noncomputable def sepCoeff (n : ℕ) : CoeffPoly := PowerSeries.coeff n sepGF
/-- Coefficient `[x^n] G_k`. -/
noncomputable def sepTopCoeff (k n : ℕ) : CoeffPoly := PowerSeries.coeff n (sepTopGF k)
/-- Coefficient `[x^n] \widetilde{G}_k`. -/
noncomputable def sepBotCoeff (k n : ℕ) : CoeffPoly := PowerSeries.coeff n (sepBotGF k)

/-- `X_n(p, q, u, v, s, t)` coefficient in `sepGF`. -/
noncomputable def XPoly (n : ℕ) : CoeffPoly := sepCoeff n
/-- `U_n(p, q, u, v, s, t)` coefficient in `G_{j-i}`. -/
noncomputable def UPoly (j i n : ℕ) : CoeffPoly := sepTopCoeff (j - i) n
/-- `V_n(p, q, u, v, s, t)` coefficient in `\widetilde{G}_{\ell-a-1}`. -/
noncomputable def VPoly (l a n : ℕ) : CoeffPoly := sepBotCoeff (l - a - 1) n
/-- `W_n(p, q, u, v, s, t)` coefficient in `\widetilde{G}_{\ell-1}`. -/
noncomputable def WPoly (l n : ℕ) : CoeffPoly := sepBotCoeff (l - 1) n
/-- `Y_n(p, q, u, v, s, t)` coefficient in `\widetilde{G}_{\ell-m-h-1}`. -/
noncomputable def YPoly (l m h n : ℕ) : CoeffPoly := sepBotCoeff (l - m - h - 1) n
/-- `Z_n(p, q, u, v, s, t)` coefficient in `G_{j-(i-h)}`. -/
noncomputable def ZPoly (j i h n : ℕ) : CoeffPoly := sepTopCoeff (j - (i - h)) n

theorem sepCoeff_def (n : ℕ) : sepCoeff n = PowerSeries.coeff n sepGF := rfl
theorem sepTopCoeff_def (k n : ℕ) : sepTopCoeff k n = PowerSeries.coeff n (sepTopGF k) := rfl
theorem sepBotCoeff_def (k n : ℕ) : sepBotCoeff k n = PowerSeries.coeff n (sepBotGF k) := rfl
theorem XPoly_def (n : ℕ) : XPoly n = sepCoeff n := rfl
theorem UPoly_def (j i n : ℕ) : UPoly j i n = sepTopCoeff (j - i) n := rfl
theorem VPoly_def (l a n : ℕ) : VPoly l a n = sepBotCoeff (l - a - 1) n := rfl
theorem WPoly_def (l n : ℕ) : WPoly l n = sepBotCoeff (l - 1) n := rfl
theorem YPoly_def (l m h n : ℕ) : YPoly l m h n = sepBotCoeff (l - m - h - 1) n := rfl
theorem ZPoly_def (j i h n : ℕ) : ZPoly j i h n = sepTopCoeff (j - (i - h)) n := rfl

@[simp, grind =] theorem constantCoeff_sepGF : PowerSeries.constantCoeff sepGF = 1 :=
  constantCoeff_permGF_of_zero (Equiv.Perm.isSeparablePerm_of_lt_four 1 (by decide))

@[simp, grind =] theorem constantCoeff_sepTopGF {j : ℕ} (hj : 1 ≤ j) :
    PowerSeries.constantCoeff (sepTopGF j) = 1 :=
  constantCoeff_permGF_of_zero
    ⟨Equiv.Perm.isSeparablePerm_of_lt_four 1 (by decide), avoidsPOP_zero hj _ _⟩

@[simp, grind =] theorem constantCoeff_sepBotGF {l : ℕ} (hl : 1 ≤ l) :
    PowerSeries.constantCoeff (sepBotGF l) = 1 :=
  constantCoeff_permGF_of_zero
    ⟨Equiv.Perm.isSeparablePerm_of_lt_four 1 (by decide), avoidsPOP_zero hl _ _⟩

@[simp, grind =] theorem constantCoeff_sepFlatGF {j l : ℕ} (hj : 1 ≤ j) (hl : 1 ≤ l) :
    PowerSeries.constantCoeff (sepFlatGF j l) = 1 :=
  constantCoeff_permGF_of_zero
    ⟨Equiv.Perm.isSeparablePerm_of_lt_four 1 (by decide),
      avoidsPOP_zero hj _ _, avoidsPOP_zero hl _ _⟩

end PredicatesAndSeries

/-! ### 2. Section 1 Identities: Reverse-Complement Symmetry and `j = 2` / `\ell = 2` -/

section SectionOneIdentities

/-- Reverse-complement symmetry `\eqref{inv-com}`:
`F_{j,\ell}(x, p, q, u, v, s, t) = F_{\ell,j}(x, p, q, t, s, v, u)`. -/
theorem sepFlatGF_symm (j l : ℕ) : seriesSwapUSTV (sepFlatGF j l) = sepFlatGF l j := by
  refine permGF_revComplement fun n σ ↦ ?_
  rw [sepFlatPred_def, sepFlatPred_def, Equiv.Perm.isSeparablePerm_revComplement_iff,
    avoidsPOP_revComplement_flatTopPOP_iff, avoidsPOP_revComplement_flatBotPOP_iff]
  tauto

/-- Ordinary counting symmetry `F_{j,\ell}(x) = F_{\ell,j}(x)`. -/
theorem sepFlatCountGF_symm (j l : ℕ) : sepFlatCountGF j l = sepFlatCountGF l j := by
  rw [sepFlatCountGF_def, sepFlatCountGF_def, countGF_def, countGF_def,
    ← seriesEvalAllOne_seriesSwapUSTV (permGF _), ← sepFlatGF_def, sepFlatGF_symm, sepFlatGF_def]

/-- Reverse-complement duality between `G_j` and `\widetilde{G}_j`. -/
theorem seriesSwapUSTV_sepTopGF (j : ℕ) : seriesSwapUSTV (sepTopGF j) = sepBotGF j := by
  refine permGF_revComplement fun n σ ↦ ?_
  rw [sepTopPred_def, sepBotPred_def, Equiv.Perm.isSeparablePerm_revComplement_iff,
    avoidsPOP_revComplement_flatTopPOP_iff]

/-- Reverse-complement duality between `\widetilde{G}_\ell` and `G_\ell`. -/
theorem seriesSwapUSTV_sepBotGF (l : ℕ) : seriesSwapUSTV (sepBotGF l) = sepTopGF l := by
  rw [← seriesSwapUSTV_sepTopGF l, seriesSwapUSTV_seriesSwapUSTV]

private lemma isSeparablePerm_one (n : ℕ) : (1 : Equiv.Perm (Fin n)).IsSeparablePerm := by
  rw [Equiv.Perm.isSeparablePerm_iff]
  refine ⟨?_, ?_⟩
  · rw [Equiv.Perm.avoidsPattern_perm2413_iff]
    rintro i j k l hij hjk hkl ⟨hki, _, _⟩
    simp only [Equiv.Perm.one_apply] at hki
    exact lt_asymm (hij.trans hjk) hki
  · rw [Equiv.Perm.avoidsPattern_perm3142_iff]
    rintro i j k l hij hjk hkl ⟨_, hli, _⟩
    simp only [Equiv.Perm.one_apply] at hli
    exact lt_asymm (hij.trans (hjk.trans hkl)) hli

private lemma eq_one_of_forall_apply_le {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h : ∀ i : Fin n, (σ i).val ≤ i.val) : σ = 1 := by
  have hsum : ∑ i : Fin n, (σ i).val = ∑ i : Fin n, i.val :=
    Equiv.sum_comp σ (fun i : Fin n ↦ i.val)
  have heq : ∀ i ∈ (Finset.univ : Finset (Fin n)), (σ i).val = i.val :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ h i).mp hsum
  ext i
  exact heq i (Finset.mem_univ i)

private lemma eq_one_of_forall_le_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h : ∀ i : Fin n, i.val ≤ (σ i).val) : σ = 1 := by
  have hsum : ∑ i : Fin n, i.val = ∑ i : Fin n, (σ i).val :=
    (Equiv.sum_comp σ (fun i : Fin n ↦ i.val)).symm
  have heq : ∀ i ∈ (Finset.univ : Finset (Fin n)), i.val = (σ i).val :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ h i).mp hsum
  ext i
  exact (heq i (Finset.mem_univ i)).symm

/-- For `\ell ≥ 2`, `S_n(2413, 3142, P_2, \widetilde{P}_\ell) = \{12\cdots n\}`. -/
theorem sepFlatPred_two_left_iff {l n : ℕ} (hl : 2 ≤ l) (σ : Equiv.Perm (Fin n)) :
    SepFlatPred 2 l n σ ↔ σ = 1 := by
  rw [sepFlatPred_def]
  constructor
  · rintro ⟨_, h2, hl'⟩
    have hres := (avoidsPOP_flatTop_and_flatBot_iff_restricted le_rfl hl σ).mp ⟨h2, hl'⟩
    exact eq_one_of_forall_apply_le σ fun i ↦ by have := (hres i).2; omega
  · rintro rfl
    refine ⟨isSeparablePerm_one n, ?_⟩
    exact (avoidsPOP_flatTop_and_flatBot_iff_restricted le_rfl hl 1).mpr fun i ↦ by
      simp only [Equiv.Perm.one_apply]; omega

/-- For `j ≥ 2`, `S_n(2413, 3142, P_j, \widetilde{P}_2) = \{12\cdots n\}`. -/
theorem sepFlatPred_two_right_iff {j n : ℕ} (hj : 2 ≤ j) (σ : Equiv.Perm (Fin n)) :
    SepFlatPred j 2 n σ ↔ σ = 1 := by
  rw [sepFlatPred_def]
  constructor
  · rintro ⟨_, hj', h2⟩
    have hres := (avoidsPOP_flatTop_and_flatBot_iff_restricted hj le_rfl σ).mp ⟨hj', h2⟩
    exact eq_one_of_forall_le_apply σ fun i ↦ by have := (hres i).1; omega
  · rintro rfl
    refine ⟨isSeparablePerm_one n, ?_⟩
    exact (avoidsPOP_flatTop_and_flatBot_iff_restricted hj le_rfl 1).mpr fun i ↦ by
      simp only [Equiv.Perm.one_apply]; omega

/-- Identity-series form of `\eqref{eq:1.1}`: `F_{2,\ell} = idPermSeries` for `\ell ≥ 2`. -/
theorem sepFlatGF_two_left {l : ℕ} (hl : 2 ≤ l) : sepFlatGF 2 l = idPermSeries :=
  permGF_eq_idPermSeries fun _ σ ↦ sepFlatPred_two_left_iff hl σ

/-- Identity-series form of `\eqref{eq:1.1}`: `F_{j,2} = idPermSeries` for `j ≥ 2`. -/
theorem sepFlatGF_two_right {j : ℕ} (hj : 2 ≤ j) : sepFlatGF j 2 = idPermSeries :=
  permGF_eq_idPermSeries fun _ σ ↦ sepFlatPred_two_right_iff hj σ

/-- Equation `\eqref{eq:1.1}`: `F_{2,\ell} = 1 + uvstx (1 - putx)⁻¹` for `\ell ≥ 2`. -/
theorem sepFlatGF_two_left_eq_one_add_mul_inv {l : ℕ} (hl : 2 ≤ l) :
    sepFlatGF 2 l =
      1 + PowerSeries.C (varU * varV * varS * varT) * xInd *
        PowerSeries.invOfUnit (1 - PowerSeries.C (varP * varU * varT) * xInd) 1 := by
  rw [sepFlatGF_two_left hl, idPermSeries_eq_one_add_mul_inv]

/-- Equation `\eqref{eq:1.1}`: `F_{j,2} = 1 + uvstx (1 - putx)⁻¹` for `j ≥ 2`. -/
theorem sepFlatGF_two_right_eq_one_add_mul_inv {j : ℕ} (hj : 2 ≤ j) :
    sepFlatGF j 2 =
      1 + PowerSeries.C (varU * varV * varS * varT) * xInd *
        PowerSeries.invOfUnit (1 - PowerSeries.C (varP * varU * varT) * xInd) 1 := by
  rw [sepFlatGF_two_right hj, idPermSeries_eq_one_add_mul_inv]

/-- Cleared-denominator ordinary g.f. `(1 - x) F_{2,\ell}(x) = 1` for `\ell ≥ 2`. -/
theorem one_sub_X_mul_sepFlatCountGF_two_left {l : ℕ} (hl : 2 ≤ l) :
    (1 - (PowerSeries.X : PowerSeries ℤ)) * sepFlatCountGF 2 l = 1 := by
  rw [sepFlatCountGF_def, countGF_def, ← sepFlatGF_def, sepFlatGF_two_left hl]
  exact one_sub_X_mul_seriesEvalAllOne_idPermSeries

/-- Cleared-denominator ordinary g.f. `(1 - x) F_{j,2}(x) = 1` for `j ≥ 2`. -/
theorem one_sub_X_mul_sepFlatCountGF_two_right {j : ℕ} (hj : 2 ≤ j) :
    (1 - (PowerSeries.X : PowerSeries ℤ)) * sepFlatCountGF j 2 = 1 := by
  rw [sepFlatCountGF_def, countGF_def, ← sepFlatGF_def, sepFlatGF_two_right hj]
  exact one_sub_X_mul_seriesEvalAllOne_idPermSeries

end SectionOneIdentities

/-! ### 3. Initial Coefficient Expansions (Section 4 Remark) -/

section RemarkInitialCoefficients

private lemma univ_perm_fin2 :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide

private lemma univ_perm_fin3 :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
  decide

private lemma coeff_permGF_one {P : ∀ n, Equiv.Perm (Fin n) → Prop}
    (h1 : P 1 1) : PowerSeries.coeff 1 (permGF P) = varU * varV * varS * varT := by
  classical
  rw [coeff_permGF]
  have hU : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by decide
  rw [hU, Finset.sum_singleton, ite_eq_left h1, statWeight_one_pos Nat.one_pos]
  simp

private lemma coeff_permGF_two {P : ∀ n, Equiv.Perm (Fin n) → Prop} [DecidablePred (P 2)] :
    PowerSeries.coeff 2 (permGF P) =
      (if P 2 1 then varP * varU ^ 2 * varV * varS * varT ^ 2 else 0) +
      (if P 2 (Equiv.swap 0 1) then varQ * varU * varV ^ 2 * varS ^ 2 * varT else 0) := by
  rw [coeff_permGF, univ_perm_fin2, Finset.sum_pair (by decide)]
  have hw1 : statWeight (1 : Equiv.Perm (Fin 2)) =
      varP * varU ^ 2 * varV * varS * varT ^ 2 := by
    rw [statWeight_one_pos (by decide)]; simp
  have hw2 : statWeight (Equiv.swap (0 : Fin 2) 1) =
      varQ * varU * varV ^ 2 * varS ^ 2 * varT := by
    rw [statWeight_def]
    have ha : (Equiv.swap (0 : Fin 2) 1).ascentCount = 0 := by decide
    have hd : (Equiv.swap (0 : Fin 2) 1).descentCount = 1 := by decide
    have hlmax : (Equiv.swap (0 : Fin 2) 1).lmax = 1 := by decide
    have hrmax : (Equiv.swap (0 : Fin 2) 1).rmax = 2 := by decide
    have hlmin : (Equiv.swap (0 : Fin 2) 1).lmin = 2 := by decide
    have hrmin : (Equiv.swap (0 : Fin 2) 1).rmin = 1 := by decide
    rw [ha, hd, hlmax, hrmax, hlmin, hrmin, monomial6_def]; simp
  rw [hw1, hw2]

private lemma sum_fin3_perm (f : Equiv.Perm (Fin 3) → CoeffPoly) :
    (∑ σ : Equiv.Perm (Fin 3), f σ) =
      f 1 + f (Equiv.swap 0 1) + f (Equiv.swap 1 2) + f (Equiv.swap 0 2) +
        f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1) := by
  rw [univ_perm_fin3]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma statWeight_fin3_vals :
    statWeight (1 : Equiv.Perm (Fin 3)) =
      varP ^ 2 * varU ^ 3 * varV * varS * varT ^ 3 ∧
    statWeight (Equiv.swap (0 : Fin 3) 1) =
      varP * varQ * varU ^ 2 * varV * varS ^ 2 * varT ^ 2 ∧
    statWeight (Equiv.swap (1 : Fin 3) 2) =
      varP * varQ * varU ^ 2 * varV ^ 2 * varS * varT ^ 2 ∧
    statWeight (Equiv.swap (0 : Fin 3) 2) =
      varQ ^ 2 * varU * varV ^ 3 * varS ^ 3 * varT ∧
    statWeight (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) =
      varP * varQ * varU ^ 2 * varV ^ 2 * varS ^ 2 * varT ∧
    statWeight (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) =
      varP * varQ * varU * varV ^ 2 * varS ^ 2 * varT ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using statWeight_one_pos (n := 3) (by decide)
  · rw [statWeight_def, show (Equiv.swap (0 : Fin 3) 1).ascentCount = 1 by decide,
      show (Equiv.swap (0 : Fin 3) 1).descentCount = 1 by decide,
      show (Equiv.swap (0 : Fin 3) 1).lmax = 2 by decide,
      show (Equiv.swap (0 : Fin 3) 1).rmax = 1 by decide,
      show (Equiv.swap (0 : Fin 3) 1).lmin = 2 by decide,
      show (Equiv.swap (0 : Fin 3) 1).rmin = 2 by decide, monomial6_def]; simp
  · rw [statWeight_def, show (Equiv.swap (1 : Fin 3) 2).ascentCount = 1 by decide,
      show (Equiv.swap (1 : Fin 3) 2).descentCount = 1 by decide,
      show (Equiv.swap (1 : Fin 3) 2).lmax = 2 by decide,
      show (Equiv.swap (1 : Fin 3) 2).rmax = 2 by decide,
      show (Equiv.swap (1 : Fin 3) 2).lmin = 1 by decide,
      show (Equiv.swap (1 : Fin 3) 2).rmin = 2 by decide, monomial6_def]; simp
  · rw [statWeight_def, show (Equiv.swap (0 : Fin 3) 2).ascentCount = 0 by decide,
      show (Equiv.swap (0 : Fin 3) 2).descentCount = 2 by decide,
      show (Equiv.swap (0 : Fin 3) 2).lmax = 1 by decide,
      show (Equiv.swap (0 : Fin 3) 2).rmax = 3 by decide,
      show (Equiv.swap (0 : Fin 3) 2).lmin = 3 by decide,
      show (Equiv.swap (0 : Fin 3) 2).rmin = 1 by decide, monomial6_def]; simp
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    rw [statWeight_def, show σ.ascentCount = 1 by decide, show σ.descentCount = 1 by decide,
      show σ.lmax = 2 by decide, show σ.rmax = 2 by decide, show σ.lmin = 2 by decide,
      show σ.rmin = 1 by decide, monomial6_def]; simp
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
    rw [statWeight_def, show σ.ascentCount = 1 by decide, show σ.descentCount = 1 by decide,
      show σ.lmax = 1 by decide, show σ.rmax = 2 by decide, show σ.lmin = 2 by decide,
      show σ.rmin = 2 by decide, monomial6_def]; simp

/-- Initial coefficients of `\widetilde{G}_2` up to `x^2` (and `x^3`). -/
theorem sepBotCoeff_two_init :
    sepBotCoeff 2 0 = 1 ∧
    sepBotCoeff 2 1 = varU * varV * varS * varT ∧
    sepBotCoeff 2 2 = varP * varU ^ 2 * varV * varS * varT ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [sepBotCoeff_def, PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [sepBotCoeff_def, sepBotGF_def, coeff_permGF_one (by decide)]
  · rw [sepBotCoeff_def, sepBotGF_def, coeff_permGF_two, ite_eq_left (by decide),
      ite_eq_right (by decide), add_zero]

/-- Initial coefficients of `\widetilde{G}_3` up to `x^3`. -/
theorem sepBotCoeff_three_init :
    sepBotCoeff 3 0 = 1 ∧
    sepBotCoeff 3 1 = varU * varV * varS * varT ∧
    sepBotCoeff 3 2 =
      varP * varU ^ 2 * varV * varS * varT ^ 2 + varQ * varU * varV ^ 2 * varS ^ 2 * varT ∧
    sepBotCoeff 3 3 =
      varP * varQ * varU * varV ^ 2 * varS ^ 2 * varT ^ 2 +
      varP * varQ * varU ^ 2 * varV * varS ^ 2 * varT ^ 2 +
      varP * varQ * varU ^ 2 * varV ^ 2 * varS * varT ^ 2 +
      varP ^ 2 * varU ^ 3 * varV * varS * varT ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [sepBotCoeff_def, PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [sepBotCoeff_def, sepBotGF_def, coeff_permGF_one (by decide)]
  · rw [sepBotCoeff_def, sepBotGF_def, coeff_permGF_two, ite_eq_left (by decide),
      ite_eq_left (by decide)]
  · rw [sepBotCoeff_def, sepBotGF_def, coeff_permGF, sum_fin3_perm]
    rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
      ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    rcases statWeight_fin3_vals with ⟨h1, h2, h3, _, _, h6⟩
    rw [h1, h2, h3, h6]; ring

/-- Initial coefficients of `\widetilde{G}_4` up to `x^3`. -/
theorem sepBotCoeff_four_init :
    sepBotCoeff 4 0 = 1 ∧
    sepBotCoeff 4 1 = varU * varV * varS * varT ∧
    sepBotCoeff 4 2 =
      varP * varU ^ 2 * varV * varS * varT ^ 2 + varQ * varU * varV ^ 2 * varS ^ 2 * varT ∧
    sepBotCoeff 4 3 =
      varP ^ 2 * varU ^ 3 * varV * varS * varT ^ 3 +
      varP * varQ * varU ^ 2 * varV ^ 2 * varS * varT ^ 2 +
      varP * varQ * varU ^ 2 * varV * varS ^ 2 * varT ^ 2 +
      varP * varQ * varU ^ 2 * varV ^ 2 * varS ^ 2 * varT +
      varP * varQ * varU * varV ^ 2 * varS ^ 2 * varT ^ 2 +
      varQ ^ 2 * varU * varV ^ 3 * varS ^ 3 * varT := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [sepBotCoeff_def, PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [sepBotCoeff_def, sepBotGF_def, coeff_permGF_one (by decide)]
  · rw [sepBotCoeff_def, sepBotGF_def, coeff_permGF_two, ite_eq_left (by decide),
      ite_eq_left (by decide)]
  · rw [sepBotCoeff_def, sepBotGF_def, coeff_permGF, sum_fin3_perm]
    rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
      ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]
    rcases statWeight_fin3_vals with ⟨h1, h2, h3, h4, h5, h6⟩
    rw [h1, h2, h3, h4, h5, h6]; ring

/-- Initial coefficients of `G_2` up to `x^2`. -/
theorem sepTopCoeff_two_init :
    sepTopCoeff 2 0 = 1 ∧
    sepTopCoeff 2 1 = varU * varV * varS * varT ∧
    sepTopCoeff 2 2 = varP * varU ^ 2 * varV * varS * varT ^ 2 := by
  have hswap : ∀ n, sepTopCoeff 2 n = swapUSTV (sepBotCoeff 2 n) := fun n ↦ by
    rw [sepTopCoeff_def, ← seriesSwapUSTV_sepBotGF, seriesSwapUSTV_def, coeff_liftSeriesHom,
      ← sepBotCoeff_def]
  rcases sepBotCoeff_two_init with ⟨h0, h1, h2⟩
  refine ⟨by rw [hswap, h0, map_one], ?_, ?_⟩
  · rw [hswap, h1]; simp; ring
  · rw [hswap, h2]; simp; ring

/-- Initial coefficients of `G_3` up to `x^3`. -/
theorem sepTopCoeff_three_init :
    sepTopCoeff 3 0 = 1 ∧
    sepTopCoeff 3 1 = varU * varV * varS * varT ∧
    sepTopCoeff 3 2 =
      varP * varU ^ 2 * varV * varS * varT ^ 2 + varQ * varU * varV ^ 2 * varS ^ 2 * varT ∧
    sepTopCoeff 3 3 =
      varP * varQ * varU ^ 2 * varV ^ 2 * varS ^ 2 * varT +
      varP * varQ * varU ^ 2 * varV * varS ^ 2 * varT ^ 2 +
      varP * varQ * varU ^ 2 * varV ^ 2 * varS * varT ^ 2 +
      varP ^ 2 * varU ^ 3 * varV * varS * varT ^ 3 := by
  have hswap : ∀ n, sepTopCoeff 3 n = swapUSTV (sepBotCoeff 3 n) := fun n ↦ by
    rw [sepTopCoeff_def, ← seriesSwapUSTV_sepBotGF, seriesSwapUSTV_def, coeff_liftSeriesHom,
      ← sepBotCoeff_def]
  rcases sepBotCoeff_three_init with ⟨h0, h1, h2, h3⟩
  refine ⟨by rw [hswap, h0, map_one], ?_, ?_, ?_⟩
  · rw [hswap, h1]; simp; ring
  · rw [hswap, h2]; simp; ring
  · rw [hswap, h3]; simp; ring

/-- Initial coefficients of `G_4` up to `x^3`. -/
theorem sepTopCoeff_four_init :
    sepTopCoeff 4 0 = 1 ∧
    sepTopCoeff 4 1 = varU * varV * varS * varT ∧
    sepTopCoeff 4 2 =
      varP * varU ^ 2 * varV * varS * varT ^ 2 + varQ * varU * varV ^ 2 * varS ^ 2 * varT ∧
    sepTopCoeff 4 3 =
      varP ^ 2 * varU ^ 3 * varV * varS * varT ^ 3 +
      varP * varQ * varU ^ 2 * varV ^ 2 * varS * varT ^ 2 +
      varP * varQ * varU ^ 2 * varV * varS ^ 2 * varT ^ 2 +
      varP * varQ * varU ^ 2 * varV ^ 2 * varS ^ 2 * varT +
      varP * varQ * varU * varV ^ 2 * varS ^ 2 * varT ^ 2 +
      varQ ^ 2 * varU * varV ^ 3 * varS ^ 3 * varT := by
  have hswap : ∀ n, sepTopCoeff 4 n = swapUSTV (sepBotCoeff 4 n) := fun n ↦ by
    rw [sepTopCoeff_def, ← seriesSwapUSTV_sepBotGF, seriesSwapUSTV_def, coeff_liftSeriesHom,
      ← sepBotCoeff_def]
  rcases sepBotCoeff_four_init with ⟨h0, h1, h2, h3⟩
  refine ⟨by rw [hswap, h0, map_one], ?_, ?_, ?_⟩
  · rw [hswap, h1]; simp; ring
  · rw [hswap, h2]; simp; ring
  · rw [hswap, h3]; simp; ring

/-- Initial coefficients `X_0, X_1, X_2, X_3` of the separable generating function `sepGF`. -/
theorem sepCoeff_init :
    sepCoeff 0 = 1 ∧
    sepCoeff 1 = varU * varV * varS * varT ∧
    sepCoeff 2 =
      varP * varU ^ 2 * varV * varS * varT ^ 2 + varQ * varU * varV ^ 2 * varS ^ 2 * varT ∧
    sepCoeff 3 =
      varP ^ 2 * varU ^ 3 * varV * varS * varT ^ 3 +
      varP * varQ * varU ^ 2 * varV ^ 2 * varS * varT ^ 2 +
      varP * varQ * varU ^ 2 * varV * varS ^ 2 * varT ^ 2 +
      varP * varQ * varU ^ 2 * varV ^ 2 * varS ^ 2 * varT +
      varP * varQ * varU * varV ^ 2 * varS ^ 2 * varT ^ 2 +
      varQ ^ 2 * varU * varV ^ 3 * varS ^ 3 * varT := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [sepCoeff_def, PowerSeries.coeff_zero_eq_constantCoeff]
  · rw [sepCoeff_def, sepGF_def, coeff_permGF_one (by decide)]
  · rw [sepCoeff_def, sepGF_def, coeff_permGF_two, ite_eq_left (by decide),
      ite_eq_left (by decide)]
  · rw [sepCoeff_def, sepGF_def, coeff_permGF, sum_fin3_perm]
    rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
      ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]
    rcases statWeight_fin3_vals with ⟨h1, h2, h3, h4, h5, h6⟩
    rw [h1, h2, h3, h4, h5, h6]; ring

end RemarkInitialCoefficients

/-! ### 4. Composition Algebra on `PatternPerm` (`⊕`, `⊖`, POPs, and Max/Second-Max Positions) -/

section CompositionAlgebra

private def permOfPattern (π : PatternPerm) {n : ℕ} (h : π.size = n) : Equiv.Perm (Fin n) :=
  Equiv.permCongr (finCongr h) π.perm

private lemma ofPerm_permOfPattern {n : ℕ} (hn : 0 < n) (π : PatternPerm) (h : π.size = n) :
    PatternPerm.ofPerm hn (permOfPattern π h) = π := by
  refine PatternPerm.eq_of_size_eq h.symm fun i ↦ ?_
  dsimp [permOfPattern]
  rfl

private lemma permOfPattern_injective {n : ℕ} (hn : 0 < n) {π₁ π₂ : PatternPerm}
    (h₁ : π₁.size = n) (h₂ : π₂.size = n)
    (heq : permOfPattern π₁ h₁ = permOfPattern π₂ h₂) : π₁ = π₂ := by
  have h := congrArg (PatternPerm.ofPerm hn) heq
  rwa [ofPerm_permOfPattern hn π₁ h₁, ofPerm_permOfPattern hn π₂ h₂] at h

private lemma permCongr_finCongr_rfl {m : ℕ} (p : Equiv.Perm (Fin m)) :
    Equiv.permCongr (finCongr (rfl : m = m)) p = p := by
  ext i; rfl

private lemma statWeight_permCongr {m n : ℕ} (h : m = n) (p : Equiv.Perm (Fin m)) :
    statWeight (Equiv.permCongr (finCongr h) p) = statWeight p := by
  subst h; rw [permCongr_finCongr_rfl]

private lemma statWeight_permOfPattern {n : ℕ} (π : PatternPerm) (h : π.size = n) :
    statWeight (permOfPattern π h) = statWeight π.perm :=
  statWeight_permCongr h π.perm

private lemma isSeparablePerm_permCongr {m n : ℕ} (h : m = n) (p : Equiv.Perm (Fin m)) :
    (Equiv.permCongr (finCongr h) p).IsSeparablePerm ↔ p.IsSeparablePerm := by
  subst h; rw [permCongr_finCongr_rfl]

private lemma isSeparablePerm_permOfPattern {n : ℕ} (π : PatternPerm) (h : π.size = n) :
    (permOfPattern π h).IsSeparablePerm ↔ π.IsSeparablePerm :=
  (isSeparablePerm_permCongr h π.perm).trans (PatternPerm.isSeparablePerm_iff_perm π).symm

private lemma avoidsPOP_permCongr {m n k : ℕ} (h : m = n) (p : Equiv.Perm (Fin m))
    (P : PartialOrder (Fin k)) :
    AvoidsPOP (Equiv.permCongr (finCongr h) p) P ↔ AvoidsPOP p P := by
  subst h; rw [permCongr_finCongr_rfl]

private lemma avoidsPOP_permOfPattern {n k : ℕ} (π : PatternPerm) (h : π.size = n)
    (P : PartialOrder (Fin k)) :
    AvoidsPOP (permOfPattern π h) P ↔ AvoidsPOP π.perm P :=
  avoidsPOP_permCongr h π.perm P

private lemma evalV1_statWeight {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    evalV1 (statWeight σ) =
      monomial6 σ.ascentCount σ.descentCount σ.lmax 0 σ.lmin σ.rmin := by
  rw [statWeight_def, evalV1_monomial6]

private lemma statWeight_perm_directSum (α β : PatternPerm) :
    statWeight (α.directSum β).perm =
      varP * evalV1 (statWeight α.perm) *
        evalVars varP varQ varU varV 1 varT (statWeight β.perm) := by
  rw [statWeight_def, evalV1_statWeight, statWeight_def, evalVars_monomial6]
  change monomial6 (α.directSum β).asc (α.directSum β).des (α.directSum β).lmax
      (α.directSum β).rmax (α.directSum β).lmin (α.directSum β).rmin = _
  rw [PatternPerm.asc_directSum, PatternPerm.des_directSum, PatternPerm.lmax_directSum,
    PatternPerm.rmax_directSum, PatternPerm.lmin_directSum, PatternPerm.rmin_directSum,
    monomial6_def]
  change varP ^ (α.asc + β.asc + 1) * varQ ^ (α.des + β.des) *
      varU ^ (α.lmax + β.lmax) * varV ^ β.rmax * varS ^ α.lmin * varT ^ (α.rmin + β.rmin) =
    varP * (varP ^ α.asc * varQ ^ α.des * varU ^ α.lmax * varV ^ 0 *
      varS ^ α.lmin * varT ^ α.rmin) *
      (varP ^ β.asc * varQ ^ β.des * varU ^ β.lmax * varV ^ β.rmax * 1 ^ β.lmin *
        varT ^ β.rmin)
  simp only [one_pow, pow_zero, mul_one, pow_add]; ring

private lemma statWeight_perm_appendTop (α : PatternPerm) :
    statWeight α.appendTop.perm =
      varP * varU * varV * varT * evalV1 (statWeight α.perm) := by
  rw [← PatternPerm.directSum_perm1_eq_appendTop, statWeight_perm_directSum]
  have hp1 : PatternPerm.perm1.perm = (1 : Equiv.Perm (Fin PatternPerm.perm1.size)) := by decide
  have h1 : statWeight PatternPerm.perm1.perm = varU * varV * varS * varT := by
    rw [hp1, statWeight_one_pos PatternPerm.perm1.size_pos]; simp [PatternPerm.size_perm1]
  rw [h1]
  simp only [map_mul, evalVars_varU, evalVars_varV, evalVars_varS, evalVars_varT]
  ring

private lemma avoidsPOP_perm_directSum_flatTopPOP_iff (α β : PatternPerm) {j : ℕ} (hj : 2 ≤ j) :
    AvoidsPOP (α.directSum β).perm (flatTopPOP j) ↔
      AvoidsPOP α.perm (flatTopPOP j) ∧ AvoidsPOP β.perm (flatTopPOP j) := by
  rw [avoidsPOP_flatTopPOP_iff_sub_le hj, avoidsPOP_flatTopPOP_iff_sub_le hj,
    avoidsPOP_flatTopPOP_iff_sub_le hj]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · have hi := h (Fin.castAdd β.size i)
      have hv : ((α.directSum β).perm (Fin.castAdd β.size i)).val = (α.perm i).val :=
        congrArg Fin.val (PatternPerm.perm_directSum_castAdd α β i)
      simp only [Fin.val_castAdd] at hi
      omega
    · have hk := h (Fin.natAdd α.size k)
      have hv : ((α.directSum β).perm (Fin.natAdd α.size k)).val = α.size + (β.perm k).val :=
        congrArg Fin.val (PatternPerm.perm_directSum_natAdd α β k)
      simp only [Fin.val_natAdd] at hk
      omega
  · rintro ⟨hα, hβ⟩ x
    have hxlt : x.val < α.size + β.size := PatternPerm.size_directSum α β ▸ x.isLt
    rw [PatternPerm.val_perm_directSum]
    split_ifs with hx
    · exact hα ⟨x.val, hx⟩
    · have hk := hβ ⟨x.val - α.size, by omega⟩
      dsimp at hk
      omega

private lemma avoidsPOP_perm_directSum_flatBotPOP_iff (α β : PatternPerm) {l : ℕ} (hl : 2 ≤ l) :
    AvoidsPOP (α.directSum β).perm (flatBotPOP l) ↔
      AvoidsPOP α.perm (flatBotPOP l) ∧ AvoidsPOP β.perm (flatBotPOP l) := by
  rw [avoidsPOP_flatBotPOP_iff_le_sub hl, avoidsPOP_flatBotPOP_iff_le_sub hl,
    avoidsPOP_flatBotPOP_iff_le_sub hl]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · have hi := h (Fin.castAdd β.size i)
      have hv : ((α.directSum β).perm (Fin.castAdd β.size i)).val = (α.perm i).val :=
        congrArg Fin.val (PatternPerm.perm_directSum_castAdd α β i)
      simp only [Fin.val_castAdd] at hi
      omega
    · have hk := h (Fin.natAdd α.size k)
      have hv : ((α.directSum β).perm (Fin.natAdd α.size k)).val = α.size + (β.perm k).val :=
        congrArg Fin.val (PatternPerm.perm_directSum_natAdd α β k)
      simp only [Fin.val_natAdd] at hk
      omega
  · rintro ⟨hα, hβ⟩ x
    have hxlt : x.val < α.size + β.size := PatternPerm.size_directSum α β ▸ x.isLt
    rw [PatternPerm.val_perm_directSum]
    split_ifs with hx
    · exact hα ⟨x.val, hx⟩
    · have hk := hβ ⟨x.val - α.size, by omega⟩
      dsimp at hk
      omega

private def maxPos (π : PatternPerm) : Fin π.size :=
  π.perm.symm ⟨π.size - 1, Nat.sub_lt π.size_pos Nat.one_pos⟩

private def rightOfMax (π : PatternPerm) : ℕ := π.size - 1 - (maxPos π).val

private def secondMaxPos (π : PatternPerm) (h2 : 2 ≤ π.size) : Fin π.size :=
  π.perm.symm ⟨π.size - 2, by omega⟩

private def secondMaxLeft (π : PatternPerm) : Prop :=
  ∀ h2 : 2 ≤ π.size, secondMaxPos π h2 < maxPos π

private lemma val_maxPos_perm1 : (maxPos PatternPerm.perm1).val = 0 := by
  have hp : (maxPos PatternPerm.perm1).val < 1 :=
    PatternPerm.size_perm1 ▸ (maxPos PatternPerm.perm1).isLt
  omega

private lemma rightOfMax_perm1 : rightOfMax PatternPerm.perm1 = 0 := by
  dsimp only [rightOfMax]; rw [val_maxPos_perm1, PatternPerm.size_perm1]

private lemma val_maxPos_permCongr {m n : ℕ} (h : m = n) (hm : 0 < m) (p : Equiv.Perm (Fin m)) :
    ((Equiv.permCongr (finCongr h) p).symm ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).val =
      (p.symm ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).val := by
  subst h; rw [permCongr_finCongr_rfl]

private lemma val_secondMaxPos_permCongr {m n : ℕ} (h : m = n) (hm : 2 ≤ m)
    (p : Equiv.Perm (Fin m)) :
    ((Equiv.permCongr (finCongr h) p).symm ⟨n - 2, by omega⟩).val =
      (p.symm ⟨m - 2, by omega⟩).val := by
  subst h; rw [permCongr_finCongr_rfl]

private lemma sepFlatLeftPred_iff_pattern {j l i n : ℕ} (hn : 0 < n) (π : PatternPerm)
    (hsz : π.size = n) :
    SepFlatLeftPred j l i n (permOfPattern π hsz) ↔
      π.IsSeparablePerm ∧ AvoidsPOP π.perm (flatTopPOP j) ∧
        AvoidsPOP π.perm (flatBotPOP l) ∧ rightOfMax π = i ∧ secondMaxLeft π := by
  rw [sepFlatLeftPred_def, sepFlatPred_def, isSeparablePerm_permOfPattern,
    avoidsPOP_permOfPattern, avoidsPOP_permOfPattern]
  have hmax : ((permOfPattern π hsz).symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val =
      (maxPos π).val :=
    val_maxPos_permCongr hsz π.size_pos π.perm
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, _, hpos, hleft⟩
    refine ⟨h1, h2, h3, ?_, fun h2π ↦ ?_⟩
    · have := (maxPos π).isLt; dsimp only [rightOfMax]; omega
    · have hl := Fin.lt_def.mp (hleft (by omega : 2 ≤ n))
      change ((Equiv.permCongr (finCongr hsz) π.perm).symm ⟨n - 2, _⟩).val < _ at hl
      rw [hmax, val_secondMaxPos_permCongr hsz h2π π.perm] at hl
      exact Fin.lt_def.mpr hl
  · rintro ⟨h1, h2, h3, hright, hleft⟩
    refine ⟨⟨h1, h2, h3⟩, hn, ?_, fun h2n ↦ ?_⟩
    · have := (maxPos π).isLt; dsimp only [rightOfMax] at hright; omega
    · have h2π : 2 ≤ π.size := by omega
      change ((Equiv.permCongr (finCongr hsz) π.perm).symm ⟨n - 2, _⟩).val < _
      rw [hmax, val_secondMaxPos_permCongr hsz h2π π.perm]
      exact Fin.lt_def.mp (hleft h2π)

private lemma val_maxPos_directSum (α β : PatternPerm) :
    (maxPos (α.directSum β)).val = α.size + (maxPos β).val := by
  have heq : maxPos (α.directSum β) =
      (Fin.natAdd α.size (maxPos β)).cast (PatternPerm.size_directSum α β).symm := by
    refine Equiv.symm_apply_eq _ |>.mpr (Fin.ext ?_)
    have hcast : (Fin.natAdd α.size (maxPos β)).cast (PatternPerm.size_directSum α β).symm =
        Fin.natAdd α.size (maxPos β) := rfl
    rw [hcast, PatternPerm.perm_directSum_natAdd]
    have hβ : (β.perm (maxPos β)).val = β.size - 1 :=
      congrArg Fin.val (β.perm.apply_symm_apply _)
    simp only [Fin.val_natAdd, hβ, PatternPerm.size_directSum]
    have := β.size_pos; omega
  rw [heq]; rfl

private lemma rightOfMax_directSum (α β : PatternPerm) :
    rightOfMax (α.directSum β) = rightOfMax β := by
  dsimp only [rightOfMax]
  rw [val_maxPos_directSum, PatternPerm.size_directSum]
  have := (maxPos β).isLt; omega

private lemma rightOfMax_appendTop (α : PatternPerm) : rightOfMax α.appendTop = 0 := by
  rw [← PatternPerm.directSum_perm1_eq_appendTop, rightOfMax_directSum, rightOfMax_perm1]

private lemma secondMaxLeft_appendTop (α : PatternPerm) : secondMaxLeft α.appendTop := by
  intro h2
  have hmax : (maxPos α.appendTop).val = α.size := by
    rw [← PatternPerm.directSum_perm1_eq_appendTop, val_maxPos_directSum, val_maxPos_perm1,
      add_zero]
  rw [Fin.lt_def, hmax]
  have hlt : (secondMaxPos α.appendTop h2).val < α.size + 1 :=
    PatternPerm.size_appendTop α ▸ (secondMaxPos α.appendTop h2).isLt
  refine lt_of_le_of_ne (by omega) fun heq ↦ ?_
  have heqFin : secondMaxPos α.appendTop h2 =
      (Fin.last α.size).cast (PatternPerm.size_appendTop α).symm :=
    Fin.ext (by simp [heq])
  have hv := congrArg (fun x ↦ (α.appendTop.perm x).val) heqFin
  have h1 : (α.appendTop.perm (secondMaxPos α.appendTop h2)).val = α.appendTop.size - 2 :=
    congrArg Fin.val (α.appendTop.perm.apply_symm_apply _)
  have hcast : (Fin.last α.size).cast (PatternPerm.size_appendTop α).symm = Fin.last α.size := rfl
  have hsz : α.appendTop.size = α.size + 1 := PatternPerm.size_appendTop α
  have hlast : (α.appendTop.perm (Fin.last α.size)).val = α.size :=
    congrArg Fin.val (PatternPerm.perm_appendTop_last α)
  rw [h1, hcast] at hv
  omega

end CompositionAlgebra

/-! ### 5. Series Extraction Helpers and Theorem 4.2 (`\eqref{eq:5.1}`--`\eqref{eq:5.4}`) -/

section StankovaSystem

private lemma coeff_C_mul_xInd_pow_mul (c : CoeffPoly) (k : ℕ) (f : StatSeries) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C c * xInd ^ k * f) =
      if k ≤ n then c * PowerSeries.coeff (n - k) f else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, xInd_def, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

private lemma coeff_C_mul_xInd_pow (c : CoeffPoly) (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C c * xInd ^ k) = if n = k then c else 0 := by
  rw [xInd_def, PowerSeries.coeff_C_mul_X_pow]

private lemma coeff_evalV1_sepFlatGF_sub_one {j l d : ℕ} (hj : 1 ≤ j) (hl : 1 ≤ l) :
    PowerSeries.coeff d (seriesEvalV1 (sepFlatGF j l) - 1) =
      if d = 0 then 0 else evalV1 (PowerSeries.coeff d (sepFlatGF j l)) := by
  rw [map_sub, seriesEvalV1_def, coeff_liftSeriesHom, PowerSeries.coeff_one]
  split_ifs with hd
  · subst hd
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_sepFlatGF hj hl, map_one, sub_self]
  · rw [sub_zero]

private lemma coeff_C_mul_xInd_pow_mul_sub {j l : ℕ} (hj : 1 ≤ j) (hl : 1 ≤ l)
    (c : CoeffPoly) (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C c * xInd ^ k * (seriesEvalV1 (sepFlatGF j l) - 1)) =
      if k < n then c * evalV1 (PowerSeries.coeff (n - k) (sepFlatGF j l)) else 0 := by
  rw [coeff_C_mul_xInd_pow_mul, coeff_evalV1_sepFlatGF_sub_one hj hl]
  by_cases hkn : k < n
  · rw [ite_eq_left hkn, ite_eq_left (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right hkn]
    split_ifs with h1 h2
    · simp
    · omega
    · rfl

private lemma card_filter_gt_self_lt {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    #{k : Fin n |
        σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < k ∧
        σ k < σ (σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)} =
      n - 1 - (σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val := by
  let k₀ := σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hfilter : Finset.univ.filter (fun k : Fin n ↦ k₀ < k ∧ σ k < σ k₀) =
      Finset.univ.filter (fun k : Fin n ↦ k₀ < k) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro hlt
    rw [σ.apply_symm_apply, Fin.lt_def]; dsimp
    have hne : (σ k).val ≠ n - 1 := fun heq ↦
      hlt.ne (σ.injective (Fin.ext (by
        have ha : (σ k₀).val = n - 1 := congrArg Fin.val (σ.apply_symm_apply _)
        omega)))
    have := (σ k).isLt; omega
  rw [hfilter]
  calc #{k : Fin n | k₀ < k}
      = #{r : Fin n | r.val < n - 1 - k₀.val} := by
        refine Finset.card_bij (fun k _ ↦ k.rev) (fun k hk ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun r hr ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_rev] at hk ⊢
          have := k.isLt; omega
        · refine ⟨r.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev r⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          rw [Fin.lt_def, Fin.val_rev]; have := r.isLt; omega
    _ = n - 1 - k₀.val := by
        conv_rhs => rw [← Fintype.card_fin (n - 1 - k₀.val), ← Finset.card_univ]
        refine Finset.card_bij
          (fun r hr ↦ (⟨r.val, (Finset.mem_filter.mp hr).2⟩ : Fin (n - 1 - k₀.val)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun a _ ↦ ⟨(⟨a.val, by have := a.isLt; omega⟩ : Fin n),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, Fin.ext rfl⟩)

/-- Equation `\eqref{eq:5.1}`: for `j ≥ 2` and `\ell ≥ 2`,
`F_{j,\ell} = 1 + \sum_{i=0}^{j-2} (f_{j,\ell,i} + g_{j,\ell,i})`. -/
theorem sepFlatGF_eq_one_add_sum {j l : ℕ} (hj : 2 ≤ j) (hl : 2 ≤ l) :
    sepFlatGF j l =
      1 + ∑ i ∈ Finset.Icc 0 (j - 2), (sepFlatLeftGF j l i + sepFlatRightGF j l i) := by
  classical
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, map_sum, sepFlatGF_def, coeff_permGF, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : ∀ i ∈ Finset.Icc 0 (j - 2),
        PowerSeries.coeff 0 (sepFlatLeftGF j l i + sepFlatRightGF j l i) = 0 := fun i _ ↦ by
      rw [map_add, sepFlatLeftGF_def, sepFlatRightGF_def, coeff_permGF, coeff_permGF]
      have hL : ∀ σ : Equiv.Perm (Fin 0), ¬ SepFlatLeftPred j l i 0 σ :=
        fun _ ⟨_, hn', _⟩ ↦ Nat.lt_irrefl 0 hn'
      have hR : ∀ σ : Equiv.Perm (Fin 0), ¬ SepFlatRightPred j l i 0 σ :=
        fun _ ⟨_, h2', _⟩ ↦ by omega
      simp [hL, hR]
    rw [Finset.sum_eq_zero hzero, ite_eq_left rfl, add_zero]
    have h1 : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by decide
    rw [h1, Finset.sum_singleton, ite_eq_left ⟨Equiv.Perm.isSeparablePerm_of_lt_four 1 (by decide),
      avoidsPOP_zero (by omega) _ _, avoidsPOP_zero (by omega) _ _⟩, statWeight_zero]
  · rw [ite_eq_right hn.ne', zero_add]
    have hcoeff : ∀ i, PowerSeries.coeff n (sepFlatLeftGF j l i + sepFlatRightGF j l i) =
        ∑ σ : Equiv.Perm (Fin n),
          ((if SepFlatLeftPred j l i n σ then statWeight σ else 0) +
           (if SepFlatRightPred j l i n σ then statWeight σ else 0)) := fun i ↦ by
      rw [map_add, sepFlatLeftGF_def, sepFlatRightGF_def, coeff_permGF, coeff_permGF,
        Finset.sum_add_distrib]
    simp_rw [hcoeff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : SepFlatPred j l n σ
    · rw [ite_eq_left hσ]
      let k₀ := σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      let i₀ := n - 1 - k₀.val
      have hi₀_mem : i₀ ∈ Finset.Icc 0 (j - 2) := by
        have htop := (avoidsPOP_flatTopPOP_iff_card hj σ).mp hσ.2.1 k₀
        rw [card_filter_gt_self_lt hn σ] at htop
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, htop⟩
      rw [Finset.sum_eq_single i₀]
      · have hpos : k₀.val + 1 + i₀ = n := by have := k₀.isLt; omega
        by_cases hn2 : 2 ≤ n
        · have hne : σ.symm ⟨n - 2, by omega⟩ ≠ k₀ := fun heq ↦ by
            have := congrArg (fun x ↦ (σ x).val) heq
            simp only [k₀, Equiv.apply_symm_apply] at this; omega
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hL : SepFlatLeftPred j l i₀ n σ := ⟨hσ, hn, hpos, fun _ ↦ hlt⟩
            have hR : ¬ SepFlatRightPred j l i₀ n σ := fun ⟨_, _, _, hr⟩ ↦ lt_asymm hlt hr
            rw [ite_eq_left hL, ite_eq_right hR, add_zero]
          · have hL : ¬ SepFlatLeftPred j l i₀ n σ := fun ⟨_, _, _, hl'⟩ ↦ lt_asymm hgt (hl' hn2)
            have hR : SepFlatRightPred j l i₀ n σ := ⟨hσ, hn2, hpos, hgt⟩
            rw [ite_eq_right hL, ite_eq_left hR, zero_add]
        · have hL : SepFlatLeftPred j l i₀ n σ := ⟨hσ, hn, hpos, fun h2 ↦ absurd h2 hn2⟩
          have hR : ¬ SepFlatRightPred j l i₀ n σ := fun ⟨_, h2, _⟩ ↦ hn2 h2
          rw [ite_eq_left hL, ite_eq_right hR, add_zero]
      · intro i _ hne
        have hL : ¬ SepFlatLeftPred j l i n σ := fun ⟨_, _, hpos, _⟩ ↦ hne (by omega)
        have hR : ¬ SepFlatRightPred j l i n σ := fun ⟨_, _, hpos, _⟩ ↦ hne (by omega)
        rw [ite_eq_right hL, ite_eq_right hR, add_zero]
      · intro hnot; exact absurd hi₀_mem hnot
    · rw [ite_eq_right hσ]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hL : ¬ SepFlatLeftPred j l i n σ := fun h ↦ hσ h.1
      have hR : ¬ SepFlatRightPred j l i n σ := fun h ↦ hσ h.1
      rw [ite_eq_right hL, ite_eq_right hR, add_zero]

/-- Initial condition `\eqref{eq:5.4}`: `g_{j,\ell,0} = 0`. -/
theorem sepFlatRightGF_zero (j l : ℕ) : sepFlatRightGF j l 0 = 0 := by
  classical
  refine PowerSeries.ext fun n ↦ ?_
  rw [sepFlatRightGF_def, coeff_permGF, map_zero]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  refine ite_eq_right fun ⟨_, h2, hpos, hlt⟩ ↦ ?_
  have := (σ.symm ⟨n - 2, by omega⟩).isLt
  have : (σ.symm ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩).val <
      (σ.symm ⟨n - 2, by omega⟩).val := hlt
  omega

/-- Initial condition `\eqref{eq:5.4}`:
`f_{j,\ell,0} = uvstx + puvtx(F_{j,\ell}(x,p,q,u,1,s,t) - 1)` for `j, \ell ≥ 2`. -/
theorem sepFlatLeftGF_zero {j l : ℕ} (hj : 2 ≤ j) (hl : 2 ≤ l) :
    sepFlatLeftGF j l 0 =
      PowerSeries.C (varU * varV * varS * varT) * xInd +
      PowerSeries.C (varP * varU * varV * varT) * xInd * (seriesEvalV1 (sepFlatGF j l) - 1) := by
  classical
  refine PowerSeries.ext fun n ↦ ?_
  rw [sepFlatLeftGF_def, coeff_permGF, map_add, ← pow_one xInd,
    coeff_C_mul_xInd_pow_mul_sub (by omega) (by omega), coeff_C_mul_xInd_pow]
  rcases n with _ | _ | m
  · have hno : ∀ σ : Equiv.Perm (Fin 0), ¬ SepFlatLeftPred j l 0 0 σ :=
      fun _ ⟨_, hn, _⟩ ↦ Nat.lt_irrefl 0 hn
    simp [hno]
  · simp only [↓reduceIte, Nat.lt_irrefl, add_zero]
    have hU : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by decide
    have h1 : SepFlatLeftPred j l 0 1 1 :=
      ⟨⟨isSeparablePerm_one 1, avoidsPOP_of_lt _ _ (by omega), avoidsPOP_of_lt _ _ (by omega)⟩,
        Nat.one_pos, rfl, fun h2 ↦ by omega⟩
    rw [hU, Finset.sum_singleton, ite_eq_left h1, statWeight_one_pos Nat.one_pos]
    simp
  · rw [ite_eq_right (by omega : m + 2 ≠ 1), zero_add, ite_eq_left (by omega : 1 < m + 2)]
    rw [show m + 2 - 1 = m + 1 by omega, ← Finset.sum_filter, sepFlatGF_def, coeff_permGF_filter,
      map_sum, Finset.mul_sum]
    have hfixOf : ∀ {σ : Equiv.Perm (Fin (m + 2))},
        SepFlatLeftPred j l 0 (m + 2) σ →
        (PatternPerm.ofPerm (Nat.succ_pos _) σ).perm
          ⟨(PatternPerm.ofPerm (Nat.succ_pos _) σ).size - 1,
            Nat.sub_lt (PatternPerm.ofPerm (Nat.succ_pos _) σ).size_pos Nat.one_pos⟩ =
          ⟨(PatternPerm.ofPerm (Nat.succ_pos _) σ).size - 1,
            Nat.sub_lt (PatternPerm.ofPerm (Nat.succ_pos _) σ).size_pos Nat.one_pos⟩ := by
      intro σ hL
      obtain ⟨_, hpos, _⟩ := hL.2
      have hpos' : (σ.symm ⟨m + 1, by omega⟩).val + 1 + 0 = m + 2 := by simpa using hpos
      have heq : σ.symm ⟨m + 1, by omega⟩ = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      exact Fin.ext (congrArg Fin.val ((Equiv.symm_apply_eq σ).mp heq)).symm
    have hgt1 : ∀ σ : Equiv.Perm (Fin (m + 2)),
        1 < (PatternPerm.ofPerm (Nat.succ_pos (m + 1)) σ).size :=
      fun _ ↦ Nat.succ_lt_succ (Nat.succ_pos m)
    let mapDrop (σ : Equiv.Perm (Fin (m + 2))) (hσ : SepFlatLeftPred j l 0 (m + 2) σ) :
        Equiv.Perm (Fin (m + 1)) :=
      permOfPattern ((PatternPerm.ofPerm (Nat.succ_pos _) σ).dropTop (hgt1 σ) (hfixOf hσ)) rfl
    refine Finset.sum_bij
      (fun σ hσ ↦ mapDrop σ (Finset.mem_filter.mp hσ).2)
      (fun σ hσ ↦ ?_) (fun σ₁ hσ₁ σ₂ hσ₂ heq ↦ ?_) (fun τ hτ ↦ ?_) (fun σ hσ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      let π := PatternPerm.ofPerm (Nat.succ_pos _) σ
      let τ := π.dropTop (hgt1 σ) (hfixOf hσ)
      have hτπ : τ.appendTop = π := PatternPerm.appendTop_dropTop π (hgt1 σ) (hfixOf hσ)
      have hsep : τ.IsSeparablePerm := by
        have hp : π.IsSeparablePerm := (PatternPerm.isSeparablePerm_iff_perm π).mpr hσ.1.1
        rw [← hτπ, ← PatternPerm.directSum_perm1_eq_appendTop,
          PatternPerm.isSeparablePerm_directSum_iff] at hp
        exact hp.1
      have htop : AvoidsPOP τ.perm (flatTopPOP j) := by
        have hp : AvoidsPOP π.perm (flatTopPOP j) := hσ.1.2.1
        rw [← hτπ, ← PatternPerm.directSum_perm1_eq_appendTop,
          avoidsPOP_perm_directSum_flatTopPOP_iff _ _ hj] at hp
        exact hp.1
      have hbot : AvoidsPOP τ.perm (flatBotPOP l) := by
        have hp : AvoidsPOP π.perm (flatBotPOP l) := hσ.1.2.2
        rw [← hτπ, ← PatternPerm.directSum_perm1_eq_appendTop,
          avoidsPOP_perm_directSum_flatBotPOP_iff _ _ hl] at hp
        exact hp.1
      exact ⟨(isSeparablePerm_permOfPattern τ (rfl : τ.size = m + 1)).mpr hsep,
        (avoidsPOP_permOfPattern τ (rfl : τ.size = m + 1) _).mpr htop,
        (avoidsPOP_permOfPattern τ (rfl : τ.size = m + 1) _).mpr hbot⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ₁ hσ₂
      have hd : (PatternPerm.ofPerm (Nat.succ_pos _) σ₁).dropTop (hgt1 σ₁) (hfixOf hσ₁) =
          (PatternPerm.ofPerm (Nat.succ_pos _) σ₂).dropTop (hgt1 σ₂) (hfixOf hσ₂) :=
        permOfPattern_injective (Nat.succ_pos m) rfl rfl heq
      have ha := congrArg PatternPerm.appendTop hd
      rw [PatternPerm.appendTop_dropTop, PatternPerm.appendTop_dropTop] at ha
      exact PatternPerm.ofPerm_injective (Nat.succ_pos _) ha
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      let ρ := (PatternPerm.ofPerm (Nat.succ_pos m) τ).appendTop
      have hρsz : ρ.size = m + 2 := by simp [ρ, PatternPerm.size_appendTop]
      have hmem : SepFlatLeftPred j l 0 (m + 2) (permOfPattern ρ hρsz) := by
        rw [sepFlatLeftPred_iff_pattern (Nat.succ_pos _) ρ hρsz]
        refine ⟨?_, ?_, ?_, rightOfMax_appendTop _, secondMaxLeft_appendTop _⟩
        · dsimp only [ρ]
          rw [← PatternPerm.directSum_perm1_eq_appendTop, PatternPerm.isSeparablePerm_directSum_iff]
          exact ⟨(PatternPerm.isSeparablePerm_iff_perm _).mpr hτ.1, by decide⟩
        · dsimp only [ρ]
          rw [← PatternPerm.directSum_perm1_eq_appendTop,
            avoidsPOP_perm_directSum_flatTopPOP_iff _ _ hj]
          exact ⟨hτ.2.1, avoidsPOP_of_lt _ _ (by simp; omega)⟩
        · dsimp only [ρ]
          rw [← PatternPerm.directSum_perm1_eq_appendTop,
            avoidsPOP_perm_directSum_flatBotPOP_iff _ _ hl]
          exact ⟨hτ.2.2, avoidsPOP_of_lt _ _ (by simp; omega)⟩
      refine ⟨permOfPattern ρ hρsz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, ?_⟩
      refine PatternPerm.ofPerm_injective (Nat.succ_pos m) ?_
      have hdrop : PatternPerm.ofPerm (Nat.succ_pos m) (mapDrop (permOfPattern ρ hρsz) hmem) =
          (PatternPerm.ofPerm (Nat.succ_pos (m + 1)) (permOfPattern ρ hρsz)).dropTop
            (hgt1 _) (hfixOf hmem) :=
        ofPerm_permOfPattern (Nat.succ_pos m) _ (rfl : _ = m + 1)
      rw [hdrop]
      apply PatternPerm.appendTop_injective
      rw [PatternPerm.appendTop_dropTop]
      exact ofPerm_permOfPattern (Nat.succ_pos _) ρ hρsz
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      let π := PatternPerm.ofPerm (Nat.succ_pos _) σ
      let τ := π.dropTop (hgt1 σ) (hfixOf hσ)
      have hτπ : τ.appendTop = π := PatternPerm.appendTop_dropTop π (hgt1 σ) (hfixOf hσ)
      change statWeight σ = varP * varU * varV * varT * evalV1 (statWeight (permOfPattern τ rfl))
      rw [statWeight_permOfPattern]
      have hσπ : statWeight σ = statWeight π.perm := rfl
      rw [hσπ, ← hτπ, statWeight_perm_appendTop]

/-- Cleared-denominator identity for `f_{2,2,0}` in `\eqref{eq:5.4}`:
`(1 - putx) f_{2,2,0} = uvstx`. -/
theorem sepFlatLeftGF_two_two_zero_mul_one_sub :
    (1 - PowerSeries.C (varP * varU * varT) * xInd) * sepFlatLeftGF 2 2 0 =
      PowerSeries.C (varU * varV * varS * varT) * xInd := by
  have h51 := sepFlatGF_eq_one_add_sum (j := 2) (l := 2) le_rfl le_rfl
  rw [show Finset.Icc 0 (2 - 2) = {0} from rfl, Finset.sum_singleton, sepFlatRightGF_zero,
    add_zero, sepFlatGF_two_left le_rfl] at h51
  have hf : sepFlatLeftGF 2 2 0 = idPermSeries - 1 := by
    rw [h51, add_sub_cancel_left]
  rw [hf, mul_sub, mul_one, idPermSeries_mul_one_sub]
  ring

/-- Explicit rational formula for `f_{2,2,0}` in `\eqref{eq:5.4}`. -/
theorem sepFlatLeftGF_two_two_zero :
    sepFlatLeftGF 2 2 0 =
      PowerSeries.C (varU * varV * varS * varT) * xInd *
        PowerSeries.invOfUnit (1 - PowerSeries.C (varP * varU * varT) * xInd) 1 := by
  refine (eq_mul_invOfUnit_one_iff (by simp [xInd_def])).mpr
    sepFlatLeftGF_two_two_zero_mul_one_sub

end StankovaSystem

end Papers.arxiv_2603_03474
