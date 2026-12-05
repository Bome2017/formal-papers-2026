module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Macias Marques, Chris McDaniel,
   Alexandra Seceleanu, "Corrigendum to "Higher Lorentzian polynomials,...in codimension two"
   [International Mathematics Research Notices, Volume 2025, Issue 13, July 2025,
   arXiv:2208.05653]", arXiv:2602.09976 (v1), https://arxiv.org/abs/2602.09976. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09976.AlphaExpansion
public import Papers.arxiv_2602_09976.Basic
public import Papers.arxiv_2602_09976.HodgeRiemann
public import Papers.arxiv_2602_09976.MixedHessians
public import Papers.arxiv_2602_09976.Perturbations
public import Papers.arxiv_2602_09976.ToeplitzFundamentals

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Main Theorems: Higher Lorentzian Polynomials and Totally Nonnegative Toeplitz Matrices

Formalization of Theorems 1.1 and 1.2,
Sections 5–7 (`\label{thm:Lorentzian21}`, Remark `\label{rem:STNN}`,
Remark `\label{rem:Whitney2}`, and Section 7 `\label{sec:Other}`), together with explicit
counterexamples for source discrepancies and non-degenerate intended-domain witnesses, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_09976.isStronglyTotallyNonneg_of_isILorentzian`,
  `Papers.arxiv_2602_09976.satisfiesMixedHRR_stdOpenCone_of_isStronglyTotallyNonneg`,
  `Papers.arxiv_2602_09976.isILorentzian_of_satisfiesMixedHRR_stdOpenCone`,
  `Papers.arxiv_2602_09976.theorem_1_1`,
  `Papers.arxiv_2602_09976.isILorentzian_iff_isStronglyTotallyNonneg`,
  `Papers.arxiv_2602_09976.isStronglyTotallyNonneg_iff_satisfiesMixedHRR_stdOpenCone`,
  `Papers.arxiv_2602_09976.isILorentzian_iff_satisfiesMixedHRR_stdOpenCone`:
  equivalence of $i$-Lorentzianity, strong total nonnegativity of $\phi^i_d(F)$, and mixed
  Hodge–Riemann relations on $U$
* `Papers.arxiv_2602_09976.satisfiesMixedHRR_stdOpenCone_of_isTotallyNonnegRect`,
  `Papers.arxiv_2602_09976.isStronglyTotallyNonneg_of_isTotallyNonnegRect`,
  `Papers.arxiv_2602_09976.isTotallyNonnegRect_toeplitzMat_iff_isStronglyTotallyNonneg`,
  `Papers.arxiv_2602_09976.theorem_1_2`:
  total nonnegativity of $\phi^i_d(F)$ implies mixed $\mathrm{HRR}_i$ on $U$ and strong total
  nonnegativity
* `Papers.arxiv_2602_09976.isILorentzian_iff_exists_tendsto_isTotallyPositive_toeplitzMat`,
  `isTotallyNonnegRect_toeplitzMat_iff_exists_tendsto_isTotallyPositive_toeplitzMat`: closure
  characterization of $i$-Lorentzian forms and totally nonnegative
  Toeplitz matrices via totally positive limits
* `Papers.arxiv_2602_09976.isILorentzian_of_le`,
  `Papers.arxiv_2602_09976.isILorentzian_half_iff_forall`,
  `Papers.arxiv_2602_09976.isTotallyNonnegRect_toeplitzMat_of_le`,
  `Papers.arxiv_2602_09976.isILorentzian_half_of_biInfToeplitz_nonneg`,
  `Papers.arxiv_2602_09976.isILorentzian_half_of_sperner_pred`,
  `Papers.arxiv_2602_09976.isTotallyNonnegRect_half_of_sperner_pred`:
  descending inclusion $L(i+1)_d \subseteq L(i)_d$, normally stable inclusion, and Sperner
  plateau propagation
* `Papers.arxiv_2602_09976.counterexample_thm_Lorentzian21_negCone`,
  `Papers.arxiv_2602_09976.counterexample_mms_thm421_p25_3a`,
  `Papers.arxiv_2602_09976.counterexample_mms_thm421_p26_3b`: explicit counterexamples for
  Theorem 5.1's open-cone typo and Section 7
* `Papers.arxiv_2602_09976.strictly_2_lorentzian_witness`,
  `Papers.arxiv_2602_09976.boundary_2_lorentzian_witness`: non-degenerate degree-$4$ witnesses

## Source correspondence

* `arXiv:2602.09976v1` (`20260205LorentzianErratav12.tex`, Theorems `\label{thm:Lorentzian2}`,
  Remark `\label{rem:STNN}`, Section 5 `\label{sec:Theorem1}`, Section 6
  `\label{sec:Theorem2}`, Remark `\label{rem:Whitney2}`, Section 7 `\label{sec:Other}`).
  In the Section 6 induction step (lines 927–930, 960), when $d = 2i$ is even,
  $i > \lfloor (d - 1)/2 \rfloor$ exceeds the Theorem 1.1 order bound for $x \circ F$ and
  $y \circ F$; `theorem_1_2_ind` applies the induction hypothesis at order
  $i' = \min(i, \lfloor (d - 1)/2 \rfloor)$ (covering all $j < i$, while $j = i$ is proved
  directly without derivatives).

## Formalization Notes

* In Theorem 5.1 (`20260205LorentzianErratav12.tex`, line 816),
  the open cone is printed with $(a, b) \in \mathbb{R}^2_{<0}$ instead of $\mathbb{R}^2_{>0}$;
  see `counterexample_thm_Lorentzian21_negCone` ($F = X + Y$).
-/

public section

namespace Papers.arxiv_2602_09976

open MvPolynomial Finset Matrix

/-! ### 1. Proof of Theorem 1.1 -/

/-- `(1) => (2)` of Theorem 1.1: every $i$-Lorentzian homogeneous $d$-form
($i \le \lfloor d/2 \rfloor$) has strongly totally nonnegative Toeplitz matrix $\phi^i_d(F)$. -/
theorem isStronglyTotallyNonneg_of_isILorentzian {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hi : i ≤ d / 2) (hLor : IsILorentzian d i F) : IsStronglyTotallyNonneg d i F := by
  obtain ⟨hF, Fn, hFn_strict, hlim⟩ := (isILorentzian_def d i F).mp hLor
  have hFn_hom : ∀ n, (Fn n).IsHomogeneous d :=
    fun n ↦ ((isStrictlyILorentzian_def d i (Fn n)).mp (hFn_strict n)).1
  refine isStronglyTotallyNonneg_of_tendsto hFn_hom hF hlim fun n ↦ ?_
  have hTP := (isStrictlyILorentzian_iff_isTotallyPositive_toeplitzMat
    (hFn_hom n) hi).mp (hFn_strict n)
  exact ((isTotallyPositive_toeplitzMat_iff_isStronglyTotallyPositive
    (Fn n) hi).mp hTP).isStronglyTotallyNonneg

/-- `(2) => (3)` of Theorem 1.1: if $\phi^i_d(F)$ is strongly totally nonnegative
($i \le \lfloor d/2 \rfloor$), then $A_F$ satisfies $\mathrm{HRR}_i$ on the open positive cone
$U$. -/
theorem satisfiesMixedHRR_stdOpenCone_of_isStronglyTotallyNonneg {d i : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) (hi : i ≤ d / 2)
    (hSTN : IsStronglyTotallyNonneg d i F) :
    SatisfiesMixedHRR d i F stdOpenCone := by
  rw [satisfiesMixedHRR_stdOpenCone_iff hF hi]
  intro j hj hjs x y hxy
  have hTN_j := (isStronglyTotallyNonneg_def d i F).mp hSTN j hj
  have hrank : (toeplitzMat d j F).rank = j + 1 := by
    rw [rank_toeplitzMat_eq_min_spernerNumber hF (hj.trans hi)]
    omega
  exact det_permutedMixedHessian_pos_of_isTotallyNonnegRect_of_rank_eq
    (by omega) hTN_j hrank hxy

private lemma isILorentzian_of_satisfiesMixedHRR_aux (d i k : ℕ) (hi : i ≤ d / 2) :
    ∀ F : MvPolynomial (Fin 2) ℝ,
      F.IsHomogeneous d → SatisfiesMixedHRR d i F stdOpenCone →
      d / 2 + 1 - spernerNumber d F ≤ k → IsILorentzian d i F := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro F hF hHR hk
    by_cases hbase : i + 1 ≤ spernerNumber d F
    · let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
      have ht_pos : ∀ n, 0 < t n := fun n ↦ by dsimp [t]; positivity
      have ht_lt : ∀ n, t n < 1 := fun n ↦ by
        dsimp [t]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have ht_sq_ne : ∀ n, (t n) ^ 2 ≠ 1 := fun n ↦ by
        have h0 := ht_pos n; have h1 := ht_lt n; nlinarith
      have ht_lim : Filter.Tendsto t Filter.atTop (nhds 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat :
            Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0)).comp
          (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ by dsimp [t]; push_cast; ring
      refine (isILorentzian_def d i F).mpr ⟨hF, fun n ↦ coneContract (t n) F, fun n ↦ ?_,
        fun m ↦ tendsto_coeff_coneContract ht_lim F m⟩
      rw [isStrictlyILorentzian_iff_satisfiesMixedHRR_stdClosedCone
        (isHomogeneous_coneContract (t n) hF) hi]
      refine ⟨satisfiesMixedHRR_stdClosedCone_coneContract (ht_pos n) (ht_lt n) hHR, ?_⟩
      rw [spernerNumber_coneContract (ht_sq_ne n) F]
      omega
    · have hs_le : spernerNumber d F ≤ i := by omega
      by_cases hs0 : spernerNumber d F = 0
      · obtain rfl : F = 0 := spernerNumber_eq_zero_iff.mp hs0
        let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
        have hu_pos : ∀ n, 0 < u n := fun n ↦ by dsimp [u]; positivity
        have hHn_lor : ∀ n, IsILorentzian d i (spernerPerturb d 0 (u n) 0) := fun n ↦ by
          obtain ⟨hH_hom, hH_sp, _, _, hH_det⟩ := spernerPerturb_zero_sperner d (hu_pos n)
          have hH_HR : SatisfiesMixedHRR d i (spernerPerturb d 0 (u n) 0) stdOpenCone := by
            rw [satisfiesMixedHRR_stdOpenCone_iff hH_hom hi]
            intro j _ hj_sp x y hxy
            obtain rfl : j = 0 := by omega
            exact hH_det x y hxy
          have hgap : d / 2 + 1 - spernerNumber d (spernerPerturb d 0 (u n) 0) < k := by
            rw [hH_sp]
            rw [spernerNumber_eq_zero_iff.mpr rfl] at hk
            omega
          exact ih _ hgap _ hH_hom hH_HR le_rfl
        exact isILorentzian_of_tendsto (isHomogeneous_zero _ _ _) hHn_lor fun m ↦
          tendsto_coeff_spernerPerturb d 0 tendsto_one_div_add_atTop_nhds_zero_nat
            (fun _ ↦ tendsto_const_nhds) m
      · have hs1 : 1 ≤ spernerNumber d F := Nat.pos_of_ne_zero hs0
        set s : ℕ := spernerNumber d F
        let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
        have ht_pos : ∀ n, 0 < t n := fun n ↦ by dsimp [t]; positivity
        have ht_lt : ∀ n, t n < 1 := fun n ↦ by
          dsimp [t]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have ht_sq_ne : ∀ n, (t n) ^ 2 ≠ 1 := fun n ↦ by
          have h0 := ht_pos n; have h1 := ht_lt n; nlinarith
        have ht_lim : Filter.Tendsto t Filter.atTop (nhds 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat :
              Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0)).comp
            (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ by dsimp [t]; push_cast; ring
        let G : ℕ → MvPolynomial (Fin 2) ℝ := fun n ↦ coneContract (t n) F
        have hG_hom : ∀ n, (G n).IsHomogeneous d :=
          fun n ↦ isHomogeneous_coneContract (t n) hF
        have hG_sp : ∀ n, spernerNumber d (G n) = s :=
          fun n ↦ spernerNumber_coneContract (ht_sq_ne n) F
        have hG_TP : ∀ n, (toeplitzMat d (s - 1) (G n)).IsTotallyPositive := fun n ↦ by
          rw [← isStrictlyILorentzian_iff_isTotallyPositive_toeplitzMat (hG_hom n) (by omega),
            isStrictlyILorentzian_iff_satisfiesMixedHRR_stdClosedCone (hG_hom n) (by omega)]
          refine ⟨(satisfiesMixedHRR_stdClosedCone_coneContract (ht_pos n) (ht_lt n) hHR).mono_deg
            (by omega), ?_⟩
          rw [hG_sp n]; omega
        have hδ : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, 0 < u → u < δ →
            (spernerPerturb d s u (G n)).IsHomogeneous d ∧
            spernerNumber d (spernerPerturb d s u (G n)) = s + 1 ∧
            ∀ j ≤ s, ∀ x y : Fin (d - 2 * j) → ℝ, (∀ r, 0 < x r ∧ 0 < y r) →
              0 < (permutedMixedHessian d j (spernerPerturb d s u (G n)) x y).det :=
          fun n ↦ exists_spernerPerturb_pos (hG_hom n) hs1 (hs_le.trans hi) (hG_sp n) (hG_TP n)
        choose δ hδ_pos hδ_prop using hδ
        let u : ℕ → ℝ := fun n ↦ min (δ n / 2) (1 / ((n : ℝ) + 1))
        have hu_pos : ∀ n, 0 < u n := fun n ↦ lt_min (half_pos (hδ_pos n)) (by positivity)
        have hu_lt : ∀ n, u n < δ n :=
          fun n ↦ (min_le_left _ _).trans_lt (half_lt_self (hδ_pos n))
        have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) :=
          squeeze_zero (fun n ↦ (hu_pos n).le) (fun n ↦ min_le_right _ _)
            tendsto_one_div_add_atTop_nhds_zero_nat
        have hHn_lor : ∀ n, IsILorentzian d i (spernerPerturb d s (u n) (G n)) := fun n ↦ by
          obtain ⟨hH_hom, hH_sp, hH_det⟩ := hδ_prop n (u n) (hu_pos n) (hu_lt n)
          have hH_HR : SatisfiesMixedHRR d i (spernerPerturb d s (u n) (G n)) stdOpenCone := by
            rw [satisfiesMixedHRR_stdOpenCone_iff hH_hom hi]
            intro j _ hj_sp x y hxy
            exact hH_det j (by omega) x y hxy
          have hgap : d / 2 + 1 - spernerNumber d (spernerPerturb d s (u n) (G n)) < k := by
            rw [hH_sp]; have := spernerNumber_le_half_add_one hF; omega
          exact ih _ hgap _ hH_hom hH_HR le_rfl
        exact isILorentzian_of_tendsto hF hHn_lor
          (tendsto_coeff_spernerPerturb d s hu_lim (tendsto_coeff_coneContract ht_lim F))

/-- `(3) => (1)` of Theorem 1.1: if $A_F$ satisfies $\mathrm{HRR}_i$ on the open positive cone $U$
($i \le \lfloor d/2 \rfloor$), then $F$ is $i$-Lorentzian. -/
theorem isILorentzian_of_satisfiesMixedHRR_stdOpenCone {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hi : i ≤ d / 2)
    (hHR : SatisfiesMixedHRR d i F stdOpenCone) :
    IsILorentzian d i F :=
  isILorentzian_of_satisfiesMixedHRR_aux d i (d / 2 + 1 - spernerNumber d F) hi F hF hHR le_rfl

/-- **Theorem 1.1**: for any homogeneous
$d$-form $F$ and $0 \le i \le \lfloor d/2 \rfloor$, being $i$-Lorentzian, having strongly totally
nonnegative Toeplitz matrix $\phi^i_d(F)$, and satisfying $\mathrm{HRR}_i$ on $U$ are equivalent. -/
theorem theorem_1_1 {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d)
    (hi : i ≤ d / 2) :
    (IsILorentzian d i F ↔ IsStronglyTotallyNonneg d i F) ∧
    (IsStronglyTotallyNonneg d i F ↔ SatisfiesMixedHRR d i F stdOpenCone) ∧
    (IsILorentzian d i F ↔ SatisfiesMixedHRR d i F stdOpenCone) := by
  have h12 : IsILorentzian d i F → IsStronglyTotallyNonneg d i F :=
    isStronglyTotallyNonneg_of_isILorentzian hi
  have h23 : IsStronglyTotallyNonneg d i F → SatisfiesMixedHRR d i F stdOpenCone :=
    satisfiesMixedHRR_stdOpenCone_of_isStronglyTotallyNonneg hF hi
  have h31 : SatisfiesMixedHRR d i F stdOpenCone → IsILorentzian d i F :=
    isILorentzian_of_satisfiesMixedHRR_stdOpenCone hF hi
  exact ⟨⟨h12, fun h ↦ h31 (h23 h)⟩, ⟨h23, fun h ↦ h12 (h31 h)⟩, ⟨fun h ↦ h23 (h12 h), h31⟩⟩

/-- Equivalence between $i$-Lorentzianity and strong total nonnegativity of $\phi^i_d(F)$. -/
theorem isILorentzian_iff_isStronglyTotallyNonneg {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hi : i ≤ d / 2) :
    IsILorentzian d i F ↔ IsStronglyTotallyNonneg d i F :=
  (theorem_1_1 hF hi).1

/-- Equivalence between strong total nonnegativity of $\phi^i_d(F)$ and $\mathrm{HRR}_i$ on $U$. -/
theorem isStronglyTotallyNonneg_iff_satisfiesMixedHRR_stdOpenCone {d i : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) (hi : i ≤ d / 2) :
    IsStronglyTotallyNonneg d i F ↔ SatisfiesMixedHRR d i F stdOpenCone :=
  (theorem_1_1 hF hi).2.1

/-- Equivalence between $i$-Lorentzianity and $\mathrm{HRR}_i$ on $U$. -/
theorem isILorentzian_iff_satisfiesMixedHRR_stdOpenCone {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hi : i ≤ d / 2) :
    IsILorentzian d i F ↔ SatisfiesMixedHRR d i F stdOpenCone :=
  (theorem_1_1 hF hi).2.2

/-- Counterexample to the printed $\mathbb{R}^2_{<0}$ open-cone typo in Theorem 5.1
(`\label{thm:Lorentzian21}`, line 816): $F = X + Y$ ($d = 1, i = 0$) is $0$-Lorentzian and has
strongly totally nonnegative Toeplitz matrix $\phi^0_1(F)$, yet $A_F$ fails $\mathrm{HRR}_0$ on
$\{ ax + by \mid (a, b) \in \mathbb{R}^2_{<0} \}$. -/
theorem counterexample_thm_Lorentzian21_negCone :
    let F : MvPolynomial (Fin 2) ℝ := X 0 + X 1
    let negCone : Set (MvPolynomial (Fin 2) ℝ) :=
      {ℓ | ∃ a b : ℝ, a < 0 ∧ b < 0 ∧ ℓ = C a * X 0 + C b * X 1}
    F.IsHomogeneous 1 ∧
      IsILorentzian 1 0 F ∧
      IsStronglyTotallyNonneg 1 0 F ∧
      ¬ SatisfiesMixedHRR 1 0 F negCone := by
  intro F negCone
  have hF_hom : F.IsHomogeneous 1 := (isHomogeneous_X ℝ 0).add (isHomogeneous_X ℝ 1)
  have hStrict : IsStrictlyILorentzian 1 0 F := by
    rw [isStrictlyILorentzian_def]
    refine ⟨hF_hom, fun j hj a ha ↦ ?_⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    rw [Matrix.det_fin_one, Matrix.exchangeMatrix_mul, Matrix.submatrix_apply, id_eq,
      derivHessian_apply, Fin.rev_zero]
    simp only [monomBasis_def, Fin.val_last, Fin.val_zero, Nat.sub_zero, pow_zero, mul_one]
    have ha1 : a = 0 ∨ a = 1 := by omega
    rcases ha1 with rfl | rfl
    · have h1 : (X 0 ^ 0 * X 1 ^ (1 - 2 * 0 - 0) : MvPolynomial (Fin 2) ℝ) = X 1 := by simp
      rw [h1, map_add, diffOp_X, Derivation.coeFn_coe,
        pderiv_X_of_ne (by decide), pderiv_X_self, zero_add, map_one]
      norm_num
    · have h0 : (X 0 ^ 1 * X 1 ^ (1 - 2 * 0 - 1) : MvPolynomial (Fin 2) ℝ) = X 0 := by simp
      rw [h0, map_add, diffOp_X, Derivation.coeFn_coe,
        pderiv_X_self, pderiv_X_of_ne (by decide), add_zero, map_one]
      norm_num
  have hLor : IsILorentzian 1 0 F := hStrict.isILorentzian
  have hSTN : IsStronglyTotallyNonneg 1 0 F :=
    isStronglyTotallyNonneg_of_isILorentzian (Nat.zero_le _) hLor
  refine ⟨hF_hom, hLor, hSTN, fun hHR ↦ ?_⟩
  let ℓ₀ : MvPolynomial (Fin 2) ℝ := C (-1 : ℝ) * X 0 + C (-1 : ℝ) * X 1
  have hℓ₀ : ℓ₀ ∈ negCone := ⟨-1, -1, by norm_num, by norm_num, rfl⟩
  have h1_mem : apolarMk F 1 ∈ apolarPiece F 0 :=
    mem_apolarPiece_iff.mpr ⟨1, isHomogeneous_one (Fin 2) ℝ, rfl⟩
  have h1_ne : apolarMk F 1 ≠ 0 := fun h0 ↦ by
    rw [apolarMk_eq_zero_iff, map_one, one_apply_eq_self] at h0
    have hev := congrArg (MvPolynomial.eval ![1, 0]) h0
    simp [F] at hev
  have hprim : apolarMk F (ℓ₀ * ∏ s : Fin (1 - 2 * 0), ℓ₀) * apolarMk F 1 = 0 := by
    rw [← map_mul, apolarMk_eq_zero_iff]
    refine diffOp_eq_zero_of_lt (a := 2) ?_ hF_hom (by omega)
    have hℓ₀_hom : ℓ₀.IsHomogeneous 1 :=
      ((isHomogeneous_C (Fin 2) (-1 : ℝ)).mul (isHomogeneous_X ℝ 0)).add
        ((isHomogeneous_C (Fin 2) (-1 : ℝ)).mul (isHomogeneous_X ℝ 1))
    have hp_hom := IsHomogeneous.prod (Finset.univ : Finset (Fin (1 - 2 * 0)))
      (fun _ ↦ ℓ₀) (fun _ ↦ 1) (fun _ _ ↦ hℓ₀_hom)
    simpa using (hℓ₀_hom.mul hp_hom).mul (isHomogeneous_one (Fin 2) ℝ)
  have hpos := (satisfiesMixedHRR_def 1 0 F negCone).mp hHR 0 le_rfl ℓ₀ (fun _ ↦ ℓ₀) hℓ₀
    (fun _ ↦ hℓ₀) (apolarMk F 1) h1_mem hprim h1_ne
  have hval : (-1 : ℝ) ^ 0 * apolarTrace F (apolarMk F (∏ _ : Fin (1 - 2 * 0), ℓ₀) *
      apolarMk F 1 * apolarMk F 1) = -2 := by
    rw [pow_zero, one_mul, Fin.prod_univ_one, map_one, mul_one, mul_one, apolarTrace_apolarMk,
      show ℓ₀ = (-1 : ℝ) • X 0 + (-1 : ℝ) • X 1 by simp [ℓ₀],
      map_add diffOp, LinearMap.add_apply, map_smul diffOp, map_smul diffOp,
      LinearMap.smul_apply, LinearMap.smul_apply, diffOp_X, diffOp_X, Derivation.coeFn_coe,
      Derivation.coeFn_coe]
    simp [F]
    norm_num
  linarith

/-! ### 2. Proof of Theorem 1.2 -/

private lemma satisfiesMixedSL_of_deriv_HRR {d j : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous (d + 1)) (hj : 2 * j ≤ d)
    (hHR0 : SatisfiesMixedHRR d j (pderiv 0 F) stdOpenCone)
    (hHR1 : SatisfiesMixedHRR d j (pderiv 1 F) stdOpenCone) :
    SatisfiesMixedSL (d + 1) j F stdOpenCone := by
  rw [satisfiesMixedSL_def]
  intro k hk ℓ hℓ α hα hmul
  obtain ⟨g, hg, rfl⟩ := mem_apolarPiece_iff.mp hα
  rw [← map_mul, apolarMk_eq_zero_iff] at hmul
  have hlen : 0 < d + 1 - 2 * k := by omega
  let e : Fin (d + 1 - 2 * k) ≃ Fin ((d - 2 * k) + 1) := finCongr (by omega)
  let ℓ' : Fin ((d - 2 * k) + 1) → MvPolynomial (Fin 2) ℝ := ℓ ∘ e.symm
  have hℓ' : ∀ s, ℓ' s ∈ stdOpenCone := fun s ↦ hℓ (e.symm s)
  have hprod_eq : (∏ s : Fin (d + 1 - 2 * k), ℓ s) = ℓ' 0 * ∏ s : Fin (d - 2 * k), ℓ' s.succ := by
    rw [Fintype.prod_equiv e ℓ ℓ' (fun s ↦ by simp [ℓ']), Fin.prod_univ_succ]
  obtain ⟨a, b, ha, hb, hℓ0_eq⟩ := mem_stdOpenCone_iff.mp (hℓ' 0)
  let P : MvPolynomial (Fin 2) ℝ := ∏ s : Fin (d - 2 * k), ℓ' s.succ
  have hP_hom : P.IsHomogeneous (d - 2 * k) := by
    simpa [P] using IsHomogeneous.prod (Finset.univ : Finset (Fin (d - 2 * k)))
      (fun s ↦ ℓ' s.succ) (fun _ ↦ 1)
      (fun s _ ↦ isHomogeneous_of_mem_stdOpenCone (hℓ' s.succ))
  have hdiff_deriv : ∀ c : Fin 2, diffOp (ℓ' 0 * P * g) (pderiv c F) = 0 := fun c ↦ by
    rw [← Derivation.coeFn_coe, ← diffOp_X (R := ℝ) c, ← mul_apply_eq_comp, ← diffOp_mul,
      mul_comm (ℓ' 0 * P * g) (X c), diffOp_mul, mul_apply_eq_comp, ← hprod_eq, hmul, map_zero]
  have hprim : ∀ c : Fin 2,
      apolarMk (pderiv c F) (ℓ' 0 * ∏ s : Fin (d - 2 * k), ℓ' s.succ) *
        apolarMk (pderiv c F) g = 0 := fun c ↦ by
    rw [← map_mul, apolarMk_eq_zero_iff]; exact hdiff_deriv c
  have hcomm : ∀ c : Fin 2, pderiv c (diffOp (P * g * g) F) = diffOp (P * g * g) (pderiv c F) :=
    fun c ↦ by
      rw [← Derivation.coeFn_coe, ← diffOp_X (R := ℝ) c, ← mul_apply_eq_comp, ← diffOp_mul,
        mul_comm (X c) (P * g * g), diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe]
  have hsum_zero : a * ((-1 : ℝ) ^ k * apolarTrace (pderiv 0 F)
        (apolarMk (pderiv 0 F) P * apolarMk (pderiv 0 F) g * apolarMk (pderiv 0 F) g)) +
      b * ((-1 : ℝ) ^ k * apolarTrace (pderiv 1 F)
        (apolarMk (pderiv 1 F) P * apolarMk (pderiv 1 F) g * apolarMk (pderiv 1 F) g)) = 0 := by
    have h0 : constantCoeff (diffOp (ℓ' 0 * P * g * g) F) = 0 := by
      rw [show ℓ' 0 * P * g * g = g * (ℓ' 0 * P * g) by ring, diffOp_mul, mul_apply_eq_comp,
        ← hprod_eq, hmul, map_zero, map_zero]
    have hexp : diffOp (ℓ' 0 * P * g * g) F =
        C a * diffOp (P * g * g) (pderiv 0 F) + C b * diffOp (P * g * g) (pderiv 1 F) := by
      rw [show ℓ' 0 * P * g * g = a • (P * g * g * X 0) + b • (P * g * g * X 1) by
        rw [hℓ0_eq, smul_eq_C_mul, smul_eq_C_mul]; ring]
      rw [map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, diffOp_mul (P * g * g) (X 0), mul_apply_eq_comp,
        diffOp_mul (P * g * g) (X 1), mul_apply_eq_comp, diffOp_X, diffOp_X,
        Derivation.coeFn_coe, Derivation.coeFn_coe, smul_eq_C_mul, smul_eq_C_mul]
    rw [hexp, constantCoeff.map_add, constantCoeff.map_mul, constantCoeff.map_mul,
      constantCoeff_C, constantCoeff_C] at h0
    have htr : ∀ c : Fin 2, apolarTrace (pderiv c F)
        (apolarMk (pderiv c F) P * apolarMk (pderiv c F) g * apolarMk (pderiv c F) g) =
        constantCoeff (diffOp (P * g * g) (pderiv c F)) := fun c ↦ by
      rw [← map_mul, ← map_mul, apolarTrace_apolarMk]
    rw [htr 0, htr 1]
    linear_combination (-1 : ℝ) ^ k * h0
  have hnonneg : ∀ c : Fin 2, SatisfiesMixedHRR d j (pderiv c F) stdOpenCone →
      0 ≤ (-1 : ℝ) ^ k * apolarTrace (pderiv c F)
        (apolarMk (pderiv c F) P * apolarMk (pderiv c F) g * apolarMk (pderiv c F) g) := by
    intro c hcHR
    by_cases hcz : apolarMk (pderiv c F) g = 0
    · simp [hcz]
    · exact ((satisfiesMixedHRR_def d j (pderiv c F) stdOpenCone).mp hcHR k hk (ℓ' 0)
        (fun s ↦ ℓ' s.succ) (hℓ' 0) (fun s ↦ hℓ' s.succ)
        (apolarMk (pderiv c F) g) (mem_apolarPiece_iff.mpr ⟨g, hg, rfl⟩) (hprim c) hcz).le
  have hterm0 : a * ((-1 : ℝ) ^ k * apolarTrace (pderiv 0 F)
        (apolarMk (pderiv 0 F) P * apolarMk (pderiv 0 F) g * apolarMk (pderiv 0 F) g)) = 0 :=
    linarith_add_eq_zero_left (mul_nonneg ha.le (hnonneg 0 hHR0))
      (mul_nonneg hb.le (hnonneg 1 hHR1)) hsum_zero
  have hterm1 : b * ((-1 : ℝ) ^ k * apolarTrace (pderiv 1 F)
        (apolarMk (pderiv 1 F) P * apolarMk (pderiv 1 F) g * apolarMk (pderiv 1 F) g)) = 0 :=
    by linarith [hsum_zero, hterm0]
  have hzero_piece : ∀ (c : Fin 2), SatisfiesMixedHRR d j (pderiv c F) stdOpenCone →
      0 = (-1 : ℝ) ^ k * apolarTrace (pderiv c F)
        (apolarMk (pderiv c F) P * apolarMk (pderiv c F) g * apolarMk (pderiv c F) g) →
      apolarMk (pderiv c F) g = 0 := by
    intro c hcHR heq
    by_contra hne
    have hpos := (satisfiesMixedHRR_def d j (pderiv c F) stdOpenCone).mp hcHR k hk (ℓ' 0)
      (fun s ↦ ℓ' s.succ) (hℓ' 0) (fun s ↦ hℓ' s.succ)
      (apolarMk (pderiv c F) g) (mem_apolarPiece_iff.mpr ⟨g, hg, rfl⟩) (hprim c) hne
    linarith
  have hz0 : apolarMk (pderiv 0 F) g = 0 :=
    hzero_piece 0 hHR0 ((mul_eq_zero.mp hterm0).resolve_left ha.ne').symm
  have hz1 : apolarMk (pderiv 1 F) g = 0 :=
    hzero_piece 1 hHR1 ((mul_eq_zero.mp hterm1).resolve_left hb.ne').symm
  rw [apolarMk_eq_zero_iff] at hz0 hz1 ⊢
  have hp0 : pderiv 0 (diffOp g F) = 0 := by
    rw [← Derivation.coeFn_coe, ← diffOp_X (R := ℝ) 0, ← mul_apply_eq_comp, ← diffOp_mul,
      mul_comm (X 0) g, diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe]
    exact hz0
  have hp1 : pderiv 1 (diffOp g F) = 0 := by
    rw [← Derivation.coeFn_coe, ← diffOp_X (R := ℝ) 1, ← mul_apply_eq_comp, ← diffOp_mul,
      mul_comm (X 1) g, diffOp_mul, mul_apply_eq_comp, diffOp_X, Derivation.coeFn_coe]
    exact hz1
  exact eq_zero_of_pderiv_eq_zero (isHomogeneous_diffOp hg hF (by omega)) (by omega) hp0 hp1
where
  linarith_add_eq_zero_left {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) : x = 0 := by
    linarith

private lemma continuous_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun t ↦ ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun t ↦ ∏ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma pos_of_continuous_ne_zero_of_exists_pos {d j : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    {x₀ y₀ x y : Fin (d - 2 * j) → ℝ}
    (h₀ : ∀ s, 0 < x₀ s ∧ 0 < y₀ s) (hxy : ∀ s, 0 < x s ∧ 0 < y s)
    (hne : ∀ x' y' : Fin (d - 2 * j) → ℝ, (∀ s, 0 < x' s ∧ 0 < y' s) →
      (permutedMixedHessian d j F x' y').det ≠ 0)
    (hpos₀ : 0 < (permutedMixedHessian d j F x₀ y₀).det) :
    0 < (permutedMixedHessian d j F x y).det := by
  let xt : ℝ → Fin (d - 2 * j) → ℝ := fun t s ↦ (1 - t) * x₀ s + t * x s
  let yt : ℝ → Fin (d - 2 * j) → ℝ := fun t s ↦ (1 - t) * y₀ s + t * y s
  let φ : ℝ → ℝ := fun t ↦ (permutedMixedHessian d j F (xt t) (yt t)).det
  have hxt_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s, 0 < xt t s ∧ 0 < yt t s := by
    intro t ht s; obtain ⟨ht0, ht1⟩ := ht; obtain ⟨hx0, hy0⟩ := h₀ s; obtain ⟨hx, hy⟩ := hxy s
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · simpa [xt] using hx0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hx0.le) (mul_pos ht0' hx)
    · rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · simpa [yt] using hy0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hy0.le) (mul_pos ht0' hy)
  have hcont_elem : ∀ e : ℕ, Continuous fun t : ℝ ↦ elemBivar (xt t) (yt t) e := fun e ↦ by
    simp only [elemBivar_def]
    refine continuous_sum_real _ fun S _ ↦ Continuous.mul ?_ ?_
    · exact continuous_prod_real _ fun s _ ↦
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
    · exact continuous_prod_real _ fun s _ ↦
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
  have hcont_entry : ∀ p q : Fin (j + 1),
      Continuous fun t : ℝ ↦ permutedMixedHessian d j F (xt t) (yt t) p q := by
    intro p q
    simp only [permutedMixedHessian_apply, linearProd_eq_sum_elemBivar, Finset.sum_mul,
      map_sum, LinearMap.sum_apply]
    refine continuous_sum_real _ fun e _ ↦ ?_
    have hconst : ∀ t : ℝ,
        constantCoeff (diffOp (C (elemBivar (xt t) (yt t) e) * X 0 ^ e *
          X 1 ^ (d - 2 * j - e) * monomBasis j p.rev * monomBasis j q) F) =
        elemBivar (xt t) (yt t) e *
          constantCoeff (diffOp (X 0 ^ e * X 1 ^ (d - 2 * j - e) *
            monomBasis j p.rev * monomBasis j q) F) := fun t ↦ by
      rw [show C (elemBivar (xt t) (yt t) e) * X 0 ^ e * X 1 ^ (d - 2 * j - e) *
          monomBasis j p.rev * monomBasis j q =
        elemBivar (xt t) (yt t) e •
          (X 0 ^ e * X 1 ^ (d - 2 * j - e) * monomBasis j p.rev * monomBasis j q) by
        rw [smul_eq_C_mul]; ring,
        map_smul, LinearMap.smul_apply, smul_eq_C_mul, constantCoeff.map_mul, constantCoeff_C]
    simp_rw [hconst]
    exact (hcont_elem e).mul continuous_const
  have hcont : Continuous φ := by
    simp only [φ, Matrix.det_apply]
    refine continuous_sum_real _ fun σ _ ↦ Continuous.zsmul ?_ _
    exact continuous_prod_real _ fun p _ ↦ hcont_entry (σ p) p
  have hφ0 : 0 < φ 0 := by
    simpa [φ, xt, yt] using hpos₀
  have hφ1_eq : φ 1 = (permutedMixedHessian d j F x y).det := by
    simp [φ, xt, yt]
  rw [← hφ1_eq]
  by_contra hle
  have hle' : φ 1 ≤ 0 := not_lt.mp hle
  have h0_le_1 : (0 : ℝ) ≤ 1 := zero_le_one
  obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := intermediate_value_Icc' h0_le_1 hcont.continuousOn
    (⟨hle', hφ0.le⟩ : (0 : ℝ) ∈ Set.Icc (φ 1) (φ 0))
  exact hne (xt t₀) (yt t₀) (hxt_pos t₀ ht₀_mem) ht₀_zero

private lemma exists_spec_permutedMixedHessian_pos {d i j : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hji : j < i) (hi : i ≤ d / 2) (hjs : j < spernerNumber d F)
    (hTNi : (toeplitzMat d i F).IsTotallyNonnegRect)
    (hSTNj : (toeplitzMat (d - 1) j (pderiv 1 F)).IsTotallyNonnegRect) :
    ∃ t : ℝ, 0 < t ∧
      0 < (permutedMixedHessian d j F
        (fun _ ↦ 1) (fun s ↦ if s.1 < i - j then t else 1)).det := by
  have hd : 1 ≤ d := by omega
  have hrk : (toeplitzMat d j F).rank = j + 1 := by
    rw [rank_toeplitzMat_eq_min_spernerNumber hF (by omega)]; omega
  let S₀ : Finset {s : Finset (Fin (d - j + 1)) // s.card = j + 1} :=
    Finset.univ.filter fun S ↦ maxMinor (toeplitzMat d j F) (S.1.orderEmbOfFin S.2) ≠ 0
  have hS₀_ne : S₀.Nonempty := by
    obtain ⟨K, hK, hKne⟩ := exists_maxMinor_ne_zero_of_rank_eq (toeplitzMat d j F) hrk
    let S : {s : Finset (Fin (d - j + 1)) // s.card = j + 1} :=
      ⟨Finset.univ.image K, by rw [Finset.card_image_of_injective _ hK.injective, Finset.card_fin]⟩
    have hS_emb : (S.1.orderEmbOfFin S.2 : Fin (j + 1) → Fin (d - j + 1)) = K :=
      (StrictMono.range_inj_of_wellFoundedLT (S.1.orderEmbOfFin S.2).strictMono hK).mp
        (by rw [Finset.range_orderEmbOfFin, Finset.coe_image, Finset.coe_univ, Set.image_univ])
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, by simpa [S, hS_emb] using hKne⟩⟩
  let α : {s : Finset (Fin (d - j + 1)) // s.card = j + 1} → ℕ :=
    fun S ↦ alphaStat i j (fun q ↦ (S.1.orderEmbOfFin S.2 q).1)
  obtain ⟨Smin, hSmin_mem, hSmin_le⟩ := Finset.exists_min_image S₀ α hS₀_ne
  let α₀ : ℕ := α Smin
  have hterm_X : ∀ S : {s : Finset (Fin (d - j + 1)) // s.card = j + 1},
      ∃ Q : Polynomial ℝ,
        specWeightedPathMinor d i j (S.1.orderEmbOfFin S.2) = Polynomial.X ^ α S * Q ∧
        1 ≤ Q.eval 0 := fun S ↦
    specWeightedPathMinor_eq_X_pow_mul hji.le hi (S.1.orderEmbOfFin S.2).strictMono
  choose Q hQ_eq hQ_one using hterm_X
  let R : Polynomial ℝ :=
    ∑ S ∈ S₀, Polynomial.C (maxMinor (toeplitzMat d j F) (S.1.orderEmbOfFin S.2)) *
      (Polynomial.X ^ (α S - α₀) * Q S)
  have hpoly_eq : ∀ t : ℝ,
      (permutedMixedHessian d j F
        (fun _ ↦ 1) (fun s ↦ if s.1 < i - j then t else 1)).det =
      (d.factorial : ℝ) ^ (j + 1) * (t ^ α₀ * R.eval t) := by
    intro t
    rw [det_permutedMixedHessian_eq_sum_maxMinor F (by omega)]
    congr 1
    rw [← Finset.sum_subset (s₁ := S₀) (fun S _ ↦ Finset.mem_univ S) (fun S _ hSnot ↦ ?_)]
    · rw [← Polynomial.coe_evalRingHom, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [map_mul, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, ← eval_specWeightedPathMinor, hQ_eq S,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      have hle : α₀ ≤ α S := hSmin_le S hS
      have hpow : t ^ α S = t ^ α₀ * t ^ (α S - α₀) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow]; ring
    · simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hSnot
      rw [hSnot, zero_mul]
  have hminor_pos : ∀ S ∈ S₀, α S = α₀ →
      0 < maxMinor (toeplitzMat d j F) (S.1.orderEmbOfFin S.2) := by
    intro S hS hα_eq
    have hSne : maxMinor (toeplitzMat d j F) (S.1.orderEmbOfFin S.2) ≠ 0 :=
      (Finset.mem_filter.mp hS).2
    let K := S.1.orderEmbOfFin S.2
    have hK : StrictMono K := K.strictMono
    by_cases hiK : i ≤ (K (Fin.last j)).1
    · have hmin : ∀ K' : Fin (j + 1) → Fin (d - j + 1), StrictMono K' →
          alphaStat i j (fun q ↦ (K' q).1) < alphaStat i j (fun q ↦ (K q).1) →
          maxMinor (toeplitzMat d j F) K' = 0 := by
        intro K' hK' hlt
        let S' : {s : Finset (Fin (d - j + 1)) // s.card = j + 1} :=
          ⟨Finset.univ.image K', by rw [Finset.card_image_of_injective _ hK'.injective,
            Finset.card_fin]⟩
        have hS'_emb : (S'.1.orderEmbOfFin S'.2 : Fin (j + 1) → Fin (d - j + 1)) = K' :=
          (StrictMono.range_inj_of_wellFoundedLT (S'.1.orderEmbOfFin S'.2).strictMono hK').mp
            (by rw [Finset.range_orderEmbOfFin, Finset.coe_image, Finset.coe_univ, Set.image_univ])
        by_contra hK'ne
        have hmem : S' ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ S', by simpa [S', hS'_emb]⟩
        have hmin_le : α Smin ≤ α S' := hSmin_le S' hmem
        have h1 : α S = α Smin := hα_eq
        dsimp only [α] at h1 hmin_le
        rw [hS'_emb] at hmin_le
        change alphaStat i j (fun q ↦ (K q).1) = _ at h1
        omega
      obtain ⟨I, J, hI, hJ, hmeq⟩ := minor_eq_maxMinor_of_minimal_alpha F hji.le hi K hK hiK hmin
      have hnn : 0 ≤ maxMinor (toeplitzMat d j F) K := by
        rw [← hmeq, minor_def]; exact hTNi hI hJ
      exact lt_of_le_of_ne hnn hSne.symm
    · have hlt_i : (K (Fin.last j)).1 ≤ i - 1 := by omega
      have hK_le : ∀ q, (K q).1 ≤ d - 1 - j := fun q ↦ by
        have := K.monotone (Fin.le_last q); change (K q).1 ≤ (K (Fin.last j)).1 at this; omega
      rw [maxMinor_toeplitzMat_eq_div_pderiv_one F (by omega) K hK_le] at hSne ⊢
      have hsub_nn : 0 ≤ maxMinor (toeplitzMat (d - 1) j (pderiv 1 F))
          (fun q ↦ ⟨(K q).1, by have := hK_le q; omega⟩) := by
        rw [maxMinor_def]
        exact hSTNj strictMono_id fun a b hab ↦ hK hab
      have hdiv_pos : (0 : ℝ) < 1 / (d : ℝ) ^ (j + 1) := by positivity
      have hnn : 0 ≤ (1 / (d : ℝ) ^ (j + 1)) *
          maxMinor (toeplitzMat (d - 1) j (pderiv 1 F))
            (fun q ↦ ⟨(K q).1, by have := hK_le q; omega⟩) := mul_nonneg hdiv_pos.le hsub_nn
      exact lt_of_le_of_ne hnn hSne.symm
  have hR0 : 0 < R.eval 0 := by
    dsimp only [R]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    have hterm_nn : ∀ S ∈ S₀, 0 ≤ Polynomial.evalRingHom (0 : ℝ)
        (Polynomial.C (maxMinor (toeplitzMat d j F) (S.1.orderEmbOfFin S.2)) *
          (Polynomial.X ^ (α S - α₀) * Q S)) := by
      intro S hS
      rw [map_mul, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hle := hSmin_le S hS
      rcases eq_or_lt_of_le hle with h_eq | h_lt
      · rw [← h_eq, Nat.sub_self, pow_zero, one_mul]
        exact mul_nonneg (hminor_pos S hS h_eq.symm).le (by linarith [hQ_one S])
      · rw [zero_pow (by omega), zero_mul, mul_zero]
    have hmin_pos : 0 < Polynomial.evalRingHom (0 : ℝ)
        (Polynomial.C (maxMinor (toeplitzMat d j F) (Smin.1.orderEmbOfFin Smin.2)) *
          (Polynomial.X ^ (α Smin - α₀) * Q Smin)) := by
      rw [map_mul, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      change 0 < maxMinor (toeplitzMat d j F) (Smin.1.orderEmbOfFin Smin.2) *
        ((0 : ℝ) ^ (α₀ - α₀) * (Q Smin).eval 0)
      rw [Nat.sub_self, pow_zero, one_mul]
      exact mul_pos (hminor_pos Smin hSmin_mem rfl) (by linarith [hQ_one Smin])
    exact lt_of_lt_of_le hmin_pos (Finset.single_le_sum hterm_nn hSmin_mem)
  have hev : ∀ᶠ t in nhds (0 : ℝ), 0 < R.eval t :=
    (R.continuous.tendsto 0).eventually (lt_mem_nhds hR0)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact half_lt_self hδ_pos
  have hRt_pos : 0 < R.eval t := hδ_ball ht_dist
  refine ⟨t, ht_pos, ?_⟩
  rw [hpoly_eq t]
  exact mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) _)
    (mul_pos (pow_pos ht_pos _) hRt_pos)

private lemma theorem_1_2_ind (d : ℕ) :
    ∀ i ≤ d / 2, ∀ F : MvPolynomial (Fin 2) ℝ,
      F.IsHomogeneous d → (toeplitzMat d i F).IsTotallyNonnegRect →
      SatisfiesMixedHRR d i F stdOpenCone ∧ IsStronglyTotallyNonneg d i F := by
  induction d with
  | zero =>
    intro i hi F hF hTN
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    have hHR : SatisfiesMixedHRR 0 0 F stdOpenCone := by
      by_cases hF0 : F = 0
      · subst hF0; exact satisfiesMixedHRR_zero 0 0 stdOpenCone
      · rw [satisfiesMixedHRR_stdOpenCone_iff hF hi]
        intro j hj hjs x y _
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
        have hc0_nn : 0 ≤ normCoeffNat 0 F 0 := by
          have := hTN (k := 1) strictMono_id strictMono_id
          simpa [Matrix.det_fin_one, toeplitzMat_apply] using this
        have hc0_ne : normCoeffNat 0 F 0 ≠ 0 := fun hc0 ↦ by
          apply hF0
          refine eq_of_normCoeff_eq hF (isHomogeneous_zero _ _ _) (funext fun k ↦ ?_)
          have hk0 : k = 0 := Fin.eq_zero k; subst hk0
          simpa [normCoeff_def] using hc0
        have hdet : (permutedMixedHessian 0 0 F x y).det = normCoeffNat 0 F 0 := by
          rw [Matrix.det_fin_one, permutedMixedHessian_apply]
          simp only [Fin.rev_zero, monomBasis_def, Fin.val_zero, Nat.sub_zero, pow_zero, mul_one,
            linearProd_def]
          have h0 : (X 0 ^ 0 * X 1 ^ (0 - 0) : MvPolynomial (Fin 2) ℝ) = 1 := by simp
          simpa [h0] using constantCoeff_diffOp_monomial_bivar (d := 0) (k := 0) F le_rfl
        rw [hdet]
        exact lt_of_le_of_ne hc0_nn hc0_ne.symm
    exact ⟨hHR, isStronglyTotallyNonneg_of_isILorentzian hi
      (isILorentzian_of_satisfiesMixedHRR_stdOpenCone hF hi hHR)⟩
  | succ d ih =>
    intro i hi F hF hTN
    have hHR : SatisfiesMixedHRR (d + 1) i F stdOpenCone := by
      rw [satisfiesMixedHRR_stdOpenCone_iff hF hi]
      intro j hj hjs x y hxy
      rcases eq_or_lt_of_le hj with rfl | hji
      · have hrank : (toeplitzMat (d + 1) j F).rank = j + 1 := by
          rw [rank_toeplitzMat_eq_min_spernerNumber hF hi]; omega
        exact det_permutedMixedHessian_pos_of_isTotallyNonnegRect_of_rank_eq
          (by omega) hTN hrank hxy
      · have hd1 : 1 ≤ d := by omega
        let i' : ℕ := min i (d / 2)
        have hi' : i' ≤ d / 2 := min_le_right _ _
        have hji' : j ≤ i' := le_min hji.le (by omega)
        have hTN_deriv : ∀ c : Fin 2, (toeplitzMat d i' (pderiv c F)).IsTotallyNonnegRect := by
          intro c
          rcases le_or_gt i (d / 2) with hle | hgt
          · have hi'_eq : i' = i := min_eq_left hle
            rw [hi'_eq]
            fin_cases c
            · exact isTotallyNonnegRect_toeplitzMat_pderiv_zero (d := d + 1) (by omega) hTN
            · exact isTotallyNonnegRect_toeplitzMat_pderiv_one (d := d + 1) (by omega) hTN
          · have hi'_eq : i' = i - 1 := by simp only [i']; omega
            rw [hi'_eq]
            fin_cases c
            · exact isTotallyNonnegRect_toeplitzMat_pred_pderiv_zero (d := d + 1) (by omega)
                (by omega) hTN
            · exact isTotallyNonnegRect_toeplitzMat_pred_pderiv_one (d := d + 1) (by omega)
                (by omega) hTN
        have hIH0 := ih i' hi' (pderiv 0 F) (isHomogeneous_pderiv hF 0) (hTN_deriv 0)
        have hIH1 := ih i' hi' (pderiv 1 F) (isHomogeneous_pderiv hF 1) (hTN_deriv 1)
        have hSL : SatisfiesMixedSL (d + 1) j F stdOpenCone :=
          satisfiesMixedSL_of_deriv_HRR hF (by omega)
            (hIH0.1.mono_deg hji') (hIH1.1.mono_deg hji')
        have hne : ∀ x' y' : Fin (d + 1 - 2 * j) → ℝ, (∀ s, 0 < x' s ∧ 0 < y' s) →
            (permutedMixedHessian (d + 1) j F x' y').det ≠ 0 := fun x' y' hx'y' ↦
          det_permutedMixedHessian_ne_zero_of_satisfiesMixedSL hF (hj.trans hi) hSL le_rfl hjs
            fun s ↦ mem_stdOpenCone_iff.mpr ⟨x' s, y' s, (hx'y' s).1, (hx'y' s).2, rfl⟩
        have hSTNj : (toeplitzMat (d + 1 - 1) j (pderiv 1 F)).IsTotallyNonnegRect :=
          (isStronglyTotallyNonneg_def d i' (pderiv 1 F)).mp hIH1.2 j hji'
        obtain ⟨t, ht_pos, hpos₀⟩ :=
          exists_spec_permutedMixedHessian_pos hF hji hi hjs hTN hSTNj
        refine pos_of_continuous_ne_zero_of_exists_pos
          (x₀ := fun _ ↦ 1) (y₀ := fun s ↦ if s.1 < i - j then t else 1)
          (fun s ↦ ⟨zero_lt_one, by split_ifs <;> [exact ht_pos; exact zero_lt_one]⟩)
          hxy hne hpos₀
    exact ⟨hHR, isStronglyTotallyNonneg_of_isILorentzian hi
      (isILorentzian_of_satisfiesMixedHRR_stdOpenCone hF hi hHR)⟩

/-- **Theorem 1.2** (`\label{thm:STN=TN}`, part 1): if $\phi^i_d(F)$ is
totally nonnegative ($i \le \lfloor d/2 \rfloor$), then $A_F$ satisfies $\mathrm{HRR}_i$ on $U$. -/
theorem satisfiesMixedHRR_stdOpenCone_of_isTotallyNonnegRect {d i : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) (hi : i ≤ d / 2)
    (hTN : (toeplitzMat d i F).IsTotallyNonnegRect) :
    SatisfiesMixedHRR d i F stdOpenCone :=
  (theorem_1_2_ind d i hi F hF hTN).1

/-- If $\phi^i_d(F)$ is totally nonnegative ($i \le \lfloor d/2 \rfloor$), then $\phi^i_d(F)$ is
strongly totally nonnegative. -/
theorem isStronglyTotallyNonneg_of_isTotallyNonnegRect {d i : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) (hi : i ≤ d / 2)
    (hTN : (toeplitzMat d i F).IsTotallyNonnegRect) :
    IsStronglyTotallyNonneg d i F :=
  (theorem_1_2_ind d i hi F hF hTN).2

/-- Equivalence between total nonnegativity and strong total nonnegativity of $\phi^i_d(F)$ for
$0 \le i \le \lfloor d/2 \rfloor$ (`\label{thm:TNNSTNN}`, recovering `[MMS, Theorem 4.21]`). -/
theorem isTotallyNonnegRect_toeplitzMat_iff_isStronglyTotallyNonneg {d i : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) (hi : i ≤ d / 2) :
    (toeplitzMat d i F).IsTotallyNonnegRect ↔ IsStronglyTotallyNonneg d i F :=
  ⟨isStronglyTotallyNonneg_of_isTotallyNonnegRect hF hi, IsStronglyTotallyNonneg.toeplitzMat⟩

/-- **Theorem 1.2 combined**: for a homogeneous
$d$-form $F$ and $0 \le i \le \lfloor d/2 \rfloor$, total nonnegativity of $\phi^i_d(F)$ implies
mixed $\mathrm{HRR}_i$ on $U$, and coincides with strong total nonnegativity and
$i$-Lorentzianity. -/
theorem theorem_1_2 {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d)
    (hi : i ≤ d / 2) :
    ((toeplitzMat d i F).IsTotallyNonnegRect → SatisfiesMixedHRR d i F stdOpenCone) ∧
    ((toeplitzMat d i F).IsTotallyNonnegRect ↔ IsStronglyTotallyNonneg d i F) ∧
    ((toeplitzMat d i F).IsTotallyNonnegRect ↔ IsILorentzian d i F) := by
  have hiff := isTotallyNonnegRect_toeplitzMat_iff_isStronglyTotallyNonneg hF hi
  exact ⟨satisfiesMixedHRR_stdOpenCone_of_isTotallyNonnegRect hF hi, hiff,
    hiff.trans (isILorentzian_iff_isStronglyTotallyNonneg hF hi).symm⟩

/-! ### 3. Remarks 2.3 and 6.2 -/

private lemma tendsto_toeplitzMat_iff_tendsto_coeff {d i : ℕ} (hi : i ≤ d / 2)
    {Fn : ℕ → MvPolynomial (Fin 2) ℝ} {F : MvPolynomial (Fin 2) ℝ}
    (hFn : ∀ n, (Fn n).IsHomogeneous d) (hF : F.IsHomogeneous d) :
    (∀ (p : Fin (i + 1)) (q : Fin (d - i + 1)),
      Filter.Tendsto (fun n ↦ toeplitzMat d i (Fn n) p q) Filter.atTop
        (nhds (toeplitzMat d i F p q))) ↔
    ∀ m : Fin 2 →₀ ℕ,
      Filter.Tendsto (fun n ↦ (Fn n).coeff m) Filter.atTop (nhds (F.coeff m)) := by
  rw [tendsto_coeff_iff_tendsto_normCoeff hFn hF]
  constructor
  · intro h k
    by_cases hki : k.1 ≤ i
    · have hp := h ⟨i - k.1, by omega⟩ ⟨0, by omega⟩
      simp only [toeplitzMat_apply, add_zero] at hp
      simp_rw [normCoeff_def]
      rwa [show i - (i - k.1) = k.1 by omega] at hp
    · have hp := h ⟨0, by omega⟩ ⟨k.1 - i, by have := k.2; omega⟩
      simp only [toeplitzMat_apply, tsub_zero] at hp
      simp_rw [normCoeff_def]
      rwa [show i + (k.1 - i) = k.1 by omega] at hp
  · intro h p q
    simp only [toeplitzMat_apply]
    have hk := h ⟨i + q.1 - p.1, by have := p.2; have := q.2; omega⟩
    simpa [normCoeff_def] using hk

/-- **Remark 2.3**: for $i \le \lfloor d/2 \rfloor$, a homogeneous $d$-form
$F$ is $i$-Lorentzian if and only if $\phi^i_d(F)$ is an entrywise limit of totally positive
Toeplitz matrices $\phi^i_d(F_n)$ ($F_n \in Q_d$). -/
theorem isILorentzian_iff_exists_tendsto_isTotallyPositive_toeplitzMat {d i : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) (hi : i ≤ d / 2) :
    IsILorentzian d i F ↔
      ∃ Fn : ℕ → MvPolynomial (Fin 2) ℝ,
        (∀ n, (Fn n).IsHomogeneous d ∧ (toeplitzMat d i (Fn n)).IsTotallyPositive) ∧
        ∀ (p : Fin (i + 1)) (q : Fin (d - i + 1)),
          Filter.Tendsto (fun n ↦ toeplitzMat d i (Fn n) p q) Filter.atTop
            (nhds (toeplitzMat d i F p q)) := by
  constructor
  · intro hLor
    obtain ⟨_, Fn, hFn_strict, hlim⟩ := (isILorentzian_def d i F).mp hLor
    have hFn_hom : ∀ n, (Fn n).IsHomogeneous d :=
      fun n ↦ ((isStrictlyILorentzian_def d i (Fn n)).mp (hFn_strict n)).1
    refine ⟨Fn, fun n ↦ ⟨hFn_hom n,
      (isStrictlyILorentzian_iff_isTotallyPositive_toeplitzMat (hFn_hom n) hi).mp
        (hFn_strict n)⟩, ?_⟩
    exact (tendsto_toeplitzMat_iff_tendsto_coeff hi hFn_hom hF).mpr hlim
  · rintro ⟨Fn, hFn, hlim⟩
    refine (isILorentzian_def d i F).mpr ⟨hF, Fn, fun n ↦ ?_, ?_⟩
    · exact (isStrictlyILorentzian_iff_isTotallyPositive_toeplitzMat (hFn n).1 hi).mpr (hFn n).2
    · exact (tendsto_toeplitzMat_iff_tendsto_coeff hi (fun n ↦ (hFn n).1) hF).mp hlim

/-- **Remark 2.3** (`\label{rem:STNN}`, Toeplitz matrix form): for $i \le \lfloor d/2 \rfloor$,
$\phi^i_d(F)$ is totally nonnegative (equivalently strongly totally nonnegative) if and only if
it is an entrywise limit of totally positive Toeplitz matrices $\phi^i_d(F_n)$. -/
theorem isTotallyNonnegRect_toeplitzMat_iff_exists_tendsto_isTotallyPositive_toeplitzMat
    {d i : ℕ} {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d) (hi : i ≤ d / 2) :
    (toeplitzMat d i F).IsTotallyNonnegRect ↔
      ∃ Fn : ℕ → MvPolynomial (Fin 2) ℝ,
        (∀ n, (Fn n).IsHomogeneous d ∧ (toeplitzMat d i (Fn n)).IsTotallyPositive) ∧
        ∀ (p : Fin (i + 1)) (q : Fin (d - i + 1)),
          Filter.Tendsto (fun n ↦ toeplitzMat d i (Fn n) p q) Filter.atTop
            (nhds (toeplitzMat d i F p q)) :=
  (theorem_1_2 hF hi).2.2.trans
    (isILorentzian_iff_exists_tendsto_isTotallyPositive_toeplitzMat hF hi)

/-- **Remark 6.2(1)**: descending inclusion $L(i)_d \subseteq L(j)_d$
for $0 \le j \le i \le \lfloor d/2 \rfloor$. -/
theorem isILorentzian_of_le {d j i : ℕ} {F : MvPolynomial (Fin 2) ℝ} (hF : F.IsHomogeneous d)
    (hji : j ≤ i) (hi : i ≤ d / 2) (hLor : IsILorentzian d i F) :
    IsILorentzian d j F := by
  rw [isILorentzian_iff_isStronglyTotallyNonneg hF (hji.trans hi), isStronglyTotallyNonneg_def]
  intro k hk
  exact (isStronglyTotallyNonneg_def d i F).mp
    ((isILorentzian_iff_isStronglyTotallyNonneg hF hi).mp hLor) k (hk.trans hji)

/-- **Remark 6.2(1)**:
$L(\lfloor d/2 \rfloor)_d = \bigcap_{0 \le i \le \lfloor d/2 \rfloor} L(i)_d$. -/
theorem isILorentzian_half_iff_forall {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) :
    IsILorentzian d (d / 2) F ↔ ∀ i ≤ d / 2, IsILorentzian d i F :=
  ⟨fun h _ hi ↦ isILorentzian_of_le hF hi le_rfl h, fun h ↦ h (d / 2) le_rfl⟩

/-- Toeplitz monotonicity consequence of Theorem 1.2 (`\label{rem:Whitney2}`(1)): if
$\phi^i_d(F)$ is totally nonnegative ($j \le i \le \lfloor d/2 \rfloor$), then $\phi^j_d(F)$ is
totally nonnegative. -/
theorem isTotallyNonnegRect_toeplitzMat_of_le {d j i : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hji : j ≤ i) (hi : i ≤ d / 2)
    (hTN : (toeplitzMat d i F).IsTotallyNonnegRect) :
    (toeplitzMat d j F).IsTotallyNonnegRect :=
  (isStronglyTotallyNonneg_def d i F).mp
    (isStronglyTotallyNonneg_of_isTotallyNonnegRect hF hi hTN) j hji

/-- Normally stable inclusion (`\label{rem:Whitney2}`(1)): if the bi-infinite Toeplitz matrix
$\phi_d(F)$ is totally nonnegative, then $F$ is $\lfloor d/2 \rfloor$-Lorentzian. -/
theorem isILorentzian_half_of_biInfToeplitz_nonneg {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d)
    (hbi : ∀ (k : ℕ) (rows cols : Fin k → ℕ), StrictMono rows → StrictMono cols →
      0 ≤ ((biInfToeplitz d F).submatrix rows cols).det) :
    IsILorentzian d (d / 2) F := by
  rw [← (theorem_1_2 hF le_rfl).2.2]
  intro k rows cols hrows hcols
  have hsub : (toeplitzMat d (d / 2) F).submatrix rows cols =
      (biInfToeplitz d F).submatrix (fun a ↦ (rows a).1) (fun b ↦ (cols b).1 + d / 2) := by
    ext a b; exact toeplitzMat_eq_biInfToeplitz d (d / 2) F (rows a) (cols b)
  rw [hsub]
  exact hbi k _ _ (fun a b hab ↦ hrows hab) (fun a b hab ↦ Nat.add_lt_add_right (hcols hab) _)

/-- **Remark 6.2(2)**: if $F \in L(s(F) - 1)_d$, then
$F \in L(\lfloor d/2 \rfloor)_d$. -/
theorem isILorentzian_half_of_sperner_pred {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d) (hLor : IsILorentzian d (spernerNumber d F - 1) F) :
    IsILorentzian d (d / 2) F := by
  have hs_le := spernerNumber_le_half_add_one hF
  have hsp : spernerNumber d F - 1 ≤ d / 2 := by omega
  have hHR : SatisfiesMixedHRR d (spernerNumber d F - 1) F stdOpenCone :=
    (isILorentzian_iff_satisfiesMixedHRR_stdOpenCone hF hsp).mp hLor
  refine isILorentzian_of_satisfiesMixedHRR_stdOpenCone hF le_rfl ?_
  exact satisfiesMixedHRR_of_sperner_pred hF le_rfl
    (fun _ ↦ isHomogeneous_of_mem_stdOpenCone)
    ⟨C 1 * X 0 + C 1 * X 1, mem_stdOpenCone_iff.mpr ⟨1, 1, zero_lt_one, zero_lt_one, rfl⟩⟩ hHR

/-- Totally nonnegative analogue of Lemma `\label{lem:TPs}` (`\label{rem:Whitney2}`(2)): for every
homogeneous $d$-form $F$, if $\phi^{s(F) - 1}_d(F)$ is totally nonnegative, then so is
$\phi^{\lfloor d/2 \rfloor}_d(F)$. -/
theorem isTotallyNonnegRect_half_of_sperner_pred {d : ℕ} {F : MvPolynomial (Fin 2) ℝ}
    (hF : F.IsHomogeneous d)
    (hTN : (toeplitzMat d (spernerNumber d F - 1) F).IsTotallyNonnegRect) :
    (toeplitzMat d (d / 2) F).IsTotallyNonnegRect := by
  have hs_le := spernerNumber_le_half_add_one hF
  have hsp : spernerNumber d F - 1 ≤ d / 2 := by omega
  have hLor : IsILorentzian d (spernerNumber d F - 1) F :=
    ((theorem_1_2 hF hsp).2.2).mp hTN
  exact ((theorem_1_2 hF le_rfl).2.2).mpr (isILorentzian_half_of_sperner_pred hF hLor)

/-! ### 4. Section 7 Counterexamples and Non-Degenerate Witnesses -/

private lemma normCoeffNat_4_eq (c : Fin 5 → ℝ) (k : ℕ) :
    normCoeffNat 4 (ofNormCoeff 4 c) k =
      if hk : k ≤ 4 then c ⟨k, Nat.lt_succ_of_le hk⟩ else 0 := by
  split_ifs with hk
  · exact normCoeffNat_ofNormCoeff 4 c hk
  · exact normCoeffNat_of_gt _ (Nat.lt_of_not_ge hk)

private lemma strictMono_fin2_fin3 (f : Fin 2 → Fin 3) (hf : StrictMono f) :
    f = ![0, 1] ∨ f = ![0, 2] ∨ f = ![1, 2] := by
  have h01 : (f 0).1 < (f 1).1 := hf (by decide : (0 : Fin 2) < 1)
  have h0 : (f 0).1 = 0 ∨ (f 0).1 = 1 := by have := (f 1).2; omega
  have h1 : (f 1).1 = 1 ∨ (f 1).1 = 2 := by have := (f 1).2; omega
  rcases h0 with h0' | h0' <;> rcases h1 with h1' | h1'
  · left; ext a; fin_cases a <;> simp [h0', h1']
  · right; left; ext a; fin_cases a <;> simp [h0', h1']
  · omega
  · right; right; ext a; fin_cases a <;> simp [h0', h1']

/-- Counterexample for Section 7 Item 3(a): for $F$ with normalized
coefficients $(1, 2, 0, 3, 0)$ ($d = 4$), the non-consecutive maximal minor
$\Delta_{\{0, 3\}}(\phi^1_4(F)) = 6$ equals neither any consecutive maximal minor of
$\phi^1_4(F)$ nor any consecutive initial $2 \times 2$ minor of $\phi^2_4(F)$. -/
theorem counterexample_mms_thm421_p25_3a :
    let F : MvPolynomial (Fin 2) ℝ := ofNormCoeff 4 ![1, 2, 0, 3, 0]
    let m : ℝ := maxMinor (toeplitzMat 4 1 F) ![0, 3]
    m = 6 ∧
      (∀ (j₀ : ℕ) (hj : j₀ + 2 ≤ 4),
        ((toeplitzMat 4 1 F).contiguousSubmatrix 2 (i₀ := 0) (j₀ := j₀) le_rfl hj).det ≠ m) ∧
      (∀ (i₀ j₀ : ℕ) (hi : i₀ + 2 ≤ 3) (hj : j₀ + 2 ≤ 3), i₀ = 0 ∨ j₀ = 0 →
        ((toeplitzMat 4 2 F).contiguousSubmatrix 2 hi hj).det ≠ m) := by
  intro F m
  have hm : m = 6 := by
    dsimp only [m]
    rw [maxMinor_def, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, id_eq, toeplitzMat_apply, F, normCoeffNat_4_eq]
    norm_num
  refine ⟨hm, fun j₀ hj ↦ ?_, fun i₀ j₀ hi hj hij ↦ ?_⟩
  · have hj_cases : j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl <;>
    · rw [Matrix.det_fin_two, hm]
      simp only [Matrix.contiguousSubmatrix_apply, toeplitzMat_apply, F, normCoeffNat_4_eq]
      norm_num
  · have hi_cases : i₀ = 0 ∨ i₀ = 1 := by omega
    have hj_cases : j₀ = 0 ∨ j₀ = 1 := by omega
    rcases hi_cases with rfl | rfl <;> rcases hj_cases with rfl | rfl
    all_goals first
      | (omega)
      | (rw [Matrix.det_fin_two, hm];
         simp only [Matrix.contiguousSubmatrix_apply, toeplitzMat_apply, F, normCoeffNat_4_eq];
         norm_num)

/-- Counterexample for Section 7 Item 3(b): for $F$ with normalized
coefficients $(1, 2, 0, 3, 0)$ ($d = 4, j = 1, i = 2$), the $2 \times 2$ minor
$\Delta_{\{0,3\}}(\phi^1_4(F)) = 6$ does not occur as any $2 \times 2$ minor
$\Delta_{IJ}(\phi^2_4(F))$ ($I, J : \mathrm{Fin}\,2 \to \mathrm{Fin}\,3$ strictly increasing). -/
theorem counterexample_mms_thm421_p26_3b :
    let F : MvPolynomial (Fin 2) ℝ := ofNormCoeff 4 ![1, 2, 0, 3, 0]
    minor (toeplitzMat 4 1 F) id ![0, 3] = 6 ∧
      ∀ (I J : Fin 2 → Fin 3), StrictMono I → StrictMono J →
        minor (toeplitzMat 4 2 F) I J ≠ minor (toeplitzMat 4 1 F) id ![0, 3] := by
  intro F
  have hm : minor (toeplitzMat 4 1 F) id ![0, 3] = 6 := by
    rw [minor_def, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, id_eq, toeplitzMat_apply, F, normCoeffNat_4_eq]
    norm_num
  refine ⟨hm, fun I J hI hJ ↦ ?_⟩
  rw [hm, minor_def, Matrix.det_fin_two]
  rcases strictMono_fin2_fin3 I hI with rfl | rfl | rfl <;>
    rcases strictMono_fin2_fin3 J hJ with rfl | rfl | rfl <;>
    · simp only [Matrix.submatrix_apply, toeplitzMat_apply, F, normCoeffNat_4_eq]
      norm_num

/-- Intended-domain non-degenerate witness for $d = 4, i = 2$:
$F = 64 Y^4 + 256 X Y^3 + 192 X^2 Y^2 + 32 X^3 Y + X^4$ (normalized coefficients
$(64, 64, 32, 8, 1)$) has $s(F) = 3$, totally positive $\phi^2_4(F)$, and jointly satisfies
`IsStrictlyILorentzian 4 2 F`, `IsILorentzian 4 2 F`, `IsStronglyTotallyNonneg 4 2 F`,
`SatisfiesMixedHRR 4 2 F stdOpenCone`, and `SatisfiesMixedHRR 4 2 F stdClosedCone`. -/
theorem strictly_2_lorentzian_witness :
    let F : MvPolynomial (Fin 2) ℝ := ofNormCoeff 4 ![64, 64, 32, 8, 1]
    F.IsHomogeneous 4 ∧
      spernerNumber 4 F = 3 ∧
      (toeplitzMat 4 2 F).IsTotallyPositive ∧
      IsStrictlyILorentzian 4 2 F ∧
      IsILorentzian 4 2 F ∧
      IsStronglyTotallyNonneg 4 2 F ∧
      SatisfiesMixedHRR 4 2 F stdOpenCone ∧
      SatisfiesMixedHRR 4 2 F stdClosedCone := by
  intro F
  have hF_hom : F.IsHomogeneous 4 := isHomogeneous_ofNormCoeff 4 _
  have hTP : (toeplitzMat 4 2 F).IsTotallyPositive := by
    rw [Matrix.isTotallyPositive_iff_hasPosContiguousMinors, Matrix.hasPosContiguousMinors_def]
    intro k i₀ j₀ hi₀ hj₀
    have hk_le : k ≤ 3 := by omega
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl | rfl
    · simp
    · have hi_cases : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 := by omega
      have hj_cases : j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 := by omega
      rcases hi_cases with rfl | rfl | rfl <;> rcases hj_cases with rfl | rfl | rfl <;>
      · rw [Matrix.det_fin_one]
        simp only [Matrix.contiguousSubmatrix_apply, toeplitzMat_apply, F, normCoeffNat_4_eq]
        norm_num
    · have hi_cases : i₀ = 0 ∨ i₀ = 1 := by omega
      have hj_cases : j₀ = 0 ∨ j₀ = 1 := by omega
      rcases hi_cases with rfl | rfl <;> rcases hj_cases with rfl | rfl <;>
      · rw [Matrix.det_fin_two]
        simp only [Matrix.contiguousSubmatrix_apply, toeplitzMat_apply, F, normCoeffNat_4_eq]
        norm_num
    · obtain rfl : i₀ = 0 := by omega
      obtain rfl : j₀ = 0 := by omega
      rw [Matrix.det_fin_three]
      simp only [Matrix.contiguousSubmatrix_apply, toeplitzMat_apply, F, normCoeffNat_4_eq]
      norm_num
  have hStrict : IsStrictlyILorentzian 4 2 F :=
    (isStrictlyILorentzian_iff_isTotallyPositive_toeplitzMat hF_hom le_rfl).mpr hTP
  have hClosed :=
    (isStrictlyILorentzian_iff_satisfiesMixedHRR_stdClosedCone hF_hom le_rfl).mp hStrict
  have hsp : spernerNumber 4 F = 3 := by
    have hle := spernerNumber_le_half_add_one hF_hom; omega
  have hLor : IsILorentzian 4 2 F := hStrict.isILorentzian
  have hSTN : IsStronglyTotallyNonneg 4 2 F := isStronglyTotallyNonneg_of_isILorentzian le_rfl hLor
  have hOpen : SatisfiesMixedHRR 4 2 F stdOpenCone :=
    satisfiesMixedHRR_stdOpenCone_of_isStronglyTotallyNonneg hF_hom le_rfl hSTN
  exact ⟨hF_hom, hsp, hTP, hStrict, hLor, hSTN, hOpen, hClosed.1⟩

/-- Boundary witness ($d = 4, i = 2, s(F) = 2 < 3$): $F = Y^4 + 4 X Y^3$ (normalized coefficients
$(1, 1, 0, 0, 0)$) has totally nonnegative $\phi^2_4(F)$ of rank $2$, is $2$-Lorentzian and
satisfies $\mathrm{HRR}_2$ on $U$, yet is not strictly $2$-Lorentzian. -/
theorem boundary_2_lorentzian_witness :
    let F : MvPolynomial (Fin 2) ℝ := ofNormCoeff 4 ![1, 1, 0, 0, 0]
    F.IsHomogeneous 4 ∧
      spernerNumber 4 F = 2 ∧
      (toeplitzMat 4 2 F).IsTotallyNonnegRect ∧
      IsStronglyTotallyNonneg 4 2 F ∧
      IsILorentzian 4 2 F ∧
      SatisfiesMixedHRR 4 2 F stdOpenCone ∧
      ¬ IsStrictlyILorentzian 4 2 F := by
  intro F
  have hF_hom : F.IsHomogeneous 4 := isHomogeneous_ofNormCoeff 4 _
  have hTN : (toeplitzMat 4 2 F).IsTotallyNonnegRect := by
    rw [Matrix.isTotallyNonnegRect_def]; intro k rows cols hrows hcols
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega with
      rfl | rfl | rfl | rfl | hk4
    · simp
    · rw [Matrix.det_fin_one, Matrix.submatrix_apply, toeplitzMat_apply]
      dsimp only [F]; rw [normCoeffNat_4_eq]
      have hr : (rows 0).1 = 0 ∨ (rows 0).1 = 1 ∨ (rows 0).1 = 2 := by have := (rows 0).2; omega
      have hc : (cols 0).1 = 0 ∨ (cols 0).1 = 1 ∨ (cols 0).1 = 2 := by have := (cols 0).2; omega
      rcases hr with hr | hr | hr <;> rcases hc with hc | hc | hc <;>
        · simp [hr, hc]
    · rw [Matrix.det_fin_two]
      rcases strictMono_fin2_fin3 rows hrows with rfl | rfl | rfl <;>
        rcases strictMono_fin2_fin3 cols hcols with rfl | rfl | rfl <;>
        · simp only [Matrix.submatrix_apply, toeplitzMat_apply, F, normCoeffNat_4_eq]
          norm_num
    · have hrows_eq : rows = id := by
        ext a; simp only [id_eq]
        have := hrows (by decide : (0 : Fin 3) < 1); have := hrows (by decide : (1 : Fin 3) < 2)
        have h2 := (rows 2).2; fin_cases a <;> simp <;> omega
      have hcols_eq : cols = id := by
        ext a; simp only [id_eq]
        have := hcols (by decide : (0 : Fin 3) < 1); have := hcols (by decide : (1 : Fin 3) < 2)
        have h2 := (cols 2).2; fin_cases a <;> simp <;> omega
      rw [hrows_eq, hcols_eq, Matrix.submatrix_id_id, Matrix.det_fin_three]
      simp only [toeplitzMat_apply, F, normCoeffNat_4_eq]
      norm_num
    · have h03 := hrows (Fin.mk_lt_mk.mpr (by omega) : (⟨0, by omega⟩ : Fin k) < ⟨3, by omega⟩)
      have h01 := hrows (Fin.mk_lt_mk.mpr (by omega) : (⟨0, by omega⟩ : Fin k) < ⟨1, by omega⟩)
      have h12 := hrows (Fin.mk_lt_mk.mpr (by omega) : (⟨1, by omega⟩ : Fin k) < ⟨2, by omega⟩)
      have h23 := hrows (Fin.mk_lt_mk.mpr (by omega) : (⟨2, by omega⟩ : Fin k) < ⟨3, by omega⟩)
      have h3 := (rows ⟨3, by omega⟩).2; omega
  have hrank : (toeplitzMat 4 2 F).rank = 2 := by
    refine le_antisymm ?_ ?_
    · refine rank_le_of_forall_minor_eq_zero _ fun I J hI hJ ↦ ?_
      have hI_eq : I = id := by
        ext a; simp only [id_eq]
        have := hI (by decide : (0 : Fin 3) < 1); have := hI (by decide : (1 : Fin 3) < 2)
        have h2 := (I 2).2; fin_cases a <;> simp <;> omega
      have hJ_eq : J = id := by
        ext a; simp only [id_eq]
        have := hJ (by decide : (0 : Fin 3) < 1); have := hJ (by decide : (1 : Fin 3) < 2)
        have h2 := (J 2).2; fin_cases a <;> simp <;> omega
      rw [minor_def, hI_eq, hJ_eq, Matrix.submatrix_id_id, Matrix.det_fin_three]
      simp only [toeplitzMat_apply, F, normCoeffNat_4_eq]
      norm_num
    · have hdet2 : ((toeplitzMat 4 2 F).submatrix ![1, 2] ![0, 1]).det ≠ 0 := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.submatrix_apply, toeplitzMat_apply, F, normCoeffNat_4_eq]
        norm_num
      have hrk2 : ((toeplitzMat 4 2 F).submatrix ![1, 2] ![0, 1]).rank = 2 := by
        simpa using Matrix.rank_of_det_ne_zero hdet2
      have hle := Matrix.rank_submatrix_le (toeplitzMat 4 2 F) ![1, 2] ![0, 1]; omega
  have hsp : spernerNumber 4 F = 2 := by
    have hmin := rank_toeplitzMat_eq_min_spernerNumber hF_hom (j := 2) le_rfl
    rw [hrank] at hmin; omega
  have hT := theorem_1_2 hF_hom (i := 2) le_rfl
  refine ⟨hF_hom, hsp, hTN, hT.2.1.mp hTN, hT.2.2.mp hTN, hT.1 hTN, fun hStrict ↦ ?_⟩
  have hClosed :=
    (isStrictlyILorentzian_iff_satisfiesMixedHRR_stdClosedCone hF_hom le_rfl).mp hStrict
  omega

end Papers.arxiv_2602_09976
