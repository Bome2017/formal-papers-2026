module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi,
"On the number of directions formed by Cartesian products in $\mathbb{F}_{p^2}^2$",
arXiv:2605.15727v1, https://arxiv.org/abs/2605.15727v1.
Original paper copyright (c) 2026 Ali Mohammadi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2605_15727.Defs

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Rédei Multiplicity Bounds and Cartesian Direction Multiplicity Criteria

For a finite planar point set `U : Finset (F × F)` of cardinality `#U < Fintype.card F` over a
finite field `F` determining at least two affine slopes (`2 ≤ #(pointSetDirections U)`), we prove
the Fancsali–Sziklai–Takáts lower bound
`((#U : ℝ) - 1) / ((minAlgMultiplicity U : ℝ) + 1) + 1 ≤ (#(pointSetDirections U) : ℝ)`
together with the geometric-multiplicity dichotomy separating `minGeomMultiplicity U = 1` from
`1 < minGeomMultiplicity U`, both in arbitrary affine coordinates and under vertical-direction
coordinate normalization, accompanied by an explicit `9`-point counterexample over `GaloisField 3 3`
showing that the `- 1` term in the second branch requires vertical normalization.

Specializing to a Cartesian product `A ×ˢ A` over a finite field `F` of cardinality `p ^ 2` with
`#A < p`, we establish the polynomial root-multiplicity criterion showing that any direction
`y ∈ cartesianDirections A` with `p < #(y • A - A)` forces both `algMultiplicity (A ×ˢ A) y = 1`
and `geomMultiplicity (A ×ˢ A) y = 1`, and hence yields the quadratic direction lower bound
`((#A : ℝ) ^ 2 + 1) / 2 ≤ (#(cartesianDirections A) : ℝ)`.

## Main declarations

* `FiniteField.card_pointSetDirections_ge`: universal Fancsali–Sziklai–Takáts lower bound
  `((#U : ℝ) - 1) / ((minAlgMultiplicity U : ℝ) + 1) + 1 ≤ (#(pointSetDirections U) : ℝ)` for
  `#U < Fintype.card F` and `2 ≤ #(pointSetDirections U)`.
* `FiniteField.fancsali_sziklai_takats_dichotomy`: general unrotated dichotomy for arbitrary
  `U ⊆ F × F` with `#U < Fintype.card F` and `2 ≤ #(pointSetDirections U)`, giving the sharp upper
  bound `(#(pointSetDirections U) : ℝ) ≤ ((#U : ℝ) - 1) / ((minGeomMultiplicity U : ℝ) - 1)` in the
  `1 < minGeomMultiplicity U` branch.
* `FiniteField.fancsali_sziklai_takats_dichotomy_of_vertical`: coordinate-normalized dichotomy
  giving `(#(pointSetDirections U) : ℝ) ≤ ((#U : ℝ) - 1) / ((minGeomMultiplicity U : ℝ) - 1) - 1`
  when `U` also determines the vertical direction and vertical lines meet `U` in
  `0 mod minGeomMultiplicity U` points.
* `FiniteField.exists_unrotated_fancsali_counterexample`: explicit `9`-point `𝔽₃`-affine subspace
  in `GaloisField 3 3 × GaloisField 3 3` with `minGeomMultiplicity U = minAlgMultiplicity U = 3`
  and `#(pointSetDirections U) = 4 > (9 - 1) / (3 - 1) - 1`.
* `FiniteField.algMultiplicity_eq_one_and_geomMultiplicity_eq_one`: for `#A < p` in `F` of
  cardinality `p ^ 2`, any `y ∈ cartesianDirections A` with `p < #(y • A - A)` satisfies
  `algMultiplicity (A ×ˢ A) y = 1` and `geomMultiplicity (A ×ˢ A) y = 1`.
* `FiniteField.card_cartesianDirections_ge_of_exists_card_sub_gt`: existence of
  `y ∈ cartesianDirections A` with `p < #(y • A - A)` implies
  `((#A : ℝ) ^ 2 + 1) / 2 ≤ (#(cartesianDirections A) : ℝ)`.

## Source correspondence

* `directions.tex`:
  * `\label{thm:FancsaliFq}` (lines 147–169): `FiniteField.card_pointSetDirections_ge`,
    `FiniteField.fancsali_sziklai_takats_dichotomy`,
    `FiniteField.fancsali_sziklai_takats_dichotomy_of_vertical`,
    `FiniteField.exists_unrotated_fancsali_counterexample`.
  * `\label{lem:polygeomcriterion}` (lines 208–235, 280–281):
    `FiniteField.algMultiplicity_eq_one_and_geomMultiplicity_eq_one`,
    `FiniteField.card_cartesianDirections_ge_of_exists_card_sub_gt`.
-/

public section

open scoped Finset Pointwise Polynomial

namespace Papers.arxiv_2605_15727

namespace FiniteField

open _root_.FiniteField

/-! ### 1. Polynomial Root-Multiplicity and Degree Helpers -/

section PolyHelpers

variable {F : Type*} [Field F]

private lemma rootMultiplicity_pow_eq_mul {g : Polynomial F} (hg : g ≠ 0) (z : F) (n : ℕ) :
    (g ^ n).rootMultiplicity z = n * g.rootMultiplicity z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hg) hg), ih]
    ring

private lemma sum_le_natDegree_of_pow_X_sub_C_dvd {P : Polynomial F} (hP : P ≠ 0) (Z : Finset F)
    (k : F → ℕ) (hdvd : ∀ z ∈ Z, (Polynomial.X - Polynomial.C z) ^ k z ∣ P) :
    ∑ z ∈ Z, k z ≤ P.natDegree := by
  have hprod_dvd : (∏ z ∈ Z, (Polynomial.X - Polynomial.C z) ^ k z) ∣ P :=
    Finset.prod_dvd_of_coprime
      (fun z₁ _ z₂ _ hne ↦ (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).pow)
      hdvd
  have hdeg_prod : (∏ z ∈ Z, (Polynomial.X - Polynomial.C z) ^ k z).natDegree = ∑ z ∈ Z, k z := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun z _ ↦ (Polynomial.monic_X_sub_C z).pow (k z)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  exact hdeg_prod ▸ Polynomial.natDegree_le_of_dvd hprod_dvd hP

private lemma card_directions_mul_sub_one_add_vertical_le [DecidableEq F] {U : Finset (F × F)}
    {p₀ : F × F} (hp₀ : p₀ ∈ U) (hs : 1 < minGeomMultiplicity U) :
    #(pointSetDirections U) * (minGeomMultiplicity U - 1) +
        #{pt ∈ U.erase p₀ | pt.1 = p₀.1} ≤
      #U - 1 := by
  set D := pointSetDirections U
  set s := minGeomMultiplicity U
  let fiber (y : F) : Finset (F × F) :=
    (U.erase p₀).filter (fun pt ↦ y * pt.1 - pt.2 = y * p₀.1 - p₀.2)
  have hfiber_sub : ∀ y ∈ D, fiber y ⊆ (U.erase p₀).filter (fun pt ↦ pt.1 ≠ p₀.1) := by
    intro y _ pt hpt
    obtain ⟨hpt_er, heq⟩ := Finset.mem_filter.mp hpt
    refine Finset.mem_filter.mpr ⟨hpt_er, fun h1 ↦ (Finset.mem_erase.mp hpt_er).1 ?_⟩
    exact Prod.ext h1 (by rw [h1] at heq; linear_combination -heq)
  have hdisj : (D : Set F).PairwiseDisjoint fiber := by
    intro y₁ hy₁ y₂ hy₂ hne
    refine Finset.disjoint_left.mpr fun pt hpt₁ hpt₂ ↦ hne ?_
    have h1ne : pt.1 ≠ p₀.1 := (Finset.mem_filter.mp (hfiber_sub y₁ hy₁ hpt₁)).2
    have heq₁ := (Finset.mem_filter.mp hpt₁).2
    have heq₂ := (Finset.mem_filter.mp hpt₂).2
    have hmul : (y₁ - y₂) * (pt.1 - p₀.1) = 0 := by linear_combination heq₁ - heq₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h1ne))
  have hfiber_card : ∀ y ∈ D, s - 1 ≤ #(fiber y) := by
    intro y hy
    have herase : fiber y = (U.filter (fun pt ↦ y * pt.1 - pt.2 = y * p₀.1 - p₀.2)).erase p₀ := by
      ext pt; simp [fiber, and_assoc]
    have hp₀_mem : p₀ ∈ U.filter (fun pt ↦ y * pt.1 - pt.2 = y * p₀.1 - p₀.2) := by simp [hp₀]
    have hcard_add : #(fiber y) + 1 = linePointCount U y (y * p₀.1 - p₀.2) := by
      rw [herase, Finset.card_erase_add_one hp₀_mem, linePointCount_eq_card_filter]
    have hpos : 0 < linePointCount U y (y * p₀.1 - p₀.2) := by omega
    have hs_le : s ≤ linePointCount U y (y * p₀.1 - p₀.2) :=
      (minGeomMultiplicity_le_geomMultiplicity hy).trans
        (Nat.le_of_dvd hpos (geomMultiplicity_dvd_linePointCount U y _))
    omega
  have hbiUnion_le : #D * (s - 1) ≤ #((U.erase p₀).filter (fun pt ↦ pt.1 ≠ p₀.1)) := by
    calc #D * (s - 1) = ∑ _y ∈ D, (s - 1) := by simp
      _ ≤ ∑ y ∈ D, #(fiber y) := Finset.sum_le_sum hfiber_card
      _ = #(D.biUnion fiber) := (Finset.card_biUnion hdisj).symm
      _ ≤ #((U.erase p₀).filter (fun pt ↦ pt.1 ≠ p₀.1)) :=
          Finset.card_le_card (Finset.biUnion_subset.mpr hfiber_sub)
  have hpart := Finset.card_filter_add_card_filter_not (s := U.erase p₀)
    (p := fun pt : F × F ↦ pt.1 = p₀.1)
  have hnot_eq : ((U.erase p₀).filter fun pt ↦ ¬pt.1 = p₀.1) =
      (U.erase p₀).filter fun pt ↦ pt.1 ≠ p₀.1 := by
    ext pt; simp
  rw [hnot_eq] at hpart
  have herase_card : #(U.erase p₀) = #U - 1 := Finset.card_erase_of_mem hp₀
  omega

end PolyHelpers

/-! ### 2. Fancsali–Sziklai–Takáts Lower Bound and Dichotomy (`\label{thm:FancsaliFq}`) -/

section FancsaliBounds

variable {F : Type*} [Field F] [Fintype F]

private lemma natDegree_evalY_pointSetRedeiAux_le_card_directions {U : Finset (F × F)} {y : F}
    (hUq : #U ≤ Fintype.card F) (hD : 2 ≤ #(pointSetDirections U))
    (hy : y ∈ pointSetDirections U) :
    (evalY y (pointSetRedeiAux U)).natDegree ≤ #(pointSetDirections U) := by
  classical
  set D := pointSetDirections U
  set Hy := evalY y (pointSetRedeiAux U)
  set h := Hy.natDegree
  have hh2 : 2 ≤ h := two_le_natDegree_evalY_pointSetRedeiAux hD hy
  have hh_lt : h < Fintype.card F :=
    (natDegree_evalY_pointSetRedeiAux_lt (nonempty_of_mem_pointSetDirections hy) y).trans_le hUq
  have hU2 : 2 ≤ #U := two_le_card_of_mem_pointSetDirections hy
  set ch : Polynomial F := (pointSetRedeiAux U).coeff h
  have hHy_ne : Hy ≠ 0 := fun h0 ↦ by simp [h, h0] at hh2
  have hch_ne : ch ≠ 0 := by
    intro h0
    have hev : ch.eval y = Hy.coeff h := (coeff_evalY y (pointSetRedeiAux U) h).symm
    rw [h0, Polynomial.eval_zero] at hev
    exact Polynomial.leadingCoeff_ne_zero.mpr hHy_ne hev.symm
  have hroots : ∀ y' ∈ (Finset.univ : Finset F) \ D, (Polynomial.X - Polynomial.C y') ^ 1 ∣ ch := by
    intro y' hy'
    rw [pow_one, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, ← coeff_evalY,
      evalY_pointSetRedeiAux_of_notMem_pointSetDirections hU2 (Finset.mem_sdiff.mp hy').2,
      Polynomial.coeff_neg, Polynomial.coeff_X, ite_eq_right (by omega), neg_zero]
  have hcard_sdiff : #((Finset.univ : Finset F) \ D) ≤ ch.natDegree := by
    simpa using sum_le_natDegree_of_pow_X_sub_C_dvd hch_ne _ (fun _ ↦ 1) hroots
  have hdeg_ch : ch.natDegree ≤ Fintype.card F - h := natDegree_coeff_pointSetRedeiAux_le U h
  have hsdiff_add : #((Finset.univ : Finset F) \ D) + #D = Fintype.card F := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
  omega

private lemma card_add_algMultiplicity_le_mul_card_directions {U : Finset (F × F)} {y : F}
    (hU : #U < Fintype.card F) (hD : 2 ≤ #(pointSetDirections U))
    (hy : y ∈ pointSetDirections U) :
    #U + algMultiplicity U y ≤ (algMultiplicity U y + 1) * #(pointSetDirections U) := by
  classical
  set q := Fintype.card F
  set p := ringChar F
  set t := algMultiplicity U y
  set Hy := evalY y (pointSetRedeiAux U)
  set h := Hy.natDegree
  have hh2 : 2 ≤ h := two_le_natDegree_evalY_pointSetRedeiAux hD hy
  have hh_le_D : h ≤ #(pointSetDirections U) :=
    natDegree_evalY_pointSetRedeiAux_le_card_directions hU.le hD hy
  obtain ⟨e, hp, hq⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, ht⟩ := exists_algMultiplicity_eq_pow U y
  change t = p ^ k at ht
  have ht_pos : 1 ≤ t := one_le_algMultiplicity U y
  have ht_lt_q : t < q := algMultiplicity_lt_card hU.le hD hy
  have hk_lt_e : k < (e : ℕ) := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by rwa [← ht, ← hq])
  set m := p ^ ((e : ℕ) - k)
  have hm_mul_t : m * t = q := by
    dsimp only [m]; rw [ht, ← pow_add, Nat.sub_add_cancel hk_lt_e.le, ← hq]
  have hp_dvd_m : p ∣ m := dvd_pow_self p (by omega)
  obtain ⟨f, hf_notMem, hHy_eq⟩ := exists_notMem_expand_pow_algMultiplicity hD hy
  change f ∉ (Polynomial.expand F p).range at hf_notMem
  change Hy = f ^ t at hHy_eq
  have hf_ne : f ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hHy_eq
    dsimp only [h] at hh2
    rw [hHy_eq, Polynomial.natDegree_zero] at hh2
    omega
  have hh_eq : h = t * f.natDegree := by
    dsimp only [h]; rw [hHy_eq, Polynomial.natDegree_pow]
  have hf_deg_pos : 1 ≤ f.natDegree := by
    by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hh_eq; omega
  have hf_der_ne : f.derivative ≠ 0 := fun hder ↦
    hf_notMem ⟨f.contract p, Polynomial.expand_contract p hder hp.ne_zero⟩
  set g : Polynomial F := Polynomial.X ^ m + f
  have hXm_der : (Polynomial.X ^ m : Polynomial F).derivative = 0 := by
    have hm0 : (m : F) = 0 := (CharP.cast_eq_zero_iff F p m).mpr hp_dvd_m
    rw [Polynomial.derivative_X_pow, hm0, map_zero, zero_mul]
  have hg_der : g.derivative = f.derivative := by
    dsimp only [g]; rw [map_add, hXm_der, zero_add]
  have hg_der_ne : g.derivative ≠ 0 := hg_der ▸ hf_der_ne
  have hg_ne : g ≠ 0 := fun hg0 ↦ hg_der_ne (by simp [hg0])
  have hg_pow : g ^ t = evalY y (pointSetRedeiPoly U) * evalY y (pointSetRedeiQuot U) := by
    rw [evalY_pointSetRedeiPoly_mul_quot]
    change (Polynomial.X ^ m + f) ^ t = Polynomial.X ^ q + Hy
    rw [ht, add_pow_char_pow, ← pow_mul, ← ht, hm_mul_t, hHy_eq]
  set Z := U.image (fun pt : F × F ↦ y * pt.1 - pt.2)
  have hsum_U : ∑ z ∈ Z, linePointCount U y z = #U := sum_image_linePointCount U y
  have hmult_le : ∀ z ∈ Z, linePointCount U y z ≤ t * g.rootMultiplicity z := by
    intro z _
    rw [← rootMultiplicity_evalY_pointSetRedeiPoly, ← rootMultiplicity_pow_eq_mul hg_ne z t]
    exact (Polynomial.le_rootMultiplicity_iff (pow_ne_zero t hg_ne)).mpr
      (hg_pow ▸ dvd_mul_of_dvd_left (Polynomial.pow_rootMultiplicity_dvd _ z) _)
  have hmu_pos : ∀ z ∈ Z, 1 ≤ g.rootMultiplicity z := by
    intro z hz
    obtain ⟨pt, hpt, rfl⟩ := Finset.mem_image.mp hz
    have hpos : 0 < linePointCount U y (y * pt.1 - pt.2) :=
      linePointCount_pos_iff.mpr ⟨pt, hpt, rfl⟩
    have hle := hmult_le _ hz
    by_contra h0
    simp [Nat.eq_zero_of_not_pos h0] at hle
    omega
  have hsum_der : ∑ z ∈ Z, (g.rootMultiplicity z - 1) ≤ f.natDegree - 1 := by
    refine (sum_le_natDegree_of_pow_X_sub_C_dvd hg_der_ne Z (fun z ↦ g.rootMultiplicity z - 1)
      fun z _ ↦ Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd
        (Polynomial.pow_rootMultiplicity_dvd g z)).trans ?_
    rw [hg_der]
    exact Polynomial.natDegree_derivative_le f
  have hHyX_deg : (Hy + Polynomial.X).natDegree = h :=
    Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X]; exact hh2)
  have hHyX_ne : Hy + Polynomial.X ≠ 0 := fun h0 ↦ by simp [h0] at hHyX_deg; omega
  have hcard_Z : #Z ≤ h := by
    have hdvd_HyX : ∀ z ∈ Z, (Polynomial.X - Polynomial.C z) ^ 1 ∣ Hy + Polynomial.X := by
      intro z hz
      obtain ⟨pt, hpt, rfl⟩ := Finset.mem_image.mp hz
      set z₀ := y * pt.1 - pt.2
      have hpos : 1 ≤ (evalY y (pointSetRedeiPoly U)).rootMultiplicity z₀ := by
        rw [rootMultiplicity_evalY_pointSetRedeiPoly]
        exact linePointCount_pos_iff.mpr ⟨pt, hpt, rfl⟩
      have hdvd1 : Polynomial.X - Polynomial.C z₀ ∣ evalY y (pointSetRedeiPoly U) := by
        have hdvd_pow := dvd_trans (pow_dvd_pow (Polynomial.X - Polynomial.C z₀) hpos)
          (Polynomial.pow_rootMultiplicity_dvd (evalY y (pointSetRedeiPoly U)) z₀)
        rwa [pow_one] at hdvd_pow
      have hdvdP : Polynomial.X - Polynomial.C z₀ ∣ Polynomial.X ^ q + Hy := by
        change Polynomial.X - Polynomial.C z₀ ∣
          Polynomial.X ^ Fintype.card F + evalY y (pointSetRedeiAux U)
        rw [← evalY_pointSetRedeiPoly_mul_quot]
        exact dvd_mul_of_dvd_left hdvd1 _
      have hev0 := Polynomial.dvd_iff_isRoot.mp hdvdP
      rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        FiniteField.pow_card] at hev0
      rw [pow_one, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_add,
        Polynomial.eval_X, add_comm]
      exact hev0
    have hle := sum_le_natDegree_of_pow_X_sub_C_dvd hHyX_ne Z (fun _ ↦ 1) hdvd_HyX
    simpa [hHyX_deg] using hle
  have hsum_mu : ∑ z ∈ Z, g.rootMultiplicity z = #Z + ∑ z ∈ Z, (g.rootMultiplicity z - 1) := by
    have hsplit : ∀ z ∈ Z, g.rootMultiplicity z = 1 + (g.rootMultiplicity z - 1) :=
      fun z hz ↦ by have := hmu_pos z hz; omega
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    simp
  have hU_le : #U ≤ t * (#Z + ∑ z ∈ Z, (g.rootMultiplicity z - 1)) := by
    rw [← hsum_mu, Finset.mul_sum, ← hsum_U]
    exact Finset.sum_le_sum hmult_le
  have h_arith : t * (h + (f.natDegree - 1)) + t = (t + 1) * h := by
    have hth : t ≤ h := by rw [hh_eq]; exact Nat.le_mul_of_pos_right t hf_deg_pos
    rw [mul_add, Nat.mul_sub_one, ← hh_eq, add_assoc, Nat.sub_add_cancel hth]
    ring
  calc #U + t ≤ t * (#Z + ∑ z ∈ Z, (g.rootMultiplicity z - 1)) + t :=
        Nat.add_le_add_right hU_le t
    _ ≤ t * (h + (f.natDegree - 1)) + t :=
        Nat.add_le_add_right (Nat.mul_le_mul_left t (Nat.add_le_add hcard_Z hsum_der)) t
    _ = (t + 1) * h := h_arith
    _ ≤ (t + 1) * #(pointSetDirections U) := Nat.mul_le_mul_left (t + 1) hh_le_D

/-- For any point set `U : Finset (F × F)` over a finite field `F` with `#U < Fintype.card F` and
`2 ≤ #(pointSetDirections U)`, the number of determined directions is bounded below by
`((#U : ℝ) - 1) / ((minAlgMultiplicity U : ℝ) + 1) + 1`. -/
theorem card_pointSetDirections_ge {U : Finset (F × F)} (hU : #U < Fintype.card F)
    (hD : 2 ≤ #(pointSetDirections U)) :
    ((#U : ℝ) - 1) / ((minAlgMultiplicity U : ℝ) + 1) + 1 ≤ (#(pointSetDirections U) : ℝ) := by
  have hDne : (pointSetDirections U).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y, hy, hty⟩ := exists_mem_pointSetDirections_algMultiplicity_eq hDne
  have hnat := card_add_algMultiplicity_le_mul_card_directions hU hD hy
  rw [hty] at hnat
  have hreal : (#U : ℝ) + (minAlgMultiplicity U : ℝ) ≤
      ((minAlgMultiplicity U : ℝ) + 1) * (#(pointSetDirections U) : ℝ) := by exact_mod_cast hnat
  have hpos : (0 : ℝ) < (minAlgMultiplicity U : ℝ) + 1 := by positivity
  rw [div_add_one hpos.ne', div_le_iff₀ hpos]
  linarith

/-- Dichotomy for the number of directions determined by an arbitrary planar point set
`U : Finset (F × F)` over a finite field `F` with `#U < Fintype.card F` and
`2 ≤ #(pointSetDirections U)`: either `minGeomMultiplicity U = 1` and
`#(pointSetDirections U) ≤ Fintype.card F`, or `1 < minGeomMultiplicity U` and
`(#(pointSetDirections U) : ℝ) ≤ ((#U : ℝ) - 1) / ((minGeomMultiplicity U : ℝ) - 1)`. -/
theorem fancsali_sziklai_takats_dichotomy {U : Finset (F × F)} (hU : #U < Fintype.card F)
    (hD : 2 ≤ #(pointSetDirections U)) :
    (1 = minGeomMultiplicity U ∧
      minGeomMultiplicity U ≤ minAlgMultiplicity U ∧
      minAlgMultiplicity U < Fintype.card F ∧
      ((#U : ℝ) - 1) / ((minAlgMultiplicity U : ℝ) + 1) + 1 ≤ (#(pointSetDirections U) : ℝ) ∧
      #(pointSetDirections U) ≤ Fintype.card F) ∨
    (1 < minGeomMultiplicity U ∧
      minGeomMultiplicity U ≤ minAlgMultiplicity U ∧
      minAlgMultiplicity U < Fintype.card F ∧
      ((#U : ℝ) - 1) / ((minAlgMultiplicity U : ℝ) + 1) + 1 ≤ (#(pointSetDirections U) : ℝ) ∧
      (#(pointSetDirections U) : ℝ) ≤ ((#U : ℝ) - 1) / ((minGeomMultiplicity U : ℝ) - 1)) := by
  classical
  have hs_ge : 1 ≤ minGeomMultiplicity U := one_le_minGeomMultiplicity U
  have hst : minGeomMultiplicity U ≤ minAlgMultiplicity U :=
    minGeomMultiplicity_le_minAlgMultiplicity hU.le
  have htq : minAlgMultiplicity U < Fintype.card F := minAlgMultiplicity_lt_card hU.le hD
  have hlow := card_pointSetDirections_ge hU hD
  by_cases hs : 1 < minGeomMultiplicity U
  · right
    refine ⟨hs, hst, htq, hlow, ?_⟩
    obtain ⟨y₀, hy₀⟩ : (pointSetDirections U).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p₀, hp₀⟩ := nonempty_of_mem_pointSetDirections hy₀
    have hU_pos : 1 ≤ #U := Finset.card_pos.mpr ⟨p₀, hp₀⟩
    have hbound := card_directions_mul_sub_one_add_vertical_le hp₀ hs
    have hmul_nat : #(pointSetDirections U) * (minGeomMultiplicity U - 1) ≤ #U - 1 := by omega
    have hmul_real : (#(pointSetDirections U) : ℝ) * ((minGeomMultiplicity U : ℝ) - 1) ≤
        (#U : ℝ) - 1 := by
      have hcast : ((#(pointSetDirections U) * (minGeomMultiplicity U - 1) : ℕ) : ℝ) ≤
          ((#U - 1 : ℕ) : ℝ) := by exact_mod_cast hmul_nat
      rwa [Nat.cast_mul, Nat.cast_sub hs.le, Nat.cast_sub hU_pos, Nat.cast_one] at hcast
    have hs_pos : (0 : ℝ) < (minGeomMultiplicity U : ℝ) - 1 := by
      have : (1 : ℝ) < (minGeomMultiplicity U : ℝ) := by exact_mod_cast hs
      linarith
    exact (le_div_iff₀ hs_pos).mpr hmul_real
  · left
    exact ⟨by omega, hst, htq, hlow, Finset.card_le_univ _⟩

/-- Coordinate-normalized Fancsali–Sziklai–Takáts dichotomy: when `U : Finset (F × F)` satisfies
`#U < Fintype.card F` and `2 ≤ #(pointSetDirections U)`, determines the vertical direction, and
meets every vertical line in `0 mod minGeomMultiplicity U` points, the `1 < minGeomMultiplicity U`
branch satisfies the upper bound
`(#(pointSetDirections U) : ℝ) ≤ ((#U : ℝ) - 1) / ((minGeomMultiplicity U : ℝ) - 1) - 1`. -/
theorem fancsali_sziklai_takats_dichotomy_of_vertical {U : Finset (F × F)}
    (hU : #U < Fintype.card F) (hD : 2 ≤ #(pointSetDirections U))
    (hvert : ∃ p₁ ∈ U, ∃ p₂ ∈ U, p₁.1 = p₂.1 ∧ p₁.2 ≠ p₂.2)
    (hvdvd : ∀ x : F, minGeomMultiplicity U ∣ {p : F × F | p ∈ U ∧ p.1 = x}.ncard) :
    (1 = minGeomMultiplicity U ∧
      minGeomMultiplicity U ≤ minAlgMultiplicity U ∧
      minAlgMultiplicity U < Fintype.card F ∧
      ((#U : ℝ) - 1) / ((minAlgMultiplicity U : ℝ) + 1) + 1 ≤ (#(pointSetDirections U) : ℝ) ∧
      #(pointSetDirections U) ≤ Fintype.card F) ∨
    (1 < minGeomMultiplicity U ∧
      minGeomMultiplicity U ≤ minAlgMultiplicity U ∧
      minAlgMultiplicity U < Fintype.card F ∧
      ((#U : ℝ) - 1) / ((minAlgMultiplicity U : ℝ) + 1) + 1 ≤ (#(pointSetDirections U) : ℝ) ∧
      (#(pointSetDirections U) : ℝ) ≤
        ((#U : ℝ) - 1) / ((minGeomMultiplicity U : ℝ) - 1) - 1) := by
  classical
  have hs_ge : 1 ≤ minGeomMultiplicity U := one_le_minGeomMultiplicity U
  have hst : minGeomMultiplicity U ≤ minAlgMultiplicity U :=
    minGeomMultiplicity_le_minAlgMultiplicity hU.le
  have htq : minAlgMultiplicity U < Fintype.card F := minAlgMultiplicity_lt_card hU.le hD
  have hlow := card_pointSetDirections_ge hU hD
  by_cases hs : 1 < minGeomMultiplicity U
  · right
    refine ⟨hs, hst, htq, hlow, ?_⟩
    obtain ⟨p₀, hp₀, p₂, hp₂, hx12, hy12⟩ := hvert
    have hU_pos : 1 ≤ #U := Finset.card_pos.mpr ⟨p₀, hp₀⟩
    have hbound := card_directions_mul_sub_one_add_vertical_le hp₀ hs
    have hp₂_mem : p₂ ∈ (U.erase p₀).filter (fun pt ↦ pt.1 = p₀.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h ↦ hy12 (by rw [h]), hp₂⟩, hx12.symm⟩
    have hncard_eq : {p : F × F | p ∈ U ∧ p.1 = p₀.1}.ncard =
        #{pt ∈ U.erase p₀ | pt.1 = p₀.1} + 1 := by
      have hset : {p : F × F | p ∈ U ∧ p.1 = p₀.1} = ↑(U.filter (fun pt ↦ pt.1 = p₀.1)) := by
        ext p; simp
      have her : (U.erase p₀).filter (fun pt ↦ pt.1 = p₀.1) =
          (U.filter (fun pt ↦ pt.1 = p₀.1)).erase p₀ := by
        ext p; simp [and_assoc]
      rw [hset, Set.ncard_coe_finset, her, Finset.card_erase_add_one (by simp [hp₀])]
    have hvert_ge : minGeomMultiplicity U - 1 ≤ #{pt ∈ U.erase p₀ | pt.1 = p₀.1} := by
      have hdvd := hvdvd p₀.1
      rw [hncard_eq] at hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hmul_nat :
        (#(pointSetDirections U) + 1) * (minGeomMultiplicity U - 1) ≤ #U - 1 := by
      rw [add_one_mul]
      omega
    have hmul_real : ((#(pointSetDirections U) : ℝ) + 1) * ((minGeomMultiplicity U : ℝ) - 1) ≤
        (#U : ℝ) - 1 := by
      have hcast : (((#(pointSetDirections U) + 1) * (minGeomMultiplicity U - 1) : ℕ) : ℝ) ≤
          ((#U - 1 : ℕ) : ℝ) := by exact_mod_cast hmul_nat
      rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hs.le,
        Nat.cast_sub hU_pos, Nat.cast_one] at hcast
    have hs_pos : (0 : ℝ) < (minGeomMultiplicity U : ℝ) - 1 := by
      have : (1 : ℝ) < (minGeomMultiplicity U : ℝ) := by exact_mod_cast hs
      linarith
    have hdiv := (le_div_iff₀ hs_pos).mpr hmul_real
    linarith
  · left
    exact ⟨by omega, hst, htq, hlow, Finset.card_le_univ _⟩

end FancsaliBounds

/-! ### 3. Unrotated Counterexample over `GaloisField 3 3` (`\mathbb{F}_{27}`) -/

section Counterexample

/-- Scoped `Fintype` instance on `GaloisField p n` constructed from its `Finite` instance. -/
noncomputable scoped instance instFintypeGaloisField (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Fintype (GaloisField p n) :=
  Fintype.ofFinite (GaloisField p n)

private abbrev GF27 := GaloisField 3 3

private noncomputable def primeSubfieldFinset : Finset GF27 :=
  (Finset.univ : Finset (ZMod 3)).map
    ⟨algebraMap (ZMod 3) GF27, (algebraMap (ZMod 3) GF27).injective⟩

private lemma card_gf27 : Fintype.card GF27 = 27 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 3 3 (by decide)]
  norm_num

private lemma card_primeSubfieldFinset : #primeSubfieldFinset = 3 := by
  simp [primeSubfieldFinset]

private lemma mem_primeSubfieldFinset_iff {x : GF27} :
    x ∈ primeSubfieldFinset ↔ ∃ c : ZMod 3, algebraMap (ZMod 3) GF27 c = x := by
  simp [primeSubfieldFinset]

private lemma zero_mem_primeSubfieldFinset : (0 : GF27) ∈ primeSubfieldFinset :=
  mem_primeSubfieldFinset_iff.mpr ⟨0, map_zero _⟩

private lemma add_mem_primeSubfieldFinset {x y : GF27} (hx : x ∈ primeSubfieldFinset)
    (hy : y ∈ primeSubfieldFinset) : x + y ∈ primeSubfieldFinset := by
  obtain ⟨cx, rfl⟩ := mem_primeSubfieldFinset_iff.mp hx
  obtain ⟨cy, rfl⟩ := mem_primeSubfieldFinset_iff.mp hy
  exact mem_primeSubfieldFinset_iff.mpr ⟨cx + cy, map_add _ cx cy⟩

private lemma neg_mem_primeSubfieldFinset {x : GF27} (hx : x ∈ primeSubfieldFinset) :
    -x ∈ primeSubfieldFinset := by
  obtain ⟨cx, rfl⟩ := mem_primeSubfieldFinset_iff.mp hx
  exact mem_primeSubfieldFinset_iff.mpr ⟨-cx, map_neg _ cx⟩

private lemma sub_mem_primeSubfieldFinset {x y : GF27} (hx : x ∈ primeSubfieldFinset)
    (hy : y ∈ primeSubfieldFinset) : x - y ∈ primeSubfieldFinset := by
  obtain ⟨cx, rfl⟩ := mem_primeSubfieldFinset_iff.mp hx
  obtain ⟨cy, rfl⟩ := mem_primeSubfieldFinset_iff.mp hy
  exact mem_primeSubfieldFinset_iff.mpr ⟨cx - cy, map_sub _ cx cy⟩

private lemma mul_mem_primeSubfieldFinset {x y : GF27} (hx : x ∈ primeSubfieldFinset)
    (hy : y ∈ primeSubfieldFinset) : x * y ∈ primeSubfieldFinset := by
  obtain ⟨cx, rfl⟩ := mem_primeSubfieldFinset_iff.mp hx
  obtain ⟨cy, rfl⟩ := mem_primeSubfieldFinset_iff.mp hy
  exact mem_primeSubfieldFinset_iff.mpr ⟨cx * cy, map_mul _ cx cy⟩

private lemma inv_mem_primeSubfieldFinset {x : GF27} (hx : x ∈ primeSubfieldFinset) :
    x⁻¹ ∈ primeSubfieldFinset := by
  obtain ⟨cx, rfl⟩ := mem_primeSubfieldFinset_iff.mp hx
  exact mem_primeSubfieldFinset_iff.mpr ⟨cx⁻¹, map_inv₀ _ cx⟩

private lemma counterexampleShear_injective (α : GF27) :
    Function.Injective (fun uv : GF27 × GF27 ↦ (uv.1 + α * uv.2, uv.2)) := by
  intro uv₁ uv₂ h
  obtain ⟨hu, hv⟩ := Prod.mk.inj h
  rw [hv] at hu
  exact Prod.ext (add_right_cancel hu) hv

private noncomputable def counterexamplePlane (α : GF27) : Finset (GF27 × GF27) :=
  (primeSubfieldFinset ×ˢ primeSubfieldFinset).map
    ⟨fun uv ↦ (uv.1 + α * uv.2, uv.2), counterexampleShear_injective α⟩

private lemma linePointCount_counterexamplePlane_zero [DecidableEq GF27] {α : GF27} (z : GF27) :
    linePointCount (counterexamplePlane α) 0 z =
      if -z ∈ primeSubfieldFinset then 3 else 0 := by
  rw [linePointCount_eq_card_filter, counterexamplePlane, Finset.filter_map, Finset.card_map]
  have hpred : ∀ uv : GF27 × GF27,
      (0 * (uv.1 + α * uv.2) - uv.2 = z) ↔ uv.2 = -z := fun uv ↦ by
    rw [zero_mul, zero_sub]
    exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  simp_rw [Function.comp_apply, Function.Embedding.coeFn_mk, hpred]
  split_ifs with hmz
  · have hprod : ((primeSubfieldFinset ×ˢ primeSubfieldFinset).filter fun uv ↦ uv.2 = -z) =
        primeSubfieldFinset ×ˢ {-z} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
      exact ⟨fun ⟨⟨hu, _⟩, hv⟩ ↦ ⟨hu, hv⟩, fun ⟨hu, hv⟩ ↦ ⟨⟨hu, hv.symm ▸ hmz⟩, hv⟩⟩
    rw [hprod, Finset.card_product, Finset.card_singleton, card_primeSubfieldFinset]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨u, v⟩ huv hvz
    exact hmz (hvz ▸ (Finset.mem_product.mp huv).2)

private lemma linePointCount_counterexamplePlane_inv [DecidableEq GF27] {α w : GF27}
    (hα : α ∉ primeSubfieldFinset) (hw : w ∈ primeSubfieldFinset) (z : GF27) :
    linePointCount (counterexamplePlane α) (w + α)⁻¹ z =
      if (w + α) * z ∈ primeSubfieldFinset then 3 else 0 := by
  have hwa_ne : w + α ≠ 0 := fun h0 ↦
    hα (by rw [show α = -w by linear_combination h0]; exact neg_mem_primeSubfieldFinset hw)
  rw [linePointCount_eq_card_filter, counterexamplePlane, Finset.filter_map, Finset.card_map]
  set c := (w + α) * z
  have hpred : ∀ uv : GF27 × GF27,
      ((w + α)⁻¹ * (uv.1 + α * uv.2) - uv.2 = z) ↔ uv.1 = c + w * uv.2 := by
    intro ⟨u, v⟩
    rw [sub_eq_iff_eq_add, inv_mul_eq_iff_eq_mul₀ hwa_ne]
    exact ⟨fun h ↦ by dsimp only [c]; linear_combination h,
      fun h ↦ by dsimp only [c]; linear_combination h⟩
  simp_rw [Function.comp_apply, Function.Embedding.coeFn_mk, hpred]
  split_ifs with hc
  · have hbij : ((primeSubfieldFinset ×ˢ primeSubfieldFinset).filter
        fun uv ↦ uv.1 = c + w * uv.2) =
        primeSubfieldFinset.map ⟨fun v ↦ (c + w * v, v),
          fun v₁ v₂ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map]
      exact ⟨fun ⟨⟨_, hv⟩, hu⟩ ↦ ⟨v, hv, Prod.ext hu.symm rfl⟩,
        fun ⟨v', hv', huv⟩ ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj huv
          exact ⟨⟨add_mem_primeSubfieldFinset hc (mul_mem_primeSubfieldFinset hw hv'), hv'⟩, rfl⟩⟩
    rw [hbij, Finset.card_map, card_primeSubfieldFinset]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨u, v⟩ huv huv_eq
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    refine hc ?_
    have hsub : u - w * v = c := by linear_combination huv_eq
    exact hsub ▸ sub_mem_primeSubfieldFinset hu (mul_mem_primeSubfieldFinset hw hv)

private lemma pointSetDirections_counterexamplePlane [DecidableEq GF27] {α : GF27}
    (hα : α ∉ primeSubfieldFinset) :
    pointSetDirections (counterexamplePlane α) =
      insert 0 (primeSubfieldFinset.image fun w ↦ (w + α)⁻¹) := by
  ext y
  rw [mem_pointSetDirections_iff_exists_two_le_linePointCount, Finset.mem_insert,
    Finset.mem_image]
  constructor
  · rintro ⟨z, hz⟩
    by_cases hy0 : y = 0
    · exact Or.inl hy0
    · right
      rw [linePointCount_eq_card_filter] at hz
      have hlt1 : 1 < #{p ∈ counterexamplePlane α | y * p.1 - p.2 = z} := by omega
      obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp hlt1
      obtain ⟨hp₁U, heq₁⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hp₂U, heq₂⟩ := Finset.mem_filter.mp hp₂
      rw [counterexamplePlane] at hp₁U hp₂U
      obtain ⟨⟨u₁, v₁⟩, huv₁, rfl⟩ := Finset.mem_map.mp hp₁U
      obtain ⟨⟨u₂, v₂⟩, huv₂, rfl⟩ := Finset.mem_map.mp hp₂U
      simp only [Function.Embedding.coeFn_mk] at heq₁ heq₂
      obtain ⟨hu₁, hv₁⟩ := Finset.mem_product.mp huv₁
      obtain ⟨hu₂, hv₂⟩ := Finset.mem_product.mp huv₂
      have hdiff : y * ((u₁ - u₂) + α * (v₁ - v₂)) = v₁ - v₂ := by
        linear_combination heq₁ - heq₂
      have hv_ne : v₁ ≠ v₂ := by
        intro hv_eq
        rw [hv_eq, sub_self, mul_zero, add_zero, mul_eq_zero] at hdiff
        have hu_eq : u₁ = u₂ := sub_eq_zero.mp (hdiff.resolve_left hy0)
        exact hne (by simp [hu_eq, hv_eq])
      have hv_sub_ne : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hv_ne
      set w := (u₁ - u₂) * (v₁ - v₂)⁻¹
      have hw_mem : w ∈ primeSubfieldFinset :=
        mul_mem_primeSubfieldFinset (sub_mem_primeSubfieldFinset hu₁ hu₂)
          (inv_mem_primeSubfieldFinset (sub_mem_primeSubfieldFinset hv₁ hv₂))
      have hy_mul : y * (w + α) = 1 := by
        apply mul_right_cancel₀ hv_sub_ne
        rw [one_mul, mul_assoc, add_mul]
        dsimp only [w]
        rw [inv_mul_cancel_right₀ hv_sub_ne]
        exact hdiff
      have hwa_ne : w + α ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hy_mul; exact zero_ne_one hy_mul
      refine ⟨w, hw_mem, ?_⟩
      exact mul_right_cancel₀ hwa_ne (by rw [inv_mul_cancel₀ hwa_ne, hy_mul])
  · rintro (rfl | ⟨w, hw, rfl⟩)
    · refine ⟨0, ?_⟩
      rw [linePointCount_counterexamplePlane_zero, neg_zero,
        ite_eq_left zero_mem_primeSubfieldFinset]
      omega
    · refine ⟨0, ?_⟩
      rw [linePointCount_counterexamplePlane_inv hα hw, mul_zero,
        ite_eq_left zero_mem_primeSubfieldFinset]
      omega

private lemma geomMultiplicity_counterexamplePlane {α : GF27} (hα : α ∉ primeSubfieldFinset)
    {y : GF27} (hy : y ∈ pointSetDirections (counterexamplePlane α)) :
    geomMultiplicity (counterexamplePlane α) y = 3 := by
  classical
  have hchar : ringChar GF27 = 3 := ringChar.eq GF27 3
  have hUne : (counterexamplePlane α).Nonempty := nonempty_of_mem_pointSetDirections hy
  have hline : linePointCount (counterexamplePlane α) y 0 = 3 ∧
      ∀ z : GF27, 3 ∣ linePointCount (counterexamplePlane α) y z := by
    rw [pointSetDirections_counterexamplePlane hα, Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨w, hw, rfl⟩
    · refine ⟨?_, fun z ↦ ?_⟩
      · rw [linePointCount_counterexamplePlane_zero, neg_zero,
          ite_eq_left zero_mem_primeSubfieldFinset]
      · rw [linePointCount_counterexamplePlane_zero]; split_ifs <;> simp
    · refine ⟨?_, fun z ↦ ?_⟩
      · rw [linePointCount_counterexamplePlane_inv hα hw, mul_zero,
          ite_eq_left zero_mem_primeSubfieldFinset]
      · rw [linePointCount_counterexamplePlane_inv hα hw]; split_ifs <;> simp
  obtain ⟨e, he⟩ := exists_geomMultiplicity_eq_pow (counterexamplePlane α) y
  rw [hchar] at he
  have hdvd3 : 3 ^ e ∣ 3 := by
    have h0 := geomMultiplicity_dvd_linePointCount (counterexamplePlane α) y 0
    rwa [he, hline.1] at h0
  have he_le : e ≤ 1 := by
    by_contra hgt
    have h9 : 9 ≤ 3 ^ e := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    have hle3 := Nat.le_of_dvd (by omega) hdvd3
    omega
  rcases e with _ | _ | e
  · exfalso
    obtain ⟨z, hz⟩ := exists_not_mul_geomMultiplicity_dvd_linePointCount hUne y
    rw [hchar, he, pow_zero, mul_one] at hz
    exact hz (hline.2 z)
  · rw [he, pow_one]
  · omega

/-- There exists an unrotated planar point set `U` in `GaloisField 3 3 × GaloisField 3 3` of size
`9 < 27` with `2 ≤ #(pointSetDirections U)` and `1 < minGeomMultiplicity U` violating the
coordinate-normalized `- 1` upper bound
`(#(pointSetDirections U) : ℝ) ≤ ((#U : ℝ) - 1) / ((minGeomMultiplicity U : ℝ) - 1) - 1`. -/
theorem exists_unrotated_fancsali_counterexample :
    ∃ U : Finset (GaloisField 3 3 × GaloisField 3 3),
      #U < Fintype.card (GaloisField 3 3) ∧
      2 ≤ #(pointSetDirections U) ∧
      1 < minGeomMultiplicity U ∧
      minGeomMultiplicity U ≤ minAlgMultiplicity U ∧
      minAlgMultiplicity U < Fintype.card (GaloisField 3 3) ∧
      ¬ ((#(pointSetDirections U) : ℝ) ≤
        ((#U : ℝ) - 1) / ((minGeomMultiplicity U : ℝ) - 1) - 1) := by
  classical
  have hex_α : ∃ α : GF27, α ∉ primeSubfieldFinset := by
    by_contra hall
    push Not at hall
    have hle : #(Finset.univ : Finset GF27) ≤ #primeSubfieldFinset :=
      Finset.card_le_card fun x _ ↦ hall x
    rw [Finset.card_univ, card_gf27, card_primeSubfieldFinset] at hle
    omega
  obtain ⟨α, hα⟩ := hex_α
  set U := counterexamplePlane α
  have hcard_U : #U = 9 := by
    simp [U, counterexamplePlane, card_primeSubfieldFinset]
  have hU_lt : #U < Fintype.card GF27 := by rw [hcard_U, card_gf27]; omega
  have hcard_D : #(pointSetDirections U) = 4 := by
    rw [pointSetDirections_counterexamplePlane hα, Finset.card_insert_of_notMem,
      Finset.card_image_of_injOn, card_primeSubfieldFinset]
    · intro w₁ hw₁ w₂ hw₂ heq
      have hwa₁ : w₁ + α ≠ 0 := fun h0 ↦
        hα (by rw [show α = -w₁ by linear_combination h0]; exact neg_mem_primeSubfieldFinset hw₁)
      have hwa₂ : w₂ + α ≠ 0 := fun h0 ↦
        hα (by rw [show α = -w₂ by linear_combination h0]; exact neg_mem_primeSubfieldFinset hw₂)
      exact add_right_cancel (inv_inj.mp heq)
    · rw [Finset.mem_image]
      rintro ⟨w, hw, hw0⟩
      have hwa : w + α ≠ 0 := fun h0 ↦
        hα (by rw [show α = -w by linear_combination h0]; exact neg_mem_primeSubfieldFinset hw)
      exact inv_ne_zero hwa hw0
  have hD2 : 2 ≤ #(pointSetDirections U) := by rw [hcard_D]; omega
  have hs_eq : minGeomMultiplicity U = 3 := by
    obtain ⟨y, hy, hsy⟩ := exists_mem_pointSetDirections_geomMultiplicity_eq
      (Finset.card_pos.mp (by omega : 0 < #(pointSetDirections U)))
    rw [← hsy, geomMultiplicity_counterexamplePlane hα hy]
  refine ⟨U, hU_lt, hD2, by rw [hs_eq]; omega,
    minGeomMultiplicity_le_minAlgMultiplicity hU_lt.le,
    minAlgMultiplicity_lt_card hU_lt.le hD2, ?_⟩
  rw [hcard_D, hcard_U, hs_eq]
  norm_num

end Counterexample

/-! ### 4. Cartesian Product Multiplicity Criterion (`\label{lem:polygeomcriterion}`) -/

section CartesianCriterion

/-- Over a finite field `F` of cardinality `p ^ 2` (`p` prime), if `A : Finset F` has `#A < p` and
`y ∈ cartesianDirections A` satisfies `p < #(y • A - A)`, then both the algebraic and geometric
multiplicities of `A ×ˢ A` in direction `y` equal `1`. -/
theorem algMultiplicity_eq_one_and_geomMultiplicity_eq_one
    {p : ℕ} (hp : p.Prime) {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = p ^ 2) {A : Finset F} (hA : #A < p)
    {y : F} (hy : y ∈ cartesianDirections A) (hyA : p < #(y • A - A)) :
    algMultiplicity (A ×ˢ A) y = 1 ∧ geomMultiplicity (A ×ˢ A) y = 1 := by
  have hchar : ringChar F = p := by
    obtain ⟨n, hp_char, hcard⟩ := FiniteField.card F (ringChar F)
    have hdvd_pow : ringChar F ∣ p ^ 2 := by
      rw [← hq, hcard]
      exact dvd_pow_self _ n.ne_zero
    exact ((Nat.dvd_prime hp).mp (hp_char.dvd_of_dvd_pow hdvd_pow)).resolve_left hp_char.ne_one
  have hA2 : 2 ≤ #A := by
    obtain ⟨_, _, _, _, a₃, ha₃, a₄, ha₄, hne, _⟩ := mem_cartesianDirections_iff.mp hy
    exact Finset.one_lt_card.mpr ⟨a₃, ha₃, a₄, ha₄, hne⟩
  have hyU : y ∈ pointSetDirections (A ×ˢ A) := by rwa [pointSetDirections_product]
  have hD : 2 ≤ #(pointSetDirections (A ×ˢ A)) := by
    rw [pointSetDirections_product]
    exact two_le_card_cartesianDirections hA2
  have hU_lt : #(A ×ˢ A) < Fintype.card F := by
    rw [Finset.card_product, ← sq, hq]
    exact Nat.pow_lt_pow_left hA two_ne_zero
  have hs1 : geomMultiplicity (A ×ˢ A) y = 1 := by
    obtain ⟨e, he⟩ := exists_geomMultiplicity_eq_pow (A ×ˢ A) y
    rw [hchar] at he
    obtain ⟨z₀, hz₀⟩ : (y • A - A).Nonempty := Finset.card_pos.mp (by omega)
    have hpos : 0 < linePointCount (A ×ˢ A) y z₀ := linePointCount_product_pos_iff.mpr hz₀
    have hlt : linePointCount (A ×ˢ A) y z₀ < p :=
      (linePointCount_product_le_card A y z₀).trans_lt hA
    have hdvd : p ^ e ∣ linePointCount (A ×ˢ A) y z₀ :=
      he ▸ geomMultiplicity_dvd_linePointCount (A ×ˢ A) y z₀
    have hpe_lt : p ^ e < p ^ 1 := (Nat.le_of_dvd hpos hdvd).trans_lt (by simpa using hlt)
    have he0 : e = 0 := by
      have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpe_lt
      omega
    rw [he, he0, pow_zero]
  refine ⟨?_, hs1⟩
  obtain ⟨e, he⟩ := exists_algMultiplicity_eq_pow (A ×ˢ A) y
  rw [hchar] at he
  by_contra ht_ne
  have he_pos : 1 ≤ e := by
    rcases e with _ | e
    · exact absurd (by rw [he, pow_zero]) ht_ne
    · omega
  obtain ⟨f, _, hHy⟩ := exists_notMem_expand_pow_algMultiplicity hD hyU
  have : Fact p.Prime := ⟨hp⟩
  have hcharP : CharP F p := hchar ▸ ringChar.charP F
  set Ry := evalY y (pointSetRedeiPoly (A ×ˢ A))
  set Qy := evalY y (pointSetRedeiQuot (A ×ˢ A))
  have hRy_ne : Ry ≠ 0 := (monic_evalY_pointSetRedeiPoly _ y).ne_zero
  have hQy_ne : Qy ≠ 0 := (monic_evalY_pointSetRedeiQuot hU_lt.le y).ne_zero
  set g : Polynomial F := Polynomial.X ^ p + f ^ (p ^ (e - 1))
  have hRQ_eq : Ry * Qy = g ^ p := by
    rw [evalY_pointSetRedeiPoly_mul_quot, hq, hHy, he]
    dsimp only [g]
    rw [add_pow_char, ← pow_mul, ← pow_mul, ← sq, ← pow_succ, Nat.sub_add_cancel he_pos]
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, zero_pow hp.ne_zero] at hRQ_eq
    exact mul_ne_zero hRy_ne hQy_ne hRQ_eq
  have hp_le : ∀ z ∈ y • A - A,
      p ≤ linePointCount (A ×ˢ A) y z + Qy.rootMultiplicity z := by
    intro z hz
    have hrm_eq : (Ry * Qy).rootMultiplicity z =
        linePointCount (A ×ˢ A) y z + Qy.rootMultiplicity z := by
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hRy_ne hQy_ne),
        rootMultiplicity_evalY_pointSetRedeiPoly]
    have hpos : 0 < (Ry * Qy).rootMultiplicity z := by
      rw [hrm_eq]
      exact Nat.add_pos_left (linePointCount_product_pos_iff.mpr hz) _
    have hdvd : p ∣ (Ry * Qy).rootMultiplicity z := by
      rw [hRQ_eq, rootMultiplicity_pow_eq_mul hg_ne z p]
      exact dvd_mul_right p _
    exact hrm_eq ▸ Nat.le_of_dvd hpos hdvd
  have hsum_Q : ∑ z ∈ y • A - A, Qy.rootMultiplicity z ≤ p ^ 2 - #A ^ 2 := by
    refine (sum_le_natDegree_of_pow_X_sub_C_dvd hQy_ne (y • A - A) Qy.rootMultiplicity
      fun z _ ↦ Polynomial.pow_rootMultiplicity_dvd Qy z).trans ?_
    rw [natDegree_evalY_pointSetRedeiQuot, hq, Finset.card_product, ← sq (#A)]
  have hsum_le : #(y • A - A) * p ≤ p ^ 2 := by
    have h1 : ∑ _z ∈ y • A - A, p ≤
        ∑ z ∈ y • A - A, (linePointCount (A ×ˢ A) y z + Qy.rootMultiplicity z) :=
      Finset.sum_le_sum hp_le
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib,
      sum_linePointCount_product] at h1
    have hA_sq_le : #A ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hA.le 2
    omega
  have hsum_gt : p ^ 2 < #(y • A - A) * p := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right hyA hp.pos
  omega

/-- Over a finite field `F` of cardinality `p ^ 2` (`p` prime), if `A : Finset F` has `#A < p` and
there exists `y ∈ cartesianDirections A` with `p < #(y • A - A)`, then
`((#A : ℝ) ^ 2 + 1) / 2 ≤ (#(cartesianDirections A) : ℝ)`. -/
theorem card_cartesianDirections_ge_of_exists_card_sub_gt
    {p : ℕ} (hp : p.Prime) {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = p ^ 2) {A : Finset F} (hA : #A < p)
    (hex : ∃ y ∈ cartesianDirections A, p < #(y • A - A)) :
    ((#A : ℝ) ^ 2 + 1) / 2 ≤ (#(cartesianDirections A) : ℝ) := by
  obtain ⟨y, hy, hyA⟩ := hex
  have hA2 : 2 ≤ #A := by
    obtain ⟨_, _, _, _, a₃, ha₃, a₄, ha₄, hne, _⟩ := mem_cartesianDirections_iff.mp hy
    exact Finset.one_lt_card.mpr ⟨a₃, ha₃, a₄, ha₄, hne⟩
  have hyU : y ∈ pointSetDirections (A ×ˢ A) := by rwa [pointSetDirections_product]
  have hD : 2 ≤ #(pointSetDirections (A ×ˢ A)) := by
    rw [pointSetDirections_product]
    exact two_le_card_cartesianDirections hA2
  have hU_lt : #(A ×ˢ A) < Fintype.card F := by
    rw [Finset.card_product, ← sq, hq]
    exact Nat.pow_lt_pow_left hA two_ne_zero
  have ht1 : algMultiplicity (A ×ˢ A) y = 1 :=
    (algMultiplicity_eq_one_and_geomMultiplicity_eq_one hp hq hA hy hyA).1
  have hmin1 : minAlgMultiplicity (A ×ˢ A) = 1 :=
    le_antisymm ((minAlgMultiplicity_le_algMultiplicity hyU).trans_eq ht1)
      (one_le_minAlgMultiplicity (A ×ˢ A))
  have hbound := card_pointSetDirections_ge hU_lt hD
  rw [pointSetDirections_product, Finset.card_product, hmin1] at hbound
  push_cast at hbound
  linarith

end CartesianCriterion

end FiniteField

end Papers.arxiv_2605_15727
