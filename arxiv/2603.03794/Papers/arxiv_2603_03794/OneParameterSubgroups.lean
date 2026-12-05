module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandipan Dutta, Vanlalruatkimi, Jonathan
   Ramdikpuia, "Equi-Baire One Families of Möbius Transformations and One-Parameter Subgroups
   of $\mathrm{PSL}(2,\mathbb{C}$)", arXiv:2603.03794, https://arxiv.org/abs/2603.03794.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Papers.arxiv_2603_03794.ChordalAndMobius
public import Papers.arxiv_2603_03794.EquiBaireOne

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# One-Parameter Subgroups of $\mathrm{SL}(2,\mathbb{C})$ and Equi-Baire One Families

This module formalizes Lemmas 3.6–3.9 and Theorem 1.2 of `arXiv:2603.03794` (*Equi-Baire One
Families of Möbius Transformations and One-Parameter Subgroups of $\mathrm{PSL}(2,\mathbb{C})$*
by Sandipan Dutta, Vanlalruatkimi, and Jonathan Ramdikpuia), together with counterexamples and
repaired characterizations for the Equi-Baire one vs. equicontinuity discrepancies in Section 3
and Section 4.2.

## Main declarations

- `det_exp_eq_one_of_trace_eq_zero`, `sl2Exp`, `sl2Exp_def`, `coe_sl2Exp`, `sl2Exp_zero`,
  `sl2Exp_add`, `sl2Exp_neg`, `continuous_sl2Exp`, `sl2ExpHom`, `sl2ExpHom_apply`.
- `IsEllipticOneParam`, `IsHyperbolicOneParam`, `IsParabolicOneParam`, `IsLoxodromicOneParam`,
  `lemma_3_6_classification`, `isCompact_closure_range_sl2Exp_iff`.
- `ellipticGen`, `ellipticGen_trace`, `sl2Exp_ellipticGen_mem_su2`,
  `lemma_3_7_homeomorph_and_baireOne`, `not_isSingleSeqEquiBaireOne_elliptic`,
  `exists_continuous_seq_not_isEquiBaireOne_onePoint`.
- `hyperbolicGen`, `hyperbolicGen_trace`, `sl2Action_sl2Exp_hyperbolicGen`,
  `lemma_3_8_singleSeq`, `exists_subspace_open_collapse_singleSeq`,
  `not_lemma_3_8_isEquiBaireOne`, `equicontinuous_hyperbolic_closedBall`,
  `not_equicontinuous_hyperbolic_onePoint`.
- `not_lemma_3_9_singleSeq`, `lemma_3_9_equicontinuous`, `lemma_3_9_isEquiBaireOne`.
- `not_thm_main2_singleSeq`, `not_thm_main2_isEquiBaireOne`, `theorem_main2_equicontinuous`.

## Source correspondence

- `aruati3.tex` (`arXiv:2603.03794`):
  - Theorem 1.2 (`\label{thm main2}`, lines 250–256 and Section 4.2, lines 806–842)
  - Lemma 3.6 (`\label{lem6}`, lines 557–585)
  - Lemma 3.7 (`\label{lem7}`, lines 620–652)
  - Lemma 3.8 (`\label{lem8}`, lines 655–687)
  - Lemma 3.9 (`\label{lem9}`, lines 689–713)

## Formalization Notes

- Generator domain slip: lines 230, 253, and 623 write `A ∈ SL(2, ℂ)` instead of `A ∈ sl₂(ℂ)`
  (`A.trace = 0`, line 588).
- Lemma 3.8 holds under Definition 2.4 (`IsSingleSeqEquiBaireOne`) when `U` is
  open in `OnePoint ℂ`, fails if `U` is only open in `K`, and fails under Definition 2.5
  (`IsEquiBaireOne`, `not_lemma_3_8_isEquiBaireOne`).
- Lemma 3.9 fails under Definition 2.4 (`not_lemma_3_9_singleSeq`) and holds as
  global `Equicontinuous` (hence `IsEquiBaireOne`) on `OnePoint ℂ` and every compact `K`.
- Theorem 1.2 fails in `(⇐)` under Definition 2.4 (`not_thm_main2_singleSeq`)
  and in `(⇒)` under Definition 2.5 (`not_thm_main2_isEquiBaireOne`); replacing Equi-Baire one by
  `Equicontinuous` restores the full equivalence (`theorem_main2_equicontinuous`).
-/

namespace Papers.arxiv_2603_03794

public section

open Filter Function Matrix Metric OnePoint Set Topology
open scoped Matrix MatrixGroups Topology

/-! ### Exponential map from $\mathfrak{sl}_2(\mathbb{C})$ to $\mathrm{SL}(2,\mathbb{C})$ -/

private lemma sq_eq_zero_of_trace_det_zero {A : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : A.trace = 0) (hdet : A.det = 0) : A ^ 2 = 0 := by
  rw [Matrix.trace_fin_two] at htr; rw [Matrix.det_fin_two] at hdet
  ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> dsimp
  · linear_combination A 0 0 * htr - hdet
  · linear_combination A 0 1 * htr
  · linear_combination A 1 0 * htr
  · linear_combination A 1 1 * htr - hdet

private lemma exp_eq_one_add_of_sq_eq_zero {A : Matrix (Fin 2) (Fin 2) ℂ} (hA2 : A ^ 2 = 0) :
    NormedSpace.exp A = 1 + A := by
  rw [NormedSpace.exp_eq_tsum ℂ]; dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hn))
    simp [pow_add, hA2]

private lemma sl2_inv_coe_mul_coe (P : SL(2, ℂ)) :
    (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * (P : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

private lemma sl2_coe_mul_inv_coe (P : SL(2, ℂ)) :
    (P : Matrix (Fin 2) (Fin 2) ℂ) * (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

private lemma sl2_conj_apply_eq (P : SL(2, ℂ)) (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (h : A * (P : Matrix (Fin 2) (Fin 2) ℂ) = (P : Matrix (Fin 2) (Fin 2) ℂ) * B) :
    (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * A * (P : Matrix (Fin 2) (Fin 2) ℂ) = B := by
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, sl2_inv_coe_mul_coe, Matrix.one_mul]

private lemma exists_sl2_conj_diagonal {A : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : A.trace = 0) {μ : ℂ} (hμ0 : μ ≠ 0) (hμ : μ ^ 2 = -A.det) :
    ∃ P : SL(2, ℂ),
      (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * A * (P : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal ![μ, -μ] := by
  rw [Matrix.trace_fin_two] at htr; rw [Matrix.det_fin_two] at hμ
  have hrel : A 0 1 * A 1 0 = μ ^ 2 - A 0 0 ^ 2 := by linear_combination A 0 0 * htr - hμ
  have h2μ : 2 * μ ≠ 0 := mul_ne_zero two_ne_zero hμ0
  by_cases hb : A 0 1 ≠ 0
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(2 * μ * A 0 1)⁻¹) zero_lt_two
    refine ⟨⟨Matrix.of ![![s * A 0 1, s * A 0 1], ![s * (μ - A 0 0), s * (-μ - A 0 0)]], by
      rw [Matrix.det_fin_two]; dsimp
      calc (s * A 0 1) * (s * (-μ - A 0 0)) - (s * A 0 1) * (s * (μ - A 0 0))
          = -(s ^ 2 * (2 * μ * A 0 1)) := by ring
        _ = (2 * μ * A 0 1)⁻¹ * (2 * μ * A 0 1) := by rw [hs]; ring
        _ = 1 := inv_mul_cancel₀ (mul_ne_zero h2μ hb)⟩, sl2_conj_apply_eq _ A _ ?_⟩
    ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      one_ne_zero, zero_ne_one, ↓reduceIte, mul_zero, zero_add, add_zero]
    · ring
    · ring
    · linear_combination s * hrel + s * (μ - A 0 0) * htr
    · linear_combination s * hrel + s * (-μ - A 0 0) * htr
  · push Not at hb
    by_cases hc : A 1 0 ≠ 0
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((2 * μ * A 1 0)⁻¹) zero_lt_two
      refine ⟨⟨Matrix.of ![![s * (μ - A 1 1), s * (-μ - A 1 1)], ![s * A 1 0, s * A 1 0]], by
        rw [Matrix.det_fin_two]; dsimp
        calc (s * (μ - A 1 1)) * (s * A 1 0) - (s * (-μ - A 1 1)) * (s * A 1 0)
            = s ^ 2 * (2 * μ * A 1 0) := by ring
          _ = 1 := by rw [hs, inv_mul_cancel₀ (mul_ne_zero h2μ hc)]⟩,
        sl2_conj_apply_eq _ A _ ?_⟩
      ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        one_ne_zero, zero_ne_one, ↓reduceIte, mul_zero, zero_add, add_zero, hb]
      · linear_combination s * μ * htr - s * hμ - s * A 1 0 * hb
      · linear_combination -s * μ * htr - s * hμ - s * A 1 0 * hb
      · ring
      · ring
    · push Not at hc
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination hrel - A 1 0 * hb :
          A 0 0 ^ 2 = μ ^ 2) with ha | ha
      · refine ⟨1, ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, ha]; linear_combination htr - ha
      · refine ⟨⟨Matrix.of ![![0, -1], ![1, 0]], by simp [Matrix.det_fin_two]⟩,
          sl2_conj_apply_eq _ A _ ?_⟩
        ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          one_ne_zero, zero_ne_one, ↓reduceIte, mul_zero, zero_mul, zero_add, add_zero, hb, hc]
        · linear_combination -ha
        · linear_combination htr - ha

private lemma exists_sl2_conj_jordan {A : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : A.trace = 0) (hdet : A.det = 0) (hA : A ≠ 0) :
    ∃ P : SL(2, ℂ),
      (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * A * (P : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.of ![![0, 1], ![0, 0]] := by
  rw [Matrix.trace_fin_two] at htr; rw [Matrix.det_fin_two] at hdet
  by_cases hb : A 0 1 ≠ 0
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (A 0 1) zero_lt_two
    have hs0 : s ≠ 0 := fun h0 ↦ hb (by rw [← hs, h0, zero_pow two_ne_zero])
    refine ⟨⟨Matrix.of ![![s, 0], ![-A 0 0 / s, s⁻¹]], by
      rw [Matrix.det_fin_two]; dsimp; simp [mul_inv_cancel₀ hs0]⟩, sl2_conj_apply_eq _ A _ ?_⟩
    ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, mul_zero, add_zero, zero_add]
    · field_simp; linear_combination A 0 0 * hs
    · rw [← hs]; field_simp
    · field_simp; linear_combination A 1 0 * hs - hdet
    · field_simp; linear_combination htr
  · push Not at hb
    have ha0 : A 0 0 = 0 := pow_eq_zero_iff two_ne_zero |>.mp
      (by linear_combination A 0 0 * htr - hdet - A 1 0 * hb)
    have hd0 : A 1 1 = 0 := by linear_combination htr - ha0
    have hc : A 1 0 ≠ 0 := fun hc0 ↦ hA (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hb, hc0, hd0])
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-A 1 0) zero_lt_two
    have hs0 : s ≠ 0 := fun h0 ↦ hc (neg_eq_zero.mp (by rw [← hs, h0, zero_pow two_ne_zero]))
    refine ⟨⟨Matrix.of ![![0, -s⁻¹], ![s, 0]], by
      rw [Matrix.det_fin_two]; dsimp
      calc 0 * 0 - (-s⁻¹) * s = s⁻¹ * s := by ring
        _ = 1 := inv_mul_cancel₀ hs0⟩, sl2_conj_apply_eq _ A _ ?_⟩
    ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, ha0, hb, hd0, mul_zero,
      zero_mul, add_zero]
    rw [show A 1 0 = -(s ^ 2) by linear_combination hs]; field_simp

private lemma sl2_conj_exp (P : SL(2, ℂ)) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    NormedSpace.exp ((↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * B * (P : Matrix (Fin 2) (Fin 2) ℂ)) =
      (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp B *
        (P : Matrix (Fin 2) (Fin 2) ℂ) := by
  let U : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨(P : Matrix (Fin 2) (Fin 2) ℂ), (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ),
      sl2_coe_mul_inv_coe P, sl2_inv_coe_mul_coe P⟩
  simpa [U] using Matrix.exp_units_conj' U B

/-- For any trace-zero matrix `A ∈ sl₂(ℂ)`, its matrix exponential has determinant `1`. -/
theorem det_exp_eq_one_of_trace_eq_zero {A : Matrix (Fin 2) (Fin 2) ℂ} (htr : A.trace = 0) :
    (NormedSpace.exp A).det = 1 := by
  by_cases hdet : A.det = 0
  · rw [exp_eq_one_add_of_sq_eq_zero (sq_eq_zero_of_trace_det_zero htr hdet)]
    rw [Matrix.trace_fin_two] at htr; rw [Matrix.det_fin_two] at hdet ⊢
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.isValue,
      zero_ne_one, one_ne_zero, not_false_eq_true, zero_add]
    linear_combination htr + hdet
  · obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (-A.det) zero_lt_two
    have hμ0 : μ ≠ 0 := fun h0 ↦ hdet (neg_eq_zero.mp (by rw [← hμ, h0, zero_pow two_ne_zero]))
    obtain ⟨P, hP⟩ := exists_sl2_conj_diagonal htr hμ0 hμ
    have hexp := sl2_conj_exp P A
    rw [hP, Matrix.exp_diagonal] at hexp
    have hdet_conj :
        ((↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp A *
          (P : Matrix (Fin 2) (Fin 2) ℂ)).det = (NormedSpace.exp A).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
        Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one]
    rw [← hdet_conj, ← hexp, Matrix.det_diagonal, Fin.prod_univ_two]
    simp [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add]

/-- The one-parameter subgroup `t ↦ exp(tA)` in `SL(2, ℂ)` generated by `A ∈ sl₂(ℂ)`
(`A.trace = 0`). -/
noncomputable def sl2Exp (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0) (t : ℝ) :
    SL(2, ℂ) :=
  ⟨NormedSpace.exp ((t : ℂ) • A),
    det_exp_eq_one_of_trace_eq_zero (by rw [Matrix.trace_smul, htr, smul_zero])⟩

theorem sl2Exp_def (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0) (t : ℝ) :
    sl2Exp A htr t = ⟨NormedSpace.exp ((t : ℂ) • A),
      det_exp_eq_one_of_trace_eq_zero (by rw [Matrix.trace_smul, htr, smul_zero])⟩ := by rfl

@[simp]
theorem coe_sl2Exp (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0) (t : ℝ) :
    (sl2Exp A htr t : Matrix (Fin 2) (Fin 2) ℂ) = NormedSpace.exp ((t : ℂ) • A) := by rfl

@[simp]
theorem sl2Exp_zero (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0) :
    sl2Exp A htr 0 = 1 := by ext i j; simp [sl2Exp]

theorem sl2Exp_add (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0) (s t : ℝ) :
    sl2Exp A htr (s + t) = sl2Exp A htr s * sl2Exp A htr t := by
  ext i j
  change (NormedSpace.exp (((s + t : ℝ) : ℂ) • A)) i j =
    (NormedSpace.exp ((s : ℂ) • A) * NormedSpace.exp ((t : ℂ) • A)) i j
  have hcomm : Commute ((s : ℂ) • A) ((t : ℂ) • A) := by
    rw [Commute, SemiconjBy, smul_mul_smul_comm, mul_comm (s : ℂ) (t : ℂ), ← smul_mul_smul_comm]
  rw [Complex.ofReal_add, add_smul, Matrix.exp_add_of_commute _ _ hcomm]

theorem sl2Exp_neg (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0) (t : ℝ) :
    sl2Exp A htr (-t) = (sl2Exp A htr t)⁻¹ := by
  apply mul_left_cancel (a := sl2Exp A htr t)
  rw [← sl2Exp_add, add_neg_cancel, sl2Exp_zero, mul_inv_cancel]

theorem continuous_sl2Exp (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0) :
    Continuous (sl2Exp A htr) := by
  open scoped Matrix.Norms.Operator in
  exact continuous_induced_rng.mpr
    (NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const))

/-- `sl2Exp A htr` packaged as a `ContinuousMonoidHom` from `Multiplicative ℝ` to `SL(2, ℂ)`. -/
noncomputable def sl2ExpHom (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0) :
    ContinuousMonoidHom (Multiplicative ℝ) SL(2, ℂ) where
  toFun m := sl2Exp A htr m.toAdd
  map_one' := sl2Exp_zero A htr
  map_mul' s t := sl2Exp_add A htr s.toAdd t.toAdd
  continuous_toFun := continuous_sl2Exp A htr

@[simp]
theorem sl2ExpHom_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0)
    (t : Multiplicative ℝ) : sl2ExpHom A htr t = sl2Exp A htr t.toAdd := by rfl

/-! ### Conjugacy classification and relative compactness (Lemma 3.6) -/

/-- Elliptic one-parameter subgroup type (Lemma 3.6(i)): `SL(2, ℂ)`-conjugate to
`diag(e^{i θ t}, e^{-i θ t}) ⊆ SU(2)` with `θ ∈ ℝ`. -/
def IsEllipticOneParam (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0) : Prop :=
  ∃ P : SL(2, ℂ), ∃ θ : ℝ, ∀ t : ℝ,
    (↑(P⁻¹ * sl2Exp A htr t * P) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I),
        Complex.exp (-((t : ℂ) * (θ : ℂ) * Complex.I))] ∧
    (↑(P⁻¹ * sl2Exp A htr t * P) : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- Hyperbolic one-parameter subgroup type (Lemma 3.6(ii)): `SL(2, ℂ)`-conjugate to
`diag(e^{r t}, e^{-r t})` with `r ∈ ℝ \ {0}`. -/
def IsHyperbolicOneParam (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0) : Prop :=
  ∃ P : SL(2, ℂ), ∃ r : ℝ, r ≠ 0 ∧ ∀ t : ℝ,
    (↑(P⁻¹ * sl2Exp A htr t * P) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![(Real.exp (r * t) : ℂ), (Real.exp (-(r * t)) : ℂ)]

/-- Parabolic one-parameter subgroup type (Lemma 3.6(iii)): nonzero nilpotent generator,
`SL(2, ℂ)`-conjugate to `![![1, t], ![0, 1]]`. -/
def IsParabolicOneParam (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0) : Prop :=
  ∃ P : SL(2, ℂ), ∀ t : ℝ,
    (↑(P⁻¹ * sl2Exp A htr t * P) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![1, (t : ℂ)], ![0, 1]]

/-- Loxodromic one-parameter subgroup type (Lemma 3.6(iv)): `SL(2, ℂ)`-conjugate to
`diag(e^{(α + i β) t}, e^{-(α + i β) t})` with `α ≠ 0` and `β ≠ 0`. -/
def IsLoxodromicOneParam (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0) : Prop :=
  ∃ P : SL(2, ℂ), ∃ α β : ℝ, α ≠ 0 ∧ β ≠ 0 ∧ ∀ t : ℝ,
    (↑(P⁻¹ * sl2Exp A htr t * P) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (((α : ℂ) + (β : ℂ) * Complex.I) * (t : ℂ)),
        Complex.exp (-(((α : ℂ) + (β : ℂ) * Complex.I) * (t : ℂ)))]

private lemma diag_exp_I_mem_su2 (x : ℝ) :
    Matrix.diagonal ![Complex.exp ((x : ℂ) * Complex.I),
      Complex.exp (-((x : ℂ) * Complex.I))] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, by rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp [← Complex.exp_add]⟩
  ext i j; rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [← Complex.exp_conj, ← Complex.exp_add]

private lemma sl2_conj_sl2Exp_eq_of_conj_gen {A B : Matrix (Fin 2) (Fin 2) ℂ} (htr : A.trace = 0)
    {P : SL(2, ℂ)}
    (hP : (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * A * (P : Matrix (Fin 2) (Fin 2) ℂ) = B)
    (t : ℝ) :
    (↑(P⁻¹ * sl2Exp A htr t * P) : Matrix (Fin 2) (Fin 2) ℂ) =
      NormedSpace.exp ((t : ℂ) • B) := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_sl2Exp,
    ← sl2_conj_exp, ← hP, mul_smul_comm, smul_mul_assoc]

private lemma sl2_exp_diag_conj {A : Matrix (Fin 2) (Fin 2) ℂ} (htr : A.trace = 0) {P : SL(2, ℂ)}
    {μ : ℂ}
    (hP : (↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * A * (P : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![μ, -μ]) (t : ℝ) :
    (↑(P⁻¹ * sl2Exp A htr t * P) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (μ * (t : ℂ)), Complex.exp (-(μ * (t : ℂ)))] := by
  rw [sl2_conj_sl2Exp_eq_of_conj_gen htr hP]
  have hsmul : (t : ℂ) • Matrix.diagonal ![μ, -μ] =
      Matrix.diagonal ![μ * (t : ℂ), -(μ * (t : ℂ))] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
  rw [hsmul, Matrix.exp_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]

private lemma complex_norm_exp (z : ℂ) : ‖Complex.exp z‖ = Real.exp z.re := by
  have hunit : ‖Complex.exp ((z.im : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hmul : Complex.exp ((z.im : ℂ) * Complex.I) *
        starRingEnd ℂ (Complex.exp ((z.im : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hre := congr_arg Complex.re hmul
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
      Complex.one_re] at hre
    rw [show (Complex.exp ((z.im : ℂ) * Complex.I)).re ^ 2 +
      (Complex.exp ((z.im : ℂ) * Complex.I)).im ^ 2 = 1 by linear_combination hre, Real.sqrt_one]
  conv_lhs =>
    rw [← Complex.re_add_im z, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal, hunit, mul_one]

private lemma exists_nonneg_lt_exp_mul {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ B < Real.exp (c * t) := by
  let T : ℝ := max 0 ((max B 0 + 1) / c)
  refine ⟨T, le_max_left _ _, ?_⟩
  have hle : max B 0 + 1 ≤ c * T := by
    have := (div_le_iff₀ hc).mp (le_max_right (0 : ℝ) ((max B 0 + 1) / c))
    linarith
  linarith [Real.add_one_le_exp (c * T), le_max_left B 0]

/-- **Lemma 3.6**: Every one-parameter subgroup `{exp(tA) : t ∈ ℝ}` of `SL(2, ℂ)` (`A.trace = 0`)
is `SL(2, ℂ)`-conjugate to an elliptic, hyperbolic, parabolic, or loxodromic normal form. -/
theorem lemma_3_6_classification (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0) :
    IsEllipticOneParam A htr ∨ IsHyperbolicOneParam A htr ∨
      IsParabolicOneParam A htr ∨ IsLoxodromicOneParam A htr := by
  by_cases hdet : A.det = 0
  · by_cases hA : A = 0
    · left; refine ⟨1, 0, fun t ↦ ?_⟩
      have hexp : (↑((1 : SL(2, ℂ))⁻¹ * sl2Exp A htr t * 1) : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp ((t : ℂ) * (0 : ℝ) * Complex.I),
            Complex.exp (-((t : ℂ) * (0 : ℝ) * Complex.I))] := by
        subst hA; simp only [inv_one, one_mul, mul_one, coe_sl2Exp, smul_zero,
          NormedSpace.exp_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp
      exact ⟨hexp, by rw [hexp]; simpa using diag_exp_I_mem_su2 0⟩
    · right; right; left
      obtain ⟨P, hP⟩ := exists_sl2_conj_jordan htr hdet hA
      refine ⟨P, fun t ↦ ?_⟩
      rw [sl2_conj_sl2Exp_eq_of_conj_gen htr hP]
      have hsq : ((t : ℂ) • Matrix.of ![![(0 : ℂ), 1], ![0, 0]]) ^ 2 = 0 := by
        ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp
      rw [exp_eq_one_add_of_sq_eq_zero hsq]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (-A.det) zero_lt_two
    have hμ0 : μ ≠ 0 := fun h0 ↦ hdet (neg_eq_zero.mp (by rw [← hμ, h0, zero_pow two_ne_zero]))
    obtain ⟨P, hP⟩ := exists_sl2_conj_diagonal htr hμ0 hμ
    by_cases hre : μ.re = 0
    · left; refine ⟨P, μ.im, fun t ↦ ?_⟩
      have hμ_eq : μ = (μ.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
      have hd : (↑(P⁻¹ * sl2Exp A htr t * P) : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp ((t : ℂ) * (μ.im : ℂ) * Complex.I),
            Complex.exp (-((t : ℂ) * (μ.im : ℂ) * Complex.I))] := by
        rw [sl2_exp_diag_conj htr hP]; congr 1; ext i; fin_cases i <;> dsimp
        · congr 1; rw [hμ_eq, Complex.mul_I_im, Complex.ofReal_re]; ring
        · congr 1; rw [hμ_eq, Complex.mul_I_im, Complex.ofReal_re]; ring
      refine ⟨hd, ?_⟩
      rw [hd, show (t : ℂ) * (μ.im : ℂ) = ((t * μ.im : ℝ) : ℂ) by push_cast; ring]
      exact diag_exp_I_mem_su2 (t * μ.im)
    · by_cases him : μ.im = 0
      · right; left; refine ⟨P, μ.re, hre, fun t ↦ ?_⟩
        have hμ_eq : μ = (μ.re : ℂ) := by apply Complex.ext <;> simp [him]
        rw [sl2_exp_diag_conj htr hP]; congr 1; ext i; fin_cases i <;> dsimp
        · rw [hμ_eq, Complex.ofReal_re, ← Complex.ofReal_mul, Complex.ofReal_exp]
        · rw [hμ_eq, Complex.ofReal_re, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
            Complex.ofReal_exp]
      · right; right; right
        exact ⟨P, μ.re, μ.im, hre, him, fun t ↦ by
          rw [sl2_exp_diag_conj htr hP, Complex.re_add_im μ]⟩

private lemma unbounded_conj_entry_imp_not_compact
    {f : Set.Ici (0 : ℝ) → SL(2, ℂ)} (P : SL(2, ℂ)) (i₀ j₀ : Fin 2)
    (hunb : ∀ C : ℝ, ∃ t : Set.Ici (0 : ℝ),
      C < ‖(↑(P⁻¹ * f t * P) : Matrix (Fin 2) (Fin 2) ℂ) i₀ j₀‖) :
    ¬ IsCompact (closure (Set.range f)) := by
  intro hK
  have hcont : Continuous (fun g : SL(2, ℂ) ↦
      ‖(↑(P⁻¹ * g * P) : Matrix (Fin 2) (Fin 2) ℂ) i₀ j₀‖) := by
    have heq : (fun g : SL(2, ℂ) ↦ ‖(↑(P⁻¹ * g * P) : Matrix (Fin 2) (Fin 2) ℂ) i₀ j₀‖) =
        fun (g : SL(2, ℂ)) ↦
          ‖((↑(P⁻¹) : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ) *
            (P : Matrix (Fin 2) (Fin 2) ℂ)) i₀ j₀‖ := by
      ext g; simp [Matrix.SpecialLinearGroup.coe_mul]
    rw [heq]
    have hcoe_cont : Continuous (fun g : SL(2, ℂ) ↦ (g : Matrix (Fin 2) (Fin 2) ℂ)) :=
      continuous_induced_dom
    exact continuous_norm.comp ((continuous_apply j₀).comp ((continuous_apply i₀).comp
      ((continuous_const.mul hcoe_cont).mul continuous_const)))
  obtain ⟨B, hB⟩ := (hK.image hcont).isBounded.subset_closedBall 0
  obtain ⟨t, ht⟩ := hunb B
  have hmem : ‖(↑(P⁻¹ * f t * P) : Matrix (Fin 2) (Fin 2) ℂ) i₀ j₀‖ ∈
      Metric.closedBall (0 : ℝ) B := hB ⟨f t, subset_closure ⟨t, rfl⟩, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hmem
  linarith

private lemma isCompact_closure_range_sl2Exp_of_conj_su2 {A : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : A.trace = 0) (P : SL(2, ℂ))
    (hP : ∀ t : ℝ, (↑(P⁻¹ * sl2Exp A htr t * P) : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    IsCompact (closure (Set.range (sl2Exp A htr))) := by
  have htoSL_cont : Continuous
      (Matrix.specialUnitaryGroup.toSL : Matrix.specialUnitaryGroup (Fin 2) ℂ → SL(2, ℂ)) := by
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun U : Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
      ((Matrix.specialUnitaryGroup.toSL U : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ))
    simp_rw [Matrix.specialUnitaryGroup.coe_toSL]; exact continuous_subtype_val
  have hconj_cont : Continuous (fun g : SL(2, ℂ) ↦ P * g * P⁻¹) :=
    continuous_induced_rng.mpr
      ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have hK_comp : IsCompact (Set.range (fun U : Matrix.specialUnitaryGroup (Fin 2) ℂ ↦
      P * Matrix.specialUnitaryGroup.toSL U * P⁻¹)) := isCompact_range (hconj_cont.comp htoSL_cont)
  refine IsCompact.of_isClosed_subset hK_comp isClosed_closure
    (closure_minimal ?_ hK_comp.isClosed)
  rintro _ ⟨t, rfl⟩
  let U : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨_, hP t⟩
  refine ⟨U, ?_⟩
  have htoSL : Matrix.specialUnitaryGroup.toSL U = P⁻¹ * sl2Exp A htr t * P := by
    apply Matrix.SpecialLinearGroup.ext; intro i j
    exact congr_fun (congr_fun (Matrix.specialUnitaryGroup.coe_toSL U) i) j
  change P * Matrix.specialUnitaryGroup.toSL U * P⁻¹ = sl2Exp A htr t
  rw [htoSL]; group

private lemma not_isCompact_ray_of_not_alg {A : Matrix (Fin 2) (Fin 2) ℂ} (htr : A.trace = 0)
    (hnot : ¬ (A = 0 ∨ ((A.det).im = 0 ∧ 0 < (A.det).re))) :
    ¬ IsCompact (closure (Set.range (fun t : Set.Ici (0 : ℝ) ↦ sl2Exp A htr t))) := by
  have hA_ne : A ≠ 0 := fun h0 ↦ hnot (Or.inl h0)
  by_cases hdet : A.det = 0
  · obtain ⟨P, hP⟩ := exists_sl2_conj_jordan htr hdet hA_ne
    refine unbounded_conj_entry_imp_not_compact P 0 1 fun C ↦ ?_
    refine ⟨⟨max 0 (C + 1), le_max_left _ _⟩, ?_⟩
    rw [sl2_conj_sl2Exp_eq_of_conj_gen htr hP]
    have hsq : (((max 0 (C + 1) : ℝ) : ℂ) • Matrix.of ![![(0 : ℂ), 1], ![0, 0]]) ^ 2 = 0 := by
      ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp
    rw [exp_eq_one_add_of_sq_eq_zero hsq]
    simp only [Matrix.add_apply, Matrix.one_apply_ne zero_ne_one, zero_add, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    linarith [le_max_right (0 : ℝ) (C + 1), le_abs_self (max 0 (C + 1))]
  · obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (-A.det) zero_lt_two
    have hμ0 : μ ≠ 0 := fun h0 ↦ hdet (neg_eq_zero.mp (by rw [← hμ, h0, zero_pow two_ne_zero]))
    have hre_ne : μ.re ≠ 0 := by
      intro hre0; apply hnot; right
      have hdet_eq : A.det = ((μ.im ^ 2 : ℝ) : ℂ) := by
        rw [show A.det = -(μ ^ 2) by linear_combination hμ]
        apply Complex.ext <;> simp [sq, Complex.mul_re, Complex.mul_im, hre0]
      rw [hdet_eq, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, sq_pos_of_ne_zero fun him0 ↦ hμ0 (Complex.ext hre0 him0)⟩
    obtain ⟨P, hP⟩ := exists_sl2_conj_diagonal htr hμ0 hμ
    rcases lt_or_gt_of_ne hre_ne with hlt | hgt
    · refine unbounded_conj_entry_imp_not_compact P 1 1 fun C ↦ ?_
      obtain ⟨T, hT0, hT⟩ := exists_nonneg_lt_exp_mul (neg_pos.mpr hlt) C
      refine ⟨⟨T, hT0⟩, ?_⟩
      rw [sl2_exp_diag_conj htr hP T, show (Matrix.diagonal ![Complex.exp (μ * (T : ℂ)),
        Complex.exp (-(μ * (T : ℂ)))]) 1 1 = Complex.exp (-(μ * (T : ℂ))) from rfl,
        complex_norm_exp]
      simpa [Complex.mul_re, neg_mul] using hT
    · refine unbounded_conj_entry_imp_not_compact P 0 0 fun C ↦ ?_
      obtain ⟨T, hT0, hT⟩ := exists_nonneg_lt_exp_mul hgt C
      refine ⟨⟨T, hT0⟩, ?_⟩
      rw [sl2_exp_diag_conj htr hP T, show (Matrix.diagonal ![Complex.exp (μ * (T : ℂ)),
        Complex.exp (-(μ * (T : ℂ)))]) 0 0 = Complex.exp (μ * (T : ℂ)) from rfl, complex_norm_exp]
      simpa [Complex.mul_re] using hT

/-- Characterization of relative compactness of a one-parameter subgroup `{exp(tA)}` in
`SL(2, ℂ)`: full-line relative compactness, ray relative compactness (`t ≥ 0`), elliptic normal
form, `SU(2)`-conjugacy, and `(A = 0 ∨ ((A.det).im = 0 ∧ 0 < (A.det).re))` are equivalent. -/
theorem isCompact_closure_range_sl2Exp_iff (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0) :
    (IsCompact (closure (Set.range (sl2Exp A htr))) ↔
      IsCompact (closure (Set.range (fun t : Set.Ici (0 : ℝ) ↦ sl2Exp A htr t)))) ∧
    (IsCompact (closure (Set.range (fun t : Set.Ici (0 : ℝ) ↦ sl2Exp A htr t))) ↔
      IsEllipticOneParam A htr) ∧
    (IsEllipticOneParam A htr ↔
      ∃ P : SL(2, ℂ), ∀ t : ℝ,
        (↑(P⁻¹ * sl2Exp A htr t * P) : Matrix (Fin 2) (Fin 2) ℂ) ∈
          Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (IsEllipticOneParam A htr ↔ A = 0 ∨ ((A.det).im = 0 ∧ 0 < (A.det).re)) := by
  have hfull_to_ray : IsCompact (closure (Set.range (sl2Exp A htr))) →
      IsCompact (closure (Set.range (fun t : Set.Ici (0 : ℝ) ↦ sl2Exp A htr t))) :=
    fun hK ↦ IsCompact.of_isClosed_subset hK isClosed_closure
      (closure_mono fun _ ⟨t, ht⟩ ↦ ⟨t.1, ht⟩)
  have hray_to_alg :
      IsCompact (closure (Set.range (fun t : Set.Ici (0 : ℝ) ↦ sl2Exp A htr t))) →
      A = 0 ∨ ((A.det).im = 0 ∧ 0 < (A.det).re) := fun hK ↦ by
    by_contra hnot; exact not_isCompact_ray_of_not_alg htr hnot hK
  have halg_to_ell : A = 0 ∨ ((A.det).im = 0 ∧ 0 < (A.det).re) → IsEllipticOneParam A htr := by
    rintro (rfl | ⟨him, hpos⟩)
    · refine ⟨1, 0, fun t ↦ ?_⟩
      have hexp :
          (↑((1 : SL(2, ℂ))⁻¹ * sl2Exp (0 : Matrix (Fin 2) (Fin 2) ℂ) htr t * 1) :
            Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp ((t : ℂ) * (0 : ℝ) * Complex.I),
            Complex.exp (-((t : ℂ) * (0 : ℝ) * Complex.I))] := by
        simp only [inv_one, one_mul, mul_one, coe_sl2Exp, smul_zero, NormedSpace.exp_zero]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      exact ⟨hexp, by rw [hexp]; simpa using diag_exp_I_mem_su2 0⟩
    · let θ : ℝ := Real.sqrt (A.det).re
      let μ : ℂ := (θ : ℂ) * Complex.I
      have hμ0 : μ ≠ 0 := mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne') Complex.I_ne_zero
      have hμ : μ ^ 2 = -A.det := by
        apply Complex.ext
        · simp [μ, θ, sq, Complex.mul_re, Real.mul_self_sqrt hpos.le]
        · simp [μ, sq, Complex.mul_im, him]
      obtain ⟨P, hP⟩ := exists_sl2_conj_diagonal htr hμ0 hμ
      refine ⟨P, θ, fun t ↦ ?_⟩
      have hd : (↑(P⁻¹ * sl2Exp A htr t * P) : Matrix (Fin 2) (Fin 2) ℂ) =
          Matrix.diagonal ![Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I),
            Complex.exp (-((t : ℂ) * (θ : ℂ) * Complex.I))] := by
        rw [sl2_exp_diag_conj htr hP]; congr 1; ext i; fin_cases i <;> dsimp
        · congr 1; dsimp [μ]; ring
        · congr 1; dsimp [μ]; ring
      refine ⟨hd, ?_⟩
      rw [hd, show (t : ℂ) * (θ : ℂ) = ((t * θ : ℝ) : ℂ) by push_cast; ring]
      exact diag_exp_I_mem_su2 (t * θ)
  have hell_to_su2 : IsEllipticOneParam A htr →
      ∃ P : SL(2, ℂ), ∀ t : ℝ,
        (↑(P⁻¹ * sl2Exp A htr t * P) : Matrix (Fin 2) (Fin 2) ℂ) ∈
          Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    fun ⟨P, _, hP⟩ ↦ ⟨P, fun t ↦ (hP t).2⟩
  have hsu2_to_full :
      (∃ P : SL(2, ℂ), ∀ t : ℝ,
        (↑(P⁻¹ * sl2Exp A htr t * P) : Matrix (Fin 2) (Fin 2) ℂ) ∈
          Matrix.specialUnitaryGroup (Fin 2) ℂ) →
      IsCompact (closure (Set.range (sl2Exp A htr))) :=
    fun ⟨P, hP⟩ ↦ isCompact_closure_range_sl2Exp_of_conj_su2 htr P hP
  exact ⟨⟨hfull_to_ray, fun h ↦ hsu2_to_full (hell_to_su2 (halg_to_ell (hray_to_alg h)))⟩,
    ⟨fun h ↦ halg_to_ell (hray_to_alg h), fun h ↦ hfull_to_ray (hsu2_to_full (hell_to_su2 h))⟩,
    ⟨hell_to_su2, fun h ↦ halg_to_ell (hray_to_alg (hfull_to_ray (hsu2_to_full h)))⟩,
    ⟨fun h ↦ hray_to_alg (hfull_to_ray (hsu2_to_full (hell_to_su2 h))), halg_to_ell⟩⟩

/-! ### Individual continuity vs. Equi-Baire one (Lemma 3.7) -/

private lemma sl2Action_diag (g : SL(2, ℂ)) {a d : ℂ}
    (h : (g : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![a, d]) :
    (∀ z : ℂ, sl2Action g (z : OnePoint ℂ) = (((a / d) * z : ℂ) : OnePoint ℂ)) ∧
      sl2Action g ∞ = ∞ := by
  have h00 : g 0 0 = a := congr_fun (congr_fun h 0) 0
  have h01 : g 0 1 = 0 := congr_fun (congr_fun h 0) 1
  have h10 : g 1 0 = 0 := congr_fun (congr_fun h 1) 0
  have h11 : g 1 1 = d := congr_fun (congr_fun h 1) 1
  have hd : d ≠ 0 := by
    have hdet := g.2; rw [Matrix.det_fin_two] at hdet
    change g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 at hdet
    rw [h00, h01, h10, h11] at hdet
    intro hd0; rw [hd0, mul_zero, zero_mul, sub_zero] at hdet; exact zero_ne_one hdet
  refine ⟨fun z ↦ ?_, ?_⟩
  · rw [sl2Action_coe, h00, h01, h10, h11]; simp [hd, mul_div_right_comm]
  · rw [sl2Action_infty, h10]; simp

/-- The canonical elliptic generator `diag(i, -i) ∈ sl₂(ℂ)`. -/
def ellipticGen : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.I, -Complex.I]

theorem ellipticGen_trace : ellipticGen.trace = 0 := by
  simp [ellipticGen]

private lemma sl2Exp_ellipticGen_coe (t : ℝ) :
    (sl2Exp ellipticGen ellipticGen_trace t : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp ((t : ℂ) * Complex.I),
        Complex.exp (-((t : ℂ) * Complex.I))] := by
  simpa using sl2_exp_diag_conj ellipticGen_trace (P := 1) (μ := Complex.I)
    (by simp [ellipticGen]) t |> fun h ↦ by
      simpa [mul_comm (Complex.I) (t : ℂ)] using h

theorem sl2Exp_ellipticGen_mem_su2 (t : ℝ) :
    (sl2Exp ellipticGen ellipticGen_trace t : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [sl2Exp_ellipticGen_coe]; exact diag_exp_I_mem_su2 t

/-- **Lemma 3.7 (individual continuity and Baire-one part)**: For any `A ∈ sl₂(ℂ)` and `t : ℝ`,
`sl2Action (sl2Exp A htr t)` is a homeomorphism of `OnePoint ℂ`, and its restriction to any `K`
is continuous and hence of Baire class one. -/
theorem lemma_3_7_homeomorph_and_baireOne (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0)
    (t : ℝ) (K : Set (OnePoint ℂ)) :
    IsHomeomorph (sl2Action (sl2Exp A htr t)) ∧
      Continuous (fun x : K ↦ sl2Action (sl2Exp A htr t) x) ∧
      IsBaireClassOne (fun x : K ↦ sl2Action (sl2Exp A htr t) x) := by
  have hcont : Continuous (fun x : K ↦ sl2Action (sl2Exp A htr t) x) :=
    (continuous_sl2Action (sl2Exp A htr t)).comp continuous_subtype_val
  exact ⟨(homeomorph_sl2Action (sl2Exp A htr t)).isHomeomorph, hcont, hcont.isBaireClassOne⟩

/-- **Lemma 3.7 (failure under Definition 2.4)**: Individual continuity of every `f_t` does not
imply `IsSingleSeqEquiBaireOne`: even for `ellipticGen = diag(i, -i)`,
`f_0(1) = 1 ≠ -1 = f_{π/2}(1)`. -/
theorem not_isSingleSeqEquiBaireOne_elliptic :
    ¬ IsSingleSeqEquiBaireOne (fun (t : Set.Ici (0 : ℝ)) (p : OnePoint ℂ) ↦
      sl2Action (sl2Exp ellipticGen ellipticGen_trace t) p) := by
  intro hF
  have heq := congr_fun (hF.eq_of_t2Space ⟨0, le_rfl⟩ ⟨Real.pi / 2, Real.pi_div_two_pos.le⟩)
    ((1 : ℂ) : OnePoint ℂ)
  have hpi := (sl2Action_diag _ (sl2Exp_ellipticGen_coe (Real.pi / 2))).1 1
  have hdiv : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) /
      Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = -1 := by
    rw [← Complex.exp_sub, sub_neg_eq_add, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hadd : (Real.pi : ℂ) / 2 * Complex.I + (Real.pi : ℂ) / 2 * Complex.I =
        (Real.pi : ℂ) * Complex.I := by ring
    rw [hadd, Complex.exp_pi_mul_I]
  rw [sl2Exp_zero, sl2Action_one, hpi, hdiv, mul_one] at heq
  have h1 : (1 : ℂ) = -1 := OnePoint.coe_injective heq
  norm_num at h1

section ChordalMetric

open scoped Papers.arxiv_2603_03794.Chordal

private lemma chordalDist_coe_le_norm_sub (z w : ℂ) :
    chordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) ≤ ‖z - w‖ := by
  rw [chordalDist_coe_coe]
  have hz : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  have hw : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  have hden : 1 ≤ Real.sqrt ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  exact div_le_self (norm_nonneg _) hden

private lemma chordalDist_coe_infty_lt_of_gt {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (h : δ⁻¹ < ‖z‖) :
    chordalDist (z : OnePoint ℂ) ∞ < δ := by
  rw [chordalDist_coe_infty_eq_inv_sqrt]
  have hpos : 0 < ‖z‖ := (inv_pos.mpr hδ).trans h
  have hsq : ‖z‖ < Real.sqrt (1 + ‖z‖ ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
  exact (inv_strictAnti₀ hpos hsq).trans ((inv_lt_comm₀ hpos hδ).mpr h)

/-- **Lemma 3.7 (non-Equi-Baire one under Definition 2.5 for general continuous families)**:
There exists a sequence of continuous maps `OnePoint ℂ → ℝ` that fails `IsEquiBaireOne` on the
compact space `OnePoint ℂ`. -/
theorem exists_continuous_seq_not_isEquiBaireOne_onePoint :
    ∃ F : ℕ → OnePoint ℂ → ℝ, (∀ n, Continuous (F n)) ∧ ¬ IsEquiBaireOne F := by
  let h : OnePoint ℂ → ℝ := fun p ↦ OnePoint.sphereCoords p 2
  have hh_cont : Continuous h := (continuous_apply 2).comp OnePoint.continuous_sphereCoords
  let F : ℕ → OnePoint ℂ → ℝ := fun n p ↦ Real.sin (2 * (n : ℝ) * Real.pi * h p)
  refine ⟨F, fun n ↦ Real.continuous_sin.comp (continuous_const.mul hh_cont), ?_⟩
  intro hEqui
  obtain ⟨δ, hδ_pos, hδ⟩ := isEquiBaireOne_iff.mp hEqui (1 / 2) (by norm_num)
  let C : ℕ → Set (OnePoint ℂ) :=
    fun m ↦ closure {p : OnePoint ℂ | (1 / ((m : ℝ) + 1) : ℝ) ≤ δ p}
  have hcov : (⋃ m : ℕ, C m) = Set.univ := by
    ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ p)
    refine ⟨m, subset_closure ?_⟩
    rw [Set.mem_ofPred_eq, div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    linarith [(div_lt_iff₀ (hδ_pos p)).mp hm, hδ_pos p]
  have : BaireSpace (OnePoint ℂ) := BaireSpace.of_t2Space_locallyCompactSpace
  obtain ⟨m, p₀, hp₀⟩ := nonempty_interior_of_iUnion_of_closed (fun _ ↦ isClosed_closure) hcov
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp₀)
  let η : ℝ := min r₀ (1 / ((m : ℝ) + 1)) / 2
  have hη_pos : 0 < η := by positivity
  have hball_sub : Metric.ball p₀ η ⊆ C m := fun q hq ↦ interior_subset (hr₀_sub
    (Metric.ball_subset_ball (by dsimp [η]; linarith [min_le_left r₀ (1 / ((m : ℝ) + 1))]) hq))
  have hex_fin : ∃ z₀ : ℂ, (z₀ : OnePoint ℂ) ∈ Metric.ball p₀ η := by
    induction p₀ using OnePoint.rec with
    | infty =>
      refine ⟨((η⁻¹ + 1 : ℝ) : ℂ), ?_⟩
      rw [Metric.mem_ball, chordalMetricSpace_dist_eq]
      refine chordalDist_coe_infty_lt_of_gt hη_pos ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
    | coe w => exact ⟨w, Metric.mem_ball_self hη_pos⟩
  obtain ⟨z₀, hz₀_ball⟩ := hex_fin
  have hopen_pre : IsOpen (((↑) : ℂ → OnePoint ℂ) ⁻¹' Metric.ball p₀ η) :=
    Metric.isOpen_ball.preimage OnePoint.continuous_coe
  obtain ⟨εc, hεc_pos, hεc_ball⟩ := Metric.isOpen_iff.mp hopen_pre z₀ hz₀_ball
  let z₁ : ℂ := if 0 ≤ z₀.re then z₀ + ((εc / 2 : ℝ) : ℂ) else z₀ - ((εc / 2 : ℝ) : ℂ)
  have hz₁_norm_sub : ‖z₁ - z₀‖ = εc / 2 := by
    dsimp [z₁]; split_ifs
    · rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hεc_pos)]
    · rw [sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hεc_pos)]
  have hsq_lt : ‖z₀‖ ^ 2 < ‖z₁‖ ^ 2 := by
    have hreim (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      simpa [Complex.normSq_eq_norm_sq, sq] using Complex.normSq_apply z
    rw [hreim z₀, hreim z₁]; dsimp [z₁]; split_ifs with hre
    · simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
      nlinarith [half_pos hεc_pos]
    · simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      nlinarith [half_pos hεc_pos]
  have hh_coe (z : ℂ) : h (z : OnePoint ℂ) = (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) := by
    simp [h, OnePoint.sphereCoords_coe, Complex.normSq_eq_norm_sq, div_eq_inv_mul]
  have hh_lt : h (z₀ : OnePoint ℂ) < h (z₁ : OnePoint ℂ) := by
    rw [hh_coe, hh_coe, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (h (z₁ : OnePoint ℂ) - h (z₀ : OnePoint ℂ)))
  have hspan : 2 * Real.pi <
      2 * (N : ℝ) * Real.pi * h (z₁ : OnePoint ℂ) -
        2 * (N : ℝ) * Real.pi * h (z₀ : OnePoint ℂ) := by
    have h1 := (div_lt_iff₀ (sub_pos.mpr hh_lt)).mp hN; nlinarith [Real.pi_pos]
  let γ : ℝ → OnePoint ℂ := fun t ↦ ((((1 - t) • z₀ + t • z₁) : ℂ) : OnePoint ℂ)
  have hγ_cont : Continuous γ := OnePoint.continuous_coe.comp
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const))
  have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball p₀ η := by
    intro t ⟨ht0, ht1⟩
    apply hεc_ball; rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : (1 - t) • z₀ + t • z₁ - z₀ = t • (z₁ - z₀) := by module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, hz₁_norm_sub]; nlinarith
  let φ : ℝ → ℝ := fun t ↦ 2 * (N : ℝ) * Real.pi * h (γ t)
  have hex_val : ∀ θ : ℝ, ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℤ, φ t = θ + (k : ℝ) * (2 * Real.pi) := by
    intro θ
    let k : ℤ := ⌊(φ 0 - θ) / (2 * Real.pi)⌋ + 1
    have hk_gt : (φ 0 - θ) / (2 * Real.pi) < k := by
      dsimp [k]; push_cast; exact Int.lt_floor_add_one _
    have hk_le : (k : ℝ) ≤ (φ 0 - θ) / (2 * Real.pi) + 1 := by
      dsimp [k]; push_cast; linarith [Int.floor_le ((φ 0 - θ) / (2 * Real.pi))]
    have hlow : φ 0 ≤ θ + (k : ℝ) * (2 * Real.pi) := by
      have := (div_lt_iff₀ Real.two_pi_pos).mp hk_gt; linarith
    have hhigh : θ + (k : ℝ) * (2 * Real.pi) ≤ φ 1 := by
      have h1 : (k : ℝ) * (2 * Real.pi) ≤ φ 0 - θ + 2 * Real.pi := by
        have := mul_le_mul_of_nonneg_right hk_le Real.two_pi_pos.le
        rwa [add_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne', one_mul] at this
      have hφ01 : 2 * Real.pi < φ 1 - φ 0 := by simpa [φ, γ] using hspan
      linarith
    obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc zero_le_one
      (continuous_const.mul (hh_cont.comp hγ_cont)).continuousOn ⟨hlow, hhigh⟩
    exact ⟨t, ht, k, hφt⟩
  obtain ⟨t₁, ht₁, k₁, hk₁⟩ := hex_val (Real.pi / 2)
  obtain ⟨t₂, ht₂, k₂, hk₂⟩ := hex_val (-(Real.pi / 2))
  have hex_near : ∀ q ∈ Metric.ball p₀ η, ∀ v : ℝ, F N q = v →
      ∃ q' ∈ Metric.ball p₀ η, (1 / ((m : ℝ) + 1) : ℝ) ≤ δ q' ∧ |F N q' - v| < 1 / 2 := by
    intro q hq v hv
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp
      ((Real.continuous_sin.comp (continuous_const.mul hh_cont)).continuousAt :
        ContinuousAt (F N) q) (1 / 2) (by norm_num)
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball q hq
    obtain ⟨q', hq'_set, hq'_dist⟩ := Metric.mem_closure_iff.mp (hball_sub hq)
      (min r₁ r₂) (lt_min hr₁_pos hr₂_pos)
    have hq'_dist' : dist q' q < min r₁ r₂ := by rwa [dist_comm]
    refine ⟨q', hr₂ (lt_of_lt_of_le hq'_dist' (min_le_right _ _)), hq'_set, ?_⟩
    dsimp [F] at hv ⊢
    simpa [Real.dist_eq, hv] using hr₁ (lt_of_lt_of_le hq'_dist' (min_le_left _ _))
  obtain ⟨q₁, hq₁_ball, hq₁_δ, hq₁_val⟩ := hex_near (γ t₁) (hγ_ball t₁ ht₁) 1
    (by change Real.sin (φ t₁) = 1; rw [hk₁, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two])
  obtain ⟨q₂, hq₂_ball, hq₂_δ, hq₂_val⟩ := hex_near (γ t₂) (hγ_ball t₂ ht₂) (-1)
    (by change Real.sin (φ t₂) = -1
        rw [hk₂, Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two])
  have hdist_q : dist q₁ q₂ < min (δ q₁) (δ q₂) := by
    calc dist q₁ q₂ ≤ dist q₁ p₀ + dist p₀ q₂ := dist_triangle _ _ _
      _ = dist q₁ p₀ + dist q₂ p₀ := by rw [dist_comm p₀ q₂]
      _ < η + η := add_lt_add (Metric.mem_ball.mp hq₁_ball) (Metric.mem_ball.mp hq₂_ball)
      _ ≤ 1 / ((m : ℝ) + 1) := by dsimp [η]; linarith [min_le_right r₀ (1 / ((m : ℝ) + 1))]
      _ ≤ min (δ q₁) (δ q₂) := le_min hq₁_δ hq₂_δ
  have hosc := hδ q₁ q₂ hdist_q N
  rw [Real.dist_eq] at hosc; rw [abs_lt] at hq₁_val hq₂_val
  linarith [le_abs_self (F N q₁ - F N q₂)]

/-! ### Pointwise collapsing on open sets (Lemma 3.8 — erratum and counterexamples) -/

/-- **Lemma 3.8 (under Definition 2.4)**: If `U ⊆ K` is a nonempty open subset of `OnePoint ℂ`
and `f_{t_n}(z) → p` for all `z ∈ U`, then `{f_t}_{t ≥ 0}` is not `IsSingleSeqEquiBaireOne` on
`K`. Openness in `OnePoint ℂ` (not merely in `K`) ensures `U` contains a point `z₀ ≠ p`. -/
theorem lemma_3_8_singleSeq (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0)
    (K U : Set (OnePoint ℂ)) (hUK : U ⊆ K) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (p : OnePoint ℂ) (t : ℕ → Set.Ici (0 : ℝ))
    (hlim : ∀ z ∈ U, Tendsto (fun n ↦ sl2Action (sl2Exp A htr (t n)) z) atTop (𝓝 p)) :
    ¬ IsSingleSeqEquiBaireOne (fun (s : Set.Ici (0 : ℝ)) (x : K) ↦
      sl2Action (sl2Exp A htr s) x) := by
  intro hF
  obtain ⟨u, huU⟩ := hU_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open u huU
  have hex_ne : ∃ z₀ ∈ U, z₀ ≠ p := by
    by_cases hup : u = p
    · subst hup
      induction u using OnePoint.rec with
      | infty =>
        refine ⟨((r⁻¹ + 1 : ℝ) : ℂ), hr_sub ?_, OnePoint.coe_ne_infty _⟩
        rw [Metric.mem_ball, chordalMetricSpace_dist_eq]
        refine chordalDist_coe_infty_lt_of_gt hr_pos ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
      | coe w =>
        refine ⟨((w + ((r / 2 : ℝ) : ℂ) : ℂ) : OnePoint ℂ), hr_sub ?_, fun h ↦ ?_⟩
        · rw [Metric.mem_ball, chordalMetricSpace_dist_eq]
          refine (chordalDist_coe_le_norm_sub _ _).trans_lt ?_
          rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (half_pos hr_pos)]
          exact half_lt_self hr_pos
        · have hw : w + ((r / 2 : ℝ) : ℂ) = w := OnePoint.coe_injective h
          exact (half_pos hr_pos).ne' (Complex.ofReal_eq_zero.mp (by linear_combination hw))
    · exact ⟨u, huU, hup⟩
  obtain ⟨z₀, hz₀U, hz₀_ne⟩ := hex_ne
  have hconst : ∀ n : ℕ, sl2Action (sl2Exp A htr (t n)) z₀ = z₀ := fun n ↦ by
    simpa using congr_fun (hF.eq_of_t2Space (t n) ⟨0, le_rfl⟩) ⟨z₀, hUK hz₀U⟩
  have hlim' := hlim z₀ hz₀U
  rw [funext hconst] at hlim'
  exact hz₀_ne (tendsto_nhds_unique tendsto_const_nhds hlim')

/-- Counterexample showing `U` must be open in `OnePoint ℂ` (not merely in the subspace topology
of `K`) in Lemma 3.8: for `K = U = {0}` and `p = 0`, `f_t(0) = 0` for all `t`, so
`IsSingleSeqEquiBaireOne` holds trivially on `K`. -/
theorem exists_subspace_open_collapse_singleSeq :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0) (K : Set (OnePoint ℂ)) (p : OnePoint ℂ),
      IsCompact K ∧ K.Nonempty ∧
      (∀ z ∈ K, Tendsto (fun n : ℕ ↦ sl2Action (sl2Exp A htr n) z) atTop (𝓝 p)) ∧
      IsSingleSeqEquiBaireOne (fun (s : Set.Ici (0 : ℝ)) (x : K) ↦
        sl2Action (sl2Exp A htr s) x) := by
  have hfix (t : ℝ) : sl2Action (sl2Exp ellipticGen ellipticGen_trace t) ((0 : ℂ) : OnePoint ℂ) =
      ((0 : ℂ) : OnePoint ℂ) := by
    simpa using (sl2Action_diag _ (sl2Exp_ellipticGen_coe t)).1 0
  refine ⟨ellipticGen, ellipticGen_trace, {((0 : ℂ) : OnePoint ℂ)}, ((0 : ℂ) : OnePoint ℂ),
    isCompact_singleton, Set.singleton_nonempty _, ?_, ?_⟩
  · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; simp [hfix]
  · rw [isSingleSeqEquiBaireOne_iff]
    refine ⟨fun _ _ ↦ ((0 : ℂ) : OnePoint ℂ), fun _ ↦ continuous_const, fun s x ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp x.2, hfix]; exact tendsto_const_nhds

/-- The canonical hyperbolic contraction generator `diag(-1/2, 1/2) ∈ sl₂(ℂ)`, whose action is
`z ↦ e^{-t} z` on `ℂ` and `∞ ↦ ∞`. -/
noncomputable def hyperbolicGen : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![-(1 / 2 : ℂ), (1 / 2 : ℂ)]

theorem hyperbolicGen_trace : hyperbolicGen.trace = 0 := by
  simp [hyperbolicGen]

private lemma sl2Exp_hyperbolicGen_coe (t : ℝ) :
    (sl2Exp hyperbolicGen hyperbolicGen_trace t : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![(Real.exp (-(t / 2)) : ℂ), (Real.exp (t / 2) : ℂ)] := by
  have h := sl2_exp_diag_conj hyperbolicGen_trace (P := 1) (μ := -(1 / 2 : ℂ))
    (by simp [hyperbolicGen]) t
  simp only [inv_one, one_mul, mul_one] at h
  rw [h]; congr 1; ext i; fin_cases i <;> dsimp
  · rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  · rw [Complex.ofReal_exp]; congr 1; push_cast; ring

theorem sl2Action_sl2Exp_hyperbolicGen (t : ℝ) :
    (∀ z : ℂ, sl2Action (sl2Exp hyperbolicGen hyperbolicGen_trace t) (z : OnePoint ℂ) =
      (((Real.exp (-t) : ℝ) : ℂ) * z : OnePoint ℂ)) ∧
    sl2Action (sl2Exp hyperbolicGen hyperbolicGen_trace t) ∞ = ∞ := by
  obtain ⟨hfin, hinf⟩ := sl2Action_diag _ (sl2Exp_hyperbolicGen_coe t)
  refine ⟨fun z ↦ ?_, hinf⟩
  rw [hfin z, ← Complex.ofReal_div, ← Real.exp_sub, show -(t / 2) - t / 2 = -t by ring]

private lemma isEquiBaireOne_hyperbolicGen_onePoint :
    IsEquiBaireOne (fun (t : Set.Ici (0 : ℝ)) (p : OnePoint ℂ) ↦
      sl2Action (sl2Exp hyperbolicGen hyperbolicGen_trace t) p) := by
  rw [isEquiBaireOne_iff]
  intro ε hε
  let δ : OnePoint ℂ → ℝ := OnePoint.rec 1 fun z : ℂ ↦
    let s := chordalDist (z : OnePoint ℂ) ∞
    min (s / 2) (ε * s ^ 2 / 4)
  have hs_pos : ∀ z : ℂ, 0 < chordalDist (z : OnePoint ℂ) ∞ := fun z ↦ by
    rw [chordalDist_coe_infty_eq_inv_sqrt]; positivity
  have hδ_pos : ∀ p : OnePoint ℂ, 0 < δ p := fun p ↦ by
    induction p using OnePoint.rec with
    | infty => exact zero_lt_one
    | coe z => exact lt_min (half_pos (hs_pos z)) (by have := hs_pos z; positivity)
  refine ⟨δ, hδ_pos, fun p q hpq t ↦ ?_⟩
  rw [chordalMetricSpace_dist_eq] at hpq ⊢
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => simp [hε.le]
    | coe w =>
      exfalso
      have h1 : chordalDist ∞ (w : OnePoint ℂ) < chordalDist (w : OnePoint ℂ) ∞ / 2 :=
        lt_of_lt_of_le hpq (le_trans (min_le_right _ _) (min_le_left _ _))
      rw [chordalDist_comm] at h1; linarith [hs_pos w]
  | coe z =>
    induction q using OnePoint.rec with
    | infty =>
      exfalso
      have h1 : chordalDist (z : OnePoint ℂ) ∞ < chordalDist (z : OnePoint ℂ) ∞ / 2 :=
        lt_of_lt_of_le hpq (le_trans (min_le_left _ _) (min_le_left _ _))
      linarith [hs_pos z]
    | coe w =>
      set sz := chordalDist (z : OnePoint ℂ) ∞
      set sw := chordalDist (w : OnePoint ℂ) ∞
      have hsz : 0 < sz := hs_pos z
      have hlt_half : chordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) < sz / 2 :=
        lt_of_lt_of_le hpq (le_trans (min_le_left _ _) (min_le_left _ _))
      have hlt_eps : chordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) < ε * sz ^ 2 / 4 :=
        lt_of_lt_of_le hpq (le_trans (min_le_left _ _) (min_le_right _ _))
      have hsw_gt : sz / 2 < sw := by
        linarith [chordalDist_triangle (z : OnePoint ℂ) (w : OnePoint ℂ) ∞]
      have hprod_eq : chordalDist (z : OnePoint ℂ) (w : OnePoint ℂ) = ‖z - w‖ * (sz * sw) := by
        have hsz_eq : sz = (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ := chordalDist_coe_infty_eq_inv_sqrt z
        have hsw_eq : sw = (Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ := chordalDist_coe_infty_eq_inv_sqrt w
        rw [chordalDist_coe_coe, hsz_eq, hsw_eq, Real.sqrt_mul (by positivity),
          div_eq_mul_inv, _root_.mul_inv_rev]
        ring
      have hzw : ‖z - w‖ < ε := by
        have h1 : ‖z - w‖ * (sz * (sz / 2)) ≤ ‖z - w‖ * (sz * sw) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsw_gt.le hsz.le) (norm_nonneg _)
        have h2 : ‖z - w‖ * (sz * (sz / 2)) < ε * sz ^ 2 / 4 := h1.trans_lt (hprod_eq ▸ hlt_eps)
        have hsq_pos : 0 < sz ^ 2 := sq_pos_of_pos hsz
        nlinarith [norm_nonneg (z - w)]
      rw [(sl2Action_sl2Exp_hyperbolicGen t).1 z, (sl2Action_sl2Exp_hyperbolicGen t).1 w]
      refine (chordalDist_coe_le_norm_sub _ _).trans ?_
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2)
      nlinarith [norm_nonneg (z - w)]

/-- **Erratum / Counterexample to Lemma 3.8 under Definition 2.5**: For `A = diag(-1/2, 1/2)`,
`f_n(z) = e^{-n} z → 0` for every `z` in the nonempty open set `U = range ((↑) : ℂ → OnePoint ℂ)`,
yet `{f_t}_{t ≥ 0}` IS globally `IsEquiBaireOne` on `OnePoint ℂ` (hence on every `K`). -/
theorem not_lemma_3_8_isEquiBaireOne :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0)
      (K U : Set (OnePoint ℂ)) (p : OnePoint ℂ) (t : ℕ → Set.Ici (0 : ℝ)),
      IsCompact K ∧ U ⊆ K ∧ IsOpen U ∧ U.Nonempty ∧
      Tendsto (fun n ↦ (t n : ℝ)) atTop atTop ∧
      (∀ z ∈ U, Tendsto (fun n ↦ sl2Action (sl2Exp A htr (t n)) z) atTop (𝓝 p)) ∧
      IsEquiBaireOne (fun (s : Set.Ici (0 : ℝ)) (x : K) ↦ sl2Action (sl2Exp A htr s) x) := by
  refine ⟨hyperbolicGen, hyperbolicGen_trace, Set.univ, Set.range ((↑) : ℂ → OnePoint ℂ),
    ((0 : ℂ) : OnePoint ℂ), fun n ↦ ⟨n, Nat.cast_nonneg n⟩, isCompact_univ, Set.subset_univ _,
    OnePoint.isOpen_range_coe, ⟨((0 : ℂ) : OnePoint ℂ), 0, rfl⟩, tendsto_natCast_atTop_atTop,
    ?_, isEquiBaireOne_hyperbolicGen_onePoint.restrict Set.univ⟩
  rintro _ ⟨z, rfl⟩
  simp_rw [(sl2Action_sl2Exp_hyperbolicGen _).1 z]
  refine OnePoint.continuous_coe.continuousAt.tendsto.comp ?_
  have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hexp0).mul_const z

/-- On `K = {z : ℂ | ‖z‖ ≤ 1}` embedded in `OnePoint ℂ`, the hyperbolic contraction family is
equicontinuous (even though `f_n(z) → 0` on its open interior). -/
theorem equicontinuous_hyperbolic_closedBall :
    Equicontinuous (fun (t : Set.Ici (0 : ℝ))
      (x : ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) 1) ↦
      sl2Action (sl2Exp hyperbolicGen hyperbolicGen_trace t) x) := by
  intro x; rw [Metric.equicontinuousAt_iff]; intro ε hε
  refine ⟨ε / 2, half_pos hε, fun y hxy t ↦ ?_⟩
  rcases x.2 with ⟨z, hz, hzx⟩; rcases y.2 with ⟨w, hw, hwy⟩
  rw [Subtype.dist_eq, ← hzx, ← hwy, chordalMetricSpace_dist_eq, chordalDist_coe_coe] at hxy
  rw [← hzx, ← hwy, (sl2Action_sl2Exp_hyperbolicGen t).1 z, (sl2Action_sl2Exp_hyperbolicGen t).1 w,
    chordalMetricSpace_dist_eq]
  have hz2 : ‖z‖ ^ 2 ≤ 1 := by
    have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    nlinarith [norm_nonneg z]
  have hw2 : ‖w‖ ^ 2 ≤ 1 := by
    have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    nlinarith [norm_nonneg w]
  have hden_le : Real.sqrt ((1 + ‖w‖ ^ 2) * (1 + ‖z‖ ^ 2)) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖w‖]⟩
  have hzw : ‖w - z‖ < ε := by
    have h1 := (div_lt_iff₀ (by positivity :
      0 < Real.sqrt ((1 + ‖w‖ ^ 2) * (1 + ‖z‖ ^ 2)))).mp hxy
    nlinarith
  refine (chordalDist_coe_le_norm_sub _ _).trans_lt ?_
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    norm_sub_rev]
  have hexp_le : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2)
  nlinarith [norm_nonneg (w - z)]

/-! ### Relatively compact one-parameter subgroups (Lemma 3.9 — erratum and repair) -/

/-- **Erratum / Counterexample to Lemma 3.9 under Definition 2.4**: The rotation subgroup
generated by `ellipticGen = diag(i, -i)` lies in `SU(2)` and is relatively compact in `SL(2, ℂ)`,
yet fails `IsSingleSeqEquiBaireOne` on `OnePoint ℂ`. -/
theorem not_lemma_3_9_singleSeq :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0),
      IsCompact (closure (Set.range (sl2Exp A htr))) ∧
      ¬ IsSingleSeqEquiBaireOne (fun (t : Set.Ici (0 : ℝ)) (p : OnePoint ℂ) ↦
        sl2Action (sl2Exp A htr t) p) :=
  ⟨ellipticGen, ellipticGen_trace, isCompact_closure_range_sl2Exp_of_conj_su2 ellipticGen_trace 1
    (fun t ↦ by simpa using sl2Exp_ellipticGen_mem_su2 t), not_isSingleSeqEquiBaireOne_elliptic⟩

/-- **Repaired Lemma 3.9 (equicontinuity)**: If `{exp(tA) : t ∈ ℝ}` is relatively compact in
`SL(2, ℂ)`, then `{sl2Action (sl2Exp A htr t) : t ≥ 0}` is globally equicontinuous on `OnePoint ℂ`
(and hence on every subset `K`). -/
theorem lemma_3_9_equicontinuous (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0)
    (hK : IsCompact (closure (Set.range (sl2Exp A htr)))) :
    Equicontinuous (fun (t : Set.Ici (0 : ℝ)) (x : OnePoint ℂ) ↦
      sl2Action (sl2Exp A htr t) x) := by
  have hiff := isCompact_closure_range_sl2Exp_iff A htr
  obtain ⟨P, hP⟩ := hiff.2.2.1.mp (hiff.2.1.mp (hiff.1.mp hK))
  obtain ⟨L₁, hL₁_pos, hL₁⟩ := exists_chordal_lipschitz_psl2 (P : PSL(2, ℂ))
  obtain ⟨L₂, _, hL₂⟩ := exists_chordal_lipschitz_psl2 (P⁻¹ : PSL(2, ℂ))
  refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ (L₁ * L₂) * r)
    ((Continuous.tendsto (continuous_const.mul continuous_id) (0 : ℝ)).trans_eq
      (congrArg 𝓝 (mul_zero _))) _ (fun x y t ↦ ?_)
  rw [chordalMetricSpace_dist_eq, chordalMetricSpace_dist_eq]
  let U : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨_, hP t⟩
  have htoSL : Matrix.specialUnitaryGroup.toSL U = P⁻¹ * sl2Exp A htr t * P := by
    apply Matrix.SpecialLinearGroup.ext; intro i j
    exact congr_fun (congr_fun (Matrix.specialUnitaryGroup.coe_toSL U) i) j
  have hconj (p : OnePoint ℂ) : sl2Action (sl2Exp A htr t) p =
      (P : PSL(2, ℂ)) • ((Matrix.specialUnitaryGroup.toPSL U : PSL(2, ℂ)) •
        ((P⁻¹ : PSL(2, ℂ)) • p)) := by
    rw [Matrix.specialUnitaryGroup.toPSL_apply, htoSL]
    change sl2Action (sl2Exp A htr t) p =
      sl2Action P (sl2Action (P⁻¹ * sl2Exp A htr t * P) (sl2Action P⁻¹ p))
    rw [← sl2Action_mul, ← sl2Action_mul]; congr 1; group
  rw [hconj x, hconj y]
  calc chordalDist ((P : PSL(2, ℂ)) • ((Matrix.specialUnitaryGroup.toPSL U : PSL(2, ℂ)) •
          ((P⁻¹ : PSL(2, ℂ)) • x)))
        ((P : PSL(2, ℂ)) • ((Matrix.specialUnitaryGroup.toPSL U : PSL(2, ℂ)) •
          ((P⁻¹ : PSL(2, ℂ)) • y)))
      ≤ L₁ * chordalDist ((Matrix.specialUnitaryGroup.toPSL U : PSL(2, ℂ)) •
          ((P⁻¹ : PSL(2, ℂ)) • x))
        ((Matrix.specialUnitaryGroup.toPSL U : PSL(2, ℂ)) • ((P⁻¹ : PSL(2, ℂ)) • y)) :=
        hL₁ _ _
    _ = L₁ * chordalDist ((P⁻¹ : PSL(2, ℂ)) • x) ((P⁻¹ : PSL(2, ℂ)) • y) := by
        rw [chordalDist_su2_smul]
    _ ≤ L₁ * (L₂ * chordalDist x y) := mul_le_mul_of_nonneg_left (hL₂ x y) hL₁_pos.le
    _ = (L₁ * L₂) * chordalDist x y := by ring

/-- **Repaired Lemma 3.9 (Definition 2.5)**: Relative compactness of `{exp(tA)}` implies
`IsEquiBaireOne` on every subset `K ⊆ OnePoint ℂ`. -/
theorem lemma_3_9_isEquiBaireOne (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0)
    (hK : IsCompact (closure (Set.range (sl2Exp A htr)))) (K : Set (OnePoint ℂ)) :
    IsEquiBaireOne (fun (t : Set.Ici (0 : ℝ)) (x : K) ↦ sl2Action (sl2Exp A htr t) x) :=
  (Equicontinuous.isEquiBaireOne (lemma_3_9_equicontinuous A htr hK)).restrict K

/-! ### Main characterization of one-parameter subgroups (Theorem 1.2 — erratum and repair) -/

/-- **Erratum to Theorem 1.2 under Definition 2.4 (`IsSingleSeqEquiBaireOne`)**: The `⇐`
direction fails: `ellipticGen = diag(i, -i)` generates a relatively compact subgroup of `SU(2)`,
yet is not `IsSingleSeqEquiBaireOne` on the compact set `Set.univ ⊆ OnePoint ℂ`. -/
theorem not_thm_main2_singleSeq :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0),
      IsCompact (closure (Set.range (sl2Exp A htr))) ∧
      ¬ ∀ K : Set (OnePoint ℂ), IsCompact K →
        IsSingleSeqEquiBaireOne (fun (t : Set.Ici (0 : ℝ)) (x : K) ↦
          sl2Action (sl2Exp A htr t) x) := by
  refine ⟨ellipticGen, ellipticGen_trace,
    isCompact_closure_range_sl2Exp_of_conj_su2 ellipticGen_trace 1
      (fun t ↦ by simpa using sl2Exp_ellipticGen_mem_su2 t), fun hAll ↦ ?_⟩
  apply not_isSingleSeqEquiBaireOne_elliptic
  obtain ⟨g, hgc, hgt⟩ := isSingleSeqEquiBaireOne_iff.mp (hAll Set.univ isCompact_univ)
  rw [isSingleSeqEquiBaireOne_iff]
  refine ⟨fun n x ↦ g n ⟨x, trivial⟩,
    fun n ↦ (hgc n).comp (continuous_id.subtype_mk fun _ ↦ trivial), fun t x ↦ hgt t ⟨x, trivial⟩⟩

private lemma not_isCompact_closure_range_hyperbolicGen :
    ¬ IsCompact (closure (Set.range (sl2Exp hyperbolicGen hyperbolicGen_trace))) := by
  intro hK
  have hiff := isCompact_closure_range_sl2Exp_iff hyperbolicGen hyperbolicGen_trace
  rcases hiff.2.2.2.mp (hiff.2.1.mp (hiff.1.mp hK)) with h0 | ⟨_, hpos⟩
  · have h := congr_fun (congr_fun h0 0) 0; simp [hyperbolicGen] at h
  · have hdet : hyperbolicGen.det.re = -(1 / 4 : ℝ) := by simp [hyperbolicGen]; norm_num
    linarith

/-- **Erratum to Theorem 1.2 under Definition 2.5 (`IsEquiBaireOne`)**: The `⇒` direction fails:
`hyperbolicGen = diag(-1/2, 1/2)` satisfies `IsEquiBaireOne` on every compact `K ⊆ OnePoint ℂ`,
yet `{exp(tA) : t ∈ ℝ}` is NOT relatively compact in `SL(2, ℂ)`. -/
theorem not_thm_main2_isEquiBaireOne :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0),
      (∀ K : Set (OnePoint ℂ), IsCompact K →
        IsEquiBaireOne (fun (t : Set.Ici (0 : ℝ)) (x : K) ↦ sl2Action (sl2Exp A htr t) x)) ∧
      ¬ IsCompact (closure (Set.range (sl2Exp A htr))) :=
  ⟨hyperbolicGen, hyperbolicGen_trace,
    fun K _ ↦ isEquiBaireOne_hyperbolicGen_onePoint.restrict K,
    not_isCompact_closure_range_hyperbolicGen⟩

private lemma not_equicontinuous_of_conj {f : Set.Ici (0 : ℝ) → SL(2, ℂ)} (P : SL(2, ℂ))
    (hnot : ¬ Equicontinuous (fun (t : Set.Ici (0 : ℝ)) (x : OnePoint ℂ) ↦
      sl2Action (P⁻¹ * f t * P) x)) :
    ¬ Equicontinuous (fun (t : Set.Ici (0 : ℝ)) (x : OnePoint ℂ) ↦ sl2Action (f t) x) := by
  intro hEq; apply hnot
  obtain ⟨L, hL_pos, hL⟩ := exists_chordal_lipschitz_psl2 (P⁻¹ : PSL(2, ℂ))
  intro x; rw [Metric.equicontinuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.equicontinuousAt_iff.mp (hEq (sl2Action P x)) (ε / L)
    (div_pos hε hL_pos)
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.continuousAt_iff.mp (continuous_sl2Action P).continuousAt δ hδ_pos
  refine ⟨η, hη_pos, fun y hxy t ↦ ?_⟩
  have hact (p : OnePoint ℂ) : sl2Action (P⁻¹ * f t * P) p =
      (P⁻¹ : PSL(2, ℂ)) • sl2Action (f t) (sl2Action P p) := by
    change sl2Action (P⁻¹ * f t * P) p = sl2Action P⁻¹ (sl2Action (f t) (sl2Action P p))
    rw [← sl2Action_mul, ← sl2Action_mul, mul_assoc]
  rw [chordalMetricSpace_dist_eq, hact x, hact y]
  have hstep := hδ (sl2Action P y) (hη hxy) t
  rw [chordalMetricSpace_dist_eq] at hstep
  calc chordalDist ((P⁻¹ : PSL(2, ℂ)) • sl2Action (f t) (sl2Action P x))
        ((P⁻¹ : PSL(2, ℂ)) • sl2Action (f t) (sl2Action P y))
      ≤ L * chordalDist (sl2Action (f t) (sl2Action P x)) (sl2Action (f t) (sl2Action P y)) :=
        hL _ _
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hstep hL_pos
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

private lemma not_equicontinuous_diag_of_re_ne_zero {f : Set.Ici (0 : ℝ) → SL(2, ℂ)}
    {μ : ℂ} (hre : μ.re ≠ 0)
    (hdiag : ∀ t : Set.Ici (0 : ℝ), (f t : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (μ * (t.1 : ℂ)), Complex.exp (-(μ * (t.1 : ℂ)))]) :
    ¬ Equicontinuous (fun (t : Set.Ici (0 : ℝ)) (x : OnePoint ℂ) ↦ sl2Action (f t) x) := by
  intro hEq
  have hact (t : Set.Ici (0 : ℝ)) (z : ℂ) :
      sl2Action (f t) (z : OnePoint ℂ) =
        ((Complex.exp (2 * μ * (t.1 : ℂ)) * z : ℂ) : OnePoint ℂ) ∧
      sl2Action (f t) ∞ = ∞ := by
    obtain ⟨hfin, hinf⟩ := sl2Action_diag (f t) (hdiag t)
    refine ⟨?_, hinf⟩
    rw [hfin z, ← Complex.exp_sub]; congr 3; ring
  have hhalf_lt : (1 / 2 : ℝ) < (Real.sqrt 2)⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rcases lt_or_gt_of_ne hre with hlt | hgt
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.equicontinuousAt_iff.mp (hEq ∞) (1 / 2) (by norm_num)
    obtain ⟨T, hT0, hT⟩ := exists_nonneg_lt_exp_mul (by linarith : 0 < -(2 * μ.re)) δ⁻¹
    let z : ℂ := Complex.exp (-(2 * μ * (T : ℂ)))
    have hnorm_gt : δ⁻¹ < ‖z‖ := by
      rw [complex_norm_exp]; simpa [Complex.mul_re, neg_mul] using hT
    have hbd := hδ (z : OnePoint ℂ) (chordalDist_coe_infty_lt_of_gt hδ_pos hnorm_gt) ⟨T, hT0⟩
    rw [(hact ⟨T, hT0⟩ z).2, (hact ⟨T, hT0⟩ z).1, show Complex.exp (2 * μ * (T : ℂ)) * z = 1 by
      dsimp [z]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero],
      chordalMetricSpace_dist_eq, chordalDist_infty_coe_eq_inv_sqrt] at hbd
    norm_num at hbd; linarith
  · obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.equicontinuousAt_iff.mp (hEq ((0 : ℂ) : OnePoint ℂ)) (1 / 2) (by norm_num)
    obtain ⟨T, hT0, hT⟩ := exists_nonneg_lt_exp_mul (by linarith : 0 < 2 * μ.re) δ⁻¹
    let z : ℂ := Complex.exp (-(2 * μ * (T : ℂ)))
    have hdist : dist (z : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) < δ := by
      rw [chordalMetricSpace_dist_eq]
      refine (chordalDist_coe_le_norm_sub z 0).trans_lt ?_
      rw [sub_zero, complex_norm_exp, show (-(2 * μ * (T : ℂ))).re = -(2 * μ.re * T) by
        simp [Complex.mul_re], Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hδ_pos]
      exact hT
    have hbd := hδ (z : OnePoint ℂ) hdist ⟨T, hT0⟩
    rw [(hact ⟨T, hT0⟩ 0).1, mul_zero, (hact ⟨T, hT0⟩ z).1,
      show Complex.exp (2 * μ * (T : ℂ)) * z = 1 by
        dsimp [z]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero],
      chordalMetricSpace_dist_eq, chordalDist_coe_coe] at hbd
    norm_num at hbd; linarith

private lemma not_equicontinuous_parabolic_std {f : Set.Ici (0 : ℝ) → SL(2, ℂ)}
    (hpar : ∀ t : Set.Ici (0 : ℝ), (f t : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![1, (t.1 : ℂ)], ![0, 1]]) :
    ¬ Equicontinuous (fun (t : Set.Ici (0 : ℝ)) (x : OnePoint ℂ) ↦ sl2Action (f t) x) := by
  intro hEq
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.equicontinuousAt_iff.mp (hEq ∞) (1 / 2) (by norm_num)
  let T : ℝ := δ⁻¹ + 1
  have hT_pos : 0 < T := by positivity
  have hdist : dist (((-T : ℝ) : ℂ) : OnePoint ℂ) ∞ < δ := by
    rw [chordalMetricSpace_dist_eq]
    refine chordalDist_coe_infty_lt_of_gt hδ_pos ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hT_pos]; dsimp [T]; linarith
  have hbd := hδ (((-T : ℝ) : ℂ) : OnePoint ℂ) hdist ⟨T, hT_pos.le⟩
  have hmat := hpar ⟨T, hT_pos.le⟩
  have h00 : f ⟨T, hT_pos.le⟩ 0 0 = 1 := congr_fun (congr_fun hmat 0) 0
  have h01 : f ⟨T, hT_pos.le⟩ 0 1 = (T : ℂ) := congr_fun (congr_fun hmat 0) 1
  have h10 : f ⟨T, hT_pos.le⟩ 1 0 = 0 := congr_fun (congr_fun hmat 1) 0
  have h11 : f ⟨T, hT_pos.le⟩ 1 1 = 1 := congr_fun (congr_fun hmat 1) 1
  rw [sl2Action_infty, sl2Action_coe, h00, h01, h10, h11] at hbd
  simp only [↓reduceIte, zero_mul, zero_add, one_ne_zero, one_mul, Complex.ofReal_neg,
    neg_add_cancel, zero_div, chordalMetricSpace_dist_eq, chordalDist_infty_coe_eq_inv_sqrt] at hbd
  norm_num at hbd

/-- **Repaired Theorem 1.2 (`\label{thm main2}` with `Equicontinuous`)**: For every `A ∈ sl₂(ℂ)`
(`A.trace = 0`), equicontinuity of `{sl2Action (sl2Exp A htr t) : t ≥ 0}` on every compact
subset of `OnePoint ℂ`, global equicontinuity on `OnePoint ℂ`, relative compactness of
`{sl2Exp A htr t : t ∈ ℝ}` in `SL(2, ℂ)`, and `SU(2)`-conjugacy are pairwise equivalent. -/
theorem theorem_main2_equicontinuous (A : Matrix (Fin 2) (Fin 2) ℂ) (htr : A.trace = 0) :
    ((∀ K : Set (OnePoint ℂ), IsCompact K →
      Equicontinuous (fun (t : Set.Ici (0 : ℝ)) (x : K) ↦ sl2Action (sl2Exp A htr t) x)) ↔
      Equicontinuous (fun (t : Set.Ici (0 : ℝ)) (x : OnePoint ℂ) ↦
        sl2Action (sl2Exp A htr t) x)) ∧
    (Equicontinuous (fun (t : Set.Ici (0 : ℝ)) (x : OnePoint ℂ) ↦
      sl2Action (sl2Exp A htr t) x) ↔
      IsCompact (closure (Set.range (sl2Exp A htr)))) ∧
    (IsCompact (closure (Set.range (sl2Exp A htr))) ↔
      ∃ P : SL(2, ℂ), ∀ t : ℝ,
        (↑(P⁻¹ * sl2Exp A htr t * P) : Matrix (Fin 2) (Fin 2) ℂ) ∈
          Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  have hiff := isCompact_closure_range_sl2Exp_iff A htr
  have h1 : (∀ K : Set (OnePoint ℂ), IsCompact K →
      Equicontinuous (fun (t : Set.Ici (0 : ℝ)) (x : K) ↦ sl2Action (sl2Exp A htr t) x)) ↔
      Equicontinuous (fun (t : Set.Ici (0 : ℝ)) (x : OnePoint ℂ) ↦
        sl2Action (sl2Exp A htr t) x) := by
    refine ⟨fun hAll x ↦ ?_, fun hGlob K _ x ↦ ?_⟩
    · rw [Metric.equicontinuousAt_iff]; intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.equicontinuousAt_iff.mp
        (hAll Set.univ isCompact_univ ⟨x, trivial⟩) ε hε
      exact ⟨δ, hδ_pos, fun y hxy t ↦ hδ ⟨y, trivial⟩ hxy t⟩
    · rw [Metric.equicontinuousAt_iff]; intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.equicontinuousAt_iff.mp (hGlob x.1) ε hε
      exact ⟨δ, hδ_pos, fun y hxy t ↦ hδ y.1 hxy t⟩
  have h2 : Equicontinuous (fun (t : Set.Ici (0 : ℝ)) (x : OnePoint ℂ) ↦
      sl2Action (sl2Exp A htr t) x) → IsCompact (closure (Set.range (sl2Exp A htr))) := by
    intro hEq
    rcases lemma_3_6_classification A htr with hEll | ⟨P, r, hr0, hHyp⟩ | ⟨P, hPar⟩ |
        ⟨P, α, β, hα0, _, hLox⟩
    · exact hiff.1.mpr (hiff.2.1.mpr hEll)
    · exfalso; refine not_equicontinuous_of_conj P ?_ hEq
      refine not_equicontinuous_diag_of_re_ne_zero (μ := (r : ℂ)) (by simpa using hr0) fun t ↦ ?_
      simpa [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_exp] using hHyp t.1
    · exfalso; refine not_equicontinuous_of_conj P ?_ hEq
      exact not_equicontinuous_parabolic_std fun t ↦ hPar t.1
    · exfalso; refine not_equicontinuous_of_conj P ?_ hEq
      exact not_equicontinuous_diag_of_re_ne_zero (μ := (α : ℂ) + (β : ℂ) * Complex.I)
        (by simpa using hα0) fun t ↦ hLox t.1
  exact ⟨h1, ⟨h2, lemma_3_9_equicontinuous A htr⟩, hiff.1.trans (hiff.2.1.trans hiff.2.2.1)⟩

/-- Contrast with Lemma 3.8: for `hyperbolicGen`, `Equicontinuous` fails on `OnePoint ℂ`. -/
theorem not_equicontinuous_hyperbolic_onePoint :
    ¬ Equicontinuous (fun (t : Set.Ici (0 : ℝ)) (p : OnePoint ℂ) ↦
      sl2Action (sl2Exp hyperbolicGen hyperbolicGen_trace t) p) :=
  fun hEq ↦ not_isCompact_closure_range_hyperbolicGen
    ((theorem_main2_equicontinuous hyperbolicGen hyperbolicGen_trace).2.1.mp hEq)

end ChordalMetric

end

end Papers.arxiv_2603_03794
