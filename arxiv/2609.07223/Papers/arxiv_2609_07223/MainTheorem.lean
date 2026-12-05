module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peigen Li, Siyong Tao, "On the relations
   among algebraic models for the MinRank problem", arXiv:2609.07223,
   https://arxiv.org/abs/2609.07223. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07223.RelationsKSMinors
public import Papers.arxiv_2609_07223.RelationsSuppKS
public import Papers.arxiv_2609_07223.RelationsSuppMinors

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Main Theorem and Non-Vacuity Witnesses (`arXiv:2609.07223`)

This module packages the three parts of Theorem 1.1 from Peigen Li and Siyong Tao, *"On the
relations among algebraic models for the MinRank problem"* (`arXiv:2609.07223`), together with
concrete non-degenerate MinRank instances (`0 < r < min m n`) witnessing joint satisfiability of all
hypotheses and all three algebraic model varieties (`V_minors`, `V_KS`, `V_supp`, `V_supp^Gb`).

## Main declarations

* `mainTheorem_part1`: `I_minors ⊆ I_KS ∩ R`, and localization at any `r`-minor `Δ` supported on
  the terminal column block `T₀ = {n - r, ..., n - 1}` yields `(I_minors)_Δ = (I_KS)_Δ ∩ R_Δ`.
* `mainTheorem_part2`: the `Fq`-algebra isomorphism `Φ : R̃_supp ≃ₐ[Fq] R_KS` maps
  `I_supp ∩ R̃_supp` onto `I_KS`.
* `mainTheorem_part3`: for every `T ∈ P_r(n)`, `C_T ^ (r + 1) * I_minors ⊆ I_supp^Gb`, and over a
  finite field `Fq` with `r < n`,
  `I_minors + ⟨x_i^q - x_i⟩ = ((I_supp^Gb + ⟨x_i^q - x_i, C_T^q - C_T⟩) : ⟨C_T⟩) ∩ R`.
* `mainTheorem`: combined statement of parts (1)–(3) over a finite field `Fq` with `r < min m n`
  (or `r ≤ n` for (1) and (2), `r < n` for (3)).
* `nonvacuity_M`: concrete non-degenerate MinRank instance over `ZMod 2` with `k = 1`, `m = 2`,
  `n = 3`, `r = 1` (`0 < r < min m n`), together with nonzero terminal-column `r`-minor `Δ` and
  explicit witnesses in `V_minors`, `V_KS`, `V_supp`, and `V_supp^Gb` showing joint satisfiability
  of all theorem hypotheses (`nonvacuity_joint_witnesses`).

## Source correspondence

* `Reg.tex`:
  - Theorem 1.1, lines 219–228:
    - Part (1): `mainTheorem_part1`.
    - Part (2): `mainTheorem_part2`.
    - Part (3): `mainTheorem_part3`.
    - Combined statement: `mainTheorem`.

## Formalization Notes

None in `mainTheorem`; see `Papers.arxiv_2609_07223.erratum_line583_counterexample` for the
missing saturation in Proposition 3.7(2) (`Reg.tex`, line 583), which Theorem 1.1(3) states
correctly.
-/

@[expose] public section

namespace Papers.arxiv_2609_07223

section MainTheorem

/-- Over any commutative ring `Fq` with `r ≤ n`:
1. `I_minors ⊆ I_KS ∩ R`.
2. For any `r`-minor `Δ = |(M_x)_{T₁, T₀}|` of `M_x` with columns indexed by the terminal block
   `T₀ = {n - r, ..., n - 1}` (when `Δ ≠ 0`), `(I_minors)_Δ = (I_KS)_Δ ∩ R_Δ`. -/
theorem mainTheorem_part1 {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) :
    minorsIdeal M r ≤ (ksIdeal M hrn).comap (ksIncl Fq k n r).toRingHom ∧
      ∀ (T₁ : Set.powersetCard (Fin m) r),
        let Δ : MvPolynomial (Fin k) Fq := submatrixMinor (mxMatrix M) T₁ (topBlockT₀ n r hrn)
        Δ ≠ 0 →
          (minorsIdeal M r).map (algebraMap (MvPolynomial (Fin k) Fq) (Localization.Away Δ)) =
            ((ksIdeal M hrn).map
              (algebraMap (MvPolynomial (KSVar k n r) Fq)
                (Localization.Away (ksIncl Fq k n r Δ)))).comap
              (Localization.awayMap (ksIncl Fq k n r).toRingHom Δ) :=
  ⟨minorsIdeal_le_comap_ksIdeal M hrn,
   fun T₁ _ ↦ map_localizationAway_minorsIdeal_eq_comap_ksIdeal M hrn T₁⟩

/-- Over any commutative ring `Fq` with `r ≤ n`, the `Fq`-algebra isomorphism
`Φ : R̃_supp = R[C_{T_{i,j}}] ≃ₐ[Fq] R_KS` sending `x_s ↦ x_s` and
`C_{T_{i,j}} ↦ (-1)^(i+1) * y_{i,j}` satisfies `Φ(I_supp ∩ R̃_supp) = I_KS`. -/
theorem mainTheorem_part2 {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) :
    ((suppIdeal M hrn).comap (suppSubIncl Fq k n r hrn).toRingHom).map
        (phiIso Fq k n r hrn).toRingHom =
      ksIdeal M hrn :=
  phiIso_map_comap_suppIdeal_eq_ksIdeal M hrn

/-- Over a finite field `Fq` with `r < n`:
1. For any `T ∈ P_r(n)`, `C_T^(r+1) * I_minors ⊆ I_supp^Gb`.
2. `I_minors + ⟨x_i^q - x_i⟩ = ((I_supp^Gb + ⟨x_i^q - x_i, C_T^q - C_T⟩) : ⟨C_T : T ∈ P_r(n)⟩) ∩ R`.
-/
theorem mainTheorem_part3 {Fq : Type*} [Field Fq] [Finite Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r < n) :
    (∀ (T : Set.powersetCard (Fin n) r) {p : MvPolynomial (Fin k) Fq},
      p ∈ minorsIdeal M r →
        MvPolynomial.X (Sum.inr T) ^ (r + 1) * suppGbIncl Fq k n r p ∈ suppGbIdeal M r) ∧
      minorsIdeal M r ⊔ MvPolynomial.frobeniusVanishingIdeal Fq (Fin k) =
        ((suppGbIdeal M r ⊔ MvPolynomial.frobeniusVanishingIdeal Fq (SuppGbVar k n r)).colon
          (Ideal.span (Set.range fun T : Set.powersetCard (Fin n) r ↦
            (MvPolynomial.X (Sum.inr T) : MvPolynomial (SuppGbVar k n r) Fq)))).comap
          (suppGbIncl Fq k n r).toRingHom :=
  ⟨fun T _ hp ↦ X_pow_mul_minorsIdeal_le_suppGbIdeal M r T hp,
   minorsIdeal_sup_frobenius_eq_colon_comap M hrn⟩

/-- Combined ideal-theoretic relations between the Minors, Kipnis–Shamir, and Support Minors
models over a finite field `Fq` for `M : Fin k → Matrix (Fin m) (Fin n) Fq` with `r < n`. -/
theorem mainTheorem {Fq : Type*} [Field Fq] [Finite Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r < n) :
    (minorsIdeal M r ≤ (ksIdeal M hrn.le).comap (ksIncl Fq k n r).toRingHom ∧
      ∀ (T₁ : Set.powersetCard (Fin m) r),
        let Δ : MvPolynomial (Fin k) Fq :=
          submatrixMinor (mxMatrix M) T₁ (topBlockT₀ n r hrn.le)
        Δ ≠ 0 →
          (minorsIdeal M r).map (algebraMap (MvPolynomial (Fin k) Fq) (Localization.Away Δ)) =
            ((ksIdeal M hrn.le).map
              (algebraMap (MvPolynomial (KSVar k n r) Fq)
                (Localization.Away (ksIncl Fq k n r Δ)))).comap
              (Localization.awayMap (ksIncl Fq k n r).toRingHom Δ)) ∧
      ((suppIdeal M hrn.le).comap (suppSubIncl Fq k n r hrn.le).toRingHom).map
          (phiIso Fq k n r hrn.le).toRingHom =
        ksIdeal M hrn.le ∧
      ((∀ (T : Set.powersetCard (Fin n) r) {p : MvPolynomial (Fin k) Fq},
        p ∈ minorsIdeal M r →
          MvPolynomial.X (Sum.inr T) ^ (r + 1) * suppGbIncl Fq k n r p ∈ suppGbIdeal M r) ∧
        minorsIdeal M r ⊔ MvPolynomial.frobeniusVanishingIdeal Fq (Fin k) =
          ((suppGbIdeal M r ⊔ MvPolynomial.frobeniusVanishingIdeal Fq (SuppGbVar k n r)).colon
            (Ideal.span (Set.range fun T : Set.powersetCard (Fin n) r ↦
              (MvPolynomial.X (Sum.inr T) : MvPolynomial (SuppGbVar k n r) Fq)))).comap
            (suppGbIncl Fq k n r).toRingHom) :=
  ⟨mainTheorem_part1 M hrn.le, mainTheorem_part2 M hrn.le, mainTheorem_part3 M hrn⟩

end MainTheorem

/-! ### Non-degenerate `0 < r < min m n` joint non-vacuity witnesses -/

section NonVacuity

/-- Non-degenerate MinRank instance over any commutative ring `Fq` with `k = 1`, `m = 2`, `n = 3`,
`r = 1` (`0 < r < min m n`): `M 0 = [[1, 0, 1], [0, 0, 0]]` has rank `1` when `a 0 = 1`. -/
def nonvacuityM (Fq : Type*) [Zero Fq] [One Fq] : Fin 1 → Matrix (Fin 2) (Fin 3) Fq :=
  fun _ ↦ Matrix.of ![![1, 0, 1], ![0, 0, 0]]

private lemma nonvacuity_delta_ne_zero (Fq : Type*) [CommRing Fq] [Nontrivial Fq] :
    submatrixMinor (mxMatrix (nonvacuityM Fq))
        ⟨{0}, Set.powersetCard.mem_iff.mpr (Finset.card_singleton 0)⟩
        (topBlockT₀ 3 1 (Nat.le_succ_of_le (Nat.le_succ 1))) ≠ 0 := by
  let T₁ : Set.powersetCard (Fin 2) 1 :=
    ⟨{0}, Set.powersetCard.mem_iff.mpr (Finset.card_singleton 0)⟩
  have hrow : Set.powersetCard.ofFinEmbEquiv.symm T₁ 0 = 0 := by
    have hmem : Set.powersetCard.ofFinEmbEquiv.symm T₁ 0 ∈ ({0} : Finset (Fin 2)) := by
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
      exact Finset.orderEmbOfFin_mem {0} (Finset.card_singleton 0) 0
    simpa using hmem
  have hdelta_eq :
      submatrixMinor (mxMatrix (nonvacuityM Fq)) T₁
          (topBlockT₀ 3 1 (Nat.le_succ_of_le (Nat.le_succ 1))) =
        (MvPolynomial.X 0 : MvPolynomial (Fin 1) Fq) := by
    rw [submatrixMinor_def, Matrix.det_fin_one, Matrix.submatrix_apply, hrow,
      ofFinEmbEquiv_symm_topBlockT₀]
    have hcol : (⟨3 - 1 + (0 : Fin 1).val, by omega⟩ : Fin 3) = 2 := Fin.ext rfl
    rw [hcol, mxMatrix_apply, Fin.sum_univ_one]
    have hm : nonvacuityM Fq 0 0 2 = 1 := rfl
    rw [hm, map_one, mul_one]
  rw [hdelta_eq]
  exact MvPolynomial.X_ne_zero 0

private lemma nonvacuity_hks :
    Sum.elim (fun _ : Fin 1 ↦ (1 : ZMod 2)) (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then 1 else 0) ∈
      ksVariety (nonvacuityM (ZMod 2)) (Nat.le_succ_of_le (Nat.le_succ 1)) := by
  let a : Fin 1 → ZMod 2 := fun _ ↦ 1
  let b : Fin 1 × Fin 2 → ZMod 2 := fun p ↦ if p.2 = 0 then 1 else 0
  change Sum.elim a b ∈ ksVariety (nonvacuityM (ZMod 2)) (Nat.le_succ_of_le (Nat.le_succ 1))
  rw [mem_ksVariety_iff_mul_eq_zero]
  ext i j
  change (evalMatrix (nonvacuityM (ZMod 2)) a *
    ksKernelBlock (Nat.le_succ_of_le (Nat.le_succ 1)) b) i j = 0
  rw [mul_ksKernelBlock_apply, Fin.sum_univ_one]
  simp only [evalMatrix_apply, Fin.sum_univ_one, a, one_mul]
  have hrhs : (⟨3 - 1 + (0 : Fin 1).val, by omega⟩ : Fin 3) = 2 := Fin.ext rfl
  rw [hrhs]
  fin_cases i <;> fin_cases j <;> simp [b, nonvacuityM, one_add_one_eq_two, CharTwo.two_eq_zero]

/-- Joint non-vacuity check on `nonvacuityM (ZMod 2)` (`k = 1`, `m = 2`, `n = 3`, `r = 1`,
`0 < 1 < min 2 3`): there exist a row `1`-subset `T₁` with nonzero terminal-column `1`-minor
`Δ = |(M_x)_{T₁, T₀}| ≠ 0` and a nonzero vector `a ≠ 0` lifting simultaneously into `V_minors`,
`V_KS`, `V_supp`, and `V_supp^Gb` (with `z_{T₀} = 1`). -/
theorem nonvacuity_joint_witnesses :
    (0 < (1 : ℕ) ∧ (1 : ℕ) < Nat.min 2 3) ∧
      (∃ T₁ : Set.powersetCard (Fin 2) 1,
        submatrixMinor (mxMatrix (nonvacuityM (ZMod 2))) T₁
          (topBlockT₀ 3 1 (Nat.le_succ_of_le (Nat.le_succ 1))) ≠ 0) ∧
      (∃ (a : Fin 1 → ZMod 2) (zKS : KSVar 1 3 1 → ZMod 2),
        a ≠ 0 ∧
          a ∈ minorsVariety (nonvacuityM (ZMod 2)) 1 ∧
          zKS ∈ ksVariety (nonvacuityM (ZMod 2)) (Nat.le_succ_of_le (Nat.le_succ 1)) ∧
          suppOfKS (Nat.le_succ_of_le (Nat.le_succ 1)) zKS ∈
            suppVariety (nonvacuityM (ZMod 2)) (Nat.le_succ_of_le (Nat.le_succ 1)) ∧
          suppLift 1 3 1 (Nat.le_succ_of_le (Nat.le_succ 1)) (ZMod 2)
              (suppOfKS (Nat.le_succ_of_le (Nat.le_succ 1)) zKS) ∈
            suppGbVariety (nonvacuityM (ZMod 2)) 1) := by
  have hdim : 0 < (1 : ℕ) ∧ (1 : ℕ) < Nat.min 2 3 :=
    ⟨Nat.zero_lt_one, Nat.lt_min.mpr ⟨Nat.lt_succ_self 1, Nat.succ_lt_succ (Nat.succ_pos 1)⟩⟩
  have hks := nonvacuity_hks
  have hmin :=
    fst_mem_minorsVariety_of_mem_ksVariety (nonvacuityM (ZMod 2))
      (Nat.le_succ_of_le (Nat.le_succ 1)) hks
  have hsupp :=
    suppOfKS_mem_suppVariety (nonvacuityM (ZMod 2)) (Nat.le_succ_of_le (Nat.le_succ 1)) hks
  have hgb :=
    (suppLift_mem_suppGbVariety (nonvacuityM (ZMod 2))
      (Nat.le_succ_of_le (Nat.le_succ 1)) hsupp).1
  exact ⟨hdim, ⟨_, nonvacuity_delta_ne_zero (ZMod 2)⟩,
    ⟨_, _, fun h ↦ one_ne_zero (congrFun h 0), hmin, hks, hsupp, hgb⟩⟩

end NonVacuity

end Papers.arxiv_2609_07223
