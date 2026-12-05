module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Hrobat, Yuji Nakatsukasa, "Matrix
   Perturbation Theory in the Tangent Space of Isospectral Matrices", arXiv:2602.22084,
   https://arxiv.org/abs/2602.22084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2602_22084.JordanBlockCharpoly

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Newton Polygon and Eigenvalue Splitting for Nilpotent Jordan Blocks

This module formalizes Section 8.2 (the eigenvalue splitting theorem, Newton polygon diagram
`fig:newton`, and remark on the maximal perturbation order `O(ε^(2/n))`) of Francesco Hrobat and
Yuji Nakatsukasa, *Matrix Perturbation Theory in the Tangent Space of Isospectral Matrices*
(`arXiv:2602.22084`):

1. **Newton diagram support and lower hull (`fig:newton`)**:
   - `newtonSupport`, `newtonSupport_def`, `mem_newtonSupport_iff`: the support
     `{(k, m) | coeff_k (coeff_m (jordanBlockCharpolyPoly n E)) ≠ 0}` of the bivariate
     characteristic polynomial `det (t • 1 - (J + ε • E))`.
   - `mem_newtonSupport_monic`: the monic corner `(n, 0)` always belongs to `newtonSupport n E`.
   - `add_le_of_mem_newtonSupport`: every `(k, m) ∈ newtonSupport n E` lies on or below the upper
     boundary `k + m = n` of the Newton diagram.
   - `two_le_snd_of_mem_newtonSupport_of_lt`: when `E = J * B - B * J`, every `(k, m)` in
     `newtonSupport n E` with `k < n` satisfies `2 ≤ m`.
   - `newtonPolygon_lower_hull_ineq`: for `n ≥ 2` and `E = J * B - B * J`, the line through
     `(0, 2)` and `(n, 0)` of slope `-2/n` supports `newtonSupport n E` from below.
   - `mem_newtonSupport_zero_two_iff` and `newtonPolygon_lower_hull_slope_eq`: `(0, 2)` lies in
     the Newton support precisely when the repaired quadratic determinant sum is nonzero, in which
     case `2 / n` is the exact maximal supporting slope from `(n, 0)`.
2. **Eigenvalue splitting bounds (`O(‖ε‖^(2/n))` and two-sided `Θ(‖ε‖^(2/n))`)**:
   - `norm_eigenvalue_jordanBlock_add_smul_le`: universal `O(‖ε‖^(2/n))` upper bound for all
     `‖ε‖ ≤ 1` and `λ ∈ spectrum ℂ (J + ε • E)` under any commutator perturbation
     `E = J * B - B * J`.
   - `repaired_jordanBlock_eigenvalue_splitting`: two-sided `Θ(‖ε‖^(2/n))` splitting bound and
     spectral nonemptiness for `0 < ‖ε‖ < δ` when the repaired `ε^2` determinant sum is nonzero.
   - `jordanBlock_splitting_witness_fin_two`: concrete `2 × 2` non-vacuity witness with
     `E = diag(1, -1)` attaining exact splitting `±ε`.

## Main declarations

- `newtonSupport`, `newtonSupport_def`, `mem_newtonSupport_iff`
- `mem_newtonSupport_monic`
- `add_le_of_mem_newtonSupport`
- `two_le_snd_of_mem_newtonSupport_of_lt`
- `newtonPolygon_lower_hull_ineq`
- `mem_newtonSupport_zero_two_iff`
- `newtonPolygon_lower_hull_slope_eq`
- `norm_eigenvalue_jordanBlock_add_smul_le`
- `repaired_jordanBlock_eigenvalue_splitting`
- `jordanBlock_splitting_witness_fin_two`

## Source correspondence

- Section 8 (`sec:jordan`, `main.tex`, lines 1234–1301):
  - Newton diagram `fig:newton` (lines 1260–1299) and maximal-slope remark (line 1301):
    `newtonSupport`, `mem_newtonSupport_monic`, `add_le_of_mem_newtonSupport`,
    `two_le_snd_of_mem_newtonSupport_of_lt`, `newtonPolygon_lower_hull_ineq`,
    `mem_newtonSupport_zero_two_iff`, `newtonPolygon_lower_hull_slope_eq`.
  - Eigenvalue splitting theorem and maximal `O(ε^(2/n))` order (lines 1234–1261, 1301):
    `norm_eigenvalue_jordanBlock_add_smul_le`, `repaired_jordanBlock_eigenvalue_splitting`,
    `jordanBlock_splitting_witness_fin_two`.

## Formalization Notes

- **Jordan block `ε^2` determinant sign (`eq:condjordan`, `arXiv:2602.22084`, `main.tex`, lines
  1239 and 1259)**: As established in `JordanBlockCharpoly.lean`
  (`det_jordanBlock_add_smul_quad_coeff`) and witnessed in `SVDJordanErrataWitnesses.lean`
  (`jordanBlock_quad_coeff_counterexample`, `jordanBlock_alternating_sign_3x3_counterexample`),
  every contributing permutation has sign `(-1) ^ n` independent of `r`, rather than the printed
  `(-1) ^ r`. Consequently the sharp nonvanishing condition in `mem_newtonSupport_zero_two_iff`,
  `newtonPolygon_lower_hull_slope_eq`, and `repaired_jordanBlock_eigenvalue_splitting` is the
  unweighted sum
  `∑ r : Fin (n - 1), E ⟨n - 1, _⟩ ⟨r.1 + 1, _⟩ * E ⟨r.1, _⟩ ⟨0, _⟩ ≠ 0`.

## Axioms

All results in this module are proved under standard Lean axioms.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2602_22084

/-! ### Newton Polygon Support and Lower Hull -/

section NewtonPolygon

/-- The Newton diagram support of the bivariate characteristic polynomial
`det (t • 1 - (J + ε • E))` for the nilpotent Jordan block `J = Matrix.jordanBlock (0 : ℂ) n`:
a lattice point `(k, m) : ℕ × ℕ` belongs to `newtonSupport n E` iff the coefficient of `t^k ε^m`
is nonzero. -/
@[expose] def newtonSupport (n : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) : Set (ℕ × ℕ) :=
  {p | ((jordanBlockCharpolyPoly n E).coeff p.2).coeff p.1 ≠ 0}

/-- Definitional unfolding of `newtonSupport`. -/
theorem newtonSupport_def (n : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) :
    newtonSupport n E =
      {p | ((jordanBlockCharpolyPoly n E).coeff p.2).coeff p.1 ≠ 0} := rfl

/-- Membership characterization for `newtonSupport`. -/
@[simp]
theorem mem_newtonSupport_iff (n : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) (p : ℕ × ℕ) :
    p ∈ newtonSupport n E ↔ ((jordanBlockCharpolyPoly n E).coeff p.2).coeff p.1 ≠ 0 := Iff.rfl

private lemma jordanBlockCharpolyPoly_coeff_zero (n : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) :
    (jordanBlockCharpolyPoly n E).coeff 0 = (Polynomial.X : Polynomial ℂ) ^ n := by
  have hev := jordanBlockCharpolyPoly_eval n E 0
  rw [map_zero, zero_smul, add_zero] at hev
  rw [Polynomial.coeff_zero_eq_eval_zero, hev, Matrix.charpoly, Matrix.charmatrix]
  set A : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
    Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix (Matrix.jordanBlock (0 : ℂ) n)
  have htri : A.BlockTriangular id := by
    intro i j hij
    have hne1 : i ≠ j := Fin.ne_of_gt hij
    have hne2 : i.1 + 1 ≠ j.1 := by dsimp [id] at hij; omega
    simp [A, Matrix.jordanBlock_apply, hne1, hne2]
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [A]

/-- The monic leading corner `(n, 0)` always belongs to the Newton support of
`det (t • 1 - (J + ε • E))`. -/
theorem mem_newtonSupport_monic (n : ℕ) (E : Matrix (Fin n) (Fin n) ℂ) :
    (n, 0) ∈ newtonSupport n E := by
  rw [mem_newtonSupport_iff, jordanBlockCharpolyPoly_coeff_zero]
  simp

private def totalDegLe (d : ℕ) (P : Polynomial (Polynomial ℂ)) : Prop :=
  ∀ k m : ℕ, d < k + m → (P.coeff m).coeff k = 0

private lemma totalDegLe_zero (d : ℕ) : totalDegLe d 0 := by
  intro k m _
  simp

private lemma totalDegLe_one : totalDegLe 0 1 := by
  intro k m hkm
  by_cases hm : m = 0
  · subst hm
    have hk : k ≠ 0 := by omega
    simp [Polynomial.coeff_one, hk]
  · simp [Polynomial.coeff_one, hm]

private lemma totalDegLe_add {d : ℕ} {P Q : Polynomial (Polynomial ℂ)}
    (hP : totalDegLe d P) (hQ : totalDegLe d Q) :
    totalDegLe d (P + Q) := by
  intro k m hkm
  rw [Polynomial.coeff_add, Polynomial.coeff_add, hP k m hkm, hQ k m hkm, add_zero]

private lemma totalDegLe_sub {d : ℕ} {P Q : Polynomial (Polynomial ℂ)}
    (hP : totalDegLe d P) (hQ : totalDegLe d Q) :
    totalDegLe d (P - Q) := by
  intro k m hkm
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub, hP k m hkm, hQ k m hkm, sub_zero]

private lemma totalDegLe_zsmul {d : ℕ} (a : ℤˣ) {P : Polynomial (Polynomial ℂ)}
    (hP : totalDegLe d P) :
    totalDegLe d (a • P) := by
  intro k m hkm
  rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply, hP k m hkm, smul_zero]

private lemma totalDegLe_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → Polynomial (Polynomial ℂ)) (hf : ∀ i ∈ s, totalDegLe d (f i)) :
    totalDegLe d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using totalDegLe_zero d
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact totalDegLe_add (hf j (Finset.mem_insert_self j s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma totalDegLe_mul {d₁ d₂ : ℕ} {P Q : Polynomial (Polynomial ℂ)}
    (hP : totalDegLe d₁ P) (hQ : totalDegLe d₂ Q) :
    totalDegLe (d₁ + d₂) (P * Q) := by
  intro k m hkm
  rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun cd hcd ↦ ?_
  have hab_eq : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
  have hcd_eq : cd.1 + cd.2 = k := Finset.mem_antidiagonal.mp hcd
  by_cases h1 : d₁ < cd.1 + ab.1
  · rw [hP cd.1 ab.1 h1, zero_mul]
  · have h2 : d₂ < cd.2 + ab.2 := by omega
    rw [hQ cd.2 ab.2 h2, mul_zero]

private lemma totalDegLe_prod_one {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (Polynomial ℂ)) (hf : ∀ i ∈ s, totalDegLe 1 (f i)) :
    totalDegLe s.card (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using totalDegLe_one
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, add_comm]
    exact totalDegLe_mul (hf j (Finset.mem_insert_self j s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma totalDegLe_one_C_X :
    totalDegLe 1 (Polynomial.C (Polynomial.X : Polynomial ℂ)) := by
  intro k m hkm
  by_cases hm : m = 0
  · subst hm
    have hk : 1 ≠ k := by omega
    simp [Polynomial.coeff_X, hk]
  · simp [Polynomial.coeff_C, hm]

private lemma totalDegLe_one_C_C (c : ℂ) :
    totalDegLe 1 (Polynomial.C (Polynomial.C c)) := by
  intro k m hkm
  by_cases hm : m = 0
  · subst hm
    have hk : k ≠ 0 := by omega
    simp [Polynomial.coeff_C, hk]
  · simp [Polynomial.coeff_C, hm]

private lemma totalDegLe_one_X_mul_C_C (c : ℂ) :
    totalDegLe 1 ((Polynomial.X : Polynomial (Polynomial ℂ)) * Polynomial.C (Polynomial.C c)) := by
  intro k m hkm
  rcases m with _ | m
  · simp
  · rw [Polynomial.coeff_X_mul]
    by_cases hm : m = 0
    · subst hm
      have hk : k ≠ 0 := by omega
      simp [Polynomial.coeff_C, hk]
    · simp [Polynomial.coeff_C, hm]

/-- Every lattice point `(k, m)` in the Newton support of `det (t • 1 - (J + ε • E))` lies on or
below the upper boundary `k + m = n`. -/
theorem add_le_of_mem_newtonSupport {n : ℕ} {E : Matrix (Fin n) (Fin n) ℂ}
    {p : ℕ × ℕ} (hp : p ∈ newtonSupport n E) :
    p.1 + p.2 ≤ n := by
  have hdeg : totalDegLe n (jordanBlockCharpolyPoly n E) := by
    let M : Matrix (Fin n) (Fin n) (Polynomial (Polynomial ℂ)) :=
      Matrix.scalar (Fin n) (Polynomial.C Polynomial.X) -
        ((Matrix.jordanBlock (0 : ℂ) n).map (Polynomial.C ∘ Polynomial.C) +
          (Polynomial.X : Polynomial (Polynomial ℂ)) • E.map (Polynomial.C ∘ Polynomial.C))
    change totalDegLe n M.det
    rw [Matrix.det_apply]
    refine totalDegLe_sum Finset.univ _ fun σ _ ↦ totalDegLe_zsmul (Equiv.Perm.sign σ) ?_
    have hprod : totalDegLe (Finset.univ : Finset (Fin n)).card (∏ i : Fin n, M (σ i) i) := by
      refine totalDegLe_prod_one Finset.univ _ fun i _ ↦ ?_
      simp only [M, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        Function.comp_apply, Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul]
      refine totalDegLe_sub ?_
        (totalDegLe_add (totalDegLe_one_C_C _) (totalDegLe_one_X_mul_C_C _))
      by_cases h : σ i = i
      · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
        exact totalDegLe_one_C_X
      · rw [ite_eq_right_iff.mpr (fun he ↦ (h he).elim)]
        exact totalDegLe_zero 1
    simpa only [Finset.card_fin] using hprod
  by_contra hgt
  push Not at hgt
  exact hp (hdeg p.1 p.2 hgt)

/-- When `E = J * B - B * J` lies in the commutator range of the nilpotent Jordan block
`J = Matrix.jordanBlock (0 : ℂ) n`, every point `(k, m)` in `newtonSupport n E` with `k < n`
satisfies `2 ≤ m`. -/
theorem two_le_snd_of_mem_newtonSupport_of_lt {n : ℕ} {E : Matrix (Fin n) (Fin n) ℂ}
    (hE : ∃ B : Matrix (Fin n) (Fin n) ℂ,
      E = Matrix.jordanBlock 0 n * B - B * Matrix.jordanBlock 0 n)
    {p : ℕ × ℕ} (hp : p ∈ newtonSupport n E) (hk : p.1 < n) :
    2 ≤ p.2 := by
  obtain ⟨hc1, hc0⟩ := charpoly_jordanBlock_add_smul_linear_coeff_eq_zero n hE
  rw [mem_newtonSupport_iff] at hp
  by_contra hlt
  push Not at hlt
  have hm01 : p.2 = 0 ∨ p.2 = 1 := by omega
  rcases hm01 with hm0 | hm1
  · rw [hm0, hc0, Polynomial.coeff_X_pow] at hp
    exact hp (ite_eq_right_iff.mpr (fun heq ↦ (Nat.ne_of_lt hk heq).elim))
  · rw [hm1, hc1, Polynomial.coeff_zero] at hp
    exact hp rfl

/-- Lower-hull supporting inequality for the Newton diagram of `det (t • 1 - (J + ε • E))`:
for `n ≥ 2` and `E = J * B - B * J`, every `(k, m) ∈ newtonSupport n E` lies on or above the
segment of slope `-2 / n` joining `(0, 2)` and `(n, 0)`. -/
theorem newtonPolygon_lower_hull_ineq {n : ℕ} (hn : 2 ≤ n) {E : Matrix (Fin n) (Fin n) ℂ}
    (hE : ∃ B : Matrix (Fin n) (Fin n) ℂ,
      E = Matrix.jordanBlock 0 n * B - B * Matrix.jordanBlock 0 n)
    {p : ℕ × ℕ} (hp : p ∈ newtonSupport n E) :
    ((2 : ℝ) / n) * ((n : ℝ) - p.1) ≤ p.2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  rcases lt_or_ge p.1 n with hk | hk
  · have hm : (2 : ℝ) ≤ p.2 := by
      exact_mod_cast two_le_snd_of_mem_newtonSupport_of_lt hE hp hk
    have h1 : ((2 : ℝ) / n) * ((n : ℝ) - p.1) ≤ ((2 : ℝ) / n) * n := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [show (0 : ℝ) ≤ p.1 from Nat.cast_nonneg _]
    have h2 : ((2 : ℝ) / n) * n = 2 := div_mul_cancel₀ 2 hn_pos.ne'
    linarith
  · have hsub : (n : ℝ) - p.1 ≤ 0 := by
      have hk' : (n : ℝ) ≤ p.1 := by exact_mod_cast hk
      linarith
    have hmul : ((2 : ℝ) / n) * ((n : ℝ) - p.1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hsub
    linarith [show (0 : ℝ) ≤ p.2 from Nat.cast_nonneg _]

private lemma charpoly_coeff_eq_sum_eps {n k : ℕ} (E : Matrix (Fin n) (Fin n) ℂ) (ε : ℂ) :
    let P := jordanBlockCharpolyPoly n E
    (Matrix.jordanBlock (0 : ℂ) n + ε • E).charpoly.coeff k =
      ∑ m ∈ Finset.range (P.natDegree + 1), (P.coeff m).coeff k * ε ^ m := by
  intro P
  rw [← jordanBlockCharpolyPoly_eval n E ε]
  change (P.eval (Polynomial.C ε)).coeff k = _
  conv_lhs => rw [Polynomial.as_sum_range P]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, Polynomial.finsetSum_coeff,
    ← Polynomial.C_pow, Polynomial.coeff_mul_C]

private lemma jordanBlockCharpolyPoly_coeff_two_coeff_zero {n : ℕ} (hn : 2 ≤ n)
    {E : Matrix (Fin n) (Fin n) ℂ}
    (hE : ∃ B : Matrix (Fin n) (Fin n) ℂ,
      E = Matrix.jordanBlock 0 n * B - B * Matrix.jordanBlock 0 n) :
    ((jordanBlockCharpolyPoly n E).coeff 2).coeff 0 =
      ∑ r : Fin (n - 1),
        E ⟨n - 1, by omega⟩ ⟨r.1 + 1, by omega⟩ * E ⟨r.1, by omega⟩ ⟨0, by omega⟩ := by
  set P := jordanBlockCharpolyPoly n E
  let Q₀ : Polynomial ℂ :=
    ∑ m ∈ Finset.range (P.natDegree + 1), Polynomial.C ((P.coeff m).coeff 0) * Polynomial.X ^ m
  have hQ₀_eq : Q₀ = (-1 : ℂ) ^ n • jordanBlockDetPoly n E := by
    refine Polynomial.funext fun ε ↦ ?_
    have h1 : Q₀.eval ε = (Matrix.jordanBlock (0 : ℂ) n + ε • E).charpoly.coeff 0 := by
      rw [charpoly_coeff_eq_sum_eps E ε]
      simp [Q₀, Polynomial.eval_finsetSum]
      rfl
    have h2 : (Matrix.jordanBlock (0 : ℂ) n + ε • E).charpoly.coeff 0 =
        (-1 : ℂ) ^ n * (jordanBlockDetPoly n E).eval ε := by
      rw [Polynomial.coeff_zero_eq_eval_zero, jordanBlockDetPoly_eval,
        Matrix.charpoly, Matrix.charmatrix, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      have hmat : (Polynomial.evalRingHom (0 : ℂ)).mapMatrix
          (Matrix.scalar (Fin n) Polynomial.X -
            Polynomial.C.mapMatrix (Matrix.jordanBlock (0 : ℂ) n + ε • E)) =
          (-1 : ℂ) • (Matrix.jordanBlock (0 : ℂ) n + ε • E) := by
        refine Matrix.ext fun i j ↦ ?_
        by_cases hij : i = j
        · simp [hij]
        · by_cases h2 : i.1 + 1 = j.1 <;> simp [hij, h2]
      rw [hmat, Matrix.det_smul, Fintype.card_fin]
    rw [h1, h2, Polynomial.eval_smul, smul_eq_mul]
  have hc2 := congrArg (fun p : Polynomial ℂ ↦ p.coeff 2) hQ₀_eq
  have hQ₀_c2 : Q₀.coeff 2 = (P.coeff 2).coeff 0 := by
    simp only [Q₀, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases h2 : 2 ∈ Finset.range (P.natDegree + 1)
    · rw [Finset.sum_eq_single 2
        (fun m _ hm ↦ ite_eq_right_iff.mpr (fun heq ↦ (hm heq.symm).elim))
        (fun h ↦ (h h2).elim),
        ite_eq_left_iff.mpr (fun hn' ↦ (hn' rfl).elim)]
    · have hP2 : P.coeff 2 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range, not_lt] at h2; omega)
      rw [Finset.sum_eq_zero
        (fun m hm ↦ ite_eq_right_iff.mpr (fun heq : 2 = m ↦ (h2 (heq.symm ▸ hm)).elim)),
        hP2, Polynomial.coeff_zero]
  rw [hQ₀_c2, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    det_jordanBlock_add_smul_quad_coeff hn hE] at hc2
  rw [hc2, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The vertex `(0, 2)` belongs to the Newton support of `det (t • 1 - (J + ε • E))` if and only
if the quadratic determinant sum
`∑ r : Fin (n - 1), E ⟨n - 1, _⟩ ⟨r.1 + 1, _⟩ * E ⟨r.1, _⟩ ⟨0, _⟩` is nonzero. -/
theorem mem_newtonSupport_zero_two_iff {n : ℕ} (hn : 2 ≤ n) {E : Matrix (Fin n) (Fin n) ℂ}
    (hE : ∃ B : Matrix (Fin n) (Fin n) ℂ,
      E = Matrix.jordanBlock 0 n * B - B * Matrix.jordanBlock 0 n) :
    (0, 2) ∈ newtonSupport n E ↔
      (∑ r : Fin (n - 1),
        E ⟨n - 1, by omega⟩ ⟨r.1 + 1, by omega⟩ * E ⟨r.1, by omega⟩ ⟨0, by omega⟩) ≠ 0 := by
  rw [mem_newtonSupport_iff, jordanBlockCharpolyPoly_coeff_two_coeff_zero hn hE]

/-- When the quadratic determinant sum is nonzero, `2 / n` is the exact maximal slope `s : ℝ`
supporting `newtonSupport n E` from the monic vertex `(n, 0)`. -/
theorem newtonPolygon_lower_hull_slope_eq {n : ℕ} (hn : 2 ≤ n) {E : Matrix (Fin n) (Fin n) ℂ}
    (hE : ∃ B : Matrix (Fin n) (Fin n) ℂ,
      E = Matrix.jordanBlock 0 n * B - B * Matrix.jordanBlock 0 n)
    (hcond : (∑ r : Fin (n - 1),
      E ⟨n - 1, by omega⟩ ⟨r.1 + 1, by omega⟩ * E ⟨r.1, by omega⟩ ⟨0, by omega⟩) ≠ 0) :
    (∀ p ∈ newtonSupport n E, ((2 : ℝ) / n) * ((n : ℝ) - p.1) ≤ p.2) ∧
      ∀ s : ℝ, (∀ p ∈ newtonSupport n E, s * ((n : ℝ) - p.1) ≤ p.2) →
        s ≤ (2 : ℝ) / n := by
  refine ⟨fun p hp ↦ newtonPolygon_lower_hull_ineq hn hE hp, fun s hs ↦ ?_⟩
  have h02 : (0, 2) ∈ newtonSupport n E := (mem_newtonSupport_zero_two_iff hn hE).mpr hcond
  have hle := hs (0, 2) h02
  simp only [Nat.cast_zero, sub_zero, Nat.cast_ofNat] at hle
  have hn_pos : (0 : ℝ) < n := by positivity
  exact (le_div_iff₀ hn_pos).mpr hle

end NewtonPolygon

/-! ### Eigenvalue Splitting Bounds -/

section EigenvalueSplitting

private lemma mem_spectrum_iff_isRoot_charpoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    lam ∈ spectrum ℂ M ↔ M.charpoly.IsRoot lam := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, Polynomial.IsRoot.def, Matrix.charpoly, Matrix.charmatrix,
    ← Polynomial.coe_evalRingHom, RingHom.map_det]
  have hmat : (Polynomial.evalRingHom lam).mapMatrix
      (Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix M) =
      lam • (1 : Matrix (Fin n) (Fin n) ℂ) - M := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [hij]
  rw [hmat]

private lemma spectrum_nonempty_of_one_le {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℂ) :
    (spectrum ℂ M).Nonempty := by
  have hdeg : 0 < M.charpoly.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega
  have hdeg_ne : M.charpoly.degree ≠ 0 := by
    intro h0
    have hnat : M.charpoly.natDegree = 0 := by rw [Polynomial.natDegree, h0]; rfl
    omega
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root M.charpoly hdeg_ne
  exact ⟨lam, (mem_spectrum_iff_isRoot_charpoly M lam).mpr hlam⟩

private lemma charpoly_coeff_norm_le {n : ℕ} {E : Matrix (Fin n) (Fin n) ℂ}
    (hE : ∃ B : Matrix (Fin n) (Fin n) ℂ,
      E = Matrix.jordanBlock 0 n * B - B * Matrix.jordanBlock 0 n)
    {ε : ℂ} (hε : ‖ε‖ ≤ 1) {k : ℕ} (hk : k < n) :
    let P := jordanBlockCharpolyPoly n E
    ‖(Matrix.jordanBlock (0 : ℂ) n + ε • E).charpoly.coeff k‖ ≤
      (∑ m ∈ Finset.Ico 2 (P.natDegree + 1), ‖(P.coeff m).coeff k‖) * ‖ε‖ ^ 2 := by
  intro P
  obtain ⟨hc1, hc0⟩ := charpoly_jordanBlock_add_smul_linear_coeff_eq_zero n hE
  rw [charpoly_coeff_eq_sum_eps E ε]
  have hsplit : (∑ m ∈ Finset.range (P.natDegree + 1), (P.coeff m).coeff k * ε ^ m) =
      ∑ m ∈ Finset.Ico 2 (P.natDegree + 1), (P.coeff m).coeff k * ε ^ m := by
    rcases lt_or_ge (P.natDegree + 1) 2 with hlt | hge
    · have hIco : Finset.Ico 2 (P.natDegree + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hIco, Finset.sum_empty]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm' : m < 2 := (Finset.mem_range.mp hm).trans_le (by omega)
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl
      · rw [hc0, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (fun heq ↦ (Nat.ne_of_lt hk heq).elim), zero_mul]
      · rw [hc1, Polynomial.coeff_zero, zero_mul]
    · rw [← Finset.sum_range_add_sum_Ico _ hge]
      have h01 : (∑ m ∈ Finset.range 2, (P.coeff m).coeff k * ε ^ m) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (fun heq ↦ (Nat.ne_of_lt hk heq).elim), Polynomial.coeff_zero]
        simp
      rw [h01, zero_add]
  rw [hsplit]
  calc ‖∑ m ∈ Finset.Ico 2 (P.natDegree + 1), (P.coeff m).coeff k * ε ^ m‖
      ≤ ∑ m ∈ Finset.Ico 2 (P.natDegree + 1), ‖(P.coeff m).coeff k * ε ^ m‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Ico 2 (P.natDegree + 1), ‖(P.coeff m).coeff k‖ * ‖ε‖ ^ 2 := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
        rw [norm_mul, norm_pow]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖ε‖ ^ m = ‖ε‖ ^ 2 * ‖ε‖ ^ (m - 2) := by
              rw [← pow_add, show 2 + (m - 2) = m from by omega]
          _ ≤ ‖ε‖ ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg ε) hε) (sq_nonneg _)
          _ = ‖ε‖ ^ 2 := mul_one _
    _ = (∑ m ∈ Finset.Ico 2 (P.natDegree + 1), ‖(P.coeff m).coeff k‖) * ‖ε‖ ^ 2 := by
        rw [← Finset.sum_mul]

/-- Universal `O(‖ε‖ ^ (2 / n))` upper bound on the eigenvalues of `J + ε • E` for a nilpotent
Jordan block `J = Matrix.jordanBlock (0 : ℂ) n` (`n ≥ 2`) under any commutator perturbation
`E = J * B - B * J`, valid for all `‖ε‖ ≤ 1`. -/
theorem norm_eigenvalue_jordanBlock_add_smul_le {n : ℕ} (hn : 2 ≤ n)
    {E : Matrix (Fin n) (Fin n) ℂ}
    (hE : ∃ B : Matrix (Fin n) (Fin n) ℂ,
      E = Matrix.jordanBlock 0 n * B - B * Matrix.jordanBlock 0 n) :
    ∃ C > 0, ∀ ε : ℂ, ‖ε‖ ≤ 1 →
      ∀ lam ∈ spectrum ℂ (Matrix.jordanBlock 0 n + ε • E),
        ‖lam‖ ≤ C * ‖ε‖ ^ ((2 : ℝ) / n) := by
  set P := jordanBlockCharpolyPoly n E
  let M : ℕ → ℝ := fun k ↦
    ∑ m ∈ Finset.Ico 2 (P.natDegree + 1), ‖(P.coeff m).coeff k‖
  have hM_nn : ∀ k, 0 ≤ M k := fun k ↦ Finset.sum_nonneg fun m _ ↦ norm_nonneg _
  let C : ℝ := 1 + ∑ k ∈ Finset.range n, M k
  have hC_pos : 0 < C := by
    have hs : 0 ≤ ∑ k ∈ Finset.range n, M k := Finset.sum_nonneg fun k _ ↦ hM_nn k
    linarith
  refine ⟨C, hC_pos, fun ε hε lam hlam ↦ ?_⟩
  have hroot : (Matrix.jordanBlock (0 : ℂ) n + ε • E).charpoly.IsRoot lam :=
    (mem_spectrum_iff_isRoot_charpoly _ lam).mp hlam
  set cp := (Matrix.jordanBlock (0 : ℂ) n + ε • E).charpoly
  have hdeg : cp.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmonic : cp.coeff n = 1 := by
    rw [← hdeg]; exact Matrix.charpoly_monic _
  have hpow_eq : lam ^ n = - ∑ k ∈ Finset.range n, cp.coeff k * lam ^ k := by
    have has := Polynomial.as_sum_range' cp (n + 1) (by omega)
    have hev := congrArg (Polynomial.eval lam) has
    rw [Polynomial.IsRoot.def.mp hroot, Polynomial.eval_finsetSum, Finset.sum_range_succ] at hev
    simp only [Polynomial.eval_monomial, hmonic, one_mul] at hev
    linear_combination -hev
  have hlam_pow_le : ‖lam‖ ^ n ≤ ‖ε‖ ^ 2 * ∑ k ∈ Finset.range n, M k * ‖lam‖ ^ k := by
    rw [← norm_pow, hpow_eq, norm_neg]
    calc ‖∑ k ∈ Finset.range n, cp.coeff k * lam ^ k‖
        ≤ ∑ k ∈ Finset.range n, ‖cp.coeff k * lam ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, (M k * ‖ε‖ ^ 2) * ‖lam‖ ^ k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right
            (charpoly_coeff_norm_le hE hε (Finset.mem_range.mp hk))
            (pow_nonneg (norm_nonneg _) _)
      _ = ‖ε‖ ^ 2 * ∑ k ∈ Finset.range n, M k * ‖lam‖ ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rcases eq_or_ne ε 0 with rfl | hε_ne
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul] at hlam_pow_le
    have hlam0 : ‖lam‖ = 0 :=
      (pow_eq_zero_iff (by omega)).mp
        (le_antisymm hlam_pow_le (pow_nonneg (norm_nonneg _) _))
    rw [hlam0, norm_zero, Real.zero_rpow (by positivity), mul_zero]
  · have hε_pos : 0 < ‖ε‖ := norm_pos_iff.mpr hε_ne
    set r : ℝ := ‖ε‖ ^ ((2 : ℝ) / n)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hε_pos _
    have hr_le_one : r ≤ 1 := Real.rpow_le_one hε_pos.le hε (by positivity)
    have hr_pow : r ^ n = ‖ε‖ ^ 2 := by
      rw [← Real.rpow_natCast r n, ← Real.rpow_mul hε_pos.le,
        div_mul_cancel₀ 2 (by positivity), Real.rpow_two]
    set u : ℝ := ‖lam‖ / r
    have hu_nn : 0 ≤ u := div_nonneg (norm_nonneg _) hr_pos.le
    have hlam_eq : ‖lam‖ = r * u := (mul_div_cancel₀ ‖lam‖ hr_pos.ne').symm
    have hu_pow_le : u ^ n ≤ ∑ k ∈ Finset.range n, M k * u ^ k := by
      have h1 : r ^ n * u ^ n ≤ r ^ n * ∑ k ∈ Finset.range n, M k * r ^ k * u ^ k := by
        calc r ^ n * u ^ n = ‖lam‖ ^ n := by rw [← mul_pow, ← hlam_eq]
          _ ≤ ‖ε‖ ^ 2 * ∑ k ∈ Finset.range n, M k * ‖lam‖ ^ k := hlam_pow_le
          _ = r ^ n * ∑ k ∈ Finset.range n, M k * r ^ k * u ^ k := by
              rw [hr_pow]
              congr 1
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hlam_eq, mul_pow]; ring
      have h2 : u ^ n ≤ ∑ k ∈ Finset.range n, M k * r ^ k * u ^ k :=
        le_of_mul_le_mul_left h1 (pow_pos hr_pos n)
      refine h2.trans (Finset.sum_le_sum fun k _ ↦ ?_)
      have hrk : r ^ k ≤ 1 := pow_le_one₀ hr_pos.le hr_le_one
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (hM_nn k) hrk) (pow_nonneg hu_nn _)
    have hu_le_C : u ≤ C := by
      by_cases hu1 : u ≤ 1
      · linarith [show 0 ≤ ∑ k ∈ Finset.range n, M k from Finset.sum_nonneg fun k _ ↦ hM_nn k]
      · have hu_gt : 1 < u := lt_of_not_ge hu1
        have hsum_le : (∑ k ∈ Finset.range n, M k * u ^ k) ≤ C * u ^ (n - 1) := by
          calc (∑ k ∈ Finset.range n, M k * u ^ k)
              ≤ ∑ k ∈ Finset.range n, M k * u ^ (n - 1) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hk' : k ≤ n - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hk)
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ hu_gt.le hk') (hM_nn k)
            _ = (∑ k ∈ Finset.range n, M k) * u ^ (n - 1) := by rw [← Finset.sum_mul]
            _ ≤ C * u ^ (n - 1) := by
                refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hu_nn _)
                dsimp only [C]; linarith
        have hu_pow_eq : u ^ n = u * u ^ (n - 1) := by
          rw [← pow_succ', show (n - 1) + 1 = n from by omega]
        rw [hu_pow_eq] at hu_pow_le
        exact le_of_mul_le_mul_right (hu_pow_le.trans hsum_le) (pow_pos (by linarith) _)
    rw [hlam_eq]
    exact (mul_le_mul_of_nonneg_left hu_le_C hr_pos.le).trans_eq (mul_comm r C)

/-- Two-sided `Θ(‖ε‖ ^ (2 / n))` eigenvalue splitting theorem for a nilpotent Jordan block
`J = Matrix.jordanBlock (0 : ℂ) n` (`n ≥ 2`) under a commutator perturbation `E = J * B - B * J`:
when the unweighted quadratic determinant sum
`∑ r : Fin (n - 1), E ⟨n - 1, _⟩ ⟨r.1 + 1, _⟩ * E ⟨r.1, _⟩ ⟨0, _⟩` is nonzero, there exist
`0 < c₁ ≤ C` and `δ > 0` such that for every `0 < ‖ε‖ < δ`, the spectrum of `J + ε • E` is
nonempty and every eigenvalue `λ` satisfies
`c₁ * ‖ε‖ ^ ((2 : ℝ) / n) ≤ ‖λ‖ ≤ C * ‖ε‖ ^ ((2 : ℝ) / n)`. -/
theorem repaired_jordanBlock_eigenvalue_splitting {n : ℕ} (hn : 2 ≤ n)
    {E : Matrix (Fin n) (Fin n) ℂ}
    (hE : ∃ B : Matrix (Fin n) (Fin n) ℂ,
      E = Matrix.jordanBlock 0 n * B - B * Matrix.jordanBlock 0 n)
    (hcond : (∑ r : Fin (n - 1),
      E ⟨n - 1, by omega⟩ ⟨r.1 + 1, by omega⟩ * E ⟨r.1, by omega⟩ ⟨0, by omega⟩) ≠ 0) :
    ∃ (c₁ C δ : ℝ), 0 < c₁ ∧ c₁ ≤ C ∧ 0 < δ ∧
      ∀ ε : ℂ, 0 < ‖ε‖ → ‖ε‖ < δ →
        (spectrum ℂ (Matrix.jordanBlock 0 n + ε • E)).Nonempty ∧
          ∀ lam ∈ spectrum ℂ (Matrix.jordanBlock 0 n + ε • E),
            c₁ * ‖ε‖ ^ ((2 : ℝ) / n) ≤ ‖lam‖ ∧ ‖lam‖ ≤ C * ‖ε‖ ^ ((2 : ℝ) / n) := by
  obtain ⟨C, hC_pos, hupper⟩ := norm_eigenvalue_jordanBlock_add_smul_le hn hE
  obtain ⟨hc1, hc0⟩ := charpoly_jordanBlock_add_smul_linear_coeff_eq_zero n hE
  set P := jordanBlockCharpolyPoly n E
  let M : ℕ → ℝ := fun k ↦
    ∑ m ∈ Finset.Ico 2 (P.natDegree + 1), ‖(P.coeff m).coeff k‖
  have hM_nn : ∀ k, 0 ≤ M k := fun k ↦ Finset.sum_nonneg fun m _ ↦ norm_nonneg _
  let β : ℂ := ∑ r : Fin (n - 1),
    E ⟨n - 1, by omega⟩ ⟨r.1 + 1, by omega⟩ * E ⟨r.1, by omega⟩ ⟨0, by omega⟩
  have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hcond
  have hP2_coeff0 : (P.coeff 2).coeff 0 = β :=
    jordanBlockCharpolyPoly_coeff_two_coeff_zero hn hE
  let K₀ : ℝ := ∑ m ∈ Finset.Ico 3 (P.natDegree + 1), ‖(P.coeff m).coeff 0‖
  have hK₀_nn : 0 ≤ K₀ := Finset.sum_nonneg fun m _ ↦ norm_nonneg _
  have hconst_lower : ∀ ε : ℂ, ‖ε‖ ≤ min 1 (‖β‖ / (2 * (K₀ + 1))) →
      (‖β‖ / 2) * ‖ε‖ ^ 2 ≤
        ‖(Matrix.jordanBlock (0 : ℂ) n + ε • E).charpoly.coeff 0‖ := by
    intro ε hε
    have hε1 : ‖ε‖ ≤ 1 := hε.trans (min_le_left _ _)
    have hεK : ‖ε‖ ≤ ‖β‖ / (2 * (K₀ + 1)) := hε.trans (min_le_right _ _)
    rw [charpoly_coeff_eq_sum_eps E ε]
    rcases lt_or_ge (P.natDegree + 1) 3 with hlt | hge
    · have hP2 : P.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hβ0 : β = 0 := by rw [← hP2_coeff0, hP2, Polynomial.coeff_zero]
      exact False.elim (hcond hβ0)
    · have h012 : (∑ m ∈ Finset.range 3, (P.coeff m).coeff 0 * ε ^ m) = β * ε ^ 2 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1,
          Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (fun heq ↦ ((by omega : 0 ≠ n) heq).elim),
          Polynomial.coeff_zero, hP2_coeff0]
        ring
      rw [← Finset.sum_range_add_sum_Ico _ hge, h012]
      set R₀ := ∑ m ∈ Finset.Ico 3 (P.natDegree + 1), (P.coeff m).coeff 0 * ε ^ (m - 3)
      have hrem_eq : (∑ m ∈ Finset.Ico 3 (P.natDegree + 1), (P.coeff m).coeff 0 * ε ^ m) =
          ε ^ 2 * (ε * R₀) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm3 : 3 ≤ m := (Finset.mem_Ico.mp hm).1
        calc (P.coeff m).coeff 0 * ε ^ m
            = (P.coeff m).coeff 0 * (ε ^ 2 * (ε * ε ^ (m - 3))) := by
              congr 1; rw [← pow_succ', ← pow_add, show 2 + (m - 3 + 1) = m from by omega]
          _ = ε ^ 2 * (ε * ((P.coeff m).coeff 0 * ε ^ (m - 3))) := by ring
      have hR₀_le : ‖R₀‖ ≤ K₀ := by
        calc ‖R₀‖ ≤ ∑ m ∈ Finset.Ico 3 (P.natDegree + 1),
              ‖(P.coeff m).coeff 0 * ε ^ (m - 3)‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.Ico 3 (P.natDegree + 1), ‖(P.coeff m).coeff 0‖ := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              rw [norm_mul, norm_pow]
              exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hε1)
      have hεR₀ : ‖ε * R₀‖ ≤ ‖β‖ / 2 := by
        rw [norm_mul]
        calc ‖ε‖ * ‖R₀‖ ≤ (‖β‖ / (2 * (K₀ + 1))) * K₀ :=
              mul_le_mul hεK hR₀_le (norm_nonneg _) (by positivity)
          _ ≤ ‖β‖ / 2 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
      rw [hrem_eq, show β * ε ^ 2 + ε ^ 2 * (ε * R₀) = ε ^ 2 * (β + ε * R₀) from by ring,
        norm_mul, norm_pow]
      have htri : ‖β‖ / 2 ≤ ‖β + ε * R₀‖ := by
        have h := norm_sub_norm_le β (-(ε * R₀))
        rw [sub_neg_eq_add, norm_neg] at h
        linarith
      nlinarith [sq_nonneg ‖ε‖]
  let Msum : ℝ := ∑ k ∈ Finset.Ico 1 n, M k
  have hMsum_nn : 0 ≤ Msum := Finset.sum_nonneg fun k _ ↦ hM_nn k
  let c₁ : ℝ := min 1 (min C ((‖β‖ / 4) ^ ((1 : ℝ) / n)))
  have hc₁_pos : 0 < c₁ := by
    refine lt_min zero_lt_one (lt_min hC_pos (Real.rpow_pos_of_pos (by positivity) _))
  have hc₁_le_one : c₁ ≤ 1 := min_le_left _ _
  have hc₁_le_C : c₁ ≤ C := (min_le_right _ _).trans (min_le_left _ _)
  have hc₁_pow : c₁ ^ n ≤ ‖β‖ / 4 := by
    have h1 : c₁ ≤ (‖β‖ / 4) ^ ((1 : ℝ) / n) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc c₁ ^ n ≤ ((‖β‖ / 4) ^ ((1 : ℝ) / n)) ^ n := pow_le_pow_left₀ hc₁_pos.le h1 n
      _ = ‖β‖ / 4 := by
          rw [← Real.rpow_natCast _ n, ← Real.rpow_mul (by positivity),
            one_div_mul_cancel (by positivity), Real.rpow_one]
  let δ : ℝ := min 1 (min (‖β‖ / (2 * (K₀ + 1))) ((‖β‖ / (4 * (Msum + 1))) ^ ((n : ℝ) / 2)))
  have hδ_pos : 0 < δ :=
    lt_min zero_lt_one (lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _))
  refine ⟨c₁, C, δ, hc₁_pos, hc₁_le_C, hδ_pos, fun ε hε_pos hε_lt ↦ ?_⟩
  have hε1 : ‖ε‖ ≤ 1 := hε_lt.le.trans (min_le_left _ _)
  refine ⟨spectrum_nonempty_of_one_le (by omega) _, fun lam hlam ↦ ?_⟩
  refine ⟨?_, hupper ε hε1 lam hlam⟩
  have hroot : (Matrix.jordanBlock (0 : ℂ) n + ε • E).charpoly.IsRoot lam :=
    (mem_spectrum_iff_isRoot_charpoly _ lam).mp hlam
  set cp := (Matrix.jordanBlock (0 : ℂ) n + ε • E).charpoly
  have hdeg : cp.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmonic : cp.coeff n = 1 := by
    rw [← hdeg]; exact Matrix.charpoly_monic _
  have hc0_eq : cp.coeff 0 = - lam ^ n - ∑ k ∈ Finset.Ico 1 n, cp.coeff k * lam ^ k := by
    have has := Polynomial.as_sum_range' cp (n + 1) (by omega)
    have hev := congrArg (Polynomial.eval lam) has
    rw [Polynomial.IsRoot.def.mp hroot, Polynomial.eval_finsetSum, Finset.sum_range_succ,
      ← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ n), Finset.sum_range_one] at hev
    simp only [Polynomial.eval_monomial, pow_zero, mul_one, hmonic, one_mul] at hev
    linear_combination -hev
  have hc0_bd : (‖β‖ / 2) * ‖ε‖ ^ 2 ≤
      ‖lam‖ ^ n + ‖ε‖ ^ 2 * ∑ k ∈ Finset.Ico 1 n, M k * ‖lam‖ ^ k := by
    have hlow := hconst_lower ε (le_min hε1 (hε_lt.le.trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    have hup : ‖cp.coeff 0‖ ≤ ‖lam‖ ^ n + ‖ε‖ ^ 2 * ∑ k ∈ Finset.Ico 1 n, M k * ‖lam‖ ^ k := by
      rw [hc0_eq, sub_eq_add_neg]
      calc ‖-lam ^ n + - ∑ k ∈ Finset.Ico 1 n, cp.coeff k * lam ^ k‖
          ≤ ‖-lam ^ n‖ + ‖- ∑ k ∈ Finset.Ico 1 n, cp.coeff k * lam ^ k‖ := norm_add_le _ _
        _ = ‖lam‖ ^ n + ‖∑ k ∈ Finset.Ico 1 n, cp.coeff k * lam ^ k‖ := by
            rw [norm_neg, norm_neg, norm_pow]
        _ ≤ ‖lam‖ ^ n + ∑ k ∈ Finset.Ico 1 n, ‖cp.coeff k * lam ^ k‖ :=
            add_le_add le_rfl (norm_sum_le _ _)
        _ ≤ ‖lam‖ ^ n + ∑ k ∈ Finset.Ico 1 n, (M k * ‖ε‖ ^ 2) * ‖lam‖ ^ k := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦ ?_)
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_right
              (charpoly_coeff_norm_le hE hε1 (Finset.mem_Ico.mp hk).2)
              (pow_nonneg (norm_nonneg _) _)
        _ = ‖lam‖ ^ n + ‖ε‖ ^ 2 * ∑ k ∈ Finset.Ico 1 n, M k * ‖lam‖ ^ k := by
            rw [Finset.mul_sum]
            refine congrArg (‖lam‖ ^ n + ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
    exact hlow.trans hup
  set r : ℝ := ‖ε‖ ^ ((2 : ℝ) / n)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hε_pos _
  have hr_le_one : r ≤ 1 := Real.rpow_le_one hε_pos.le hε1 (by positivity)
  have hr_pow : r ^ n = ‖ε‖ ^ 2 := by
    rw [← Real.rpow_natCast r n, ← Real.rpow_mul hε_pos.le,
      div_mul_cancel₀ 2 (by positivity), Real.rpow_two]
  have hr_Msum : r * Msum ≤ ‖β‖ / 4 := by
    have hε_rpow : ‖ε‖ ≤ (‖β‖ / (4 * (Msum + 1))) ^ ((n : ℝ) / 2) :=
      hε_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hr_le : r ≤ ‖β‖ / (4 * (Msum + 1)) := by
      calc r = ‖ε‖ ^ ((2 : ℝ) / n) := rfl
        _ ≤ ((‖β‖ / (4 * (Msum + 1))) ^ ((n : ℝ) / 2)) ^ ((2 : ℝ) / n) :=
            Real.rpow_le_rpow hε_pos.le hε_rpow (by positivity)
        _ = ‖β‖ / (4 * (Msum + 1)) := by
            rw [← Real.rpow_mul (by positivity),
              show ((n : ℝ) / 2) * ((2 : ℝ) / n) = 1 from by field_simp, Real.rpow_one]
    calc r * Msum ≤ (‖β‖ / (4 * (Msum + 1))) * Msum :=
          mul_le_mul_of_nonneg_right hr_le hMsum_nn
      _ ≤ ‖β‖ / 4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  set u : ℝ := ‖lam‖ / r
  have hu_nn : 0 ≤ u := div_nonneg (norm_nonneg _) hr_pos.le
  have hlam_eq : ‖lam‖ = r * u := (mul_div_cancel₀ ‖lam‖ hr_pos.ne').symm
  have hu_lower : ‖β‖ / 2 ≤ u ^ n + ∑ k ∈ Finset.Ico 1 n, M k * r ^ k * u ^ k := by
    have h1 : r ^ n * (‖β‖ / 2) ≤
        r ^ n * (u ^ n + ∑ k ∈ Finset.Ico 1 n, M k * r ^ k * u ^ k) := by
      calc r ^ n * (‖β‖ / 2) = (‖β‖ / 2) * ‖ε‖ ^ 2 := by rw [hr_pow, mul_comm]
        _ ≤ ‖lam‖ ^ n + ‖ε‖ ^ 2 * ∑ k ∈ Finset.Ico 1 n, M k * ‖lam‖ ^ k := hc0_bd
        _ = r ^ n * (u ^ n + ∑ k ∈ Finset.Ico 1 n, M k * r ^ k * u ^ k) := by
            rw [mul_add, ← mul_pow, ← hlam_eq, hr_pow]
            congr 1
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hlam_eq, mul_pow]; ring
    nlinarith [pow_pos hr_pos n]
  have hu_ge : c₁ ≤ u := by
    by_contra hu_lt
    push Not at hu_lt
    have hu_lt1 : u < 1 := hu_lt.trans_le hc₁_le_one
    have hsum_lt : u ^ n + ∑ k ∈ Finset.Ico 1 n, M k * r ^ k * u ^ k < ‖β‖ / 2 := by
      have h1 : u ^ n < c₁ ^ n := pow_lt_pow_left₀ hu_lt hu_nn (by omega)
      have h2 : (∑ k ∈ Finset.Ico 1 n, M k * r ^ k * u ^ k) ≤ r * Msum := by
        calc (∑ k ∈ Finset.Ico 1 n, M k * r ^ k * u ^ k)
            ≤ ∑ k ∈ Finset.Ico 1 n, M k * r * 1 := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
              have hrk : r ^ k ≤ r := by
                calc r ^ k = r * r ^ (k - 1) := by
                      rw [← pow_succ', show (k - 1) + 1 = k from by omega]
                  _ ≤ r * 1 :=
                      mul_le_mul_of_nonneg_left (pow_le_one₀ hr_pos.le hr_le_one) hr_pos.le
                  _ = r := mul_one _
              have huk : u ^ k ≤ 1 := pow_le_one₀ hu_nn hu_lt1.le
              exact mul_le_mul (mul_le_mul_of_nonneg_left hrk (hM_nn k)) huk
                (pow_nonneg hu_nn _) (mul_nonneg (hM_nn k) hr_pos.le)
          _ = r * Msum := by
              simp only [mul_one, Msum]
              rw [← Finset.sum_mul, mul_comm]
      linarith
    linarith
  rw [hlam_eq, mul_comm c₁ r]
  exact mul_le_mul_of_nonneg_left hu_ge hr_pos.le

/-- Concrete non-vacuity witness for `repaired_jordanBlock_eigenvalue_splitting`: for `n = 2`
and `E = diag(1, -1) = J * B - B * J`, the quadratic determinant sum is `-1 ≠ 0` and for every
`ε : ℂ` both `ε` and `-ε` lie in `spectrum ℂ (J + ε • E)`. -/
theorem jordanBlock_splitting_witness_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 0]]
    let E : Matrix (Fin 2) (Fin 2) ℂ := Matrix.jordanBlock 0 2 * B - B * Matrix.jordanBlock 0 2
    (∑ r : Fin (2 - 1),
      E ⟨1, by decide⟩ ⟨r.1 + 1, by omega⟩ * E ⟨r.1, by omega⟩ ⟨0, by decide⟩) = -1 ∧
      ∀ ε : ℂ, ε ∈ spectrum ℂ (Matrix.jordanBlock 0 2 + ε • E) ∧
        (-ε) ∈ spectrum ℂ (Matrix.jordanBlock 0 2 + ε • E) := by
  intro B E
  have hE : E = Matrix.diagonal ![1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E, B, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        Matrix.jordanBlock_apply]
  refine ⟨by simp [hE], fun ε ↦ ?_⟩
  have hcp : (Matrix.jordanBlock (0 : ℂ) 2 + ε • E).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (ε ^ 2) := by
    rw [Matrix.charpoly, Matrix.charmatrix, hE, Matrix.det_fin_two]
    simp [Matrix.jordanBlock_apply, map_pow]; ring
  rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly,
    Polynomial.IsRoot.def, Polynomial.IsRoot.def, hcp]
  simp [sub_self]

end EigenvalueSplitting

end Papers.arxiv_2602_22084
