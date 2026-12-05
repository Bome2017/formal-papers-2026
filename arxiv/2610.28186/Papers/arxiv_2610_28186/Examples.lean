module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, "Sharp Euler-factor positivity
   for the BG-rank-refined five-core crank", arXiv:2610.28186v1, https://arxiv.org/abs/2610.28186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28186.Defs
public import Papers.arxiv_2610_28186.CoreCoordinates
public import Papers.arxiv_2610_28186.LatticeFactorization

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small Cases and the Role of Quotient Partitions

Formalization of Section 11.5 (Examples `rem:boundary`, `ex:cores-only`, and `ex:fourteen`) of
`arXiv:2610.28186`:

- **Example `rem:boundary` ($|\lambda| = 4$, $n = 0$)**: explicit verification of the five
  partitions of $4$, their BG-ranks ($0$), their integer five-core cranks ($3, 2, 4, 1, 0$),
  $K_{0, 0}(z) = [5]_z$, $H_{0, 0}(z) = 1$, and $H_{0, j}(z) = 0$ for $j \ne 0$.
- **Example `ex:cores-only` ($|\lambda| = 9$, $n = 1$)**: exhaustive classification of
  `latticeASlice 2` (the five rotations of $(-1, 0, 1, 1, 0)$) and of the five $5$-cores of size
  $9$, their core-only crank polynomial $z^{-2} + z^{-1} + z^2 + z^5 + z^6 = [5]_z (z^{-2} - 1 +
  z^2)$ with negative constant term $-1$ in its quotient, the size-$9$ quotients
  $H_{1, 1}(z) = z^{-2} + 2 + z^2$ and $H_{1, -1}(z) = 2$ (`eq:size-nine`), and non-unimodality
  of $H_{1, 1}(z)$.
- **Example `ex:fourteen` ($|\lambda| = 14$, $n = 2$)**: exhaustive classification of
  `latticeASlice 1`, `latticeASlice 2`, and `latticeASlice 3`, the core-orbit table for
  $Q \le 3$, the quotient-weight expansions of $\mathcal{P}_+^3 \mathcal{P}_-^2$ and
  $u \mathcal{P}_+ \mathcal{P}_-^4$, the exact size-$14$ quotients $H_{2, -2} = 1$,
  $H_{2, 2} = Z_2 + 2$, and $H_{2, 0} = Z_3 + 3 Z_2 + Z_1 + 12$, and the eight-factor check
  $[q^3 u^0] \mathcal{G} = H_{2, 0} - 8 H_{0, 0} = Z_3 + 3 Z_2 + Z_1 + 4 \ge 0$.

## Main declarations

- `coreCrankPoly`, `symZ`: core crank generating polynomial on `latticeASlice m` and symmetric
  Laurent binomial $Z_r = z^r + z^{-r}$.
- `latticeASlice_one_eq`, `latticeASlice_two_eq`, `latticeASlice_three_eq`,
  `coreCrankPoly_one`, `coreCrankPoly_two`, `coreCrankPoly_two_factor`,
  `coreCrankPoly_three_factor`: explicit classification of $\mathcal{A}$ for $Q \le 3$.
- `part4_4`, `part4_31`, `part4_22`, `part4_211`, `part4_1111`, `univ_partition_four`,
  `crankPoly_zero_zero`, `crankQuotient_zero_zero`, `crankQuotient_zero_of_ne`:
  Example `rem:boundary`.
- `core9_621`, `core9_522`, `core9_51111`, `core9_33111`, `core9_321111`,
  `fiveCores_nine_eq`, `not_isNonnegLaurent_coreQuotient_two`,
  `crankQuotient_one_one`, `crankQuotient_one_neg_one`, `crankQuotient_one_of_ne`,
  `crankQuotient_one_one_coeffs`: Example `ex:cores-only`.
- `crankQuotient_two_neg_two`, `crankQuotient_two_two`, `crankQuotient_two_zero`,
  `crankQuotient_two_of_ne`, `coeffQU_three_zero_eightFactorSeries`,
  `crankQuotient_two_zero_sub_eight`, `isNonnegLaurent_crankQuotient_two_zero_sub_eight`:
  Example `ex:fourteen`.

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`), Section 11.5:
  Example `rem:boundary`, Example `ex:cores-only` (`eq:cores-only`, `eq:size-nine`), and
  Example `ex:fourteen`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial

/-! ### Core crank polynomial and symmetric Laurent binomials -/

/-- The five-core crank generating polynomial at $Q(a) = m$, i.e.
$\sum_{a \in \mathcal{A}, \, Q(a) = m} z^{L(a)} \in \mathbb{Z}[z, z^{-1}]$. -/
noncomputable def coreCrankPoly (m : ℕ) : LaurentPolynomial ℤ :=
  ∑ a ∈ latticeASlice m, LaurentPolynomial.T (linL a.1)

/-- Definitional formula for `coreCrankPoly`. -/
lemma coreCrankPoly_def (m : ℕ) :
    coreCrankPoly m = ∑ a ∈ latticeASlice m, LaurentPolynomial.T (linL a.1) := by rfl

/-- The symmetric Laurent binomial $Z_r = z^r + z^{-r} \in \mathbb{Z}[z, z^{-1}]$
(Example `ex:fourteen`). -/
noncomputable def symZ (r : ℕ) : LaurentPolynomial ℤ :=
  LaurentPolynomial.T (r : ℤ) + LaurentPolynomial.T (-(r : ℤ))

/-- Definitional formula for `symZ`. -/
lemma symZ_def (r : ℕ) :
    symZ r = LaurentPolynomial.T (r : ℤ) + LaurentPolynomial.T (-(r : ℤ)) := by rfl

/-! ### Exhaustive classification of `latticeASlice m` for $m \in \{1, 2, 3\}$ -/

private def mkA (a0 a1 a2 a3 a4 : ℤ) (h : a0 + a1 + a2 + a3 + a4 = 1) : LatticeA :=
  ⟨![a0, a1, a2, a3, a4], by simp [Fin.sum_univ_five]; linarith⟩

/-- Cyclic rotation $\rho$ on the affine lattice $\mathcal{A}$. -/
def rotRhoA (a : LatticeA) : LatticeA :=
  ⟨rotRho a.1, (sum_rotRho a.1).trans a.2⟩

/-- Definitional formula for `rotRhoA`. -/
lemma rotRhoA_def (a : LatticeA) :
    rotRhoA a = ⟨rotRho a.1, (sum_rotRho a.1).trans a.2⟩ := by rfl

@[simp]
lemma rotRhoA_val (a : LatticeA) : (rotRhoA a).1 = rotRho a.1 := by rfl

/-- Orbit representative $(1, 0, 0, 0, 0) \in \mathcal{A}$ at $Q = 1$. -/
def repQ1 : LatticeA := mkA 1 0 0 0 0 (by norm_num)

/-- Orbit representative $(-1, 0, 1, 1, 0) \in \mathcal{A}$ at $Q = 2$. -/
def repQ2 : LatticeA := mkA (-1) 0 1 1 0 (by norm_num)

/-- First orbit representative $(1, 1, -1, 0, 0) \in \mathcal{A}$ at $Q = 3$. -/
def repQ3a : LatticeA := mkA 1 1 (-1) 0 0 (by norm_num)

/-- Second orbit representative $(-1, 1, 1, 0, 0) \in \mathcal{A}$ at $Q = 3$. -/
def repQ3b : LatticeA := mkA (-1) 1 1 0 0 (by norm_num)

/-- The five-element cyclic orbit of a lattice vector $a \in \mathcal{A}$ under $\rho$. -/
def rotOrbit (a : LatticeA) : Finset LatticeA :=
  {a, rotRhoA a, rotRhoA^[2] a, rotRhoA^[3] a, rotRhoA^[4] a}

/-- Definitional formula for `rotOrbit`. -/
lemma rotOrbit_def (a : LatticeA) :
    rotOrbit a = {a, rotRhoA a, rotRhoA^[2] a, rotRhoA^[3] a, rotRhoA^[4] a} := by rfl

private lemma rotRhoA_mkA (a0 a1 a2 a3 a4 : ℤ) (h : a0 + a1 + a2 + a3 + a4 = 1) :
    rotRhoA (mkA a0 a1 a2 a3 a4 h) = mkA a4 a0 a1 a2 a3 (by linarith) := by
  apply Subtype.ext; ext i; rw [rotRhoA_val, rotRho_def]; fin_cases i <;> rfl

private lemma coord_mem_Icc_neg_one_one {a : LatticeA} (hQ : quadQ a.1 ≤ 3) (i : Fin 5) :
    a.1 i ∈ Finset.Icc (-1 : ℤ) 1 := by
  rw [Finset.mem_Icc]
  have hsq := coordinate_bound_sq a i
  have hle : (5 * a.1 i - 1) ^ 2 ≤ 60 := by linarith
  constructor <;> nlinarith

private lemma int_five_tuple_le_three :
    ∀ x0 ∈ Finset.Icc (-1 : ℤ) 1, ∀ x1 ∈ Finset.Icc (-1 : ℤ) 1,
    ∀ x2 ∈ Finset.Icc (-1 : ℤ) 1, ∀ x3 ∈ Finset.Icc (-1 : ℤ) 1,
    ∀ x4 ∈ Finset.Icc (-1 : ℤ) 1,
      x0 + x1 + x2 + x3 + x4 = 1 →
      (x0 ^ 2 - x0 * x1) + (x1 ^ 2 - x1 * x2) + (x2 ^ 2 - x2 * x3) +
        (x3 ^ 2 - x3 * x4) + (x4 ^ 2 - x4 * x0) ≤ 3 →
      (x0, x1, x2, x3, x4) ∈
        ({(1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 1, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1),
          (-1, 0, 1, 1, 0), (0, -1, 0, 1, 1), (1, 0, -1, 0, 1), (1, 1, 0, -1, 0),
          (0, 1, 1, 0, -1), (1, 1, -1, 0, 0), (0, 1, 1, -1, 0), (0, 0, 1, 1, -1),
          (-1, 0, 0, 1, 1), (1, -1, 0, 0, 1), (-1, 1, 1, 0, 0), (0, -1, 1, 1, 0),
          (0, 0, -1, 1, 1), (1, 0, 0, -1, 1), (1, 1, 0, 0, -1)} :
          Finset (ℤ × ℤ × ℤ × ℤ × ℤ)) := by
  decide

private lemma quadQ_rotRhoA_iter (a : LatticeA) (k : ℕ) :
    quadQ (rotRhoA^[k] a).1 = quadQ a.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', rotRhoA_val, quadQ_rotRho, ih]

private lemma negSignCount_rotRhoA_iter (a : LatticeA) (k : ℕ) :
    negSignCount (rotRhoA^[k] a).1 = negSignCount a.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', rotRhoA_val, negSignCount_rotRho, ih]

private lemma quadQ_of_mem_rotOrbit {a b : LatticeA} (h : a ∈ rotOrbit b) :
    quadQ a.1 = quadQ b.1 := by
  rw [rotOrbit_def] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rfl
  · rw [rotRhoA_val, quadQ_rotRho]
  · exact quadQ_rotRhoA_iter b 2
  · exact quadQ_rotRhoA_iter b 3
  · exact quadQ_rotRhoA_iter b 4

private lemma negSignCount_of_mem_rotOrbit {a b : LatticeA} (h : a ∈ rotOrbit b) :
    negSignCount a.1 = negSignCount b.1 := by
  rw [rotOrbit_def] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rfl
  · rw [rotRhoA_val, negSignCount_rotRho]
  · exact negSignCount_rotRhoA_iter b 2
  · exact negSignCount_rotRhoA_iter b 3
  · exact negSignCount_rotRhoA_iter b 4

private lemma quadQ_repQ1 : quadQ repQ1.1 = 1 := by rw [quadQ_eq_sum]; decide
private lemma quadQ_repQ2 : quadQ repQ2.1 = 2 := by rw [quadQ_eq_sum]; decide
private lemma quadQ_repQ3a : quadQ repQ3a.1 = 3 := by rw [quadQ_eq_sum]; decide
private lemma quadQ_repQ3b : quadQ repQ3b.1 = 3 := by rw [quadQ_eq_sum]; decide

private lemma slice_case {a b : LatticeA} (k : ℕ) (hk : k < 5) (q : ℤ) (hQb : quadQ b.1 = q)
    {x0 x1 x2 x3 x4 : ℤ}
    (h : a.1 0 = x0 ∧ a.1 1 = x1 ∧ a.1 2 = x2 ∧ a.1 3 = x3 ∧ a.1 4 = x4)
    (hb : (rotRhoA^[k] b).1 = ![x0, x1, x2, x3, x4]) :
    quadQ a.1 = q ∧ a ∈ rotOrbit b := by
  have heq : a = rotRhoA^[k] b := by
    apply Subtype.ext; rw [hb]; ext i; fin_cases i <;> simp [h]
  refine ⟨by rw [heq, quadQ_rotRhoA_iter, hQb], ?_⟩
  rw [heq, rotOrbit_def]
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp

private lemma latticeASlice_le_three_cases {a : LatticeA} (hQ : quadQ a.1 ≤ 3) :
    (quadQ a.1 = 1 ∧ a ∈ rotOrbit repQ1) ∨
      (quadQ a.1 = 2 ∧ a ∈ rotOrbit repQ2) ∨
      (quadQ a.1 = 3 ∧ (a ∈ rotOrbit repQ3a ∨ a ∈ rotOrbit repQ3b)) := by
  have hsum := a.2; rw [Fin.sum_univ_five] at hsum
  have hQeq := quadQ_eq_sum a.1
  have hmem := int_five_tuple_le_three
    (a.1 0) (coord_mem_Icc_neg_one_one hQ 0) (a.1 1) (coord_mem_Icc_neg_one_one hQ 1)
    (a.1 2) (coord_mem_Icc_neg_one_one hQ 2) (a.1 3) (coord_mem_Icc_neg_one_one hQ 3)
    (a.1 4) (coord_mem_Icc_neg_one_one hQ 4) hsum (by linarith)
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (slice_case 0 (by decide) 1 quadQ_repQ1 h (by simp [repQ1, mkA]))
  · exact Or.inl (slice_case 1 (by decide) 1 quadQ_repQ1 h (by simp [repQ1, rotRho_def, mkA]))
  · exact Or.inl (slice_case 2 (by decide) 1 quadQ_repQ1 h (by simp [repQ1, rotRho_def, mkA]))
  · exact Or.inl (slice_case 3 (by decide) 1 quadQ_repQ1 h (by simp [repQ1, rotRho_def, mkA]))
  · exact Or.inl (slice_case 4 (by decide) 1 quadQ_repQ1 h (by simp [repQ1, rotRho_def, mkA]))
  · exact Or.inr (Or.inl (slice_case 0 (by decide) 2 quadQ_repQ2 h (by simp [repQ2, mkA])))
  · exact Or.inr (Or.inl (slice_case 1 (by decide) 2 quadQ_repQ2 h
      (by simp [repQ2, rotRho_def, mkA])))
  · exact Or.inr (Or.inl (slice_case 2 (by decide) 2 quadQ_repQ2 h
      (by simp [repQ2, rotRho_def, mkA])))
  · exact Or.inr (Or.inl (slice_case 3 (by decide) 2 quadQ_repQ2 h
      (by simp [repQ2, rotRho_def, mkA])))
  · exact Or.inr (Or.inl (slice_case 4 (by decide) 2 quadQ_repQ2 h
      (by simp [repQ2, rotRho_def, mkA])))
  · have hc := slice_case 0 (by decide) 3 quadQ_repQ3a h (by simp [repQ3a, mkA])
    exact Or.inr (Or.inr ⟨hc.1, Or.inl hc.2⟩)
  · have hc := slice_case 1 (by decide) 3 quadQ_repQ3a h (by simp [repQ3a, rotRho_def, mkA])
    exact Or.inr (Or.inr ⟨hc.1, Or.inl hc.2⟩)
  · have hc := slice_case 2 (by decide) 3 quadQ_repQ3a h (by simp [repQ3a, rotRho_def, mkA])
    exact Or.inr (Or.inr ⟨hc.1, Or.inl hc.2⟩)
  · have hc := slice_case 3 (by decide) 3 quadQ_repQ3a h (by simp [repQ3a, rotRho_def, mkA])
    exact Or.inr (Or.inr ⟨hc.1, Or.inl hc.2⟩)
  · have hc := slice_case 4 (by decide) 3 quadQ_repQ3a h (by simp [repQ3a, rotRho_def, mkA])
    exact Or.inr (Or.inr ⟨hc.1, Or.inl hc.2⟩)
  · have hc := slice_case 0 (by decide) 3 quadQ_repQ3b h (by simp [repQ3b, mkA])
    exact Or.inr (Or.inr ⟨hc.1, Or.inr hc.2⟩)
  · have hc := slice_case 1 (by decide) 3 quadQ_repQ3b h (by simp [repQ3b, rotRho_def, mkA])
    exact Or.inr (Or.inr ⟨hc.1, Or.inr hc.2⟩)
  · have hc := slice_case 2 (by decide) 3 quadQ_repQ3b h (by simp [repQ3b, rotRho_def, mkA])
    exact Or.inr (Or.inr ⟨hc.1, Or.inr hc.2⟩)
  · have hc := slice_case 3 (by decide) 3 quadQ_repQ3b h (by simp [repQ3b, rotRho_def, mkA])
    exact Or.inr (Or.inr ⟨hc.1, Or.inr hc.2⟩)
  · have hc := slice_case 4 (by decide) 3 quadQ_repQ3b h (by simp [repQ3b, rotRho_def, mkA])
    exact Or.inr (Or.inr ⟨hc.1, Or.inr hc.2⟩)

/-- Exhaustive classification of `latticeASlice 1`: the five coordinate unit vectors. -/
theorem latticeASlice_one_eq : latticeASlice 1 = rotOrbit repQ1 := by
  ext a; rw [mem_latticeASlice_iff]
  refine ⟨fun hQ ↦ ?_, fun hmem ↦ (quadQ_of_mem_rotOrbit hmem).trans quadQ_repQ1⟩
  rcases latticeASlice_le_three_cases (by omega : quadQ a.1 ≤ 3) with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · omega
  · omega

/-- Exhaustive classification of `latticeASlice 2`: the five rotations of $(-1, 0, 1, 1, 0)$. -/
theorem latticeASlice_two_eq : latticeASlice 2 = rotOrbit repQ2 := by
  ext a; rw [mem_latticeASlice_iff]
  refine ⟨fun hQ ↦ ?_, fun hmem ↦ (quadQ_of_mem_rotOrbit hmem).trans quadQ_repQ2⟩
  rcases latticeASlice_le_three_cases (by omega : quadQ a.1 ≤ 3) with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
  · omega
  · exact h
  · omega

/-- Exhaustive classification of `latticeASlice 3`: the ten vectors in the two cyclic orbits of
$(1, 1, -1, 0, 0)$ and $(-1, 1, 1, 0, 0)$. -/
theorem latticeASlice_three_eq : latticeASlice 3 = rotOrbit repQ3a ∪ rotOrbit repQ3b := by
  ext a; rw [mem_latticeASlice_iff, Finset.mem_union]
  refine ⟨fun hQ ↦ ?_, fun hmem ↦ ?_⟩
  · rcases latticeASlice_le_three_cases (by omega : quadQ a.1 ≤ 3) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
    · omega
    · omega
    · exact h
  · rcases hmem with hmem | hmem
    · exact (quadQ_of_mem_rotOrbit hmem).trans quadQ_repQ3a
    · exact (quadQ_of_mem_rotOrbit hmem).trans quadQ_repQ3b

/-! ### Core crank polynomials and edge-sign counts for $Q \le 3$ -/

/-- Every $a \in \mathcal{A}$ with $Q(a) = 1$ has negative edge-sign count $2$ (core BG-rank $0$).
-/
theorem negSignCount_of_mem_latticeASlice_one {a : LatticeA} (ha : a ∈ latticeASlice 1) :
    negSignCount a.1 = 2 := by
  rw [latticeASlice_one_eq] at ha
  exact (negSignCount_of_mem_rotOrbit ha).trans
    (by rw [negSignCount_def]; simp_rw [edgeSign_def]; decide)

/-- Every $a \in \mathcal{A}$ with $Q(a) = 2$ has negative edge-sign count $4$ (core BG-rank $1$).
-/
theorem negSignCount_of_mem_latticeASlice_two {a : LatticeA} (ha : a ∈ latticeASlice 2) :
    negSignCount a.1 = 4 := by
  rw [latticeASlice_two_eq] at ha
  exact (negSignCount_of_mem_rotOrbit ha).trans
    (by rw [negSignCount_def]; simp_rw [edgeSign_def]; decide)

/-- Every $a \in \mathcal{A}$ with $Q(a) = 3$ has negative edge-sign count $2$ (core BG-rank $0$).
-/
theorem negSignCount_of_mem_latticeASlice_three {a : LatticeA} (ha : a ∈ latticeASlice 3) :
    negSignCount a.1 = 2 := by
  rw [latticeASlice_three_eq, Finset.mem_union] at ha
  rcases ha with ha | ha
  · exact (negSignCount_of_mem_rotOrbit ha).trans
      (by rw [negSignCount_def]; simp_rw [edgeSign_def]; decide)
  · exact (negSignCount_of_mem_rotOrbit ha).trans
      (by rw [negSignCount_def]; simp_rw [edgeSign_def]; decide)

private lemma sum_rotOrbit_T {a : LatticeA} {v0 v1 v2 v3 v4 : ℤ}
    (hv : linL a.1 = v0 ∧ linL (rotRhoA a).1 = v1 ∧ linL (rotRhoA^[2] a).1 = v2 ∧
      linL (rotRhoA^[3] a).1 = v3 ∧ linL (rotRhoA^[4] a).1 = v4)
    (hnd : [v0, v1, v2, v3, v4].Nodup) :
    ∑ x ∈ rotOrbit a, (LaurentPolynomial.T (linL x.1) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T v0 + LaurentPolynomial.T v1 + LaurentPolynomial.T v2 +
        LaurentPolynomial.T v3 + LaurentPolynomial.T v4 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hv
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hne : ∀ {x y : LatticeA}, linL x.1 ≠ linL y.1 → x ≠ y :=
    fun h hxy ↦ h (congrArg (fun z : LatticeA ↦ linL z.1) hxy)
  rw [rotOrbit_def, Finset.sum_insert (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne (by rw [h0, h1]; exact hnd.1.1), hne (by rw [h0, h2]; exact hnd.1.2.1),
      hne (by rw [h0, h3]; exact hnd.1.2.2.1), hne (by rw [h0, h4]; exact hnd.1.2.2.2)⟩),
    Finset.sum_insert (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne (by rw [h1, h2]; exact hnd.2.1.1), hne (by rw [h1, h3]; exact hnd.2.1.2.1),
      hne (by rw [h1, h4]; exact hnd.2.1.2.2)⟩),
    Finset.sum_insert (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne (by rw [h2, h3]; exact hnd.2.2.1.1), hne (by rw [h2, h4]; exact hnd.2.2.1.2)⟩),
    Finset.sum_insert (by
    simp only [Finset.mem_singleton]
    exact hne (by rw [h3, h4]; exact hnd.2.2.2.1)),
    Finset.sum_singleton, h0, h1, h2, h3, h4]
  ring

private lemma disjoint_rotOrbit_repQ3 : Disjoint (rotOrbit repQ3a) (rotOrbit repQ3b) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [rotOrbit_def, Finset.mem_insert, Finset.mem_singleton] at ha hb
  have hv : ∃ i : Fin 5, a.1 i = -1 ∧ a.1 (i + 1) = 0 := by
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by simp [repQ3a, mkA], by simp [repQ3a, mkA]⟩
    · exact ⟨3, by simp [repQ3a, mkA], by simp [repQ3a, mkA]⟩
    · exact ⟨4, by simp [repQ3a, rotRho_def, mkA], by simp [repQ3a, rotRho_def, mkA]⟩
    · exact ⟨0, by simp [repQ3a, rotRho_def, mkA], by simp [repQ3a, rotRho_def, mkA]⟩
    · exact ⟨1, by simp [repQ3a, rotRho_def, mkA], by simp [repQ3a, rotRho_def, mkA]⟩
  obtain ⟨i, hi1, hi2⟩ := hv
  rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    (fin_cases i <;> simp [repQ3b, rotRho_def, mkA] at hi1 hi2)

private lemma laurent_T_mul_T (m n : ℤ) :
    (LaurentPolynomial.T m : LaurentPolynomial ℤ) * LaurentPolynomial.T n =
      LaurentPolynomial.T (m + n) := by
  rw [← LaurentPolynomial.T_add]

/-- Core crank polynomial at $Q = 1$: $\sum_{Q(a) = 1} z^{L(a)} = [5]_z$. -/
theorem coreCrankPoly_one : coreCrankPoly 1 = fiveCyclotomic := by
  rw [coreCrankPoly_def, latticeASlice_one_eq,
    sum_rotOrbit_T (v0 := 0) (v1 := 1) (v2 := 2) (v3 := 3) (v4 := 4)
      (by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, repQ1,
        rotRhoA_mkA, linL_eq_sum]; decide) (by decide),
    fiveCyclotomic_def, LaurentPolynomial.T_zero]

/-- Core crank polynomial at $Q = 2$ (Equation `eq:cores-only`):
$\sum_{Q(a) = 2} z^{L(a)} = z^{-2} + z^{-1} + z^2 + z^5 + z^6$. -/
theorem coreCrankPoly_two :
    coreCrankPoly 2 =
      LaurentPolynomial.T (-2) + LaurentPolynomial.T (-1) + LaurentPolynomial.T 2 +
        LaurentPolynomial.T 5 + LaurentPolynomial.T 6 := by
  rw [coreCrankPoly_def, latticeASlice_two_eq,
    sum_rotOrbit_T (v0 := 5) (v1 := 6) (v2 := 2) (v3 := -2) (v4 := -1)
      (by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, repQ2,
        rotRhoA_mkA, linL_eq_sum]; decide) (by decide)]
  ring

/-- Factorization of the core crank polynomial at $Q = 2$ (Equation `eq:cores-only`):
$z^{-2} + z^{-1} + z^2 + z^5 + z^6 = [5]_z (z^{-2} - 1 + z^2)$. -/
theorem coreCrankPoly_two_factor :
    coreCrankPoly 2 =
      fiveCyclotomic * (LaurentPolynomial.T (-2) - 1 + LaurentPolynomial.T 2) := by
  rw [coreCrankPoly_two, fiveCyclotomic_def]
  simp only [add_mul, mul_add, mul_sub, mul_one, one_mul, laurent_T_mul_T]
  norm_num; ring

/-- Symmetric form of the $Q = 2$ core crank factorization:
$\sum_{Q(a) = 2} z^{L(a)} = [5]_z (Z_2 - 1)$ (Example `ex:fourteen`). -/
theorem coreCrankPoly_two_symZ :
    coreCrankPoly 2 = fiveCyclotomic * (symZ 2 - 1) := by
  rw [coreCrankPoly_two_factor, symZ_def]; congr 1; norm_num; ring

/-- Factorization of the core crank polynomial at $Q = 3$ (Example `ex:fourteen`):
$\sum_{Q(a) = 3} z^{L(a)} = [5]_z (Z_3 + Z_1 - Z_2)$. -/
theorem coreCrankPoly_three_factor :
    coreCrankPoly 3 = fiveCyclotomic * (symZ 3 + symZ 1 - symZ 2) := by
  rw [coreCrankPoly_def, latticeASlice_three_eq, Finset.sum_union disjoint_rotOrbit_repQ3,
    sum_rotOrbit_T (v0 := -1) (v1 := 0) (v2 := 1) (v3 := 7) (v4 := 3)
      (by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, repQ3a,
        rotRhoA_mkA, linL_eq_sum]; decide) (by decide),
    sum_rotOrbit_T (v0 := 3) (v1 := 4) (v2 := 5) (v3 := 1) (v4 := -3)
      (by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, repQ3b,
        rotRhoA_mkA, linL_eq_sum]; decide) (by decide),
    fiveCyclotomic_def, symZ_def, symZ_def, symZ_def]
  simp only [Nat.cast_ofNat, Nat.cast_one, add_mul, mul_add, mul_sub, one_mul, laurent_T_mul_T]
  norm_num; ring

/-! ### Example `rem:boundary`: partitions of $4$ ($n = 0$) -/

/-- The partition $(4)$ of $4$. -/
def part4_4 : Nat.Partition 4 := ⟨{4}, by decide, by decide⟩

/-- The partition $(3, 1)$ of $4$. -/
def part4_31 : Nat.Partition 4 := ⟨{3, 1}, by decide, by decide⟩

/-- The partition $(2, 2)$ of $4$. -/
def part4_22 : Nat.Partition 4 := ⟨{2, 2}, by decide, by decide⟩

/-- The partition $(2, 1, 1)$ of $4$. -/
def part4_211 : Nat.Partition 4 := ⟨{2, 1, 1}, by decide, by decide⟩

/-- The partition $(1, 1, 1, 1)$ of $4$. -/
def part4_1111 : Nat.Partition 4 := ⟨{1, 1, 1, 1}, by decide, by decide⟩

private lemma ofPartition_eq_ofRowLens {n : ℕ} (p : Nat.Partition n) (w : List ℕ)
    (hw : w.SortedGE) (hpos : ∀ x ∈ w, 0 < x) (hp : p.parts = (w : Multiset ℕ)) :
    YoungDiagram.ofPartition p = YoungDiagram.ofRowLens w hw := by
  have hcard : (YoungDiagram.ofRowLens w hw).card = n := by
    rw [← YoungDiagram.sum_rowLens_eq_card, YoungDiagram.rowLens_ofRowLens_eq_self hpos]
    have hsum := p.parts_sum; rw [hp, Multiset.sum_coe] at hsum; exact hsum
  have hpeq : p = (YoungDiagram.ofRowLens w hw).toPartition hcard := by
    apply Nat.Partition.ext; rw [hp]
    change (w : Multiset ℕ) = ((YoungDiagram.ofRowLens w hw).rowLens : Multiset ℕ)
    rw [YoungDiagram.rowLens_ofRowLens_eq_self hpos]
  rw [hpeq, YoungDiagram.ofPartition_toPartition]

private lemma list_sortedGE_pos_sum_four (w : List ℕ) (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (hsum : w.sum = 4) :
    w = [4] ∨ w = [3, 1] ∨ w = [2, 2] ∨ w = [2, 1, 1] ∨ w = [1, 1, 1, 1] := by
  rw [List.sortedGE_iff_pairwise] at hw
  match w with
  | [] => simp at hsum
  | [a] => simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; left; subst hsum; rfl
  | [a, b] =>
    have hba : b ≤ a := (List.pairwise_cons.mp hw).1 b (by simp)
    have ha := hpos a (by simp); have hb := hpos b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have : (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  | [a, b, c] =>
    have hba : b ≤ a := (List.pairwise_cons.mp hw).1 b (by simp)
    have hcb : c ≤ b := (List.pairwise_cons.mp (List.pairwise_cons.mp hw).2).1 c (by simp)
    have ha := hpos a (by simp); have hb := hpos b (by simp); have hc := hpos c (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have : a = 2 ∧ b = 1 ∧ c = 1 := by omega
    rcases this with ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | [a, b, c, d] =>
    have ha := hpos a (by simp); have hb := hpos b (by simp)
    have hc := hpos c (by simp); have hd := hpos d (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl⟩; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | a :: b :: c :: d :: e :: _ =>
    have ha := hpos a (by simp); have hb := hpos b (by simp); have hc := hpos c (by simp)
    have hd := hpos d (by simp); have he := hpos e (by simp)
    simp only [List.sum_cons] at hsum; omega

/-- Exhaustive enumeration of the five partitions of $4$ (Example `rem:boundary`). -/
theorem univ_partition_four :
    (Finset.univ : Finset (Nat.Partition 4)) =
      {part4_4, part4_31, part4_22, part4_211, part4_1111} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  set w := (YoungDiagram.ofPartition p).rowLens
  have hw_sum : w.sum = 4 := by
    rw [YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
  have hp_eq : p.parts = (w : Multiset ℕ) :=
    (congrArg Nat.Partition.parts (YoungDiagram.toPartition_ofPartition (p := p))).symm
  rcases list_sortedGE_pos_sum_four w (YoungDiagram.rowLens_sorted _)
      (fun x hx ↦ YoungDiagram.pos_of_mem_rowLens _ x hx) hw_sum with h | h | h | h | h
  · left; exact Nat.Partition.ext (by rw [hp_eq, h]; rfl)
  · right; left; exact Nat.Partition.ext (by rw [hp_eq, h]; rfl)
  · right; right; left; exact Nat.Partition.ext (by rw [hp_eq, h]; rfl)
  · right; right; right; left; exact Nat.Partition.ext (by rw [hp_eq, h]; rfl)
  · right; right; right; right; exact Nat.Partition.ext (by rw [hp_eq, h]; rfl)

/-- BG-rank and integer five-core crank of the five partitions of $4$: all have BG-rank $0$,
and their cranks are $3, 2, 4, 1, 0$, respectively (Example `rem:boundary`). -/
theorem part4_bgRank_and_crank :
    (partBgRank part4_4 = 0 ∧ partFiveCoreCrank part4_4 = 3) ∧
    (partBgRank part4_31 = 0 ∧ partFiveCoreCrank part4_31 = 2) ∧
    (partBgRank part4_22 = 0 ∧ partFiveCoreCrank part4_22 = 4) ∧
    (partBgRank part4_211 = 0 ∧ partFiveCoreCrank part4_211 = 1) ∧
    (partBgRank part4_1111 = 0 ∧ partFiveCoreCrank part4_1111 = 0) := by
  have h4 := ofPartition_eq_ofRowLens part4_4 [4] (by decide) (by decide) rfl
  have h31 := ofPartition_eq_ofRowLens part4_31 [3, 1] (by decide) (by decide) rfl
  have h22 := ofPartition_eq_ofRowLens part4_22 [2, 2] (by decide) (by decide) rfl
  have h211 := ofPartition_eq_ofRowLens part4_211 [2, 1, 1] (by decide) (by decide) rfl
  have h1111 := ofPartition_eq_ofRowLens part4_1111 [1, 1, 1, 1] (by decide) (by decide) rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [partBgRank_def, bgRank_def, partFiveCoreCrank_def, fiveCoreCrank_def,
      contentCount_def, h4, h31, h22, h211, h1111] <;> decide

/-- Example `rem:boundary`: $K_{0, 0}(z) = [5]_z$. -/
theorem crankPoly_zero_zero : crankPoly 0 0 = fiveCyclotomic := by
  obtain ⟨⟨hb4, hc4⟩, ⟨hb31, hc31⟩, ⟨hb22, hc22⟩, ⟨hb211, hc211⟩, ⟨hb1111, hc1111⟩⟩ :=
    part4_bgRank_and_crank
  rw [crankPoly_def]
  have hfilt :
      Finset.univ.filter (fun p : Nat.Partition (5 * 0 + 4) ↦ partBgRank p = 0) =
        {part4_4, part4_31, part4_22, part4_211, part4_1111} := by
    change Finset.univ.filter (fun p : Nat.Partition 4 ↦ partBgRank p = 0) = _
    rw [univ_partition_four]; ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption
  have hne : ∀ p q : Nat.Partition 4, partFiveCoreCrank p ≠ partFiveCoreCrank q → p ≠ q :=
    fun p q h hpq ↦ h (congrArg partFiveCoreCrank hpq)
  rw [hfilt]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    hne part4_4 part4_31 (by omega), hne part4_4 part4_22 (by omega),
    hne part4_4 part4_211 (by omega), hne part4_4 part4_1111 (by omega),
    hne part4_31 part4_22 (by omega), hne part4_31 part4_211 (by omega),
    hne part4_31 part4_1111 (by omega), hne part4_22 part4_211 (by omega),
    hne part4_22 part4_1111 (by omega), hne part4_211 part4_1111 (by omega),
    or_self, not_false_eq_true, hc4, hc31, hc22, hc211, hc1111, fiveCyclotomic_def,
    LaurentPolynomial.T_zero]
  ring

/-- Example `rem:boundary`: $H_{0, 0}(z) = 1$. -/
theorem crankQuotient_zero_zero : crankQuotient 0 0 = 1 := by
  refine mul_left_cancel_fiveCyclotomic ?_
  rw [fiveCyclotomic_mul_crankQuotient, crankPoly_zero_zero, mul_one]

/-- Example `rem:boundary`: $H_{0, j}(z) = 0$ for all $j \ne 0$. -/
theorem crankQuotient_zero_of_ne (j : ℤ) (hj : j ≠ 0) : crankQuotient 0 j = 0 := by
  refine mul_left_cancel_fiveCyclotomic ?_
  rw [fiveCyclotomic_mul_crankQuotient, mul_zero, crankPoly_def]
  have hfilt :
      Finset.univ.filter (fun p : Nat.Partition (5 * 0 + 4) ↦ partBgRank p = j) = ∅ := by
    change Finset.univ.filter (fun p : Nat.Partition 4 ↦ partBgRank p = j) = ∅
    rw [univ_partition_four, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hp
    obtain ⟨⟨hb4, _⟩, ⟨hb31, _⟩, ⟨hb22, _⟩, ⟨hb211, _⟩, ⟨hb1111, _⟩⟩ := part4_bgRank_and_crank
    rcases hp.1 with rfl | rfl | rfl | rfl | rfl <;> omega
  rw [hfilt, Finset.sum_empty]

/-! ### Example `ex:cores-only`: the five $5$-cores of size $9$ -/

/-- The $5$-core $(6, 2, 1)$ of size $9$. -/
def core9_621 : YoungDiagram := YoungDiagram.ofRowLens [6, 2, 1] (by decide)

/-- The $5$-core $(5, 2, 2)$ of size $9$. -/
def core9_522 : YoungDiagram := YoungDiagram.ofRowLens [5, 2, 2] (by decide)

/-- The $5$-core $(5, 1, 1, 1, 1)$ of size $9$. -/
def core9_51111 : YoungDiagram := YoungDiagram.ofRowLens [5, 1, 1, 1, 1] (by decide)

/-- The $5$-core $(3, 3, 1, 1, 1)$ of size $9$. -/
def core9_33111 : YoungDiagram := YoungDiagram.ofRowLens [3, 3, 1, 1, 1] (by decide)

/-- The $5$-core $(3, 2, 1, 1, 1, 1)$ of size $9$. -/
def core9_321111 : YoungDiagram := YoungDiagram.ofRowLens [3, 2, 1, 1, 1, 1] (by decide)

private lemma rowLen_eq_card_filter (μ : YoungDiagram) (i : ℕ) :
    μ.rowLen i = (μ.cells.filter fun d ↦ d.1 = i).card := by
  symm; rw [← Finset.card_range (μ.rowLen i)]
  refine Finset.card_bij (fun d _ ↦ d.2)
    (fun d hd ↦ by
      rw [Finset.mem_filter, YoungDiagram.mem_cells] at hd
      rw [Finset.mem_range, ← YoungDiagram.mem_iff_lt_rowLen, ← hd.2]; exact hd.1)
    (fun d₁ hd₁ d₂ hd₂ h ↦ by
      rw [Finset.mem_filter] at hd₁ hd₂; exact Prod.ext (hd₁.2.trans hd₂.2.symm) h)
    (fun j hj ↦ by
      rw [Finset.mem_range, ← YoungDiagram.mem_iff_lt_rowLen] at hj
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨hj, rfl⟩, rfl⟩)

private lemma colLen_eq_card_filter (μ : YoungDiagram) (j : ℕ) :
    μ.colLen j = (μ.cells.filter fun d ↦ d.2 = j).card := by
  symm; rw [← Finset.card_range (μ.colLen j)]
  refine Finset.card_bij (fun d _ ↦ d.1)
    (fun d hd ↦ by
      rw [Finset.mem_filter, YoungDiagram.mem_cells] at hd
      rw [Finset.mem_range, ← YoungDiagram.mem_iff_lt_colLen, ← hd.2]; exact hd.1)
    (fun d₁ hd₁ d₂ hd₂ h ↦ by
      rw [Finset.mem_filter] at hd₁ hd₂; exact Prod.ext h (hd₁.2.trans hd₂.2.symm))
    (fun i hi ↦ by
      rw [Finset.mem_range, ← YoungDiagram.mem_iff_lt_colLen] at hi
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨hi, rfl⟩, rfl⟩)

private lemma isCore_of_cells_filter {t : ℕ} {μ : YoungDiagram}
    (h : ∀ c ∈ μ.cells,
      ¬ t ∣ ((μ.cells.filter fun d ↦ d.1 = c.1).card - c.2 - 1 +
        ((μ.cells.filter fun d ↦ d.2 = c.2).card - c.1 - 1) + 1)) :
    μ.IsCore t := by
  rw [YoungDiagram.isCore_iff]
  intro c hc
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    rowLen_eq_card_filter, colLen_eq_card_filter]
  exact h c hc

/-- Verification of size, $5$-core property, BG-rank ($1$), and five-core crank
($2, -2, -1, 5, 6$) for the five $5$-cores of size $9$ (Example `ex:cores-only`). -/
theorem core9_props :
    (core9_621.card = 9 ∧ core9_621.IsCore 5 ∧ bgRank core9_621 = 1 ∧
      fiveCoreCrank core9_621 = 2) ∧
    (core9_522.card = 9 ∧ core9_522.IsCore 5 ∧ bgRank core9_522 = 1 ∧
      fiveCoreCrank core9_522 = -2) ∧
    (core9_51111.card = 9 ∧ core9_51111.IsCore 5 ∧ bgRank core9_51111 = 1 ∧
      fiveCoreCrank core9_51111 = -1) ∧
    (core9_33111.card = 9 ∧ core9_33111.IsCore 5 ∧ bgRank core9_33111 = 1 ∧
      fiveCoreCrank core9_33111 = 5) ∧
    (core9_321111.card = 9 ∧ core9_321111.IsCore 5 ∧ bgRank core9_321111 = 1 ∧
      fiveCoreCrank core9_321111 = 6) := by
  refine ⟨⟨by decide, isCore_of_cells_filter (by decide),
      by rw [bgRank_def]; decide, by rw [fiveCoreCrank_def]; simp_rw [contentCount_def]; decide⟩,
    ⟨by decide, isCore_of_cells_filter (by decide),
      by rw [bgRank_def]; decide, by rw [fiveCoreCrank_def]; simp_rw [contentCount_def]; decide⟩,
    ⟨by decide, isCore_of_cells_filter (by decide),
      by rw [bgRank_def]; decide, by rw [fiveCoreCrank_def]; simp_rw [contentCount_def]; decide⟩,
    ⟨by decide, isCore_of_cells_filter (by decide),
      by rw [bgRank_def]; decide, by rw [fiveCoreCrank_def]; simp_rw [contentCount_def]; decide⟩,
    ⟨by decide, isCore_of_cells_filter (by decide),
      by rw [bgRank_def]; decide, by rw [fiveCoreCrank_def]; simp_rw [contentCount_def]; decide⟩⟩

private lemma latticeA_of_core9 (κ : YoungDiagram) (hcore : κ.IsCore 5) (h4 : κ.card % 5 = 4)
    (a : LatticeA)
    (h : aOfCharge (fun r : Fin 5 ↦
      (contentCount r κ : ℤ) - (contentCount (r + 1) κ : ℤ)) = a.1) :
    fiveCoreMod4EquivLatticeA ⟨κ, hcore, h4⟩ = a := by
  apply Subtype.ext; rw [fiveCoreMod4EquivLatticeA_apply_val]
  have hch : paperCharge 5 (by decide) κ =
      fun r : Fin 5 ↦ (contentCount r κ : ℤ) - (contentCount (r + 1) κ : ℤ) := by
    ext r; exact paperCharge_five_eq_contentCount_sub κ r
  rw [hch, h]

/-- Exhaustive classification of the $5$-cores of size $9$ (Example `ex:cores-only`):
there are precisely five such cores, namely $(6,2,1)$, $(5,2,2)$, $(5,1,1,1,1)$,
$(3,3,1,1,1)$, and $(3,2,1,1,1,1)$. -/
theorem fiveCores_nine_eq (κ : YoungDiagram) :
    (κ.IsCore 5 ∧ κ.card = 9) ↔
      κ = core9_621 ∨ κ = core9_522 ∨ κ = core9_51111 ∨ κ = core9_33111 ∨ κ = core9_321111 := by
  obtain ⟨⟨h1c, h1k, _, _⟩, ⟨h2c, h2k, _, _⟩, ⟨h3c, h3k, _, _⟩,
    ⟨h4c, h4k, _, _⟩, ⟨h5c, h5k, _, _⟩⟩ := core9_props
  constructor
  · rintro ⟨hcore, hcard⟩
    let k0 : FiveCoreMod4 := ⟨κ, hcore, by omega⟩
    have ha : fiveCoreMod4EquivLatticeA k0 ∈ latticeASlice 2 := by
      rw [mem_latticeASlice_iff]
      have hsz := card_fiveCore_of_latticeA (fiveCoreMod4EquivLatticeA k0)
      rw [Equiv.symm_apply_apply] at hsz
      change (κ.card : ℤ) = 5 * quadQ (fiveCoreMod4EquivLatticeA k0).1 - 1 at hsz
      omega
    have he1 : fiveCoreMod4EquivLatticeA ⟨core9_621, h1k, by omega⟩ = rotRhoA^[2] repQ2 :=
      latticeA_of_core9 core9_621 h1k (by omega) _ (by
        rw [aOfCharge_def]; simp_rw [contentCount_def]
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, repQ2, rotRhoA_mkA]
        ext i; fin_cases i <;> decide)
    have he2 : fiveCoreMod4EquivLatticeA ⟨core9_522, h2k, by omega⟩ = rotRhoA^[3] repQ2 :=
      latticeA_of_core9 core9_522 h2k (by omega) _ (by
        rw [aOfCharge_def]; simp_rw [contentCount_def]
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, repQ2, rotRhoA_mkA]
        ext i; fin_cases i <;> decide)
    have he3 : fiveCoreMod4EquivLatticeA ⟨core9_51111, h3k, by omega⟩ = rotRhoA^[4] repQ2 :=
      latticeA_of_core9 core9_51111 h3k (by omega) _ (by
        rw [aOfCharge_def]; simp_rw [contentCount_def]
        simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, repQ2, rotRhoA_mkA]
        ext i; fin_cases i <;> decide)
    have he4 : fiveCoreMod4EquivLatticeA ⟨core9_33111, h4k, by omega⟩ = repQ2 :=
      latticeA_of_core9 core9_33111 h4k (by omega) _ (by
        rw [aOfCharge_def]; simp_rw [contentCount_def]; ext i; fin_cases i <;> decide)
    have he5 : fiveCoreMod4EquivLatticeA ⟨core9_321111, h5k, by omega⟩ = rotRhoA repQ2 :=
      latticeA_of_core9 core9_321111 h5k (by omega) _ (by
        rw [aOfCharge_def]; simp_rw [contentCount_def]
        simp only [repQ2, rotRhoA_mkA]; ext i; fin_cases i <;> decide)
    rw [latticeASlice_two_eq, rotOrbit_def] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (congrArg Subtype.val (fiveCoreMod4EquivLatticeA.injective (h.trans he4.symm))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (congrArg Subtype.val (fiveCoreMod4EquivLatticeA.injective (h.trans he5.symm))))))
    · exact Or.inl
        (congrArg Subtype.val (fiveCoreMod4EquivLatticeA.injective (h.trans he1.symm)))
    · exact Or.inr (Or.inl
        (congrArg Subtype.val (fiveCoreMod4EquivLatticeA.injective (h.trans he2.symm))))
    · exact Or.inr (Or.inr (Or.inl
        (congrArg Subtype.val (fiveCoreMod4EquivLatticeA.injective (h.trans he3.symm)))))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨h1k, h1c⟩
    · exact ⟨h2k, h2c⟩
    · exact ⟨h3k, h3c⟩
    · exact ⟨h4k, h4c⟩
    · exact ⟨h5k, h5c⟩

/-- The core-only quotient $z^{-2} - 1 + z^2$ at size $9$ is not nonnegative: its constant term
is $-1 < 0$ (Example `ex:cores-only`, Equation `eq:cores-only`). -/
theorem not_isNonnegLaurent_coreQuotient_two :
    ¬ IsNonnegLaurent (LaurentPolynomial.T (-2) - 1 + LaurentPolynomial.T 2) := by
  intro h
  have h0 := isNonnegLaurent_iff.mp h 0
  have hval : (LaurentPolynomial.T (-2) - 1 + LaurentPolynomial.T 2 :
      LaurentPolynomial ℤ).coeff 0 = -1 := by
    rw [← LaurentPolynomial.T_zero]; simp [LaurentPolynomial.T_apply]
  omega

/-! ### Low-degree quotient-weight expansions and lattice reduction -/

private lemma laurent_coeff_add {R : Type*} [Semiring R] (f g : LaurentPolynomial R) (j : ℤ) :
    (f + g).coeff j = f.coeff j + g.coeff j := by
  simp

private lemma laurent_coeff_mul_C {R : Type*} [CommSemiring R] (f : LaurentPolynomial R)
    (t : R) (j : ℤ) : (f * LaurentPolynomial.C t).coeff j = f.coeff j * t := by
  rw [mul_comm, LaurentPolynomial.coeff_C_mul, mul_comm]

private lemma coeff_ofNat_mul_T (c : ℕ) [c.AtLeastTwo] (k j : ℤ) :
    (OfNat.ofNat c * LaurentPolynomial.T k : LaurentPolynomial ℤ).coeff j =
      if k = j then OfNat.ofNat c else 0 := by
  rw [show (OfNat.ofNat c : LaurentPolynomial ℤ) = LaurentPolynomial.C (OfNat.ofNat c) by simp,
    LaurentPolynomial.coeff_C_mul, LaurentPolynomial.T_apply]
  split_ifs <;> simp

private lemma coeff_thetaS_012 :
    thetaS.coeff 0 = 1 ∧ thetaS.coeff 1 = LaurentPolynomial.T 1 ∧ thetaS.coeff 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext j; rw [coeff_coeff_thetaS, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
    have hiff : j * (2 * j - 1) = (0 : ℤ) ↔ (0 : ℤ) = j := by
      constructor
      · intro h; rcases mul_eq_zero.mp h with rfl | h2 <;> omega
      · rintro rfl; ring
    simp [hiff]
  · ext j; rw [coeff_coeff_thetaS, LaurentPolynomial.T_apply]
    have hiff : j * (2 * j - 1) = (1 : ℤ) ↔ (1 : ℤ) = j := by
      constructor
      · intro h
        rcases lt_trichotomy j 1 with hlt | rfl | hgt
        · rcases eq_or_lt_of_le (show j ≤ 0 by omega) with rfl | hneg
          · norm_num at h
          · have : j ≤ -1 := by omega
            nlinarith
        · rfl
        · nlinarith
      · rintro rfl; ring
    simp [hiff]
  · ext j; rw [coeff_coeff_thetaS]
    have hne : j * (2 * j - 1) ≠ (2 : ℤ) := by
      intro h
      rcases le_or_gt j 0 with h0 | h0
      · rcases eq_or_lt_of_le h0 with rfl | hneg
        · norm_num at h
        · have : j ≤ -1 := by omega
          nlinarith
      · rcases eq_or_lt_of_le (show 1 ≤ j by omega) with rfl | hgt
        · norm_num at h
        · have : 2 ≤ j := by omega
          nlinarith
    simp [hne]

private lemma coeff_mul_zero {R : Type*} [Semiring R] (f g : PowerSeries R) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

private lemma coeff_mul_one {R : Type*} [Semiring R] (f g : PowerSeries R) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]

private lemma coeff_mul_two {R : Type*} [Semiring R] (f g : PowerSeries R) :
    (f * g).coeff 2 =
      f.coeff 0 * g.coeff 2 + f.coeff 1 * g.coeff 1 + f.coeff 2 * g.coeff 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ← add_assoc]

private lemma coeff_mul_three {R : Type*} [Semiring R] (f g : PowerSeries R) :
    (f * g).coeff 3 =
      f.coeff 0 * g.coeff 3 + f.coeff 1 * g.coeff 2 +
        f.coeff 2 * g.coeff 1 + f.coeff 3 * g.coeff 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    ← add_assoc, ← add_assoc]

private lemma coeff_eulerEInv_01 : eulerEInv.coeff 0 = 1 ∧ eulerEInv.coeff 1 = 1 := by
  refine ⟨?_, ?_⟩
  · rw [eulerEInv_def, Nat.Partition.coeff_partitionSeries]
    have hcard : Fintype.card (Nat.Partition 0) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨0, by simp, by simp⟩, fun p ↦ Nat.Partition.ext ?_⟩
      by_contra hne
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have hpos := p.parts_pos hx; have hle := Multiset.le_sum_of_mem hx
      rw [p.parts_sum] at hle; omega
    rw [hcard]; rfl
  · rw [eulerEInv_def, Nat.Partition.coeff_partitionSeries]
    have hcard : Fintype.card (Nat.Partition 1) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨{1}, by simp, by simp⟩, fun p ↦ Nat.Partition.ext ?_⟩
      have hne : p.parts ≠ 0 := fun h0 ↦ by have := p.parts_sum; rw [h0] at this; simp at this
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have hpos := p.parts_pos hx; have hle := Multiset.le_sum_of_mem hx
      rw [p.parts_sum] at hle
      obtain rfl : x = 1 := by omega
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hx
      have hsum := p.parts_sum; rw [hs, Multiset.sum_cons] at hsum
      have hs0 : s = 0 := by
        by_contra hsn
        obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero hsn
        have hypos := p.parts_pos (hs ▸ Multiset.mem_cons_of_mem hy)
        have hyle := Multiset.le_sum_of_mem hy; omega
      rw [hs, hs0]; rfl
    rw [hcard]; rfl

private lemma coeff_eulerDInv_012 :
    eulerDInv.coeff 0 = 1 ∧ eulerDInv.coeff 1 = 0 ∧ eulerDInv.coeff 2 = 1 := by
  obtain ⟨h0, h1⟩ := coeff_eulerEInv_01
  rw [eulerDInv_def]; simp [PowerSeries.coeff_expand, h0, h1]

private lemma coeff_eulerD_012 :
    eulerD.coeff 0 = 1 ∧ eulerD.coeff 1 = 0 ∧ eulerD.coeff 2 = -1 := by
  obtain ⟨he0, he1⟩ := coeff_eulerEInv_01
  have h0 : eulerE.coeff 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) eulerE_mul_eulerEInv
    rw [coeff_mul_zero, he0, mul_one, PowerSeries.coeff_one] at h; simpa using h
  have h1 : eulerE.coeff 1 = -1 := by
    have h := congrArg (PowerSeries.coeff 1) eulerE_mul_eulerEInv
    rw [coeff_mul_one, h0, he0, he1, PowerSeries.coeff_one] at h
    simp only [Nat.reduceEqDiff, ↓reduceIte, mul_one] at h; linarith
  rw [eulerD_def]; simp [PowerSeries.coeff_expand, h0, h1]

private lemma coeff_bgSeriesPlus_012 :
    bgSeriesPlus.coeff 0 = 1 ∧ bgSeriesPlus.coeff 1 = LaurentPolynomial.T 1 ∧
      bgSeriesPlus.coeff 2 = 2 := by
  obtain ⟨hs0, hs1, hs2⟩ := coeff_thetaS_012
  obtain ⟨hd0, hd1, hd2⟩ := coeff_eulerDInv_012
  have hD0 : eulerDInvUQ.coeff 0 = 1 := by rw [eulerDInvUQ_def, coeff_liftZToUQ, hd0, map_one]
  have hD1 : eulerDInvUQ.coeff 1 = 0 := by rw [eulerDInvUQ_def, coeff_liftZToUQ, hd1, map_zero]
  have hD2 : eulerDInvUQ.coeff 2 = 1 := by rw [eulerDInvUQ_def, coeff_liftZToUQ, hd2, map_one]
  have hDsq0 : (eulerDInvUQ ^ 2).coeff 0 = 1 := by rw [sq, coeff_mul_zero, hD0, mul_one]
  have hDsq1 : (eulerDInvUQ ^ 2).coeff 1 = 0 := by rw [sq, coeff_mul_one, hD0, hD1]; ring
  have hDsq2 : (eulerDInvUQ ^ 2).coeff 2 = 2 := by rw [sq, coeff_mul_two, hD0, hD1, hD2]; ring
  rw [bgSeriesPlus_eq]
  refine ⟨by rw [coeff_mul_zero, hs0, hDsq0, mul_one],
    by rw [coeff_mul_one, hs0, hs1, hDsq0, hDsq1]; ring,
    by rw [coeff_mul_two, hs0, hs1, hs2, hDsq0, hDsq1, hDsq2]; ring⟩

private lemma coeff_bgSeriesMinus_012 :
    bgSeriesMinus.coeff 0 = 1 ∧ bgSeriesMinus.coeff 1 = LaurentPolynomial.T (-1) ∧
      bgSeriesMinus.coeff 2 = 2 := by
  obtain ⟨h0, h1, h2⟩ := coeff_bgSeriesPlus_012
  rw [bgSeriesMinus_def]
  exact ⟨by rw [coeff_invertU, h0, map_one],
    by rw [coeff_invertU, h1, LaurentPolynomial.invert_T],
    by rw [coeff_invertU, h2, show (2 : LaurentPolynomial ℤ) = 1 + 1 by ring, map_add, map_one]⟩

/-- Low-degree quotient-weight expansion of $\mathcal{P}_+^3 \mathcal{P}_-^2$ (Examples
`ex:cores-only` and `ex:fourteen`):
- $[q^0] \mathcal{P}_+^3 \mathcal{P}_-^2 = 1$,
- $[q^1] \mathcal{P}_+^3 \mathcal{P}_-^2 = 3 u + 2 u^{-1}$,
- $[q^2] \mathcal{P}_+^3 \mathcal{P}_-^2 = u^{-2} + 16 + 3 u^2$. -/
theorem coeff_bgWeight_Q1_012 :
    (bgSeriesPlus ^ 3 * bgSeriesMinus ^ 2).coeff 0 = 1 ∧
    (bgSeriesPlus ^ 3 * bgSeriesMinus ^ 2).coeff 1 =
      3 * LaurentPolynomial.T 1 + 2 * LaurentPolynomial.T (-1) ∧
    (bgSeriesPlus ^ 3 * bgSeriesMinus ^ 2).coeff 2 =
      LaurentPolynomial.T (-2) + 16 + 3 * LaurentPolynomial.T 2 := by
  obtain ⟨hp0, hp1, hp2⟩ := coeff_bgSeriesPlus_012
  obtain ⟨hm0, hm1, hm2⟩ := coeff_bgSeriesMinus_012
  have hp2_0 : (bgSeriesPlus ^ 2).coeff 0 = 1 := by rw [sq, coeff_mul_zero, hp0, mul_one]
  have hp2_1 : (bgSeriesPlus ^ 2).coeff 1 = 2 * LaurentPolynomial.T 1 := by
    rw [sq, coeff_mul_one, hp0, hp1]; ring
  have hp2_2 : (bgSeriesPlus ^ 2).coeff 2 = 4 + LaurentPolynomial.T 2 := by
    rw [sq, coeff_mul_two, hp0, hp1, hp2, laurent_T_mul_T]; norm_num; ring
  have hp3_0 : (bgSeriesPlus ^ 3).coeff 0 = 1 := by
    rw [pow_succ, coeff_mul_zero, hp2_0, hp0, mul_one]
  have hp3_1 : (bgSeriesPlus ^ 3).coeff 1 = 3 * LaurentPolynomial.T 1 := by
    rw [pow_succ, coeff_mul_one, hp2_0, hp2_1, hp0, hp1]; ring
  have hp3_2 : (bgSeriesPlus ^ 3).coeff 2 = 6 + 3 * LaurentPolynomial.T 2 := by
    rw [pow_succ, coeff_mul_two, hp2_0, hp2_1, hp2_2, hp0, hp1, hp2, mul_assoc, laurent_T_mul_T]
    norm_num; ring
  have hm2_0 : (bgSeriesMinus ^ 2).coeff 0 = 1 := by rw [sq, coeff_mul_zero, hm0, mul_one]
  have hm2_1 : (bgSeriesMinus ^ 2).coeff 1 = 2 * LaurentPolynomial.T (-1) := by
    rw [sq, coeff_mul_one, hm0, hm1]; ring
  have hm2_2 : (bgSeriesMinus ^ 2).coeff 2 = 4 + LaurentPolynomial.T (-2) := by
    rw [sq, coeff_mul_two, hm0, hm1, hm2, laurent_T_mul_T]; norm_num; ring
  refine ⟨by rw [coeff_mul_zero, hp3_0, hm2_0, mul_one],
    by rw [coeff_mul_one, hp3_0, hp3_1, hm2_0, hm2_1]; ring, ?_⟩
  rw [coeff_mul_two, hp3_0, hp3_1, hp3_2, hm2_0, hm2_1, hm2_2]
  have hmul : (3 * LaurentPolynomial.T 1 : LaurentPolynomial ℤ) *
      (2 * LaurentPolynomial.T (-1)) = 6 := by
    calc (3 * LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * (2 * LaurentPolynomial.T (-1))
        = 6 * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by ring
      _ = 6 := by rw [laurent_T_mul_T]; norm_num
  rw [hmul]; ring

/-- Low-degree quotient-weight expansion of $u \mathcal{P}_+ \mathcal{P}_-^4$ (Examples
`ex:cores-only` and `ex:fourteen`):
- $[q^0] (u \mathcal{P}_+ \mathcal{P}_-^4) = u$,
- $[q^1] (u \mathcal{P}_+ \mathcal{P}_-^4) = 4 + u^2$. -/
theorem coeff_bgWeight_Q2_01 :
    (PowerSeries.C (LaurentPolynomial.T 1) * bgSeriesPlus * bgSeriesMinus ^ 4).coeff 0 =
      LaurentPolynomial.T 1 ∧
    (PowerSeries.C (LaurentPolynomial.T 1) * bgSeriesPlus * bgSeriesMinus ^ 4).coeff 1 =
      4 + LaurentPolynomial.T 2 := by
  obtain ⟨hp0, hp1, _⟩ := coeff_bgSeriesPlus_012
  obtain ⟨hm0, hm1, _⟩ := coeff_bgSeriesMinus_012
  have hm2_0 : (bgSeriesMinus ^ 2).coeff 0 = 1 := by rw [sq, coeff_mul_zero, hm0, mul_one]
  have hm2_1 : (bgSeriesMinus ^ 2).coeff 1 = 2 * LaurentPolynomial.T (-1) := by
    rw [sq, coeff_mul_one, hm0, hm1]; ring
  have hm4_0 : (bgSeriesMinus ^ 4).coeff 0 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, coeff_mul_zero, hm2_0, mul_one]
  have hm4_1 : (bgSeriesMinus ^ 4).coeff 1 = 4 * LaurentPolynomial.T (-1) := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, coeff_mul_one, hm2_0, hm2_1]; ring
  have hprod0 : (bgSeriesPlus * bgSeriesMinus ^ 4).coeff 0 = 1 := by
    rw [coeff_mul_zero, hp0, hm4_0, mul_one]
  have hprod1 : (bgSeriesPlus * bgSeriesMinus ^ 4).coeff 1 =
      4 * LaurentPolynomial.T (-1) + LaurentPolynomial.T 1 := by
    rw [coeff_mul_one, hp0, hp1, hm4_0, hm4_1]; ring
  rw [mul_assoc]
  refine ⟨by rw [PowerSeries.coeff_C_mul, hprod0, mul_one], ?_⟩
  rw [PowerSeries.coeff_C_mul, hprod1, mul_add]
  have h1 : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * (4 * LaurentPolynomial.T (-1)) = 4 := by
    calc (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * (4 * LaurentPolynomial.T (-1))
        = 4 * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) := by ring
      _ = 4 := by rw [laurent_T_mul_T]; norm_num
  rw [h1, laurent_T_mul_T]; norm_num

private lemma coeffQU_liftUQ_mul_liftLaurent (F : SeriesUQ) (p : LaurentPolynomial ℤ)
    (m : ℕ) (j : ℤ) :
    ((liftUQToUZQ F * liftLaurentZToUZQ p).coeff m).coeff j =
      LaurentPolynomial.C ((F.coeff m).coeff j) * p := by
  have h2 := coeffQU_liftLaurentZToUZQ_mul p (liftUQToUZQ F) m j
  rw [coeffQU_def, coeffQU_def, mul_comm (liftLaurentZToUZQ p)] at h2
  rw [h2, coeff_liftUQToUZQ, coeff_laurentUToUZ, mul_comm]

private lemma crankPoly_eq_sum_box (n : ℕ) (j : ℤ) :
    crankPoly n j =
      ∑ a ∈ latticeABox (n + 1),
        LaurentPolynomial.C
            (((PowerSeries.X ^ (quadQ a.1).toNat * phiOfA a.1).coeff (n + 1)).coeff j) *
          LaurentPolynomial.T (linL a.1) := by
  rw [← coeffQU_jointSeries_succ, ← latticePsi_eq_jointSeries, coeffQU_def, coeff_latticePsi,
    laurent_coeff_sum_eq]
  exact Finset.sum_congr rfl fun a _ ↦ coeffQU_liftUQ_mul_liftLaurent _ _ _ _

private lemma disjoint_latticeASlice {m k : ℕ} (h : m ≠ k) :
    Disjoint (latticeASlice m) (latticeASlice k) := by
  rw [Finset.disjoint_left]; intro a hm hk; rw [mem_latticeASlice_iff] at hm hk; omega

private lemma sum_slice_const (m N : ℕ) (j : ℤ) (hmn : m ≤ N) (W : SeriesUQ)
    (hW : ∀ a ∈ latticeASlice m, phiOfA a.1 = W) :
    ∑ a ∈ latticeASlice m,
        LaurentPolynomial.C
            (((PowerSeries.X ^ (quadQ a.1).toNat * phiOfA a.1).coeff N).coeff j) *
          LaurentPolynomial.T (linL a.1) =
      LaurentPolynomial.C ((W.coeff (N - m)).coeff j) * coreCrankPoly m := by
  rw [coreCrankPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hQ : quadQ a.1 = (m : ℤ) := mem_latticeASlice_iff.mp ha
  rw [hW a ha, hQ, Int.toNat_natCast, PowerSeries.coeff_X_pow_mul']; simp [hmn]

/-! ### Example `ex:cores-only`: size-$9$ quotients (`eq:size-nine`) and non-unimodality -/

private lemma crankPoly_one_eq (j : ℤ) :
    crankPoly 1 j =
      LaurentPolynomial.C
          (((3 * LaurentPolynomial.T 1 + 2 * LaurentPolynomial.T (-1) :
              LaurentPolynomial ℤ).coeff j)) * fiveCyclotomic +
        LaurentPolynomial.C (((LaurentPolynomial.T 1 : LaurentPolynomial ℤ).coeff j)) *
          (fiveCyclotomic * (LaurentPolynomial.T (-2) - 1 + LaurentPolynomial.T 2)) := by
  obtain ⟨_, hQ1_1, _⟩ := coeff_bgWeight_Q1_012
  obtain ⟨hQ2_0, _⟩ := coeff_bgWeight_Q2_01
  have hbox : latticeABox 2 = latticeASlice 1 ∪ latticeASlice 2 := by
    ext a; simp only [mem_latticeABox_iff, Finset.mem_union, mem_latticeASlice_iff]
    have := one_le_quadQ a; omega
  rw [crankPoly_eq_sum_box 1 j, hbox, Finset.sum_union (disjoint_latticeASlice (by decide)),
    sum_slice_const 1 2 j (by omega) (bgSeriesPlus ^ 3 * bgSeriesMinus ^ 2)
      (fun a ha ↦ by rw [phiOfA_eq_three_weights a.2, negSignCount_of_mem_latticeASlice_one ha]
                     norm_num),
    sum_slice_const 2 2 j (by omega)
      (PowerSeries.C (LaurentPolynomial.T 1) * bgSeriesPlus * bgSeriesMinus ^ 4)
      (fun a ha ↦ by rw [phiOfA_eq_three_weights a.2, negSignCount_of_mem_latticeASlice_two ha]
                     norm_num)]
  norm_num [hQ1_1, hQ2_0, coreCrankPoly_one, coreCrankPoly_two_factor]

/-- Example `ex:cores-only` (Equation `eq:size-nine`): $H_{1, 1}(z) = z^{-2} + 2 + z^2$. -/
theorem crankQuotient_one_one :
    crankQuotient 1 1 = LaurentPolynomial.T (-2) + 2 + LaurentPolynomial.T 2 := by
  refine mul_left_cancel_fiveCyclotomic ?_
  rw [fiveCyclotomic_mul_crankQuotient, crankPoly_one_eq, laurent_coeff_add,
    coeff_ofNat_mul_T 3, coeff_ofNat_mul_T 2, LaurentPolynomial.T_apply]
  norm_num; ring

/-- Example `ex:cores-only` (Equation `eq:size-nine`): $H_{1, -1}(z) = 2$. -/
theorem crankQuotient_one_neg_one : crankQuotient 1 (-1) = 2 := by
  refine mul_left_cancel_fiveCyclotomic ?_
  rw [fiveCyclotomic_mul_crankQuotient, crankPoly_one_eq, laurent_coeff_add,
    coeff_ofNat_mul_T 3, coeff_ofNat_mul_T 2, LaurentPolynomial.T_apply]
  norm_num; ring

/-- Example `ex:cores-only`: $H_{1, j}(z) = 0$ for all $j \notin \{1, -1\}$. -/
theorem crankQuotient_one_of_ne (j : ℤ) (h1 : j ≠ 1) (h2 : j ≠ -1) :
    crankQuotient 1 j = 0 := by
  refine mul_left_cancel_fiveCyclotomic ?_
  rw [fiveCyclotomic_mul_crankQuotient, mul_zero, crankPoly_one_eq, laurent_coeff_add,
    coeff_ofNat_mul_T 3, coeff_ofNat_mul_T 2, LaurentPolynomial.T_apply]
  simp [h1.symm, h2.symm]

/-- Non-unimodality witness for $H_{1, 1}(z)$ (Example `ex:cores-only`): the coefficients at
exponents $-2, -1, 0, 1, 2$ are $1, 0, 2, 0, 1$, with a strict dip at $-1$. -/
theorem crankQuotient_one_one_coeffs :
    (crankQuotient 1 1).coeff (-2) = 1 ∧
    (crankQuotient 1 1).coeff (-1) = 0 ∧
    (crankQuotient 1 1).coeff 0 = 2 ∧
    (crankQuotient 1 1).coeff 1 = 0 ∧
    (crankQuotient 1 1).coeff 2 = 1 ∧
    (crankQuotient 1 1).coeff (-1) < (crankQuotient 1 1).coeff (-2) ∧
    (crankQuotient 1 1).coeff (-1) < (crankQuotient 1 1).coeff 0 := by
  rw [crankQuotient_one_one]
  have h2 : (2 : LaurentPolynomial ℤ) = LaurentPolynomial.C 2 := by simp
  rw [h2]
  simp [LaurentPolynomial.T_apply]

/-! ### Example `ex:fourteen`: size-$14$ quotients and the eight-factor check -/

private lemma crankPoly_two_eq (j : ℤ) :
    crankPoly 2 j =
      LaurentPolynomial.C
          (((LaurentPolynomial.T (-2) + 16 + 3 * LaurentPolynomial.T 2 :
              LaurentPolynomial ℤ).coeff j)) * fiveCyclotomic +
        LaurentPolynomial.C
          (((4 + LaurentPolynomial.T 2 : LaurentPolynomial ℤ).coeff j)) *
            (fiveCyclotomic * (symZ 2 - 1)) +
        LaurentPolynomial.C (((1 : LaurentPolynomial ℤ).coeff j)) *
          (fiveCyclotomic * (symZ 3 + symZ 1 - symZ 2)) := by
  obtain ⟨hQ1_0, _, hQ1_2⟩ := coeff_bgWeight_Q1_012
  obtain ⟨_, hQ2_1⟩ := coeff_bgWeight_Q2_01
  have hbox : latticeABox 3 = latticeASlice 1 ∪ latticeASlice 2 ∪ latticeASlice 3 := by
    ext a; simp only [mem_latticeABox_iff, Finset.mem_union, mem_latticeASlice_iff]
    have := one_le_quadQ a; omega
  have hdisj123 : Disjoint (latticeASlice 1 ∪ latticeASlice 2) (latticeASlice 3) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_latticeASlice (by decide), disjoint_latticeASlice (by decide)⟩
  rw [crankPoly_eq_sum_box 2 j, hbox, Finset.sum_union hdisj123,
    Finset.sum_union (disjoint_latticeASlice (by decide)),
    sum_slice_const 1 3 j (by omega) (bgSeriesPlus ^ 3 * bgSeriesMinus ^ 2)
      (fun a ha ↦ by rw [phiOfA_eq_three_weights a.2, negSignCount_of_mem_latticeASlice_one ha]
                     norm_num),
    sum_slice_const 2 3 j (by omega)
      (PowerSeries.C (LaurentPolynomial.T 1) * bgSeriesPlus * bgSeriesMinus ^ 4)
      (fun a ha ↦ by rw [phiOfA_eq_three_weights a.2, negSignCount_of_mem_latticeASlice_two ha]
                     norm_num),
    sum_slice_const 3 3 j (by omega) (bgSeriesPlus ^ 3 * bgSeriesMinus ^ 2)
      (fun a ha ↦ by rw [phiOfA_eq_three_weights a.2, negSignCount_of_mem_latticeASlice_three ha]
                     norm_num)]
  norm_num [hQ1_0, hQ1_2, hQ2_1, coreCrankPoly_one, coreCrankPoly_two_symZ,
    coreCrankPoly_three_factor]

private lemma crankPoly_two_coeffs (j : ℤ) :
    (LaurentPolynomial.T (-2) + 16 + 3 * LaurentPolynomial.T 2 : LaurentPolynomial ℤ).coeff j =
        (if (-2 : ℤ) = j then 1 else 0) + (if j = 0 then 16 else 0) +
          (if (2 : ℤ) = j then 3 else 0) ∧
    (4 + LaurentPolynomial.T 2 : LaurentPolynomial ℤ).coeff j =
        (if j = 0 then 4 else 0) + (if (2 : ℤ) = j then 1 else 0) ∧
    (1 : LaurentPolynomial ℤ).coeff j = if j = 0 then 1 else 0 := by
  have h16 : (16 : LaurentPolynomial ℤ) = LaurentPolynomial.C 16 := by simp
  have h4 : (4 : LaurentPolynomial ℤ) = LaurentPolynomial.C 4 := by simp
  have h1 : (1 : LaurentPolynomial ℤ) = LaurentPolynomial.C 1 := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [laurent_coeff_add, laurent_coeff_add, h16, LaurentPolynomial.T_apply,
      LaurentPolynomial.C_apply, coeff_ofNat_mul_T 3]
  · rw [laurent_coeff_add, h4, LaurentPolynomial.C_apply, LaurentPolynomial.T_apply]
  · rw [h1, LaurentPolynomial.C_apply]

/-- Example `ex:fourteen`: $H_{2, -2}(z) = 1$. -/
theorem crankQuotient_two_neg_two : crankQuotient 2 (-2) = 1 := by
  refine mul_left_cancel_fiveCyclotomic ?_
  obtain ⟨hc1, hc2, hc3⟩ := crankPoly_two_coeffs (-2)
  rw [fiveCyclotomic_mul_crankQuotient, crankPoly_two_eq, hc1, hc2, hc3]
  norm_num

/-- Example `ex:fourteen`: $H_{2, 2}(z) = Z_2 + 2$. -/
theorem crankQuotient_two_two : crankQuotient 2 2 = symZ 2 + 2 := by
  refine mul_left_cancel_fiveCyclotomic ?_
  obtain ⟨hc1, hc2, hc3⟩ := crankPoly_two_coeffs 2
  rw [fiveCyclotomic_mul_crankQuotient, crankPoly_two_eq, hc1, hc2, hc3]
  norm_num; ring

/-- Example `ex:fourteen`: $H_{2, 0}(z) = Z_3 + 3 Z_2 + Z_1 + 12$. -/
theorem crankQuotient_two_zero :
    crankQuotient 2 0 = symZ 3 + 3 * symZ 2 + symZ 1 + 12 := by
  refine mul_left_cancel_fiveCyclotomic ?_
  obtain ⟨hc1, hc2, hc3⟩ := crankPoly_two_coeffs 0
  rw [fiveCyclotomic_mul_crankQuotient, crankPoly_two_eq, hc1, hc2, hc3]
  norm_num; ring

/-- Example `ex:fourteen`: $H_{2, j}(z) = 0$ for all $j \notin \{-2, 0, 2\}$. -/
theorem crankQuotient_two_of_ne (j : ℤ) (h1 : j ≠ -2) (h2 : j ≠ 0) (h3 : j ≠ 2) :
    crankQuotient 2 j = 0 := by
  refine mul_left_cancel_fiveCyclotomic ?_
  obtain ⟨hc1, hc2, hc3⟩ := crankPoly_two_coeffs j
  rw [fiveCyclotomic_mul_crankQuotient, mul_zero, crankPoly_two_eq, hc1, hc2, hc3]
  simp [h1.symm, h2, h3.symm]

private lemma coeff_eulerD_pow_eight_012 :
    (eulerD ^ 8).coeff 0 = 1 ∧ (eulerD ^ 8).coeff 1 = 0 ∧ (eulerD ^ 8).coeff 2 = -8 := by
  obtain ⟨hd0, hd1, hd2⟩ := coeff_eulerD_012
  have h2_0 : (eulerD ^ 2).coeff 0 = 1 := by rw [sq, coeff_mul_zero, hd0, mul_one]
  have h2_1 : (eulerD ^ 2).coeff 1 = 0 := by rw [sq, coeff_mul_one, hd0, hd1]; ring
  have h2_2 : (eulerD ^ 2).coeff 2 = -2 := by rw [sq, coeff_mul_two, hd0, hd1, hd2]; ring
  have h4_0 : (eulerD ^ 4).coeff 0 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, coeff_mul_zero, h2_0, mul_one]
  have h4_1 : (eulerD ^ 4).coeff 1 = 0 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, coeff_mul_one, h2_0, h2_1]; ring
  have h4_2 : (eulerD ^ 4).coeff 2 = -4 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, coeff_mul_two, h2_0, h2_1, h2_2]; ring
  exact ⟨by rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, coeff_mul_zero, h4_0, mul_one],
    by rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, coeff_mul_one, h4_0, h4_1]; ring,
    by rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, coeff_mul_two, h4_0, h4_1, h4_2]; ring⟩

/-- Extraction of $[q^3 u^0] \mathcal{G} = H_{2, 0}(z) - 8 H_{0, 0}(z)$ (Example `ex:fourteen`,
Equation `eq:strong`). -/
theorem coeffQU_three_zero_eightFactorSeries :
    coeffQU 3 0 eightFactorSeries = crankQuotient 2 0 - 8 * crankQuotient 0 0 := by
  have heq : eightFactorSeries = quotientSeries * eulerDUZQ ^ 8 := by
    rw [quotientSeries_eq_eightFactorSeries_mul, mul_assoc, ← mul_pow,
      eulerDInvUZQ_mul_eulerDUZQ, one_pow, mul_one]
  have hD8 : eulerDUZQ ^ 8 = liftZToUZQ (eulerD ^ 8) := by rw [eulerDUZQ_def, map_pow]
  obtain ⟨h0, h1, h2⟩ := coeff_eulerD_pow_eight_012
  have hq0 : (quotientSeries.coeff 0).coeff 0 = 0 := by
    simpa [coeffQU_def] using coeffQU_zero_quotientSeries 0
  have hq1 : (quotientSeries.coeff 1).coeff 0 = crankQuotient 0 0 := by
    rw [crankQuotient_def, coeffQU_def]
  have hq3 : (quotientSeries.coeff 3).coeff 0 = crankQuotient 2 0 := by
    rw [crankQuotient_def, coeffQU_def]
  rw [heq, hD8, coeffQU_def, coeff_mul_three]
  simp only [coeff_liftZToUZQ, h0, h1, h2, map_one, map_zero, mul_one, mul_zero, add_zero,
    laurent_coeff_add, laurent_coeff_mul_C, hq0, hq1, hq3, zero_mul]
  rw [show LaurentPolynomial.C (-8 : ℤ) = -8 by simp]; ring

/-- Example `ex:fourteen`: $H_{2, 0}(z) - 8 H_{0, 0}(z) = Z_3 + 3 Z_2 + Z_1 + 4$. -/
theorem crankQuotient_two_zero_sub_eight :
    crankQuotient 2 0 - 8 * crankQuotient 0 0 = symZ 3 + 3 * symZ 2 + symZ 1 + 4 := by
  rw [crankQuotient_two_zero, crankQuotient_zero_zero]; ring

/-- Example `ex:fourteen`: nonnegativity of $[q^3 u^0] \mathcal{G} = H_{2, 0}(z) - 8 H_{0, 0}(z)
= Z_3 + 3 Z_2 + Z_1 + 4 \in \mathbb{N}[z, z^{-1}]$. -/
theorem isNonnegLaurent_crankQuotient_two_zero_sub_eight :
    IsNonnegLaurent (crankQuotient 2 0 - 8 * crankQuotient 0 0) := by
  rw [crankQuotient_two_zero_sub_eight, symZ_def, symZ_def, symZ_def]
  refine isNonnegLaurent_add
    (isNonnegLaurent_add
      (isNonnegLaurent_add
        (isNonnegLaurent_add (isNonnegLaurent_T _) (isNonnegLaurent_T _))
        (isNonnegLaurent_mul
          (by simpa using isNonnegLaurent_C (show (0 : ℤ) ≤ 3 by norm_num))
          (isNonnegLaurent_add (isNonnegLaurent_T _) (isNonnegLaurent_T _))))
      (isNonnegLaurent_add (isNonnegLaurent_T _) (isNonnegLaurent_T _)))
    (by simpa using isNonnegLaurent_C (show (0 : ℤ) ≤ 4 by norm_num))

end Papers.arxiv_2610_28186
