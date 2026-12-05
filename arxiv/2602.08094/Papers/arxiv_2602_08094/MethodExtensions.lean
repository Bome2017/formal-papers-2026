module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin You, Juntian Zheng, Minchen Li,
   "Energy-Controllable Time Integration for Elastodynamic Contact", arXiv:2602.08094 (v1),
   https://arxiv.org/abs/2602.08094v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta
public import Papers.arxiv_2602_08094.LinearStability

/-!
# Symplectic DIRK Decomposition, Conjugate Symplecticity, and Admissibility Extensions

Formalization of the remaining structural results and source-errata witnesses from Sections 3–4
and Appendices B and D of *Energy-Controllable Time Integration for Elastodynamic Contact*
(`arXiv:2602.08094v1`):

1. Störmer–Verlet kick-drift-kick Hamiltonian realization (`stormerVerletPRK_hamiltonian_iff`),
   identification of `symplecticAdjoint (outerThetaTableau (1/2))` with `lobattoIIIBTwoTableau`,
   and the PRK symplectic matrix erratum counterexample (`not_paperPRKSymplectic_eq_isSymplectic`).
2. Symplectic diagonally implicit Runge–Kutta decomposition into sequential implicit midpoint
   steps (`symplectic_dirk_diag_and_lower`, `symplectic_dirk_eq_midpoint_comp`).
3. Uniform convergence of all `midpointMatrix` characteristic roots to `-1` as `h → ∞`
   (`midpointMatrix_eigenvalues_tendsto_neg_one`), Euler-composition identities for trapezoidal and
   implicit midpoint, and conjugate symplecticity under `z ↦ z - (h / 2) • f z`.
4. Stiffly accurate positional admissibility (`stifflyAccurate_pos_mem_admissible`), implicit
   midpoint unit-disk violation (`implicitMidpoint_violates_admissible_stage`), semi-implicit
   friction step erratum (`erratum_friction_missing_h_inv_mass`), and BDF2 imaginary-axis
   unit-root obstruction (`bdf2_harmonic_no_unit_root`).

## Source correspondence

- `main.tex` (`arXiv:2602.08094v1`):
  - Section 3.1 & 3.2 (L527, L570, L573–574): `symplecticAdjoint_outerThetaTableau_half_eq`,
    `stormerVerletPRK_hamiltonian_iff`, `not_paperPRKSymplectic_eq_isSymplectic`.
  - Section 3.2 (L562–563): `symplectic_dirk_diag_and_lower`, `midpointChainStates`,
    `symplectic_dirk_eq_midpoint_comp`, `symplectic_dirk_stageOut_eq_midpoint_comp`.
  - Section 4.3 (L777) & Appendix B (`\label{appendix:RK}`, L1613–1616):
    `midpointEigenvaluePlus`, `midpointEigenvalueMinus`,
    `midpointMatrix_eigenvalues_tendsto_neg_one`, `trapezoidal_eq_explicit_then_implicit_euler`,
    `implicitMidpoint_eq_implicit_then_explicit_euler`, `trapCoordShift`,
    `trapezoidal_conjugate_implicitMidpoint`, `trapezoidal_rkStep_conjugate_implicitMidpoint`.
  - Section 4.5 (L893), Appendix B (L1608–1612) & Appendix D (L1744):
    `stifflyAccurate_pos_mem_admissible`, `stifflyAccurate_potential_lt_top`,
    `implicitMidpoint_violates_admissible_stage`, `erratum_friction_missing_h_inv_mass`,
    `bdf2_harmonic_no_unit_root`.

## Formalization Notes

- `main.tex:570` writes $b^\top C + A^\top d = b d^\top$ instead of $B C + A^\top D = b d^\top$
  (`B = diag(b), D = diag(d)`), witnessed by `not_paperPRKSymplectic_eq_isSymplectic`.
- `main.tex:893` writes $w_{n+1} = v_n - h m^{-1} \nabla P(x_{n+1}) + g_{n+1}$, omitting the factor
  $h m^{-1}$ multiplying $g_{n+1}$ required by Algorithm 1 line 2 (`main.tex:905`), witnessed by
  `erratum_friction_missing_h_inv_mass`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_08094

open scoped Topology Matrix
open ButcherTableau NumericalAnalysis Filter

/-! ### 1. Störmer–Verlet Hamiltonian Realization and PRK Symplectic Criterion Erratum -/

section StormerVerletAndPRKErratum

/-- For the trapezoidal tableau `outerThetaTableau (1 / 2)`, its Cooper–Sanz-Serna symplectic
adjoint agrees entrywise in matrix and weights with `lobattoIIIBTwoTableau`, and `stormerVerletPRK`
is symplectic. -/
theorem symplecticAdjoint_outerThetaTableau_half_eq :
    ((symplecticAdjoint (outerThetaTableau (1 / 2))).matrix = lobattoIIIBTwoTableau.matrix ∧
      (symplecticAdjoint (outerThetaTableau (1 / 2))).weights = lobattoIIIBTwoTableau.weights) ∧
      stormerVerletPRK.IsSymplectic := by
  refine ⟨⟨?_, ?_⟩, stormerVerletPRK_isSymplectic⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [symplecticAdjoint_matrix_apply, lobattoIIIBTwoTableau_matrix_zero,
        lobattoIIIBTwoTableau_matrix_one] <;> norm_num
  · ext i
    fin_cases i
    · simp [symplecticAdjoint_weights_apply, outerThetaTableau_weights_zero,
        lobattoIIIBTwoTableau_weights]; norm_num
    · simp [symplecticAdjoint_weights_apply, outerThetaTableau_weights_one,
        lobattoIIIBTwoTableau_weights]

/-- Störmer–Verlet kick-drift-kick Hamiltonian realization (`main.tex:527, 573`):
`stormerVerletPRK` stages satisfy `IsStageSolution (hamiltonianVecField Minv gradP) h (x₀, p₀) Y`
iff `Y 0 = (x₀, pHalf)` and `Y 1 = (x₁, pHalf)` where `pHalf = p₀ - (h / 2) • gradP x₀` and
`x₁ = x₀ + h • Minv pHalf`, and the resulting step output is `(x₁, pHalf - (h / 2) • gradP x₁)`. -/
theorem stormerVerletPRK_hamiltonian_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Minv : E →L[ℝ] E) (gradP : E → E) (h : ℝ) (x₀ p₀ : E)
    (Y : Fin 2 → E × E) :
    (stormerVerletPRK.IsStageSolution (hamiltonianVecField Minv gradP) h (x₀, p₀) Y ↔
      let pHalf := p₀ - (h / 2) • gradP x₀
      let x₁ := x₀ + h • Minv pHalf
      Y 0 = (x₀, pHalf) ∧ Y 1 = (x₁, pHalf)) ∧
    (stormerVerletPRK.IsStageSolution (hamiltonianVecField Minv gradP) h (x₀, p₀) Y →
      let pHalf := p₀ - (h / 2) • gradP x₀
      let x₁ := x₀ + h • Minv pHalf
      stormerVerletPRK.stageOut (hamiltonianVecField Minv gradP) h (x₀, p₀) Y =
        (x₁, pHalf - (h / 2) • gradP x₁)) := by
  have hiff : stormerVerletPRK.IsStageSolution (hamiltonianVecField Minv gradP) h (x₀, p₀) Y ↔
      let pHalf := p₀ - (h / 2) • gradP x₀
      let x₁ := x₀ + h • Minv pHalf
      Y 0 = (x₀, pHalf) ∧ Y 1 = (x₁, pHalf) := by
    rw [PartitionedButcherTableau.isStageSolution_iff, Fin.forall_fin_two]
    simp only [Prod.ext_iff, PartitionedButcherTableau.stageMap_fst,
      PartitionedButcherTableau.stageMap_snd, Fin.sum_univ_two, Fin.isValue, stormerVerletPRK_pos,
      stormerVerletPRK_mom, outerThetaTableau_matrix_zero_zero, outerThetaTableau_matrix_zero_one,
      outerThetaTableau_matrix_one_zero, outerThetaTableau_matrix_one_one,
      lobattoIIIBTwoTableau_matrix_zero, lobattoIIIBTwoTableau_matrix_one,
      hamiltonianVecField_def, zero_smul, add_zero, smul_zero]
    constructor
    · rintro ⟨⟨hx0, hp0⟩, ⟨hx1, hp1⟩⟩
      have hy01 : (Y 0).1 = x₀ := hx0
      have hy02 : (Y 0).2 = p₀ - (h / 2) • gradP x₀ := by
        rw [hp0, hy01]; module
      have hy12 : (Y 1).2 = p₀ - (h / 2) • gradP x₀ := by
        rw [hp1, hy01]; module
      have hy11 : (Y 1).1 = x₀ + h • Minv (p₀ - (h / 2) • gradP x₀) := by
        rw [hx1, hy02, hy12]; module
      exact ⟨⟨hy01, hy02⟩, ⟨hy11, hy12⟩⟩
    · rintro ⟨⟨hy01, hy02⟩, ⟨hy11, hy12⟩⟩
      refine ⟨⟨hy01, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [hy01, hy02]; module
      · rw [hy11, hy02, hy12]; module
      · rw [hy01, hy12]; module
  refine ⟨hiff, fun hY ↦ ?_⟩
  obtain ⟨hY0, hY1⟩ := hiff.mp hY
  dsimp only at hY0 hY1 ⊢
  ext
  · simp only [PartitionedButcherTableau.stageOut_fst, Fin.sum_univ_two, Fin.isValue,
      stormerVerletPRK_pos, outerThetaTableau_weights_zero, outerThetaTableau_weights_one,
      hamiltonianVecField_def, hY0, hY1]
    module
  · simp only [PartitionedButcherTableau.stageOut_snd, Fin.sum_univ_two, Fin.isValue,
      stormerVerletPRK_mom, lobattoIIIBTwoTableau_weights, hamiltonianVecField_def, hY0, hY1]
    module

/-- Erratum witness for `main.tex:570`: a 2-stage partitioned Runge–Kutta tableau with equal
weights `b = d = (1/2, 1/2)` and `A = C = diag(1/2, 1/2)` satisfies the vector-matrix equation
`bᵀ C + Aᵀ d = b dᵀ` (summed against `(1, 1)`), yet fails `PartitionedButcherTableau.IsSymplectic`.
-/
theorem not_paperPRKSymplectic_eq_isSymplectic :
    let T : ButcherTableau 2 :=
      { nodes := ![1 / 2, 1 / 2], matrix := !![1 / 2, 0; 0, 1 / 2], weights := ![1 / 2, 1 / 2] }
    let P : PartitionedButcherTableau 2 := ⟨T, T⟩
    (∀ i : Fin 2, P.pos.weights i = P.mom.weights i) ∧
      (∀ j : Fin 2, (∑ i : Fin 2, P.pos.weights i * P.mom.matrix i j) +
          (∑ i : Fin 2, P.pos.matrix j i * P.mom.weights i) =
        P.pos.weights j * ∑ i : Fin 2, P.mom.weights i) ∧
      ¬ P.IsSymplectic := by
  intro T P
  refine ⟨fun _ ↦ rfl, fun j ↦ ?_, fun ⟨_, hsym⟩ ↦ ?_⟩
  · fin_cases j <;> simp [P, T, Fin.sum_univ_two] <;> norm_num
  · have h01 := hsym 0 1
    simp [P, T] at h01

end StormerVerletAndPRKErratum

/-! ### 2. Symplectic DIRK Decomposition into Implicit Midpoint Composition -/

section SymplecticDIRK

/-- Structural entry identities for any symplectic diagonally implicit Runge–Kutta tableau
(`main.tex:562–563`): on nonzero-weight rows/columns, `a_{ii} = b_i / 2` and `a_{ji} = b_i` for
`i < j`. -/
theorem symplectic_dirk_diag_and_lower {s : ℕ} {T : ButcherTableau s}
    (hDI : T.IsDiagonallyImplicit) (hSym : T.IsSymplecticTableau) :
    (∀ i : Fin s, T.weights i ≠ 0 → T.matrix i i = T.weights i / 2) ∧
      (∀ i j : Fin s, i < j → T.weights j ≠ 0 → T.matrix j i = T.weights i) := by
  rw [isDiagonallyImplicit_iff] at hDI
  rw [isSymplecticTableau_iff_forall] at hSym
  refine ⟨fun i hi ↦ ?_, fun i j hij hj ↦ ?_⟩
  · have hii := hSym i i
    apply mul_left_cancel₀ hi
    linarith
  · have hij0 : T.matrix i j = 0 := hDI i j hij
    have hsij := hSym i j
    rw [hij0, mul_zero, zero_add, sub_eq_zero] at hsij
    apply mul_left_cancel₀ hj
    linarith

/-- Running state sequence `z_k = z₀ + h • ∑_{j < k} b_j • f(Y_j)` obtained by executing
sequential implicit midpoint steps of step sizes `b_j * h` with stages `Y_j`. -/
def midpointChainStates {E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℕ}
    (b : Fin s → ℝ) (f : E → E) (h : ℝ) (z₀ : E) (Y : Fin s → E) : ℕ → E
  | 0 => z₀
  | k + 1 =>
    if hk : k < s then
      implicitMidpointTableau.stageOut f (b ⟨k, hk⟩ * h)
        (midpointChainStates b f h z₀ Y k) (fun _ ↦ Y ⟨k, hk⟩)
    else midpointChainStates b f h z₀ Y k

lemma midpointChainStates_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℕ}
    (b : Fin s → ℝ) (f : E → E) (h : ℝ) (z₀ : E) (Y : Fin s → E) :
    midpointChainStates b f h z₀ Y 0 = z₀ := by rw [midpointChainStates]

lemma midpointChainStates_succ_of_lt {E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℕ}
    (b : Fin s → ℝ) (f : E → E) (h : ℝ) (z₀ : E) (Y : Fin s → E) {k : ℕ} (hk : k < s) :
    midpointChainStates b f h z₀ Y (k + 1) =
      implicitMidpointTableau.stageOut f (b ⟨k, hk⟩ * h)
        (midpointChainStates b f h z₀ Y k) (fun _ ↦ Y ⟨k, hk⟩) := by
  rw [midpointChainStates]
  split_ifs
  rfl

private lemma midpointChainStates_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℕ}
    (b : Fin s → ℝ) (f : E → E) (h : ℝ) (z₀ : E) (Y : Fin s → E) {k : ℕ} (hk : k ≤ s) :
    midpointChainStates b f h z₀ Y k =
      z₀ + h • ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < k), b j • f (Y j) := by
  induction k with
  | zero => simp [midpointChainStates_zero]
  | succ m ih =>
    have hm : m < s := hk
    rw [midpointChainStates_succ_of_lt b f h z₀ Y hm, ih hm.le, stageOut_apply,
      Fin.sum_univ_one, implicitMidpointTableau_weights_apply, one_smul]
    have hsplit : Finset.univ.filter (fun j : Fin s ↦ j.1 < m + 1) =
        insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin s ↦ j.1 < m)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      omega
    have hnotin : (⟨m, hm⟩ : Fin s) ∉ Finset.univ.filter (fun j : Fin s ↦ j.1 < m) := by
      simp
    rw [hsplit, Finset.sum_insert hnotin, smul_add]
    module

/-- **Symplectic DIRK Equivalence with Implicit Midpoint Composition** (`main.tex:562–563`):
for any diagonally implicit symplectic tableau `T` with nonzero weights `b_i ≠ 0`, `Y` is a stage
solution of `T` iff each `Y i` is the implicit midpoint stage from the running state
`midpointChainStates T.weights f h z₀ Y i.1` with step size `T.weights i * h`, and `T.stageOut`
equals the final composed state `midpointChainStates T.weights f h z₀ Y s`. -/
theorem symplectic_dirk_eq_midpoint_comp {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {T : ButcherTableau s} (hDI : T.IsDiagonallyImplicit) (hSym : T.IsSymplecticTableau)
    (hb : ∀ i : Fin s, T.weights i ≠ 0) (f : E → E) (h : ℝ) (z₀ : E) (Y : Fin s → E) :
    (T.IsStageSolution f h z₀ Y ↔
      ∀ i : Fin s, implicitMidpointTableau.IsStageSolution f (T.weights i * h)
        (midpointChainStates T.weights f h z₀ Y i.1) (fun _ ↦ Y i)) ∧
      T.stageOut f h z₀ Y = midpointChainStates T.weights f h z₀ Y s := by
  obtain ⟨hdiag, hlow⟩ := symplectic_dirk_diag_and_lower hDI hSym
  rw [isDiagonallyImplicit_iff] at hDI
  have hsum_eq : ∀ i : Fin s,
      z₀ + h • ∑ j : Fin s, T.matrix i j • f (Y j) =
        midpointChainStates T.weights f h z₀ Y i.1 +
          ((T.weights i * h) / 2) • f (Y i) := fun i ↦ by
    have hsplit : (∑ j : Fin s, T.matrix i j • f (Y j)) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < i.1), T.weights j • f (Y j)) +
          (T.weights i / 2) • f (Y i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin s ↦ j.1 < i.1)]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j < i := (Finset.mem_filter.mp hj).2
        rw [hlow j i hji (hb i)]
      · have hnot : Finset.univ.filter (fun j : Fin s ↦ ¬ j.1 < i.1) = {i} ∪
            Finset.univ.filter (fun j : Fin s ↦ i.1 < j.1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hnot, Finset.sum_union (by simp), Finset.sum_singleton, hdiag i (hb i)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ i.1 < j.1),
            T.matrix i j • f (Y j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
          rw [hDI i j (Finset.mem_filter.mp hj).2, zero_smul]
        rw [hzero, add_zero]
    rw [hsplit, smul_add, ← add_assoc, ← midpointChainStates_eq_sum T.weights f h z₀ Y i.isLt.le,
      smul_smul, show h * (T.weights i / 2) = T.weights i * h / 2 by ring]
  constructor
  · rw [isStageSolution_iff_forall]
    refine forall_congr' fun i ↦ ?_
    rw [hsum_eq i, isStageSolution_iff_forall, Fin.forall_fin_one]
    simp [smul_smul, div_eq_mul_inv, mul_assoc]
  · rw [midpointChainStates_eq_sum T.weights f h z₀ Y le_rfl, stageOut_apply]
    congr 2
    exact (Finset.sum_filter_of_ne fun i _ _ ↦ i.isLt).symm

/-- Unconditional `stageOut` factorization for arbitrary symplectic DIRK tableaus (even when some
weights vanish): `T.stageOut f h z₀ Y` equals `midpointChainStates T.weights f h z₀ Y' s` for
the modified stage tuple `Y' i = if T.weights i = 0 then z_i else Y i`, where every `i` satisfies
the implicit midpoint stage equation of size `T.weights i * h`. -/
theorem symplectic_dirk_stageOut_eq_midpoint_comp {s : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] {T : ButcherTableau s} (hDI : T.IsDiagonallyImplicit)
    (hSym : T.IsSymplecticTableau) (f : E → E) (h : ℝ) (z₀ : E) (Y : Fin s → E)
    (hY : T.IsStageSolution f h z₀ Y) :
    let Y' : Fin s → E := fun i ↦
      if T.weights i = 0 then midpointChainStates T.weights f h z₀ Y i.1 else Y i
    (∀ i : Fin s, implicitMidpointTableau.IsStageSolution f (T.weights i * h)
        (midpointChainStates T.weights f h z₀ Y' i.1) (fun _ ↦ Y' i)) ∧
      T.stageOut f h z₀ Y = midpointChainStates T.weights f h z₀ Y' s := by
  intro Y'
  obtain ⟨hdiag, hlow⟩ := symplectic_dirk_diag_and_lower hDI hSym
  rw [isDiagonallyImplicit_iff] at hDI
  have hchain_eq : ∀ k ≤ s, midpointChainStates T.weights f h z₀ Y' k =
      midpointChainStates T.weights f h z₀ Y k := fun k hk ↦ by
    rw [midpointChainStates_eq_sum _ _ _ _ _ hk, midpointChainStates_eq_sum _ _ _ _ _ hk]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : T.weights j = 0
    · simp [hj]
    · simp [Y', hj]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [hchain_eq i.1 i.isLt.le, isStageSolution_iff_forall, Fin.forall_fin_one]
    by_cases hi : T.weights i = 0
    · simp [Y', hi]
    · have hYi : Y' i = Y i := ite_eq_right_iff.mpr fun h0 ↦ (hi h0).elim
      rw [hYi]
      have hst := (isStageSolution_iff_forall.mp hY) i
      have hsplit : (∑ j : Fin s, T.matrix i j • f (Y j)) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < i.1), T.weights j • f (Y j)) +
            (T.weights i / 2) • f (Y i) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin s ↦ j.1 < i.1)]
        congr 1
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hlow j i (Finset.mem_filter.mp hj).2 hi]
        · have hnot : Finset.univ.filter (fun j : Fin s ↦ ¬ j.1 < i.1) = {i} ∪
              Finset.univ.filter (fun j : Fin s ↦ i.1 < j.1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_singleton, Fin.ext_iff]; omega
          rw [hnot, Finset.sum_union (by simp), Finset.sum_singleton, hdiag i hi]
          have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ i.1 < j.1),
              T.matrix i j • f (Y j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
            rw [hDI i j (Finset.mem_filter.mp hj).2, zero_smul]
          rw [hzero, add_zero]
      have hmid_rhs : midpointChainStates T.weights f h z₀ Y i.1 +
          (T.weights i * h) • (1 / 2 : ℝ) • f (Y i) = Y i := by
        calc
          midpointChainStates T.weights f h z₀ Y i.1 +
              (T.weights i * h) • (1 / 2 : ℝ) • f (Y i)
              = z₀ + h • ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ j.1 < i.1),
                  T.weights j • f (Y j) + h • (T.weights i / 2) • f (Y i) := by
                rw [midpointChainStates_eq_sum T.weights f h z₀ Y i.isLt.le, smul_smul, smul_smul]
                congr 2; ring
          _ = z₀ + h • ∑ j : Fin s, T.matrix i j • f (Y j) := by
                rw [hsplit, smul_add, add_assoc]
          _ = Y i := hst
      simpa [Fin.sum_univ_one] using hmid_rhs
  · rw [hchain_eq s le_rfl, midpointChainStates_eq_sum T.weights f h z₀ Y le_rfl, stageOut_apply]
    congr 2
    exact (Finset.sum_filter_of_ne fun i _ _ ↦ i.isLt).symm

end SymplecticDIRK

/-! ### 3. Midpoint Eigenvalues, Euler Permutations, and Conjugate Symplecticity -/

section MidpointAndConjugacy

/-- Upper-half-plane complex eigenvalue branch of `midpointMatrix h k m`. -/
def midpointEigenvaluePlus (h k m : ℝ) : ℂ :=
  let t := (midpointMatrix h k m).trace
  ((t : ℂ) + Complex.I * (Real.sqrt (4 - t ^ 2) : ℂ)) / 2

/-- Lower-half-plane complex eigenvalue branch of `midpointMatrix h k m`. -/
def midpointEigenvalueMinus (h k m : ℝ) : ℂ :=
  let t := (midpointMatrix h k m).trace
  ((t : ℂ) - Complex.I * (Real.sqrt (4 - t ^ 2) : ℂ)) / 2

private lemma aeval_charpoly_fin_two_complex' (Q : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    Polynomial.aeval z Q.charpoly = z ^ 2 - (Q.trace : ℂ) * z + (Q.det : ℂ) := by
  rw [Matrix.charpoly_fin_two]
  simp [Algebra.algebraMap_eq_smul_one]

/-- As `h → ∞` with `k > 0, m > 0`, both eigenvalue branches and all characteristic roots of
`midpointMatrix h k m` have unit modulus and converge uniformly to `-1` (`main.tex:777`). -/
theorem midpointMatrix_eigenvalues_tendsto_neg_one {k m : ℝ} (hm : 0 < m) (hk : 0 < k) :
    (∀ h : ℝ, ∀ z : ℂ, Polynomial.aeval z (midpointMatrix h k m).charpoly = 0 ↔
        z = midpointEigenvaluePlus h k m ∨ z = midpointEigenvalueMinus h k m) ∧
      (∀ h : ℝ, ‖midpointEigenvaluePlus h k m‖ = 1 ∧ ‖midpointEigenvalueMinus h k m‖ = 1) ∧
      Tendsto (fun h : ℝ ↦ midpointEigenvaluePlus h k m) atTop (𝓝 (-1)) ∧
      Tendsto (fun h : ℝ ↦ midpointEigenvalueMinus h k m) atTop (𝓝 (-1)) ∧
      (∀ ε > 0, ∀ᶠ h in atTop, ∀ z : ℂ,
        Polynomial.aeval z (midpointMatrix h k m).charpoly = 0 → ‖z - (-1)‖ < ε) := by
  obtain ⟨hall, htr_lim⟩ := midpointMatrix_stability hm hk
  have hiff : ∀ h : ℝ, ∀ z : ℂ, Polynomial.aeval z (midpointMatrix h k m).charpoly = 0 ↔
      z = midpointEigenvaluePlus h k m ∨ z = midpointEigenvalueMinus h k m := fun h z ↦ by
    obtain ⟨hdet, _, habs, _⟩ := hall h
    set t := (midpointMatrix h k m).trace
    have h4 : 0 ≤ 4 - t ^ 2 := by nlinarith [abs_le.mp habs]
    have hs2 : Real.sqrt (4 - t ^ 2) ^ 2 = 4 - t ^ 2 := Real.sq_sqrt h4
    rw [aeval_charpoly_fin_two_complex', hdet, Complex.ofReal_one]
    have hfac : z ^ 2 - (t : ℂ) * z + 1 =
        (z - midpointEigenvaluePlus h k m) * (z - midpointEigenvalueMinus h k m) := by
      simp only [midpointEigenvaluePlus, midpointEigenvalueMinus]
      have hts : (((t ^ 2 + Real.sqrt (4 - t ^ 2) ^ 2) / 4 : ℝ) : ℂ) = 1 := by
        have h1 : (t ^ 2 + Real.sqrt (4 - t ^ 2) ^ 2) / 4 = 1 := by linarith [hs2]
        rw [h1, Complex.ofReal_one]
      rw [← hts]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have hunit : ∀ h : ℝ, ‖midpointEigenvaluePlus h k m‖ = 1 ∧
      ‖midpointEigenvalueMinus h k m‖ = 1 := fun h ↦ by
    obtain ⟨hdet, _, habs, _⟩ := hall h
    have hu := (isStablySymplecticMatrix_iff_unit_roots hdet).mp habs
    exact ⟨hu _ ((hiff h _).mpr (Or.inl rfl)), hu _ ((hiff h _).mpr (Or.inr rfl))⟩
  have hsqrt : Tendsto (fun h : ℝ ↦ Real.sqrt (4 - (midpointMatrix h k m).trace ^ 2))
      atTop (𝓝 0) := by
    have h4 : Tendsto (fun h : ℝ ↦ 4 - (midpointMatrix h k m).trace ^ 2)
        atTop (𝓝 (4 - (-2 : ℝ) ^ 2)) := tendsto_const_nhds.sub (htr_lim.pow 2)
    rw [show (4 : ℝ) - (-2 : ℝ) ^ 2 = 0 by norm_num] at h4
    have hc := Real.continuous_sqrt.continuousAt.tendsto.comp h4
    rwa [Real.sqrt_zero] at hc
  have htC : Tendsto (fun h : ℝ ↦ ((midpointMatrix h k m).trace : ℂ)) atTop (𝓝 (-2)) := by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp htr_lim
    rwa [show Complex.ofReal (-2 : ℝ) = (-2 : ℂ) by norm_num] at hc
  have hsC : Tendsto (fun h : ℝ ↦ (Real.sqrt (4 - (midpointMatrix h k m).trace ^ 2) : ℂ))
      atTop (𝓝 0) := by
    have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hsqrt
    rwa [Complex.ofReal_zero] at hc
  have hp_lim : Tendsto (fun h : ℝ ↦ midpointEigenvaluePlus h k m) atTop (𝓝 (-1)) := by
    have ht := (htC.add (hsC.const_mul Complex.I)).div_const (2 : ℂ)
    rwa [mul_zero, add_zero, show (-2 : ℂ) / 2 = -1 by norm_num] at ht
  have hm_lim : Tendsto (fun h : ℝ ↦ midpointEigenvalueMinus h k m) atTop (𝓝 (-1)) := by
    have ht := (htC.sub (hsC.const_mul Complex.I)).div_const (2 : ℂ)
    rwa [mul_zero, sub_zero, show (-2 : ℂ) / 2 = -1 by norm_num] at ht
  refine ⟨hiff, hunit, hp_lim, hm_lim, fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hp_lim ε hε, Metric.tendsto_nhds.mp hm_lim ε hε]
    with h hp hm z hz
  rcases (hiff h z).mp hz with rfl | rfl
  · simpa [dist_eq_norm] using hp
  · simpa [dist_eq_norm] using hm

/-- Trapezoidal rule equals explicit Euler (`h / 2`) followed by implicit Euler (`h / 2`)
(`main.tex:1616`). -/
theorem trapezoidal_eq_explicit_then_implicit_euler {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (z₀ : E) (Y : Fin 2 → E) :
    ((outerThetaTableau (1 / 2)).IsStageSolution f h z₀ Y ↔
      Y 0 = z₀ ∧
        backwardEulerTableau.IsStageSolution f (h / 2)
          (forwardEulerTableau.stageOut f (h / 2) z₀ (fun _ ↦ z₀)) (fun _ ↦ Y 1)) ∧
    ((outerThetaTableau (1 / 2)).IsStageSolution f h z₀ Y →
      (outerThetaTableau (1 / 2)).stageOut f h z₀ Y = Y 1) := by
  have hiff : (outerThetaTableau (1 / 2)).IsStageSolution f h z₀ Y ↔
      Y 0 = z₀ ∧
        backwardEulerTableau.IsStageSolution f (h / 2)
          (forwardEulerTableau.stageOut f (h / 2) z₀ (fun _ ↦ z₀)) (fun _ ↦ Y 1) := by
    rw [isStageSolution_iff_forall, Fin.forall_fin_two, isStageSolution_iff_forall,
      Fin.forall_fin_one]
    simp only [Fin.isValue, Fin.sum_univ_two, Fin.sum_univ_one,
      outerThetaTableau_matrix_zero_zero, outerThetaTableau_matrix_zero_one,
      outerThetaTableau_matrix_one_zero, outerThetaTableau_matrix_one_one,
      backwardEulerTableau_matrix_apply, stageOut_apply, forwardEulerTableau_weights_apply,
      zero_smul, add_zero, smul_zero, one_smul, smul_add, smul_smul]
    have hmul : h * (1 - (1 / 2 : ℝ)) = h / 2 := by ring
    have hmul' : h * (1 / 2 : ℝ) = h / 2 := by ring
    rw [hmul, hmul']
    constructor
    · rintro ⟨hy0, hy1⟩
      refine ⟨hy0.symm, ?_⟩
      rw [← hy0] at hy1
      simpa [add_assoc] using hy1
    · rintro ⟨hy0, hy1⟩
      refine ⟨hy0.symm, ?_⟩
      rw [hy0]
      simpa [add_assoc] using hy1
  exact ⟨hiff, fun hY ↦
    stageOut_eq_last_of_isStageSolution (outerThetaTableau_isStifflyAccurate (1 / 2)) hY⟩

/-- Implicit midpoint equals implicit Euler (`h / 2`) followed by explicit Euler (`h / 2`)
(`main.tex:1616`). -/
theorem implicitMidpoint_eq_implicit_then_explicit_euler {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (z₀ : E) (Y : Fin 1 → E) :
    (implicitMidpointTableau.IsStageSolution f h z₀ Y ↔
        backwardEulerTableau.IsStageSolution f (h / 2) z₀ Y) ∧
      (implicitMidpointTableau.IsStageSolution f h z₀ Y →
        implicitMidpointTableau.stageOut f h z₀ Y =
          forwardEulerTableau.stageOut f (h / 2) (Y 0) (fun _ ↦ Y 0)) := by
  have hiff : implicitMidpointTableau.IsStageSolution f h z₀ Y ↔
      backwardEulerTableau.IsStageSolution f (h / 2) z₀ Y := by
    rw [isStageSolution_iff_forall, isStageSolution_iff_forall]
    refine forall_congr' fun i ↦ ?_
    simp [smul_smul, div_eq_mul_inv]
  refine ⟨hiff, fun hY ↦ ?_⟩
  have hst := (isStageSolution_iff_forall.mp hY) 0
  simp only [Fin.sum_univ_one, implicitMidpointTableau_matrix_apply, smul_smul] at hst
  simp only [stageOut_apply, Fin.sum_univ_one, implicitMidpointTableau_weights_apply,
    forwardEulerTableau_weights_apply, one_smul]
  calc
    z₀ + h • f (Y 0) = (z₀ + (h * (1 / 2)) • f (Y 0)) + (h / 2) • f (Y 0) := by module
    _ = Y 0 + (h / 2) • f (Y 0) := by rw [hst]

/-- Explicit phase-space coordinate change `z ↦ z - (h / 2) • f z` conjugating the trapezoidal
rule to implicit midpoint (`main.tex:1615`). -/
def trapCoordShift {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → E) (h : ℝ) (z : E) : E :=
  z - (h / 2) • f z

lemma trapCoordShift_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (z : E) :
    trapCoordShift f h z = z - (h / 2) • f z := by rw [trapCoordShift]

/-- **Conjugate Symplecticity (Unconditional Stage Form)** (`main.tex:1615`): every trapezoidal
step `(z₀, z₁)` transforms under `trapCoordShift f h` to an implicit midpoint step
`(trapCoordShift f h z₀, trapCoordShift f h z₁)` with internal stage `z₀`. -/
theorem trapezoidal_conjugate_implicitMidpoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (h : ℝ) (z₀ : E) (Y : Fin 2 → E)
    (hY : (outerThetaTableau (1 / 2)).IsStageSolution f h z₀ Y) :
    let z₁ := (outerThetaTableau (1 / 2)).stageOut f h z₀ Y
    implicitMidpointTableau.IsStageSolution f h (trapCoordShift f h z₀) (fun _ ↦ z₀) ∧
      implicitMidpointTableau.stageOut f h (trapCoordShift f h z₀) (fun _ ↦ z₀) =
        trapCoordShift f h z₁ := by
  intro z₁
  have hz₁_eq : z₁ = Y 1 :=
    stageOut_eq_last_of_isStageSolution (outerThetaTableau_isStifflyAccurate (1 / 2)) hY
  have htr := (trapezoidal_eq_explicit_then_implicit_euler f h z₀ Y).1.mp hY
  have hbe := (isStageSolution_iff_forall.mp htr.2) 0
  simp only [Fin.sum_univ_one, backwardEulerTableau_matrix_apply, one_smul, stageOut_apply,
    forwardEulerTableau_weights_apply] at hbe
  refine ⟨?_, ?_⟩
  · rw [isStageSolution_iff_forall, Fin.forall_fin_one]
    simp only [Fin.sum_univ_one, implicitMidpointTableau_matrix_apply, trapCoordShift_def]
    module
  · have hsub : Y 1 - (h / 2) • f (Y 1) = z₀ + (h / 2) • f z₀ :=
      (eq_sub_of_add_eq hbe).symm
    rw [stageOut_apply, Fin.sum_univ_one, implicitMidpointTableau_weights_apply, one_smul,
      trapCoordShift_def, trapCoordShift_def, hz₁_eq, hsub]
    module

/-- **Conjugate Symplecticity (Banach Diffeomorphism Form)** (`main.tex:1615`): under the
contraction step bound `|h / 2| * L ≤ θ < 1` on a Banach space `E`, `Φ_trap = Ψ ∘ Φ_mid ∘ Ψ⁻¹`
where `Ψ` is the `(h / 2)`-backward Euler map and `Ψ⁻¹ = trapCoordShift f h`. -/
theorem trapezoidal_rkStep_conjugate_implicitMidpoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {L θ h : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * (outerThetaTableau (1 / 2)).rowSumNorm * L ≤ θ) (z₀ : E) :
    have hh_mid : |h| * implicitMidpointTableau.rowSumNorm * L ≤ θ := by
      have hrs : implicitMidpointTableau.rowSumNorm ≤ (outerThetaTableau (1 / 2)).rowSumNorm := by
        rw [implicitMidpointTableau_rowSumNorm, ButcherTableau.rowSumNorm_def]
        have hle : (1 / 2 : NNReal) ≤ Finset.univ.sup fun i : Fin 2 ↦
            ∑ j : Fin 2, ‖(outerThetaTableau (1 / 2)).matrix i j‖₊ := by
          refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (1 : Fin 2)))
          norm_num [Fin.sum_univ_two]
        exact_mod_cast hle
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs (abs_nonneg h)) hL).trans hh
    have hh_be : |h / 2| * backwardEulerTableau.rowSumNorm * L ≤ θ := by
      have h2abs : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
      rw [backwardEulerTableau_rowSumNorm, mul_one, abs_div, h2abs, div_mul_eq_mul_div]
      have hhalf : |h| * L / 2 ≤ |h| * L := half_le_self (mul_nonneg (abs_nonneg h) hL)
      have hrs1 : 1 ≤ (outerThetaTableau (1 / 2)).rowSumNorm := by
        rw [ButcherTableau.rowSumNorm_def]
        have hle : (1 : NNReal) ≤ Finset.univ.sup fun i : Fin 2 ↦
            ∑ j : Fin 2, ‖(outerThetaTableau (1 / 2)).matrix i j‖₊ := by
          refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (1 : Fin 2)))
          norm_num [Fin.sum_univ_two]
        exact_mod_cast hle
      exact hhalf.trans ((mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (abs_nonneg h) hrs1) hL).trans hh)
    let Φ_trap := (outerThetaTableau (1 / 2)).rkStep hf hL hθ hh
    let Φ_mid := implicitMidpointTableau.rkStep hf hL hθ hh_mid
    let Ψ := backwardEulerTableau.rkStep hf hL hθ hh_be
    Function.LeftInverse (trapCoordShift f h) Ψ ∧
      Function.RightInverse (trapCoordShift f h) Ψ ∧
      trapCoordShift f h (Φ_trap z₀) = Φ_mid (trapCoordShift f h z₀) ∧
      Φ_trap z₀ = Ψ (Φ_mid (trapCoordShift f h z₀)) := by
  intro hh_mid hh_be Φ_trap Φ_mid Ψ
  have hΨ_inv : ∀ w : E, Ψ w = backwardEulerTableau.stages hf hL hθ hh_be w 0 := fun w ↦
    stageOut_eq_last_of_isStageSolution backwardEulerTableau_isStifflyAccurate
      (backwardEulerTableau.isStageSolution_stages hf hL hθ hh_be w)
  have hleft : Function.LeftInverse (trapCoordShift f h) Ψ := fun w ↦ by
    have hst := (isStageSolution_iff_forall.mp
      (backwardEulerTableau.isStageSolution_stages hf hL hθ hh_be w)) 0
    simp only [Fin.sum_univ_one, backwardEulerTableau_matrix_apply, one_smul] at hst
    rw [hΨ_inv, trapCoordShift_def]
    nth_rw 1 [← hst]
    abel
  have hright : Function.RightInverse (trapCoordShift f h) Ψ := fun z ↦ by
    have hsol : backwardEulerTableau.IsStageSolution f (h / 2)
        (trapCoordShift f h z) (fun _ ↦ z) := by
      rw [isStageSolution_iff_forall, Fin.forall_fin_one]
      simp [trapCoordShift_def]
    have heq := backwardEulerTableau.eq_stages_of_isStageSolution hf hL hθ hh_be hsol
    rw [hΨ_inv, ← heq]
  have hconj : trapCoordShift f h (Φ_trap z₀) = Φ_mid (trapCoordShift f h z₀) := by
    have htr := trapezoidal_conjugate_implicitMidpoint f h z₀
      ((outerThetaTableau (1 / 2)).stages hf hL hθ hh z₀)
      ((outerThetaTableau (1 / 2)).isStageSolution_stages hf hL hθ hh z₀)
    have huniq := implicitMidpointTableau.eq_stages_of_isStageSolution hf hL hθ hh_mid htr.1
    simp only [Φ_trap, Φ_mid, rkStep_def]
    calc
      trapCoordShift f h ((outerThetaTableau (1 / 2)).stageOut f h z₀
          ((outerThetaTableau (1 / 2)).stages hf hL hθ hh z₀))
          = implicitMidpointTableau.stageOut f h (trapCoordShift f h z₀) (fun _ ↦ z₀) :=
            htr.2.symm
      _ = implicitMidpointTableau.stageOut f h (trapCoordShift f h z₀)
            (implicitMidpointTableau.stages hf hL hθ hh_mid (trapCoordShift f h z₀)) := by
            congr 1
  exact ⟨hleft, hright, hconj, by rw [← hconj, hright]⟩

end MidpointAndConjugacy

/-! ### 4. Stiffly Accurate Admissibility, Friction Erratum, and BDF2 Obstruction -/

section AdmissibilityFrictionAndMultistep

/-- Stiffly accurate `(s + 1)`-stage Runge–Kutta methods preserve any positional admissibility
constraint `C : Set P` satisfied by all internal stages (`main.tex:1608–1610`). -/
theorem stifflyAccurate_pos_mem_admissible {s : ℕ} {P Q : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup Q] [Module ℝ Q] {T : ButcherTableau (s + 1)} (hSA : T.IsStifflyAccurate)
    (C : Set P) (F : P × Q → P × Q) (h : ℝ) (z₀ : P × Q) (Y : Fin (s + 1) → P × Q)
    (hY : T.IsStageSolution F h z₀ Y) (hC : ∀ i : Fin (s + 1), (Y i).1 ∈ C) :
    (T.stageOut F h z₀ Y).1 ∈ C := by
  rw [stageOut_eq_last_of_isStageSolution hSA hY]
  exact hC (Fin.last s)

/-- Stiffly accurate `(s + 1)`-stage Runge–Kutta methods ensure `P(x_{n+1}) < ⊤` whenever all
internal stages satisfy `P((Y i).1) < ⊤` (`main.tex:1610`). -/
theorem stifflyAccurate_potential_lt_top {s : ℕ} {P Q : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup Q] [Module ℝ Q] {T : ButcherTableau (s + 1)} (hSA : T.IsStifflyAccurate)
    (Ppot : P → EReal) (F : P × Q → P × Q) (h : ℝ) (z₀ : P × Q) (Y : Fin (s + 1) → P × Q)
    (hY : T.IsStageSolution F h z₀ Y) (hP : ∀ i : Fin (s + 1), Ppot (Y i).1 < ⊤) :
    Ppot (T.stageOut F h z₀ Y).1 < ⊤ :=
  stifflyAccurate_pos_mem_admissible hSA {x | Ppot x < ⊤} F h z₀ Y hY hP

/-- Explicit unit-disk counterexample showing implicit midpoint is not stiffly accurate and can
exit an admissible disk even when both the initial position and internal stage lie inside it
(`main.tex:1611–1612`): on `V = EuclideanSpace ℝ (Fin 2)` with `admissible = {x | ‖x‖ ≤ 1}` and
smooth harmonic Hamiltonian `F = hamiltonianVecField id id`, `x₀ = (-1/2, 0)` and stage
`Y₀.1 = (1/2, 0)` both lie strictly inside `admissible`, yet `x₁ = (3/2, 0)` exits it. -/
theorem implicitMidpoint_violates_admissible_stage :
    let V := EuclideanSpace ℝ (Fin 2)
    let admissible : Set V := {x | ‖x‖ ≤ 1}
    let F := hamiltonianVecField (ContinuousLinearMap.id ℝ V) id
    let x₀ : V := WithLp.toLp 2 (![-(1 / 2 : ℝ), 0] : Fin 2 → ℝ)
    let p₀ : V := WithLp.toLp 2 (![(3 / 2 : ℝ), 0] : Fin 2 → ℝ)
    let Y₀ : V × V :=
      (WithLp.toLp 2 (![(1 / 2 : ℝ), 0] : Fin 2 → ℝ), WithLp.toLp 2 (![(1 : ℝ), 0] : Fin 2 → ℝ))
    ¬ implicitMidpointTableau.IsStifflyAccurate ∧
      ‖x₀‖ = 1 / 2 ∧ x₀ ∈ admissible ∧ ‖Y₀.1‖ = 1 / 2 ∧ Y₀.1 ∈ admissible ∧
      implicitMidpointTableau.IsStageSolution F 2 (x₀, p₀) (fun _ ↦ Y₀) ∧
      ‖(implicitMidpointTableau.stageOut F 2 (x₀, p₀) (fun _ ↦ Y₀)).1‖ = 3 / 2 ∧
      (implicitMidpointTableau.stageOut F 2 (x₀, p₀) (fun _ ↦ Y₀)).1 ∉ admissible := by
  intro V admissible F x₀ p₀ Y₀
  have hnorm_x₀ : ‖x₀‖ = 1 / 2 := by
    have hsq : ‖x₀‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [x₀]
    nlinarith [norm_nonneg x₀]
  have hnorm_y₀ : ‖Y₀.1‖ = 1 / 2 := by
    have hsq : ‖Y₀.1‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [Y₀]
    nlinarith [norm_nonneg Y₀.1]
  have hstage : implicitMidpointTableau.IsStageSolution F 2 (x₀, p₀) (fun _ ↦ Y₀) := by
    rw [isStageSolution_iff_forall, Fin.forall_fin_one]
    simp only [Fin.sum_univ_one, implicitMidpointTableau_matrix_apply, F]
    dsimp only [V] at *
    ext i <;> fin_cases i <;> simp [x₀, p₀, Y₀, PiLp.add_apply, PiLp.neg_apply] <;> norm_num
  have hnorm_out : ‖(implicitMidpointTableau.stageOut F 2 (x₀, p₀) (fun _ ↦ Y₀)).1‖ = 3 / 2 := by
    have hsq : ‖(implicitMidpointTableau.stageOut F 2 (x₀, p₀) (fun _ ↦ Y₀)).1‖ ^ 2 =
        (3 / 2 : ℝ) ^ 2 := by
      dsimp only [V, F, x₀, Y₀]
      simp only [stageOut_apply, Fin.sum_univ_one, implicitMidpointTableau_weights_apply, one_smul,
        hamiltonianVecField_apply, ContinuousLinearMap.id_apply, id_eq, Prod.fst_add,
        Prod.smul_fst]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
      norm_num
    nlinarith [norm_nonneg (implicitMidpointTableau.stageOut F 2 (x₀, p₀) (fun _ ↦ Y₀)).1]
  refine ⟨not_implicitMidpointTableau_isStifflyAccurate, hnorm_x₀, ?_, hnorm_y₀, ?_, hstage,
    hnorm_out, ?_⟩
  · change ‖x₀‖ ≤ 1; linarith
  · change ‖Y₀.1‖ ≤ 1; linarith
  · change ¬ ‖(implicitMidpointTableau.stageOut F 2 (x₀, p₀) (fun _ ↦ Y₀)).1‖ ≤ 1; linarith

/-- Erratum witness for `main.tex:893` vs Algorithm 1 line 2 (`main.tex:905`): on a 1D free
particle with mass `m = 2`, time step `h = 1`, zero potential `P = 0`, unit Rayleigh damping
`μ = 1, Λ = id`, and `(x₀, v₀) = (0, 1)`, the optimization first-order optimality condition
(`fderiv_frictionOptObjective_eq_zero_iff`) gives `w₁ = 2 / 3`, whereas `w₁ = v₀ + g₁` (omitting
`h m⁻¹` on `g₁`) gives `w₁ = 1 / 2 ≠ 2 / 3`. -/
theorem erratum_friction_missing_h_inv_mass :
    let m : ℝ := 2
    let h : ℝ := 1
    let M : ℝ →L[ℝ] ℝ := m • ContinuousLinearMap.id ℝ ℝ
    let Λ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let Pn := frictionPotential Λ 1 h 0
    let wOpt : ℝ := 2 / 3
    let wPaper : ℝ := 1 / 2
    let xOpt : ℝ := h * wOpt
    fderiv ℝ (frictionOptObjective M (fun _ ↦ 0) Pn h 0 1) xOpt = 0 ∧
      m * (wOpt - 1) = -h * (0 + (xOpt / h)) ∧
      wPaper = 1 + (-(wPaper)) ∧
      wOpt ≠ wPaper := by
  intro m h M Λ Pn wOpt wPaper xOpt
  have hxOpt : xOpt = 2 / 3 := by norm_num [xOpt, wOpt, h]
  have hPn : HasFDerivAt Pn (innerSL ℝ ((1 : ℝ) • Λ ((1 / h) • (xOpt - 0)))) xOpt :=
    hasFDerivAt_frictionPotential Λ (fun u w ↦ by dsimp only [Λ]; simp [mul_comm]) 1
      one_ne_zero 0 xOpt
  have hP0 : HasFDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (innerSL ℝ (0 : ℝ)) xOpt := by
    convert hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) xOpt using 1
    ext; simp
  have hf := (fderiv_frictionOptObjective_eq_zero_iff M (fun u w ↦ by
    dsimp only [M]; simp; ring) (fun _ ↦ 0) Pn one_ne_zero 0 1 xOpt 0
    ((1 : ℝ) • Λ ((1 / h) • (xOpt - 0))) hP0 hPn).mpr (by
      simp only [M, Λ, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, one_div, inv_one,
        sub_zero, zero_add]
      norm_num [hxOpt, m, h])
  exact ⟨hf, by norm_num [m, h, xOpt, wOpt], by norm_num [wPaper], by norm_num [wOpt, wPaper]⟩

/-- Imaginary-axis non-symplectic obstruction for BDF2 (`main.tex:1744` linearized case):
for every nonzero step size `h ≠ 0`, the BDF2 harmonic characteristic equation
`(1 - (2/3) i h) ζ² - (4/3) ζ + 1/3 = 0` has **no** unit-modulus root `‖ζ‖ = 1` (indeed
every root satisfies `‖ζ‖ ≠ 1`), so no linearly symplectic one-step matrix can reproduce BDF2's
harmonic-oscillator spectrum at any nonzero step size. -/
theorem bdf2_harmonic_no_unit_root {h : ℝ} (hh : h ≠ 0) (ζ : ℂ)
    (hchar : (1 - (2 / 3 : ℂ) * Complex.I * h) * ζ ^ 2 - (4 / 3 : ℂ) * ζ + 1 / 3 = 0) :
    ‖ζ‖ ≠ 1 := by
  intro hunit
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit]; exact one_ne_zero)
  have hnsq : Complex.normSq ζ = 1 := by
    rw [Complex.normSq_eq_norm_sq, hunit, one_pow]
  have hinv : ζ⁻¹ = star ζ := by
    rw [Complex.inv_def, hnsq, inv_one, Complex.ofReal_one, mul_one, Complex.star_def]
  have hdiv : 1 - (4 / 3 : ℂ) * ζ⁻¹ + (1 / 3 : ℂ) * (ζ⁻¹) ^ 2 = (2 / 3 : ℂ) * Complex.I * h := by
    have hpow2 : ζ ^ 2 ≠ 0 := pow_ne_zero 2 hζ0
    apply mul_right_cancel₀ hpow2
    have h1 : (1 - (4 / 3 : ℂ) * ζ⁻¹ + (1 / 3 : ℂ) * (ζ⁻¹) ^ 2) * ζ ^ 2 =
        ζ ^ 2 - (4 / 3 : ℂ) * ζ + 1 / 3 := by field_simp [hζ0]
    have h2 : (2 / 3 : ℂ) * Complex.I * h * ζ ^ 2 = ζ ^ 2 - (4 / 3 : ℂ) * ζ + 1 / 3 := by
      linear_combination -hchar
    rw [h1, h2]
  have hdiv' : 1 - (4 / 3 : ℂ) * star ζ + (1 / 3 : ℂ) * (star ζ) ^ 2 =
      (2 / 3 : ℂ) * Complex.I * h := by rwa [hinv] at hdiv
  have hnorm_sq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have hs := Complex.sq_norm ζ
    rw [Complex.normSq_apply, hunit, one_pow] at hs
    linarith
  have hre : 1 - 4 / 3 * ζ.re + 1 / 3 * (ζ.re ^ 2 - ζ.im ^ 2) = 0 := by
    have hre_div := congrArg Complex.re hdiv'
    have hcast : (1 - (4 / 3 : ℂ) * star ζ + (1 / 3 : ℂ) * (star ζ) ^ 2).re =
        1 - 4 / 3 * ζ.re + 1 / 3 * (ζ.re ^ 2 - ζ.im ^ 2) := by
      simp [pow_two]
    have hrhs : ((2 / 3 : ℂ) * Complex.I * h).re = 0 := by simp
    linarith
  have hre_sq : (ζ.re - 1) ^ 2 = 0 := by nlinarith [hnorm_sq, hre]
  have hζ_re : ζ.re = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hre_sq)
  have hζ_im : ζ.im = 0 := by nlinarith [hnorm_sq, hζ_re]
  have hζ_one : ζ = 1 := Complex.ext hζ_re hζ_im
  rw [hζ_one] at hchar
  have hchar1 : (1 - (2 / 3 : ℂ) * Complex.I * h) * 1 ^ 2 - (4 / 3 : ℂ) * 1 + 1 / 3 =
      ((-(2 / 3 : ℝ) * h : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hchar1] at hchar
  have him : -(2 / 3 : ℝ) * h = 0 := by
    have h0 := congrArg Complex.im hchar
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_im] at h0
    linarith
  exact hh (by linarith)

end AdmissibilityFrictionAndMultistep

end Papers.arxiv_2602_08094
