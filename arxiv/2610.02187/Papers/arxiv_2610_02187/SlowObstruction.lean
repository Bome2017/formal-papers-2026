module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Minimal
   Experiments for Robust Stabilization: Information, Spectral Geometry, and Duration",
   arXiv:2610.02187 (v1), https://arxiv.org/abs/2610.02187v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LeastSingularValue
public import Papers.arxiv_2610_02187.MinimumDuration
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Controllability Depth, Slow-Plant Singular-Value Scaling, and Causal Obstruction

This module formalizes the controllability depth `\nu` (`\eqref{eq:depth}`), the `h^{\nu - 1}`
asymptotics of `\sigma_{\min}(\mathcal{C}(I + h G, B))` (`\eqref{eq:slow-scales}`), the
unstabilizable rank-one alternative `A' = I + h (I - q q^\top) G` (`\eqref{eq:slow-alternative}`),
and the causal duration obstruction `\varepsilon_T^\kappa(\pi; A_h, B) \le \beta \min\{1,
(h T)^{\nu - 1}\}` (`\eqref{eq:slow-causal}`) from Section 5 and
Appendix H of Peregudin and Dinh (`arXiv:2610.02187v1`).

## Main declarations

- `controllabilityDepth`, `controllabilityDepth_le_card`, `one_le_controllabilityDepth`,
  `rank_controllabilityBlock_controllabilityDepth`,
  `exists_unit_left_null_of_lt_controllabilityDepth`: controllability depth `\nu` and unit
  left-null vectors of `\mathcal{C}_{\nu - 1}`.
- `slowStateMatrix`, `leastSingularValue_controllabilityMatrix_slow_lower`,
  `leastSingularValue_controllabilityMatrix_slow_upper`: slow discretization `A_h = I + h G` and
  two-sided `h^{\nu - 1}` scaling of `\sigma_{\min}(\mathcal{C}(A_h, B))`.
- `slowAlternativeMatrix`, `not_isSchurStable_slowAlternativeMatrix_add_mul`,
  `slow_causal_obstruction`, `oracleTolerance_slow_le_const`, `exactPulseTolerance_slow_le`,
  `measPulseTolerance_slow_le`: unstabilizable alternative and causal duration obstruction.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.02187v1`):
- Section 5 (`\label{sec:duration}`, eqs. `\eqref{eq:depth}`–`\eqref{eq:slow-alternative}`,
  Theorem 4 `\label{thm:duration}`).
- Appendix H (`\label{app:duration}`, finite controllability and causal obstruction).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_02187

open Matrix Filter Topology
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### 1. Controllability Depth (`\eqref{eq:depth}`) -/

section ControllabilityDepth

/-- Controllability depth `\nu(G, B) = \min \{j : \mathrm{rank} \mathcal{C}_j(G, B) = n\}`
(`\eqref{eq:depth}`), defaulting to `n` when `(G, B)` is uncontrollable. -/
def controllabilityDepth {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : ℕ :=
  sInf {j : ℕ | (controllabilityBlock G B j).rank = n ∨ j = n}

lemma controllabilityDepth_def {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    controllabilityDepth G B =
      sInf {j : ℕ | (controllabilityBlock G B j).rank = n ∨ j = n} := by
  rfl

lemma controllabilityDepth_le_of_rank_eq {n m j : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hj : (controllabilityBlock G B j).rank = n) :
    controllabilityDepth G B ≤ j :=
  Nat.sInf_le (Or.inl hj)

lemma controllabilityDepth_le_card {n m : ℕ} [NeZero n] {G : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hctrl : G.IsControllable B) :
    controllabilityDepth G B ≤ n := by
  have hpos := leastSingularValue_controllabilityMatrix_pos hctrl
  rw [leastSingularValue_controllabilityMatrix_eq, Matrix.leastSingularValue_pos_iff_rank_eq_card,
    Fintype.card_fin] at hpos
  exact controllabilityDepth_le_of_rank_eq hpos

lemma rank_controllabilityBlock_controllabilityDepth {n m : ℕ} [NeZero n]
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : G.IsControllable B) :
    (controllabilityBlock G B (controllabilityDepth G B)).rank = n := by
  have hpos := leastSingularValue_controllabilityMatrix_pos hctrl
  rw [leastSingularValue_controllabilityMatrix_eq, Matrix.leastSingularValue_pos_iff_rank_eq_card,
    Fintype.card_fin] at hpos
  have hmem : controllabilityDepth G B ∈
      {j : ℕ | (controllabilityBlock G B j).rank = n ∨ j = n} :=
    Nat.sInf_mem ⟨n, Or.inr rfl⟩
  rcases hmem with hr | heq
  · exact hr
  · rw [heq]; exact hpos

lemma leastSingularValue_controllabilityBlock_controllabilityDepth_pos {n m : ℕ} [NeZero n]
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : G.IsControllable B) :
    0 < Matrix.leastSingularValue (controllabilityBlock G B (controllabilityDepth G B)) := by
  rw [Matrix.leastSingularValue_pos_iff_rank_eq_card, Fintype.card_fin]
  exact rank_controllabilityBlock_controllabilityDepth hctrl

lemma one_le_controllabilityDepth {n m : ℕ} [NeZero n] (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    1 ≤ controllabilityDepth G B := by
  have hmem : controllabilityDepth G B ∈
      {j : ℕ | (controllabilityBlock G B j).rank = n ∨ j = n} :=
    Nat.sInf_mem ⟨n, Or.inr rfl⟩
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
  rw [h0] at hmem
  rcases hmem with hr | heq
  · have hr0 : (controllabilityBlock G B 0).rank ≤ 0 := by
      simpa using (controllabilityBlock G B 0).rank_le_card_width
    omega
  · omega

lemma rank_controllabilityBlock_lt_of_lt_controllabilityDepth {n m : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {j : ℕ} (hj : j < controllabilityDepth G B) :
    (controllabilityBlock G B j).rank < n := by
  have hle : (controllabilityBlock G B j).rank ≤ n := by
    simpa only [Fintype.card_fin] using (controllabilityBlock G B j).rank_le_card_height
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  exact not_lt.mpr (controllabilityDepth_le_of_rank_eq heq) hj

/-- When `\nu = \mathrm{controllabilityDepth}(G, B) \ge 2`, there exists a unit left-null
vector `q` of `\mathcal{C}_{\nu - 1}(G, B)`, i.e., `q^\top G^j B = 0` for all `j < \nu - 1`. -/
lemma exists_unit_left_null_of_lt_controllabilityDepth {n m : ℕ} [NeZero n]
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hν : 2 ≤ controllabilityDepth G B) :
    ∃ q : Fin n → ℝ, l2VecNorm q = 1 ∧
      ∀ j < controllabilityDepth G B - 1, q ᵥ* (G ^ j * B) = 0 := by
  set ν := controllabilityDepth G B
  have hlt : ν - 1 < ν := by omega
  have hrank : (controllabilityBlock G B (ν - 1)).rank < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact rank_controllabilityBlock_lt_of_lt_controllabilityDepth hlt
  have hσ0 : Matrix.leastSingularValue (controllabilityBlock G B (ν - 1)) = 0 :=
    (Matrix.leastSingularValue_eq_zero_iff_rank_lt _).mpr hrank
  obtain ⟨q, hq_unit, hq_mul⟩ :=
    Matrix.exists_unit_norm_transpose_mulVec_eq_leastSingularValue (controllabilityBlock G B (ν -
      1))
  rw [hσ0, norm_eq_zero] at hq_mul
  have hq_vec : (controllabilityBlock G B (ν - 1))ᵀ *ᵥ q = 0 := congrArg WithLp.ofLp hq_mul
  refine ⟨q, by rwa [l2VecNorm_def], fun j hj ↦ ?_⟩
  ext r
  have hp := congrFun hq_vec (⟨j, hj⟩, r)
  rw [Matrix.mulVec_transpose] at hp
  have hentry : (q ᵥ* controllabilityBlock G B (ν - 1)) (⟨j, hj⟩, r) = (q ᵥ* (G ^ j * B)) r := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [controllabilityBlock_apply]
  rwa [hentry] at hp

end ControllabilityDepth

/-! ### 2. Slow-Plant Controllability Scale Asymptotics (`\eqref{eq:slow-scales}`) -/

section SlowControllabilityScales

/-- Slow-actuation discrete-time state matrix `A_h = I + h G`. -/
def slowStateMatrix {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + h • G

lemma slowStateMatrix_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    slowStateMatrix G h = 1 + h • G := by rfl

@[simp] lemma slowStateMatrix_apply {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (i j : Fin n) :
    slowStateMatrix G h i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j + h * G i j := by rfl

private lemma slowStateMatrix_pow_mul {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : ℝ) (j : ℕ) :
    (slowStateMatrix G h) ^ j * B =
      ∑ k ∈ Finset.range (j + 1), ((j.choose k : ℝ) * h ^ k) • (G ^ k * B) := by
  rw [slowStateMatrix_def, add_comm (1 : Matrix (Fin n) (Fin n) ℝ) (h • G),
    (Commute.one_right (h • G)).add_pow j, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, smul_pow, ← Nat.cast_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, Matrix.smul_mul]

private def diagScale (ν m : ℕ) (h : ℝ) : Matrix (Fin ν × Fin m) (Fin ν × Fin m) ℝ :=
  Matrix.diagonal fun p ↦ h ^ p.1.1

private def binomUpper (ν m : ℕ) : Matrix (Fin ν × Fin m) (Fin ν × Fin m) ℝ :=
  Matrix.of fun p q ↦ if p.2 = q.2 ∧ p.1.1 ≤ q.1.1 then (q.1.1.choose p.1.1 : ℝ) else 0

private def binomUpperInv (ν m : ℕ) : Matrix (Fin ν × Fin m) (Fin ν × Fin m) ℝ :=
  Matrix.of fun p q ↦
    if p.2 = q.2 ∧ p.1.1 ≤ q.1.1 then
      (-1 : ℝ) ^ (q.1.1 - p.1.1) * (q.1.1.choose p.1.1 : ℝ)
    else 0

private lemma controllabilityBlock_slowStateMatrix_eq {n m : ℕ}
    (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (h : ℝ) (ν : ℕ) :
    controllabilityBlock (slowStateMatrix G h) B ν =
      controllabilityBlock G B ν * diagScale ν m h * binomUpper ν m := by
  ext i ⟨j, s⟩
  rw [controllabilityBlock_apply, slowStateMatrix_pow_mul, Matrix.sum_apply,
    Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ k : Fin ν,
      (∑ r : Fin m, (controllabilityBlock G B ν * diagScale ν m h) i (k, r) *
        binomUpper ν m (k, r) (j, s)) =
      if k.1 ≤ j.1 then ((j.1.choose k.1 : ℝ) * h ^ k.1) * (G ^ k.1 * B) i s else 0 := by
    intro k
    rw [Finset.sum_eq_single s (fun r _ hrs ↦ by
      simp only [binomUpper, Matrix.of_apply, hrs, false_and, ↓reduceIte, mul_zero])
      (fun hs ↦ absurd (Finset.mem_univ s) hs)]
    simp only [diagScale, Matrix.mul_diagonal, binomUpper, Matrix.of_apply, true_and]
    rw [controllabilityBlock_apply]
    split_ifs with hkj
    · ring
    · simp
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ if k ≤ j.1 then ((j.1.choose k : ℝ) * h ^ k) * (G ^ k * B) i s else 0) ν]
  have hsub : Finset.range (j.1 + 1) ⊆ Finset.range ν :=
    Finset.range_mono (Nat.succ_le_of_lt j.isLt)
  rw [← Finset.sum_subset hsub (fun k _ hk_not ↦ by
    have hgt : ¬ k ≤ j.1 := by
      rw [Finset.mem_range] at hk_not
      omega
    exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hgt)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [ite_eq_left_iff.mpr (fun hnc ↦ absurd hle hnc), Matrix.smul_apply, smul_eq_mul]

private lemma binomUpper_mul_binomUpperInv (ν m : ℕ) :
    binomUpper ν m * binomUpperInv ν m = 1 := by
  ext ⟨k, r⟩ ⟨j, s⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hrs : r = s
  · subst hrs
    have hsum_r : ∀ l : Fin ν,
        (∑ r' : Fin m, binomUpper ν m (k, r) (l, r') * binomUpperInv ν m (l, r') (j, r)) =
        if k.1 ≤ l.1 ∧ l.1 ≤ j.1 then
          (-1 : ℝ) ^ (j.1 - l.1) * ((l.1.choose k.1 : ℝ) * (j.1.choose l.1 : ℝ))
        else 0 := by
      intro l
      rw [Finset.sum_eq_single r (fun r' _ hr' ↦ by
        simp only [binomUpper, Matrix.of_apply, hr'.symm, false_and, ↓reduceIte, zero_mul])
        (fun hr ↦ absurd (Finset.mem_univ r) hr)]
      simp only [binomUpper, binomUpperInv, Matrix.of_apply, true_and]
      split_ifs <;> first | omega | ring
    simp_rw [hsum_r, Matrix.one_apply, Prod.mk.injEq, and_true]
    by_cases hkj : k.1 ≤ j.1
    · rcases eq_or_lt_of_le hkj with hkeq | hklt
      · have hkeq' : k = j := Fin.ext hkeq
        subst hkeq'
        rw [ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), Finset.sum_eq_single k (fun l _ hlk ↦ by
          have hlne : l.1 ≠ k.1 := fun h ↦ hlk (Fin.ext h)
          exact ite_eq_right_iff.mpr fun hcond ↦ by omega)
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]
        simp
      · have hne : k ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hklt
        rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne), Fin.sum_univ_eq_sum_range
          (fun l ↦ if k.1 ≤ l ∧ l ≤ j.1 then
            (-1 : ℝ) ^ (j.1 - l) * ((l.choose k.1 : ℝ) * (j.1.choose l : ℝ))
          else 0) ν]
        have hsub : Finset.Icc k.1 j.1 ⊆ Finset.range ν := by
          intro l hl
          exact Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hl).2 j.isLt)
        rw [← Finset.sum_subset hsub (fun l _ hl_not ↦ by
          rw [Finset.mem_Icc] at hl_not
          exact ite_eq_right_iff.mpr fun hcond ↦ absurd hcond hl_not)]
        have hchoose_id : ∀ l ∈ Finset.Icc k.1 j.1,
            (if k.1 ≤ l ∧ l ≤ j.1 then
              (-1 : ℝ) ^ (j.1 - l) * ((l.choose k.1 : ℝ) * (j.1.choose l : ℝ))
            else 0) =
              (j.1.choose k.1 : ℝ) *
                ((-1 : ℝ) ^ ((j.1 - k.1) - (l - k.1)) * ((j.1 - k.1).choose (l - k.1) : ℝ)) := by
          intro l hl
          have hlk := (Finset.mem_Icc.mp hl).1
          have hlj := (Finset.mem_Icc.mp hl).2
          rw [ite_eq_left_iff.mpr (fun hnc ↦ absurd ⟨hlk, hlj⟩ hnc)]
          have hnat : j.1.choose l * l.choose k.1 = j.1.choose k.1 * (j.1 - k.1).choose (l - k.1) :=
            Nat.choose_mul hlk
          have hcast : ((j.1.choose l : ℝ) * (l.choose k.1 : ℝ)) =
              (j.1.choose k.1 : ℝ) * ((j.1 - k.1).choose (l - k.1) : ℝ) := by
            exact_mod_cast hnat
          have hexp : j.1 - l = (j.1 - k.1) - (l - k.1) := by omega
          rw [hexp]
          calc (-1 : ℝ) ^ (j.1 - k.1 - (l - k.1)) * ((l.choose k.1 : ℝ) * (j.1.choose l : ℝ))
              = (-1 : ℝ) ^ (j.1 - k.1 - (l - k.1)) *
                  ((j.1.choose l : ℝ) * (l.choose k.1 : ℝ)) := by ring
            _ = (-1 : ℝ) ^ (j.1 - k.1 - (l - k.1)) *
                  ((j.1.choose k.1 : ℝ) * ((j.1 - k.1).choose (l - k.1) : ℝ)) := by rw [hcast]
            _ = (j.1.choose k.1 : ℝ) *
                  ((-1 : ℝ) ^ (j.1 - k.1 - (l - k.1)) * ((j.1 - k.1).choose (l - k.1) : ℝ)) := by
                ring
        rw [Finset.sum_congr rfl hchoose_id, ← Finset.mul_sum]
        have hreindex :
            (∑ l ∈ Finset.Icc k.1 j.1,
              (-1 : ℝ) ^ (j.1 - k.1 - (l - k.1)) * ((j.1 - k.1).choose (l - k.1) : ℝ)) =
            ∑ d ∈ Finset.range (j.1 - k.1 + 1),
              (-1 : ℝ) ^ (j.1 - k.1 - d) * ((j.1 - k.1).choose d : ℝ) := by
          refine Finset.sum_bij (fun l _ ↦ l - k.1)
            (fun l hl ↦ by
              have h := Finset.mem_Icc.mp hl
              exact Finset.mem_range.mpr (by omega))
            (fun l₁ hl₁ l₂ hl₂ h12 ↦ by
              have h1 := (Finset.mem_Icc.mp hl₁).1
              have h2 := (Finset.mem_Icc.mp hl₂).1
              omega)
            (fun d hd ↦ ⟨d + k.1, Finset.mem_Icc.mpr ⟨by omega, by
              have := Finset.mem_range.mp hd; omega⟩, by omega⟩)
            (fun _ _ ↦ rfl)
        rw [hreindex]
        have hbin := add_pow (-1 : ℝ) (1 : ℝ) (j.1 - k.1)
        simp only [one_pow, mul_one, neg_add_cancel] at hbin
        have h0pow : (0 : ℝ) ^ (j.1 - k.1) = 0 := zero_pow (by omega)
        rw [h0pow] at hbin
        have hsum_eq :
            (∑ d ∈ Finset.range (j.1 - k.1 + 1),
              (-1 : ℝ) ^ (j.1 - k.1 - d) * ((j.1 - k.1).choose d : ℝ)) =
            ∑ m_1 ∈ Finset.range (j.1 - k.1 + 1),
              (-1 : ℝ) ^ m_1 * ((j.1 - k.1).choose m_1 : ℝ) := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hd' := Finset.mem_range.mp hd
          have hsub_d : j.1 - k.1 + 1 - 1 - d = j.1 - k.1 - d := by omega
          have hexp_d : j.1 - k.1 - (j.1 - k.1 - d) = d := by omega
          have hc : ((j.1 - k.1).choose (j.1 - k.1 - d) : ℝ) = ((j.1 - k.1).choose d : ℝ) := by
            exact_mod_cast Nat.choose_symm (by omega)
          rw [hsub_d, hc, hexp_d]
        rw [hsum_eq, ← hbin, mul_zero]
    · have hne : k ≠ j := fun h ↦ by subst h; exact hkj le_rfl
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hne)]
      exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun hcond ↦ by omega
  · rw [Matrix.one_apply, ite_eq_right_iff.mpr (fun h ↦ absurd (Prod.mk.inj h).2 hrs)]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    refine Finset.sum_eq_zero fun r' _ ↦ ?_
    simp only [binomUpper, binomUpperInv, Matrix.of_apply]
    split_ifs with h1 h2 <;> simp_all

/-- Lower asymptotic bound (`\eqref{eq:slow-scales}`): `\sigma_{\min}(\mathcal{C}(I + h G, B))
\ge c_1 h^{\nu - 1}` for all `h \in (0, 1]`. -/
theorem leastSingularValue_controllabilityMatrix_slow_lower {n m : ℕ} [NeZero n]
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : G.IsControllable B) :
    ∃ c₁ > 0, ∃ h₁ > 0, ∀ h ∈ Set.Ioc 0 h₁,
      c₁ * h ^ (controllabilityDepth G B - 1) ≤
        Matrix.leastSingularValue (Matrix.controllabilityMatrix (slowStateMatrix G h) B) := by
  set ν := controllabilityDepth G B
  have hν_le : ν ≤ n := controllabilityDepth_le_card hctrl
  have hσ_pos : 0 < Matrix.leastSingularValue (controllabilityBlock G B ν) :=
    leastSingularValue_controllabilityBlock_controllabilityDepth_pos hctrl
  let C_inv := ‖binomUpperInv ν m‖ + 1
  have hC_inv : 0 < C_inv := by positivity
  refine ⟨Matrix.leastSingularValue (controllabilityBlock G B ν) / C_inv,
    div_pos hσ_pos hC_inv, 1, zero_lt_one, fun h ⟨hh0, hh1⟩ ↦ ?_⟩
  have hblock_le :
      Matrix.leastSingularValue (controllabilityBlock (slowStateMatrix G h) B ν) ≤
        Matrix.leastSingularValue (Matrix.controllabilityMatrix (slowStateMatrix G h) B) := by
    rw [leastSingularValue_controllabilityMatrix_eq]
    exact leastSingularValue_controllabilityBlock_mono _ _ hν_le
  refine le_trans ?_ hblock_le
  refine Matrix.le_leastSingularValue_of_forall_mul_norm_le _ fun q ↦ ?_
  have hfact : (controllabilityBlock (slowStateMatrix G h) B ν)ᵀ *ᵥ q =
      (binomUpper ν m)ᵀ *ᵥ
        ((diagScale ν m h)ᵀ *ᵥ ((controllabilityBlock G B ν)ᵀ *ᵥ q)) := by
    rw [controllabilityBlock_slowStateMatrix_eq, Matrix.transpose_mul, Matrix.transpose_mul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hstep1 : ∀ w : Fin ν × Fin m → ℝ,
      l2VecNorm w ≤ C_inv * l2VecNorm ((binomUpper ν m)ᵀ *ᵥ w) := by
    intro w
    have hmul : (binomUpperInv ν m)ᵀ *ᵥ ((binomUpper ν m)ᵀ *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, binomUpper_mul_binomUpperInv,
        Matrix.transpose_one, Matrix.one_mulVec]
    have hnormT : ‖(binomUpperInv ν m)ᵀ‖ ≤ C_inv := by
      have hconj : ‖(binomUpperInv ν m)ᵀ‖ = ‖binomUpperInv ν m‖ := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.l2_opNorm_conjTranspose (binomUpperInv ν m)
      rw [hconj]
      linarith
    calc l2VecNorm w = l2VecNorm ((binomUpperInv ν m)ᵀ *ᵥ ((binomUpper ν m)ᵀ *ᵥ w)) := by
          rw [hmul]
      _ ≤ ‖(binomUpperInv ν m)ᵀ‖ * l2VecNorm ((binomUpper ν m)ᵀ *ᵥ w) :=
          l2VecNorm_mulVec_le _ _
      _ ≤ C_inv * l2VecNorm ((binomUpper ν m)ᵀ *ᵥ w) :=
          mul_le_mul_of_nonneg_right hnormT (l2VecNorm_nonneg _)
  have hstep2 : ∀ u : Fin ν × Fin m → ℝ,
      h ^ (ν - 1) * l2VecNorm u ≤ l2VecNorm ((diagScale ν m h)ᵀ *ᵥ u) := by
    intro u
    refine le_of_pow_le_pow_left₀ two_ne_zero (l2VecNorm_nonneg _) ?_
    rw [mul_pow, l2VecNorm_sq, l2VecNorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have hdiag : ((diagScale ν m h)ᵀ *ᵥ u) p = h ^ p.1.1 * u p := by
      dsimp only [diagScale]
      rw [Matrix.diagonal_transpose, Matrix.mulVec_diagonal]
    rw [hdiag, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact pow_le_pow_of_le_one hh0.le hh1 (Nat.le_sub_one_of_lt p.1.isLt)
  have hstep3 :
      Matrix.leastSingularValue (controllabilityBlock G B ν) * l2VecNorm q ≤
        l2VecNorm ((controllabilityBlock G B ν)ᵀ *ᵥ q) := by
    rw [l2VecNorm_def, l2VecNorm_def]
    exact Matrix.leastSingularValue_mul_norm_le_norm_transpose_mulVec _ q
  have hcombined :
      Matrix.leastSingularValue (controllabilityBlock G B ν) * h ^ (ν - 1) * l2VecNorm q ≤
        C_inv * l2VecNorm ((controllabilityBlock (slowStateMatrix G h) B ν)ᵀ *ᵥ q) := by
    rw [hfact]
    calc Matrix.leastSingularValue (controllabilityBlock G B ν) * h ^ (ν - 1) * l2VecNorm q
        = h ^ (ν - 1) *
            (Matrix.leastSingularValue (controllabilityBlock G B ν) * l2VecNorm q) := by ring
      _ ≤ h ^ (ν - 1) * l2VecNorm ((controllabilityBlock G B ν)ᵀ *ᵥ q) :=
          mul_le_mul_of_nonneg_left hstep3 (pow_nonneg hh0.le _)
      _ ≤ l2VecNorm ((diagScale ν m h)ᵀ *ᵥ ((controllabilityBlock G B ν)ᵀ *ᵥ q)) :=
          hstep2 _
      _ ≤ C_inv * l2VecNorm ((binomUpper ν m)ᵀ *ᵥ
            ((diagScale ν m h)ᵀ *ᵥ ((controllabilityBlock G B ν)ᵀ *ᵥ q))) :=
          hstep1 _
  rw [← l2VecNorm_def, ← l2VecNorm_def]
  calc (Matrix.leastSingularValue (controllabilityBlock G B ν) / C_inv) * h ^ (ν - 1) *
          l2VecNorm q
      = (Matrix.leastSingularValue (controllabilityBlock G B ν) * h ^ (ν - 1) * l2VecNorm q) /
          C_inv := by ring
    _ ≤ l2VecNorm ((controllabilityBlock (slowStateMatrix G h) B ν)ᵀ *ᵥ q) :=
        (div_le_iff₀ hC_inv).mpr (by linarith)

private lemma l2OpNorm_pow_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ‖M ^ k‖ ≤ ‖M‖ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact Matrix.l2_opNorm_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg M))

private lemma abs_apply_le_l2VecNorm {k : Type*} [Fintype k] (v : k → ℝ) (i : k) :
    |v i| ≤ l2VecNorm v := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (l2VecNorm_nonneg v) ?_
  rw [sq_abs, l2VecNorm_sq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)

/-- Upper asymptotic bound (`\eqref{eq:slow-scales}`): `\sigma_{\min}(\mathcal{C}(I + h G, B))
\le C_1 h^{\nu - 1}` for all `h \in (0, 1]`. -/
theorem leastSingularValue_controllabilityMatrix_slow_upper {n m : ℕ} [NeZero n] [NeZero m]
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : G.IsControllable B) :
    ∃ C₁ > 0, ∃ h₁ > 0, ∀ h ∈ Set.Ioc 0 h₁,
      Matrix.leastSingularValue (Matrix.controllabilityMatrix (slowStateMatrix G h) B) ≤
        C₁ * h ^ (controllabilityDepth G B - 1) := by
  set ν := controllabilityDepth G B
  have hν1 : 1 ≤ ν := one_le_controllabilityDepth G B
  have hν_le : ν ≤ n := controllabilityDepth_le_card hctrl
  rcases eq_or_lt_of_le hν1 with hν_eq | hν_ge
  · refine ⟨(n : ℝ) * (m : ℝ) * (1 + ‖G‖) ^ n * ‖B‖ + 1, by positivity, 1, zero_lt_one,
      fun h ⟨hh0, hh1⟩ ↦ ?_⟩
    rw [← hν_eq, Nat.sub_self, pow_zero, mul_one]
    refine (Matrix.leastSingularValue_le_l2OpNorm _).trans ?_
    refine (l2OpNorm_le_frobeniusNorm _).trans ?_
    have hAh : ‖slowStateMatrix G h‖ ≤ 1 + ‖G‖ := by
      rw [slowStateMatrix_def]
      calc ‖(1 : Matrix (Fin n) (Fin n) ℝ) + h • G‖
          ≤ ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + ‖h • G‖ := norm_add_le _ _
        _ ≤ 1 + |h| * ‖G‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add Matrix.l2_opNorm_one_le le_rfl
        _ ≤ 1 + 1 * ‖G‖ := by
            rw [abs_of_pos hh0]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hh1 (norm_nonneg G))
        _ = 1 + ‖G‖ := by ring
    have hentry : ∀ (i : Fin n) (p : Fin (Fintype.card (Fin n)) × Fin m),
        |Matrix.controllabilityMatrix (slowStateMatrix G h) B i p| ≤ (1 + ‖G‖) ^ n * ‖B‖ := by
      intro i ⟨j, r⟩
      rw [Matrix.controllabilityMatrix_apply]
      calc |((slowStateMatrix G h) ^ (j : ℕ) * B) i r|
          = ‖((slowStateMatrix G h) ^ (j : ℕ) * B) i r‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(slowStateMatrix G h) ^ (j : ℕ) * B‖ := Matrix.norm_apply_le_l2_opNorm _ i r
        _ ≤ ‖(slowStateMatrix G h) ^ (j : ℕ)‖ * ‖B‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖slowStateMatrix G h‖ ^ (j : ℕ) * ‖B‖ :=
            mul_le_mul_of_nonneg_right (l2OpNorm_pow_le _ _) (norm_nonneg B)
        _ ≤ (1 + ‖G‖) ^ (j : ℕ) * ‖B‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hAh _) (norm_nonneg B)
        _ ≤ (1 + ‖G‖) ^ n * ‖B‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg B)
            exact pow_le_pow_right₀ (by linarith [norm_nonneg G])
              (Nat.le_of_lt (by simpa using j.isLt))
    have hF : frobeniusNorm (Matrix.controllabilityMatrix (slowStateMatrix G h) B) ≤
        (n : ℝ) * (m : ℝ) * (1 + ‖G‖) ^ n * ‖B‖ := by
      rw [frobeniusNorm_def, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc ∑ i : Fin n, ∑ p : Fin (Fintype.card (Fin n)) × Fin m,
              Matrix.controllabilityMatrix (slowStateMatrix G h) B i p ^ 2
          ≤ ∑ _i : Fin n, ∑ _p : Fin (Fintype.card (Fin n)) × Fin m,
              ((1 + ‖G‖) ^ n * ‖B‖) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun p _ ↦ ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hentry i p) 2
        _ = (n : ℝ) * ((n : ℝ) * (m : ℝ)) * ((1 + ‖G‖) ^ n * ‖B‖) ^ 2 := by
            simp [Fintype.card_prod, Fintype.card_fin]; ring
        _ ≤ ((n : ℝ) * (m : ℝ) * (1 + ‖G‖) ^ n * ‖B‖) ^ 2 := by
            have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
            have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
            nlinarith [sq_nonneg ((1 + ‖G‖) ^ n * ‖B‖)]
    exact hF.trans (by linarith)
  · have hν2 : 2 ≤ ν := by omega
    obtain ⟨q, hq_unit, hq_null⟩ := exists_unit_left_null_of_lt_controllabilityDepth hν2
    let C₁ := (n : ℝ) * (m : ℝ) * (2 : ℝ) ^ n * (1 + ‖G‖) ^ n * ‖B‖ + 1
    refine ⟨C₁, by positivity, 1, zero_lt_one, fun h ⟨hh0, hh1⟩ ↦ ?_⟩
    have hmul_le := Matrix.leastSingularValue_mul_norm_le_norm_transpose_mulVec
      (Matrix.controllabilityMatrix (slowStateMatrix G h) B) q
    rw [← l2VecNorm_def, ← l2VecNorm_def, hq_unit, mul_one] at hmul_le
    refine hmul_le.trans ?_
    have hentry : ∀ p : Fin (Fintype.card (Fin n)) × Fin m,
        |((Matrix.controllabilityMatrix (slowStateMatrix G h) B)ᵀ *ᵥ q) p| ≤
          (2 : ℝ) ^ n * (1 + ‖G‖) ^ n * ‖B‖ * h ^ (ν - 1) := by
      intro ⟨j, r⟩
      have hj_lt : (j : ℕ) < n := by simpa using j.isLt
      have hvec : ((Matrix.controllabilityMatrix (slowStateMatrix G h) B)ᵀ *ᵥ q) (j, r) =
          (q ᵥ* ((slowStateMatrix G h) ^ (j : ℕ) * B)) r := by
        rw [Matrix.mulVec_transpose]
        simp only [vecMul, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.controllabilityMatrix_apply]
      rw [hvec, slowStateMatrix_pow_mul, Matrix.vecMul_sum, Finset.sum_apply]
      calc |∑ k ∈ Finset.range ((j : ℕ) + 1),
              (q ᵥ* ((((j : ℕ).choose k : ℝ) * h ^ k) • (G ^ k * B))) r|
          ≤ ∑ k ∈ Finset.range ((j : ℕ) + 1),
              |(q ᵥ* ((((j : ℕ).choose k : ℝ) * h ^ k) • (G ^ k * B))) r| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range ((j : ℕ) + 1),
              ((j : ℕ).choose k : ℝ) * (1 + ‖G‖) ^ n * ‖B‖ * h ^ (ν - 1) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : k ≤ (j : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            by_cases hk_lt : k < ν - 1
            · rw [Matrix.vecMul_smul, hq_null k hk_lt, smul_zero, Pi.zero_apply, abs_zero]
              positivity
            · push Not at hk_lt
              rw [Matrix.vecMul_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
                abs_of_nonneg (by positivity)]
              have hhk : h ^ k ≤ h ^ (ν - 1) := pow_le_pow_of_le_one hh0.le hh1 hk_lt
              have hqG : |(q ᵥ* (G ^ k * B)) r| ≤ (1 + ‖G‖) ^ n * ‖B‖ := by
                calc |(q ᵥ* (G ^ k * B)) r|
                    = |((G ^ k * B)ᵀ *ᵥ q) r| := by rw [← Matrix.mulVec_transpose]
                  _ ≤ l2VecNorm ((G ^ k * B)ᵀ *ᵥ q) := abs_apply_le_l2VecNorm _ r
                  _ ≤ ‖(G ^ k * B)ᵀ‖ * l2VecNorm q := l2VecNorm_mulVec_le _ _
                  _ = ‖G ^ k * B‖ := by
                      have hconj : ‖(G ^ k * B)ᵀ‖ = ‖G ^ k * B‖ := by
                        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
                          Matrix.l2_opNorm_conjTranspose (G ^ k * B)
                      rw [hconj, hq_unit, mul_one]
                  _ ≤ ‖G ^ k‖ * ‖B‖ := Matrix.l2_opNorm_mul _ _
                  _ ≤ ‖G‖ ^ k * ‖B‖ :=
                      mul_le_mul_of_nonneg_right (l2OpNorm_pow_le G k) (norm_nonneg B)
                  _ ≤ (1 + ‖G‖) ^ n * ‖B‖ := by
                      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg B)
                      calc ‖G‖ ^ k ≤ (1 + ‖G‖) ^ k :=
                            pow_le_pow_left₀ (norm_nonneg G) (by linarith) k
                        _ ≤ (1 + ‖G‖) ^ n :=
                            pow_le_pow_right₀ (by linarith [norm_nonneg G]) (by omega)
              calc ((j : ℕ).choose k : ℝ) * h ^ k * |(q ᵥ* (G ^ k * B)) r|
                  ≤ ((j : ℕ).choose k : ℝ) * h ^ (ν - 1) * ((1 + ‖G‖) ^ n * ‖B‖) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hhk (by positivity)) hqG
                      (abs_nonneg _) (by positivity)
                _ = ((j : ℕ).choose k : ℝ) * (1 + ‖G‖) ^ n * ‖B‖ * h ^ (ν - 1) := by ring
        _ = ((∑ k ∈ Finset.range ((j : ℕ) + 1), ((j : ℕ).choose k : ℝ)) *
              (1 + ‖G‖) ^ n * ‖B‖ * h ^ (ν - 1)) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
        _ ≤ (2 : ℝ) ^ n * (1 + ‖G‖) ^ n * ‖B‖ * h ^ (ν - 1) := by
            have hsum_bin : (∑ k ∈ Finset.range ((j : ℕ) + 1), ((j : ℕ).choose k : ℝ)) =
                (2 : ℝ) ^ (j : ℕ) := by
              exact_mod_cast Nat.sum_range_choose (j : ℕ)
            rw [hsum_bin]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg B)
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt hj_lt)
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [l2VecNorm_sq]
    calc ∑ p : Fin (Fintype.card (Fin n)) × Fin m,
            (((Matrix.controllabilityMatrix (slowStateMatrix G h) B)ᵀ *ᵥ q) p) ^ 2
        ≤ ∑ _p : Fin (Fintype.card (Fin n)) × Fin m,
            ((2 : ℝ) ^ n * (1 + ‖G‖) ^ n * ‖B‖ * h ^ (ν - 1)) ^ 2 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hentry p) 2
      _ = ((n : ℝ) * (m : ℝ)) * ((2 : ℝ) ^ n * (1 + ‖G‖) ^ n * ‖B‖ * h ^ (ν - 1)) ^ 2 := by
          simp [Fintype.card_prod, Fintype.card_fin]
      _ ≤ (C₁ * h ^ (ν - 1)) ^ 2 := by
          have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
          have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
          have hnm1 : (1 : ℝ) ≤ (n : ℝ) * (m : ℝ) := by nlinarith
          have hC1_ge : (n : ℝ) * (m : ℝ) * ((2 : ℝ) ^ n * (1 + ‖G‖) ^ n * ‖B‖) ≤ C₁ := by
            dsimp only [C₁]
            nlinarith [show 0 ≤ (2 : ℝ) ^ n * (1 + ‖G‖) ^ n * ‖B‖ by positivity]
          have hmul_le' : ((n : ℝ) * (m : ℝ)) *
              ((2 : ℝ) ^ n * (1 + ‖G‖) ^ n * ‖B‖ * h ^ (ν - 1)) ^ 2 ≤
              (((n : ℝ) * (m : ℝ)) * ((2 : ℝ) ^ n * (1 + ‖G‖) ^ n * ‖B‖ * h ^ (ν - 1))) ^ 2 := by
            rw [mul_pow]
            nlinarith [sq_nonneg ((2 : ℝ) ^ n * (1 + ‖G‖) ^ n * ‖B‖ * h ^ (ν - 1))]
          refine hmul_le'.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
          calc ((n : ℝ) * (m : ℝ)) * ((2 : ℝ) ^ n * (1 + ‖G‖) ^ n * ‖B‖ * h ^ (ν - 1))
              = ((n : ℝ) * (m : ℝ) * ((2 : ℝ) ^ n * (1 + ‖G‖) ^ n * ‖B‖)) * h ^ (ν - 1) := by
                ring
            _ ≤ C₁ * h ^ (ν - 1) :=
                mul_le_mul_of_nonneg_right hC1_ge (pow_nonneg hh0.le _)

end SlowControllabilityScales

/-! ### 3. Unstabilizable Alternative and Causal Obstruction (`\eqref{eq:slow-causal}`) -/

section CausalObstruction

/-- Rank-one projected alternative state matrix `A'(h) = I + h (I - q q^\top) G`
(`\eqref{eq:slow-alternative}`). -/
def slowAlternativeMatrix {n : ℕ} (q : Fin n → ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 + h • ((1 - Matrix.vecMulVec q q) * G)

lemma slowAlternativeMatrix_def {n : ℕ} (q : Fin n → ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    slowAlternativeMatrix q G h = 1 + h • ((1 - Matrix.vecMulVec q q) * G) := by rfl

@[simp] lemma slowAlternativeMatrix_apply {n : ℕ} (q : Fin n → ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (i j : Fin n) :
    slowAlternativeMatrix q G h i j =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j +
        h * ((1 - Matrix.vecMulVec q q) * G) i j := by rfl

/-- When `‖q‖₂ = 1` and `q^\top B = 0`, the alternative pair `(A'(h), B)` has left eigenvector
`q^\top (A'(h) + B K) = q^\top` with eigenvalue `1`, so it cannot be stabilized by any gain `K`. -/
lemma not_isSchurStable_slowAlternativeMatrix_add_mul {n m : ℕ}
    {q : Fin n → ℝ} (hq : l2VecNorm q = 1) {G : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (hqB : q ᵥ* B = 0) (h : ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    ¬ (slowAlternativeMatrix q G h + B * K).IsSchurStable := by
  intro hschur
  have hqq : q ⬝ᵥ q = 1 := by
    rw [← l2VecNorm_sq_eq_dotProduct, hq, one_pow]
  have hqP : q ᵥ* (1 - Matrix.vecMulVec q q) = 0 := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_vecMulVec, hqq, one_smul, sub_self]
  have hqM : q ᵥ* (slowAlternativeMatrix q G h + B * K) = q := by
    rw [slowAlternativeMatrix_def, Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_one,
      Matrix.vecMul_smul, ← Matrix.vecMul_vecMul, hqP, Matrix.zero_vecMul, smul_zero, add_zero,
      ← Matrix.vecMul_vecMul, hqB, Matrix.zero_vecMul, add_zero]
  have hqPow : ∀ k : ℕ, q ᵥ* (slowAlternativeMatrix q G h + B * K) ^ k = q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hqM]
  have ht := Matrix.isSchurStable_iff.mp hschur
  have hq0 : q = 0 := by
    ext j
    have hlim : Tendsto (fun k : ℕ ↦ (q ᵥ* (slowAlternativeMatrix q G h + B * K) ^ k) j)
        atTop (𝓝 0) := by
      have hterm : ∀ i : Fin n, Tendsto (fun k : ℕ ↦
          q i * ((slowAlternativeMatrix q G h + B * K) ^ k) i j) atTop (𝓝 0) := fun i ↦ by
        simpa only [mul_zero, Matrix.zero_apply] using
          ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp ht) i)) j).const_mul (q i)
      have hsum : Tendsto (fun k : ℕ ↦
          ∑ i : Fin n, q i * ((slowAlternativeMatrix q G h + B * K) ^ k) i j) atTop (𝓝 0) := by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
        | @insert a S ha ih =>
          simp_rw [Finset.sum_insert ha]
          simpa only [add_zero] using (hterm a).add ih
      simpa only [vecMul, dotProduct] using hsum
    have hconst : Tendsto (fun k : ℕ ↦ (q ᵥ* (slowAlternativeMatrix q G h + B * K) ^ k) j)
        atTop (𝓝 (q j)) := by
      simp_rw [hqPow]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hconst hlim
  rw [hq0, l2VecNorm_zero] at hq
  exact zero_ne_one hq

private def projOrth {n : ℕ} (q : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.vecMulVec q q

private lemma l2VecNorm_projOrth_mulVec_le {n : ℕ} {q : Fin n → ℝ} (hq : l2VecNorm q = 1)
    (v : Fin n → ℝ) :
    l2VecNorm (projOrth q *ᵥ v) ≤ l2VecNorm v := by
  have hqq : q ⬝ᵥ q = 1 := by
    rw [← l2VecNorm_sq_eq_dotProduct, hq, one_pow]
  have hmul : projOrth q *ᵥ v = v - (q ⬝ᵥ v) • q := by
    ext i
    simp only [projOrth, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, mulVec,
      dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  refine le_of_pow_le_pow_left₀ two_ne_zero (l2VecNorm_nonneg v) ?_
  rw [l2VecNorm_sq_eq_dotProduct, l2VecNorm_sq_eq_dotProduct, hmul, dotProduct_sub,
    sub_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, hqq, dotProduct_comm v q]
  simp only [smul_eq_mul]
  nlinarith [sq_nonneg (q ⬝ᵥ v)]

private lemma l2VecNorm_projOrth_mul_pow_mulVec_le {n : ℕ} {q : Fin n → ℝ} (hq : l2VecNorm q = 1)
    (G : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) (v : Fin n → ℝ) :
    l2VecNorm ((projOrth q * G) ^ r *ᵥ v) ≤ ‖G‖ ^ r * l2VecNorm v := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    calc l2VecNorm (projOrth q *ᵥ (G *ᵥ ((projOrth q * G) ^ r *ᵥ v)))
        ≤ l2VecNorm (G *ᵥ ((projOrth q * G) ^ r *ᵥ v)) := l2VecNorm_projOrth_mulVec_le hq _
      _ ≤ ‖G‖ * l2VecNorm ((projOrth q * G) ^ r *ᵥ v) := l2VecNorm_mulVec_le G _
      _ ≤ ‖G‖ * (‖G‖ ^ r * l2VecNorm v) := mul_le_mul_of_nonneg_left ih (norm_nonneg G)
      _ = ‖G‖ ^ (r + 1) * l2VecNorm v := by rw [pow_succ']; ring

private lemma projOrth_mul_pow_mul_eq {n m : ℕ} {q : Fin n → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {d : ℕ}
    (hqG : ∀ k ≤ d, q ᵥ* (G ^ k * B) = 0) :
    ∀ j ≤ d, (projOrth q * G) ^ j * B = G ^ j * B := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have ihj := ih (Nat.le_of_succ_le hj)
    have hmul : (projOrth q * G) ^ (j + 1) * B = projOrth q * (G ^ (j + 1) * B) := by
      calc (projOrth q * G) ^ (j + 1) * B
          = (projOrth q * G) * ((projOrth q * G) ^ j * B) := by
            rw [pow_succ', Matrix.mul_assoc]
        _ = (projOrth q * G) * (G ^ j * B) := by rw [ihj]
        _ = projOrth q * (G * G ^ j * B) := by simp only [Matrix.mul_assoc]
        _ = projOrth q * (G ^ (j + 1) * B) := by rw [← pow_succ']
    rw [hmul, projOrth, Matrix.sub_mul, Matrix.one_mul, Matrix.vecMulVec_mul, hqG (j + 1) hj]
    ext i r
    simp

private lemma vecMul_G_mul_projOrth_pow_eq_zero {n m : ℕ} {q : Fin n → ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {ν : ℕ}
    (hqG : ∀ k < ν - 1, q ᵥ* (G ^ k * B) = 0) {r : ℕ} (hr : r + 1 < ν - 1) :
    q ᵥ* (G * ((projOrth q * G) ^ r * B)) = 0 := by
  have heq := projOrth_mul_pow_mul_eq (d := ν - 2) (fun k hk ↦ hqG k (by omega)) r (by omega)
  rw [heq, ← Matrix.mul_assoc, ← pow_succ']
  exact hqG (r + 1) hr

private lemma colVec_stateTrajMat_zero_sum {n m T : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin T) ℝ) (k : ℕ) (hk : k < T + 1) :
    colVec (stateTrajMat A B U 0) ⟨k, hk⟩ =
      ∑ s ∈ Finset.range k,
        (A ^ (k - 1 - s) * B) *ᵥ (if hs : s < T then colVec U ⟨s, hs⟩ else 0) := by
  induction k with
  | zero =>
    ext i
    simp [colVec_apply, stateTrajMat_zero]
  | succ k ih =>
    have hk_lt : k < T := Nat.lt_of_succ_lt_succ hk
    let t : Fin T := ⟨k, hk_lt⟩
    have hsucc := stateTrajMat_col_succ A B U 0 t
    have hw : colVec (0 : Matrix (Fin n) (Fin T) ℝ) t = 0 := by ext; simp [colVec_apply]
    rw [hw, add_zero] at hsucc
    have hprev := ih (Nat.lt_trans hk_lt (Nat.lt_succ_self T))
    have hcast : t.castSucc = ⟨k, Nat.lt_trans hk_lt (Nat.lt_succ_self T)⟩ := rfl
    change colVec (stateTrajMat A B U 0) t.succ =
      ∑ s ∈ Finset.range (k + 1),
        (A ^ (k + 1 - 1 - s) * B) *ᵥ (if hs : s < T then colVec U ⟨s, hs⟩ else 0)
    rw [hsucc, hcast, hprev, Matrix.mulVec_sum]
    rw [Finset.sum_range_succ
      (fun s ↦ (A ^ (k + 1 - 1 - s) * B) *ᵥ (if hs : s < T then colVec U ⟨s, hs⟩ else 0)) k]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul, hk_lt, ↓reduceDIte]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsk : s < k := Finset.mem_range.mp hs
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ',
      show k - 1 - s + 1 = k - s by omega]

private lemma l2VecNorm_colVec_le_sqrt_of_supNorm_le_one {m T : ℕ}
    {U : Matrix (Fin m) (Fin T) ℝ} (hU : ∀ t : Fin T, ‖colVec U t‖ ≤ 1) (t : Fin T) :
    l2VecNorm (colVec U t) ≤ Real.sqrt m := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [l2VecNorm_sq, Real.sq_sqrt (Nat.cast_nonneg m)]
  calc ∑ i : Fin m, colVec U t i ^ 2
      ≤ ∑ _i : Fin m, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi : |colVec U t i| ≤ 1 := (norm_le_pi_norm (colVec U t) i).trans (hU t)
        nlinarith [sq_abs (colVec U t i), abs_nonneg (colVec U t i)]
    _ = (m : ℝ) := by simp

private lemma sum_Ico_choose_eq (n r : ℕ) :
    ∑ m ∈ Finset.Ico r n, m.choose r = n.choose (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hrn : r ≤ n
    · rw [Finset.sum_Ico_succ_top hrn, ih, Nat.choose_succ_succ n r, add_comm]
    · have hempty : Finset.Ico r (n + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hempty, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]

private lemma choose_mul_factorial_le_pow (T ℓ : ℕ) :
    T.choose ℓ * ℓ.factorial ≤ T ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    by_cases hℓ : ℓ + 1 ≤ T
    · have h1 := Nat.choose_mul_factorial_mul_factorial hℓ
      have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_succ_le hℓ)
      have hfac1 : (ℓ + 1).factorial = (ℓ + 1) * ℓ.factorial := Nat.factorial_succ ℓ
      have hfac2 : (T - ℓ).factorial = (T - ℓ) * (T - (ℓ + 1)).factorial := by
        rw [show T - ℓ = (T - (ℓ + 1)) + 1 by omega, Nat.factorial_succ]
      have hrec : T.choose (ℓ + 1) * (ℓ + 1) = (T - ℓ) * T.choose ℓ := by
        refine Nat.mul_right_cancel (Nat.factorial_pos ℓ) ?_
        refine Nat.mul_right_cancel (Nat.factorial_pos (T - (ℓ + 1))) ?_
        calc T.choose (ℓ + 1) * (ℓ + 1) * ℓ.factorial * (T - (ℓ + 1)).factorial
            = T.choose (ℓ + 1) * ((ℓ + 1) * ℓ.factorial) * (T - (ℓ + 1)).factorial := by ring
          _ = T.choose (ℓ + 1) * (ℓ + 1).factorial * (T - (ℓ + 1)).factorial := by rw [← hfac1]
          _ = T.factorial := h1
          _ = T.choose ℓ * ℓ.factorial * (T - ℓ).factorial := h2.symm
          _ = T.choose ℓ * ℓ.factorial * ((T - ℓ) * (T - (ℓ + 1)).factorial) := by rw [hfac2]
          _ = (T - ℓ) * T.choose ℓ * ℓ.factorial * (T - (ℓ + 1)).factorial := by ring
      calc T.choose (ℓ + 1) * (ℓ + 1).factorial
          = (T.choose (ℓ + 1) * (ℓ + 1)) * ℓ.factorial := by rw [hfac1]; ring
        _ = (T - ℓ) * (T.choose ℓ * ℓ.factorial) := by rw [hrec]; ring
        _ ≤ T * T ^ ℓ := Nat.mul_le_mul (Nat.sub_le T ℓ) ih
        _ = T ^ (ℓ + 1) := by rw [pow_succ']
    · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
      exact Nat.zero_le _

private lemma choose_cast_le_pow_div_factorial (T ℓ : ℕ) :
    (T.choose ℓ : ℝ) ≤ (T : ℝ) ^ ℓ / (ℓ.factorial : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos ℓ))]
  exact_mod_cast choose_mul_factorial_le_pow T ℓ

private lemma slow_disturbance_norm_le {n m T ν : ℕ}
    (hT : 1 ≤ T) (hν : 2 ≤ ν)
    {q : Fin n → ℝ} (hq : l2VecNorm q = 1)
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hqG : ∀ k < ν - 1, q ᵥ* (G ^ k * B) = 0)
    {h : ℝ} (hh0 : 0 < h) (hhT : h * T ≤ 1)
    {U' : Matrix (Fin m) (Fin T) ℝ} (hU' : ∀ t : Fin T, ‖colVec U' t‖ ≤ 1) :
    let A' := slowAlternativeMatrix q G h
    let x' := stateTrajMat A' B U' 0
    let wCoeff : Fin T → ℝ := fun t ↦ - h * (q ⬝ᵥ (G *ᵥ colVec x' t.castSucc))
    ‖Matrix.vecMulVec q wCoeff‖ ≤
      (Real.sqrt m * ‖B‖ * ‖G‖ ^ (ν - 1) * Real.exp ‖G‖ / ((ν - 1).factorial : ℝ)) *
        (h * T) ^ (ν - 1) * Real.sqrt T := by
  intro A' x' wCoeff
  let C_obs := Real.sqrt m * ‖B‖ * ‖G‖ ^ (ν - 1) * Real.exp ‖G‖ / ((ν - 1).factorial : ℝ)
  have hC_obs : 0 ≤ C_obs := by positivity
  have hcoeff_bd : ∀ t : Fin T, |wCoeff t| ≤ C_obs * (h * T) ^ (ν - 1) := by
    intro t
    have hA'_eq : A' = 1 + h • (projOrth q * G) := rfl
    have hx_sum :=
      colVec_stateTrajMat_zero_sum A' B U' t.1 (Nat.lt_trans t.isLt (Nat.lt_succ_self T))
    have hdot_expand : q ⬝ᵥ (G *ᵥ colVec x' t.castSucc) =
        ∑ s ∈ Finset.range t.1,
          ∑ r ∈ Finset.range (t.1 - 1 - s + 1),
            (((t.1 - 1 - s).choose r : ℝ) * h ^ r) *
              (q ⬝ᵥ (G *ᵥ ((projOrth q * G) ^ r *ᵥ
                (B *ᵥ (if hs : s < T then colVec U' ⟨s, hs⟩ else 0))))) := by
      change q ⬝ᵥ (G *ᵥ colVec x' ⟨t.1, Nat.lt_trans t.isLt (Nat.lt_succ_self T)⟩) = _
      rw [hx_sum, Matrix.mulVec_sum, dotProduct_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Matrix.mulVec_mulVec, hA'_eq,
        add_comm (1 : Matrix (Fin n) (Fin n) ℝ) (h • (projOrth q * G)),
        (Commute.one_right (h • (projOrth q * G))).add_pow (t.1 - 1 - s),
        Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [one_pow, mul_one, smul_pow, ← Nat.cast_comm, ← nsmul_eq_mul,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Matrix.smul_mulVec, Matrix.mulVec_smul,
        dotProduct_smul, smul_eq_mul]
    have hterm_bd : ∀ (s : ℕ) (hs : s ∈ Finset.range t.1)
        (r : ℕ) (hr : r ∈ Finset.range (t.1 - 1 - s + 1)),
        |(((t.1 - 1 - s).choose r : ℝ) * h ^ r) *
          (q ⬝ᵥ (G *ᵥ ((projOrth q * G) ^ r *ᵥ
            (B *ᵥ (if hsT : s < T then colVec U' ⟨s, hsT⟩ else 0)))))| ≤
        if ν - 2 ≤ r then
          ((t.1 - 1 - s).choose r : ℝ) * h ^ r * (Real.sqrt m * ‖B‖ * ‖G‖ ^ (r + 1))
        else 0 := by
      intro s hs r _
      have hs' : s < t.1 := Finset.mem_range.mp hs
      have hsT : s < T := Nat.lt_trans hs' t.isLt
      simp only [hsT, ↓reduceDIte]
      by_cases hr_ge : ν - 2 ≤ r
      · rw [ite_eq_left_iff.mpr (fun hnc ↦ absurd hr_ge hnc), abs_mul,
          abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hcs : |q ⬝ᵥ (G *ᵥ ((projOrth q * G) ^ r *ᵥ (B *ᵥ colVec U' ⟨s, hsT⟩)))| ≤
            l2VecNorm q * l2VecNorm (G *ᵥ ((projOrth q * G) ^ r *ᵥ (B *ᵥ colVec U' ⟨s,
              hsT⟩))) := by
          have hinner :
              inner ℝ (WithLp.toLp 2 q)
                (WithLp.toLp 2 (G *ᵥ ((projOrth q * G) ^ r *ᵥ
                  (B *ᵥ colVec U' ⟨s, hsT⟩)))) =
              q ⬝ᵥ (G *ᵥ ((projOrth q * G) ^ r *ᵥ (B *ᵥ colVec U' ⟨s, hsT⟩))) := by
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
            refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
          rw [← hinner, l2VecNorm_def, l2VecNorm_def]
          exact abs_real_inner_le_norm _ _
        calc |q ⬝ᵥ (G *ᵥ ((projOrth q * G) ^ r *ᵥ (B *ᵥ colVec U' ⟨s, hsT⟩)))|
            ≤ l2VecNorm q *
                l2VecNorm (G *ᵥ ((projOrth q * G) ^ r *ᵥ (B *ᵥ colVec U' ⟨s, hsT⟩))) := hcs
          _ ≤ 1 * (‖G‖ * (‖G‖ ^ r * (‖B‖ * Real.sqrt m))) := by
              rw [hq]
              refine mul_le_mul_of_nonneg_left ?_ zero_le_one
              refine (l2VecNorm_mulVec_le G _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg G))
              refine (l2VecNorm_projOrth_mul_pow_mulVec_le hq G r _).trans
                (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg G) r))
              exact (l2VecNorm_mulVec_le B _).trans (mul_le_mul_of_nonneg_left
                (l2VecNorm_colVec_le_sqrt_of_supNorm_le_one hU' _) (norm_nonneg B))
          _ = Real.sqrt m * ‖B‖ * ‖G‖ ^ (r + 1) := by rw [pow_succ']; ring
      · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hr_ge)]
        have hzero : q ⬝ᵥ (G *ᵥ ((projOrth q * G) ^ r *ᵥ (B *ᵥ colVec U' ⟨s, hsT⟩))) = 0 := by
          have h1 : q ⬝ᵥ (G *ᵥ ((projOrth q * G) ^ r *ᵥ (B *ᵥ colVec U' ⟨s, hsT⟩))) =
              (q ᵥ* (G * ((projOrth q * G) ^ r * B))) ⬝ᵥ colVec U' ⟨s, hsT⟩ := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
              Matrix.dotProduct_mulVec]
          rw [h1, vecMul_G_mul_projOrth_pow_eq_zero hqG (by omega), zero_dotProduct]
        rw [hzero, mul_zero, abs_zero]
    have h_abs_w : |wCoeff t| ≤
        h * ∑ s ∈ Finset.range t.1, ∑ r ∈ Finset.range (t.1 - 1 - s + 1),
          if ν - 2 ≤ r then
            ((t.1 - 1 - s).choose r : ℝ) * h ^ r * (Real.sqrt m * ‖B‖ * ‖G‖ ^ (r + 1))
          else 0 := by
      dsimp only [wCoeff]
      rw [abs_mul, abs_neg, abs_of_pos hh0, hdot_expand]
      refine mul_le_mul_of_nonneg_left ?_ hh0.le
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs ↦ ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun r hr ↦ hterm_bd s hs r hr)
    have h_swap :
        (∑ s ∈ Finset.range t.1, ∑ r ∈ Finset.range (t.1 - 1 - s + 1),
          if ν - 2 ≤ r then
            ((t.1 - 1 - s).choose r : ℝ) * h ^ r * (Real.sqrt m * ‖B‖ * ‖G‖ ^ (r + 1))
          else 0) =
        ∑ r ∈ Finset.Ico (ν - 2) t.1,
          (∑ s ∈ Finset.range (t.1 - r), ((t.1 - 1 - s).choose r : ℝ)) *
            (h ^ r * (Real.sqrt m * ‖B‖ * ‖G‖ ^ (r + 1))) := by
      rw [Finset.sum_sigma']
      have hfilter :
          (∑ x ∈ (Finset.range t.1).sigma (fun s ↦ Finset.range (t.1 - 1 - s + 1)),
            if ν - 2 ≤ x.2 then
              ((t.1 - 1 - x.1).choose x.2 : ℝ) * h ^ x.2 * (Real.sqrt m * ‖B‖ * ‖G‖ ^ (x.2 + 1))
            else 0) =
          ∑ x ∈ ((Finset.range t.1).sigma (fun s ↦ Finset.range (t.1 - 1 - s + 1))).filter
              (fun x ↦ ν - 2 ≤ x.2),
            ((t.1 - 1 - x.1).choose x.2 : ℝ) * h ^ x.2 * (Real.sqrt m * ‖B‖ * ‖G‖ ^ (x.2 + 1)) := by
        rw [Finset.sum_filter]
      rw [hfilter]
      have hbij :
          (∑ x ∈ ((Finset.range t.1).sigma (fun s ↦ Finset.range (t.1 - 1 - s + 1))).filter
              (fun x ↦ ν - 2 ≤ x.2),
            ((t.1 - 1 - x.1).choose x.2 : ℝ) * h ^ x.2 * (Real.sqrt m * ‖B‖ * ‖G‖ ^ (x.2 + 1))) =
          ∑ y ∈ (Finset.Ico (ν - 2) t.1).sigma (fun r ↦ Finset.range (t.1 - r)),
            ((t.1 - 1 - y.2).choose y.1 : ℝ) * h ^ y.1 * (Real.sqrt m * ‖B‖ * ‖G‖ ^ (y.1 + 1)) := by
        refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩)
          (fun x hx ↦ by
            rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx
            rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range]
            dsimp only
            omega)
          (fun x₁ _ x₂ _ h12 ↦ by
            cases x₁; cases x₂; simp only [Sigma.mk.injEq, heq_eq_eq] at h12
            rcases h12 with ⟨rfl, rfl⟩; rfl)
          (fun y hy ↦ by
            rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hy
            refine ⟨⟨y.2, y.1⟩, ?_, rfl⟩
            rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
            dsimp only
            omega)
          (fun _ _ ↦ rfl)
      rw [hbij]
      symm
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_sigma']
      refine Finset.sum_congr rfl fun ⟨r, s⟩ _ ↦ by ring
    have h_hockey : ∀ r ∈ Finset.Ico (ν - 2) t.1,
        (∑ s ∈ Finset.range (t.1 - r), ((t.1 - 1 - s).choose r : ℝ)) ≤
          (T.choose (r + 1) : ℝ) := by
      intro r hr
      have hr_lt : r < t.1 := (Finset.mem_Ico.mp hr).2
      have hbij :
          (∑ s ∈ Finset.range (t.1 - r), ((t.1 - 1 - s).choose r : ℝ)) =
          ∑ m' ∈ Finset.Ico r t.1, (m'.choose r : ℝ) := by
        refine Finset.sum_bij (fun s _ ↦ t.1 - 1 - s)
          (fun s hs ↦ by
            have := Finset.mem_range.mp hs
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (fun s₁ hs₁ s₂ hs₂ h12 ↦ by
            have h1 := Finset.mem_range.mp hs₁
            have h2 := Finset.mem_range.mp hs₂
            omega)
          (fun m' hm' ↦ by
            have h := Finset.mem_Ico.mp hm'
            exact ⟨t.1 - 1 - m', Finset.mem_range.mpr (by omega), by omega⟩)
          (fun _ _ ↦ rfl)
      rw [hbij]
      have hnat_eq : (∑ m' ∈ Finset.Ico r t.1, m'.choose r) = t.1.choose (r + 1) :=
        sum_Ico_choose_eq t.1 r
      have hcast_eq : (∑ m' ∈ Finset.Ico r t.1, (m'.choose r : ℝ)) =
          ((t.1.choose (r + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat_eq
      rw [hcast_eq]
      exact_mod_cast Nat.choose_le_choose (r + 1) (Nat.le_of_lt t.isLt)
    have h_Ico_le :
        h * ∑ r ∈ Finset.Ico (ν - 2) t.1,
          (∑ s ∈ Finset.range (t.1 - r), ((t.1 - 1 - s).choose r : ℝ)) *
            (h ^ r * (Real.sqrt m * ‖B‖ * ‖G‖ ^ (r + 1))) ≤
        Real.sqrt m * ‖B‖ *
          ∑ ℓ ∈ Finset.Ico (ν - 1) (T + 1), (T.choose ℓ : ℝ) * (h * ‖G‖) ^ ℓ := by
      have h1 :
          h * ∑ r ∈ Finset.Ico (ν - 2) t.1,
            (∑ s ∈ Finset.range (t.1 - r), ((t.1 - 1 - s).choose r : ℝ)) *
              (h ^ r * (Real.sqrt m * ‖B‖ * ‖G‖ ^ (r + 1))) ≤
          Real.sqrt m * ‖B‖ *
            ∑ r ∈ Finset.Ico (ν - 2) t.1, (T.choose (r + 1) : ℝ) * (h * ‖G‖) ^ (r + 1) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr ↦ ?_
        calc h * ((∑ s ∈ Finset.range (t.1 - r), ((t.1 - 1 - s).choose r : ℝ)) *
              (h ^ r * (Real.sqrt m * ‖B‖ * ‖G‖ ^ (r + 1))))
            = (∑ s ∈ Finset.range (t.1 - r), ((t.1 - 1 - s).choose r : ℝ)) *
                (Real.sqrt m * ‖B‖ * (h * ‖G‖) ^ (r + 1)) := by
              rw [mul_pow, pow_succ']; ring
          _ ≤ (T.choose (r + 1) : ℝ) * (Real.sqrt m * ‖B‖ * (h * ‖G‖) ^ (r + 1)) :=
              mul_le_mul_of_nonneg_right (h_hockey r hr) (by positivity)
          _ = Real.sqrt m * ‖B‖ * ((T.choose (r + 1) : ℝ) * (h * ‖G‖) ^ (r + 1)) := by ring
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hshift :
          (∑ r ∈ Finset.Ico (ν - 2) t.1, (T.choose (r + 1) : ℝ) * (h * ‖G‖) ^ (r + 1)) =
          ∑ ℓ ∈ Finset.Ico (ν - 1) (t.1 + 1), (T.choose ℓ : ℝ) * (h * ‖G‖) ^ ℓ := by
        refine Finset.sum_bij (fun r _ ↦ r + 1)
          (fun r hr ↦ by
            have h := Finset.mem_Ico.mp hr
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (fun r₁ _ r₂ _ h12 ↦ by omega)
          (fun ℓ hℓ ↦ by
            have h := Finset.mem_Ico.mp hℓ
            exact ⟨ℓ - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun _ _ ↦ rfl)
      rw [hshift]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
        (fun _ _ _ ↦ by positivity)
    have h_exp_bd :
        (∑ ℓ ∈ Finset.Ico (ν - 1) (T + 1), (T.choose ℓ : ℝ) * (h * ‖G‖) ^ ℓ) ≤
        ((h * T) ^ (ν - 1) * ‖G‖ ^ (ν - 1) / ((ν - 1).factorial : ℝ)) * Real.exp ‖G‖ := by
      have hshift2 :
          (∑ ℓ ∈ Finset.Ico (ν - 1) (T + 1), (T.choose ℓ : ℝ) * (h * ‖G‖) ^ ℓ) =
          ∑ k ∈ Finset.range (T + 1 - (ν - 1)),
            (T.choose ((ν - 1) + k) : ℝ) * (h * ‖G‖) ^ ((ν - 1) + k) := by
        refine Finset.sum_bij (fun ℓ _ ↦ ℓ - (ν - 1))
          (fun ℓ hℓ ↦ by
            have h := Finset.mem_Ico.mp hℓ
            exact Finset.mem_range.mpr (by omega))
          (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ h12 ↦ by
            have h1 := (Finset.mem_Ico.mp hℓ₁).1
            have h2 := (Finset.mem_Ico.mp hℓ₂).1
            omega)
          (fun k hk ↦ by
            have h := Finset.mem_range.mp hk
            exact ⟨(ν - 1) + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun ℓ hℓ ↦ by
            have h := (Finset.mem_Ico.mp hℓ).1
            rw [Nat.add_sub_of_le h])
      rw [hshift2]
      calc ∑ k ∈ Finset.range (T + 1 - (ν - 1)),
              (T.choose ((ν - 1) + k) : ℝ) * (h * ‖G‖) ^ ((ν - 1) + k)
          ≤ ∑ k ∈ Finset.range (T + 1 - (ν - 1)),
              ((h * T) ^ (ν - 1) * ‖G‖ ^ (ν - 1) / ((ν - 1).factorial : ℝ)) *
                (‖G‖ ^ k / (k.factorial : ℝ)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hch := choose_cast_le_pow_div_factorial T ((ν - 1) + k)
            have hfac_dvd := Nat.factorial_mul_factorial_dvd_factorial_add (ν - 1) k
            have hfac_le : ((ν - 1).factorial : ℝ) * (k.factorial : ℝ) ≤
                (((ν - 1) + k).factorial : ℝ) := by
              exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) hfac_dvd
            have hpow_le : (h * T * ‖G‖) ^ k ≤ ‖G‖ ^ k := by
              refine pow_le_pow_left₀ (by positivity) ?_ k
              calc h * T * ‖G‖ ≤ 1 * ‖G‖ :=
                    mul_le_mul_of_nonneg_right hhT (norm_nonneg G)
                _ = ‖G‖ := one_mul _
            calc (T.choose ((ν - 1) + k) : ℝ) * (h * ‖G‖) ^ ((ν - 1) + k)
                ≤ ((T : ℝ) ^ ((ν - 1) + k) / (((ν - 1) + k).factorial : ℝ)) *
                    (h * ‖G‖) ^ ((ν - 1) + k) :=
                  mul_le_mul_of_nonneg_right hch (by positivity)
              _ = (h * T * ‖G‖) ^ ((ν - 1) + k) / (((ν - 1) + k).factorial : ℝ) := by
                  rw [div_mul_eq_mul_div, ← mul_pow]; ring_nf
              _ ≤ (h * T * ‖G‖) ^ ((ν - 1) + k) /
                    (((ν - 1).factorial : ℝ) * (k.factorial : ℝ)) := by
                  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_le
              _ = ((h * T) ^ (ν - 1) * ‖G‖ ^ (ν - 1) / ((ν - 1).factorial : ℝ)) *
                    ((h * T * ‖G‖) ^ k / (k.factorial : ℝ)) := by
                  rw [pow_add, mul_pow, mul_pow]
                  ring
              _ ≤ ((h * T) ^ (ν - 1) * ‖G‖ ^ (ν - 1) / ((ν - 1).factorial : ℝ)) *
                    (‖G‖ ^ k / (k.factorial : ℝ)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact div_le_div_of_nonneg_right hpow_le (by positivity)
        _ = ((h * T) ^ (ν - 1) * ‖G‖ ^ (ν - 1) / ((ν - 1).factorial : ℝ)) *
              ∑ k ∈ Finset.range (T + 1 - (ν - 1)), ‖G‖ ^ k / (k.factorial : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ ((h * T) ^ (ν - 1) * ‖G‖ ^ (ν - 1) / ((ν - 1).factorial : ℝ)) * Real.exp ‖G‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.sum_le_exp_of_nonneg (norm_nonneg G) _
    calc |wCoeff t|
        ≤ h * ∑ s ∈ Finset.range t.1, ∑ r ∈ Finset.range (t.1 - 1 - s + 1),
            if ν - 2 ≤ r then
              ((t.1 - 1 - s).choose r : ℝ) * h ^ r * (Real.sqrt m * ‖B‖ * ‖G‖ ^ (r + 1))
            else 0 := h_abs_w
      _ = h * ∑ r ∈ Finset.Ico (ν - 2) t.1,
            (∑ s ∈ Finset.range (t.1 - r), ((t.1 - 1 - s).choose r : ℝ)) *
              (h ^ r * (Real.sqrt m * ‖B‖ * ‖G‖ ^ (r + 1))) := by rw [h_swap]
      _ ≤ Real.sqrt m * ‖B‖ *
            ∑ ℓ ∈ Finset.Ico (ν - 1) (T + 1), (T.choose ℓ : ℝ) * (h * ‖G‖) ^ ℓ := h_Ico_le
      _ ≤ Real.sqrt m * ‖B‖ *
            (((h * T) ^ (ν - 1) * ‖G‖ ^ (ν - 1) / ((ν - 1).factorial : ℝ)) * Real.exp ‖G‖) :=
          mul_le_mul_of_nonneg_left h_exp_bd (by positivity)
      _ = C_obs * (h * T) ^ (ν - 1) := by dsimp only [C_obs]; ring
  refine (l2OpNorm_le_frobeniusNorm (Matrix.vecMulVec q wCoeff)).trans ?_
  rw [frobeniusNorm_def, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hq_sq : ∑ i : Fin n, q i ^ 2 = 1 := by
    have h1 := l2VecNorm_sq q
    rw [hq, one_pow] at h1
    exact h1.symm
  calc ∑ i : Fin n, ∑ t : Fin T, Matrix.vecMulVec q wCoeff i t ^ 2
      = ∑ i : Fin n, ∑ t : Fin T, q i ^ 2 * wCoeff t ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Matrix.vecMulVec_apply]; ring
    _ = (∑ i : Fin n, q i ^ 2) * (∑ t : Fin T, wCoeff t ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
    _ = ∑ t : Fin T, wCoeff t ^ 2 := by rw [hq_sq, one_mul]
    _ ≤ ∑ _t : Fin T, (C_obs * (h * T) ^ (ν - 1)) ^ 2 := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoeff_bd t) 2
    _ = (T : ℝ) * (C_obs * (h * T) ^ (ν - 1)) ^ 2 := by simp
    _ = (C_obs * (h * T) ^ (ν - 1) * Real.sqrt T) ^ 2 := by
        conv_rhs => rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
        ring

/-- Causal duration obstruction (`\eqref{eq:slow-causal}`): when `\nu(G, B) \ge 2`, there exists
`\beta > 0` such that for every `h > 0`, every horizon `T \ge 1`, every `\kappa \ge 0`, and every
deterministic causal policy `\pi`,
`\varepsilon_T^\kappa(\pi; I + h G, B) \le \beta \min\{1, (h T)^{\nu - 1}\}`. -/
theorem slow_causal_obstruction {n m : ℕ} [NeZero n]
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (_hctrl : G.IsControllable B) (hν : 2 ≤ controllabilityDepth G B) :
    ∃ β > 0, ∀ (κ : ℝ) (_hκ : 0 ≤ κ) (h : ℝ) (_hh : 0 < h) (T : ℕ) (_hT : 1 ≤ T)
      (π : Matrix (Fin n) (Fin (T + 1)) ℝ → Matrix (Fin m) (Fin T) ℝ)
      (_hπ : IsCausalPolicy π),
      tolerance κ T π (slowStateMatrix G h) B ≤
        β * min 1 ((h * T) ^ (controllabilityDepth G B - 1)) := by
  set ν := controllabilityDepth G B
  obtain ⟨q, hq_unit, hq_null⟩ := exists_unit_left_null_of_lt_controllabilityDepth hν
  have hqB : q ᵥ* B = 0 := by
    simpa using hq_null 0 (by omega)
  let C_obs := Real.sqrt m * ‖B‖ * ‖G‖ ^ (ν - 1) * Real.exp ‖G‖ / ((ν - 1).factorial : ℝ)
  let β := max (Real.sqrt m * ‖B‖) C_obs + 1
  refine ⟨β, by positivity, fun κ hκ h hh T hT π hπ ↦ ?_⟩
  have hbase : tolerance κ T π (slowStateMatrix G h) B ≤ β * 1 := by
    rw [mul_one]
    exact (tolerance_le_sqrt_mul_l2OpNorm hκ hπ _ B).trans (by
      have hle : Real.sqrt m * ‖B‖ ≤ max (Real.sqrt m * ‖B‖) C_obs := le_max_left _ _
      dsimp only [β]
      linarith)
  by_cases hhT : h * T ≤ 1
  · let A' := slowAlternativeMatrix q G h
    obtain ⟨run', hrun', _⟩ := existsUnique_physicalRun hπ A' B 0 0
    let x' := run'.1
    let xTilde' := run'.2.1
    let U' := run'.2.2
    have hrun'_decomp := isPhysicalRun_iff.mp hrun'
    have hx'0 : ∀ i : Fin n, x' i 0 = 0 := hrun'_decomp.1
    have hxTilde'_eq : xTilde' = x' := by simpa using hrun'_decomp.2.1
    have hU'_eq : U' = π xTilde' := hrun'_decomp.2.2.1
    have hdyn' : nextBlock x' = A' * prevBlock x' + B * U' := by
      simpa using hrun'_decomp.2.2.2
    have hx'_traj : x' = stateTrajMat A' B U' 0 := by
      ext i ⟨k, hk⟩
      revert i
      induction k with
      | zero =>
        intro i
        change x' i 0 = stateTrajMat A' B U' 0 i 0
        rw [hx'0 i, stateTrajMat_zero]
      | succ k ih =>
        intro i
        let s : Fin T := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        have h1 := congrFun (congrFun hdyn' i) s
        have h2 := congrFun (congrFun (nextBlock_stateTrajMat A' B U' 0) i) s
        simp only [nextBlock_apply, prevBlock_apply, Matrix.add_apply, Matrix.zero_apply,
          add_zero, Matrix.mul_apply] at h1 h2
        change x' i s.succ = stateTrajMat A' B U' 0 i s.succ
        rw [h1, h2]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj := ih (Nat.lt_trans s.isLt (Nat.lt_succ_self T)) j
        exact congrArg (fun z ↦ A' i j * z) hj
    let wCoeff : Fin T → ℝ := fun t ↦ - h * (q ⬝ᵥ (G *ᵥ colVec x' t.castSucc))
    let W : Matrix (Fin n) (Fin T) ℝ := Matrix.vecMulVec q wCoeff
    have hrun_Ah : IsPhysicalRun π (slowStateMatrix G h) B W 0 x' x' U' := by
      rw [isPhysicalRun_iff]
      refine ⟨hx'0, (add_zero x').symm, by rwa [hxTilde'_eq] at hU'_eq, ?_⟩
      ext i t
      have hd := congrFun (congrFun hdyn' i) t
      simp only [nextBlock_apply, prevBlock_apply, Matrix.add_apply, Matrix.mul_apply] at hd ⊢
      rw [hd]
      have hvec_id :
          (∑ j : Fin n, A' i j * x' j t.castSucc) =
          (∑ j : Fin n, slowStateMatrix G h i j * x' j t.castSucc) + W i t := by
        simp only [A', slowAlternativeMatrix_apply, slowStateMatrix_apply, W,
          Matrix.vecMulVec_apply, wCoeff, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply,
          Matrix.vecMulVec_mul, vecMul, dotProduct, mulVec, colVec_apply]
        calc ∑ j : Fin n,
                ((1 : Matrix (Fin n) (Fin n) ℝ) i j +
                  h * (G i j - q i * ∑ l : Fin n, q l * G l j)) *
                  x' j t.castSucc
            = ∑ j : Fin n,
                (((1 : Matrix (Fin n) (Fin n) ℝ) i j + h * G i j) * x' j t.castSucc -
                  h * (q i * ∑ l : Fin n, q l * G l j) * x' j t.castSucc) := by
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (∑ j : Fin n,
                ((1 : Matrix (Fin n) (Fin n) ℝ) i j + h * G i j) * x' j t.castSucc) -
              ∑ j : Fin n, h * (q i * ∑ l : Fin n, q l * G l j) * x' j t.castSucc :=
              Finset.sum_sub_distrib _ _
          _ = (∑ j : Fin n,
                ((1 : Matrix (Fin n) (Fin n) ℝ) i j + h * G i j) * x' j t.castSucc) +
              q i * (-h * ∑ l : Fin n, q l * ∑ j : Fin n, G l j * x' j t.castSucc) := by
              rw [sub_eq_add_neg]
              congr 1
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hvec_id]
      ring
    have hT_pos : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    let eps := ‖W‖ / Real.sqrt T
    have heps0 : 0 ≤ eps := div_nonneg (norm_nonneg W) hT_pos.le
    have heps_mul : eps * Real.sqrt T = ‖W‖ := div_mul_cancel₀ _ hT_pos.ne'
    have hnot_cert : ¬ IsCertifiedLevel κ T π (slowStateMatrix G h) B eps := by
      intro hcert
      rw [isCertifiedLevel_iff] at hcert
      have hcompat :=
        hcert.2 W 0 x' x' U' hrun_Ah (by rw [heps_mul]) (by rw [norm_zero]; positivity)
      rw [isCertifiable_iff] at hcompat
      have hmemA' : (A',
        B) ∈ compatibilitySet (eps * Real.sqrt T) (κ * eps * Real.sqrt T) x' U' := by
        refine mem_compatibilitySet_iff.mpr ⟨x', 0, 0, hx'0, by simpa using hdyn',
          (add_zero x').symm, ?_, ?_⟩
        · rw [norm_zero]; positivity
        · rw [norm_zero]; positivity
      rcases hcompat.2 with ⟨K, P, hKP⟩
      exact not_isSchurStable_slowAlternativeMatrix_add_mul hq_unit hqB h K
        (hKP.isSchurStable hmemA')
    have htol_le : tolerance κ T π (slowStateMatrix G h) B ≤ eps :=
      tolerance_le_of_not_isCertifiedLevel heps0 hnot_cert
    have hU'_bound : ∀ t : Fin T, ‖colVec U' t‖ ≤ 1 := by
      rw [isCausalPolicy_iff] at hπ
      rw [hU'_eq]
      exact fun t ↦ hπ.1 xTilde' t
    have hW_bound := slow_disturbance_norm_le hT hν hq_unit hq_null hh hhT hU'_bound
    dsimp only at hW_bound
    rw [← hx'_traj] at hW_bound
    have heps_le : eps ≤ β * (h * T) ^ (ν - 1) := by
      dsimp only [eps]
      rw [div_le_iff₀ hT_pos]
      refine hW_bound.trans (mul_le_mul_of_nonneg_right ?_ hT_pos.le)
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hle : C_obs ≤ max (Real.sqrt m * ‖B‖) C_obs := le_max_right _ _
      dsimp only [β]
      linarith
    rcases le_total 1 ((h * T) ^ (ν - 1)) with hmin1 | hmin2
    · rw [min_eq_left hmin1]
      exact hbase
    · rw [min_eq_right hmin2]
      exact htol_le.trans heps_le
  · push Not at hhT
    have hge1 : 1 ≤ (h * T) ^ (ν - 1) := one_le_pow₀ hhT.le
    rw [min_eq_left hge1]
    exact hbase

/-- For every `h : ℝ`, the causal oracle tolerance on `(I + h G, B)` is bounded by the uniform
constant `\sqrt{m} \|B\|`. -/
theorem oracleTolerance_slow_le_const {n m : ℕ} [NeZero n]
    (G : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (h : ℝ) :
    oracleTolerance (slowStateMatrix G h) B ≤ Real.sqrt m * ‖B‖ :=
  oracleTolerance_le_sqrt_mul_l2OpNorm (slowStateMatrix G h) B

/-- For `\nu(G, B) \ge 2`, the shortest exact-state pulse sequence `U_{\mathrm{exact}}` suffers
an `O(h^{\nu - 1})` tolerance decay as `h \downarrow 0`. -/
theorem exactPulseTolerance_slow_le {n m : ℕ} [NeZero n]
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : G.IsControllable B) (hν : 2 ≤ controllabilityDepth G B) :
    ∃ C > 0, ∀ (h : ℝ) (_hh : 0 < h),
      exactPulseTolerance (slowStateMatrix G h) B ≤
        C * h ^ (controllabilityDepth G B - 1) := by
  obtain ⟨β, hβ, hobs⟩ := slow_causal_obstruction hctrl hν
  set ν := controllabilityDepth G B
  let T := m * n + 1
  have hT : 1 ≤ T := by omega
  have hπ : IsCausalPolicy (n := n) (predeterminedPolicy (exactPulseInput n m)) :=
    isCausalPolicy_predeterminedPolicy (exactPulseInput_colVec_norm_le_one n m)
  refine ⟨β * (T : ℝ) ^ (ν - 1), mul_pos hβ (pow_pos (by positivity) _), fun h hh ↦ ?_⟩
  rw [exactPulseTolerance_def]
  refine (hobs 0 le_rfl h hh T hT _ hπ).trans ?_
  calc β * min 1 ((h * T) ^ (ν - 1))
      ≤ β * (h * T) ^ (ν - 1) := mul_le_mul_of_nonneg_left (min_le_right _ _) hβ.le
    _ = β * (T : ℝ) ^ (ν - 1) * h ^ (ν - 1) := by rw [mul_pow]; ring

/-- For `\nu(G, B) \ge 2` and every `\kappa \ge 0`, the shortest measured-state pulse sequence
`U_{\mathrm{meas}}` suffers an `O(h^{\nu - 1})` tolerance decay as `h \downarrow 0`. -/
theorem measPulseTolerance_slow_le {n m : ℕ} [NeZero n] [NeZero m]
    {G : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hctrl : G.IsControllable B) (hν : 2 ≤ controllabilityDepth G B) :
    ∃ C > 0, ∀ (κ : ℝ) (_hκ : 0 ≤ κ) (h : ℝ) (_hh : 0 < h),
      measPulseTolerance κ (slowStateMatrix G h) B ≤
        C * h ^ (controllabilityDepth G B - 1) := by
  obtain ⟨β, hβ, hobs⟩ := slow_causal_obstruction hctrl hν
  set ν := controllabilityDepth G B
  let T := m * (n + 1)
  have hT : 1 ≤ T := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne m)) (Nat.succ_pos n)
  have hπ : IsCausalPolicy (n := n) (predeterminedPolicy (measPulseInput n m)) :=
    isCausalPolicy_predeterminedPolicy (measPulseInput_colVec_norm_le_one n m)
  refine ⟨β * (T : ℝ) ^ (ν - 1), mul_pos hβ (pow_pos (by positivity) _), fun κ hκ h hh ↦ ?_⟩
  rw [measPulseTolerance_def]
  refine (hobs κ hκ h hh T hT _ hπ).trans ?_
  calc β * min 1 ((h * T) ^ (ν - 1))
      ≤ β * (h * T) ^ (ν - 1) := mul_le_mul_of_nonneg_left (min_le_right _ _) hβ.le
    _ = β * (T : ℝ) ^ (ν - 1) * h ^ (ν - 1) := by rw [mul_pow]; ring

end CausalObstruction

end Papers.arxiv_2610_02187
