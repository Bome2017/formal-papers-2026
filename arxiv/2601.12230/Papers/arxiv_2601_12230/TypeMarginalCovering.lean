module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Koki Takahashi, Shun Watanabe, "Classical-Quantum Channel Resolvability Using Matrix Multiplicative
Weight Update Algorithm", arXiv:2601.12230 (v1), https://arxiv.org/abs/2601.12230.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_12230.FixedTypeResolvability
import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Type-Marginal Decomposition and Classical Diagonal MWU Soft Covering

This module formalizes the type-marginal decomposition and classical soft covering lemma used in
Section V-B of `arXiv:2601.12230v1`:

1. **Type-marginal decomposition (`typeMarginal`, `condTypeDist`,
   `channelOutput_eq_sum_typeMarginal`)**:
   decomposing any `n`-letter input distribution $p_n$ on $\mathcal{X}^n$ into `typeMarginal p`
   and conditional fixed-type distributions `condTypeDist p T`.
2. **Classical diagonal MWU soft covering (`typeMarginalCodebook`,
   `classical_mwu_type_soft_covering`)**:
   applying `softCoveringCodebook` to diagonal projectors on the support of $p_{\mathcal{T}}$
   to obtain $d_{\mathrm{var}}(p_{\mathcal{T}}, R_{\mathcal{C}'}) \le 2\varepsilon' + \tau'$.

## Main declarations

- `Papers.arxiv_2601_12230.typeMarginal`
- `Papers.arxiv_2601_12230.condTypeDist`
- `Papers.arxiv_2601_12230.typeMarginalCodebook`
- `Papers.arxiv_2601_12230.classical_mwu_type_soft_covering`
-/

public section

noncomputable section

open Filter Matrix ProbabilityTheory Set Topology
open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Papers.arxiv_2601_12230

/-! ### 1. Type Marginal and Conditional Fixed-Type Distributions -/

section TypeDecomposition

/-- The induced marginal distribution $p_{\mathcal{T}}(T) = \sum_{x^n \in \mathcal{X}_T^n} p_n(x^n)$
on the finite set of $n$-types `NType X n`. -/
def typeMarginal {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (p : (Fin n → X) → ℝ) (T : NType X n) : ℝ :=
  ∑ xSeq ∈ Finset.univ.filter (fun xSeq : Fin n → X ↦ seqType xSeq = T.1), p xSeq

theorem typeMarginal_def {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (p : (Fin n → X) → ℝ) (T : NType X n) :
    typeMarginal p T =
      ∑ xSeq ∈ Finset.univ.filter (fun xSeq : Fin n → X ↦ seqType xSeq = T.1), p xSeq := by
  rfl

theorem typeMarginal_nonneg {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    {p : (Fin n → X) → ℝ} (hp : ∀ xSeq, 0 ≤ p xSeq) (T : NType X n) :
    0 ≤ typeMarginal p T :=
  Finset.sum_nonneg fun xSeq _ ↦ hp xSeq

theorem sum_typeMarginal_eq_sum {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (p : (Fin n → X) → ℝ) :
    ∑ T : NType X n, typeMarginal p T = ∑ xSeq : Fin n → X, p xSeq := by
  classical
  let φ : (Fin n → X) → NType X n := fun xSeq ↦ ⟨seqType xSeq, isNType_seqType xSeq⟩
  have hfiber : ∀ T : NType X n,
      typeMarginal p T = ∑ xSeq ∈ Finset.univ.filter (fun xSeq ↦ φ xSeq = T), p xSeq := by
    intro T
    rw [typeMarginal_def]
    congr 1
    ext xSeq
    simp [φ, Subtype.ext_iff]
  simp_rw [hfiber]
  exact Finset.sum_fiberwise Finset.univ φ p

theorem isProbDist_typeMarginal {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    {p : (Fin n → X) → ℝ} (hp : IsProbDist p) : IsProbDist (typeMarginal p) := by
  rw [isProbDist_iff]
  refine ⟨typeMarginal_nonneg hp.nonneg, ?_⟩
  rw [sum_typeMarginal_eq_sum, hp.sum_eq_one]

/-- Conditional input distribution $p_n^T$ on $\mathcal{X}_T^n$: equals
$p_n(x^n) / p_{\mathcal{T}}(T)$ when $p_{\mathcal{T}}(T) > 0$, and the uniform distribution on
$\mathcal{X}_T^n$ when $p_{\mathcal{T}}(T) = 0$. -/
def condTypeDist {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (p : (Fin n → X) → ℝ) (T : NType X n) (xSeq : typeClass n T.1) : ℝ :=
  if 0 < typeMarginal p T then
    p xSeq.1 / typeMarginal p T
  else
    (Fintype.card (typeClass n T.1) : ℝ)⁻¹

theorem isProbDist_condTypeDist {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    {p : (Fin n → X) → ℝ} (hp : IsProbDist p) (T : NType X n) :
    IsProbDist (condTypeDist p T) := by
  classical
  have : Nonempty (typeClass n T.1) := typeClass_nonempty_of_isNType T.2
  rw [isProbDist_iff]
  by_cases hpos : 0 < typeMarginal p T
  · refine ⟨fun xSeq ↦ ?_, ?_⟩
    · simp only [condTypeDist, ite_eq_left hpos]
      exact div_nonneg (hp.nonneg _) hpos.le
    · simp only [condTypeDist, ite_eq_left hpos, ← Finset.sum_div]
      have hsum : ∑ xSeq : typeClass n T.1, p xSeq.1 = typeMarginal p T := by
        have hfilt :
            Finset.univ.filter (fun xSeq : Fin n → X ↦ seqType xSeq = T.1) =
              Finset.univ.filter (fun xSeq : Fin n → X ↦ xSeq ∈ typeClass n T.1) := by
          ext xSeq
          simp [mem_typeClass_iff]
        rw [typeMarginal_def, hfilt,
          ← Finset.sum_subtype (p := fun xSeq ↦ xSeq ∈ typeClass n T.1)
            (Finset.univ.filter (fun xSeq : Fin n → X ↦ xSeq ∈ typeClass n T.1))
            (fun _ ↦ Finset.mem_filter_univ _) p]
      rw [hsum, div_self hpos.ne']
  · refine ⟨fun xSeq ↦ ?_, ?_⟩
    · simp only [condTypeDist, ite_eq_right hpos]
      positivity
    · simp only [condTypeDist, ite_eq_right hpos, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : (Fintype.card (typeClass n T.1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact mul_inv_cancel₀ hcard

theorem typeMarginal_mul_condTypeDist {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    {p : (Fin n → X) → ℝ} (hp : IsProbDist p) (T : NType X n) (xSeq : typeClass n T.1) :
    typeMarginal p T * condTypeDist p T xSeq = p xSeq.1 := by
  by_cases hpos : 0 < typeMarginal p T
  · simp only [condTypeDist, ite_eq_left hpos]
    exact mul_div_cancel₀ _ hpos.ne'
  · have hzero : typeMarginal p T = 0 :=
      le_antisymm (not_lt.mp hpos) (typeMarginal_nonneg hp.nonneg T)
    rw [hzero, zero_mul]
    have hsum0 :
        ∑ y ∈ Finset.univ.filter (fun y : Fin n → X ↦ seqType y = T.1), p y = 0 := by
      simpa [typeMarginal_def] using hzero
    have hmem : xSeq.1 ∈ Finset.univ.filter (fun y : Fin n → X ↦ seqType y = T.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_typeClass_iff.mp xSeq.2⟩
    symm
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hp.nonneg y).mp hsum0 xSeq.1 hmem

theorem channelOutput_eq_sum_typeMarginal {X d : Type*} [Fintype X] [DecidableEq X]
    {n : ℕ} (W : X → Matrix d d ℂ) {p : (Fin n → X) → ℝ} (hp : IsProbDist p) :
    channelOutput (channelTensorState W) p =
      ∑ T : NType X n,
        typeMarginal p T •
          channelOutput (channelTensorState W) (extendTypeClassDist (condTypeDist p T)) := by
  classical
  let φ : (Fin n → X) → NType X n := fun xSeq ↦ ⟨seqType xSeq, isNType_seqType xSeq⟩
  rw [channelOutput_def, ← Finset.sum_fiberwise Finset.univ φ]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  let _ : Nonempty (typeClass n T.1) := typeClass_nonempty_of_isNType T.2
  rw [channelOutput_extendTypeClassDist T.2 W (condTypeDist p T), channelOutput_def,
    Finset.smul_sum]
  have hfilter :
      ∑ xSeq ∈ Finset.univ.filter (fun xSeq ↦ φ xSeq = T), p xSeq • channelTensorState W xSeq =
        ∑ xSeq ∈ Finset.univ.filter (fun xSeq : Fin n → X ↦ xSeq ∈ typeClass n T.1),
          p xSeq • channelTensorState W xSeq := by
    congr 1
    ext xSeq
    simp [φ, Subtype.ext_iff, mem_typeClass_iff]
  rw [hfilter, Finset.sum_subtype (p := fun xSeq ↦ xSeq ∈ typeClass n T.1)
    (Finset.univ.filter (fun xSeq : Fin n → X ↦ xSeq ∈ typeClass n T.1))
    (fun _ ↦ Finset.mem_filter_univ _) (fun xSeq ↦ p xSeq • channelTensorState W xSeq)]
  refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
  rw [smul_smul, typeMarginal_mul_condTypeDist hp T xSeq]

end TypeDecomposition

/-! ### 2. Classical Diagonal MWU Soft Covering for Type Marginals -/

section TypeSoftCovering

/-- Rank-1 diagonal projector $E_t = \mathrm{diag}(\mathbf{1}_{s = t})$ used to simulate a
distribution on a finite index set via `softCoveringCodebook`. -/
def diagonalTypeEdge {ι : Type*} [DecidableEq ι] (t : ι) : Matrix ι ι ℂ :=
  Matrix.diagonal fun s ↦ if s = t then 1 else 0

theorem posSemidef_diagonalTypeEdge {ι : Type*} [DecidableEq ι] (t : ι) :
    (diagonalTypeEdge t).PosSemidef := by
  refine PosSemidef.diagonal fun s ↦ ?_
  split_ifs <;> simp

theorem channelOutput_diagonalTypeEdge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) :
    channelOutput diagonalTypeEdge q = Matrix.diagonal fun s ↦ (q s : ℂ) := by
  rw [channelOutput_def]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, diagonalTypeEdge, Matrix.diagonal_apply,
    Complex.real_smul]
  by_cases hij : i = j
  · subst hij
    simp [Finset.sum_ite_eq]
  · simp [hij]

theorem codebookOutput_diagonalTypeEdge {ι : Type*} [DecidableEq ι]
    {L : ℕ} (C : Fin L → ι) :
    codebookOutput diagonalTypeEdge C =
      Matrix.diagonal fun s ↦
        ((L : ℝ)⁻¹ * ((Finset.univ.filter fun l : Fin L ↦ C l = s).card : ℝ) : ℂ) := by
  rw [codebookOutput_def]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, diagonalTypeEdge, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Finset.sum_boole, eq_comm, Complex.real_smul, Complex.ofReal_natCast]
  · simp [hij]

/-- Type codebook of size `L'` simulating `q : NType X n → ℝ` via `softCoveringCodebook` on the
heavy-type support `{T : NType X n // τ' / (n + 1)^|X| < q T}` with `diagonalTypeEdge`. -/
def typeMarginalCodebook {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {n : ℕ} (ε' τ' : ℝ) (q : NType X n → ℝ) (L' : ℕ) : Fin L' → NType X n :=
  let thresh : ℝ := τ' / ((n + 1 : ℝ) ^ Fintype.card X)
  let Supp := {T : NType X n // thresh < q T}
  let _ : DecidableEq Supp := Classical.decEq Supp
  @dite _ (Nonempty Supp) (Classical.dec _)
    (fun hne ↦
      let _ : Nonempty Supp := hne
      let Z : ℝ := ∑ T : Supp, q T.1
      let q_supp : Supp → ℝ := fun T ↦ q T.1 / Z
      fun l ↦ (softCoveringCodebook ε' diagonalTypeEdge q_supp L' l).1)
    (fun _ ↦ fun _ ↦ (nType_nonempty n).some)

/-- **Classical diagonal MWU soft covering for type distributions** (Section V-B of
`arXiv:2601.12230v1`; Takahashi–Watanabe 2025, Section 6): `typeMarginalCodebook` of size
$L' \ge (n+1)^{|\mathcal{X}|} |\mathcal{X}| \ln(n+1) / (\varepsilon'^2 \tau')$ approximates `q`
within total variation distance $2\varepsilon' + \tau'$. -/
theorem classical_mwu_type_soft_covering {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {n : ℕ} {q : NType X n → ℝ} (hq : IsProbDist q)
    {ε' τ' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1 / 2)
    (hτ'0 : 0 < τ') (hτ'1 : τ' ≤ 1)
    {L' : ℕ} (hL'0 : 0 < L')
    (hL' : ((n + 1 : ℝ) ^ Fintype.card X) *
        ((Fintype.card X : ℝ) * Real.log (n + 1)) / (ε' ^ 2 * τ') ≤ L') :
    let C' := typeMarginalCodebook ε' τ' q L'
    (1 / 2 : ℝ) * ∑ T : NType X n,
        |q T - (L' : ℝ)⁻¹ * ((Finset.univ.filter fun l : Fin L' ↦ C' l = T).card : ℝ)| ≤
      2 * ε' + τ' := by
  classical
  have hpow_pos : (0 : ℝ) < (n + 1 : ℝ) ^ Fintype.card X := by positivity
  let thresh : ℝ := τ' / ((n + 1 : ℝ) ^ Fintype.card X)
  have hthresh_pos : 0 < thresh := div_pos hτ'0 hpow_pos
  have htail_le :
      ∑ T ∈ Finset.univ.filter (fun T : NType X n ↦ ¬ thresh < q T), q T ≤ τ' := by
    calc ∑ T ∈ Finset.univ.filter (fun T : NType X n ↦ ¬ thresh < q T), q T
        ≤ ∑ _T ∈ Finset.univ.filter (fun T : NType X n ↦ ¬ thresh < q T), thresh := by
            refine Finset.sum_le_sum fun T hT ↦ ?_
            exact not_lt.mp (Finset.mem_filter.mp hT).2
      _ = ((Finset.univ.filter (fun T : NType X n ↦ ¬ thresh < q T)).card : ℝ) * thresh := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card (NType X n) : ℝ) * thresh := by
            gcongr
            exact Finset.card_filter_le _ _
      _ ≤ ((n + 1 : ℝ) ^ Fintype.card X) * thresh := by
            gcongr
            exact_mod_cast card_nType_le (X := X) n
      _ = τ' := by
            dsimp only [thresh]
            exact mul_div_cancel₀ τ' hpow_pos.ne'
  dsimp only []
  set C' := typeMarginalCodebook ε' τ' q L'
  let R' : NType X n → ℝ := fun T ↦
    (L' : ℝ)⁻¹ * ((Finset.univ.filter fun l : Fin L' ↦ C' l = T).card : ℝ)
  have hsum_R' : ∑ T : NType X n, R' T = 1 := by
    have hL'_pos : (0 : ℝ) < L' := Nat.cast_pos.mpr hL'0
    dsimp only [R']
    rw [← Finset.mul_sum]
    have hfib : ∑ T : NType X n, ((Finset.univ.filter fun l : Fin L' ↦ C' l = T).card : ℝ) =
        (L' : ℝ) := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := C') (t := Finset.univ)
        (fun l _ ↦ Finset.mem_univ _)).symm.trans (by simp)
    rw [hfib, inv_mul_cancel₀ hL'_pos.ne']
  let Supp := {T : NType X n // thresh < q T}
  by_cases hSupp_ne : Nonempty Supp
  · let _ : Nonempty Supp := hSupp_ne
    let Z : ℝ := ∑ T : Supp, q T.1
    have hZ_eq_filter :
        Z = ∑ T ∈ Finset.univ.filter (fun T : NType X n ↦ thresh < q T), q T := by
      dsimp only [Z]
      rw [Finset.sum_subtype (p := fun T ↦ thresh < q T)
        (Finset.univ.filter (fun T : NType X n ↦ thresh < q T))
        (fun _ ↦ Finset.mem_filter_univ _) q]
    have hZ_pos : 0 < Z := by
      obtain ⟨T₀⟩ := hSupp_ne
      have hle : q T₀.1 ≤ Z :=
        Finset.single_le_sum (fun T _ ↦ hq.nonneg T.1) (Finset.mem_univ T₀)
      exact lt_of_lt_of_le (lt_trans hthresh_pos T₀.2) hle
    have hZ_le_one : Z ≤ 1 := by
      rw [hZ_eq_filter, ← hq.sum_eq_one]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun T _ _ ↦ hq.nonneg T
    have hone_sub_Z : 1 - Z ≤ τ' := by
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (NType X n))) (p := fun T ↦ thresh < q T) q
      rw [hq.sum_eq_one, ← hZ_eq_filter] at hsplit
      linarith
    let q_supp : Supp → ℝ := fun T ↦ q T.1 / Z
    have hq_supp : IsProbDist q_supp := by
      rw [isProbDist_iff]
      refine ⟨fun T ↦ div_nonneg (hq.nonneg T.1) hZ_pos.le, ?_⟩
      dsimp only [q_supp]
      rw [← Finset.sum_div, div_self hZ_pos.ne']
    have hsupp_range : ∀ T : Supp,
        (channelOutput diagonalTypeEdge q_supp).hermitianRangeProj * diagonalTypeEdge T =
          diagonalTypeEdge T := by
      intro T
      have hEp_diag : channelOutput diagonalTypeEdge q_supp =
          Matrix.diagonal fun s : Supp ↦ (q_supp s : ℂ) :=
        channelOutput_diagonalTypeEdge q_supp
      have hEp_herm : (channelOutput diagonalTypeEdge q_supp).IsHermitian := by
        rw [hEp_diag]
        ext i j
        simp only [conjTranspose_apply, Matrix.diagonal_apply]
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      have hmul_eq : channelOutput diagonalTypeEdge q_supp * diagonalTypeEdge T =
          (q_supp T : ℂ) • diagonalTypeEdge T := by
        rw [hEp_diag]
        ext i j
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, diagonalTypeEdge, Matrix.smul_apply,
          smul_eq_mul]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
          split_ifs with hiT
          · subst hiT; ring
          · simp
        · simp [hij]
      have hq_pos_T : 0 < q_supp T := div_pos (lt_trans hthresh_pos T.2) hZ_pos
      have hq_ne : (q_supp T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos_T.ne'
      calc (channelOutput diagonalTypeEdge q_supp).hermitianRangeProj * diagonalTypeEdge T
          = (channelOutput diagonalTypeEdge q_supp).hermitianRangeProj *
              ((q_supp T : ℂ)⁻¹ • ((q_supp T : ℂ) • diagonalTypeEdge T)) := by
              rw [smul_smul, inv_mul_cancel₀ hq_ne, one_smul]
        _ = (q_supp T : ℂ)⁻¹ •
              (((channelOutput diagonalTypeEdge q_supp).hermitianRangeProj *
                channelOutput diagonalTypeEdge q_supp) * diagonalTypeEdge T) := by
              rw [← hmul_eq, Matrix.mul_smul, Matrix.mul_assoc]
        _ = (q_supp T : ℂ)⁻¹ • ((q_supp T : ℂ) • diagonalTypeEdge T) := by
              rw [Matrix.hermitianRangeProj_mul_eq hEp_herm, hmul_eq]
        _ = diagonalTypeEdge T := by
              rw [smul_smul, inv_mul_cancel₀ hq_ne, one_smul]
    let B : ℝ := ((n + 1 : ℝ) ^ Fintype.card X) / τ'
    have hB_ge_one : 1 ≤ B := by
      have hpow1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ Fintype.card X :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp only [B]
      rw [one_le_div hτ'0]
      linarith
    have hdMax_le : Real.exp (dMax diagonalTypeEdge q_supp) ≤ B := by
      rw [dMax_def]
      by_cases hML : maxLambdaCost diagonalTypeEdge q_supp ≤ 1
      · exact (Real.exp_le_one_iff.mpr (Real.log_nonpos
          (maxLambdaCost_nonneg q_supp (fun T ↦ posSemidef_diagonalTypeEdge T)) hML)).trans
          hB_ge_one
      · push Not at hML
        rw [Real.exp_log (lt_trans zero_lt_one hML)]
        rw [maxLambdaCost_def]
        refine Finset.sup'_le _ _ fun T _ ↦ ?_
        rw [dite_eq_left
          (isHermitian_whitenedEdge q_supp (posSemidef_diagonalTypeEdge T).isHermitian)]
        refine maxEigenvalue_le_of_le_smul_one _ ?_
        rw [Matrix.le_iff]
        have hEp_diag : channelOutput diagonalTypeEdge q_supp =
            Matrix.diagonal fun s : Supp ↦ (q_supp s : ℂ) :=
          channelOutput_diagonalTypeEdge q_supp
        have hdiag_herm :
            (Matrix.diagonal fun s : Supp ↦ (q_supp s : ℂ)).IsHermitian := by
          ext a b
          simp only [conjTranspose_apply, Matrix.diagonal_apply]
          by_cases hab : b = a
          · subst hab; simp
          · simp [hab, Ne.symm hab]
        have hinv_diag :
            hermitianInvSqrt (channelOutput diagonalTypeEdge q_supp) =
              Matrix.diagonal fun s : Supp ↦ ((Real.sqrt (q_supp s))⁻¹ : ℂ) := by
          rw [hEp_diag, hermitianInvSqrt_def]
          set D : Matrix Supp Supp ℂ := Matrix.diagonal fun s : Supp ↦ (q_supp s : ℂ)
          ext i j
          let ej : EuclideanSpace ℂ Supp := (WithLp.equiv 2 (Supp → ℂ)).symm (Pi.single j 1)
          have heig : Matrix.toEuclideanLin D ej = (q_supp j : ℂ) • ej := by
            ext k
            simp only [D, ej, Matrix.toEuclideanLin]
            by_cases hjk : j = k <;> simp [hjk]
          have hcfc := hdiag_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul
            (fun x : ℝ ↦ (Real.sqrt x)⁻¹) heig
          have hentry := congrArg (fun v : EuclideanSpace ℂ Supp ↦ v.ofLp i) hcfc
          by_cases hij : i = j
          · subst hij
            have h1 : (cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) D) i i =
                ((Matrix.toEuclideanLin (cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) D)) ej).ofLp i := by
              simp [ej, Matrix.toEuclideanLin, Matrix.mulVec]
            have h2 : ((((Real.sqrt (Div.div (q i.1) Z))⁻¹ : ℝ) : ℂ) • ej).ofLp i =
                ((Real.sqrt (q_supp i))⁻¹ : ℂ) := by
              simp [ej, q_supp]
              rfl
            rw [Matrix.diagonal_apply_eq, h1, hentry]
            exact h2
          · simpa [ej, Matrix.toEuclideanLin, Matrix.mulVec_single,
              MulOpposite.op_one, one_mul, Matrix.diagonal_apply, Pi.single_apply, hij,
              Ne.symm hij] using hentry
        have hwh_diag :
            whitenedEdge diagonalTypeEdge q_supp T =
              Matrix.diagonal fun s : Supp ↦ if s = T then ((q_supp s)⁻¹ : ℂ) else 0 := by
          rw [whitenedEdge_def, hinv_diag]
          ext i j
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, diagonalTypeEdge]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, ite_mul, zero_mul, mul_ite, mul_zero,
              Finset.sum_ite_eq', Finset.mem_univ]
            split_ifs with hiT
            · subst hiT
              norm_cast
              have hq_pos_i : 0 < q_supp i := div_pos (lt_trans hthresh_pos i.2) hZ_pos
              have hsq : Real.sqrt (q_supp i) * Real.sqrt (q_supp i) = q_supp i :=
                Real.mul_self_sqrt hq_pos_i.le
              calc (Real.sqrt (q_supp i))⁻¹ * (1 : ℝ) * (Real.sqrt (q_supp i))⁻¹
                  = (Real.sqrt (q_supp i) * Real.sqrt (q_supp i))⁻¹ := by rw [mul_inv]; ring
                _ = (q_supp i)⁻¹ := by rw [hsq]
            · simp
          · simp [hij]
        rw [hwh_diag, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
        refine PosSemidef.diagonal fun s ↦ ?_
        simp only [Pi.zero_apply, Pi.smul_apply, Complex.real_smul, mul_one]
        split_ifs with hsT
        · subst hsT
          norm_cast
          rw [sub_nonneg]
          have hq_ge_thresh : thresh ≤ q_supp s := by
            calc thresh ≤ q s.1 := s.2.le
              _ ≤ q s.1 / Z := le_div_self (lt_trans hthresh_pos s.2).le hZ_pos hZ_le_one
          calc (q_supp s)⁻¹ ≤ thresh⁻¹ := inv_anti₀ hthresh_pos hq_ge_thresh
            _ = B := by dsimp only [thresh, B]; rw [inv_div]
        · norm_cast
          linarith
    have hcard_supp_le : Fintype.card Supp ≤ Fintype.card (NType X n) :=
      Fintype.card_subtype_le _
    have hcard_le : (Fintype.card Supp : ℝ) ≤ (n + 1 : ℝ) ^ Fintype.card X := by
      calc (Fintype.card Supp : ℝ) ≤ (Fintype.card (NType X n) : ℝ) :=
            Nat.cast_le.mpr hcard_supp_le
        _ ≤ (n + 1 : ℝ) ^ Fintype.card X := by exact_mod_cast card_nType_le (X := X) n
    have hcard_pos : 0 < Fintype.card Supp := Fintype.card_pos
    have hlog_le : Real.log (Fintype.card Supp) ≤ (Fintype.card X : ℝ) * Real.log (n + 1) := by
      have h1 := Real.log_le_log (Nat.cast_pos.mpr hcard_pos) hcard_le
      rwa [Real.log_pow] at h1
    have hL'_mwu : Real.exp (dMax diagonalTypeEdge q_supp) * Real.log (Fintype.card Supp) /
        ε' ^ 2 ≤ L' := by
      have hlog_nn : 0 ≤ Real.log (Fintype.card Supp) :=
        Real.log_nonneg (Nat.one_le_cast.mpr hcard_pos)
      have hnum_nn : 0 ≤ (Fintype.card X : ℝ) * Real.log (n + 1) := by
        have : 0 ≤ Real.log (n + 1) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
        positivity
      calc Real.exp (dMax diagonalTypeEdge q_supp) * Real.log (Fintype.card Supp) / ε' ^ 2
          ≤ B * ((Fintype.card X : ℝ) * Real.log (n + 1)) / ε' ^ 2 := by gcongr
        _ = ((n + 1 : ℝ) ^ Fintype.card X) *
              ((Fintype.card X : ℝ) * Real.log (n + 1)) / (ε' ^ 2 * τ') := by
            dsimp only [B]; ring
        _ ≤ L' := hL'
    set C'_supp := softCoveringCodebook ε' diagonalTypeEdge q_supp L'
    have hloew := channelOutput_sub_codebookOutput_le hε'0 hε'1 hq_supp
      (fun T ↦ posSemidef_diagonalTypeEdge T) hsupp_range hL'0 hL'_mwu
    rw [channelOutput_diagonalTypeEdge, codebookOutput_diagonalTypeEdge, Matrix.le_iff] at hloew
    let R_supp : Supp → ℝ := fun T ↦
      (L' : ℝ)⁻¹ * ((Finset.univ.filter fun l : Fin L' ↦ C'_supp l = T).card : ℝ)
    have hentry_le : ∀ T : Supp, q_supp T - R_supp T ≤ 2 * ε' * q_supp T := by
      intro T
      have hdiag := hloew.diag_nonneg (i := T)
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte,
        Complex.real_smul] at hdiag
      have hdiag' : 0 ≤ 2 * ε' * q_supp T - (q_supp T - R_supp T) := by
        dsimp only [R_supp]
        exact_mod_cast hdiag
      linarith
    have hsum_R_supp : ∑ T : Supp, R_supp T = 1 := by
      have hL'_pos : (0 : ℝ) < L' := Nat.cast_pos.mpr hL'0
      dsimp only [R_supp]
      rw [← Finset.mul_sum]
      have hfib : ∑ T : Supp, ((Finset.univ.filter fun l : Fin L' ↦ C'_supp l = T).card : ℝ) =
          (L' : ℝ) := by
        exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := C'_supp) (t := Finset.univ)
          (fun l _ ↦ Finset.mem_univ _)).symm.trans (by simp)
      rw [hfib, inv_mul_cancel₀ hL'_pos.ne']
    have htv_supp : (1 / 2 : ℝ) * ∑ T : Supp, |q_supp T - R_supp T| ≤ 2 * ε' := by
      have habs_id : ∀ T : Supp,
          |q_supp T - R_supp T| = 2 * max (q_supp T - R_supp T) 0 - (q_supp T - R_supp T) := by
        intro T
        by_cases h : 0 ≤ q_supp T - R_supp T
        · rw [abs_of_nonneg h, max_eq_left h]; ring
        · push Not at h
          rw [abs_of_neg h, max_eq_right h.le]; ring
      simp_rw [habs_id, Finset.sum_sub_distrib, ← Finset.mul_sum, hq_supp.sum_eq_one, hsum_R_supp,
        sub_self, sub_zero]
      have hmax_le : ∑ T : Supp, max (q_supp T - R_supp T) 0 ≤ 2 * ε' := by
        calc ∑ T : Supp, max (q_supp T - R_supp T) 0
            ≤ ∑ T : Supp, 2 * ε' * q_supp T := by
                refine Finset.sum_le_sum fun T _ ↦ ?_
                exact max_le (hentry_le T) (mul_nonneg (by linarith) (hq_supp.nonneg T))
          _ = 2 * ε' * ∑ T : Supp, q_supp T := by
                rw [← Finset.mul_sum]
          _ = 2 * ε' := by rw [hq_supp.sum_eq_one, mul_one]
      linarith
    have hC'_eq : ∀ l : Fin L', C' l = (C'_supp l).1 := fun l ↦ by
      dsimp only [C', typeMarginalCodebook]
      rw [dite_eq_left hSupp_ne]
      convert rfl
    have hsum_split :
        ∑ T : NType X n, |q T - R' T| =
          ∑ T ∈ Finset.univ.filter (fun T : NType X n ↦ ¬ thresh < q T), q T +
            ∑ T : Supp, |q T.1 - R_supp T| := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (NType X n))) (p := fun T ↦ thresh < q T), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hnot : ¬ thresh < q T := (Finset.mem_filter.mp hT).2
        have hR0 : R' T = 0 := by
          dsimp only [R']
          have hcard0 : (Finset.univ.filter fun l : Fin L' ↦ C' l = T).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro l _ hl
            have hgt : thresh < q (C' l) := by rw [hC'_eq l]; exact (C'_supp l).2
            rw [hl] at hgt
            exact hnot hgt
          simp [hcard0]
        rw [hR0, sub_zero, abs_of_nonneg (hq.nonneg T)]
      · rw [Finset.sum_subtype (p := fun T ↦ thresh < q T)
          (Finset.univ.filter (fun T : NType X n ↦ thresh < q T))
          (fun _ ↦ Finset.mem_filter_univ _) (fun T ↦ |q T - R' T|)]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        have hfilt : (Finset.univ.filter fun l : Fin L' ↦ C' l = T.1) =
            (Finset.univ.filter fun l : Fin L' ↦ C'_supp l = T) := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ Subtype.ext (by rw [← hC'_eq l]; exact h),
            fun h ↦ by rw [hC'_eq l, h]⟩
        simp [R', R_supp, hfilt]
    have hsupp_tri :
        ∑ T : Supp, |q T.1 - R_supp T| ≤ (1 - Z) + ∑ T : Supp, |q_supp T - R_supp T| := by
      calc ∑ T : Supp, |q T.1 - R_supp T|
          ≤ ∑ T : Supp, (|q T.1 - q_supp T| + |q_supp T - R_supp T|) :=
              Finset.sum_le_sum fun T _ ↦ abs_sub_le _ _ _
        _ = ∑ T : Supp, |q T.1 - q_supp T| + ∑ T : Supp, |q_supp T - R_supp T| :=
              Finset.sum_add_distrib
        _ = (1 - Z) + ∑ T : Supp, |q_supp T - R_supp T| := by
              congr 1
              have hterm : ∀ T : Supp, |q T.1 - q_supp T| = (1 - Z) * q_supp T := fun T ↦ by
                have hdiff : q_supp T - q T.1 = (1 - Z) * q_supp T := by
                  dsimp only [q_supp]
                  field_simp [hZ_pos.ne']
                rw [abs_sub_comm, hdiff,
                  abs_of_nonneg (mul_nonneg (by linarith) (hq_supp.nonneg T))]
              simp_rw [hterm, ← Finset.mul_sum, hq_supp.sum_eq_one, mul_one]
    have htail_eq :
        ∑ T ∈ Finset.univ.filter (fun T : NType X n ↦ ¬ thresh < q T), q T = 1 - Z := by
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (NType X n))) (p := fun T ↦ thresh < q T) q
      rw [hq.sum_eq_one, ← hZ_eq_filter] at hsplit
      linarith
    rw [hsum_split, htail_eq]
    linarith
  · have hfilt_all :
        Finset.univ.filter (fun T : NType X n ↦ ¬ thresh < q T) = Finset.univ := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact fun hlt ↦ hSupp_ne ⟨T, hlt⟩
    have hone_le_tau : (1 : ℝ) ≤ τ' := by
      calc (1 : ℝ) = ∑ T : NType X n, q T := hq.sum_eq_one.symm
        _ = ∑ T ∈ Finset.univ.filter (fun T : NType X n ↦ ¬ thresh < q T), q T := by
              rw [hfilt_all]
        _ ≤ τ' := htail_le
    have htv_le_one : (1 / 2 : ℝ) * ∑ T : NType X n, |q T - R' T| ≤ 1 := by
      have hR'_nn : ∀ T : NType X n, 0 ≤ R' T := fun _ ↦ by dsimp only [R']; positivity
      calc (1 / 2 : ℝ) * ∑ T : NType X n, |q T - R' T|
          ≤ (1 / 2 : ℝ) * ∑ T : NType X n, (q T + R' T) := by
              gcongr with T _
              calc |q T - R' T| ≤ |q T| + |R' T| := abs_sub _ _
                _ = q T + R' T := by
                    rw [abs_of_nonneg (hq.nonneg T), abs_of_nonneg (hR'_nn T)]
        _ = (1 / 2 : ℝ) * (∑ T : NType X n, q T + ∑ T : NType X n, R' T) := by
              rw [Finset.sum_add_distrib]
        _ = 1 := by rw [hq.sum_eq_one, hsum_R', mul_add]; norm_num
    linarith

end TypeSoftCovering

end Papers.arxiv_2601_12230
