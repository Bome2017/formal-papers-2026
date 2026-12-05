/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Jiang, "Discrete Concavity of
   Token-Graph Spectral Radii via Lorentzian Semigroups", arXiv:2609.25037,
   https://arxiv.org/abs/2609.25037v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25037.GlobalFlow
public import Papers.arxiv_2609_25037.SpectralLimit

/-!
# Fixed-Level Heat Polynomials and Top Spectral-Projection Polynomials

Formalizes Section 7 (`eq:fixed-level`, `eq:extraction`, `eq:projection-polynomial-limit`,
`cor:perron-polynomial`, `eq:perron-polynomial`, and remarks on $k = 0, n$ and $\vartheta = -1$)
of `main.tex` (`arXiv:2609.25037v1`) inside
`namespace Papers.arxiv_2609_25037`:
1. Fixed-level heat polynomials
   $f_{k,t}(z) = \sum_{|S| = k} (e^{t H_k^{(\vartheta)}} \mathbf{1}_k)_S z^S$
   (`fixedLevelHeatPoly`), extraction from the global heat flow state via
   $\frac{1}{(n-k)!} \left.\partial_y^{n-k} \Phi_{\vartheta,t}(y, z)\right|_{y=0}$
   (`evalYZero`, `fixedLevelHeatPoly_eq_extraction`), Lorentzianity
   (`isLorentzian_fixedLevelHeatPoly`), coefficient nonnegativity, and nonvanishing.
2. Top spectral-projection polynomials $\sum_{|S| = k} (\Pi_k \mathbf{1}_k)_S z^S$ (`topProjPoly`),
   coefficientwise convergence $e^{-t h_k^{(\vartheta)}} f_{k,t} \to \mathrm{topProjPoly}$
   (`tendsto_coeff_exp_neg_smul_fixedLevelHeatPoly`), nonvanishing, Lorentzianity
   (`isLorentzian_topProjPoly`), and the 1D-eigenspace Perron-eigenvector corollary
   (`perronVecPoly_of_finrank_eq_one`).
3. Boundary and endpoint specializations at $k = 0$, $k = n$, and $\vartheta = -1$
   (`topProjPoly_zero_level`, `topProjPoly_card_level`, `topProjPoly_neg_one`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25037

open Filter Topology WeightedGraph
open scoped Matrix RealInnerProductSpace

/-! ### 1. Fixed-Level Heat Polynomial and Extraction (`eq:fixed-level`, `eq:extraction`) -/

section FixedLevelHeatPoly

variable {V : Type*}

private lemma subsetMonomial_eq_monomial (S : Finset V) :
    subsetMonomial S = MvPolynomial.monomial (∑ v ∈ S, Finsupp.single v 1) (1 : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [subsetMonomial_empty]
  | insert a S ha ih =>
    rw [subsetMonomial_def, Finset.prod_insert ha, ← subsetMonomial_def, ih,
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, Finset.sum_insert ha]

private lemma coeff_levelPoly_eq_zero_of_forall_ne [Fintype V] {k : ℕ}
    (c : TokenConfig V k → ℝ) {m : V →₀ ℕ}
    (hm : ∀ T : TokenConfig V k, ∑ v ∈ T.1, Finsupp.single v 1 ≠ m) :
    (levelPoly k c).coeff m = 0 := by
  classical
  rw [levelPoly_def, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  rw [subsetMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun h ↦ absurd h (hm T)]

/-- The fixed-level heat polynomial `f_{k,t}(z) = ∑_{|S| = k} (exp(t • H_k^(ϑ)) *ᵥ 1_k)_S z^S`.
-/
noncomputable def fixedLevelHeatPoly [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ t : ℝ) :
    MvPolynomial V ℝ := by
  classical exact levelPoly k (NormedSpace.exp (t • tokenHamiltonian w k ϑ) *ᵥ tokenOnes V k)

theorem fixedLevelHeatPoly_def [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ t : ℝ) :
    fixedLevelHeatPoly w k ϑ t = by
      classical
      exact levelPoly k (NormedSpace.exp (t • tokenHamiltonian w k ϑ) *ᵥ tokenOnes V k) := rfl

/-- Explicit `DecidableEq`-independent evaluation of `fixedLevelHeatPoly`. -/
theorem fixedLevelHeatPoly_eq [Fintype V] [DecidableEq V] (w : V → V → ℝ) (k : ℕ) (ϑ t : ℝ) :
    fixedLevelHeatPoly w k ϑ t =
      levelPoly k (NormedSpace.exp (t • tokenHamiltonian w k ϑ) *ᵥ tokenOnes V k) := by
  classical rw [fixedLevelHeatPoly_def]; convert rfl

/-- `fixedLevelHeatPoly w k ϑ t` is homogeneous of degree `k`. -/
theorem isHomogeneous_fixedLevelHeatPoly [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ t : ℝ) :
    (fixedLevelHeatPoly w k ϑ t).IsHomogeneous k := by
  classical
  rw [fixedLevelHeatPoly_eq]
  exact isHomogeneous_levelPoly k _

/-- Coefficient of `z^T` in `fixedLevelHeatPoly w k ϑ t` for `T : TokenConfig V k`. -/
theorem coeff_fixedLevelHeatPoly [Fintype V] [DecidableEq V] (w : V → V → ℝ) {k : ℕ}
    (ϑ t : ℝ) (T : TokenConfig V k) :
    (fixedLevelHeatPoly w k ϑ t).coeff (∑ v ∈ T.1, Finsupp.single v 1) =
      (NormedSpace.exp (t • tokenHamiltonian w k ϑ) *ᵥ tokenOnes V k) T := by
  rw [fixedLevelHeatPoly_eq, coeff_levelPoly]

/-- The nonnegative linear substitution `y ↦ 0, z_i ↦ z_i` from `MvPolynomial (Option V) ℝ`
to `MvPolynomial V ℝ`. -/
noncomputable def evalYZero (V : Type*) :
    MvPolynomial (Option V) ℝ →ₐ[ℝ] MvPolynomial V ℝ :=
  MvPolynomial.aeval fun o ↦ match o with
    | none => 0
    | some i => MvPolynomial.X i

theorem evalYZero_def (V : Type*) :
    evalYZero V = MvPolynomial.aeval fun o ↦ match o with
      | none => 0
      | some i => MvPolynomial.X i := rfl

@[simp, grind =]
theorem evalYZero_X_none (V : Type*) :
    evalYZero V (MvPolynomial.X none) = 0 := by
  simp [evalYZero_def]

@[simp, grind =]
theorem evalYZero_X_some (V : Type*) (i : V) :
    evalYZero V (MvPolynomial.X (some i)) = MvPolynomial.X i := by
  simp [evalYZero_def]

/-- Equivalence of `evalYZero V` with `MvPolynomial.substLinear` for the nonnegative indicator
matrix `none ↦ 0, some i ↦ δ_{i, j}`. -/
theorem evalYZero_eq_substLinear [Fintype V] [DecidableEq V] :
    evalYZero V = MvPolynomial.substLinear
      (fun (o : Option V) (j : V) ↦ match o with
        | none => (0 : ℝ)
        | some i => if i = j then 1 else 0) := by
  refine MvPolynomial.algHom_ext fun o ↦ ?_
  cases o with
  | none => simp [evalYZero_X_none, MvPolynomial.substLinear_X]
  | some i =>
    simp only [evalYZero_X_some, MvPolynomial.substLinear_X]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `evalYZero V` preserves Lorentzianity of every degree `d`. -/
theorem isLorentzian_evalYZero [Fintype V] {d : ℕ} {f : MvPolynomial (Option V) ℝ}
    (hf : f.IsLorentzian d) : (evalYZero V f).IsLorentzian d := by
  classical
  rw [evalYZero_eq_substLinear]
  refine hf.substLinear fun o j ↦ ?_
  cases o with
  | none => exact le_rfl
  | some i => dsimp only; split_ifs <;> norm_num

private lemma monomial_single_none_add_sum_some (d : ℕ) (S : Finset V) (c : ℝ) :
    MvPolynomial.monomial
        (Finsupp.single (none : Option V) d + ∑ v ∈ S, Finsupp.single (some v) 1) c =
      MvPolynomial.C c * (MvPolynomial.X none ^ d * ∏ v ∈ S, MvPolynomial.X (some v)) := by
  classical
  have hprod : MvPolynomial.monomial (∑ v ∈ S, Finsupp.single (some v : Option V) 1) (1 : ℝ) =
      ∏ v ∈ S, MvPolynomial.X (some v) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one, add_comm]
  rw [MvPolynomial.X_pow_eq_monomial, ← hprod, MvPolynomial.monomial_mul_monomial, one_mul,
    MvPolynomial.C_mul_monomial, mul_one]

private lemma evalYZero_iterPDeriv_boundedBasisMonomial [Fintype V] (r : ℕ) (p : BoundedIdx V) :
    evalYZero V
        (MvPolynomial.iterPDeriv (Finsupp.single none r) (boundedBasisMonomial p)) =
      if (p.1 : ℕ) = r then MvPolynomial.C (r.factorial : ℝ) * subsetMonomial p.2 else 0 := by
  classical
  rw [boundedBasisMonomial_eq_monomial, MvPolynomial.iterPDeriv_monomial, one_mul]
  have hprod : ((Finsupp.single (none : Option V) r).prod fun i a ↦
      ((boundedMultiIdx p i).descFactorial a : ℝ)) = ((p.1 : ℕ).descFactorial r : ℝ) := by
    rw [Finsupp.prod_single_index (by simp), boundedMultiIdx_none]
  have hsub : boundedMultiIdx p - Finsupp.single none r =
      Finsupp.single none ((p.1 : ℕ) - r) + ∑ v ∈ p.2, Finsupp.single (some v) 1 := by
    ext x
    cases x with
    | none => simp [Finsupp.tsub_apply, boundedMultiIdx_none]
    | some v =>
      have hsum : (∑ u ∈ p.2, Finsupp.single (some u : Option V) 1) (some v) =
          if v ∈ p.2 then 1 else 0 := by
        rw [Finset.sum_apply']
        simp [Finsupp.single_apply, Finset.sum_ite_eq']
      rw [Finsupp.tsub_apply, boundedMultiIdx_some, Finsupp.single_eq_of_ne (by simp), tsub_zero,
        Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), zero_add, hsum]
  rw [hprod, hsub, monomial_single_none_add_sum_some]
  have heval : evalYZero V
      (MvPolynomial.C (((p.1 : ℕ).descFactorial r : ℝ)) *
        (MvPolynomial.X none ^ ((p.1 : ℕ) - r) * ∏ v ∈ p.2, MvPolynomial.X (some v))) =
      MvPolynomial.C (((p.1 : ℕ).descFactorial r : ℝ)) *
        ((0 : MvPolynomial V ℝ) ^ ((p.1 : ℕ) - r) * subsetMonomial p.2) := by
    simp only [map_mul, map_pow, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
      evalYZero_X_none, map_prod, evalYZero_X_some, subsetMonomial_def]
  rw [heval]
  rcases lt_trichotomy (p.1 : ℕ) r with hlt | heq | hgt
  · have hne : (p.1 : ℕ) ≠ r := hlt.ne
    simp [hne, Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
  · simp [heq, Nat.descFactorial_self]
  · have hne : (p.1 : ℕ) ≠ r := hgt.ne'
    have hpos : (p.1 : ℕ) - r ≠ 0 := by omega
    simp [hne, zero_pow hpos]

/-- **Fixed-level polynomial extraction (`eq:extraction`)**: for `k ≤ Fintype.card V`,
`fixedLevelHeatPoly w k ϑ t` equals `((n - k)!⁻¹) • evalYZero V (∂_y^(n - k) Φ_{ϑ,t})`. -/
theorem fixedLevelHeatPoly_eq_extraction [Fintype V] (w : V → V → ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card V) (ϑ t : ℝ) :
    fixedLevelHeatPoly w k ϑ t =
      (((Fintype.card V - k).factorial : ℝ)⁻¹) •
        evalYZero V
          (MvPolynomial.iterPDeriv (Finsupp.single none (Fintype.card V - k))
            (globalHeatFlowState w ϑ t)) := by
  classical
  set n := Fintype.card V
  set r := n - k
  have hk₀ : k < n + 1 := Nat.lt_succ_of_le hk
  rw [fixedLevelHeatPoly_eq, globalHeatFlowState_eq_sum, map_sum, map_sum]
  simp_rw [map_sum, ← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul, AlgHom.map_smul_of_tower,
    evalYZero_iterPDeriv_boundedBasisMonomial]
  rw [Finset.sum_eq_single (⟨k, hk₀⟩ : Fin (n + 1))]
  · simp only [Fin.val_mk]
    rw [Finset.smul_sum, levelPoly_def]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hr_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (rfl : Fintype.card V - k = r) h]
    simp only [MvPolynomial.smul_eq_C_mul]
    rw [← mul_assoc, ← mul_assoc, ← MvPolynomial.C_mul, ← MvPolynomial.C_mul,
      mul_comm (r.factorial : ℝ)⁻¹ _, mul_assoc, inv_mul_cancel₀ hr_ne, mul_one]
  · intro k' _ hne
    have hval_ne : k'.1 ≠ k := fun h ↦ hne (Fin.ext h)
    have hq_ne : Fintype.card V - k'.1 ≠ r := by
      have hk'le : k'.1 ≤ Fintype.card V := Nat.lt_succ_iff.mp k'.2
      dsimp only [r, n]
      omega
    simp [hq_ne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- For a graph weight `w`, `k ≤ Fintype.card V`, `-1 ≤ ϑ ≤ 1`, and `t ≥ 0`,
`fixedLevelHeatPoly w k ϑ t` is Lorentzian of degree `k`. -/
theorem isLorentzian_fixedLevelHeatPoly [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {k : ℕ} (hk : k ≤ Fintype.card V) {ϑ t : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (ht : 0 ≤ t) :
    (fixedLevelHeatPoly w k ϑ t).IsLorentzian k := by
  rw [fixedLevelHeatPoly_eq_extraction w hk ϑ t]
  have hderiv := (isLorentzian_globalHeatFlowState hw hϑ ht).iterPDeriv
    (Finsupp.single none (Fintype.card V - k))
  have hdeg : Fintype.card V -
      (Finsupp.single (none : Option V) (Fintype.card V - k)).sum (fun _ m ↦ m) = k := by
    rw [Finsupp.sum_single_index rfl]
    omega
  rw [hdeg] at hderiv
  exact (isLorentzian_evalYZero hderiv).smul_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Every coefficient of `fixedLevelHeatPoly w k ϑ t` is nonnegative for a graph weight `w`
and `t ≥ 0`. -/
theorem coeff_fixedLevelHeatPoly_nonneg [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    (k : ℕ) (ϑ : ℝ) {t : ℝ} (ht : 0 ≤ t) (m : V →₀ ℕ) :
    0 ≤ (fixedLevelHeatPoly w k ϑ t).coeff m := by
  classical
  rw [fixedLevelHeatPoly_eq, levelPoly_def, MvPolynomial.coeff_sum]
  refine Finset.sum_nonneg fun S _ ↦ ?_
  rw [subsetMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial]
  split_ifs
  · exact exp_tokenHamiltonian_mulVec_ones_nonneg hw k ϑ ht S
  · exact le_rfl

/-- For `k ≤ Fintype.card V`, `fixedLevelHeatPoly w k ϑ t` is nonzero. -/
theorem fixedLevelHeatPoly_ne_zero [Fintype V] (w : V → V → ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card V) (ϑ t : ℝ) : fixedLevelHeatPoly w k ϑ t ≠ 0 := by
  classical
  have hpos := tokenHeatContent_pos w hk ϑ t
  intro h0
  rw [fixedLevelHeatPoly_eq] at h0
  have hvec : NormedSpace.exp (t • tokenHamiltonian w k ϑ) *ᵥ tokenOnes V k = 0 :=
    injective_levelPoly k (h0.trans (levelPoly k).map_zero.symm)
  rw [tokenHeatContent_eq, hvec, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

end FixedLevelHeatPoly

/-! ### 2. Top Spectral-Projection Polynomial & `cor:perron-polynomial` -/

section TopProjectionPoly

variable {V : Type*}

/-- The top spectral-projection polynomial `∑_{|S| = k} (Π_k 1_k)_S z^S`. -/
noncomputable def topProjPoly [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) :
    MvPolynomial V ℝ := by
  classical exact levelPoly k ⇑(tokenTopProj w k ϑ (WithLp.toLp 2 (tokenOnes V k)))

theorem topProjPoly_def [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) :
    topProjPoly w k ϑ = by
      classical exact levelPoly k ⇑(tokenTopProj w k ϑ (WithLp.toLp 2 (tokenOnes V k))) := rfl

/-- Explicit `DecidableEq`-independent evaluation of `topProjPoly`. -/
theorem topProjPoly_eq [Fintype V] [DecidableEq V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) :
    topProjPoly w k ϑ = levelPoly k ⇑(tokenTopProj w k ϑ (WithLp.toLp 2 (tokenOnes V k))) := by
  classical rw [topProjPoly_def]; convert rfl

/-- `topProjPoly w k ϑ` is homogeneous of degree `k`. -/
theorem isHomogeneous_topProjPoly [Fintype V] (w : V → V → ℝ) (k : ℕ) (ϑ : ℝ) :
    (topProjPoly w k ϑ).IsHomogeneous k := by
  classical
  rw [topProjPoly_eq]
  exact isHomogeneous_levelPoly k _

/-- Coefficient of `z^T` in `topProjPoly w k ϑ` for `T : TokenConfig V k`. -/
theorem coeff_topProjPoly [Fintype V] [DecidableEq V] (w : V → V → ℝ) {k : ℕ} (ϑ : ℝ)
    (T : TokenConfig V k) :
    (topProjPoly w k ϑ).coeff (∑ v ∈ T.1, Finsupp.single v 1) =
      tokenTopProj w k ϑ (WithLp.toLp 2 (tokenOnes V k)) T := by
  rw [topProjPoly_eq, coeff_levelPoly]

/-- **Polynomial projection limit (`eq:projection-polynomial-limit`)**: as `t → ∞`, the
coefficients of `exp(-t * h_k^(ϑ)) • fixedLevelHeatPoly w k ϑ t` converge to those of
`topProjPoly w k ϑ`. -/
theorem tendsto_coeff_exp_neg_smul_fixedLevelHeatPoly [Fintype V] (w : V → V → ℝ) (k : ℕ)
    (ϑ : ℝ) (m : V →₀ ℕ) :
    Filter.Tendsto
      (fun t : ℝ ↦
        (Real.exp (-t * tokenTopEigenvalue w k ϑ) • fixedLevelHeatPoly w k ϑ t).coeff m)
      Filter.atTop (nhds ((topProjPoly w k ϑ).coeff m)) := by
  classical
  by_cases hm : ∃ T : TokenConfig V k, ∑ v ∈ T.1, Finsupp.single v 1 = m
  · obtain ⟨T, rfl⟩ := hm
    have hfun : (fun t : ℝ ↦
        (Real.exp (-t * tokenTopEigenvalue w k ϑ) • fixedLevelHeatPoly w k ϑ t).coeff
          (∑ v ∈ T.1, Finsupp.single v 1)) =
        fun t : ℝ ↦
          (Real.exp (-t * tokenTopEigenvalue w k ϑ) •
            (NormedSpace.exp (t • tokenHamiltonian w k ϑ) *ᵥ tokenOnes V k)) T := by
      funext t
      rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_fixedLevelHeatPoly, Pi.smul_apply,
        smul_eq_mul]
    rw [hfun, coeff_topProjPoly]
    exact tendsto_pi_nhds.mp (tendsto_exp_neg_smul_exp_mulVec_ones w k ϑ) T
  · have hzero : ∀ c : TokenConfig V k → ℝ, (levelPoly k c).coeff m = 0 := fun c ↦
      coeff_levelPoly_eq_zero_of_forall_ne c fun T hT ↦ hm ⟨T, hT⟩
    have hfun : (fun t : ℝ ↦
        (Real.exp (-t * tokenTopEigenvalue w k ϑ) • fixedLevelHeatPoly w k ϑ t).coeff m) =
        fun _ ↦ 0 := by
      funext t
      rw [MvPolynomial.coeff_smul, smul_eq_mul, fixedLevelHeatPoly_eq, hzero, mul_zero]
    rw [hfun, topProjPoly_eq, hzero]
    exact tendsto_const_nhds

/-- For a graph weight `w` and `k ≤ Fintype.card V`, `topProjPoly w k ϑ` is nonzero. -/
theorem topProjPoly_ne_zero [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w) {k : ℕ}
    (hk : k ≤ Fintype.card V) (ϑ : ℝ) : topProjPoly w k ϑ ≠ 0 := by
  classical
  intro h0
  rw [topProjPoly_eq] at h0
  have hvec : ⇑(tokenTopProj w k ϑ (WithLp.toLp 2 (tokenOnes V k))) = 0 :=
    injective_levelPoly k (h0.trans (levelPoly k).map_zero.symm)
  exact tokenTopProj_ones_ne_zero hw hk ϑ (by ext S; exact congrFun hvec S)

/-- **Perron polynomial (`cor:perron-polynomial`, `eq:perron-polynomial`)**: for every graph
weight `w`, `k ≤ Fintype.card V`, and `-1 ≤ ϑ ≤ 1`, `topProjPoly w k ϑ` is Lorentzian of
degree `k`. -/
theorem isLorentzian_topProjPoly [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w) {k : ℕ}
    (hk : k ≤ Fintype.card V) {ϑ : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) :
    (topProjPoly w k ϑ).IsLorentzian k := by
  refine MvPolynomial.isLorentzian_of_tendsto_coeff ?_
    (tendsto_coeff_exp_neg_smul_fixedLevelHeatPoly w k ϑ)
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  exact (isLorentzian_fixedLevelHeatPoly hw hk hϑ ht).smul_of_nonneg (Real.exp_pos _).le

/-- Every coefficient of `topProjPoly w k ϑ` is nonnegative for a graph weight `w`. -/
theorem coeff_topProjPoly_nonneg [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w) (k : ℕ)
    (ϑ : ℝ) (m : V →₀ ℕ) : 0 ≤ (topProjPoly w k ϑ).coeff m := by
  refine ge_of_tendsto (tendsto_coeff_exp_neg_smul_fixedLevelHeatPoly w k ϑ m) ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le (coeff_fixedLevelHeatPoly_nonneg hw k ϑ ht m)

/-- **One-dimensional top eigenspace (`cor:perron-polynomial`)**: when
`tokenTopEigenspace w k ϑ` has dimension `1`, any nonzero nonnegative top eigenvector `v` of
`tokenHamiltonian w k ϑ` yields a positive scalar multiple of `topProjPoly w k ϑ`, hence
`levelPoly k v` is Lorentzian of degree `k`. -/
theorem perronVecPoly_of_finrank_eq_one [Fintype V] [DecidableEq V] {w : V → V → ℝ}
    (hw : IsGraphWeight w) {k : ℕ} (hk : k ≤ Fintype.card V) {ϑ : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1)
    (hdim : Module.finrank ℝ (tokenTopEigenspace w k ϑ) = 1) (v : TokenConfig V k → ℝ)
    (hv_nn : ∀ S, 0 ≤ v S) (hv_ne : v ≠ 0)
    (hv_eig : tokenHamiltonian w k ϑ *ᵥ v = tokenTopEigenvalue w k ϑ • v) :
    (∃ c : ℝ, 0 < c ∧ levelPoly k v = c • topProjPoly w k ϑ) ∧
      (levelPoly k v).IsLorentzian k := by
  let E := tokenTopEigenspace w k ϑ
  let onesE : EuclideanSpace ℝ (TokenConfig V k) := WithLp.toLp 2 (tokenOnes V k)
  let pE : EuclideanSpace ℝ (TokenConfig V k) := tokenTopProj w k ϑ onesE
  let vE : EuclideanSpace ℝ (TokenConfig V k) := WithLp.toLp 2 v
  have hpE_mem : pE ∈ E := by
    dsimp only [pE, E]
    rw [tokenTopProj_def]
    exact E.starProjection_apply_mem onesE
  have hpE_ne : pE ≠ 0 := tokenTopProj_ones_ne_zero hw hk ϑ
  have hvE_mem : vE ∈ E := by
    dsimp only [vE, E]
    rw [tokenTopEigenspace_def, Module.End.mem_eigenspace_iff]
    ext S
    simpa [vE, Matrix.toLpLin_apply] using congrFun hv_eig S
  obtain ⟨z, _, hz⟩ := finrank_eq_one_iff'.mp hdim
  obtain ⟨a, ha⟩ := hz ⟨pE, hpE_mem⟩
  obtain ⟨b, hb⟩ := hz ⟨vE, hvE_mem⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    have ha' := congrArg (Subtype.val : E → _) ha
    simp at ha'
    exact hpE_ne ha'.symm
  let c : ℝ := b / a
  have hrelE : vE = c • pE := by
    have hsub : (⟨vE, hvE_mem⟩ : E) = c • ⟨pE, hpE_mem⟩ := by
      rw [← ha, ← hb, smul_smul, div_mul_cancel₀ _ ha0]
    exact congrArg Subtype.val hsub
  have hinner_p : ⟪onesE, pE⟫ = ‖pE‖ ^ 2 := by
    have horth : ⟪onesE - pE, pE⟫ = 0 := E.starProjection_inner_eq_zero onesE pE hpE_mem
    rw [inner_sub_left, sub_eq_zero] at horth
    rw [horth, real_inner_self_eq_norm_sq]
  have hinner_v : 0 < ⟪onesE, vE⟫ := by
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    obtain ⟨S₀, hS₀⟩ := Function.ne_iff.mp hv_ne
    have hpos₀ : 0 < v S₀ := (hv_nn S₀).lt_of_ne' hS₀
    simp only [dotProduct, tokenOnes_apply, one_mul]
    exact lt_of_lt_of_le hpos₀
      (Finset.single_le_sum (fun S _ ↦ hv_nn S) (Finset.mem_univ S₀))
  have hprod : 0 < c * ‖pE‖ ^ 2 := by
    rw [← hinner_p, ← inner_smul_right, ← hrelE]
    exact hinner_v
  have hc_pos : 0 < c := pos_of_mul_pos_left hprod (sq_nonneg _)
  have hvec : v = c • ⇑pE := by
    ext S
    simpa [vE] using congrFun (congrArg WithLp.ofLp hrelE) S
  have hpoly : levelPoly k v = c • topProjPoly w k ϑ := by
    rw [hvec, map_smul, topProjPoly_eq]
  refine ⟨⟨c, hc_pos, hpoly⟩, ?_⟩
  rw [hpoly]
  exact (isLorentzian_topProjPoly hw hk hϑ).smul_of_nonneg hc_pos.le

end TopProjectionPoly

/-! ### 3. Boundary and Endpoint Specializations (`k = 0, n` and `ϑ = -1`) -/

section EndpointRemarks

variable {V : Type*}

/-- At `k = 0`, `levelPoly 0 c` is the constant polynomial `C (c ⟨∅, Finset.card_empty⟩)`. -/
theorem levelPoly_zero_eq [Fintype V] (c : TokenConfig V 0 → ℝ) :
    levelPoly 0 c = MvPolynomial.C (c ⟨∅, Finset.card_empty⟩) := by
  rw [levelPoly_def, Finset.sum_eq_single ⟨∅, Finset.card_empty⟩]
  · simp [subsetMonomial_empty]
  · intro S _ hne
    exact absurd ((subsingleton_tokenConfig_zero V).elim S ⟨∅, Finset.card_empty⟩) hne
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- At `k = Fintype.card V`, `levelPoly k c` is a scalar multiple of `∏ i : V, MvPolynomial.X i`.
-/
theorem levelPoly_card_eq [Fintype V] (c : TokenConfig V (Fintype.card V) → ℝ) :
    levelPoly (Fintype.card V) c =
      MvPolynomial.C (c ⟨Finset.univ, Finset.card_univ⟩) * ∏ i : V, MvPolynomial.X i := by
  rw [levelPoly_def, Finset.sum_eq_single ⟨Finset.univ, Finset.card_univ⟩]
  · simp [subsetMonomial_def]
  · intro S _ hne
    exact absurd ((subsingleton_tokenConfig_card).elim S ⟨Finset.univ, Finset.card_univ⟩) hne
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Boundary specialization at `k = 0`: `topProjPoly w 0 ϑ = 1`. -/
theorem topProjPoly_zero_level [Fintype V] (w : V → V → ℝ) (ϑ : ℝ) :
    topProjPoly w 0 ϑ = 1 := by
  classical
  have hmem : WithLp.toLp 2 (tokenOnes V 0) ∈ tokenTopEigenspace w 0 ϑ := by
    rw [tokenTopEigenspace_def, Module.End.mem_eigenspace_iff, tokenTopEigenvalue_zero, zero_smul]
    ext S
    rw [Matrix.toLpLin_apply, tokenHamiltonian_zero, Matrix.zero_mulVec]
    rfl
  have hproj : tokenTopProj w 0 ϑ (WithLp.toLp 2 (tokenOnes V 0)) =
      WithLp.toLp 2 (tokenOnes V 0) := by
    rw [tokenTopProj_def]
    exact (tokenTopEigenspace w 0 ϑ).starProjection_eq_self_iff.mpr hmem
  rw [topProjPoly_eq, hproj]
  change levelPoly 0 (tokenOnes V 0) = 1
  rw [levelPoly_zero_eq, tokenOnes_apply, map_one]

/-- Boundary specialization at `k = Fintype.card V`:
`topProjPoly w (Fintype.card V) ϑ = ∏ i : V, MvPolynomial.X i`. -/
theorem topProjPoly_card_level [Fintype V] (w : V → V → ℝ) (ϑ : ℝ) :
    topProjPoly w (Fintype.card V) ϑ = ∏ i : V, MvPolynomial.X i := by
  classical
  have hmem : WithLp.toLp 2 (tokenOnes V (Fintype.card V)) ∈
      tokenTopEigenspace w (Fintype.card V) ϑ := by
    rw [tokenTopEigenspace_def, Module.End.mem_eigenspace_iff, tokenTopEigenvalue_card, zero_smul]
    ext S
    rw [Matrix.toLpLin_apply, tokenHamiltonian_card, Matrix.zero_mulVec]
    rfl
  have hproj : tokenTopProj w (Fintype.card V) ϑ
      (WithLp.toLp 2 (tokenOnes V (Fintype.card V))) =
      WithLp.toLp 2 (tokenOnes V (Fintype.card V)) := by
    rw [tokenTopProj_def]
    exact (tokenTopEigenspace w (Fintype.card V) ϑ).starProjection_eq_self_iff.mpr hmem
  rw [topProjPoly_eq, hproj]
  change levelPoly (Fintype.card V) (tokenOnes V (Fintype.card V)) = ∏ i : V, MvPolynomial.X i
  rw [levelPoly_card_eq, tokenOnes_apply, map_one, one_mul]

/-- Endpoint specialization at `ϑ = -1`: for any graph weight `w` and `k ≤ Fintype.card V`,
`topProjPoly w k (-1)` equals the elementary level polynomial `levelPoly k (tokenOnes V k)`. -/
theorem topProjPoly_neg_one [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w) {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    topProjPoly w k (-1) = levelPoly k (tokenOnes V k) := by
  classical
  rw [topProjPoly_eq, tokenTopProj_ones_neg_one hw hk]

end EndpointRemarks

end Papers.arxiv_2609_25037
