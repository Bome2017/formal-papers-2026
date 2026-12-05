module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28224.ModelSpace
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Necessary Optimality Conditions in RKHS Model Order Reduction: Core Theory

Core formalization of Section 4 (`def:gmodspacediff`, `thm:orthocond`, `thm:MLcRKHS`) of
*Norm-optimal model order reduction in reproducing kernel Hilbert spaces* (`arXiv:2610.28224`):
generalized model spaces with kernel derivative multiplicities, antiholomorphicity propagation
for `conjWirtingerSlice`, 1D real-variation calculus on `morError`, and sharp repaired
orthogonality (`orthocond_full`, `orthocond`) and Hermite interpolatory (`mlcRKHS_full`,
`mlcRKHS`) necessary optimality conditions.

## Main declarations

- Generalized model spaces (`def:gmodspacediff`): `genModelSpaceDiff`, `HasModelOrderDiff`,
  `genModelSpace_eq_genModelSpaceDiff_one`, `genModelSpace_subset_genModelSpaceDiff`,
  `coeff_ne_zero_of_hasModelOrder`.
- Antiholomorphicity propagation: `wirtingerDeriv_kernelSliceExt_eq_zero_of_differentiableOn`,
  `conjWirtingerSlice_antiholomorphic`, `slice_localMin_ortho`.
- Subspaces and necessary optimality conditions (`thm:orthocond`, `thm:MLcRKHS`):
  `modelSubspaceDiff`, `derivModelSubspaceDiff`, `supportModelSubspaceDiff`,
  `supportDerivModelSubspaceDiff`, `localMin_eq_of_coeff_zero`, `orthocond_full`, `orthocond`,
  `mlcRKHS_full`, `mlcRKHS`.
-/

@[expose] public section
noncomputable section

open Complex InnerProductSpace Metric Set Submodule Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2610_28224

section GeneralizedModelSpaceDiff

/-- Generalized model space `\mathfrak{G}_\xi^{n, m}` allowing conjugate Wirtinger kernel
derivatives up to multiplicity `m_j` with `1 ≤ m_j ≤ m` and `∑ m_j = n` (`def:gmodspacediff`). -/
def genModelSpaceDiff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (n m : ℕ) : Set H :=
  {G | ∃ (k : ℕ) (lam : Fin k → ↥Ω) (mult : Fin k → ℕ),
    Function.Injective lam ∧ (∀ j, 1 ≤ mult j ∧ mult j ≤ m) ∧ (∑ j : Fin k, mult j) = n ∧
    G ∈ Submodule.span ℂ
      {v : H | ∃ (j : Fin k) (i : ℕ), i < mult j ∧ v = conjWirtingerSlice H Ω i (lam j).1}}

theorem genModelSpaceDiff_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (n m : ℕ) :
    genModelSpaceDiff H Ω n m =
      {G | ∃ (k : ℕ) (lam : Fin k → ↥Ω) (mult : Fin k → ℕ),
        Function.Injective lam ∧ (∀ j, 1 ≤ mult j ∧ mult j ≤ m) ∧
        (∑ j : Fin k, mult j) = n ∧ G ∈ Submodule.span ℂ
          {v : H | ∃ (j : Fin k) (i : ℕ), i < mult j ∧ v = conjWirtingerSlice H Ω i (lam j).1}} :=
  rfl

/-- A model `G` has generalized order `(n, m)` when `G ∈ genModelSpaceDiff H Ω n m` and
`G ∉ genModelSpaceDiff H Ω r m` for all `r < n` (`def:gmodspacediff`). -/
def HasModelOrderDiff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (n m : ℕ) (G : H) : Prop :=
  G ∈ genModelSpaceDiff H Ω n m ∧ ∀ r < n, G ∉ genModelSpaceDiff H Ω r m

theorem hasModelOrderDiff_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] (n m : ℕ) (G : H) :
    HasModelOrderDiff H Ω n m G =
      (G ∈ genModelSpaceDiff H Ω n m ∧ ∀ r < n, G ∉ genModelSpaceDiff H Ω r m) := rfl

section ModelSpaceDiffProps

variable {Ω : Set ℂ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [RKHS ℂ H ↥Ω ℂ]

@[simp, grind =]
theorem mem_genModelSpaceDiff_iff {n m : ℕ} {G : H} :
    G ∈ genModelSpaceDiff H Ω n m ↔
      ∃ (k : ℕ) (lam : Fin k → ↥Ω) (mult : Fin k → ℕ),
        Function.Injective lam ∧ (∀ j, 1 ≤ mult j ∧ mult j ≤ m) ∧
        (∑ j : Fin k, mult j) = n ∧ G ∈ Submodule.span ℂ
          {v : H | ∃ (j : Fin k) (i : ℕ), i < mult j ∧ v = conjWirtingerSlice H Ω i (lam j).1} :=
  Iff.rfl

@[simp, grind =]
theorem hasModelOrderDiff_iff {n m : ℕ} {G : H} :
    HasModelOrderDiff H Ω n m G ↔
      G ∈ genModelSpaceDiff H Ω n m ∧ ∀ r < n, G ∉ genModelSpaceDiff H Ω r m := Iff.rfl

theorem genModelSpaceDiff_mono {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    genModelSpaceDiff H Ω n m₁ ⊆ genModelSpaceDiff H Ω n m₂ := by
  rintro G ⟨k, lam, mult, hlam, hmult, hsum, hG⟩
  exact ⟨k, lam, mult, hlam, fun j ↦ ⟨(hmult j).1, (hmult j).2.trans hm⟩, hsum, hG⟩

theorem genModelSpace_eq_genModelSpaceDiff_one (n : ℕ) :
    genModelSpace H Ω n = genModelSpaceDiff H Ω n 1 := by
  ext G
  constructor
  · intro hG
    rw [mem_genModelSpace_iff] at hG
    rcases hG with ⟨lam, hlam, hmem⟩
    refine ⟨n, lam, fun _ ↦ 1, hlam, fun _ ↦ ⟨le_rfl, le_rfl⟩, by simp, ?_⟩
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨j, rfl⟩
    exact ⟨j, 0, zero_lt_one, by rw [conjWirtingerSlice_zero, kernelSliceExt_apply_mem (lam j).2]⟩
  · rintro ⟨k, lam, mult, hlam, hmult, hsum, hG⟩
    have h1 : ∀ j, mult j = 1 := fun j ↦ le_antisymm (hmult j).2 (hmult j).1
    have hkn : k = n := by simpa [h1] using hsum
    subst hkn
    refine ⟨lam, hlam, ?_⟩
    refine Submodule.span_mono ?_ hG
    rintro _ ⟨j, i, hi, rfl⟩
    rw [h1 j] at hi
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact ⟨j, by rw [conjWirtingerSlice_zero, kernelSliceExt_apply_mem (lam j).2]⟩

theorem genModelSpace_subset_genModelSpaceDiff {n m : ℕ} (hm : 1 ≤ m) :
    genModelSpace H Ω n ⊆ genModelSpaceDiff H Ω n m := by
  rw [genModelSpace_eq_genModelSpaceDiff_one]
  exact genModelSpaceDiff_mono hm

/-- If `G_r = ∑ j, γ j • ξ_{lam j}` has model order `r` (`Function.Injective lam`), then every
coefficient `γ j` is nonzero. -/
theorem coeff_ne_zero_of_hasModelOrder {r : ℕ} {Gr : H} (hord : HasModelOrder H Ω r Gr)
    {lam : Fin r → ↥Ω} (hlam : Function.Injective lam) {γ : Fin r → ℂ}
    (hGr : Gr = ∑ j : Fin r, γ j • RKHS.scalarKer H (lam j)) (j : Fin r) :
    γ j ≠ 0 := by
  intro hj0
  cases r with
  | zero => exact j.elim0
  | succ r =>
    have hmem : Gr ∈ genModelSpace H Ω r := by
      let lam' : Fin r → ↥Ω := fun i ↦ lam (j.succAbove i)
      refine ⟨lam', hlam.comp (Fin.succAbove_right_injective), ?_⟩
      have hsum : Gr = ∑ i : Fin r, γ (j.succAbove i) • RKHS.scalarKer H (lam' i) := by
        rw [hGr, Fin.sum_univ_succAbove (fun l ↦ γ l • RKHS.scalarKer H (lam l)) j, hj0,
          zero_smul, zero_add]
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact (hasModelOrder_iff.mp hord).2 r (Nat.lt_succ_self r) hmem

end ModelSpaceDiffProps

end GeneralizedModelSpaceDiff

section Antiholomorphicity

private def innerLeftRealCLM' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (G : H) : H →L[ℝ] ℂ :=
  { toLinearMap :=
      { toFun := fun v ↦ ⟪v, G⟫_ℂ
        map_add' := fun u v ↦ inner_add_left u v G
        map_smul' := fun r v ↦ by
          change ⟪(r : ℂ) • v, G⟫_ℂ = (r : ℂ) * ⟪v, G⟫_ℂ
          rw [inner_smul_left, Complex.conj_ofReal] }
    cont := Continuous.inner continuous_id continuous_const }

/-- Structural antiholomorphicity criterion: if `Ω ⊆ ℂ` is open and every element of `H` is
complex-differentiable on `Ω`, then `wirtingerDeriv (kernelSliceExt H Ω) z 1 = 0` on `Ω`. -/
theorem wirtingerDeriv_kernelSliceExt_eq_zero_of_differentiableOn {Ω : Set ℂ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H ↥Ω ℂ]
    (hΩ : IsOpen Ω) (heval : ∀ G : H, DifferentiableOn ℂ (evalExt H Ω G) Ω) :
    ∀ z ∈ Ω, TauCeti.wirtingerDeriv (kernelSliceExt H Ω) z 1 = 0 := by
  intro z hz
  by_cases hdiff : DifferentiableAt ℝ (kernelSliceExt H Ω) z
  · refine ext_inner_right ℂ fun G ↦ ?_
    rw [inner_zero_left]
    have hcomp : HasFDerivAt (fun w ↦ ⟪kernelSliceExt H Ω w, G⟫_ℂ)
        ((innerLeftRealCLM' G).comp (fderiv ℝ (kernelSliceExt H Ω) z)) z :=
      (innerLeftRealCLM' G).hasFDerivAt.comp z hdiff.hasFDerivAt
    have hconj : ⟪TauCeti.wirtingerDeriv (kernelSliceExt H Ω) z 1, G⟫_ℂ =
        TauCeti.conjWirtingerDeriv (fun w ↦ ⟪kernelSliceExt H Ω w, G⟫_ℂ) z 1 := by
      rw [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, innerLeftRealCLM', ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_smul_left, inner_sub_left, inner_smul_left]
      have hhalf : starRingEnd ℂ ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
      have hI : starRingEnd ℂ Complex.I = -Complex.I := by simp
      rw [hhalf, hI]
      ring
    have hev : (fun w ↦ ⟪kernelSliceExt H Ω w, G⟫_ℂ) =ᶠ[𝓝 z] evalExt H Ω G := by
      refine Filter.eventually_of_mem (hΩ.mem_nhds hz) fun w hw ↦ ?_
      dsimp only
      rw [kernelSliceExt_apply_mem hw, RKHS.inner_scalarKer_left, evalExt_apply_mem G hw]
    rw [hconj, hev.conjWirtingerDeriv_eq,
      (heval G z hz).differentiableAt (hΩ.mem_nhds hz) |>.conjWirtingerDeriv_eq_zero,
      zero_apply]
  · rw [TauCeti.wirtingerDeriv_apply, fderiv_zero_of_not_differentiableAt hdiff,
      zero_apply, zero_apply, smul_zero, sub_zero, smul_zero]

private lemma slice_contDiffAt {Ω : Set ℂ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S : ℕ → ℂ → H)
    (hstep : ∀ i z, S (i + 1) z = TauCeti.conjWirtingerDeriv (S i) z 1)
    {m : ℕ} (hΩ : IsOpen Ω) (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (S 0) Ω)
    {z : ℂ} (hz : z ∈ Ω) :
    ∀ i ≤ m, ContDiffAt ℝ ((m - i : ℕ) : WithTop ℕ∞) (S i) z := by
  intro i
  induction i with
  | zero => exact fun _ ↦ hm.contDiffAt (hΩ.mem_nhds hz)
  | succ i ih =>
    intro hi
    have hcd := (ih (Nat.le_of_succ_le hi)).conjWirtingerDeriv_apply
      (m := ((m - (i + 1) : ℕ) : WithTop ℕ∞)) (by norm_cast; omega) 1
    exact hcd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ hstep i w)

private lemma slice_antiholomorphic {Ω : Set ℂ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S : ℕ → ℂ → H)
    (hstep : ∀ i z, S (i + 1) z = TauCeti.conjWirtingerDeriv (S i) z 1)
    {m : ℕ} (hΩ : IsOpen Ω) (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (S 0) Ω)
    (hanti : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (S 0) z 1 = 0) :
    ∀ i < m, ∀ z ∈ Ω,
      DifferentiableAt ℝ (S i) z ∧ TauCeti.wirtingerDeriv (S i) z 1 = 0 ∧
        fderiv ℝ (S i) z 1 = S (i + 1) z ∧
        fderiv ℝ (S i) z Complex.I = (-Complex.I) • S (i + 1) z := by
  have hmain : ∀ i < m, ∀ z ∈ Ω, TauCeti.wirtingerDeriv (S i) z 1 = 0 := by
    intro i
    induction i with
    | zero => exact fun _ z hz ↦ hanti z hz
    | succ i ih =>
      intro hi z hz
      have hcd2 : ContDiffAt ℝ 2 (S i) z :=
        (slice_contDiffAt S hstep hΩ hm hz i (by omega)).of_le (by norm_cast; omega)
      have hDf : HasFDerivAt (fderiv ℝ (S i)) (fderiv ℝ (fderiv ℝ (S i)) z) z :=
        ((hcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
      have hev1 : S (i + 1) =ᶠ[𝓝 z] fun w ↦ fderiv ℝ (S i) w 1 := by
        refine Filter.eventually_of_mem (hΩ.mem_nhds hz) fun w hw ↦ ?_
        dsimp only
        rw [hstep i w, ← TauCeti.wirtingerDeriv_add_conjWirtingerDeriv (S i) w 1,
          ih (by omega) w hw, zero_add]
      have hD_succ : HasFDerivAt (S (i + 1)) ((fderiv ℝ (fderiv ℝ (S i)) z).flip 1) z := by
        simpa using (hDf.clm_apply (hasFDerivAt_const 1 z)).congr_of_eventuallyEq hev1
      have hevI : (fun w ↦ fderiv ℝ (S i) w Complex.I) =ᶠ[𝓝 z]
          fun w ↦ (-Complex.I) • fderiv ℝ (S i) w 1 := by
        refine Filter.eventually_of_mem (hΩ.mem_nhds hz) fun w hw ↦ ?_
        dsimp only
        have h1 : fderiv ℝ (S i) w Complex.I =
            (-Complex.I) • TauCeti.conjWirtingerDeriv (S i) w 1 := by
          rw [TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv w Complex.I,
            ih (by omega) w hw, smul_zero, zero_add, Complex.conj_I]
        have h2 : fderiv ℝ (S i) w 1 = TauCeti.conjWirtingerDeriv (S i) w 1 := by
          rw [← TauCeti.wirtingerDeriv_add_conjWirtingerDeriv (S i) w 1, ih (by omega) w hw,
            zero_add]
        rw [h1, h2]
      have hDI : HasFDerivAt (fun w ↦ fderiv ℝ (S i) w Complex.I)
          (fderiv ℝ (S i) z ∘SL 0 + (fderiv ℝ (fderiv ℝ (S i)) z).flip Complex.I) z :=
        hDf.clm_apply (hasFDerivAt_const Complex.I z)
      have hDI' : HasFDerivAt (fun w ↦ (-Complex.I) • fderiv ℝ (S i) w 1)
          ((-Complex.I) • (fderiv ℝ (S i) z ∘SL 0 + (fderiv ℝ (fderiv ℝ (S i)) z).flip 1)) z :=
        (hDf.clm_apply (hasFDerivAt_const 1 z)).const_smul (-Complex.I)
      have hD_rel : (fderiv ℝ (fderiv ℝ (S i)) z) 1 Complex.I =
          (-Complex.I) • (fderiv ℝ (fderiv ℝ (S i)) z) 1 1 := by
        have hfeq := (hDI.congr_of_eventuallyEq hevI.symm).fderiv.symm.trans hDI'.fderiv
        simpa using DFunLike.congr_fun hfeq 1
      have hsymm := hcd2.isSymmSndFDerivAt (by simp)
      rw [TauCeti.wirtingerDeriv_apply, hD_succ.fderiv]
      simp only [ContinuousLinearMap.flip_apply, smul_eq_mul, mul_one]
      rw [hsymm Complex.I 1, hD_rel, smul_smul,
        show Complex.I * (-Complex.I) = 1 from by rw [mul_neg, Complex.I_mul_I, neg_neg],
        one_smul, sub_self, smul_zero]
  intro i hi z hz
  have hd : DifferentiableAt ℝ (S i) z :=
    (slice_contDiffAt S hstep hΩ hm hz i hi.le).differentiableAt (by norm_cast; omega)
  have hw := hmain i hi z hz
  refine ⟨hd, hw, ?_, ?_⟩
  · rw [← TauCeti.wirtingerDeriv_add_conjWirtingerDeriv (S i) z 1, hw, zero_add, ← hstep i z]
  · rw [TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv z Complex.I,
      hw, smul_zero, zero_add, Complex.conj_I, ← hstep i z]

/-- If `Ω` is open, `kernelSliceExt H Ω` is `C^m` on `Ω`, and
`wirtingerDeriv (kernelSliceExt H Ω) z 1 = 0` on `Ω`, then every `conjWirtingerSlice H Ω i`
(`i < m`) is antiholomorphic on `Ω` with `D(D_{\bar λ}^i ξ_z)(1) = D_{\bar λ}^{i+1} ξ_z` and
`D(D_{\bar λ}^i ξ_z)(I) = (-I) • D_{\bar λ}^{i+1} ξ_z`. -/
theorem conjWirtingerSlice_antiholomorphic {Ω : Set ℂ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H ↥Ω ℂ] {m : ℕ} (hΩ : IsOpen Ω)
    (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) Ω)
    (hanti : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (kernelSliceExt H Ω) z 1 = 0) :
    ∀ i < m, ∀ z ∈ Ω,
      DifferentiableAt ℝ (conjWirtingerSlice H Ω i) z ∧
        TauCeti.wirtingerDeriv (conjWirtingerSlice H Ω i) z 1 = 0 ∧
        fderiv ℝ (conjWirtingerSlice H Ω i) z 1 = conjWirtingerSlice H Ω (i + 1) z ∧
        fderiv ℝ (conjWirtingerSlice H Ω i) z Complex.I =
          (-Complex.I) • conjWirtingerSlice H Ω (i + 1) z :=
  slice_antiholomorphic (conjWirtingerSlice H Ω) (fun i z ↦ conjWirtingerSlice_succ i z)
    hΩ hm hanti

end Antiholomorphicity

section NecessaryOptimalityConditions

section Subspaces

/-- Model subspace `V_r^{λ̃}` spanned by `D_{\bar λ}^i ξ_{λ̃_j}` for `i < m_j` (`eq:Xr`). -/
def modelSubspaceDiff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] {k : ℕ} (lam : Fin k → ↥Ω)
    (mult : Fin k → ℕ) : Submodule ℂ H :=
  Submodule.span ℂ
    {v : H | ∃ (j : Fin k) (i : ℕ), i < mult j ∧ v = conjWirtingerSlice H Ω i (lam j).1}

theorem modelSubspaceDiff_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] {k : ℕ} (lam : Fin k → ↥Ω)
    (mult : Fin k → ℕ) :
    modelSubspaceDiff H Ω lam mult = Submodule.span ℂ
      {v : H | ∃ (j : Fin k) (i : ℕ), i < mult j ∧ v = conjWirtingerSlice H Ω i (lam j).1} := rfl

/-- Derivative model subspace `D V_r^{λ̃}` spanned by `D_{\bar λ}^{i+1} ξ_{λ̃_j}` for `i < m_j`
(`eq:dXr`). -/
def derivModelSubspaceDiff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] {k : ℕ} (lam : Fin k → ↥Ω)
    (mult : Fin k → ℕ) : Submodule ℂ H :=
  Submodule.span ℂ
    {v : H | ∃ (j : Fin k) (i : ℕ), i < mult j ∧ v = conjWirtingerSlice H Ω (i + 1) (lam j).1}

theorem derivModelSubspaceDiff_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] {k : ℕ} (lam : Fin k → ↥Ω)
    (mult : Fin k → ℕ) :
    derivModelSubspaceDiff H Ω lam mult = Submodule.span ℂ
      {v : H | ∃ (j : Fin k) (i : ℕ),
        i < mult j ∧ v = conjWirtingerSlice H Ω (i + 1) (lam j).1} := rfl

/-- Reduced model subspace `Ṽ_r^{λ̃}` retaining only active indices `γ j i ≠ 0`
(`thm:orthocond`). -/
def supportModelSubspaceDiff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] {k : ℕ} (lam : Fin k → ↥Ω)
    (mult : Fin k → ℕ) (γ : Fin k → ℕ → ℂ) : Submodule ℂ H :=
  Submodule.span ℂ
    {v : H | ∃ (j : Fin k) (i : ℕ),
      i < mult j ∧ γ j i ≠ 0 ∧ v = conjWirtingerSlice H Ω i (lam j).1}

theorem supportModelSubspaceDiff_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] {k : ℕ} (lam : Fin k → ↥Ω)
    (mult : Fin k → ℕ) (γ : Fin k → ℕ → ℂ) :
    supportModelSubspaceDiff H Ω lam mult γ = Submodule.span ℂ
      {v : H | ∃ (j : Fin k) (i : ℕ),
        i < mult j ∧ γ j i ≠ 0 ∧ v = conjWirtingerSlice H Ω i (lam j).1} := rfl

/-- Reduced derivative subspace `D Ṽ_r^{λ̃}` retaining `D^{i+1} ξ_{λ̃_j}` for `γ j i ≠ 0`
(`thm:orthocond`). -/
def supportDerivModelSubspaceDiff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] {k : ℕ} (lam : Fin k → ↥Ω)
    (mult : Fin k → ℕ) (γ : Fin k → ℕ → ℂ) : Submodule ℂ H :=
  Submodule.span ℂ
    {v : H | ∃ (j : Fin k) (i : ℕ),
      i < mult j ∧ γ j i ≠ 0 ∧ v = conjWirtingerSlice H Ω (i + 1) (lam j).1}

theorem supportDerivModelSubspaceDiff_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] {k : ℕ} (lam : Fin k → ↥Ω)
    (mult : Fin k → ℕ) (γ : Fin k → ℕ → ℂ) :
    supportDerivModelSubspaceDiff H Ω lam mult γ = Submodule.span ℂ
      {v : H | ∃ (j : Fin k) (i : ℕ),
        i < mult j ∧ γ j i ≠ 0 ∧ v = conjWirtingerSlice H Ω (i + 1) (lam j).1} := rfl

variable {Ω : Set ℂ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [RKHS ℂ H ↥Ω ℂ]

theorem supportModelSubspaceDiff_le {k : ℕ} (lam : Fin k → ↥Ω) (mult : Fin k → ℕ)
    (γ : Fin k → ℕ → ℂ) :
    supportModelSubspaceDiff H Ω lam mult γ ≤ modelSubspaceDiff H Ω lam mult := by
  refine Submodule.span_mono ?_
  rintro _ ⟨j, i, hi, _, rfl⟩
  exact ⟨j, i, hi, rfl⟩

theorem supportDerivModelSubspaceDiff_le {k : ℕ} (lam : Fin k → ↥Ω) (mult : Fin k → ℕ)
    (γ : Fin k → ℕ → ℂ) :
    supportDerivModelSubspaceDiff H Ω lam mult γ ≤ derivModelSubspaceDiff H Ω lam mult := by
  refine Submodule.span_mono ?_
  rintro _ ⟨j, i, hi, _, rfl⟩
  exact ⟨j, i, hi, rfl⟩

end Subspaces

section VariationCore

private lemma inner_re_eq_zero_of_localMin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (G Gr : H) {g : ℝ → H} {g' : H} (hg0 : g 0 = Gr)
    (hderiv : HasDerivAt g g' 0) (hmin : IsLocalMin (fun t : ℝ ↦ ‖G - g t‖) 0) :
    (⟪G - Gr, g'⟫_ℂ).re = 0 := by
  have hminSq : IsLocalMin (fun t : ℝ ↦ ‖G - g t‖ ^ 2) 0 :=
    hmin.mono fun t ht ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ht
  have hsub : HasDerivAt (fun t : ℝ ↦ G - g t) (-g') 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) G).fun_sub hderiv
  have hinn : HasDerivAt (fun t : ℝ ↦ ⟪G - g t, G - g t⟫_ℂ)
      (⟪G - g 0, -g'⟫_ℂ + ⟪-g', G - g 0⟫_ℂ) 0 :=
    HasDerivAt.inner ℂ hsub hsub
  have hsq : HasDerivAt (fun t : ℝ ↦ ‖G - g t‖ ^ 2)
      ((⟪G - g 0, -g'⟫_ℂ + ⟪-g', G - g 0⟫_ℂ).re) 0 := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hinn
    refine hre.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    change ‖G - g t‖ ^ 2 = (⟪G - g t, G - g t⟫_ℂ).re
    exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (G - g t)
  have hzero := hminSq.hasDerivAt_eq_zero hsq
  have halg : (⟪G - g 0, -g'⟫_ℂ + ⟪-g', G - g 0⟫_ℂ).re = -2 * (⟪G - Gr, g'⟫_ℂ).re := by
    rw [hg0, inner_neg_right, inner_neg_left, Complex.add_re, Complex.neg_re, Complex.neg_re,
      ← inner_conj_symm (G - Gr) g', Complex.conj_re]
    ring
  rw [halg] at hzero
  linarith

private lemma inner_eq_zero_of_real_imag_localMin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (G Gr w : H)
    (hre : (⟪G - Gr, w⟫_ℂ).re = 0)
    (him : (⟪G - Gr, (-Complex.I) • w⟫_ℂ).re = 0) :
    ⟪G - Gr, w⟫_ℂ = 0 := by
  have him' : (⟪G - Gr, w⟫_ℂ).im = 0 := by
    rw [inner_smul_right, Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, zero_mul,
      Complex.neg_im, Complex.I_im, zero_sub, neg_one_mul, neg_neg] at him
    exact him
  exact Complex.ext hre him'

private lemma inner_re_eq_zero_of_line {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (G Gr w : H) (S : Set H) (δ : ℝ) (hδ : 0 < δ)
    (hloc : ∀ Gtilde ∈ S, ‖Gr - Gtilde‖ < δ → morError G Gr ≤ morError G Gtilde)
    (hline : ∀ t : ℝ, Gr + (t : ℂ) • w ∈ S) :
    (⟪G - Gr, w⟫_ℂ).re = 0 := by
  let g : ℝ → H := fun t ↦ Gr + (t : ℂ) • w
  have hmin_t : IsLocalMin (fun t : ℝ ↦ ‖G - g t‖) 0 := by
    rw [IsLocalMin, IsMinFilter, _root_.eventually_nhds_iff]
    refine ⟨Metric.ball (0 : ℝ) (if ‖w‖ = 0 then 1 else δ / ‖w‖), ?_, isOpen_ball,
      mem_ball_self (by split_ifs <;> positivity)⟩
    intro t ht
    have hdist : ‖Gr - g t‖ < δ := by
      have hsub : Gr - g t = -((t : ℂ) • w) := by dsimp [g]; abel
      rw [hsub, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hw0 : ‖w‖ = 0
      · simp [hw0, hδ]
      · have hlt : |t| < δ / ‖w‖ := by simpa [hw0] using mem_ball_zero_iff.mp ht
        exact (lt_div_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0))).mp hlt
    simpa [g, morError_def] using hloc (g t) (hline t) hdist
  have hdg : HasDerivAt g w 0 := by
    have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 0 :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    exact ((hofReal.smul_const w).const_add Gr).congr_deriv (one_smul ℂ w)
  exact inner_re_eq_zero_of_localMin G Gr (by simp [g]) hdg hmin_t

/-- General slice-family orthogonality theorem for local minimizers of `morError G` over
antiholomorphic slice hierarchies `S (i + 1) z = conjWirtingerDeriv (S i) z 1`. -/
theorem slice_localMin_ortho {Ω : Set ℂ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S : ℕ → ℂ → H)
    (hstep : ∀ i z, S (i + 1) z = TauCeti.conjWirtingerDeriv (S i) z 1)
    {m k : ℕ} (hΩ : IsOpen Ω) (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (S 0) Ω)
    (hanti : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (S 0) z 1 = 0)
    (G Gr : H) {lam : Fin k → ↥Ω} (hlam : Function.Injective lam) {mult : Fin k → ℕ}
    (hmult : ∀ j, 1 ≤ mult j ∧ mult j ≤ m) {γ : Fin k → ℕ → ℂ}
    (hγ : ∀ j, γ j (mult j - 1) ≠ 0)
    (hGr : Gr = ∑ j : Fin k, ∑ i ∈ Finset.range (mult j), γ j i • S i (lam j).1)
    (hmin : IsLocalMinOn (morError G)
      {F : H | ∃ (μ : Fin k → ↥Ω), Function.Injective μ ∧
        F ∈ Submodule.span ℂ
          {v : H | ∃ (j : Fin k) (i : ℕ), i < mult j ∧ v = S i (μ j).1}}
      Gr) :
    ∀ j : Fin k, ∀ i ≤ mult j, ⟪G - Gr, S i (lam j).1⟫_ℂ = 0 := by
  rcases hmin with ⟨_, δ, hδ, hloc⟩
  let V : Submodule ℂ H := Submodule.span ℂ
    {v : H | ∃ (j : Fin k) (i : ℕ), i < mult j ∧ v = S i (lam j).1}
  have hGr_V : Gr ∈ V := by
    rw [hGr]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, i, Finset.mem_range.mp hi, rfl⟩)
  have hV_perp : ∀ v ∈ V, ⟪G - Gr, v⟫_ℂ = 0 := by
    intro v hv
    have hdir : ∀ w ∈ V, (⟪G - Gr, w⟫_ℂ).re = 0 := fun w hw ↦
      inner_re_eq_zero_of_line G Gr w _ δ hδ hloc fun t ↦
        ⟨lam, hlam, V.add_mem hGr_V (V.smul_mem _ hw)⟩
    exact inner_eq_zero_of_real_imag_localMin G Gr v (hdir v hv)
      (hdir _ (V.smul_mem (-Complex.I) hv))
  have hanti_S := slice_antiholomorphic S hstep hΩ hm hanti
  intro j i hi
  by_cases hilt : i < mult j
  · exact hV_perp _ (Submodule.subset_span ⟨j, i, hilt, rfl⟩)
  · have hieq : i = mult j := by omega
    subst hieq
    have hvar : ∀ (v : ℂ) (hv1 : v = 1 ∨ v = Complex.I),
        (⟪G - Gr, ∑ l ∈ Finset.range (mult j),
          γ j l • (if v = 1 then S (l + 1) (lam j).1
            else (-Complex.I) • S (l + 1) (lam j).1)⟫_ℂ).re = 0 := by
      intro v hv1
      let μ : ℝ → Fin k → ℂ :=
        fun t a ↦ if a = j then (lam j).1 + Complex.ofReal t * v else (lam a).1
      let g : ℝ → H := fun t ↦
        ∑ a : Fin k, ∑ l ∈ Finset.range (mult a), γ a l • S l (μ t a)
      have hg0 : g 0 = Gr := by
        dsimp only [g, μ]
        rw [hGr]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs with h
        · subst h; simp
        · rfl
      have hμ_ev : ∀ᶠ (t : ℝ) in 𝓝 0, (∀ a, μ t a ∈ Ω) ∧ Function.Injective (μ t) := by
        have hcont0 : ContinuousAt (fun t : ℝ ↦ (lam j).1 + Complex.ofReal t * v) 0 :=
          continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
        have hmem_nhds : ∀ᶠ (t : ℝ) in 𝓝 0, (lam j).1 + Complex.ofReal t * v ∈ Ω :=
          hcont0.eventually_mem (by simpa using hΩ.mem_nhds (lam j).2)
        have hinj_nhds : ∀ᶠ (t : ℝ) in 𝓝 0,
            ∀ a : Fin k, a ≠ j → (lam j).1 + Complex.ofReal t * v ≠ (lam a).1 := by
          rw [Filter.eventually_all]
          intro a
          by_cases haj : a = j
          · exact Filter.Eventually.of_forall fun _ ha ↦ absurd haj ha
          · have hne : (lam j).1 ≠ (lam a).1 := fun h ↦ haj (hlam (Subtype.ext h.symm))
            exact (hcont0.eventually_ne (by simpa using hne)).mono fun t ht _ ↦ ht
        filter_upwards [hmem_nhds, hinj_nhds] with t hmem hinj
        refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
        · by_cases ha : a = j <;> simp [μ, ha, hmem, (lam a).2]
        · by_cases ha : a = j <;> by_cases hb : b = j
          · simp [ha, hb]
          · simp only [μ, ha, hb, ↓reduceIte] at hab
            exact absurd hab (hinj b hb)
          · simp only [μ, ha, hb, ↓reduceIte] at hab
            exact absurd hab.symm (hinj a ha)
          · simp only [μ, ha, hb, ↓reduceIte] at hab
            exact hlam (Subtype.ext hab)
      have hg_cont : ContinuousAt g 0 := by
        change Filter.Tendsto g (𝓝 0) (𝓝 (g 0))
        dsimp only [g]
        refine tendsto_finsetSum Finset.univ fun a _ ↦
          tendsto_finsetSum (Finset.range (mult a)) fun l hl ↦ ?_
        by_cases ha : a = j
        · subst ha
          have hl' : l < m := lt_of_lt_of_le (Finset.mem_range.mp hl) (hmult a).2
          have hSd : DifferentiableAt ℝ (S l) (lam a).1 := (hanti_S l hl' (lam a).1 (lam a).2).1
          let γline : ℝ → ℂ := fun t ↦ (lam a).1 + Complex.ofReal t * v
          have hline : ContinuousAt γline 0 :=
            continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
          have hSd0 : ContinuousAt (S l) (γline 0) := by
            simpa [γline] using hSd.continuousAt
          change Filter.Tendsto (fun t ↦ γ a l • S l (μ t a)) (𝓝 0) (𝓝 (γ a l • S l (μ 0 a)))
          simp only [μ, ↓reduceIte]
          exact (continuousAt_const.smul (hSd0.comp hline)).tendsto
        · simp [μ, ha]
      have hmin_t : IsLocalMin (fun t : ℝ ↦ ‖G - g t‖) 0 := by
        have hball : ∀ᶠ t in 𝓝 (0 : ℝ), ‖Gr - g t‖ < δ := by
          have hcont_norm : ContinuousAt (fun t : ℝ ↦ ‖Gr - g t‖) 0 :=
            (continuousAt_const.sub hg_cont).norm
          have h0 : ‖Gr - g 0‖ < δ := by simpa [hg0] using hδ
          exact hcont_norm.eventually (isOpen_Iio.mem_nhds h0)
        filter_upwards [hμ_ev, hball] with t ⟨htΩ, htinj⟩ htball
        let μ' : Fin k → ↥Ω := fun a ↦ ⟨μ t a, htΩ a⟩
        have hgt_mem : g t ∈ Submodule.span ℂ
            {v : H | ∃ (a : Fin k) (l : ℕ), l < mult a ∧ v = S l (μ' a).1} :=
          Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun l hl ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, l, Finset.mem_range.mp hl, rfl⟩)
        have hle := hloc (g t) ⟨μ', fun a b hab ↦ htinj (congrArg Subtype.val hab), hgt_mem⟩ htball
        rw [morError_def, morError_def, ← hg0] at hle
        exact hle
      have hdg : HasDerivAt g (∑ l ∈ Finset.range (mult j),
          γ j l • (if v = 1 then S (l + 1) (lam j).1 else (-Complex.I) • S (l + 1) (lam j).1))
          0 := by
        have hderiv_a : ∀ a : Fin k, HasDerivAt
            (fun t : ℝ ↦ ∑ l ∈ Finset.range (mult a), γ a l • S l (μ t a))
            (if a = j then ∑ l ∈ Finset.range (mult j),
              γ j l • (if v = 1 then S (l + 1) (lam j).1 else (-Complex.I) • S (l + 1) (lam j).1)
            else 0) 0 := by
          intro a
          by_cases ha : a = j
          · subst ha
            simp only [↓reduceIte]
            refine HasDerivAt.fun_sum fun l hl ↦ ?_
            have hl' : l < m := lt_of_lt_of_le (Finset.mem_range.mp hl) (hmult a).2
            obtain ⟨hSd, _, hfd1, hfdI⟩ := hanti_S l hl' (lam a).1 (lam a).2
            have hline : HasDerivAt (fun t : ℝ ↦ (lam a).1 + Complex.ofReal t * v) v 0 := by
              have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 0 :=
                Complex.ofRealCLM.hasFDerivAt.hasDerivAt
              simpa using (hofReal.mul_const v).const_add (lam a).1
            have hcomp : HasDerivAt (fun t : ℝ ↦ S l (μ t a)) (fderiv ℝ (S l) (lam a).1 v) 0 := by
              have hSd0 : HasFDerivAt (S l) (fderiv ℝ (S l) (lam a).1)
                  ((lam a).1 + Complex.ofReal 0 * v) := by
                simpa using hSd.hasFDerivAt
              exact (hSd0.comp_hasDerivAt 0 hline).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun t ↦ by simp [μ])
            have hval : fderiv ℝ (S l) (lam a).1 v =
                if v = 1 then S (l + 1) (lam a).1 else (-Complex.I) • S (l + 1) (lam a).1 := by
              rcases hv1 with rfl | rfl
              · simp [hfd1]
              · have hIne : (Complex.I : ℂ) ≠ 1 := fun h ↦ by
                  have := congrArg Complex.im h; simp at this
                simp [hIne, hfdI]
            exact hval ▸ hcomp.const_smul (γ a l)
          · simp only [ha, ↓reduceIte]
            simpa [μ, ha] using hasDerivAt_const (0 : ℝ)
              (∑ l ∈ Finset.range (mult a), γ a l • S l (lam a).1)
        simpa [g] using HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦ hderiv_a a
      exact inner_re_eq_zero_of_localMin G Gr hg0 hdg hmin_t
    let W : H := ∑ l ∈ Finset.range (mult j), γ j l • S (l + 1) (lam j).1
    have hreW : (⟪G - Gr, W⟫_ℂ).re = 0 := by simpa [W] using hvar 1 (Or.inl rfl)
    have himW : (⟪G - Gr, (-Complex.I) • W⟫_ℂ).re = 0 := by
      have hIne : (Complex.I : ℂ) ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp at this
      have hv := hvar Complex.I (Or.inr rfl)
      simp only [hIne, ↓reduceIte] at hv
      simpa [W, Finset.smul_sum, smul_comm (-Complex.I) (γ j _)] using hv
    have hW0 : ⟪G - Gr, W⟫_ℂ = 0 := inner_eq_zero_of_real_imag_localMin G Gr W hreW himW
    have hW_eq : W = (∑ l ∈ Finset.range (mult j - 1), γ j l • S (l + 1) (lam j).1) +
        γ j (mult j - 1) • S (mult j) (lam j).1 := by
      dsimp [W]
      conv_lhs => rw [← Nat.sub_add_cancel (hmult j).1]
      rw [Finset.sum_range_succ, Nat.sub_add_cancel (hmult j).1]
    rw [hW_eq, inner_add_right, inner_sum] at hW0
    have hlow : ∑ l ∈ Finset.range (mult j - 1),
        ⟪G - Gr, γ j l • S (l + 1) (lam j).1⟫_ℂ = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ by
        rw [inner_smul_right, hV_perp _ (Submodule.subset_span
          ⟨j, l + 1, Nat.lt_sub_iff_add_lt.mp (Finset.mem_range.mp hl), rfl⟩), mul_zero]
    rw [hlow, zero_add, inner_smul_right, mul_eq_zero] at hW0
    exact hW0.resolve_left (hγ j)

end VariationCore

section MainNecessaryTheorems

variable {Ω : Set ℂ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [RKHS ℂ H ↥Ω ℂ]

/-- If `G_r = ∑ j, γ j • ξ_{lam j}` is a local minimizer of `morError G` on `genModelSpace H Ω r`
and some coefficient `γ j` vanishes, then `G = G_r`. -/
theorem localMin_eq_of_coeff_zero {r : ℕ} (G Gr : H) {lam : Fin r → ↥Ω}
    (hlam : Function.Injective lam) {γ : Fin r → ℂ}
    (hGr : Gr = ∑ j : Fin r, γ j • RKHS.scalarKer H (lam j))
    (hmin : IsLocalMinOn (morError G) (genModelSpace H Ω r) Gr)
    {j₀ : Fin r} (hj₀ : γ j₀ = 0) :
    G = Gr := by
  rcases hmin with ⟨_, δ, hδ, hloc⟩
  have hperp : ∀ w : ↥Ω, ⟪G - Gr, RKHS.scalarKer H w⟫_ℂ = 0 := by
    intro w
    have hmem_line : ∀ c : ℂ, Gr + c • RKHS.scalarKer H w ∈ genModelSpace H Ω r := by
      intro c
      by_cases hw : ∃ k : Fin r, lam k = w
      · rcases hw with ⟨k, rfl⟩
        refine ⟨lam, hlam, Submodule.add_mem _ ?_ ?_⟩
        · rw [hGr]
          exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _
            (Submodule.subset_span ⟨l, rfl⟩)
        · exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, rfl⟩)
      · push Not at hw
        let lam' : Fin r → ↥Ω := Function.update lam j₀ w
        have hlam' : Function.Injective lam' := by
          intro a b hab
          by_cases ha : a = j₀ <;> by_cases hb : b = j₀
          · simp [ha, hb]
          · simp only [lam', ha, Function.update_self, Function.update_of_ne hb] at hab
            exact absurd hab.symm (hw b)
          · simp only [lam', hb, Function.update_self, Function.update_of_ne ha] at hab
            exact absurd hab (hw a)
          · simp only [lam', Function.update_of_ne ha, Function.update_of_ne hb] at hab
            exact hlam hab
        refine ⟨lam', hlam', ?_⟩
        have hGr' : Gr = ∑ l ∈ Finset.univ.erase j₀, γ l • RKHS.scalarKer H (lam' l) := by
          rw [hGr, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hj₀, zero_smul,
            zero_add]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          dsimp only [lam']
          rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
        rw [hGr']
        refine Submodule.add_mem _ (Submodule.sum_mem _ fun l hl ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)) ?_
        have hxj : RKHS.scalarKer H w = RKHS.scalarKer H (lam' j₀) := by simp [lam']
        rw [hxj]
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨j₀, rfl⟩)
    refine inner_eq_zero_of_real_imag_localMin G Gr (RKHS.scalarKer H w)
      (inner_re_eq_zero_of_line G Gr _ _ δ hδ hloc fun t ↦ hmem_line (t : ℂ))
      (inner_re_eq_zero_of_line G Gr _ _ δ hδ hloc fun t ↦ by
        simpa [smul_smul] using hmem_line ((t : ℂ) * (-Complex.I)))
  have hcl_perp : ∀ v ∈ (Submodule.span ℂ (Set.range (RKHS.scalarKer H))).topologicalClosure,
      ⟪G - Gr, v⟫_ℂ = 0 := by
    let clCLM : H →L[ℂ] ℂ := innerSL ℂ (G - Gr)
    intro v hv
    have hker : Submodule.span ℂ (Set.range (RKHS.scalarKer H)) ≤
        LinearMap.ker clCLM.toLinearMap := by
      rw [Submodule.span_le]; rintro _ ⟨w, rfl⟩; exact hperp w
    exact Submodule.topologicalClosure_minimal _ hker
      (isClosed_singleton.preimage clCLM.continuous) hv
  rw [kerFun_span_dense] at hcl_perp
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hcl_perp (G - Gr) trivial))

/-- Sharp full orthogonality necessary condition (`thm:orthocond`, repaired with kernel
antiholomorphicity `hanti`): for a local minimizer `G_r` of `morError G` on `genModelSpaceDiff`
with `1 ≤ m_j ≤ m` and `γ j (m_j - 1) ≠ 0`, `G - G_r ⊥ V_r^{λ̃} + D V_r^{λ̃}`. -/
theorem orthocond_full {m r k : ℕ} (hΩ : IsOpen Ω)
    (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) Ω)
    (hanti : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (kernelSliceExt H Ω) z 1 = 0)
    (G Gr : H) {lam : Fin k → ↥Ω} (hlam : Function.Injective lam) {mult : Fin k → ℕ}
    (hmult : ∀ j, 1 ≤ mult j ∧ mult j ≤ m) (hsum : ∑ j : Fin k, mult j = r)
    {γ : Fin k → ℕ → ℂ} (hγ : ∀ j, γ j (mult j - 1) ≠ 0)
    (hGr : Gr = ∑ j : Fin k, ∑ i ∈ Finset.range (mult j),
      γ j i • conjWirtingerSlice H Ω i (lam j).1)
    (hmin : IsLocalMinOn (morError G) (genModelSpaceDiff H Ω r m) Gr) :
    ∀ H₁ ∈ modelSubspaceDiff H Ω lam mult, ∀ H₂ ∈ derivModelSubspaceDiff H Ω lam mult,
      ⟪G - Gr, H₁ + H₂⟫_ℂ = 0 := by
  have hmin' : IsLocalMinOn (morError G)
      {F : H | ∃ (μ : Fin k → ↥Ω), Function.Injective μ ∧
        F ∈ Submodule.span ℂ
          {v : H | ∃ (j : Fin k) (i : ℕ), i < mult j ∧ v = conjWirtingerSlice H Ω i (μ j).1}}
      Gr := by
    rcases hmin with ⟨hmem, δ, hδ, hloc⟩
    refine ⟨⟨lam, hlam, ?_⟩, δ, hδ, fun F ⟨μ, hμ, hF⟩ hdist ↦ ?_⟩
    · rw [hGr]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, i, Finset.mem_range.mp hi, rfl⟩)
    · exact hloc F ⟨k, μ, mult, hμ, hmult, hsum, hF⟩ hdist
  have hortho := slice_localMin_ortho (conjWirtingerSlice H Ω)
    (fun i z ↦ conjWirtingerSlice_succ i z) hΩ hm hanti G Gr hlam hmult hγ hGr hmin'
  intro H₁ hH₁ H₂ hH₂
  have h1 : ⟪G - Gr, H₁⟫_ℂ = 0 := by
    have hle : modelSubspaceDiff H Ω lam mult ≤
        LinearMap.ker (innerSL ℂ (G - Gr)).toLinearMap := by
      rw [modelSubspaceDiff_def, Submodule.span_le]
      rintro _ ⟨j, i, hi, rfl⟩; exact hortho j i hi.le
    exact hle hH₁
  have h2 : ⟪G - Gr, H₂⟫_ℂ = 0 := by
    have hle : derivModelSubspaceDiff H Ω lam mult ≤
        LinearMap.ker (innerSL ℂ (G - Gr)).toLinearMap := by
      rw [derivModelSubspaceDiff_def, Submodule.span_le]
      rintro _ ⟨j, i, hi, rfl⟩; exact hortho j (i + 1) hi
    exact hle hH₂
  rw [inner_add_right, h1, h2, add_zero]

/-- Reduced-support orthogonality necessary condition (`thm:orthocond`): `G - G_r` is orthogonal
to `Ṽ_r^{λ̃} + D Ṽ_r^{λ̃}`. -/
theorem orthocond {m r k : ℕ} (hΩ : IsOpen Ω)
    (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) Ω)
    (hanti : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (kernelSliceExt H Ω) z 1 = 0)
    (G Gr : H) {lam : Fin k → ↥Ω} (hlam : Function.Injective lam) {mult : Fin k → ℕ}
    (hmult : ∀ j, 1 ≤ mult j ∧ mult j ≤ m) (hsum : ∑ j : Fin k, mult j = r)
    {γ : Fin k → ℕ → ℂ} (hγ : ∀ j, γ j (mult j - 1) ≠ 0)
    (hGr : Gr = ∑ j : Fin k, ∑ i ∈ Finset.range (mult j),
      γ j i • conjWirtingerSlice H Ω i (lam j).1)
    (hmin : IsLocalMinOn (morError G) (genModelSpaceDiff H Ω r m) Gr) :
    ∀ H₁ ∈ supportModelSubspaceDiff H Ω lam mult γ,
      ∀ H₂ ∈ supportDerivModelSubspaceDiff H Ω lam mult γ,
      ⟪G - Gr, H₁ + H₂⟫_ℂ = 0 :=
  fun H₁ hH₁ H₂ hH₂ ↦
    orthocond_full hΩ hm hanti G Gr hlam hmult hsum hγ hGr hmin
      H₁ (supportModelSubspaceDiff_le lam mult γ hH₁)
      H₂ (supportDerivModelSubspaceDiff_le lam mult γ hH₂)

/-- Full Hermite interpolatory necessary condition (`thm:MLcRKHS`):
`G^(i)(λ̃_j) = G_r^(i)(λ̃_j)` for every `j` and all `0 ≤ i ≤ m_j`. -/
theorem mlcRKHS_full {m r k : ℕ} (hΩ : IsOpen Ω)
    (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) Ω)
    (hanti : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (kernelSliceExt H Ω) z 1 = 0)
    (G Gr : H) {lam : Fin k → ↥Ω} (hlam : Function.Injective lam) {mult : Fin k → ℕ}
    (hmult : ∀ j, 1 ≤ mult j ∧ mult j ≤ m) (hsum : ∑ j : Fin k, mult j = r)
    {γ : Fin k → ℕ → ℂ} (hγ : ∀ j, γ j (mult j - 1) ≠ 0)
    (hGr : Gr = ∑ j : Fin k, ∑ i ∈ Finset.range (mult j),
      γ j i • conjWirtingerSlice H Ω i (lam j).1)
    (hmin : IsLocalMinOn (morError G) (genModelSpaceDiff H Ω r m) Gr) :
    ∀ j : Fin k, ∀ i ≤ mult j,
      iteratedWirtingerDeriv H Ω G i (lam j).1 = iteratedWirtingerDeriv H Ω Gr i (lam j).1 := by
  have hortho := orthocond_full hΩ hm hanti G Gr hlam hmult hsum hγ hGr hmin
  intro j i hi
  have him : i ≤ m := hi.trans (hmult j).2
  have hinner : ⟪G - Gr, conjWirtingerSlice H Ω i (lam j).1⟫_ℂ = 0 := by
    by_cases hilt : i < mult j
    · simpa using hortho (conjWirtingerSlice H Ω i (lam j).1)
        (Submodule.subset_span ⟨j, i, hilt, rfl⟩) 0 (Submodule.zero_mem _)
    · obtain rfl : i = mult j := by omega
      simpa using hortho 0 (Submodule.zero_mem _)
        (conjWirtingerSlice H Ω (mult j) (lam j).1)
        (Submodule.subset_span ⟨j, mult j - 1, Nat.sub_lt (hmult j).1 zero_lt_one,
          by rw [Nat.sub_add_cancel (hmult j).1]⟩)
  rw [← sub_eq_zero, ← inner_conjWirtingerSlice_iterated_eq hΩ hm G him (lam j).1 (lam j).2,
    ← inner_conjWirtingerSlice_iterated_eq hΩ hm Gr him (lam j).1 (lam j).2,
    ← inner_sub_right, ← inner_conj_symm, hinner, map_zero]

/-- Support-restricted Hermite interpolatory condition matching Eq. `eq:MLcRKHS` (`thm:MLcRKHS`). -/
theorem mlcRKHS {m r k : ℕ} (hΩ : IsOpen Ω)
    (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) Ω)
    (hanti : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (kernelSliceExt H Ω) z 1 = 0)
    (G Gr : H) {lam : Fin k → ↥Ω} (hlam : Function.Injective lam) {mult : Fin k → ℕ}
    (hmult : ∀ j, 1 ≤ mult j ∧ mult j ≤ m) (hsum : ∑ j : Fin k, mult j = r)
    {γ : Fin k → ℕ → ℂ} (hγ : ∀ j, γ j (mult j - 1) ≠ 0)
    (hGr : Gr = ∑ j : Fin k, ∑ i ∈ Finset.range (mult j),
      γ j i • conjWirtingerSlice H Ω i (lam j).1)
    (hmin : IsLocalMinOn (morError G) (genModelSpaceDiff H Ω r m) Gr) :
    ∀ j : Fin k,
      (∀ i < mult j, γ j i ≠ 0 →
        iteratedWirtingerDeriv H Ω G i (lam j).1 = iteratedWirtingerDeriv H Ω Gr i (lam j).1) ∧
      iteratedWirtingerDeriv H Ω G (mult j) (lam j).1 =
        iteratedWirtingerDeriv H Ω Gr (mult j) (lam j).1 := by
  have hfull := mlcRKHS_full hΩ hm hanti G Gr hlam hmult hsum hγ hGr hmin
  intro j
  exact ⟨fun i hi _ ↦ hfull j i hi.le, hfull j (mult j) le_rfl⟩

end MainNecessaryTheorems

end NecessaryOptimalityConditions

end Papers.arxiv_2610_28224
