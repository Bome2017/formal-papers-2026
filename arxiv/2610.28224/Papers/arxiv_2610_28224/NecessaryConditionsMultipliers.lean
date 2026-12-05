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

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2610_28224.NecessaryConditionsCore

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Multiplier Necessary Conditions in RKHS Model Order Reduction

Formalization of the multiplier and Moore–Penrose optimality theory (`def:multipliers`,
`thm:mzMLc`) from Section 4 of *Norm-optimal model order reduction in reproducing kernel Hilbert
spaces* (`arXiv:2610.28224`).

## Main declarations

- `IsMultiplierInvariant`, `IsIdMultiplierInvariant`, `multiplierOp`, `multiplierOp_apply`,
  `idMultiplier`, `idMultiplier_apply`: RKHS multiplier invariance via the Closed Graph Theorem.
- `idMultiplier_adjoint_scalarKer`, `idMultiplier_adjoint_conjWirtingerSlice`: action of
  `M_id^*` on reproducing kernel slices and their first conjugate Wirtinger derivatives.
- `mzModelSpace`, `mzRestrictedOp`, `mzRestrictedOp_isClosed_range`, `mzJordanMatrix`,
  `mzRestrictedOp_apply_spanning`, `mzMLc`: restricted shifted adjoint operator on `Y_r^{λ̃}`
  and the Moore–Penrose necessary optimality condition (`thm:mzMLc`).

## Formalization Notes

In `thm:mzMLc` (`necessary_conditions.tex:610-664`), the restricted operator `(M_id^* - conj
λ̃_j I)|_{Y_r}` has diagonal blocks `[[conj λ̃_k - conj λ̃_j, 0], [1, conj λ̃_k - conj λ̃_j]]`
rather than `I_r ⊗ [[0,0],[1,0]]` (see `mzRestrictedOp_apply_spanning`), and `moorePenrose`
uses the `H`-inner product on `Y_r`; nevertheless `A_j^+ ξ_{λ̃_j} - D_{\bar λ} ξ_{λ̃_j} ∈ ker A_j
≤ span {ξ_{λ̃_j}} ≤ V_r`, so the orthogonality conclusion holds for all distinct centers.
-/

@[expose] public section
noncomputable section

open Complex Filter InnerProductSpace Metric Set Submodule Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2610_28224

section MultiplierOptimality

section MultiplierDefs

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ]

/-- Multiplier invariance predicate (`def:multipliers`): pointwise multiplication by `F : ↥Ω → ℂ`
maps `H` into `H`. -/
def IsMultiplierInvariant (F : ↥Ω → ℂ) : Prop :=
  ∀ G : H, ∃ MG : H, ∀ z : ↥Ω, MG z = F z * G z

/-- Identity-multiplier invariance (`def:multipliers`, `M_id[G](λ) = λ G(λ)`). -/
abbrev IsIdMultiplierInvariant : Prop :=
  IsMultiplierInvariant H Ω Subtype.val

variable {H Ω}
variable [CompleteSpace H]

/-- Bounded linear multiplier operator `M_F : H →L[ℂ] H` via the Closed Graph Theorem
(`def:multipliers`, Paulsen Thm. 5.21). -/
def multiplierOp {F : ↥Ω → ℂ} (hinv : IsMultiplierInvariant H Ω F) : H →L[ℂ] H := by
  classical
  let Mfun : H → H := fun G ↦ (hinv G).choose
  have hMfun : ∀ G : H, ∀ z : ↥Ω, Mfun G z = F z * G z := fun G ↦ (hinv G).choose_spec
  let Mlin : H →ₗ[ℂ] H :=
    { toFun := Mfun
      map_add' := fun G₁ G₂ ↦ RKHS.ext fun z ↦ by
        rw [hMfun, RKHS.coe_add, Pi.add_apply, RKHS.coe_add, Pi.add_apply, hMfun, hMfun]
        ring
      map_smul' := fun c G ↦ RKHS.ext fun z ↦ by
        rw [hMfun, RKHS.coe_smul, Pi.smul_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, RingHom.id_apply, hMfun]
        ring }
  refine ContinuousLinearMap.ofSeqClosedGraph (g := Mlin) ?_
  intro u x y hux hmuy
  refine RKHS.ext fun z ↦ ?_
  have hev : Continuous fun G : H ↦ (G : ↥Ω → ℂ) z :=
    (continuous_apply z).comp (RKHS.coeCLM (H := H) ℂ).continuous
  have h1 : Tendsto (fun n ↦ F z * (u n : ↥Ω → ℂ) z) atTop (𝓝 (F z * (x : ↥Ω → ℂ) z)) :=
    tendsto_const_nhds.mul ((hev.tendsto x).comp hux)
  have h2 : Tendsto (fun n ↦ (Mlin (u n) : ↥Ω → ℂ) z) atTop (𝓝 ((y : ↥Ω → ℂ) z)) :=
    (hev.tendsto y).comp hmuy
  have h12 : (fun n ↦ (Mlin (u n) : ↥Ω → ℂ) z) = fun n ↦ F z * (u n : ↥Ω → ℂ) z :=
    funext fun n ↦ hMfun (u n) z
  rw [h12] at h2
  exact (tendsto_nhds_unique h2 h1).trans (hMfun x z).symm

@[simp]
theorem multiplierOp_apply {F : ↥Ω → ℂ} (hinv : IsMultiplierInvariant H Ω F) (G : H) (z : ↥Ω) :
    multiplierOp hinv G z = F z * G z := by
  classical
  dsimp only [multiplierOp]
  rw [ContinuousLinearMap.coeFn_ofSeqClosedGraph]
  exact (hinv G).choose_spec z

/-- Bounded identity multiplier operator `M_id : H →L[ℂ] H` (`(M_id G)(λ) = λ G(λ)`). -/
def idMultiplier (hinv : IsIdMultiplierInvariant H Ω) : H →L[ℂ] H :=
  multiplierOp hinv

@[simp]
theorem idMultiplier_apply (hinv : IsIdMultiplierInvariant H Ω) (G : H) (z : ↥Ω) :
    idMultiplier hinv G z = z.1 * G z :=
  multiplierOp_apply hinv G z

end MultiplierDefs

section MzMLcSection

private def innerLeftRealCLM'' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (G : H) : H →L[ℝ] ℂ :=
  { toLinearMap :=
      { toFun := fun v ↦ ⟪v, G⟫_ℂ
        map_add' := fun u v ↦ inner_add_left u v G
        map_smul' := fun r v ↦ by
          change ⟪(r : ℂ) • v, G⟫_ℂ = (r : ℂ) * ⟪v, G⟫_ℂ
          rw [inner_smul_left, Complex.conj_ofReal] }
    cont := Continuous.inner continuous_id continuous_const }

private lemma aeval_apply_of_eigen {H : Type*} [AddCommGroup H] [Module ℂ H]
    (f : Module.End ℂ H) {v : H} {c : ℂ} (hf : f v = c • v) (p : Polynomial ℂ) :
    Polynomial.aeval f p v = p.eval c • v := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul, ihp, ihq]
  | monomial n a =>
    have hpow : ∀ k : ℕ, (f ^ k) v = c ^ k • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ, mul_apply_eq_comp, hf, map_smul, ihk, smul_smul, ← pow_succ']
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    rw [mul_apply_eq_comp, hpow, Module.algebraMap_end_apply, smul_smul]

/-- Subspace `Y_r^{λ̃} = span {ξ_{λ̃_0}, D_{\bar λ} ξ_{λ̃_0}, ..., ξ_{λ̃_{r-1}},
D_{\bar λ} ξ_{λ̃_{r-1}}}` (`thm:mzMLc`), packaged as a `ClosedSubmodule`. -/
def mzModelSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Set ℂ) [RKHS ℂ H ↥Ω ℂ] {r : ℕ} (lam : Fin r → ↥Ω) : ClosedSubmodule ℂ H :=
  ⟨Submodule.span ℂ
      {v : H | ∃ (k : Fin r) (i : ℕ), i < 2 ∧ v = conjWirtingerSlice H Ω i (lam k).1},
    by
      have hfin : Set.Finite
          {v : H | ∃ (k : Fin r) (i : ℕ), i < 2 ∧ v = conjWirtingerSlice H Ω i (lam k).1} := by
        have hsub :
            {v : H | ∃ (k : Fin r) (i : ℕ), i < 2 ∧ v = conjWirtingerSlice H Ω i (lam k).1} =
              Set.range (fun p : Fin r × Fin 2 ↦ conjWirtingerSlice H Ω p.2.1 (lam p.1).1) := by
          ext v
          constructor
          · rintro ⟨k, i, hi, rfl⟩; exact ⟨(k, ⟨i, hi⟩), rfl⟩
          · rintro ⟨⟨k, i⟩, rfl⟩; exact ⟨k, i.1, i.2, rfl⟩
        rw [hsub]; exact Set.finite_range _
      have : FiniteDimensional ℂ (Submodule.span ℂ _) :=
        FiniteDimensional.span_of_finite ℂ hfin
      exact Submodule.isClosed_of_finiteDimensional _⟩

variable {Ω : Set ℂ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [RKHS ℂ H ↥Ω ℂ]

/-- Scalar kernel slices are eigenvectors of `M_id^*`: `M_id^* ξ_λ = conj λ • ξ_λ`
(`thm:mzMLc`). -/
theorem idMultiplier_adjoint_scalarKer (hinv : IsIdMultiplierInvariant H Ω) (z : ↥Ω) :
    (idMultiplier hinv).adjoint (RKHS.scalarKer H z) = star z.1 • RKHS.scalarKer H z := by
  refine ext_inner_left ℂ fun G ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, RKHS.inner_scalarKer_right, idMultiplier_apply,
    inner_smul_right, RKHS.inner_scalarKer_right, map_mul, Complex.star_def, mul_comm]

/-- Derivative kernel slices satisfy `M_id^* (D_{\bar λ} ξ_λ) = ξ_λ + conj λ • D_{\bar λ} ξ_λ`
(`thm:mzMLc`). -/
theorem idMultiplier_adjoint_conjWirtingerSlice (hinv : IsIdMultiplierInvariant H Ω)
    (hΩ : IsOpen Ω) {z : ↥Ω} (hdiff : DifferentiableAt ℝ (kernelSliceExt H Ω) z.1) :
    (idMultiplier hinv).adjoint (conjWirtingerSlice H Ω 1 z.1) =
      RKHS.scalarKer H z + star z.1 • conjWirtingerSlice H Ω 1 z.1 := by
  refine ext_inner_left ℂ fun G ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
    inner_conjWirtingerSlice_eq hΩ z.2 hdiff, inner_add_right, inner_smul_right,
    RKHS.inner_scalarKer_right, ← inner_conj_symm, inner_conjWirtingerSlice_eq hΩ z.2 hdiff,
    iteratedWirtingerDeriv_succ, iteratedWirtingerDeriv_succ]
  simp_rw [show iteratedWirtingerDeriv H Ω (idMultiplier hinv G) 0 =
      evalExt H Ω (idMultiplier hinv G) from rfl,
    show iteratedWirtingerDeriv H Ω G 0 = evalExt H Ω G from rfl]
  have hev_M : evalExt H Ω (idMultiplier hinv G) =ᶠ[𝓝 z.1]
      fun w ↦ w * evalExt H Ω G w := by
    refine Filter.eventually_of_mem (hΩ.mem_nhds z.2) fun w hw ↦ ?_
    dsimp only
    rw [evalExt_apply_mem _ hw, idMultiplier_apply hinv G ⟨w, hw⟩, evalExt_apply_mem G hw]
  have hdiff_G : DifferentiableAt ℝ (evalExt H Ω G) z.1 := by
    have hev_G : (fun w ↦ ⟪kernelSliceExt H Ω w, G⟫_ℂ) =ᶠ[𝓝 z.1] evalExt H Ω G := by
      refine Filter.eventually_of_mem (hΩ.mem_nhds z.2) fun w hw ↦ ?_
      dsimp only
      rw [kernelSliceExt_apply_mem hw, RKHS.inner_scalarKer_left, evalExt_apply_mem G hw]
    exact ((innerLeftRealCLM'' G).differentiableAt.comp z.1 hdiff).congr_of_eventuallyEq hev_G.symm
  have hid : DifferentiableAt ℝ (id : ℂ → ℂ) z.1 := differentiableAt_id
  rw [hev_M.wirtingerDeriv_eq, show (fun w : ℂ ↦ w * evalExt H Ω G w) =
      fun w : ℂ ↦ (id w) • evalExt H Ω G w from rfl,
    TauCeti.wirtingerDeriv_smul_apply hid hdiff_G 1, TauCeti.wirtingerDeriv_id,
    ContinuousLinearMap.id_apply, evalExt_apply_mem G z.2, id, smul_eq_mul, smul_eq_mul,
    one_mul, map_add, map_mul]
  simp only [Complex.star_def, Subtype.coe_eta]
  ring

theorem mzModelSpace_coe {r : ℕ} (lam : Fin r → ↥Ω) :
    (mzModelSpace H Ω lam : Submodule ℂ H) =
      Submodule.span ℂ
        {v : H | ∃ (k : Fin r) (i : ℕ), i < 2 ∧ v = conjWirtingerSlice H Ω i (lam k).1} :=
  rfl

theorem scalarKer_mem_mzModelSpace {r : ℕ} (lam : Fin r → ↥Ω) (k : Fin r) :
    RKHS.scalarKer H (lam k) ∈ mzModelSpace H Ω lam := by
  change RKHS.scalarKer H (lam k) ∈ (mzModelSpace H Ω lam : Submodule ℂ H)
  rw [mzModelSpace_coe]
  exact Submodule.subset_span ⟨k, 0, by norm_num,
    by rw [conjWirtingerSlice_zero, kernelSliceExt_apply_mem (lam k).2]⟩

theorem conjWirtingerSlice_one_mem_mzModelSpace {r : ℕ} (lam : Fin r → ↥Ω) (k : Fin r) :
    conjWirtingerSlice H Ω 1 (lam k).1 ∈ mzModelSpace H Ω lam := by
  change conjWirtingerSlice H Ω 1 (lam k).1 ∈ (mzModelSpace H Ω lam : Submodule ℂ H)
  rw [mzModelSpace_coe]
  exact Submodule.subset_span ⟨k, 1, by norm_num, rfl⟩

/-- Restricted shifted adjoint operator `(M_id^* - conj λ̃_j I)|_{Y_r^{λ̃}} : Y_r^{λ̃} →L[ℂ]
Y_r^{λ̃}` (`thm:mzMLc`). -/
def mzRestrictedOp {m r : ℕ} (hm_pos : 1 ≤ m) (hΩ : IsOpen Ω)
    (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) Ω)
    (hinv : IsIdMultiplierInvariant H Ω) (lam : Fin r → ↥Ω) (j : Fin r) :
    mzModelSpace H Ω lam →L[ℂ] mzModelSpace H Ω lam :=
  let T : H →L[ℂ] H := (idMultiplier hinv).adjoint - star (lam j).1 • ContinuousLinearMap.id ℂ H
  (T.comp (mzModelSpace H Ω lam).subtypeL).codRestrict (mzModelSpace H Ω lam) fun u ↦ by
    have hinv_sub : (mzModelSpace H Ω lam : Submodule ℂ H) ≤
        Submodule.comap T.toLinearMap (mzModelSpace H Ω lam : Submodule ℂ H) := by
      rw [mzModelSpace_coe, Submodule.span_le]
      rintro _ ⟨k, i, hi, rfl⟩
      have hi_le : i = 0 ∨ i = 1 := by omega
      have hcd1 : DifferentiableAt ℝ (kernelSliceExt H Ω) (lam k).1 :=
        (hm.contDiffAt (hΩ.mem_nhds (lam k).2)).differentiableAt (by norm_cast; omega)
      rcases hi_le with rfl | rfl
      · rw [conjWirtingerSlice_zero, kernelSliceExt_apply_mem (lam k).2]
        change T (RKHS.scalarKer H (lam k)) ∈ (mzModelSpace H Ω lam : Submodule ℂ H)
        dsimp [T]
        rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, idMultiplier_adjoint_scalarKer]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (scalarKer_mem_mzModelSpace lam k))
          (Submodule.smul_mem _ _ (scalarKer_mem_mzModelSpace lam k))
      · change T (conjWirtingerSlice H Ω 1 (lam k).1) ∈ (mzModelSpace H Ω lam : Submodule ℂ H)
        dsimp [T]
        rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
          idMultiplier_adjoint_conjWirtingerSlice hinv hΩ hcd1]
        exact Submodule.sub_mem _
          (Submodule.add_mem _ (scalarKer_mem_mzModelSpace lam k)
            (Submodule.smul_mem _ _ (conjWirtingerSlice_one_mem_mzModelSpace lam k)))
          (Submodule.smul_mem _ _ (conjWirtingerSlice_one_mem_mzModelSpace lam k))
    exact hinv_sub u.2

theorem mzRestrictedOp_isClosed_range {m r : ℕ} (hm_pos : 1 ≤ m) (hΩ : IsOpen Ω)
    (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) Ω)
    (hinv : IsIdMultiplierInvariant H Ω) (lam : Fin r → ↥Ω) (j : Fin r) :
    IsClosed
      (((mzRestrictedOp hm_pos hΩ hm hinv lam j).range : Submodule ℂ (mzModelSpace H Ω lam)) :
        Set (mzModelSpace H Ω lam)) := by
  have hfin_set : Set.Finite
      {v : H | ∃ (k : Fin r) (i : ℕ), i < 2 ∧ v = conjWirtingerSlice H Ω i (lam k).1} := by
    have hsub :
        {v : H | ∃ (k : Fin r) (i : ℕ), i < 2 ∧ v = conjWirtingerSlice H Ω i (lam k).1} =
          Set.range (fun p : Fin r × Fin 2 ↦ conjWirtingerSlice H Ω p.2.1 (lam p.1).1) := by
      ext v
      constructor
      · rintro ⟨k, i, hi, rfl⟩; exact ⟨(k, ⟨i, hi⟩), rfl⟩
      · rintro ⟨⟨k, i⟩, rfl⟩; exact ⟨k, i.1, i.2, rfl⟩
    rw [hsub]; exact Set.finite_range _
  have _ : FiniteDimensional ℂ ↥(mzModelSpace H Ω lam) := by
    change FiniteDimensional ℂ ↥(mzModelSpace H Ω lam : Submodule ℂ H)
    rw [mzModelSpace_coe]
    exact FiniteDimensional.span_of_finite ℂ hfin_set
  exact Submodule.isClosed_of_finiteDimensional _

/-- Exact block-Jordan Kronecker matrix representation of `(M_id^* - conj λ̃_j I)|_{Y_r}` in
the ordered spanning family `(D_{\bar λ} ξ_{λ̃_k}, ξ_{λ̃_k})` (`thm:mzMLc`). -/
def mzJordanMatrix {r : ℕ} (lam : Fin r → ↥Ω) (j : Fin r) :
    Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ :=
  Matrix.kronecker (1 : Matrix (Fin r) (Fin r) ℂ)
      (Matrix.of fun a b : Fin 2 ↦ if a = 1 ∧ b = 0 then (1 : ℂ) else 0) +
    Matrix.kronecker (Matrix.diagonal fun k ↦ star (lam k).1 - star (lam j).1)
      (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Action of `mzRestrictedOp` on the spanning family `(D_{\bar λ} ξ_{λ̃_k}, ξ_{λ̃_k})` matches
`mzJordanMatrix` explicitly. -/
theorem mzRestrictedOp_apply_spanning {m r : ℕ} (hm_pos : 1 ≤ m) (hΩ : IsOpen Ω)
    (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) Ω)
    (hinv : IsIdMultiplierInvariant H Ω) (lam : Fin r → ↥Ω) (j : Fin r) :
    let v : Fin r × Fin 2 → mzModelSpace H Ω lam := fun p ↦
      if p.2 = 0 then
        ⟨conjWirtingerSlice H Ω 1 (lam p.1).1, conjWirtingerSlice_one_mem_mzModelSpace lam p.1⟩
      else ⟨RKHS.scalarKer H (lam p.1), scalarKer_mem_mzModelSpace lam p.1⟩
    ∀ p : Fin r × Fin 2,
      (mzRestrictedOp hm_pos hΩ hm hinv lam j (v p) : H) =
        ∑ q : Fin r × Fin 2, mzJordanMatrix lam j q p • (v q : H) := by
  intro v ⟨k, b⟩
  have hcd1 : DifferentiableAt ℝ (kernelSliceExt H Ω) (lam k).1 :=
    (hm.contDiffAt (hΩ.mem_nhds (lam k).2)).differentiableAt (by norm_cast; omega)
  have hsum_q :
      (∑ q : Fin r × Fin 2, mzJordanMatrix lam j q (k, b) • (v q : H)) =
        ∑ a : Fin 2, mzJordanMatrix lam j (k, a) (k, b) • (v (k, a) : H) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp [mzJordanMatrix, hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hsum_q, Fin.sum_univ_two]
  by_cases hb : b = 0
  · subst hb
    have hv0 : (v (k, 0) : H) = conjWirtingerSlice H Ω 1 (lam k).1 := by simp [v]
    have hv1 : (v (k, 1) : H) = RKHS.scalarKer H (lam k) := by simp [v]
    have h00 : mzJordanMatrix lam j (k, 0) (k, 0) = star (lam k).1 - star (lam j).1 := by
      simp [mzJordanMatrix]
    have h10 : mzJordanMatrix lam j (k, 1) (k, 0) = 1 := by
      simp [mzJordanMatrix]
    rw [h00, h10, hv0, hv1]
    change (idMultiplier hinv).adjoint (conjWirtingerSlice H Ω 1 (lam k).1) -
        star (lam j).1 • conjWirtingerSlice H Ω 1 (lam k).1 = _
    rw [idMultiplier_adjoint_conjWirtingerSlice hinv hΩ hcd1, one_smul, sub_smul]
    abel
  · have hb1 : b = 1 := Fin.ext (by
      have hb2 := b.2
      have hne : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h)
      omega)
    subst hb1
    have hv1 : (v (k, 1) : H) = RKHS.scalarKer H (lam k) := by simp [v]
    have h01 : mzJordanMatrix lam j (k, 0) (k, 1) = 0 := by
      simp [mzJordanMatrix]
    have h11 : mzJordanMatrix lam j (k, 1) (k, 1) = star (lam k).1 - star (lam j).1 := by
      simp [mzJordanMatrix]
    rw [h01, h11, hv1, zero_smul, zero_add]
    change (idMultiplier hinv).adjoint (RKHS.scalarKer H (lam k)) -
        star (lam j).1 • RKHS.scalarKer H (lam k) = _
    rw [idMultiplier_adjoint_scalarKer, sub_smul]

/-- Multiplier Moore–Penrose necessary optimality condition (`thm:mzMLc`): for an
`M_id`-invariant RKHS and distinct reduced centers `lam ∈ omegaNeq Ω r`,
`⟪G - G_r, (M_id^* - conj λ̃_j I)|_{Y_r}^+ [ξ_{λ̃_j}]⟫_ℂ = 0`. -/
theorem mzMLc {m r : ℕ} (hm_pos : 1 ≤ m) (hΩ : IsOpen Ω)
    (hm : ContDiffOn ℝ (m : WithTop ℕ∞) (kernelSliceExt H Ω) Ω)
    (hanti : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (kernelSliceExt H Ω) z 1 = 0)
    (hinv : IsIdMultiplierInvariant H Ω)
    (G Gr : H) {lam : Fin r → ↥Ω} (hlam : Function.Injective lam)
    {γ : Fin r → ℂ} (hGr : Gr = ∑ k : Fin r, γ k • RKHS.scalarKer H (lam k))
    (hmin : IsLocalMinOn (morError G) (genModelSpace H Ω r) Gr) (j : Fin r) :
    ⟪G - Gr, ((mzRestrictedOp hm_pos hΩ hm hinv lam j).moorePenrose
      (mzRestrictedOp_isClosed_range hm_pos hΩ hm hinv lam j)
      ⟨RKHS.scalarKer H (lam j), scalarKer_mem_mzModelSpace lam j⟩ : H)⟫_ℂ = 0 := by
  by_cases hγ : ∀ k, γ k ≠ 0
  · let xj : mzModelSpace H Ω lam := ⟨RKHS.scalarKer H (lam j), scalarKer_mem_mzModelSpace lam j⟩
    let yj : mzModelSpace H Ω lam :=
      ⟨conjWirtingerSlice H Ω 1 (lam j).1, conjWirtingerSlice_one_mem_mzModelSpace lam j⟩
    let A := mzRestrictedOp hm_pos hΩ hm hinv lam j
    have hA := mzRestrictedOp_isClosed_range hm_pos hΩ hm hinv lam j
    by_cases hxj0 : RKHS.scalarKer H (lam j) = 0
    · have hx0 : xj = 0 := Subtype.ext hxj0
      change ⟪G - Gr, (A.moorePenrose hA xj : H)⟫_ℂ = 0
      rw [hx0, map_zero, ZeroMemClass.coe_zero, inner_zero_right]
    · have hcd1 : ∀ k, DifferentiableAt ℝ (kernelSliceExt H Ω) (lam k).1 := fun k ↦
        (hm.contDiffAt (hΩ.mem_nhds (lam k).2)).differentiableAt (by norm_cast; omega)
      have hAyj : A yj = xj := by
        ext1
        change (idMultiplier hinv).adjoint (conjWirtingerSlice H Ω 1 (lam j).1) -
            star (lam j).1 • conjWirtingerSlice H Ω 1 (lam j).1 = RKHS.scalarKer H (lam j)
        rw [idMultiplier_adjoint_conjWirtingerSlice hinv hΩ (hcd1 j), add_sub_cancel_right]
      have hmp_eq : (A.moorePenrose hA xj : H) =
          (yj : H) - ((A.ker.starProjection yj : mzModelSpace H Ω lam) : H) := by
        rw [← hAyj]
        have hcomp :=
          DFunLike.congr_fun (A.moorePenrose_comp_eq_starProjection_ker_orthogonal hA) yj
        rw [ContinuousLinearMap.comp_apply] at hcomp
        change ((A.moorePenrose hA (A yj) : mzModelSpace H Ω lam) : H) = _
        rw [hcomp, Submodule.starProjection_orthogonal_val, Submodule.coe_sub]
      let f : Module.End ℂ H := (idMultiplier hinv).adjoint.toLinearMap
      let μ : Fin r → ℂ := fun k ↦ star (lam k).1
      let p : Polynomial ℂ :=
        ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (μ k)) ^ 2
      have hf_ker : ∀ k : Fin r, f (RKHS.scalarKer H (lam k)) = μ k • RKHS.scalarKer H (lam k) :=
        fun k ↦ idMultiplier_adjoint_scalarKer hinv (lam k)
      have hf_dker : ∀ k : Fin r, (f - μ k • 1) (conjWirtingerSlice H Ω 1 (lam k).1) =
          RKHS.scalarKer H (lam k) := fun k ↦ by
        change (idMultiplier hinv).adjoint (conjWirtingerSlice H Ω 1 (lam k).1) -
            μ k • conjWirtingerSlice H Ω 1 (lam k).1 = RKHS.scalarKer H (lam k)
        rw [idMultiplier_adjoint_conjWirtingerSlice hinv hΩ (hcd1 k), add_sub_cancel_right]
      have hlin_sub : ∀ k v, Polynomial.aeval f (Polynomial.X - Polynomial.C (μ k)) v =
          (f - μ k • 1) v := fun k v ↦ by
        simp [map_sub, Module.algebraMap_end_apply]
      have hp_eval : p.eval (μ j) ≠ 0 := by
        simp only [p, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        rw [Finset.prod_ne_zero_iff]
        intro k hk
        refine pow_ne_zero 2 (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hk).1 ?_)
        exact hlam (Subtype.ext (star_injective h.symm))
      have hae_erase : ∀ k ∈ Finset.univ.erase j,
          Polynomial.aeval f p (RKHS.scalarKer H (lam k)) = 0 ∧
          Polynomial.aeval f p (conjWirtingerSlice H Ω 1 (lam k).1) = 0 := by
        intro k hk
        let q : Polynomial ℂ :=
          ∏ l ∈ (Finset.univ.erase j).erase k, (Polynomial.X - Polynomial.C (μ l)) ^ 2
        have hpq : p = q * (Polynomial.X - Polynomial.C (μ k)) ^ 2 := by
          dsimp [p, q]
          rw [mul_comm, ← Finset.mul_prod_erase (Finset.univ.erase j)
            (fun l ↦ (Polynomial.X - Polynomial.C (μ l)) ^ 2) hk]
        simp_rw [hpq, map_mul, mul_apply_eq_comp]
        have hsq1 : Polynomial.aeval f ((Polynomial.X - Polynomial.C (μ k)) ^ 2)
            (RKHS.scalarKer H (lam k)) = 0 := by
          rw [pow_two, map_mul, mul_apply_eq_comp]
          simp_rw [hlin_sub]
          rw [show (f - μ k • 1) (RKHS.scalarKer H (lam k)) = 0 from by
            simp [LinearMap.sub_apply, hf_ker], map_zero]
        have hsq2 : Polynomial.aeval f ((Polynomial.X - Polynomial.C (μ k)) ^ 2)
            (conjWirtingerSlice H Ω 1 (lam k).1) = 0 := by
          rw [pow_two, map_mul, mul_apply_eq_comp]
          simp_rw [hlin_sub]
          rw [hf_dker]
          simp [LinearMap.sub_apply, hf_ker]
        exact ⟨by rw [hsq1, map_zero], by rw [hsq2, map_zero]⟩
      have hker_le : ∀ u ∈ A.ker,
          (u : H) ∈ Submodule.span ℂ {RKHS.scalarKer H (lam j)} := by
        intro u hu
        have hu_mem : (u : H) ∈ Submodule.span ℂ (Set.range (Sum.elim
            (fun k ↦ RKHS.scalarKer H (lam k))
            (fun k ↦ conjWirtingerSlice H Ω 1 (lam k).1))) := by
          have hsub := u.2
          change (u : H) ∈ (mzModelSpace H Ω lam : Submodule ℂ H) at hsub
          rw [mzModelSpace_coe] at hsub
          refine Submodule.span_mono ?_ hsub
          rintro _ ⟨k, i, hi, rfl⟩
          have hi2 : i = 0 ∨ i = 1 := by omega
          rcases hi2 with rfl | rfl
          · exact ⟨Sum.inl k, by simp [conjWirtingerSlice_zero, kernelSliceExt_apply_mem (lam k).2]⟩
          · exact ⟨Sum.inr k, by simp⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hu_mem
        rcases hu_mem with ⟨c, hc⟩
        let a : Fin r → ℂ := fun k ↦ c (Sum.inl k)
        let b : Fin r → ℂ := fun k ↦ c (Sum.inr k)
        have hu_eq : (u : H) = ∑ k : Fin r, a k • RKHS.scalarKer H (lam k) +
            ∑ k : Fin r, b k • conjWirtingerSlice H Ω 1 (lam k).1 := by
          rw [← hc, Fintype.sum_sum_type]; rfl
        have hfu : f (u : H) = μ j • (u : H) := by
          change A u = 0 at hu
          have hv : (A u : H) = 0 := congrArg Subtype.val hu
          change (idMultiplier hinv).adjoint (u : H) - μ j • (u : H) = 0 at hv
          exact sub_eq_zero.mp hv
        have hp_u : Polynomial.aeval f p (u : H) = p.eval (μ j) • (u : H) :=
          aeval_apply_of_eigen f hfu p
        have hp_rhs : Polynomial.aeval f p (u : H) =
            Polynomial.aeval f p (a j • RKHS.scalarKer H (lam j) +
              b j • conjWirtingerSlice H Ω 1 (lam j).1) := by
          rw [hu_eq, map_add, map_sum, map_sum,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have h0a : ∑ k ∈ Finset.univ.erase j,
              Polynomial.aeval f p (a k • RKHS.scalarKer H (lam k)) = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              rw [map_smul, (hae_erase k hk).1, smul_zero]
          have h0b : ∑ k ∈ Finset.univ.erase j,
              Polynomial.aeval f p (b k • conjWirtingerSlice H Ω 1 (lam k).1) = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              rw [map_smul, (hae_erase k hk).2, smul_zero]
          rw [h0a, h0b, add_zero, add_zero, map_add]
        have hbj0 : b j = 0 := by
          have h0 : (f - μ j • 1) (Polynomial.aeval f p (u : H)) = 0 := by
            rw [hp_u, map_smul, LinearMap.sub_apply, hfu, LinearMap.smul_apply,
              one_apply_eq_self, sub_self, smul_zero]
          rw [hp_rhs, ← hlin_sub j, ← mul_apply_eq_comp, ← map_mul,
            mul_comm (Polynomial.X - Polynomial.C (μ j)) p, map_mul, mul_apply_eq_comp,
            hlin_sub j, map_add, map_smul, map_smul,
            show (f - μ j • 1) (RKHS.scalarKer H (lam j)) = 0 from by
              simp [LinearMap.sub_apply, hf_ker],
            smul_zero, zero_add, hf_dker j, map_smul,
            aeval_apply_of_eigen f (hf_ker j) p, smul_smul, smul_eq_zero] at h0
          rcases h0 with h | h
          · exact mul_eq_zero.mp h |>.resolve_right hp_eval
          · exact absurd h hxj0
        rw [hbj0, zero_smul, add_zero, map_smul, aeval_apply_of_eigen f (hf_ker j) p,
          smul_smul] at hp_rhs
        have hu_span : p.eval (μ j) • (u : H) =
            (p.eval (μ j) * a j) • RKHS.scalarKer H (lam j) := by
          rw [mul_comm (a j)] at hp_rhs
          exact hp_u.symm.trans hp_rhs
        have hu_val : (u : H) = a j • RKHS.scalarKer H (lam j) := by
          have h1 := congrArg (fun v : H ↦ (p.eval (μ j))⁻¹ • v) hu_span
          simpa [smul_smul, hp_eval] using h1
        rw [hu_val]
        exact Submodule.smul_mem _ (a j) (Submodule.subset_span (Set.mem_singleton _))
      have hproj_mem : ((A.ker.starProjection yj : mzModelSpace H Ω lam) : H) ∈
          Submodule.span ℂ {RKHS.scalarKer H (lam j)} :=
        hker_le _ (Submodule.starProjection_apply_mem A.ker yj)
      rw [Submodule.mem_span_singleton] at hproj_mem
      rcases hproj_mem with ⟨c, hc⟩
      have hmp_val : (A.moorePenrose hA xj : H) =
          conjWirtingerSlice H Ω 1 (lam j).1 - c • RKHS.scalarKer H (lam j) := by
        rw [hmp_eq, hc]
      have hmin1 : IsLocalMinOn (morError G) (genModelSpaceDiff H Ω r 1) Gr := by
        rwa [← genModelSpace_eq_genModelSpaceDiff_one]
      have hGr1 : Gr = ∑ k : Fin r, ∑ i ∈ Finset.range 1,
          (fun l _ ↦ γ l) k i • conjWirtingerSlice H Ω i (lam k).1 := by
        rw [hGr]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [conjWirtingerSlice_zero, kernelSliceExt_apply_mem (lam k).2]
      have hortho := orthocond_full (m := 1) (r := r) (k := r) hΩ
        (hm.of_le (by norm_cast)) hanti G Gr hlam (fun _ ↦ ⟨le_rfl, le_rfl⟩)
        (by simp) (fun k ↦ by simpa using hγ k) hGr1 hmin1
      have h1 : ⟪G - Gr, RKHS.scalarKer H (lam j)⟫_ℂ = 0 := by
        simpa using hortho (RKHS.scalarKer H (lam j))
          (Submodule.subset_span ⟨j, 0, zero_lt_one,
            by rw [conjWirtingerSlice_zero, kernelSliceExt_apply_mem (lam j).2]⟩)
          0 (Submodule.zero_mem _)
      have h2 : ⟪G - Gr, conjWirtingerSlice H Ω 1 (lam j).1⟫_ℂ = 0 := by
        simpa using hortho 0 (Submodule.zero_mem _) (conjWirtingerSlice H Ω 1 (lam j).1)
          (Submodule.subset_span ⟨j, 0, zero_lt_one, rfl⟩)
      change ⟪G - Gr, (A.moorePenrose hA xj : H)⟫_ℂ = 0
      rw [hmp_val, inner_sub_right, inner_smul_right, h1, h2, mul_zero, sub_self]
  · push Not at hγ
    rcases hγ with ⟨j₀, hj₀⟩
    rw [localMin_eq_of_coeff_zero G Gr hlam hGr hmin hj₀, sub_self, inner_zero_left]

end MzMLcSection

end MultiplierOptimality

end Papers.arxiv_2610_28224
