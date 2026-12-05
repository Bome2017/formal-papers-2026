module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Feng, Xiao Tang, "Higher regularity
   of solutions of an iterative functional equation", arXiv:2604.14244 (v1),
   https://arxiv.org/abs/2604.14244. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_14244.Operators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Higher-Order Jet Derivative Compatibility for $\Lambda$ and $\Psi_k$

This module establishes the exact higher-order chain-rule compatibility identity
$(\Lambda(\phi))^{(k+1)} = \Psi_{k+1}(\phi, \phi', \dots, \phi^{(k+1)})$ from Section 3 of
Liang Feng and Xiao Tang, *Higher regularity of solutions of an iterative functional equation*
(`arXiv:2604.14244v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `iteratedDeriv_lambdaOp_eq_psiOp`: proves that whenever $\phi \in C^{k+1}(\mathbb{R}) \cap
  C_b^{0,1}(\mathbb{R}; L)$ and $\phi_1, \dots, \phi_{k+1}$ equal $\phi', \dots, \phi^{(k+1)}$
  pointwise, $(\Lambda(\phi))^{(k+1)} = \Psi_{k+1}(\phi, \phi_1, \dots, \phi_{k+1})$ everywhere on
  $\mathbb{R}$.

## Source correspondence

- `Smooth_solu._func._equa.-latex-FT.tex`:
  - Section 3 `\eqref{qq}`, `\eqref{psik}`, `\eqref{H_k}`, `\eqref{www}` (lines 361–393, 462–465):
    `iteratedDeriv_lambdaOp_eq_psiOp`.
-/

@[expose] public section

noncomputable section

open Filter Function Set
open scoped BoundedContinuousFunction ContDiff NNReal Topology

namespace Papers.arxiv_2604_14244

@[simp] private lemma evalJetExpr_dite {k : ℕ} {L : ℝ} {ρ : Fin k → ℝ}
    (hρ : ∀ i : Fin k, 0 ≤ ρ i) (hInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ)
    (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv) (P : Prop) [Decidable P]
    (e₁ : P → JetExpr k) (e₂ : ¬P → JetExpr k)
    (p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i))) :
    evalJetExpr hρ hInvDeriv g f_inv hf_cont (dite P e₁ e₂) p =
      if h : P then evalJetExpr hρ hInvDeriv g f_inv hf_cont (e₁ h) p
      else evalJetExpr hρ hInvDeriv g f_inv hf_cont (e₂ h) p := by
  split_ifs <;> rfl

@[simp] private lemma gOp_val_apply' {ρ L : ℝ} (hρ : 0 ≤ ρ) (f_inv : ℝ → ℝ)
    (hf_cont : Continuous f_inv) (p : ClosedBallBcf ρ × LipBcf L) (x : ℝ) :
    (gOp hρ f_inv hf_cont p).1 x = p.1 (p.2 (f_inv x)) :=
  rfl

@[simp] private lemma bOp_val_apply' {ρ : ℝ} (hρ : 0 ≤ ρ) (f_inv : ℝ → ℝ)
    (hf_cont : Continuous f_inv) (ψ : ClosedBallBcf ρ) (x : ℝ) :
    (bOp hρ f_inv hf_cont ψ).1 x = ψ (f_inv x) :=
  rfl

private lemma evalJetExpr_innerCompExpr {n k u : ℕ} (hu1 : 1 ≤ u) (huk : u ≤ k)
    (hkn : k + 1 ≤ n)
    (ef : ContDiffDiffeomorph ℝ n ℝ ℝ)
    {L : ℝ} {ρ : Fin k → ℝ} (hρ : ∀ i : Fin k, 0 ≤ ρ i)
    (hInvDeriv fInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ)
    (hfInv_eq : ∀ j ∈ Finset.Icc 1 n, ∀ x : ℝ, fInvDeriv j x = iteratedDeriv j ef.symm x)
    (φ : LipBcf L) (hφ_cont : ContDiff ℝ (k + 1) φ)
    (φ_vec : ∀ i : Fin k, ClosedBallBcf (ρ i))
    (hφ_vec : ∀ i : Fin k, ∀ z : ℝ, φ_vec i z = iteratedDeriv (i.1 + 1) φ z)
    (x : ℝ) :
    evalJetExpr hρ hInvDeriv g ef.symm ef.symm.continuous
      (innerCompExpr k fInvDeriv u hu1 huk) (φ, φ_vec) x =
      iteratedDeriv u (φ ∘ ef.symm) x := by
  have hu_le_n : (u : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast (show u ≤ n by omega)
  have hu_le_k1 : (u : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast (show u ≤ k + 1 by omega)
  rw [Analysis.iteratedDeriv_comp_eq_faaDiBruno (hφ_cont.of_le hu_le_k1)
    (ef.contDiff_symm.of_le hu_le_n) x, innerCompExpr_def]
  rw [evalJetExpr_jetExprSum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  simp only [hℓ, ↓reduceDIte, evalJetExpr_smul, evalJetExpr_bTerm, opScalarMul_apply,
    FunLike.coe_mul, Pi.mul_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_prod,
    Finset.prod_apply, FunLike.coe_pow, Pi.pow_apply, smul_eq_mul, bOp_val_apply']
  have hord_pos : 1 ≤ Analysis.faaDiBrunoOrder u ℓ := by
    by_contra hlt; push Not at hlt
    have h0 : Analysis.faaDiBrunoOrder u ℓ = 0 := Nat.lt_one_iff.mp hlt
    have hall0 := Finset.sum_eq_zero_iff.mp h0
    have hsum := (Analysis.mem_faaDiBrunoPartitions_iff.mp hℓ).2
    have hzero : ∑ y ∈ (Finset.Icc 1 u).attach,
        y.1 * ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by rw [hall0 y hy, mul_zero]
    omega
  rw [hφ_vec]
  have hord_sub : Analysis.faaDiBrunoOrder u ℓ - 1 + 1 = Analysis.faaDiBrunoOrder u ℓ := by omega
  rw [hord_sub, mul_right_comm]
  congr 1
  refine Finset.prod_congr rfl fun y _ ↦ ?_
  have hy_mem : y.1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp y.2).1, (Finset.mem_Icc.mp y.2).2.trans (by omega)⟩
  rw [hfInv_eq y.1 hy_mem x]

private lemma evalJetExpr_doubleCompExpr {n k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hkn : k + 1 ≤ n)
    (ef : ContDiffDiffeomorph ℝ n ℝ ℝ)
    {L : ℝ} {ρ : Fin k → ℝ} (hρ : ∀ i : Fin k, 0 ≤ ρ i)
    (hInvDeriv fInvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ)
    (hfInv_eq : ∀ j ∈ Finset.Icc 1 n, ∀ x : ℝ, fInvDeriv j x = iteratedDeriv j ef.symm x)
    (φ : LipBcf L) (hφ_cont : ContDiff ℝ (k + 1) φ)
    (φ_vec : ∀ i : Fin k, ClosedBallBcf (ρ i))
    (hφ_vec : ∀ i : Fin k, ∀ z : ℝ, φ_vec i z = iteratedDeriv (i.1 + 1) φ z)
    (x : ℝ) :
    evalJetExpr hρ hInvDeriv g ef.symm ef.symm.continuous
      (doubleCompExpr k fInvDeriv i hi1 hik) (φ, φ_vec) x =
      iteratedDeriv i (φ ∘ (φ ∘ ef.symm)) x := by
  have hi_le_n : (i : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast (show i ≤ n by omega)
  have hi_le_k1 : (i : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast (show i ≤ k + 1 by omega)
  have hcomp_cont : ContDiff ℝ i (φ ∘ ef.symm) :=
    (hφ_cont.of_le hi_le_k1).comp (ef.contDiff_symm.of_le hi_le_n)
  rw [Analysis.iteratedDeriv_comp_eq_faaDiBruno (hφ_cont.of_le hi_le_k1) hcomp_cont x,
    doubleCompExpr_def]
  rw [evalJetExpr_jetExprSum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  simp only [hℓ, ↓reduceDIte, evalJetExpr_smul, evalJetExpr_mul, evalJetExpr_gTerm,
    opScalarMul_apply, opMul_apply, FunLike.coe_mul, Pi.mul_apply, FunLike.coe_smul, Pi.smul_apply,
    FunLike.coe_one, Pi.one_apply, smul_eq_mul, mul_one, gOp_val_apply',
    evalJetExpr_jetExprProd, FunLike.coe_prod, Finset.prod_apply,
    evalJetExpr_jetExprPow, FunLike.coe_pow, Pi.pow_apply]
  have hord_pos : 1 ≤ Analysis.faaDiBrunoOrder i ℓ := by
    by_contra hlt; push Not at hlt
    have h0 : Analysis.faaDiBrunoOrder i ℓ = 0 := Nat.lt_one_iff.mp hlt
    have hall0 := Finset.sum_eq_zero_iff.mp h0
    have hsum := (Analysis.mem_faaDiBrunoPartitions_iff.mp hℓ).2
    have hzero : ∑ y ∈ (Finset.Icc 1 i).attach,
        y.1 * ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by rw [hall0 y hy, mul_zero]
    omega
  rw [hφ_vec]
  have hord_sub : Analysis.faaDiBrunoOrder i ℓ - 1 + 1 = Analysis.faaDiBrunoOrder i ℓ := by omega
  rw [hord_sub, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun y _ ↦ ?_
  have hy1 : 1 ≤ y.1 := (Finset.mem_Icc.mp y.2).1
  have hyk : y.1 ≤ k := (Finset.mem_Icc.mp y.2).2.trans hik
  rw [evalJetExpr_innerCompExpr hy1 hyk hkn ef hρ hInvDeriv fInvDeriv g hfInv_eq φ hφ_cont
    φ_vec hφ_vec x]

private lemma evalJetExpr_uJetExpr {n k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k)
    (hkn : k + 1 ≤ n)
    (ef : ContDiffDiffeomorph ℝ n ℝ ℝ)
    {L : ℝ} {ρ : Fin k → ℝ} (hρ : ∀ i : Fin k, 0 ≤ ρ i)
    (hInvDeriv fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ)) (g : ℝ →ᵇ ℝ)
    (hg_cont : ContDiff ℝ n g)
    (hfInv_eq : ∀ j ∈ Finset.Icc 1 n, ∀ x : ℝ, fInvDeriv j x = iteratedDeriv j ef.symm x)
    (hgFinv_eq : ∀ j ∈ Finset.Icc 1 n, ∀ x : ℝ, gFinvDeriv j x = iteratedDeriv j (g ∘ ef.symm) x)
    (φ : LipBcf L) (hφ_cont : ContDiff ℝ (k + 1) φ)
    (φ_vec : ∀ i : Fin k, ClosedBallBcf (ρ i))
    (hφ_vec : ∀ i : Fin k, ∀ z : ℝ, φ_vec i z = iteratedDeriv (i.1 + 1) φ z)
    (x : ℝ) :
    evalJetExpr hρ hInvDeriv g ef.symm ef.symm.continuous
      (uJetExpr k fInvDeriv gFinvDeriv i hi1 hik) (φ, φ_vec) x =
      iteratedDeriv i (fun z : ℝ ↦ φ (φ (ef.symm z)) - g (ef.symm z)) x := by
  have hi_le_n : (i : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast (show i ≤ n by omega)
  have hi_le_k1 : (i : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast (show i ≤ k + 1 by omega)
  have h1 : ContDiffAt ℝ i (φ ∘ (φ ∘ ef.symm)) x :=
    ((hφ_cont.of_le hi_le_k1).comp ((hφ_cont.of_le hi_le_k1).comp
      (ef.contDiff_symm.of_le hi_le_n))).contDiffAt
  have h2 : ContDiffAt ℝ i (g ∘ ef.symm) x :=
    ((hg_cont.of_le hi_le_n).comp (ef.contDiff_symm.of_le hi_le_n)).contDiffAt
  have hsub_id :
      iteratedDeriv i (fun z : ℝ ↦ φ (φ (ef.symm z)) - g (ef.symm z)) x =
        iteratedDeriv i (φ ∘ (φ ∘ ef.symm)) x - iteratedDeriv i (g ∘ ef.symm) x :=
    iteratedDeriv_fun_sub h1 h2
  rw [hsub_id, uJetExpr_def]
  simp only [evalJetExpr_add, evalJetExpr_const, opAdd_apply, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_neg, Pi.neg_apply]
  rw [evalJetExpr_doubleCompExpr hi1 hik hkn ef hρ hInvDeriv fInvDeriv g hfInv_eq φ hφ_cont
    φ_vec hφ_vec x,
    hgFinv_eq i (Finset.mem_Icc.mpr ⟨hi1, hik.trans (by omega)⟩) x, sub_eq_add_neg]

/-- Jet derivative compatibility: if $\phi \in C^{k+1}(\mathbb{R}) \cap C_b^{0,1}(\mathbb{R}; L)$
and $\phi_1, \dots, \phi_{k+1}$ equal $\phi', \dots, \phi^{(k+1)}$ pointwise, then
$(\Lambda(\phi))^{(k+1)} = \Psi_{k+1}(\phi, \phi_1, \dots, \phi_{k+1})$ everywhere on
$\mathbb{R}$. -/
theorem iteratedDeriv_lambdaOp_eq_psiOp {n : ℕ} (k : ℕ) (hkn : k + 1 ≤ n)
    (eh ef : ContDiffDiffeomorph ℝ n ℝ ℝ)
    (g : ℝ →ᵇ ℝ) (hg_cont : ContDiff ℝ n g)
    {m α β L ρ_last : ℝ} {ρ : Fin k → ℝ}
    (hm_pos : 0 < m) (hα_pos : 0 < α) (hβ_nonneg : 0 ≤ β)
    (heh_lip : LipschitzWith (Real.toNNReal m⁻¹) eh.symm)
    (hef_lip : LipschitzWith (Real.toNNReal α⁻¹) ef.symm)
    (hg_lip : LipschitzWith (Real.toNNReal β) g)
    (hL_nonneg : 0 ≤ L) (hL_quad : L ^ 2 - m * α * L + β ≤ 0)
    (hρ : ∀ i : Fin k, 0 ≤ ρ i) (hρ_last : 0 ≤ ρ_last)
    (hInvDeriv fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ))
    (hhInv_eq : ∀ j ∈ Finset.Icc 1 n, ∀ y : ℝ, hInvDeriv j y = iteratedDeriv j eh.symm y)
    (hfInv_eq : ∀ j ∈ Finset.Icc 1 n, ∀ x : ℝ, fInvDeriv j x = iteratedDeriv j ef.symm x)
    (hgFinv_eq : ∀ j ∈ Finset.Icc 1 n, ∀ x : ℝ, gFinvDeriv j x = iteratedDeriv j (g ∘ ef.symm) x)
    (φ : LipBcf L) (hφ_cont : ContDiff ℝ (k + 1) φ)
    (φ_vec : ∀ i : Fin k, ClosedBallBcf (ρ i))
    (hφ_vec : ∀ i : Fin k, ∀ z : ℝ, φ_vec i z = iteratedDeriv (i.1 + 1) φ z)
    (φ_last : ClosedBallBcf ρ_last)
    (hφ_last : ∀ z : ℝ, φ_last z = iteratedDeriv (k + 1) φ z)
    (x : ℝ) :
    iteratedDeriv (k + 1)
        (lambdaOp eh ef g hm_pos hα_pos hβ_nonneg heh_lip hef_lip hg_lip hL_nonneg hL_quad φ) x =
      psiOp k hρ hρ_last hInvDeriv fInvDeriv gFinvDeriv g ef.symm ef.symm.continuous
        ((φ, φ_vec), φ_last) x := by
  have hm_le_n : ((k + 1 : ℕ) : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hkn
  have h1_le_n : 1 ≤ n := by omega
  let u : ℝ → ℝ := fun z ↦ φ (φ (ef.symm z)) - g (ef.symm z)
  have hlam_eq :
      ⇑(lambdaOp eh ef g hm_pos hα_pos hβ_nonneg heh_lip hef_lip hg_lip hL_nonneg hL_quad φ) =
      eh.symm ∘ u := by ext z; rfl
  rw [hlam_eq]
  by_cases hk : k = 0
  · subst hk
    simp only [zero_add, iteratedDeriv_one, psiOp_zero, FunLike.coe_mul, Pi.mul_apply,
      FunLike.coe_sub, Pi.sub_apply, fOp_apply, gOp_val_apply', bOp_val_apply']
    have hdiff_eh : Differentiable ℝ eh.symm := eh.symm.differentiable (by exact_mod_cast h1_le_n)
    have hdiff_ef : Differentiable ℝ ef.symm := ef.symm.differentiable (by exact_mod_cast h1_le_n)
    have hdiff_φ : Differentiable ℝ φ := hφ_cont.differentiable (by positivity)
    have hdiff_g : Differentiable ℝ g := hg_cont.differentiable (by positivity)
    have hu_deriv : HasDerivAt u
        (deriv φ (φ (ef.symm x)) * deriv φ (ef.symm x) * deriv ef.symm x -
          deriv (g ∘ ef.symm) x) x := by
      have h1 : HasDerivAt (φ ∘ (φ ∘ ef.symm))
          (deriv φ (φ (ef.symm x)) * (deriv φ (ef.symm x) * deriv ef.symm x)) x :=
        (hdiff_φ (φ (ef.symm x))).hasDerivAt.comp x
          ((hdiff_φ (ef.symm x)).hasDerivAt.comp x (hdiff_ef x).hasDerivAt)
      have h2 : HasDerivAt (g ∘ ef.symm) (deriv (g ∘ ef.symm) x) x :=
        ((hdiff_g.comp hdiff_ef) x).hasDerivAt
      have hu_eq : u = (φ ∘ (φ ∘ ef.symm)) - (g ∘ ef.symm) := rfl
      rw [hu_eq]
      simpa only [Function.comp_apply, mul_assoc] using h1.sub h2
    have htot : HasDerivAt (eh.symm ∘ u)
        (deriv eh.symm (u x) *
          (deriv φ (φ (ef.symm x)) * deriv φ (ef.symm x) * deriv ef.symm x -
            deriv (g ∘ ef.symm) x)) x :=
      (hdiff_eh (u x)).hasDerivAt.comp x hu_deriv
    rw [htot.deriv, hhInv_eq 1 (Finset.mem_Icc.mpr ⟨le_rfl, h1_le_n⟩) _,
      hfInv_eq 1 (Finset.mem_Icc.mpr ⟨le_rfl, h1_le_n⟩) x,
      hgFinv_eq 1 (Finset.mem_Icc.mpr ⟨le_rfl, h1_le_n⟩) x,
      hφ_last (φ (ef.symm x)), hφ_last (ef.symm x)]
    simp only [zero_add, iteratedDeriv_one, u]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    let m_ord : ℕ := k + 1
    have hm2 : 2 ≤ m_ord := by omega
    have hu_cont : ContDiff ℝ m_ord u :=
      (hφ_cont.comp (hφ_cont.comp (ef.contDiff_symm.of_le hm_le_n))).sub
        ((hg_cont.of_le hm_le_n).comp (ef.contDiff_symm.of_le hm_le_n))
    rw [Analysis.iteratedDeriv_comp_eq_principal_add hm2 (eh.contDiff_symm.of_le hm_le_n) hu_cont x]
    have hu_deriv_m : iteratedDeriv m_ord u x =
        iteratedDeriv m_ord (φ ∘ (φ ∘ ef.symm)) x - iteratedDeriv m_ord (g ∘ ef.symm) x :=
      iteratedDeriv_fun_sub
        (hφ_cont.comp (hφ_cont.comp (ef.contDiff_symm.of_le hm_le_n))).contDiffAt
        ((hg_cont.of_le hm_le_n).comp (ef.contDiff_symm.of_le hm_le_n)).contDiffAt
    have hcomp_cont : ContDiff ℝ m_ord (φ ∘ ef.symm) :=
      hφ_cont.comp (ef.contDiff_symm.of_le hm_le_n)
    rw [Analysis.iteratedDeriv_comp_eq_principal_add hm2 hφ_cont hcomp_cont x] at hu_deriv_m
    have hcomp_1 : iteratedDeriv 1 (φ ∘ ef.symm) x =
        iteratedDeriv 1 φ (ef.symm x) * iteratedDeriv 1 ef.symm x := by
      rw [Analysis.iteratedDeriv_comp_one (hφ_cont.of_le (by norm_cast; omega))
        ((ef.contDiff_symm.of_le hm_le_n).of_le (by norm_cast; omega)) x]
    let botP : Fin (m_ord + 1) → ℕ := Pi.single ⟨1, by omega⟩ m_ord
    have hfilt_bot : (Analysis.faaDiBrunoPartitions m_ord).filter
        (fun h ↦ ¬h ⟨1, by omega⟩ ≠ m_ord) = {botP} := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_singleton, not_not]
      constructor
      · rintro ⟨hh, h1⟩
        obtain ⟨h0, hsum⟩ := Analysis.mem_faaDiBrunoPartitions_iff.mp hh
        have hmem : 1 ∈ Finset.Icc 1 m_ord := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have hrest : ∑ y ∈ (Finset.Icc 1 m_ord).attach.erase ⟨1, hmem⟩,
            y.1 * h ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ = 0 := by
          have hs := Finset.add_sum_erase (Finset.Icc 1 m_ord).attach
            (fun y : {y // y ∈ Finset.Icc 1 m_ord} ↦
              y.1 * h ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩)
            (Finset.mem_attach _ ⟨1, hmem⟩)
          simp only [h1, one_mul] at hs
          omega
        ext j
        rcases eq_or_ne j 0 with rfl | hj0
        · simp [botP, h0]
        · rcases eq_or_ne j ⟨1, by omega⟩ with rfl | hj1'
          · simp only [botP, Pi.single_eq_same, h1]
          · have hj1 : 1 ≤ (j : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0)
            have hjle : (j : ℕ) ≤ m_ord := Nat.lt_succ_iff.mp j.2
            have hjerase : (⟨(j : ℕ), Finset.mem_Icc.mpr ⟨hj1, hjle⟩⟩ :
                {y // y ∈ Finset.Icc 1 m_ord}) ∈
                (Finset.Icc 1 m_ord).attach.erase ⟨1, hmem⟩ := by
              rw [Finset.mem_erase]
              exact ⟨fun e ↦ hj1' (Fin.ext (congrArg Subtype.val e)), Finset.mem_attach _ _⟩
            have hz := Finset.sum_eq_zero_iff.mp hrest _ hjerase
            simp only [mul_eq_zero] at hz
            have hjval : h j = 0 := hz.resolve_left (by omega)
            simp only [botP, Pi.single_eq_of_ne hj1', hjval]
      · rintro rfl
        refine ⟨Analysis.mem_faaDiBrunoPartitions_iff.mpr ⟨by simp [botP], ?_⟩, by simp [botP]⟩
        have hmem : 1 ∈ Finset.Icc 1 m_ord := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        rw [Finset.sum_eq_single ⟨1, hmem⟩]
        · simp [botP]
        · intro y _ hy
          have hne : (⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ : Fin (m_ord + 1)) ≠
              ⟨1, by omega⟩ := fun e ↦ hy (Subtype.ext (Fin.mk.inj_iff.mp e))
          simp only [botP, Pi.single_eq_of_ne hne, mul_zero]
        · intro hn'; exact absurd (Finset.mem_attach _ ⟨1, hmem⟩) hn'
    have hbot_term : ∀ (outerFn innerFn : ℝ → ℝ) (z_out z_in : ℝ),
        (Analysis.faaDiBrunoCoeff m_ord botP : ℝ) *
          iteratedDeriv (Analysis.faaDiBrunoOrder m_ord botP) outerFn z_out *
          ∏ y ∈ (Finset.Icc 1 m_ord).attach,
            (iteratedDeriv y.1 innerFn z_in) ^
              (botP ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩) =
        iteratedDeriv m_ord outerFn z_out * (iteratedDeriv 1 innerFn z_in) ^ m_ord := by
      intro outerFn innerFn z_out z_in
      have hmem : 1 ∈ Finset.Icc 1 m_ord := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have hord_bot : Analysis.faaDiBrunoOrder m_ord botP = m_ord := by
        rw [Analysis.faaDiBrunoOrder_def, Finset.sum_eq_single ⟨1, hmem⟩]
        · simp [botP]
        · intro y _ hy
          have hne : (⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ : Fin (m_ord + 1)) ≠
              ⟨1, by omega⟩ := fun e ↦ hy (Subtype.ext (Fin.mk.inj_iff.mp e))
          simp only [botP, Pi.single_eq_of_ne hne]
        · intro hn'; exact absurd (Finset.mem_attach _ ⟨1, hmem⟩) hn'
      have hcoeff_bot : Analysis.faaDiBrunoCoeff m_ord botP = 1 := by
        rw [Analysis.faaDiBrunoCoeff_def, Analysis.faaDiBrunoDenom_def,
          Finset.prod_eq_single ⟨1, hmem⟩]
        · simp [botP, Nat.div_self (Nat.factorial_pos m_ord)]
        · intro y _ hy
          have hne : (⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ : Fin (m_ord + 1)) ≠
              ⟨1, by omega⟩ := fun e ↦ hy (Subtype.ext (Fin.mk.inj_iff.mp e))
          simp only [botP, Pi.single_eq_of_ne hne, Nat.factorial_zero, pow_zero, mul_one]
        · intro hn'; exact absurd (Finset.mem_attach _ ⟨1, hmem⟩) hn'
      have hprod_bot : ∏ y ∈ (Finset.Icc 1 m_ord).attach,
          (iteratedDeriv y.1 innerFn z_in) ^
            (botP ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩) =
          (iteratedDeriv 1 innerFn z_in) ^ m_ord := by
        unfold botP
        rw [Finset.prod_eq_single ⟨1, hmem⟩]
        · simp
        · intro y _ hy
          have hne : (⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ : Fin (m_ord + 1)) ≠
              ⟨1, by omega⟩ := fun e ↦ hy (Subtype.ext (Fin.mk.inj_iff.mp e))
          simp only [Pi.single_eq_of_ne hne, pow_zero]
        · intro hn'; exact absurd (Finset.mem_attach _ ⟨1, hmem⟩) hn'
      rw [hcoeff_bot, hord_bot, hprod_bot]
      simp
    have hcomp_m : iteratedDeriv m_ord (φ ∘ ef.symm) x =
        iteratedDeriv m_ord φ (ef.symm x) * (iteratedDeriv 1 ef.symm x) ^ m_ord +
          ∑ h ∈ (Analysis.faaDiBrunoPartitions m_ord).filter (fun h ↦ h ⟨1, by omega⟩ ≠ m_ord),
            (Analysis.faaDiBrunoCoeff m_ord h : ℝ) *
              iteratedDeriv (Analysis.faaDiBrunoOrder m_ord h) φ (ef.symm x) *
              ∏ y ∈ (Finset.Icc 1 m_ord).attach,
                (iteratedDeriv y.1 ef.symm x) ^
                  (h ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩) := by
      rw [Analysis.iteratedDeriv_comp_eq_faaDiBruno hφ_cont (ef.contDiff_symm.of_le hm_le_n) x]
      have hsplit := Finset.sum_filter_add_sum_filter_not (Analysis.faaDiBrunoPartitions m_ord)
        (fun h ↦ h ⟨1, by omega⟩ ≠ m_ord)
        (fun h ↦ (Analysis.faaDiBrunoCoeff m_ord h : ℝ) *
          iteratedDeriv (Analysis.faaDiBrunoOrder m_ord h) φ (ef.symm x) *
          ∏ y ∈ (Finset.Icc 1 m_ord).attach,
            (iteratedDeriv y.1 ef.symm x) ^
              (h ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩))
      rw [← hsplit, add_comm, hfilt_bot, Finset.sum_singleton, hbot_term]
    have hprod_trunc : ∀ (fn : ℕ → ℝ) (q : Fin (k + 2) → ℕ),
        q ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0 →
        (∏ y ∈ (Finset.Icc 1 (k + 1)).attach,
          (fn y.1) ^ (q ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩)) =
        ∏ y ∈ (Finset.Icc 1 k).attach,
          (fn y.1) ^
            (q ⟨y.1, Nat.lt_succ_of_le (by have := (Finset.mem_Icc.mp y.2).2; omega)⟩) := by
      intro fn q hq0
      have hsplit_p := Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (k + 1)).attach
        (fun y : {y // y ∈ Finset.Icc 1 (k + 1)} ↦ y.1 = k + 1)
        (fun y : {y // y ∈ Finset.Icc 1 (k + 1)} ↦
          (fn y.1) ^ (q ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩))
      have htop_one :
          (∏ y ∈ (Finset.Icc 1 (k + 1)).attach.filter (fun y ↦ y.1 = k + 1),
            (fn y.1) ^ (q ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩)) = 1 := by
        refine Finset.prod_eq_one fun y hy ↦ ?_
        have hy_eq : y.1 = k + 1 := (Finset.mem_filter.mp hy).2
        have hidx : (⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ : Fin (k + 2)) =
            ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hy_eq
        simp only [hidx, hq0, pow_zero]
      rw [← hsplit_p, htop_one, one_mul]
      refine (Finset.prod_bij
        (fun (y : {y // y ∈ Finset.Icc 1 k}) _ ↦
          (⟨y.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp y.2).1,
            (Finset.mem_Icc.mp y.2).2.trans (Nat.le_succ k)⟩⟩ :
            {y // y ∈ Finset.Icc 1 (k + 1)}))
        (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, fun h_eq ↦ by
          have hy_le : y.1 ≤ k := (Finset.mem_Icc.mp y.2).2
          dsimp only at h_eq
          omega⟩)
        (fun y₁ _ y₂ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun y hy ↦ ?_)
        (fun _ _ ↦ rfl)).symm
      obtain ⟨_, hy_ne⟩ := Finset.mem_filter.mp hy
      have hy_le : y.1 ≤ k + 1 := (Finset.mem_Icc.mp y.2).2
      have hyk : y.1 ≤ k := by omega
      exact ⟨⟨y.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp y.2).1, hyk⟩⟩,
        Finset.mem_attach _ _, Subtype.ext rfl⟩
    rw [psiOp_of_ne_zero hk, hkExpr_def]
    simp only [evalJetExpr_add, evalJetExpr_mul, evalJetExpr_fTerm, evalJetExpr_gTerm,
      evalJetExpr_const, opAdd_apply, opMul_apply,
      FunLike.coe_add, Pi.add_apply, FunLike.coe_mul, Pi.mul_apply,
      FunLike.coe_pow, Pi.pow_apply, FunLike.coe_neg, Pi.neg_apply,
      fOp_apply, gOp_val_apply', bOp_val_apply']
    rw [hu_deriv_m, hcomp_1, hcomp_m]
    rw [hhInv_eq 1 (Finset.mem_Icc.mpr ⟨le_rfl, h1_le_n⟩) _,
      hfInv_eq 1 (Finset.mem_Icc.mpr ⟨le_rfl, h1_le_n⟩) x,
      hgFinv_eq (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hkn⟩) x,
      hφ_last (φ (ef.symm x)), hφ_last (ef.symm x),
      hφ_vec ⟨0, hk1⟩ (φ (ef.symm x)), hφ_vec ⟨0, hk1⟩ (ef.symm x)]
    simp only [zero_add]
    have hrem1 :
        evalJetExpr hρ hInvDeriv g ef.symm ef.symm.continuous
          (jetExprSum
            ((Analysis.faaDiBrunoPartitions (k + 1)).filter (fun h ↦ h ⟨1, by omega⟩ ≠ k + 1))
            fun h ↦
              if hh : h ∈ Analysis.faaDiBrunoPartitions (k + 1) ∧ h ⟨1, by omega⟩ ≠ k + 1 then
                JetExpr.smul ((Analysis.faaDiBrunoCoeff (k + 1) h : ℝ) •
                  ∏ y ∈ (Finset.Icc 1 (k + 1)).attach,
                    (fInvDeriv y.1) ^ (h ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩))
                  (JetExpr.bTerm ⟨Analysis.faaDiBrunoOrder (k + 1) h - 1, by
                    have hb := faaDiBrunoOrder_bounds_of_ne_principal hm2 hh.1 hh.2
                    dsimp only [m_ord] at hb
                    omega⟩)
              else JetExpr.const 0)
          (φ, φ_vec) x =
        ∑ h ∈ (Analysis.faaDiBrunoPartitions (k + 1)).filter (fun h ↦ h ⟨1, by omega⟩ ≠ k + 1),
          (Analysis.faaDiBrunoCoeff (k + 1) h : ℝ) *
            iteratedDeriv (Analysis.faaDiBrunoOrder (k + 1) h) φ (ef.symm x) *
            ∏ y ∈ (Finset.Icc 1 (k + 1)).attach,
              (iteratedDeriv y.1 ef.symm x) ^
                (h ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩) := by
      rw [evalJetExpr_jetExprSum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      obtain ⟨hh1, hh2⟩ := Finset.mem_filter.mp hh
      by_cases hcond : h ∈ Analysis.faaDiBrunoPartitions (k + 1) ∧ h ⟨1, by omega⟩ ≠ k + 1
      · rw [dite_eq_left_of_eq_true (eq_true hcond)]
        simp only [evalJetExpr_smul, evalJetExpr_bTerm, opScalarMul_apply,
          FunLike.coe_mul, Pi.mul_apply, FunLike.coe_smul, Pi.smul_apply,
          FunLike.coe_prod, Finset.prod_apply, FunLike.coe_pow, Pi.pow_apply,
          smul_eq_mul, bOp_val_apply']
        have hbnd := faaDiBrunoOrder_bounds_of_ne_principal hm2 hh1 hh2
        dsimp only [m_ord] at hbnd
        rw [hφ_vec]
        have hsub : Analysis.faaDiBrunoOrder (k + 1) h - 1 + 1 =
            Analysis.faaDiBrunoOrder (k + 1) h := by omega
        rw [hsub, mul_right_comm]
        congr 1
        refine Finset.prod_congr rfl fun y _ ↦ ?_
        have hy_mem : y.1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp y.2).1, (Finset.mem_Icc.mp y.2).2.trans hkn⟩
        rw [hfInv_eq y.1 hy_mem x]
      · exact absurd ⟨hh1, hh2⟩ hcond
    have hrem2 :
        evalJetExpr hρ hInvDeriv g ef.symm ef.symm.continuous
          (jetExprSum ((Analysis.faaDiBrunoPartitions (k + 1)).filter (fun t ↦
              t ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0 ∧ t ⟨1, by omega⟩ ≠ k + 1))
            fun t ↦
              if ht : t ∈ Analysis.faaDiBrunoPartitions (k + 1) ∧
                  t ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0 ∧ t ⟨1, by omega⟩ ≠ k + 1 then
                JetExpr.smul ((Analysis.faaDiBrunoCoeff (k + 1) t : ℝ) • (1 : ℝ →ᵇ ℝ))
                  (JetExpr.mul
                    (JetExpr.gTerm ⟨Analysis.faaDiBrunoOrder (k + 1) t - 1, by
                      have hb := faaDiBrunoOrder_bounds_of_ne_principal hm2 ht.1 ht.2.2
                      dsimp only [m_ord] at hb
                      omega⟩)
                    (jetExprProd (Finset.Icc 1 k).attach fun y ↦
                      jetExprPow (innerCompExpr k fInvDeriv y.1 (Finset.mem_Icc.mp y.2).1
                        (Finset.mem_Icc.mp y.2).2)
                        (t ⟨y.1, Nat.lt_succ_of_le (by have := (Finset.mem_Icc.mp y.2).2; omega)⟩)))
              else JetExpr.const 0)
          (φ, φ_vec) x =
        ∑ t ∈ (Analysis.faaDiBrunoPartitions (k + 1)).filter (fun t ↦
            t ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0 ∧ t ⟨1, by omega⟩ ≠ k + 1),
          (Analysis.faaDiBrunoCoeff (k + 1) t : ℝ) *
            iteratedDeriv (Analysis.faaDiBrunoOrder (k + 1) t) φ (φ (ef.symm x)) *
            ∏ y ∈ (Finset.Icc 1 (k + 1)).attach,
              (iteratedDeriv y.1 (φ ∘ ef.symm) x) ^
                (t ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩) := by
      rw [evalJetExpr_jetExprSum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      obtain ⟨ht1, ht2, ht3⟩ := Finset.mem_filter.mp ht
      by_cases hcond : t ∈ Analysis.faaDiBrunoPartitions (k + 1) ∧
          t ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0 ∧ t ⟨1, by omega⟩ ≠ k + 1
      · rw [dite_eq_left_of_eq_true (eq_true hcond)]
        simp only [evalJetExpr_smul, evalJetExpr_mul, evalJetExpr_gTerm,
          opScalarMul_apply, opMul_apply, FunLike.coe_mul, Pi.mul_apply,
          FunLike.coe_smul, Pi.smul_apply, FunLike.coe_one, Pi.one_apply,
          smul_eq_mul, mul_one, gOp_val_apply',
          evalJetExpr_jetExprProd, FunLike.coe_prod, Finset.prod_apply,
          evalJetExpr_jetExprPow, FunLike.coe_pow, Pi.pow_apply]
        have hbnd := faaDiBrunoOrder_bounds_of_ne_principal hm2 ht1 ht3
        dsimp only [m_ord] at hbnd
        rw [hφ_vec, hprod_trunc (fun j : ℕ ↦ iteratedDeriv j (φ ∘ ef.symm) x) t ht2]
        have hsub : Analysis.faaDiBrunoOrder (k + 1) t - 1 + 1 =
            Analysis.faaDiBrunoOrder (k + 1) t := by omega
        rw [hsub, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun y _ ↦ ?_
        rw [evalJetExpr_innerCompExpr (Finset.mem_Icc.mp y.2).1 (Finset.mem_Icc.mp y.2).2 hkn
          ef hρ hInvDeriv fInvDeriv g hfInv_eq φ hφ_cont φ_vec hφ_vec x]
      · exact absurd ⟨ht1, ht2, ht3⟩ hcond
    have hrem3 :
        evalJetExpr hρ hInvDeriv g ef.symm ef.symm.continuous
          (jetExprSum ((Analysis.faaDiBrunoPartitions (k + 1)).filter (fun ℓ ↦
              ℓ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0))
            fun ℓ ↦
              JetExpr.smul ((Analysis.faaDiBrunoCoeff (k + 1) ℓ : ℝ) • (1 : ℝ →ᵇ ℝ))
                (JetExpr.mul (JetExpr.fTerm (Analysis.faaDiBrunoOrder (k + 1) ℓ))
                  (jetExprProd (Finset.Icc 1 k).attach fun y ↦
                    jetExprPow (uJetExpr k fInvDeriv gFinvDeriv y.1
                      (Finset.mem_Icc.mp y.2).1 (Finset.mem_Icc.mp y.2).2)
                      (ℓ ⟨y.1, Nat.lt_succ_of_le (by have := (Finset.mem_Icc.mp y.2).2; omega)⟩))))
          (φ, φ_vec) x =
        iteratedDeriv (k + 1) eh.symm (u x) * (iteratedDeriv 1 u x) ^ (k + 1) +
          ∑ ℓ ∈ (Analysis.faaDiBrunoPartitions (k + 1)).filter (fun ℓ ↦
              ℓ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0 ∧ ℓ ⟨1, by omega⟩ ≠ k + 1),
            (Analysis.faaDiBrunoCoeff (k + 1) ℓ : ℝ) *
              iteratedDeriv (Analysis.faaDiBrunoOrder (k + 1) ℓ) eh.symm (u x) *
              ∏ y ∈ (Finset.Icc 1 (k + 1)).attach,
                (iteratedDeriv y.1 u x) ^
                  (ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩) := by
      rw [evalJetExpr_jetExprSum, FunLike.coe_sum, Finset.sum_apply]
      have hterm : ∀ ℓ ∈ (Analysis.faaDiBrunoPartitions (k + 1)).filter (fun ℓ ↦
          ℓ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0),
          evalJetExpr hρ hInvDeriv g ef.symm ef.symm.continuous
            (JetExpr.smul ((Analysis.faaDiBrunoCoeff (k + 1) ℓ : ℝ) • (1 : ℝ →ᵇ ℝ))
              (JetExpr.mul (JetExpr.fTerm (Analysis.faaDiBrunoOrder (k + 1) ℓ))
                (jetExprProd (Finset.Icc 1 k).attach fun y ↦
                  jetExprPow (uJetExpr k fInvDeriv gFinvDeriv y.1
                    (Finset.mem_Icc.mp y.2).1 (Finset.mem_Icc.mp y.2).2)
                    (ℓ ⟨y.1, Nat.lt_succ_of_le (by have := (Finset.mem_Icc.mp y.2).2; omega)⟩))))
            (φ, φ_vec) x =
          (Analysis.faaDiBrunoCoeff (k + 1) ℓ : ℝ) *
            iteratedDeriv (Analysis.faaDiBrunoOrder (k + 1) ℓ) eh.symm (u x) *
            ∏ y ∈ (Finset.Icc 1 (k + 1)).attach,
              (iteratedDeriv y.1 u x) ^
                (ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩) := by
        intro ℓ hℓ
        obtain ⟨hℓ1, hℓ0⟩ := Finset.mem_filter.mp hℓ
        simp only [evalJetExpr_smul, evalJetExpr_mul, evalJetExpr_fTerm,
          opScalarMul_apply, opMul_apply, FunLike.coe_mul, Pi.mul_apply,
          FunLike.coe_smul, Pi.smul_apply, FunLike.coe_one, Pi.one_apply,
          smul_eq_mul, mul_one, fOp_apply,
          evalJetExpr_jetExprProd, FunLike.coe_prod, Finset.prod_apply,
          evalJetExpr_jetExprPow, FunLike.coe_pow, Pi.pow_apply]
        have hord_pos : 1 ≤ Analysis.faaDiBrunoOrder (k + 1) ℓ := by
          by_contra hlt; push Not at hlt
          have h0 : Analysis.faaDiBrunoOrder (k + 1) ℓ = 0 := Nat.lt_one_iff.mp hlt
          have hall0 := Finset.sum_eq_zero_iff.mp h0
          have hsum := (Analysis.mem_faaDiBrunoPartitions_iff.mp hℓ1).2
          have hzero : ∑ y ∈ (Finset.Icc 1 (k + 1)).attach,
              y.1 * ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ = 0 :=
            Finset.sum_eq_zero fun y hy ↦ by rw [hall0 y hy, mul_zero]
          omega
        have hord_le : Analysis.faaDiBrunoOrder (k + 1) ℓ ≤ k + 1 := by
          have hsum := (Analysis.mem_faaDiBrunoPartitions_iff.mp hℓ1).2
          rw [Analysis.faaDiBrunoOrder_def]
          calc ∑ y ∈ (Finset.Icc 1 (k + 1)).attach,
                ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩
              ≤ ∑ y ∈ (Finset.Icc 1 (k + 1)).attach,
                  y.1 * ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩ :=
                Finset.sum_le_sum fun y _ ↦
                  Nat.le_mul_of_pos_left _ (by have := (Finset.mem_Icc.mp y.2).1; omega)
            _ = k + 1 := hsum
        rw [hhInv_eq (Analysis.faaDiBrunoOrder (k + 1) ℓ)
          (Finset.mem_Icc.mpr ⟨hord_pos, hord_le.trans hkn⟩) (u x),
          hprod_trunc (fun j : ℕ ↦ iteratedDeriv j u x) ℓ hℓ0, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun y _ ↦ ?_
        rw [evalJetExpr_uJetExpr (Finset.mem_Icc.mp y.2).1 (Finset.mem_Icc.mp y.2).2 hkn
          ef hρ hInvDeriv fInvDeriv gFinvDeriv g hg_cont hfInv_eq hgFinv_eq
          φ hφ_cont φ_vec hφ_vec x]
      rw [Finset.sum_congr rfl hterm]
      have hsplit2 := Finset.sum_filter_add_sum_filter_not
        ((Analysis.faaDiBrunoPartitions (k + 1)).filter (fun ℓ ↦
          ℓ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0))
        (fun ℓ ↦ ℓ ⟨1, by omega⟩ ≠ k + 1)
        (fun ℓ ↦ (Analysis.faaDiBrunoCoeff (k + 1) ℓ : ℝ) *
          iteratedDeriv (Analysis.faaDiBrunoOrder (k + 1) ℓ) eh.symm (u x) *
          ∏ y ∈ (Finset.Icc 1 (k + 1)).attach,
            (iteratedDeriv y.1 u x) ^
              (ℓ ⟨y.1, Nat.lt_succ_of_le (Finset.mem_Icc.mp y.2).2⟩))
      rw [← hsplit2, add_comm]
      have hfilt2 : ((Analysis.faaDiBrunoPartitions (k + 1)).filter (fun ℓ ↦
          ℓ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0)).filter (fun ℓ ↦ ¬ℓ ⟨1, by omega⟩ ≠ k + 1) =
          {botP} := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩
          have hmem_b : ℓ ∈ (Analysis.faaDiBrunoPartitions m_ord).filter
              (fun h ↦ ¬h ⟨1, by omega⟩ ≠ m_ord) := Finset.mem_filter.mpr ⟨h1, h2⟩
          rw [hfilt_bot, Finset.mem_singleton] at hmem_b
          exact hmem_b
        · rintro rfl
          have hmem_b : botP ∈ (Analysis.faaDiBrunoPartitions m_ord).filter
              (fun h ↦ ¬h ⟨1, by omega⟩ ≠ m_ord) := by
            rw [hfilt_bot]; exact Finset.mem_singleton_self _
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hmem_b
          have hne_top : (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (m_ord + 1)) ≠
              ⟨1, by omega⟩ := fun e ↦ by have := Fin.mk.inj_iff.mp e; omega
          exact ⟨⟨h1, by simp only [botP, Pi.single_eq_of_ne hne_top]⟩, h2⟩
      have hfilt_and : ((Analysis.faaDiBrunoPartitions (k + 1)).filter (fun ℓ ↦
          ℓ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0)).filter (fun ℓ ↦ ℓ ⟨1, by omega⟩ ≠ k + 1) =
          (Analysis.faaDiBrunoPartitions (k + 1)).filter (fun ℓ ↦
            ℓ ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = 0 ∧ ℓ ⟨1, by omega⟩ ≠ k + 1) := by
        ext ℓ; simp only [Finset.mem_filter, and_assoc]
      rw [hfilt2, hfilt_and, Finset.sum_singleton]
      exact congrArg (· + _) (hbot_term eh.symm u (u x) x)
    rw [hrem1, hrem2, hrem3]
    dsimp only [m_ord, u]
    simp only [Function.comp_apply]
    ring

end Papers.arxiv_2604_14244

end
