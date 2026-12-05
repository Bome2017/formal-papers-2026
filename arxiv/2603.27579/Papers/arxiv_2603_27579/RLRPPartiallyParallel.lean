module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weihao Tang, Hongjin He, "A Robust Low-Rank
   Prior Model for Structured Cartoon-Texture Image Decomposition with Heavy-Tailed Noise",
   arXiv:2603.27579 (v1), https://arxiv.org/abs/2603.27579. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_27579/README.md.
-/

public import Papers.arxiv_2603_27579.PartiallyParallelSplitting

import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# RLRP ($\Phi = I$) Specialization of Partially Parallel Splitting and Errata Witness

Specializes the three-block partially parallel splitting method (`PartiallyParallelSplitting`) to
the RLRP model `\eqref{RLRP}` with $\Phi = I$ (`\eqref{R-RLRP}`, `\eqref{tb}`), connects saddle
points of `\eqref{SD-one}` to global minimizers of `\eqref{RLRP}`, proves a concrete $2 \times 2$
joint-hypothesis witness with nonzero observation $b_0$ and nonzero multiplier $\lambda^*$, and
exhibits the `\eqref{prel}` discrepancy counterexample from Section 3.2 of Tang and He
(`arXiv:2603.27579v1`).

## Main declarations

- **RLRP ($\Phi = I$) block splitting (`\eqref{R-RLRP}`, `\eqref{tb}`)**: `RLRPGradL2`,
  `RLRPBlockSpace`, `rlrpBlockA`, `rlrpBlockB`, `rlrpBlockC`, `rlrpBlockF`, `rlrpBlockG`,
  `rlrpBlockH`.
- **Optimality & convergence**: `isMinOn_rlrpObjective_id_of_ppsmSaddlePoint`,
  `isPPSMTrajectory_rlrp_iff`, `rlrp_ppsm_convergence_and_rate`,
  `rlrp_ppsm_twoByTwo_joint_witness`.
- **Errata witness (`\eqref{prel}`)**: `printedPreLambda2`, `printed_prel_neq_ppsml_witness`.

## Source correspondence

Corresponds to `RLRP_0329.tex` (`arXiv:2603.27579v1`), Section 3.2:
- `\eqref{R-RLRP}`, `\eqref{tb}`: `rlrpBlockA`, `rlrpBlockB`, `rlrpBlockC`, `rlrpBlockF`,
  `rlrpBlockG`, `rlrpBlockH`.
- `\eqref{u_update}`–`\eqref{relax}`, Algorithm `\ref{alg_I}`: `isPPSMTrajectory_rlrp_iff`.
- **Theorem 1** RLRP specialization: `rlrp_ppsm_convergence_and_rate`.

## Formalization Notes

- In `\eqref{prel}` (line 329 of `RLRP_0329.tex`), the second block of `\eqref{ppsml}` is printed as
  $\tilde{\lambda}_2^k = \lambda_1^k - \frac{\beta}{s}(u^{k+1} + v^{k+1} - z^k)$ instead of
  $\lambda_2^k - \frac{\beta}{s}(u^{k+1} + v^k - z^k)$; see `printed_prel_neq_ppsml_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2603_27579

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace
open Filter Topology

/-! ### 1. Block Spaces and Linear Operators for RLRP ($\Phi = I$) -/

section RLRPBlocks

/-- $\ell_2$-normed product space for discrete gradient fields $y = (y_1, y_2)$
(`\eqref{R-RLRP}`, line 251). -/
abbrev RLRPGradL2 (m n : ℕ) :=
  WithLp 2 (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ)

/-- $\ell_2$-normed block constraint space for $w = (y, z)$ and $\lambda = (\lambda_1, \lambda_2)$
in the three-block splitting `\eqref{R-RLRP}` (lines 251–271). -/
abbrev RLRPBlockSpace (m n : ℕ) :=
  WithLp 2 (RLRPGradL2 m n × Matrix (Fin m) (Fin n) ℝ)

lemma rl2_ext {m n : ℕ} {x y : RLRPGradL2 m n}
    (h1 : x.ofLp.1 = y.ofLp.1) (h2 : x.ofLp.2 = y.ofLp.2) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

lemma rblock_ext {m n : ℕ} {x y : RLRPBlockSpace m n}
    (h1 : x.ofLp.1 = y.ofLp.1) (h2 : x.ofLp.2 = y.ofLp.2) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Linear map `E →ₗ[ℝ] F` using the `AddCommMonoid` and `Module ℝ` instances induced by
`[NormedAddCommGroup]` and `[InnerProductSpace ℝ]`. -/
abbrev InnerLinearMap (E F : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] :=
  E →ₗ[ℝ] F

/-- Construct an `InnerLinearMap E F` using the `[NormedAddCommGroup]` and
`[InnerProductSpace ℝ]` algebra instances. -/
def mkInnerLinear {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (toFun : E → F)
    (map_add' : ∀ x y : E, toFun (x + y) = toFun x + toFun y)
    (map_smul' : ∀ (c : ℝ) (x : E), toFun (c • x) = c • toFun x) :
    InnerLinearMap E F :=
  { toFun := toFun, map_add' := map_add', map_smul' := map_smul' }

private lemma rlrpBlock_inner_eq {m n : ℕ} (x y : RLRPBlockSpace m n) :
    ⟪x, y⟫_ℝ = gradInner x.ofLp.1.ofLp y.ofLp.1.ofLp + ⟪x.ofLp.2, y.ofLp.2⟫_ℝ := rfl

/-- Linear operator $A = \binom{\nabla}{I}$ in `\eqref{R-RLRP}` (lines 259–262). -/
def rlrpBlockA (m n : ℕ) : InnerLinearMap (Matrix (Fin m) (Fin n) ℝ) (RLRPBlockSpace m n) :=
  mkInnerLinear
    (fun u ↦ WithLp.toLp 2 (WithLp.toLp 2 (gradLin m n u), u))
    (fun u₁ u₂ ↦ rblock_ext (rl2_ext
      (congrArg Prod.fst (map_add (gradLin m n) u₁ u₂))
      (congrArg Prod.snd (map_add (gradLin m n) u₁ u₂))) rfl)
    (fun c u ↦ by
      refine ext_inner_right ℝ fun y ↦ ?_
      conv_rhs => rw [real_inner_smul_left]
      rw [rlrpBlock_inner_eq, rlrpBlock_inner_eq]
      dsimp only
      rw [inner_gradLin_eq_inner_gradAdjLin, inner_gradLin_eq_inner_gradAdjLin,
        real_inner_smul_left, real_inner_smul_left]
      ring)

@[simp]
theorem rlrpBlockA_apply {m n : ℕ} (u : Matrix (Fin m) (Fin n) ℝ) :
    rlrpBlockA m n u = WithLp.toLp 2 (WithLp.toLp 2 (gradLin m n u), u) := rfl

/-- Linear operator $B = \binom{O}{I}$ in `\eqref{R-RLRP}` (lines 263–266). -/
def rlrpBlockB (m n : ℕ) : InnerLinearMap (Matrix (Fin m) (Fin n) ℝ) (RLRPBlockSpace m n) :=
  mkInnerLinear
    (fun v ↦ WithLp.toLp 2 (0, v))
    (fun _ _ ↦ rblock_ext (rl2_ext (add_zero 0).symm (add_zero 0).symm) rfl)
    (fun c v ↦ by
      refine ext_inner_right ℝ fun y ↦ ?_
      conv_rhs => rw [real_inner_smul_left]
      rw [rlrpBlock_inner_eq, rlrpBlock_inner_eq, gradInner_def]
      simp only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero, inner_zero_left, add_zero,
        zero_add, real_inner_smul_left])

@[simp]
theorem rlrpBlockB_apply {m n : ℕ} (v : Matrix (Fin m) (Fin n) ℝ) :
    rlrpBlockB m n v = WithLp.toLp 2 (0, v) := rfl

/-- Linear operator $C = \binom{-I \;\; O}{O \;\; -I} = -I$ in `\eqref{R-RLRP}` (lines 267–270). -/
def rlrpBlockC (m n : ℕ) : InnerLinearMap (RLRPBlockSpace m n) (RLRPBlockSpace m n) :=
  mkInnerLinear
    (fun w ↦ -w)
    (fun w₁ w₂ ↦ neg_add w₁ w₂)
    (fun c w ↦ by
      refine ext_inner_right ℝ fun y ↦ ?_
      simp only [inner_neg_left, real_inner_smul_left, mul_neg])

@[simp]
theorem rlrpBlockC_apply {m n : ℕ} (w : RLRPBlockSpace m n) :
    rlrpBlockC m n w = -w := rfl

theorem injective_rlrpBlockA (m n : ℕ) : Function.Injective (rlrpBlockA m n) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h2 := congrArg (fun x : RLRPBlockSpace m n ↦ x.ofLp.2) hu
  simpa [rlrpBlockA_apply] using h2

theorem injective_rlrpBlockB (m n : ℕ) : Function.Injective (rlrpBlockB m n) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h2 := congrArg (fun x : RLRPBlockSpace m n ↦ x.ofLp.2) hv
  simpa [rlrpBlockB_apply] using h2

theorem injective_rlrpBlockC (m n : ℕ) : Function.Injective (rlrpBlockC m n) :=
  neg_injective

end RLRPBlocks

/-! ### 2. Block Objectives, Saddle Points, and Theorem 1 for RLRP -/

section RLRPTheorem1

/-- First block objective $f(u) = 0$ in `\eqref{tb}` (line 282). -/
def rlrpBlockF (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ → ℝ := fun _ ↦ 0

theorem rlrpBlockF_def (m n : ℕ) (u : Matrix (Fin m) (Fin n) ℝ) :
    rlrpBlockF m n u = 0 := rfl

/-- Second block objective $g(v) = \mu \|v\|_*$ in `\eqref{tb}` (line 283). -/
def rlrpBlockG (m n : ℕ) (μ : ℝ) : Matrix (Fin m) (Fin n) ℝ → ℝ :=
  fun v ↦ μ * Matrix.nuclearNorm v

theorem rlrpBlockG_def (m n : ℕ) (μ : ℝ) (v : Matrix (Fin m) (Fin n) ℝ) :
    rlrpBlockG m n μ v = μ * Matrix.nuclearNorm v := rfl

/-- Third block objective $h(y, z) = \tau \||y|\|_1 + \rho_c(z - b_0)$ in `\eqref{tb}`
(line 284). -/
def rlrpBlockH {m n : ℕ} (b₀ : Matrix (Fin m) (Fin n) ℝ) (τ c : ℝ) :
    RLRPBlockSpace m n → ℝ :=
  fun w ↦
    let y₁ : Matrix (Fin m) (Fin n) ℝ := w.ofLp.1.ofLp.1
    let y₂ : Matrix (Fin m) (Fin n) ℝ := w.ofLp.1.ofLp.2
    let z : Matrix (Fin m) (Fin n) ℝ := w.ofLp.2
    τ * ∑ i : Fin m, ∑ j : Fin n, Real.sqrt (y₁ i j ^ 2 + y₂ i j ^ 2) +
      huberMatrix c (z - b₀)

theorem rlrpBlockH_def {m n : ℕ} (b₀ : Matrix (Fin m) (Fin n) ℝ) (τ c : ℝ)
    (w : RLRPBlockSpace m n) :
    rlrpBlockH b₀ τ c w =
      τ * ∑ i : Fin m, ∑ j : Fin n,
          Real.sqrt (w.ofLp.1.ofLp.1 i j ^ 2 + w.ofLp.1.ofLp.2 i j ^ 2) +
        huberMatrix c (w.ofLp.2 - b₀) := rfl

theorem convexOn_rlrpBlockF (m n : ℕ) : ConvexOn ℝ Set.univ (rlrpBlockF m n) :=
  convexOn_const 0 convex_univ

theorem convexOn_rlrpBlockG (m n : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    ConvexOn ℝ Set.univ (rlrpBlockG m n μ) :=
  (Matrix.convexOn_nuclearNorm (m := Fin m) (n := Fin n)).smul hμ

theorem convexOn_rlrpBlockH {m n : ℕ} (b₀ : Matrix (Fin m) (Fin n) ℝ) {τ c : ℝ}
    (hτ : 0 ≤ τ) (hc : 0 < c) :
    ConvexOn ℝ Set.univ (rlrpBlockH b₀ τ c) := by
  have h1 : ConvexOn ℝ Set.univ (fun w : RLRPBlockSpace m n ↦
      τ * ∑ i : Fin m, ∑ j : Fin n,
        Real.sqrt (w.ofLp.1.ofLp.1 i j ^ 2 + w.ofLp.1.ofLp.2 i j ^ 2)) := by
    refine ConvexOn.smul hτ ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only
    have hpt := (convexOn_isotropicNormField m n).2
      (Set.mem_univ w₁.ofLp.1.ofLp) (Set.mem_univ w₂.ofLp.1.ofLp) ha hb hab
    simpa [isotropicNormField_def] using hpt
  have h2 : ConvexOn ℝ Set.univ (fun w : RLRPBlockSpace m n ↦
      huberMatrix c (w.ofLp.2 - b₀)) := by
    refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only
    have hlin : (a • w₁ + b • w₂).ofLp.2 - b₀ =
        a • (w₁.ofLp.2 - b₀) + b • (w₂.ofLp.2 - b₀) := by
      have h1_eq : (a • w₁ + b • w₂).ofLp.2 = a • w₁.ofLp.2 + b • w₂.ofLp.2 := rfl
      have hbo : b₀ = a • b₀ + b • b₀ := by rw [← add_smul, hab, one_smul]
      rw [h1_eq]
      conv_lhs => rw [hbo]
      rw [smul_sub, smul_sub]
      module
    rw [hlin]
    exact (convexOn_huberMatrix (p := m) (q := n) hc).2
      (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  convert h1.add h2 using 1
  funext w
  exact rlrpBlockH_def b₀ τ c w

/-- Any saddle point of `\eqref{SD-one}` for the RLRP three-block splitting `\eqref{R-RLRP}`
satisfies $y^* = \nabla u^*$, $z^* = u^* + v^*$, and yields a global minimizer $(u^*, v^*)$ of the
RLRP objective `\eqref{RLRP}` at $\Phi = I$. -/
theorem isMinOn_rlrpObjective_id_of_ppsmSaddlePoint {m n : ℕ}
    (b₀ : Matrix (Fin m) (Fin n) ℝ) {τ μ c : ℝ}
    {uStar vStar : Matrix (Fin m) (Fin n) ℝ} {wStar lamStar : RLRPBlockSpace m n}
    (hsaddle : IsPPSMSaddlePoint (rlrpBlockF m n) (rlrpBlockG m n μ) (rlrpBlockH b₀ τ c)
      (rlrpBlockA m n) (rlrpBlockB m n) (rlrpBlockC m n) uStar vStar wStar lamStar) :
    wStar.ofLp.1.ofLp = gradLin m n uStar ∧
      wStar.ofLp.2 = uStar + vStar ∧
      IsMinOn (rlrpObjective LinearMap.id b₀ τ μ c) Set.univ (uStar, vStar) := by
  obtain ⟨hmax, hmin⟩ := (isPPSMSaddlePoint_def _ _ _ _ _ _ _ _ _ _).mp hsaddle
  have hfeas : rlrpBlockA m n uStar + rlrpBlockB m n vStar + rlrpBlockC m n wStar = 0 := by
    set res := rlrpBlockA m n uStar + rlrpBlockB m n vStar + rlrpBlockC m n wStar
    have h1 := hmax (lamStar - res)
    simp only [ppsmAugmentedLag_def, zero_div, zero_mul, add_zero, inner_sub_left] at h1
    have hsq : ‖res‖ ^ 2 ≤ 0 := by rw [← real_inner_self_eq_norm_sq]; linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  have hy_eq : wStar.ofLp.1.ofLp = gradLin m n uStar := by
    have h1 := congrArg (fun x : RLRPBlockSpace m n ↦ x.ofLp.1.ofLp) hfeas
    simp only [rlrpBlockA_apply, rlrpBlockB_apply, rlrpBlockC_apply, WithLp.ofLp_add,
      WithLp.ofLp_neg, Prod.fst_add, Prod.fst_neg, WithLp.ofLp_zero, Prod.fst_zero] at h1
    rw [add_zero, ← sub_eq_add_neg, sub_eq_zero] at h1
    exact h1.symm
  have hz_eq : wStar.ofLp.2 = uStar + vStar := by
    have h2 := congrArg (fun x : RLRPBlockSpace m n ↦ x.ofLp.2) hfeas
    simp only [rlrpBlockA_apply, rlrpBlockB_apply, rlrpBlockC_apply, WithLp.ofLp_add,
      WithLp.ofLp_neg, Prod.snd_add, Prod.snd_neg, WithLp.ofLp_zero, Prod.snd_zero] at h2
    rw [← sub_eq_add_neg, sub_eq_zero] at h2
    exact h2.symm
  refine ⟨hy_eq, hz_eq, isMinOn_univ_iff.mpr fun uv' ↦ ?_⟩
  let w' : RLRPBlockSpace m n :=
    WithLp.toLp 2 (WithLp.toLp 2 (gradLin m n uv'.1), uv'.1 + uv'.2)
  have hfeas' : rlrpBlockA m n uv'.1 + rlrpBlockB m n uv'.2 + rlrpBlockC m n w' = 0 :=
    rblock_ext
      (rl2_ext
        (by simp [rlrpBlockA_apply, rlrpBlockB_apply, rlrpBlockC_apply, w'])
        (by simp [rlrpBlockA_apply, rlrpBlockB_apply, rlrpBlockC_apply, w']))
      (by simp [rlrpBlockA_apply, rlrpBlockB_apply, rlrpBlockC_apply, w'])
  have h1 := hmin uv'.1 uv'.2 w'
  simp only [ppsmAugmentedLag_def, zero_div, zero_mul, add_zero, hfeas, hfeas', inner_zero_right,
    sub_zero, rlrpBlockF_def, rlrpBlockG_def, rlrpBlockH_def, hy_eq, hz_eq, w'] at h1
  simp only [rlrpObjective_def, tvIsotropic_def, isotropicNormField_def, LinearMap.id_apply]
  linarith

private lemma rlrpBlock_smul_eq {m n : ℕ} (c : ℝ) (w : RLRPBlockSpace m n) :
    @HSMul.hSMul ℝ (RLRPBlockSpace m n) (RLRPBlockSpace m n)
      (@instHSMul ℝ _
        (inferInstance : InnerProductSpace ℝ (RLRPBlockSpace m n)).toModule.toSMul)
      c w = c • w := by
  refine ext_inner_right ℝ fun y ↦ ?_
  have h1 := @InnerProductSpace.smul_left ℝ (RLRPBlockSpace m n) _ _ _ w y c
  simp only [conj_trivial] at h1
  rw [h1, rlrpBlock_inner_eq, rlrpBlock_inner_eq, gradInner_def, gradInner_def]
  have hs1 : (c • w).ofLp.1.ofLp.1 = c • w.ofLp.1.ofLp.1 := rfl
  have hs2 : (c • w).ofLp.1.ofLp.2 = c • w.ofLp.1.ofLp.2 := rfl
  have hs3 : (c • w).ofLp.2 = c • w.ofLp.2 := rfl
  rw [hs1, hs2, hs3]
  simp only [Matrix.frobenius_inner_smul_left, conj_trivial]
  ring

private lemma rlrpBlock_module_finite (m n : ℕ) :
    @Module.Finite ℝ (RLRPBlockSpace m n) _ _
      (inferInstance : InnerProductSpace ℝ (RLRPBlockSpace m n)).toModule := by
  let S := Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ
  let instM : Module ℝ (RLRPBlockSpace m n) :=
    (inferInstance : InnerProductSpace ℝ (RLRPBlockSpace m n)).toModule
  let f : S →ₗ[ℝ] RLRPBlockSpace m n :=
    @LinearMap.mk ℝ ℝ _ _ (RingHom.id ℝ) S (RLRPBlockSpace m n) _ _ _ instM
      ⟨fun u ↦ WithLp.toLp 2 (WithLp.toLp 2 (u.1, u.2.1), u.2.2), fun _ _ ↦ rfl⟩
      (fun c u ↦ (rlrpBlock_smul_eq c
        (WithLp.toLp 2 (WithLp.toLp 2 (u.1, u.2.1), u.2.2))).symm)
  have hfinM : Module.Finite ℝ (Matrix (Fin m) (Fin n) ℝ) :=
    @Module.Finite.matrix ℝ (Fin m) (Fin n) ℝ _ _ _ _ _ inferInstance inferInstance
  have hfinS : Module.Finite ℝ S := inferInstance
  exact @Module.Finite.of_surjective ℝ S _ _ _ ℝ (RLRPBlockSpace m n) _ _ instM
    (RingHom.id ℝ) hfinS f
    fun w ↦ ⟨(w.ofLp.1.ofLp.1, w.ofLp.1.ofLp.2, w.ofLp.2), rfl⟩

/-- Direct specialization of **Theorem 1** to the RLRP model `\eqref{RLRP}`
with $\Phi = I$ (`\eqref{R-RLRP}`). -/
theorem rlrp_ppsm_convergence_and_rate {m n : ℕ}
    (b₀ : Matrix (Fin m) (Fin n) ℝ) {τ μ c r s β γ : ℝ}
    (hτ : 0 ≤ τ) (hμ : 0 ≤ μ) (hc : 0 < c)
    (hr : 0 < r) (hs : 0 < s) (hβ : 0 < β) (hγ : 0 < γ) (hγ2 : γ < 2) (hrs : 2 < r * s)
    {u : ℕ → Matrix (Fin m) (Fin n) ℝ}
    {ζ ζTilde : ℕ → PPSMState (Matrix (Fin m) (Fin n) ℝ) (RLRPBlockSpace m n) (RLRPBlockSpace m n)}
    (htraj : IsPPSMTrajectory (rlrpBlockF m n) (rlrpBlockG m n μ) (rlrpBlockH b₀ τ c)
      (rlrpBlockA m n) (rlrpBlockB m n) (rlrpBlockC m n) r s β γ u ζ ζTilde)
    {uStar : Matrix (Fin m) (Fin n) ℝ}
    {ζStar : PPSMState (Matrix (Fin m) (Fin n) ℝ) (RLRPBlockSpace m n) (RLRPBlockSpace m n)}
    (hsaddle : IsPPSMSaddlePoint (rlrpBlockF m n) (rlrpBlockG m n μ) (rlrpBlockH b₀ τ c)
      (rlrpBlockA m n) (rlrpBlockB m n) (rlrpBlockC m n)
      uStar ζStar.ofLp.1 ζStar.ofLp.2.1 ζStar.ofLp.2.2) :
    (∃ uInf : Matrix (Fin m) (Fin n) ℝ,
      ∃ ζInf ∈ PPSMDualSolSet (rlrpBlockF m n) (rlrpBlockG m n μ) (rlrpBlockH b₀ τ c)
        (rlrpBlockA m n) (rlrpBlockB m n) (rlrpBlockC m n),
      Tendsto ζ atTop (𝓝 ζInf) ∧ Tendsto (fun k ↦ u (k + 1)) atTop (𝓝 uInf)) ∧
    (∀ N : ℕ,
      ppsmQNormSq (rlrpBlockB m n) (rlrpBlockC m n) r s β (ζ N - ζTilde N) ≤
        (1 / (γ * (2 - γ) * ((N : ℝ) + 1))) *
          ppsmQNormSq (rlrpBlockB m n) (rlrpBlockC m n) r s β (ζ 0 - ζStar)) := by
  have hfinM : @Module.Finite ℝ (Matrix (Fin m) (Fin n) ℝ) _ _
      Matrix.frobeniusInnerProductSpace.toModule := frob_module_finite m n
  have hfinB : @Module.Finite ℝ (RLRPBlockSpace m n) _ _
      (inferInstance : InnerProductSpace ℝ (RLRPBlockSpace m n)).toModule :=
    rlrpBlock_module_finite m n
  have hf' := convexOn_of_smul_eq Matrix.module.toSMul
    Matrix.frobeniusInnerProductSpace.toModule.toSMul (fun a x ↦ (frob_smul_eq a x).symm)
    (convexOn_rlrpBlockF m n)
  have hg' := convexOn_of_smul_eq Matrix.module.toSMul
    Matrix.frobeniusInnerProductSpace.toModule.toSMul (fun a x ↦ (frob_smul_eq a x).symm)
    (convexOn_rlrpBlockG m n hμ)
  have hh' := convexOn_of_smul_eq inferInstance
    (inferInstance : InnerProductSpace ℝ (RLRPBlockSpace m n)).toModule.toSMul
    (fun a w ↦ (rlrpBlock_smul_eq a w).symm) (convexOn_rlrpBlockH b₀ hτ hc)
  exact @theorem_1_ppsm_convergence_and_rate
    (Matrix (Fin m) (Fin n) ℝ) (Matrix (Fin m) (Fin n) ℝ)
    (RLRPBlockSpace m n) (RLRPBlockSpace m n)
    Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusInnerProductSpace
    Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusInnerProductSpace
    inferInstance inferInstance inferInstance inferInstance
    hfinM hfinM hfinB hfinB
    (rlrpBlockF m n) (rlrpBlockG m n μ) (rlrpBlockH b₀ τ c)
    hf' hg' hh' (rlrpBlockA m n) (rlrpBlockB m n) (rlrpBlockC m n)
    (injective_rlrpBlockA m n) (injective_rlrpBlockB m n) (injective_rlrpBlockC m n)
    r s β γ hr hs hβ hγ hγ2 hrs u ζ ζTilde htraj uStar ζStar hsaddle

private lemma rlrpBlock_norm_sq {m n : ℕ} (w : RLRPBlockSpace m n) :
    ‖w‖ ^ 2 = gradNormSq w.ofLp.1.ofLp + ‖w.ofLp.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, rlrpBlock_inner_eq, gradNormSq_def, real_inner_self_eq_norm_sq]

private lemma ppsmState_smul_eq_components {V W L : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (c : ℝ) (ξ : PPSMState V W L) :
    c • ξ = WithLp.toLp 2 (c • ξ.ofLp.1, c • ξ.ofLp.2.1, c • ξ.ofLp.2.2) := rfl

private lemma rlrp_ppsm_w_split {m n : ℕ} (b₀ : Matrix (Fin m) (Fin n) ℝ)
    {τ c r β : ℝ} (hτ : 0 ≤ τ) (hc : 0 < c) (hr : 0 < r) (hβ : 0 < β)
    (a_y : GradField m n) (a_z : Matrix (Fin m) (Fin n) ℝ) (wTilde : RLRPBlockSpace m n) :
    (∀ w' : RLRPBlockSpace m n,
      rlrpBlockH b₀ τ c wTilde +
          (r * β / 2) * ‖-(wTilde + WithLp.toLp 2 (WithLp.toLp 2 a_y, a_z))‖ ^ 2 ≤
        rlrpBlockH b₀ τ c w' +
          (r * β / 2) * ‖-(w' + WithLp.toLp 2 (WithLp.toLp 2 a_y, a_z))‖ ^ 2) ↔
      (∀ i j, (wTilde.ofLp.1.ofLp.1 i j, wTilde.ofLp.1.ofLp.2 i j) =
        vectorSoftThreshold2D (τ / (r * β)) (-a_y.1 i j) (-a_y.2 i j)) ∧
      (∀ i j, wTilde.ofLp.2 i j =
        proxHuberScalar (1 / (r * β)) c (-b₀ i j - a_z i j) + b₀ i j) := by
  have hobj : ∀ w' : RLRPBlockSpace m n,
      rlrpBlockH b₀ τ c w' +
          (r * β / 2) * ‖-(w' + WithLp.toLp 2 (WithLp.toLp 2 a_y, a_z))‖ ^ 2 =
        (τ * isotropicNormField w'.ofLp.1.ofLp +
            (r * β / 2) * gradNormSq (w'.ofLp.1.ofLp + a_y)) +
          (huberMatrix c (w'.ofLp.2 - b₀) +
            (r * β / 2) * ‖w'.ofLp.2 + a_z‖ ^ 2) := fun w' ↦ by
    rw [norm_neg, rlrpBlock_norm_sq, rlrpBlockH_def]
    have hnorm : (w'.ofLp.1.ofLp + a_y) =
        (w' + WithLp.toLp 2 (WithLp.toLp 2 a_y, a_z)).ofLp.1.ofLp := rfl
    have hz : w'.ofLp.2 + a_z = (w' + WithLp.toLp 2 (WithLp.toLp 2 a_y, a_z)).ofLp.2 := rfl
    rw [hnorm, hz, isotropicNormField_def]
    ring
  simp_rw [hobj]
  have hsplit :
      (∀ w' : RLRPBlockSpace m n,
        (τ * isotropicNormField wTilde.ofLp.1.ofLp +
            (r * β / 2) * gradNormSq (wTilde.ofLp.1.ofLp + a_y)) +
          (huberMatrix c (wTilde.ofLp.2 - b₀) +
            (r * β / 2) * ‖wTilde.ofLp.2 + a_z‖ ^ 2) ≤
        (τ * isotropicNormField w'.ofLp.1.ofLp +
            (r * β / 2) * gradNormSq (w'.ofLp.1.ofLp + a_y)) +
          (huberMatrix c (w'.ofLp.2 - b₀) +
            (r * β / 2) * ‖w'.ofLp.2 + a_z‖ ^ 2)) ↔
      (∀ y' : GradField m n,
        τ * isotropicNormField wTilde.ofLp.1.ofLp +
            (r * β / 2) * gradNormSq (wTilde.ofLp.1.ofLp + a_y) ≤
          τ * isotropicNormField y' + (r * β / 2) * gradNormSq (y' + a_y)) ∧
      (∀ z' : Matrix (Fin m) (Fin n) ℝ,
        huberMatrix c (wTilde.ofLp.2 - b₀) + (r * β / 2) * ‖wTilde.ofLp.2 + a_z‖ ^ 2 ≤
          huberMatrix c (z' - b₀) + (r * β / 2) * ‖z' + a_z‖ ^ 2) := by
    constructor
    · intro hmin
      refine ⟨fun y' ↦ ?_, fun z' ↦ ?_⟩
      · have hy := hmin (WithLp.toLp 2 (WithLp.toLp 2 y', wTilde.ofLp.2))
        dsimp only [WithLp.ofLp_toLp] at hy
        linarith
      · have hz := hmin (WithLp.toLp 2 (wTilde.ofLp.1, z'))
        dsimp only [WithLp.ofLp_toLp] at hz
        linarith
    · rintro ⟨hy, hz⟩ w'
      have hy' := hy w'.ofLp.1.ofLp
      have hz' := hz w'.ofLp.2
      linarith
  exact hsplit.trans (and_congr
    (isMin_ySubproblem_isotropic_iff hτ hr hβ a_y wTilde.ofLp.1.ofLp)
    (isMin_zSubproblem_iff_proxHuber hc (mul_pos hr hβ) b₀ a_z wTilde.ofLp.2))

/-- Exact equivalence between the abstract 3-block PPSM trajectory `IsPPSMTrajectory` on the
RLRP ($\Phi = I$) splitting (`\eqref{R-RLRP}`, `\eqref{tb}`) and the explicit closed-form updates of
Algorithm 1 (`\ref{alg_I}`): `\eqref{u_update}`, repaired `\eqref{prel}` (matching
`\eqref{ppsml}`), `\eqref{v_update}`, isotropic `\eqref{y_update}`, `\eqref{z_update}`, and
relaxation `\eqref{relax}`. -/
theorem isPPSMTrajectory_rlrp_iff {m n : ℕ}
    (b₀ : Matrix (Fin m) (Fin n) ℝ) {τ μ c r s β γ : ℝ}
    (hτ : 0 ≤ τ) (hμ : 0 < μ) (hc : 0 < c) (hr : 0 < r) (hs : 0 < s) (hβ : 0 < β)
    (u : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (ζ ζTilde : ℕ →
      PPSMState (Matrix (Fin m) (Fin n) ℝ) (RLRPBlockSpace m n) (RLRPBlockSpace m n)) :
    IsPPSMTrajectory (rlrpBlockF m n) (rlrpBlockG m n μ) (rlrpBlockH b₀ τ c)
        (rlrpBlockA m n) (rlrpBlockB m n) (rlrpBlockC m n) r s β γ u ζ ζTilde ↔
      ∀ k : ℕ,
        let v := (ζ k).ofLp.1
        let y := (ζ k).ofLp.2.1.ofLp.1.ofLp
        let z := (ζ k).ofLp.2.1.ofLp.2
        let lam₁ := (ζ k).ofLp.2.2.ofLp.1.ofLp
        let lam₂ := (ζ k).ofLp.2.2.ofLp.2
        let vTilde := (ζTilde k).ofLp.1
        let yTilde := (ζTilde k).ofLp.2.1.ofLp.1.ofLp
        let zTilde := (ζTilde k).ofLp.2.1.ofLp.2
        let lam₁Tilde := (ζTilde k).ofLp.2.2.ofLp.1.ofLp
        let lam₂Tilde := (ζTilde k).ofLp.2.2.ofLp.2
        let a_y : GradField m n :=
          (-y.1 + (1 / (r * β)) • ((2 : ℝ) • lam₁Tilde.1 - lam₁.1),
           -y.2 + (1 / (r * β)) • ((2 : ℝ) • lam₁Tilde.2 - lam₁.2))
        let a_z : Matrix (Fin m) (Fin n) ℝ :=
          -z + (1 / (r * β)) • ((2 : ℝ) • lam₂Tilde - lam₂)
        gradNormalOp m n (u (k + 1)) =
            gradAdjLin m n (y.1 + (s / β) • lam₁.1, y.2 + (s / β) • lam₁.2) +
              (z - v + (s / β) • lam₂) ∧
          lam₁Tilde =
            (lam₁.1 - (β / s) • ((gradLin m n (u (k + 1))).1 - y.1),
             lam₁.2 - (β / s) • ((gradLin m n (u (k + 1))).2 - y.2)) ∧
          lam₂Tilde = lam₂ - (β / s) • (u (k + 1) + v - z) ∧
          vTilde = Matrix.singularValueThreshold (μ / (r * β))
            (v + (1 / (r * β)) • ((2 : ℝ) • lam₂Tilde - lam₂)) ∧
          (∀ i j, (yTilde.1 i j, yTilde.2 i j) =
            vectorSoftThreshold2D (τ / (r * β)) (-a_y.1 i j) (-a_y.2 i j)) ∧
          (∀ i j, zTilde i j = proxHuberScalar (1 / (r * β)) c (-b₀ i j - a_z i j) + b₀ i j) ∧
          (ζ (k + 1)).ofLp.1 = v - γ • (v - vTilde) ∧
          (ζ (k + 1)).ofLp.2.1.ofLp.1.ofLp =
            (y.1 - γ • (y.1 - yTilde.1), y.2 - γ • (y.2 - yTilde.2)) ∧
          (ζ (k + 1)).ofLp.2.1.ofLp.2 = z - γ • (z - zTilde) ∧
          (ζ (k + 1)).ofLp.2.2.ofLp.1.ofLp =
            (lam₁.1 - γ • (lam₁.1 - lam₁Tilde.1), lam₁.2 - γ • (lam₁.2 - lam₁Tilde.2)) ∧
          (ζ (k + 1)).ofLp.2.2.ofLp.2 = lam₂ - γ • (lam₂ - lam₂Tilde) := by
  rw [isPPSMTrajectory_def]
  refine forall_congr' fun k ↦ ?_
  conv_lhs =>
    rw [rlrpBlock_smul_eq (s / β), rlrpBlock_smul_eq (β / s),
      rlrpBlock_smul_eq (2 : ℝ), rlrpBlock_smul_eq (1 / (r * β)),
      @ppsmState_smul_eq_components (Matrix (Fin m) (Fin n) ℝ)
        (RLRPBlockSpace m n) (RLRPBlockSpace m n)
        Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusInnerProductSpace
        inferInstance inferInstance inferInstance inferInstance,
      frob_smul_eq, rlrpBlock_smul_eq γ, rlrpBlock_smul_eq γ]
  set v := (ζ k).ofLp.1
  set y := (ζ k).ofLp.2.1.ofLp.1.ofLp
  set z := (ζ k).ofLp.2.1.ofLp.2
  set lam₁ := (ζ k).ofLp.2.2.ofLp.1.ofLp
  set lam₂ := (ζ k).ofLp.2.2.ofLp.2
  set vTilde := (ζTilde k).ofLp.1
  set yTilde := (ζTilde k).ofLp.2.1.ofLp.1.ofLp
  set zTilde := (ζTilde k).ofLp.2.1.ofLp.2
  set lam₁Tilde := (ζTilde k).ofLp.2.2.ofLp.1.ofLp
  set lam₂Tilde := (ζTilde k).ofLp.2.2.ofLp.2
  set r₁ : GradField m n := (y.1 + (s / β) • lam₁.1, y.2 + (s / β) • lam₁.2)
  set r₂ : Matrix (Fin m) (Fin n) ℝ := z - v + (s / β) • lam₂
  set a_v : Matrix (Fin m) (Fin n) ℝ :=
    v + (1 / (r * β)) • ((2 : ℝ) • lam₂Tilde - lam₂)
  set a_y : GradField m n :=
    (-y.1 + (1 / (r * β)) • ((2 : ℝ) • lam₁Tilde.1 - lam₁.1),
     -y.2 + (1 / (r * β)) • ((2 : ℝ) • lam₁Tilde.2 - lam₁.2))
  set a_z : Matrix (Fin m) (Fin n) ℝ :=
    -z + (1 / (r * β)) • ((2 : ℝ) • lam₂Tilde - lam₂)
  have hu_iff :
      (∀ u' : Matrix (Fin m) (Fin n) ℝ,
        rlrpBlockF m n (u (k + 1)) + (β / (2 * s)) *
          ‖rlrpBlockA m n (u (k + 1)) + rlrpBlockB m n (ζ k).ofLp.1 +
            rlrpBlockC m n (ζ k).ofLp.2.1 - (s / β) • (ζ k).ofLp.2.2‖ ^ 2 ≤
        rlrpBlockF m n u' + (β / (2 * s)) *
          ‖rlrpBlockA m n u' + rlrpBlockB m n (ζ k).ofLp.1 +
            rlrpBlockC m n (ζ k).ofLp.2.1 - (s / β) • (ζ k).ofLp.2.2‖ ^ 2) ↔
      gradNormalOp m n (u (k + 1)) = gradAdjLin m n r₁ + r₂ := by
    have hnorm : ∀ u' : Matrix (Fin m) (Fin n) ℝ,
        rlrpBlockF m n u' + (β / (2 * s)) *
            ‖rlrpBlockA m n u' + rlrpBlockB m n (ζ k).ofLp.1 +
              rlrpBlockC m n (ζ k).ofLp.2.1 - (s / β) • (ζ k).ofLp.2.2‖ ^ 2 =
          (β / (2 * s)) * (gradNormSq (gradLin m n u' - r₁) + ‖u' - r₂‖ ^ 2) := fun u' ↦ by
      rw [rlrpBlockF_def, zero_add, rlrpBlock_norm_sq]
      have h1 : (rlrpBlockA m n u' + rlrpBlockB m n (ζ k).ofLp.1 +
            rlrpBlockC m n (ζ k).ofLp.2.1 - (s / β) • (ζ k).ofLp.2.2).ofLp.1.ofLp =
          gradLin m n u' - r₁ := by
        refine Prod.ext ?_ ?_ <;>
          · simp only [rlrpBlockA_apply, rlrpBlockB_apply, rlrpBlockC_apply, WithLp.ofLp_sub,
              WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul, WithLp.ofLp_zero,
              Prod.fst_sub, Prod.fst_add, Prod.fst_neg, Prod.smul_fst, Prod.fst_zero,
              Prod.snd_sub, Prod.snd_add, Prod.snd_neg, Prod.smul_snd, Prod.snd_zero, r₁]
            dsimp only [y, lam₁]
            abel
      have h2 : (rlrpBlockA m n u' + rlrpBlockB m n (ζ k).ofLp.1 +
            rlrpBlockC m n (ζ k).ofLp.2.1 - (s / β) • (ζ k).ofLp.2.2).ofLp.2 =
          u' - r₂ := by
        simp only [rlrpBlockA_apply, rlrpBlockB_apply, rlrpBlockC_apply, WithLp.ofLp_sub,
          WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul, Prod.snd_sub, Prod.snd_add,
          Prod.snd_neg, Prod.smul_snd, r₂]
        dsimp only [z, v, lam₂]
        abel
      rw [h1, h2]
    simp_rw [hnorm]
    exact isMin_uSubproblem_iff_gradNormalOp hβ hs r₁ r₂ (u (k + 1))
  have hlam_iff :
      ((ζTilde k).ofLp.2.2 =
        (ζ k).ofLp.2.2 - (β / s) •
          (rlrpBlockA m n (u (k + 1)) + rlrpBlockB m n (ζ k).ofLp.1 +
            rlrpBlockC m n (ζ k).ofLp.2.1)) ↔
      lam₁Tilde =
          (lam₁.1 - (β / s) • ((gradLin m n (u (k + 1))).1 - y.1),
           lam₁.2 - (β / s) • ((gradLin m n (u (k + 1))).2 - y.2)) ∧
        lam₂Tilde = lam₂ - (β / s) • (u (k + 1) + v - z) := by
    constructor
    · intro h
      refine ⟨Prod.ext ?_ ?_, ?_⟩
      · have h11 := congrArg (fun x : RLRPBlockSpace m n ↦ x.ofLp.1.ofLp.1) h
        simpa only [rlrpBlockA_apply, rlrpBlockB_apply, rlrpBlockC_apply, WithLp.ofLp_sub,
          WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul, WithLp.ofLp_zero,
          Prod.fst_sub, Prod.fst_add, Prod.fst_neg, Prod.smul_fst, Prod.fst_zero,
          smul_zero, add_zero, sub_eq_add_neg, neg_neg, smul_add, smul_neg,
          y, lam₁, lam₁Tilde] using h11
      · have h12 := congrArg (fun x : RLRPBlockSpace m n ↦ x.ofLp.1.ofLp.2) h
        simpa only [rlrpBlockA_apply, rlrpBlockB_apply, rlrpBlockC_apply, WithLp.ofLp_sub,
          WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul, WithLp.ofLp_zero,
          Prod.fst_sub, Prod.fst_add, Prod.fst_neg, Prod.smul_fst, Prod.fst_zero,
          Prod.snd_sub, Prod.snd_add, Prod.snd_neg, Prod.smul_snd, Prod.snd_zero,
          smul_zero, add_zero, sub_eq_add_neg, neg_neg, smul_add, smul_neg,
          y, lam₁, lam₁Tilde] using h12
      · have h2 := congrArg (fun x : RLRPBlockSpace m n ↦ x.ofLp.2) h
        simpa only [rlrpBlockA_apply, rlrpBlockB_apply, rlrpBlockC_apply, WithLp.ofLp_sub,
          WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul, Prod.snd_sub, Prod.snd_add,
          Prod.snd_neg, Prod.smul_snd, sub_eq_add_neg, neg_neg, smul_add, smul_neg,
          v, z, lam₂, lam₂Tilde] using h2
    · rintro ⟨h1, h2⟩
      refine rblock_ext (rl2_ext ?_ ?_) ?_
      · have h11 := congrArg Prod.fst h1
        simpa only [rlrpBlockA_apply, rlrpBlockB_apply, rlrpBlockC_apply, WithLp.ofLp_sub,
          WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul, WithLp.ofLp_zero,
          Prod.fst_sub, Prod.fst_add, Prod.fst_neg, Prod.smul_fst, Prod.fst_zero,
          smul_zero, add_zero, sub_eq_add_neg, neg_neg, smul_add, smul_neg,
          y, lam₁, lam₁Tilde] using h11
      · have h12 := congrArg Prod.snd h1
        simpa only [rlrpBlockA_apply, rlrpBlockB_apply, rlrpBlockC_apply, WithLp.ofLp_sub,
          WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul, WithLp.ofLp_zero,
          Prod.fst_sub, Prod.fst_add, Prod.fst_neg, Prod.smul_fst, Prod.fst_zero,
          Prod.snd_sub, Prod.snd_add, Prod.snd_neg, Prod.smul_snd, Prod.snd_zero,
          smul_zero, add_zero, sub_eq_add_neg, neg_neg, smul_add, smul_neg,
          y, lam₁, lam₁Tilde] using h12
      · simpa only [rlrpBlockA_apply, rlrpBlockB_apply, rlrpBlockC_apply, WithLp.ofLp_sub,
          WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_smul, Prod.snd_sub, Prod.snd_add,
          Prod.snd_neg, Prod.smul_snd, sub_eq_add_neg, neg_neg, smul_add, smul_neg,
          v, z, lam₂, lam₂Tilde] using h2
  have hv_iff :
      (∀ v' : Matrix (Fin m) (Fin n) ℝ,
        rlrpBlockG m n μ (ζTilde k).ofLp.1 + (r * β / 2) *
          ‖rlrpBlockB m n (ζTilde k).ofLp.1 - rlrpBlockB m n (ζ k).ofLp.1 -
            (1 / (r * β)) • ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2)‖ ^ 2 ≤
        rlrpBlockG m n μ v' + (r * β / 2) *
          ‖rlrpBlockB m n v' - rlrpBlockB m n (ζ k).ofLp.1 -
            (1 / (r * β)) • ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2)‖ ^ 2) ↔
      vTilde = Matrix.singularValueThreshold (μ / (r * β)) a_v := by
    set g₁ : GradField m n :=
      (1 / (r * β)) • ((2 : ℝ) • lam₁Tilde - lam₁)
    have hnorm : ∀ v' : Matrix (Fin m) (Fin n) ℝ,
        rlrpBlockG m n μ v' + (r * β / 2) *
            ‖rlrpBlockB m n v' - rlrpBlockB m n (ζ k).ofLp.1 -
              (1 / (r * β)) • ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2)‖ ^ 2 =
          (μ * Matrix.nuclearNorm v' + (r * β / 2) * ‖v' - a_v‖ ^ 2) +
            (r * β / 2) * gradNormSq (-g₁) := fun v' ↦ by
      rw [rlrpBlock_norm_sq, rlrpBlockG_def]
      have h1 : (rlrpBlockB m n v' - rlrpBlockB m n (ζ k).ofLp.1 -
            (1 / (r * β)) • ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2)).ofLp.1.ofLp =
          -g₁ := by
        refine Prod.ext ?_ ?_ <;>
          · simp only [rlrpBlockB_apply, WithLp.ofLp_sub, WithLp.ofLp_smul,
              Prod.fst_sub, Prod.smul_fst, sub_self, zero_sub,
              Prod.fst_neg, Prod.snd_neg, Prod.snd_sub, Prod.smul_snd, g₁, lam₁, lam₁Tilde]
            rfl
      have h2 : (rlrpBlockB m n v' - rlrpBlockB m n (ζ k).ofLp.1 -
            (1 / (r * β)) • ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2)).ofLp.2 =
          v' - a_v := by
        simp only [rlrpBlockB_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.snd_sub,
          Prod.smul_snd, a_v, v, lam₂, lam₂Tilde]
        abel
      rw [h1, h2]
      ring
    simp_rw [hnorm]
    have hconst :
        (∀ v' : Matrix (Fin m) (Fin n) ℝ,
          (μ * Matrix.nuclearNorm vTilde + (r * β / 2) * ‖vTilde - a_v‖ ^ 2) +
              (r * β / 2) * gradNormSq (-g₁) ≤
            (μ * Matrix.nuclearNorm v' + (r * β / 2) * ‖v' - a_v‖ ^ 2) +
              (r * β / 2) * gradNormSq (-g₁)) ↔
        (∀ v' : Matrix (Fin m) (Fin n) ℝ,
          μ * Matrix.nuclearNorm vTilde + (r * β / 2) * ‖vTilde - a_v‖ ^ 2 ≤
            μ * Matrix.nuclearNorm v' + (r * β / 2) * ‖v' - a_v‖ ^ 2) :=
      ⟨fun h v' ↦ by linarith [h v'], fun h v' ↦ by linarith [h v']⟩
    exact hconst.trans (isMin_vSubproblem_iff_svt hμ (mul_pos hr hβ) a_v vTilde)
  have hw_iff :
      (∀ w' : RLRPBlockSpace m n,
        rlrpBlockH b₀ τ c (ζTilde k).ofLp.2.1 + (r * β / 2) *
          ‖rlrpBlockC m n (ζTilde k).ofLp.2.1 - rlrpBlockC m n (ζ k).ofLp.2.1 -
            (1 / (r * β)) • ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2)‖ ^ 2 ≤
        rlrpBlockH b₀ τ c w' + (r * β / 2) *
          ‖rlrpBlockC m n w' - rlrpBlockC m n (ζ k).ofLp.2.1 -
            (1 / (r * β)) • ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2)‖ ^ 2) ↔
      (∀ i j, (yTilde.1 i j, yTilde.2 i j) =
        vectorSoftThreshold2D (τ / (r * β)) (-a_y.1 i j) (-a_y.2 i j)) ∧
      (∀ i j, zTilde i j = proxHuberScalar (1 / (r * β)) c (-b₀ i j - a_z i j) + b₀ i j) := by
    have hrewrite : ∀ w' : RLRPBlockSpace m n,
        rlrpBlockC m n w' - rlrpBlockC m n (ζ k).ofLp.2.1 -
          (1 / (r * β)) • ((2 : ℝ) • (ζTilde k).ofLp.2.2 - (ζ k).ofLp.2.2) =
        -(w' + WithLp.toLp 2 (WithLp.toLp 2 a_y, a_z)) := fun w' ↦ by
      rw [rlrpBlockC_apply, rlrpBlockC_apply]
      refine rblock_ext (rl2_ext ?_ ?_) ?_
      · simp only [WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_add, WithLp.ofLp_smul,
          Prod.fst_sub, Prod.fst_neg, Prod.fst_add, Prod.smul_fst, a_y, y, lam₁, lam₁Tilde]
        abel
      · simp only [WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_add, WithLp.ofLp_smul,
          Prod.fst_sub, Prod.fst_neg, Prod.fst_add, Prod.smul_fst,
          Prod.snd_sub, Prod.snd_neg, Prod.snd_add, Prod.smul_snd, a_y, y, lam₁, lam₁Tilde]
        abel
      · simp only [WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_add, WithLp.ofLp_smul,
          Prod.snd_sub, Prod.snd_neg, Prod.snd_add, Prod.smul_snd, a_z, z, lam₂, lam₂Tilde]
        abel
    simp_rw [hrewrite]
    exact rlrp_ppsm_w_split b₀ hτ hc hr hβ a_y a_z (ζTilde k).ofLp.2.1
  have hrel_iff :
      (ζ (k + 1) = ζ k -
        WithLp.toLp 2 (γ • (ζ k - ζTilde k).ofLp.1,
          γ • (ζ k - ζTilde k).ofLp.2.1,
          γ • (ζ k - ζTilde k).ofLp.2.2)) ↔
      (ζ (k + 1)).ofLp.1 = v - γ • (v - vTilde) ∧
        (ζ (k + 1)).ofLp.2.1.ofLp.1.ofLp =
          (y.1 - γ • (y.1 - yTilde.1), y.2 - γ • (y.2 - yTilde.2)) ∧
        (ζ (k + 1)).ofLp.2.1.ofLp.2 = z - γ • (z - zTilde) ∧
        (ζ (k + 1)).ofLp.2.2.ofLp.1.ofLp =
          (lam₁.1 - γ • (lam₁.1 - lam₁Tilde.1), lam₁.2 - γ • (lam₁.2 - lam₁Tilde.2)) ∧
        (ζ (k + 1)).ofLp.2.2.ofLp.2 = lam₂ - γ • (lam₂ - lam₂Tilde) := by
    constructor
    · intro h
      refine ⟨?_, Prod.ext ?_ ?_, ?_, Prod.ext ?_ ?_, ?_⟩
      · exact congrArg (fun ξ : PPSMState (Matrix (Fin m) (Fin n) ℝ)
            (RLRPBlockSpace m n) (RLRPBlockSpace m n) ↦ ξ.ofLp.1) h
      · exact congrArg (fun ξ : PPSMState (Matrix (Fin m) (Fin n) ℝ)
            (RLRPBlockSpace m n) (RLRPBlockSpace m n) ↦ ξ.ofLp.2.1.ofLp.1.ofLp.1) h
      · exact congrArg (fun ξ : PPSMState (Matrix (Fin m) (Fin n) ℝ)
            (RLRPBlockSpace m n) (RLRPBlockSpace m n) ↦ ξ.ofLp.2.1.ofLp.1.ofLp.2) h
      · exact congrArg (fun ξ : PPSMState (Matrix (Fin m) (Fin n) ℝ)
            (RLRPBlockSpace m n) (RLRPBlockSpace m n) ↦ ξ.ofLp.2.1.ofLp.2) h
      · exact congrArg (fun ξ : PPSMState (Matrix (Fin m) (Fin n) ℝ)
            (RLRPBlockSpace m n) (RLRPBlockSpace m n) ↦ ξ.ofLp.2.2.ofLp.1.ofLp.1) h
      · exact congrArg (fun ξ : PPSMState (Matrix (Fin m) (Fin n) ℝ)
            (RLRPBlockSpace m n) (RLRPBlockSpace m n) ↦ ξ.ofLp.2.2.ofLp.1.ofLp.2) h
      · exact congrArg (fun ξ : PPSMState (Matrix (Fin m) (Fin n) ℝ)
            (RLRPBlockSpace m n) (RLRPBlockSpace m n) ↦ ξ.ofLp.2.2.ofLp.2) h
    · rintro ⟨hv, hy, hz, hl1, hl2⟩
      refine WithLp.ofLp_injective 2 (Prod.ext hv (Prod.ext (rblock_ext (rl2_ext ?_ ?_) hz)
        (rblock_ext (rl2_ext ?_ ?_) hl2)))
      · exact congrArg Prod.fst hy
      · exact congrArg Prod.snd hy
      · exact congrArg Prod.fst hl1
      · exact congrArg Prod.snd hl1
  constructor
  · rintro ⟨hu, hlam, hv, hw, hrel⟩
    have ⟨hl1, hl2⟩ := hlam_iff.mp hlam
    have ⟨hy, hz⟩ := hw_iff.mp hw
    have ⟨rv, ry, rz, r1, r2⟩ := hrel_iff.mp hrel
    exact ⟨hu_iff.mp hu, hl1, hl2, hv_iff.mp hv, hy, hz, rv, ry, rz, r1, r2⟩
  · rintro ⟨hu, hl1, hl2, hv, hy, hz, rv, ry, rz, r1, r2⟩
    exact ⟨hu_iff.mpr hu, hlam_iff.mpr ⟨hl1, hl2⟩, hv_iff.mpr hv,
      hw_iff.mpr ⟨hy, hz⟩, hrel_iff.mpr ⟨rv, ry, rz, r1, r2⟩⟩

end RLRPTheorem1

/-! ### 3. Joint $2 \times 2$ Witness for Theorem 1 and `\eqref{prel}` Errata Witness -/

private lemma ppsm_relax_zero {V W L : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (ζ : PPSMState V W L) (c : ℝ) : ζ = ζ - c • (ζ - ζ) := by
  simp only [sub_self, smul_zero, sub_zero]

section Witnesses

/-- Non-vacuous joint-hypothesis witness for `rlrp_ppsm_convergence_and_rate` and
`isMinOn_rlrpObjective_id_of_ppsmSaddlePoint` on a $2 \times 2$ nonzero observed image $b_0$
with $r = s = 2$ ($rs = 4 > 2$), $\tau = c = \beta = \gamma = 1$, $\mu = 2$, and nonzero dual
multiplier $\lambda^*$. -/
theorem rlrp_ppsm_twoByTwo_joint_witness :
    let b₀ : Matrix (Fin 2) (Fin 2) ℝ :=
      fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0
    let lam₁ : GradField 2 2 :=
      (fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0,
       fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0)
    let lamStar : RLRPBlockSpace 2 2 := WithLp.toLp 2 (WithLp.toLp 2 lam₁, b₀)
    let ζStar : PPSMState (Matrix (Fin 2) (Fin 2) ℝ) (RLRPBlockSpace 2 2) (RLRPBlockSpace 2 2) :=
      WithLp.toLp 2 (0, 0, lamStar)
    b₀ ≠ 0 ∧ lamStar ≠ 0 ∧
      IsPPSMSaddlePoint (rlrpBlockF 2 2) (rlrpBlockG 2 2 2) (rlrpBlockH b₀ 1 1)
        (rlrpBlockA 2 2) (rlrpBlockB 2 2) (rlrpBlockC 2 2)
        0 ζStar.ofLp.1 ζStar.ofLp.2.1 ζStar.ofLp.2.2 ∧
      IsPPSMTrajectory (rlrpBlockF 2 2) (rlrpBlockG 2 2 2) (rlrpBlockH b₀ 1 1)
        (rlrpBlockA 2 2) (rlrpBlockB 2 2) (rlrpBlockC 2 2)
        2 2 1 1 (fun _ ↦ 0) (fun _ ↦ ζStar) (fun _ ↦ ζStar) ∧
      IsMinOn (rlrpObjective LinearMap.id b₀ 1 2 1) Set.univ ((0, 0)) := by
  intro b₀ lam₁ lamStar ζStar
  have hb0_ne : b₀ ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [b₀] at h00
  have hlam_ne : lamStar ≠ 0 := by
    intro h
    have h2 : lamStar.ofLp.2 = 0 := congrArg (fun x : RLRPBlockSpace 2 2 ↦ x.ofLp.2) h
    exact hb0_ne h2
  have hadj_u : ∀ u' : Matrix (Fin 2) (Fin 2) ℝ,
      ⟪lamStar, rlrpBlockA 2 2 u'⟫_ℝ = 0 := by
    intro u'
    rw [rlrpBlock_inner_eq, rlrpBlockA_apply]
    dsimp only [lamStar]
    rw [gradInner_symm, inner_gradLin_eq_inner_gradAdjLin,
      real_inner_comm (gradAdjLin 2 2 lam₁) u', ← inner_add_left]
    have hsum0 : gradAdjLin 2 2 lam₁ + b₀ = 0 := by
      ext i j
      change (gradXAdj lam₁.1 i j + gradYAdj lam₁.2 i j) + b₀ i j = 0
      rw [gradXAdj_def, gradYAdj_def]
      fin_cases i <;> fin_cases j <;> simp [lam₁, b₀]
    rw [hsum0, inner_zero_left]
  have hv_le : ∀ v' : Matrix (Fin 2) (Fin 2) ℝ,
      ⟪b₀, v'⟫_ℝ ≤ 2 * Matrix.nuclearNorm v' := by
    intro v'
    have hcs := real_inner_le_norm b₀ v'
    have hnorm_b0 : ‖b₀‖ ≤ 2 := by
      have hsq : ‖b₀‖ ^ 2 = 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_def]
        simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, b₀]
        norm_num
      nlinarith [norm_nonneg b₀]
    have hnuc : ‖v'‖ ≤ Matrix.nuclearNorm v' := Matrix.frobenius_norm_le_nuclearNorm v'
    calc ⟪b₀, v'⟫_ℝ ≤ ‖b₀‖ * ‖v'‖ := hcs
      _ ≤ 2 * Matrix.nuclearNorm v' :=
        mul_le_mul hnorm_b0 hnuc (norm_nonneg _) (by positivity)
  have hh_le : ∀ w' : RLRPBlockSpace 2 2,
      rlrpBlockH b₀ 1 1 0 ≤
        rlrpBlockH b₀ 1 1 w' + ⟪lamStar, w'⟫_ℝ := by
    intro w'
    have hgrad_neg_le : -gradInner lam₁ w'.ofLp.1.ofLp ≤
        ∑ i : Fin 2, ∑ j : Fin 2,
          Real.sqrt (w'.ofLp.1.ofLp.1 i j ^ 2 + w'.ofLp.1.ofLp.2 i j ^ 2) := by
      rw [gradInner_def, Matrix.frobenius_inner_def, Matrix.frobenius_inner_def,
        ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      set a₁ := w'.ofLp.1.ofLp.1 i j
      set a₂ := w'.ofLp.1.ofLp.2 i j
      set b₁ := lam₁.1 i j
      set b₂ := lam₁.2 i j
      have hb_sq : b₁ ^ 2 + b₂ ^ 2 ≤ 1 := by
        fin_cases i <;> fin_cases j <;> simp [b₁, b₂, lam₁]
      have hcs : (-(b₁ * a₁ + b₂ * a₂)) ^ 2 ≤ (b₁ ^ 2 + b₂ ^ 2) * (a₁ ^ 2 + a₂ ^ 2) := by
        nlinarith [sq_nonneg (b₁ * a₂ - b₂ * a₁)]
      have hsq : (-(b₁ * a₁ + b₂ * a₂)) ^ 2 ≤ Real.sqrt (a₁ ^ 2 + a₂ ^ 2) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg a₁, sq_nonneg a₂]
      nlinarith [Real.sqrt_nonneg (a₁ ^ 2 + a₂ ^ 2)]
    have hhub_pt : ∀ t y : ℝ, |y| ≤ 1 →
        huberFn 1 (-y) ≤ huberFn 1 (t - y) + y * t := by
      intro t y hy
      have hneg_y : |-y| ≤ 1 := by simpa [abs_neg] using hy
      rw [huberFn_of_abs_le one_ne_zero hneg_y, neg_sq]
      by_cases ht : |t - y| ≤ 1
      · rw [huberFn_of_abs_le one_ne_zero ht]
        nlinarith [sq_nonneg t]
      · have hgt : 1 < |t - y| := lt_of_not_ge ht
        rw [huberFn_of_lt_abs hgt]
        have hcs : -(y * (t - y)) ≤ |y| * |t - y| := by
          have := neg_abs_le (y * (t - y))
          rw [abs_mul] at this
          linarith
        have hprod : 0 ≤ (1 - |y|) * (|t - y| - 1) :=
          mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hgt.le)
        have hlin : (1 - |y|) * (|t - y| - 1) = |t - y| - 1 - |y| * |t - y| + |y| := by ring
        have hsq_y : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
        nlinarith [sq_nonneg (1 - |y|)]
    have hhub_le : huberMatrix 1 (-b₀) ≤
        huberMatrix 1 (w'.ofLp.2 - b₀) + ⟪b₀, w'.ofLp.2⟫_ℝ := by
      rw [huberMatrix_def, huberMatrix_def, Matrix.frobenius_inner_def, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [Matrix.neg_apply, Matrix.sub_apply, RCLike.inner_apply, conj_trivial]
      have hy : |b₀ i j| ≤ 1 := by
        fin_cases i <;> fin_cases j <;> simp [b₀]
      simpa [mul_comm] using hhub_pt (w'.ofLp.2 i j) (b₀ i j) hy
    have hinn_w : ⟪lamStar, w'⟫_ℝ = gradInner lam₁ w'.ofLp.1.ofLp + ⟪b₀, w'.ofLp.2⟫_ℝ := by
      rw [rlrpBlock_inner_eq]
    have hH0 : rlrpBlockH b₀ 1 1 0 = huberMatrix 1 (-b₀) := by
      have h011 : (0 : RLRPBlockSpace 2 2).ofLp.1.ofLp.1 = 0 := rfl
      have h012 : (0 : RLRPBlockSpace 2 2).ofLp.1.ofLp.2 = 0 := rfl
      have h02 : (0 : RLRPBlockSpace 2 2).ofLp.2 = 0 := rfl
      rw [rlrpBlockH_def, h011, h012, h02]
      simp [zero_sub]
    rw [hH0, rlrpBlockH_def, one_mul, hinn_w]
    linarith [hgrad_neg_le, hhub_le]
  have hsad : IsPPSMSaddlePoint (rlrpBlockF 2 2) (rlrpBlockG 2 2 2) (rlrpBlockH b₀ 1 1)
      (rlrpBlockA 2 2) (rlrpBlockB 2 2) (rlrpBlockC 2 2)
      0 ζStar.ofLp.1 ζStar.ofLp.2.1 ζStar.ofLp.2.2 := by
    rw [isPPSMSaddlePoint_def]
    refine ⟨fun lam' ↦ ?_, fun u' v' w' ↦ ?_⟩
    · simp [ppsmAugmentedLag_def, ζStar]
    · have h0_feas : rlrpBlockA 2 2 0 + rlrpBlockB 2 2 0 + rlrpBlockC 2 2 0 = 0 := by
        simp only [map_zero, add_zero]
      have hsplit : ⟪lamStar, rlrpBlockA 2 2 u' + rlrpBlockB 2 2 v' + rlrpBlockC 2 2 w'⟫_ℝ =
          ⟪lamStar, rlrpBlockA 2 2 u'⟫_ℝ + ⟪b₀, v'⟫_ℝ - ⟪lamStar, w'⟫_ℝ := by
        rw [inner_add_right, inner_add_right, rlrpBlockC_apply, inner_neg_right]
        have hB : ⟪lamStar, rlrpBlockB 2 2 v'⟫_ℝ = ⟪b₀, v'⟫_ℝ := by
          rw [rlrpBlock_inner_eq, rlrpBlockB_apply]
          dsimp only [lamStar]
          rw [gradInner_def]
          simp
        rw [hB]
        ring
      have hg0 : rlrpBlockG 2 2 2 0 = 0 := by simp [rlrpBlockG_def]
      simp only [ppsmAugmentedLag_def, zero_div, zero_mul, add_zero, h0_feas, inner_zero_right,
        sub_zero, rlrpBlockF_def, hg0, ζStar]
      rw [hsplit, hadj_u u']
      have hv := hv_le v'
      have hh := hh_le w'
      rw [rlrpBlockG_def]
      linarith
  have htraj : IsPPSMTrajectory (rlrpBlockF 2 2) (rlrpBlockG 2 2 2) (rlrpBlockH b₀ 1 1)
      (rlrpBlockA 2 2) (rlrpBlockB 2 2) (rlrpBlockC 2 2)
      2 2 1 1 (fun _ ↦ 0) (fun _ ↦ ζStar) (fun _ ↦ ζStar) := by
    rw [isPPSMTrajectory_def]
    intro k
    refine ⟨fun u' ↦ ?_, ?_, fun v' ↦ ?_, fun w' ↦ ?_, ?_⟩
    · have horth : ∀ x : Matrix (Fin 2) (Fin 2) ℝ,
          ‖rlrpBlockA 2 2 x - (2 / 1 : ℝ) • lamStar‖ ^ 2 =
            ‖rlrpBlockA 2 2 x‖ ^ 2 + ‖(2 / 1 : ℝ) • lamStar‖ ^ 2 := fun x ↦ by
        rw [norm_sub_sq_real, ← rlrpBlock_smul_eq, real_inner_smul_right, real_inner_comm,
          hadj_u x]
        ring
      dsimp only [ζStar]
      rw [rlrpBlockF_def, rlrpBlockF_def, zero_add]
      simp only [map_zero, add_zero, zero_add, rlrpBlock_smul_eq, zero_sub, norm_neg]
      rw [horth u']
      nlinarith [sq_nonneg ‖rlrpBlockA 2 2 u'‖]
    · dsimp only [ζStar]
      simp only [map_zero, add_zero, rlrpBlock_smul_eq, smul_zero, sub_zero]
    · have hBv : ∀ x : Matrix (Fin 2) (Fin 2) ℝ,
          ⟪rlrpBlockB 2 2 x, lamStar⟫_ℝ = ⟪b₀, x⟫_ℝ := fun x ↦ by
        rw [real_inner_comm, rlrpBlock_inner_eq, rlrpBlockB_apply]
        dsimp only [lamStar]
        rw [gradInner_def]
        simp
      have hnorm : ∀ x : Matrix (Fin 2) (Fin 2) ℝ,
          ((2 * 1 : ℝ) / 2) * ‖rlrpBlockB 2 2 x - (1 / (2 * 1 : ℝ)) •
            ((2 : ℝ) • lamStar - lamStar)‖ ^ 2 =
            ‖rlrpBlockB 2 2 x‖ ^ 2 - ⟪b₀, x⟫_ℝ +
              ‖(1 / (2 * 1 : ℝ)) • lamStar‖ ^ 2 := fun x ↦ by
        have hl : (2 : ℝ) • lamStar - lamStar = lamStar := by module
        rw [hl, norm_sub_sq_real, ← rlrpBlock_smul_eq, real_inner_smul_right, hBv x]
        norm_num
        ring
      have hnorm0 : ((2 * 1 : ℝ) / 2) * ‖(0 : RLRPBlockSpace 2 2) - (1 / (2 * 1 : ℝ)) •
          ((2 : ℝ) • lamStar - lamStar)‖ ^ 2 = ‖(1 / (2 * 1 : ℝ)) • lamStar‖ ^ 2 := by
        have hl : (2 : ℝ) • lamStar - lamStar = lamStar := by module
        rw [hl, ← rlrpBlock_smul_eq, zero_sub, norm_neg]
        norm_num
      have hg0 : rlrpBlockG 2 2 2 0 = 0 := by simp [rlrpBlockG_def]
      dsimp only [ζStar]
      simp only [rlrpBlock_smul_eq, map_zero, sub_zero]
      rw [hnorm v', hnorm0, hg0, zero_add, rlrpBlockG_def]
      nlinarith [hv_le v', sq_nonneg ‖rlrpBlockB 2 2 v'‖]
    · have hnorm : ∀ x : RLRPBlockSpace 2 2,
          ((2 * 1 : ℝ) / 2) * ‖rlrpBlockC 2 2 x - (1 / (2 * 1 : ℝ)) •
            ((2 : ℝ) • lamStar - lamStar)‖ ^ 2 =
            ‖x‖ ^ 2 + ⟪lamStar, x⟫_ℝ + ‖(1 / (2 * 1 : ℝ)) • lamStar‖ ^ 2 := fun x ↦ by
        have hl : (2 : ℝ) • lamStar - lamStar = lamStar := by module
        rw [hl, rlrpBlockC_apply, norm_sub_sq_real, norm_neg, inner_neg_left,
          ← rlrpBlock_smul_eq, real_inner_smul_right, real_inner_comm x lamStar]
        norm_num
        ring
      have hnorm0 : ((2 * 1 : ℝ) / 2) * ‖(0 : RLRPBlockSpace 2 2) - (1 / (2 * 1 : ℝ)) •
          ((2 : ℝ) • lamStar - lamStar)‖ ^ 2 = ‖(1 / (2 * 1 : ℝ)) • lamStar‖ ^ 2 := by
        have hl : (2 : ℝ) • lamStar - lamStar = lamStar := by module
        rw [hl, ← rlrpBlock_smul_eq, zero_sub, norm_neg]
        norm_num
      dsimp only [ζStar]
      simp only [rlrpBlock_smul_eq, map_zero, sub_zero]
      rw [hnorm w', hnorm0]
      nlinarith [hh_le w', sq_nonneg ‖w'‖]
    · exact @ppsm_relax_zero (Matrix (Fin 2) (Fin 2) ℝ) (RLRPBlockSpace 2 2) (RLRPBlockSpace 2 2)
        Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusInnerProductSpace
        inferInstance inferInstance inferInstance inferInstance ζStar 1
  have hmin := (isMinOn_rlrpObjective_id_of_ppsmSaddlePoint b₀ hsad).2.2
  exact ⟨hb0_ne, hlam_ne, hsad, htraj, hmin⟩

/-- The printed second component of `\eqref{prel}` (line 329 of `RLRP_0329.tex`):
$\lambda_1^k - \frac{\beta}{s}(u^{k+1} + v^{k+1} - z^k)$. -/
def printedPreLambda2 {m n : ℕ} (β s : ℝ)
    (lam₁ u_next v_next z : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  lam₁ - (β / s) • (u_next + v_next - z)

/-- Counterexample showing that the printed formula `\eqref{prel}` (line 329 of `RLRP_0329.tex`)
does not match the second component of the block expansion of `\eqref{ppsml}` (line 319),
which is $\lambda_2^k - \frac{\beta}{s}(u^{k+1} + v^k - z^k)$. -/
theorem printed_prel_neq_ppsml_witness :
    let lam₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let lam₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let u_next : Matrix (Fin 1) (Fin 1) ℝ := 0
    let v_curr : Matrix (Fin 1) (Fin 1) ℝ := 0
    let v_next : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (2 : ℝ)
    let y_curr : GradField 1 1 := (0, 0)
    let z_curr : Matrix (Fin 1) (Fin 1) ℝ := 0
    let w_curr : RLRPBlockSpace 1 1 := WithLp.toLp 2 (WithLp.toLp 2 y_curr, z_curr)
    let lam_curr : RLRPBlockSpace 1 1 := WithLp.toLp 2 (WithLp.toLp 2 (lam₁, lam₂), lam₂)
    let true_lam_tilde : RLRPBlockSpace 1 1 :=
      lam_curr - ((1 : ℝ) / 3) •
        (rlrpBlockA 1 1 u_next + rlrpBlockB 1 1 v_curr + rlrpBlockC 1 1 w_curr)
    printedPreLambda2 (1 : ℝ) 3 lam₁ u_next v_next z_curr ≠ true_lam_tilde.ofLp.2 := by
  intro lam₁ lam₂ u_next v_curr v_next y_curr z_curr w_curr lam_curr true_lam_tilde h
  have h00 := congrFun (congrFun h 0) 0
  have htrue : true_lam_tilde.ofLp.2 =
      lam₂ - ((1 : ℝ) / 3) • (u_next + v_curr + -z_curr) := by
    simp only [true_lam_tilde, rlrpBlockA_apply, rlrpBlockB_apply, rlrpBlockC_apply,
      lam_curr, w_curr, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_neg,
      Prod.snd_sub, Prod.smul_snd, Prod.snd_add, Prod.snd_neg]
  rw [htrue] at h00
  simp only [printedPreLambda2, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.neg_apply, smul_eq_mul, lam₁, lam₂, u_next, v_curr, v_next, z_curr,
    Matrix.one_apply_eq, Matrix.zero_apply, Matrix.of_apply] at h00
  norm_num at h00

end Witnesses

end

end Papers.arxiv_2603_27579
