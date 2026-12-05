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

public import Papers.arxiv_2604_14244.MainTheorem

/-!
# Source Display-Formula Counterexamples and Repaired Identities

This module records compiling Lean 4 counterexamples on genuine Theorem 1 functions for the two
display-formula discrepancies in `arXiv:2604.14244v1` (`Smooth_solu._func._equa.-latex-FT.tex`,
Section 3, `\eqref{psik}` lines 369–374 and `\eqref{H_k}` lines 378–392), paired with the
repaired identities used in the formalization.

## Main declarations

- `counterexample_psik_k_eq_one`: explicit counterexample at $k = 1$, $x = 0$ on
  $h(x) = 2x$, $f(x) = 3x$, $g(x) = 0$, $\phi(x) = \sin x$ showing that the unguarded $k = 1$
  display formula `\eqref{psik}` evaluates to $\frac{1}{3}$ whereas $(\Lambda(\phi))'(0) =
  \frac{1}{6}$.
- `repaired_psik_k_eq_one`: the repaired $k = 1$ identity
  $(\Lambda(\phi))'(x) = \Psi_1(\phi, \phi')(x)$.
- `counterexample_Hk_weight_k_sub_one`: explicit counterexample at $k = 2$, $x = 0$ on
  $h(x) = 2x + \frac{1}{10}\sin x$, $f(x) = 3x$, $g(x) = 0$, $\phi(x) = \sin x$ showing that the
  displayed weight-$(k-1)$ sums in `\eqref{H_k}` evaluate to $\frac{20}{63}$ whereas
  $(\Lambda(\phi))''(0) = 0$.
- `repaired_psik_succ`: the repaired $k + 1 \ge 2$ identity
  $(\Lambda(\phi))^{(k+1)}(x) = \Psi_{k+1}(\phi, \phi', \dots, \phi^{(k+1)})(x)$.
-/

@[expose] public section

noncomputable section

open scoped BoundedContinuousFunction ContDiff NNReal

namespace Papers.arxiv_2604_14244

private lemma deriv_mul_const_id (c x : ℝ) : deriv (fun y : ℝ ↦ c * y) x = c := by
  have hd : HasDerivAt (fun y : ℝ ↦ c * y) (c * 1) x := (hasDerivAt_id x).const_mul c
  simp

private lemma deriv_div_const_id (c x : ℝ) : deriv (fun y : ℝ ↦ y / c) x = c⁻¹ := by
  have hd : HasDerivAt (fun y : ℝ ↦ y / c) (1 / c) x := (hasDerivAt_id x).div_const c
  simp [one_div]

/-- **Counterexample 1** (`arXiv:2604.14244v1`, Section 3, `\eqref{psik}`, lines 369–374):
on $h(x) = 2x$, $f(x) = 3x$, $g(x) = 0$, and $\phi(x) = \sin x$ (with $\phi_1 = \phi' = \cos$),
the displayed formula for $\Psi_k$ at $k = 1$ duplicates the principal term and evaluates at
$x = 0$ to $\frac{1}{3}$, whereas the true derivative $(\Lambda(\phi))'(0) = \frac{1}{6}$. -/
theorem counterexample_psik_k_eq_one :
    let h_inv : ℝ → ℝ := fun y ↦ y / 2
    let f_inv : ℝ → ℝ := fun x ↦ x / 3
    let g : ℝ → ℝ := fun _ ↦ 0
    let φ : ℝ → ℝ := Real.sin
    let φ₁ : ℝ → ℝ := Real.cos
    let displayedPsi1 : ℝ → ℝ := fun x ↦
      deriv h_inv (φ (φ (f_inv x)) - g (f_inv x)) *
        (φ₁ (φ (f_inv x)) * (φ₁ (f_inv x)) ^ 1 + φ₁ (φ (f_inv x)) * φ₁ (f_inv x)) *
        (deriv f_inv x) ^ 1
    let lambdaFn : ℝ → ℝ := fun x ↦ h_inv (φ (φ (f_inv x)) - g (f_inv x))
    displayedPsi1 0 = 1 / 3 ∧
      deriv lambdaFn 0 = 1 / 6 ∧
      displayedPsi1 0 ≠ deriv lambdaFn 0 := by
  dsimp only
  have hh0 : deriv (fun y : ℝ ↦ y / 2) (Real.sin (Real.sin (0 / 3)) - 0) = (2 : ℝ)⁻¹ :=
    deriv_div_const_id 2 _
  have hf0 : deriv (fun x : ℝ ↦ x / 3) 0 = (3 : ℝ)⁻¹ :=
    deriv_div_const_id 3 0
  have hdisp :
      deriv (fun y : ℝ ↦ y / 2) (Real.sin (Real.sin (0 / 3)) - 0) *
        (Real.cos (Real.sin (0 / 3)) * (Real.cos (0 / 3)) ^ 1 +
          Real.cos (Real.sin (0 / 3)) * Real.cos (0 / 3)) *
        (deriv (fun x : ℝ ↦ x / 3) 0) ^ 1 = 1 / 3 := by
    rw [hh0, hf0]
    norm_num
  have hlam :
      deriv (fun x : ℝ ↦ (Real.sin (Real.sin (x / 3)) - 0) / 2) 0 = 1 / 6 := by
    have hd1 : HasDerivAt (fun x : ℝ ↦ x / 3) (1 / 3) 0 := (hasDerivAt_id (0 : ℝ)).div_const 3
    have hd2 := (Real.hasDerivAt_sin (0 / 3)).comp (0 : ℝ) hd1
    have hd3 := (Real.hasDerivAt_sin (Real.sin (0 / 3))).comp (0 : ℝ) hd2
    have hd4 := (hd3.sub_const (0 : ℝ)).div_const 2
    have h4 : deriv (fun x : ℝ ↦ (Real.sin (Real.sin (x / 3)) - 0) / 2) 0 =
        Real.cos (Real.sin (0 / 3)) * (Real.cos (0 / 3) * (1 / 3)) / 2 := hd4.deriv
    rw [h4]
    norm_num
  exact ⟨hdisp, hlam, by rw [hdisp, hlam]; norm_num⟩

/-- **Repaired identity for `\eqref{psik}` at $k = 1$**: for every $C^1$ function $\phi \in
C_b^{0,1}(\mathbb{R}; L)$, $(\Lambda(\phi))'(x) = \Psi_1(\phi, \phi')(x)$ everywhere on
$\mathbb{R}$ without duplicating the principal term. -/
theorem repaired_psik_k_eq_one {n : ℕ} (hn : 1 ≤ n)
    (eh ef : ContDiffDiffeomorph ℝ n ℝ ℝ)
    (g : ℝ →ᵇ ℝ) (hg_cont : ContDiff ℝ n g)
    {m α β L ρ₁ : ℝ}
    (hm_pos : 0 < m) (hα_pos : 0 < α) (hβ_nonneg : 0 ≤ β)
    (heh_lip : LipschitzWith (Real.toNNReal m⁻¹) eh.symm)
    (hef_lip : LipschitzWith (Real.toNNReal α⁻¹) ef.symm)
    (hg_lip : LipschitzWith (Real.toNNReal β) g)
    (hL_nonneg : 0 ≤ L) (hL_quad : L ^ 2 - m * α * L + β ≤ 0)
    (hρ₁ : 0 ≤ ρ₁)
    (hInvDeriv fInvDeriv gFinvDeriv : ℕ → (ℝ →ᵇ ℝ))
    (hhInv_eq : ∀ j ∈ Finset.Icc 1 n, ∀ y : ℝ, hInvDeriv j y = iteratedDeriv j eh.symm y)
    (hfInv_eq : ∀ j ∈ Finset.Icc 1 n, ∀ x : ℝ, fInvDeriv j x = iteratedDeriv j ef.symm x)
    (hgFinv_eq : ∀ j ∈ Finset.Icc 1 n, ∀ x : ℝ, gFinvDeriv j x = iteratedDeriv j (g ∘ ef.symm) x)
    (φ : LipBcf L) (hφ_cont : ContDiff ℝ 1 φ)
    (φ₁ : ClosedBallBcf ρ₁) (hφ₁ : ∀ z : ℝ, φ₁ z = iteratedDeriv 1 φ z)
    (x : ℝ) :
    iteratedDeriv 1
        (lambdaOp eh ef g hm_pos hα_pos hβ_nonneg heh_lip hef_lip hg_lip hL_nonneg hL_quad φ) x =
      psiOp (ρ := Fin.elim0) 0 (fun i : Fin 0 ↦ Fin.elim0 i) hρ₁ hInvDeriv fInvDeriv gFinvDeriv g
        ef.symm ef.symm.continuous ((φ, fun i : Fin 0 ↦ Fin.elim0 i), φ₁) x :=
  iteratedDeriv_lambdaOp_eq_psiOp 0 hn eh ef g hg_cont hm_pos hα_pos hβ_nonneg
    heh_lip hef_lip hg_lip hL_nonneg hL_quad (fun i : Fin 0 ↦ Fin.elim0 i) hρ₁
    hInvDeriv fInvDeriv gFinvDeriv hhInv_eq hfInv_eq hgFinv_eq
    φ hφ_cont (fun i : Fin 0 ↦ Fin.elim0 i) (fun i : Fin 0 ↦ Fin.elim0 i) φ₁ hφ₁ x

/-- **Counterexample 2** (`arXiv:2604.14244v1`, Section 3, `\eqref{H_k}`, lines 378–392):
at $k = 2$, $x = 0$ on $h(x) = 2x + \frac{1}{10}\sin x$ (with $h'(x) = 2 + \frac{1}{10}\cos x \ge
\frac{19}{10} > 1$), $f(x) = 3x$, $g(x) = 0$, and $\phi(x) = \sin x$ ($\phi_1 = \cos$, $\phi_2 =
-\sin$), the displayed weight-$(k-1) = 1$ sums in `\eqref{H_k}` evaluate to $\frac{20}{63}$,
whereas the true second derivative $(\Lambda(\phi))''(0) = 0$. -/
theorem counterexample_Hk_weight_k_sub_one :
    let h : ℝ → ℝ := fun y ↦ 2 * y + Real.sin y / 10
    let f_inv : ℝ → ℝ := fun x ↦ x / 3
    let φ : ℝ → ℝ := Real.sin
    let φ₁ : ℝ → ℝ := Real.cos
    let φ₂ : ℝ → ℝ := fun x ↦ -Real.sin x
    let h_inv_d1_0 : ℝ := (deriv h 0)⁻¹
    let h_inv_d2_0 : ℝ := -(deriv (deriv h) 0) / (deriv h 0) ^ 3
    let displayedH2_0 : ℝ :=
      h_inv_d1_0 *
        (φ₁ (φ (f_inv 0)) * (φ₁ (f_inv 0) * (0 / 2)) - 0 +
          φ₁ (φ (f_inv 0)) * (φ₁ (f_inv 0) * deriv f_inv 0)) +
      h_inv_d1_0 * (φ₁ (φ (f_inv 0)) * (φ₁ (f_inv 0) * deriv f_inv 0) - 0)
    let trueSecondDeriv_0 : ℝ :=
      h_inv_d1_0 *
        ((φ₂ (φ (f_inv 0)) * (φ₁ (f_inv 0) * deriv f_inv 0) ^ 2 +
          φ₁ (φ (f_inv 0)) * (φ₂ (f_inv 0) * (deriv f_inv 0) ^ 2 + φ₁ (f_inv 0) * 0)) - 0) +
      h_inv_d2_0 * (φ₁ (φ (f_inv 0)) * (φ₁ (f_inv 0) * deriv f_inv 0) - 0) ^ 2
    displayedH2_0 = 20 / 63 ∧
      trueSecondDeriv_0 = 0 ∧
      displayedH2_0 ≠ trueSecondDeriv_0 := by
  dsimp only
  have hdh : deriv (fun y : ℝ ↦ 2 * y + Real.sin y / 10) =
      fun y : ℝ ↦ 2 + Real.cos y / 10 := by
    ext y
    have hd : HasDerivAt (fun z : ℝ ↦ 2 * z + Real.sin z / 10) (2 * 1 + Real.cos y / 10) y :=
      ((hasDerivAt_id y).const_mul 2).add ((Real.hasDerivAt_sin y).div_const 10)
    simpa using hd.deriv
  have hdh0 : deriv (fun y : ℝ ↦ 2 * y + Real.sin y / 10) 0 = 21 / 10 := by
    rw [hdh]
    norm_num
  have hd2h0 : deriv (deriv (fun y : ℝ ↦ 2 * y + Real.sin y / 10)) 0 = 0 := by
    rw [hdh]
    have hd : HasDerivAt (fun z : ℝ ↦ 2 + Real.cos z / 10) (0 + (-Real.sin 0) / 10) 0 :=
      (hasDerivAt_const (0 : ℝ) (2 : ℝ)).add (((Real.hasDerivAt_cos 0).div_const 10))
    simp
  have hdf0 : deriv (fun x : ℝ ↦ x / 3) 0 = (3 : ℝ)⁻¹ :=
    deriv_div_const_id 3 0
  have hdisp :
      (deriv (fun y : ℝ ↦ 2 * y + Real.sin y / 10) 0)⁻¹ *
        (Real.cos (Real.sin (0 / 3)) * (Real.cos (0 / 3) * (0 / 2)) - 0 +
          Real.cos (Real.sin (0 / 3)) * (Real.cos (0 / 3) * deriv (fun x : ℝ ↦ x / 3) 0)) +
      (deriv (fun y : ℝ ↦ 2 * y + Real.sin y / 10) 0)⁻¹ *
        (Real.cos (Real.sin (0 / 3)) * (Real.cos (0 / 3) * deriv (fun x : ℝ ↦ x / 3) 0) - 0) =
      20 / 63 := by
    rw [hdh0, hdf0]
    norm_num
  have htrue :
      (deriv (fun y : ℝ ↦ 2 * y + Real.sin y / 10) 0)⁻¹ *
        ((-Real.sin (Real.sin (0 / 3)) *
            (Real.cos (0 / 3) * deriv (fun x : ℝ ↦ x / 3) 0) ^ 2 +
          Real.cos (Real.sin (0 / 3)) *
            (-Real.sin (0 / 3) * (deriv (fun x : ℝ ↦ x / 3) 0) ^ 2 +
              Real.cos (0 / 3) * 0)) - 0) +
      -(deriv (deriv (fun y : ℝ ↦ 2 * y + Real.sin y / 10)) 0) /
          (deriv (fun y : ℝ ↦ 2 * y + Real.sin y / 10) 0) ^ 3 *
        (Real.cos (Real.sin (0 / 3)) *
          (Real.cos (0 / 3) * deriv (fun x : ℝ ↦ x / 3) 0) - 0) ^ 2 = 0 := by
    rw [hdh0, hd2h0, hdf0]
    norm_num
  exact ⟨hdisp, htrue, by rw [hdisp, htrue]; norm_num⟩

/-- **Repaired identity for `\eqref{psik}` and `\eqref{H_k}` at order $k + 1 \ge 2$**:
using integer partitions of weight $k + 1$ in `hkExpr`, $(\Lambda(\phi))^{(k+1)}(x) =
\Psi_{k+1}(\phi, \phi', \dots, \phi^{(k+1)})(x)$ holds identically on $\mathbb{R}$. -/
theorem repaired_psik_succ {n : ℕ} (k : ℕ) (hkn : k + 1 ≤ n)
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
        ((φ, φ_vec), φ_last) x :=
  iteratedDeriv_lambdaOp_eq_psiOp k hkn eh ef g hg_cont hm_pos hα_pos hβ_nonneg
    heh_lip hef_lip hg_lip hL_nonneg hL_quad hρ hρ_last
    hInvDeriv fInvDeriv gFinvDeriv hhInv_eq hfInv_eq hgFinv_eq
    φ hφ_cont φ_vec hφ_vec φ_last hφ_last x

end Papers.arxiv_2604_14244

end
