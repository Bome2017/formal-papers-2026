module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zihao Chen, "A Unifying View of Anchoring
   via Operator-Side Tikhonov Regularization", arXiv:2605.30905,
   https://arxiv.org/abs/2605.30905v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30905.Basic

/-!
# Existence, Boundedness, and Stability of Tikhonov-Regularized Monotone Zeros

Formalizes the Tikhonov-regularized monotone equation $\mathcal{F}_\delta(x) = F(x) + \delta(x -
x_0) = 0$ on real Hilbert spaces for `arXiv:2605.30905` (`arXiv:2605.30905v1`), establishing
unique existence via maximal monotonicity and Minty surjectivity, quadratic and norm location
bounds relative to any solution $x^* \in \mathrm{Zer}(F)$ and anchor $x_0$, and Lipschitz-type
stability of $x_\delta^*$ and its scaled counterpart $x_{\eta, \delta}^*$ across regularization
levels, proved under standard Lean axioms.

## Main declarations

- Existence and uniqueness: `existsUnique_regMonotoneOp_eq_zero_of_continuous`,
  `existsUnique_regMonotoneOp_eq_zero`, `regZero`, `regZero_spec`, `apply_regZero_eq`,
  `eq_regZero_iff`, `regZero_eq_anchor_of_apply_zero`.
- Boundedness: `norm_regZero_sub_sq_add_le`, `norm_regZero_sub_zero_le`,
  `norm_regZero_sub_anchor_le`, `regZero_bounded`.
- Stability and scaled regularized zeros: `norm_regZero_sub_regZero_le`, `scaledRegZero`,
  `scaledRegZero_spec`, `eq_scaledRegZero_iff`, `norm_scaledRegZero_sub_anchor_le`,
  `norm_scaledRegZero_sub_zero_le`, `norm_scaledRegZero_sub_le_of_ge`.

## Source correspondence

Anchored to `main_results.tex` (`arXiv:2605.30905v1`):
- `\label{lem:reg-zero-existence}` (`main_results.tex:64-82`):
  `existsUnique_regMonotoneOp_eq_zero_of_continuous`, `existsUnique_regMonotoneOp_eq_zero`,
  `regZero`, `regZero_spec`, `apply_regZero_eq`, `eq_regZero_iff`.
- `\label{lem:reg-and-x0}` (`main_results.tex:88-129`): `norm_regZero_sub_sq_add_le`,
  `norm_regZero_sub_zero_le`, `norm_regZero_sub_anchor_le`, `regZero_bounded`.
- `\label{lem:stability-reg}` and scaled-operator reduction (`main_results.tex:135-195`):
  `norm_regZero_sub_regZero_le`, `scaledRegZero`, `scaledRegZero_spec`, `eq_scaledRegZero_iff`,
  `norm_scaledRegZero_sub_anchor_le`, `norm_scaledRegZero_sub_zero_le`,
  `norm_scaledRegZero_sub_le_of_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_30905

open scoped InnerProductSpace NNReal

section RegularizedZeros

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Existence and uniqueness of the regularized zero for any continuous monotone operator on a real
Hilbert space: for every $\delta > 0$, $\mathcal{F}_\delta(x) = F(x) + \delta(x - x_0) = 0$ has a
unique solution, proved via maximal monotonicity of continuous monotone operators and Minty
surjectivity. -/
theorem existsUnique_regMonotoneOp_eq_zero_of_continuous [CompleteSpace H]
    {F : H → H} (hMono : IsMonotoneOperator F) (hCont : Continuous F) (x₀ : H)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃! x : H, regMonotoneOp F x₀ δ x = 0 := by
  have hMax : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun F) :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hMono hCont
  have hδ_inv : 0 < δ⁻¹ := inv_pos.mpr hδ
  obtain ⟨x, ⟨u, hu, hxu⟩, huniq⟩ := hMax.existsUnique_resolvent_eq hδ_inv x₀
  rw [MonotoneOperator.mem_ofFun_iff] at hu
  subst hu
  have hiff : ∀ y : H, regMonotoneOp F x₀ δ y = 0 ↔ y + δ⁻¹ • F y = x₀ := fun y ↦ by
    rw [regMonotoneOp_apply]
    have hrhs : δ • (y + δ⁻¹ • F y - x₀) = F y + δ • (y - x₀) := by
      rw [smul_sub, smul_add, smul_inv_smul₀ hδ.ne', smul_sub]
      abel
    constructor <;> intro hy
    · have h1 : δ • (y + δ⁻¹ • F y - x₀) = 0 := hrhs.trans hy
      exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hδ.ne')
    · rw [← hrhs, hy, sub_self, smul_zero]
  refine ⟨x, (hiff x).mpr hxu, fun y hy ↦ huniq y ⟨F y, rfl, (hiff y).mp hy⟩⟩

/-- Existence and uniqueness of the Tikhonov-regularized zero for any monotone $L$-Lipschitz
operator on a real Hilbert space: for every $\delta > 0$, $\mathcal{F}_\delta(x) = 0$ has a unique
solution. -/
theorem existsUnique_regMonotoneOp_eq_zero [CompleteSpace H]
    {F : H → H} {L : ℝ≥0} (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F)
    (x₀ : H) {δ : ℝ} (hδ : 0 < δ) :
    ∃! x : H, regMonotoneOp F x₀ δ x = 0 :=
  existsUnique_regMonotoneOp_eq_zero_of_continuous hMono hLip.continuous x₀ hδ

/-- Solution $x_\delta^*$ of the regularized monotone equation $F(x) + \delta(x - x_0) = 0$ when
one exists (defaulting to $x_0$ outside the existence domain). -/
noncomputable def regZero (F : H → H) (x₀ : H) (δ : ℝ) : H := by
  classical
  exact if h : ∃ x : H, regMonotoneOp F x₀ δ x = 0 then Classical.choose h else x₀

theorem regZero_def (F : H → H) (x₀ : H) (δ : ℝ) :
    regZero F x₀ δ = (by
      classical
      exact if h : ∃ x : H, regMonotoneOp F x₀ δ x = 0 then Classical.choose h else x₀) := by rfl

/-- Defining equation $\mathcal{F}_\delta(x_\delta^*) = 0$ of `regZero` for a monotone
$L$-Lipschitz operator and $\delta > 0$ on a real Hilbert space. -/
theorem regZero_spec [CompleteSpace H] {F : H → H} {L : ℝ≥0}
    (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H) {δ : ℝ} (hδ : 0 < δ) :
    regMonotoneOp F x₀ δ (regZero F x₀ δ) = 0 := by
  obtain ⟨x, hx, -⟩ := existsUnique_regMonotoneOp_eq_zero hMono hLip x₀ hδ
  rw [regZero_def]
  split_ifs with hex
  · exact Classical.choose_spec hex
  · exact False.elim (hex ⟨x, hx⟩)

/-- Explicit operator identity $F(x_\delta^*) = -\delta (x_\delta^* - x_0)$ at `regZero`. -/
theorem apply_regZero_eq [CompleteSpace H] {F : H → H} {L : ℝ≥0}
    (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H) {δ : ℝ} (hδ : 0 < δ) :
    F (regZero F x₀ δ) = -(δ • (regZero F x₀ δ - x₀)) := by
  have hspec := regZero_spec hMono hLip x₀ hδ
  rw [regMonotoneOp_apply] at hspec
  exact eq_neg_of_add_eq_zero_left hspec

/-- Uniqueness characterization: $x = x_\delta^*$ if and only if $\mathcal{F}_\delta(x) = 0$. -/
theorem eq_regZero_iff [CompleteSpace H] {F : H → H} {L : ℝ≥0}
    (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H) {δ : ℝ} (hδ : 0 < δ)
    {x : H} :
    x = regZero F x₀ δ ↔ regMonotoneOp F x₀ δ x = 0 := by
  obtain ⟨z, _, huniq⟩ := existsUnique_regMonotoneOp_eq_zero hMono hLip x₀ hδ
  have hreg : regZero F x₀ δ = z := huniq _ (regZero_spec hMono hLip x₀ hδ)
  exact ⟨fun hx ↦ hx ▸ regZero_spec hMono hLip x₀ hδ, fun hx ↦ (huniq x hx).trans hreg.symm⟩

/-- If the anchor $x_0$ is already a zero of $F$, then $x_\delta^* = x_0$ for every $\delta > 0$.
-/
theorem regZero_eq_anchor_of_apply_zero [CompleteSpace H] {F : H → H} {L : ℝ≥0}
    (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) {x₀ : H} (hx₀ : F x₀ = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    regZero F x₀ δ = x₀ := by
  symm
  rw [eq_regZero_iff hMono hLip x₀ hδ, regMonotoneOp_apply, hx₀, sub_self, smul_zero, add_zero]

private lemma norm_sub_sq_add_le_of_regMonotoneOp_eq_zero {F : H → H}
    (hMono : IsMonotoneOperator F) {x₀ xStar u : H} (hxStar : F xStar = 0)
    {δ : ℝ} (hδ : 0 < δ) (hu : regMonotoneOp F x₀ δ u = 0) :
    ‖u - xStar‖ ^ 2 + ‖u - x₀‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 := by
  rw [regMonotoneOp_apply] at hu
  have hFu : F u = -(δ • (u - x₀)) := eq_neg_of_add_eq_zero_left hu
  have hmono_ineq := hMono u xStar
  rw [hFu, hxStar, sub_zero, inner_neg_left, real_inner_smul_left] at hmono_ineq
  have hinner_nonpos : ⟪u - x₀, u - xStar⟫_ℝ ≤ 0 := by nlinarith
  have hpol : ‖u - x₀ - (u - xStar)‖ ^ 2 =
      ‖u - x₀‖ ^ 2 - 2 * ⟪u - x₀, u - xStar⟫_ℝ + ‖u - xStar‖ ^ 2 :=
    norm_sub_sq_real (u - x₀) (u - xStar)
  have hsub : u - x₀ - (u - xStar) = xStar - x₀ := by abel
  rw [hsub, norm_sub_rev xStar x₀] at hpol
  linarith

/-- Joint quadratic location bound $\|x_\delta^* - x^*\|^2 + \|x_\delta^* - x_0\|^2 \le
\|x_0 - x^*\|^2$ for the regularized zero relative to the anchor $x_0$ and any solution
$x^* \in \mathrm{Zer}(F)$. -/
theorem norm_regZero_sub_sq_add_le [CompleteSpace H] {F : H → H} {L : ℝ≥0}
    (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H)
    {xStar : H} (hxStar : F xStar = 0) {δ : ℝ} (hδ : 0 < δ) :
    ‖regZero F x₀ δ - xStar‖ ^ 2 + ‖regZero F x₀ δ - x₀‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 :=
  norm_sub_sq_add_le_of_regMonotoneOp_eq_zero hMono hxStar hδ (regZero_spec hMono hLip x₀ hδ)

/-- Distance bound $\|x_\delta^* - x^*\| \le \|x_0 - x^*\|$ from the regularized zero to any zero
$x^*$ of $F$. -/
theorem norm_regZero_sub_zero_le [CompleteSpace H] {F : H → H} {L : ℝ≥0}
    (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H)
    {xStar : H} (hxStar : F xStar = 0) {δ : ℝ} (hδ : 0 < δ) :
    ‖regZero F x₀ δ - xStar‖ ≤ ‖x₀ - xStar‖ := by
  have hsq := norm_regZero_sub_sq_add_le hMono hLip x₀ hxStar hδ
  nlinarith [sq_nonneg ‖regZero F x₀ δ - x₀‖, norm_nonneg (regZero F x₀ δ - xStar),
    norm_nonneg (x₀ - xStar)]

/-- Distance bound $\|x_\delta^* - x_0\| \le \|x_0 - x^*\|$ from the regularized zero to the anchor
$x_0$. -/
theorem norm_regZero_sub_anchor_le [CompleteSpace H] {F : H → H} {L : ℝ≥0}
    (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H)
    {xStar : H} (hxStar : F xStar = 0) {δ : ℝ} (hδ : 0 < δ) :
    ‖regZero F x₀ δ - x₀‖ ≤ ‖x₀ - xStar‖ := by
  have hsq := norm_regZero_sub_sq_add_le hMono hLip x₀ hxStar hδ
  nlinarith [sq_nonneg ‖regZero F x₀ δ - xStar‖, norm_nonneg (regZero F x₀ δ - x₀),
    norm_nonneg (x₀ - xStar)]

/-- Boundedness of the regularized zero: for every $\delta > 0$, both $\|x_\delta^* - x^*\| \le R$
and $\|x_\delta^* - x_0\| \le R$, where $R = \|x_0 - x^*\|$. -/
theorem regZero_bounded [CompleteSpace H] {F : H → H} {L : ℝ≥0}
    (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H)
    {xStar : H} (hxStar : F xStar = 0) {δ : ℝ} (hδ : 0 < δ) :
    ‖regZero F x₀ δ - xStar‖ ≤ ‖x₀ - xStar‖ ∧ ‖regZero F x₀ δ - x₀‖ ≤ ‖x₀ - xStar‖ :=
  ⟨norm_regZero_sub_zero_le hMono hLip x₀ hxStar hδ,
    norm_regZero_sub_anchor_le hMono hLip x₀ hxStar hδ⟩

private lemma mul_norm_regZero_sub_le [CompleteSpace H] {F : H → H} {L : ℝ≥0}
    (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H)
    {xStar : H} (hxStar : F xStar = 0) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    δ₁ * ‖regZero F x₀ δ₁ - regZero F x₀ δ₂‖ ≤ |δ₁ - δ₂| * ‖x₀ - xStar‖ := by
  set u : H := regZero F x₀ δ₁
  set v : H := regZero F x₀ δ₂
  set d : H := u - v
  have hFu : F u = -(δ₁ • (u - x₀)) := apply_regZero_eq hMono hLip x₀ hδ₁
  have hFv : F v = -(δ₂ • (v - x₀)) := apply_regZero_eq hMono hLip x₀ hδ₂
  have hdiff : F u - F v = -(δ₁ • d) + (δ₂ - δ₁) • (v - x₀) := by
    rw [hFu, hFv]
    have huv : u - x₀ = d + (v - x₀) := by
      dsimp only [d]
      abel
    rw [huv, smul_add, sub_smul]
    abel
  have hmono_ineq := hMono u v
  change 0 ≤ ⟪F u - F v, d⟫_ℝ at hmono_ineq
  rw [hdiff, inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hmono_ineq
  have hcs : (δ₂ - δ₁) * ⟪v - x₀, d⟫_ℝ ≤ |δ₁ - δ₂| * (‖x₀ - xStar‖ * ‖d‖) := by
    calc (δ₂ - δ₁) * ⟪v - x₀, d⟫_ℝ
        ≤ |(δ₂ - δ₁) * ⟪v - x₀, d⟫_ℝ| := le_abs_self _
      _ = |δ₁ - δ₂| * |⟪v - x₀, d⟫_ℝ| := by rw [abs_mul, abs_sub_comm]
      _ ≤ |δ₁ - δ₂| * (‖v - x₀‖ * ‖d‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (v - x₀) d) (abs_nonneg _)
      _ ≤ |δ₁ - δ₂| * (‖x₀ - xStar‖ * ‖d‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (norm_regZero_sub_anchor_le hMono hLip x₀ hxStar hδ₂) (norm_nonneg d))
            (abs_nonneg _)
  have hsq : δ₁ * ‖d‖ ^ 2 ≤ |δ₁ - δ₂| * ‖x₀ - xStar‖ * ‖d‖ := by linarith
  rcases eq_or_lt_of_le (norm_nonneg d) with hd0 | hd_pos
  · rw [← hd0, mul_zero]
    positivity
  · nlinarith

/-- Stability of the regularized zero: for all $\delta_1, \delta_2 > 0$,
$\|x_{\delta_1}^* - x_{\delta_2}^*\| \le \frac{|\delta_1 - \delta_2|}{\max\{\delta_1, \delta_2\}}
\|x_0 - x^*\|$. -/
theorem norm_regZero_sub_regZero_le [CompleteSpace H] {F : H → H} {L : ℝ≥0}
    (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H)
    {xStar : H} (hxStar : F xStar = 0) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ‖regZero F x₀ δ₁ - regZero F x₀ δ₂‖ ≤ |δ₁ - δ₂| / max δ₁ δ₂ * ‖x₀ - xStar‖ := by
  rcases le_total δ₂ δ₁ with hle | hle
  · rw [max_eq_left hle, div_mul_eq_mul_div, le_div_iff₀ hδ₁, mul_comm]
    exact mul_norm_regZero_sub_le hMono hLip x₀ hxStar hδ₁ hδ₂
  · rw [max_eq_right hle, div_mul_eq_mul_div, le_div_iff₀ hδ₂, mul_comm, norm_sub_rev,
      abs_sub_comm]
    exact mul_norm_regZero_sub_le hMono hLip x₀ hxStar hδ₂ hδ₁

/-- Zero $x_{\eta, \delta}^*$ of the scaled regularized operator
$G_{\eta, \delta}(x) = \eta F(x) + \delta(x - x_0)$. -/
noncomputable def scaledRegZero (F : H → H) (x₀ : H) (η δ : ℝ) : H :=
  regZero (η • F) x₀ δ

theorem scaledRegZero_def (F : H → H) (x₀ : H) (η δ : ℝ) :
    scaledRegZero F x₀ η δ = regZero (η • F) x₀ δ := by rfl

private lemma lipschitzWith_smul_op {F : H → H} {L : ℝ≥0} (hLip : LipschitzWith L F)
    {η : ℝ} (hη : 0 ≤ η) : LipschitzWith (Real.toNNReal η * L) (η • F) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hη, dist_eq_norm, dist_eq_norm, Pi.smul_apply,
    Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hη, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hη
  simpa only [dist_eq_norm] using hLip.dist_le_mul x y

/-- Defining equation $G_{\eta, \delta}(x_{\eta, \delta}^*) = 0$ of `scaledRegZero` for
$\eta \ge 0$ and $\delta > 0$. -/
theorem scaledRegZero_spec [CompleteSpace H] {F : H → H} {L : ℝ≥0}
    (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H)
    {η : ℝ} (hη : 0 ≤ η) {δ : ℝ} (hδ : 0 < δ) :
    scaledRegOp F x₀ η δ (scaledRegZero F x₀ η δ) = 0 := by
  rw [scaledRegOp_eq_regMonotoneOp, scaledRegZero_def]
  exact regZero_spec (hMono.smul hη) (lipschitzWith_smul_op hLip hη) x₀ hδ

/-- Uniqueness characterization for `scaledRegZero`: $x = x_{\eta, \delta}^*$ if and only if
$G_{\eta, \delta}(x) = 0$. -/
theorem eq_scaledRegZero_iff [CompleteSpace H] {F : H → H} {L : ℝ≥0}
    (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H)
    {η : ℝ} (hη : 0 ≤ η) {δ : ℝ} (hδ : 0 < δ) {x : H} :
    x = scaledRegZero F x₀ η δ ↔ scaledRegOp F x₀ η δ x = 0 := by
  rw [scaledRegOp_eq_regMonotoneOp, scaledRegZero_def]
  exact eq_regZero_iff (hMono.smul hη) (lipschitzWith_smul_op hLip hη) x₀ hδ

/-- Anchor-distance bound $\|x_{\eta, \delta}^* - x_0\| \le \|x_0 - x^*\|$ for `scaledRegZero`. -/
theorem norm_scaledRegZero_sub_anchor_le [CompleteSpace H] {F : H → H} {L : ℝ≥0}
    (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H)
    {xStar : H} (hxStar : F xStar = 0) {η : ℝ} (hη : 0 ≤ η) {δ : ℝ} (hδ : 0 < δ) :
    ‖scaledRegZero F x₀ η δ - x₀‖ ≤ ‖x₀ - xStar‖ :=
  norm_regZero_sub_anchor_le (hMono.smul hη) (lipschitzWith_smul_op hLip hη) x₀
    (by simp [hxStar]) hδ

/-- Solution-distance bound $\|x_{\eta, \delta}^* - x^*\| \le \|x_0 - x^*\|$ for `scaledRegZero`.
-/
theorem norm_scaledRegZero_sub_zero_le [CompleteSpace H] {F : H → H} {L : ℝ≥0}
    (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H)
    {xStar : H} (hxStar : F xStar = 0) {η : ℝ} (hη : 0 ≤ η) {δ : ℝ} (hδ : 0 < δ) :
    ‖scaledRegZero F x₀ η δ - xStar‖ ≤ ‖x₀ - xStar‖ :=
  norm_regZero_sub_zero_le (hMono.smul hη) (lipschitzWith_smul_op hLip hη) x₀
    (by simp [hxStar]) hδ

/-- Moving-zero stability bound $\|x_{\eta, \delta_1}^* - x_{\eta, \delta_2}^*\| \le
\frac{\delta_1 - \delta_2}{\delta_1} \|x_0 - x^*\|$ for non-increasing levels
$0 < \delta_2 \le \delta_1$. -/
theorem norm_scaledRegZero_sub_le_of_ge [CompleteSpace H] {F : H → H} {L : ℝ≥0}
    (hMono : IsMonotoneOperator F) (hLip : LipschitzWith L F) (x₀ : H)
    {xStar : H} (hxStar : F xStar = 0) {η : ℝ} (hη : 0 ≤ η)
    {δ₁ δ₂ : ℝ} (hδ₂ : 0 < δ₂) (hle : δ₂ ≤ δ₁) :
    ‖scaledRegZero F x₀ η δ₁ - scaledRegZero F x₀ η δ₂‖ ≤
      (δ₁ - δ₂) / δ₁ * ‖x₀ - xStar‖ := by
  have hδ₁ : 0 < δ₁ := hδ₂.trans_le hle
  have hstab := norm_regZero_sub_regZero_le (hMono.smul hη) (lipschitzWith_smul_op hLip hη) x₀
    (xStar := xStar) (by simp [hxStar]) hδ₁ hδ₂
  rwa [max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)] at hstab

end RegularizedZeros

end Papers.arxiv_2605_30905
