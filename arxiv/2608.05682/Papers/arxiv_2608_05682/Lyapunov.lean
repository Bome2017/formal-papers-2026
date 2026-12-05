module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Su, Yukuan Hu, Xin Liu, Guanghui
   Hu, "A Damped Subspace Splitting Algorithm for Constrained Density Functional Theory",
   arXiv:2608.05682v1, https://arxiv.org/abs/2608.05682v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05682.Descent

/-!
# DASSP Surrogate Lyapunov Sequence, Summability, and Iterate Boundedness

Formalization in Lean 4 under standard Lean axioms of the surrogate Lyapunov sequence $\Psi_k$,
its descent and lower-boundedness properties, square-summability and vanishing of consecutive
iterate differences and projected gradients, and uniform boundedness of $\{Y^{(k)}\}$ and
$\{\Lambda^{(k)}\}$ from `arXiv:2608.05682`.

## Main declarations

- **Lyapunov sequence & constants**: `lyapunovConstC0`, `lyapunovSeq`, `lyapunovC1`,
  `lyapunovC2`, `lyapunovC3`, `lyapunovC1_pos`, `lyapunovC2_pos`, `lyapunovC3_pos`.
- **Lyapunov descent & lower bound**: `lyapunovSeq_succ_sub_le`, `lyapunovSeq_antitone_one`,
  `lyapunovSeq_ge_dual_sq`, `lyapunovSeq_nonneg`, `bddBelow_lyapunovSeq`.
- **Summability, vanishing & boundedness**: `summable_norm_y_succ_sub_sq`,
  `summable_norm_symmProjector_succ_sub_sq`, `summable_norm_dual_succ_sub_sq`,
  `tendsto_y_succ_sub`, `tendsto_symmProjector_succ_sub`, `tendsto_dual_succ_sub`,
  `tendsto_projectedGrad`, `norm_sq_dual_le_of_hasDASSPAssumptions`,
  `isBounded_range_dual_of_hasDASSPAssumptions`, `isBounded_range_y_of_hasDASSPAssumptions`.

## Source correspondence

`main.tex` (`arXiv:2608.05682`), Section `\label{sec:convergence
analysis}`: `\label{eqn:Lyapunov function}`, `\label{lemma:Lyapunov decrease inequality}`,
`\label{lemma:Lyapunov lower bound}`, `\label{corollary:summability}`,
`\label{lemma:boundedness of iterates}`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2608_05682

/-! ### 1. Lyapunov Sequence, Lower Bound, Summability, and Iterate Boundedness -/

section LyapunovAndBoundedness

variable {n p m : ℕ}

/-- Constant offset $C_0 = \frac{1}{2} \|\nabla f(0)\|_{\mathrm{F}}^2 + (L + 1) p - f(0)$
making the Lyapunov sequence nonnegative for $k \ge 1$. -/
def lyapunovConstC0 (p : ℕ) (f : Matrix.SymmFrobenius (Fin n) → ℝ) (L : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖gradient f 0‖ ^ 2 + (L + 1) * (p : ℝ) - f 0

/-- Definitional expansion of `lyapunovConstC0`. -/
theorem lyapunovConstC0_def (p : ℕ) (f : Matrix.SymmFrobenius (Fin n) → ℝ) (L : ℝ) :
    lyapunovConstC0 p f L = (1 / 2 : ℝ) * ‖gradient f 0‖ ^ 2 + (L + 1) * (p : ℝ) - f 0 := rfl

/-- Surrogate Lyapunov sequence
$\Psi_k = T_k + c \frac{1 - \delta}{2 \tau \beta} \|\Lambda^{(k)} - \Lambda^{(k-1)}\|^2 + C_0$. -/
def lyapunovSeq (f : Matrix.SymmFrobenius (Fin n) → ℝ) (β τ δ L c : ℝ)
    (X : ℕ → Matrix (Fin n) (Fin p) ℝ) (Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)) (k : ℕ) : ℝ :=
  preSurrogate f β τ δ (X k) (Y k) (Λ k) +
    c * ((1 - δ) / (2 * τ * β)) * ‖Λ k - Λ (k - 1)‖ ^ 2 + lyapunovConstC0 p f L

/-- Definitional expansion of `lyapunovSeq`. -/
theorem lyapunovSeq_def (f : Matrix.SymmFrobenius (Fin n) → ℝ) (β τ δ L c : ℝ)
    (X : ℕ → Matrix (Fin n) (Fin p) ℝ) (Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)) (k : ℕ) :
    lyapunovSeq f β τ δ L c X Y Λ k = preSurrogate f β τ δ (X k) (Y k) (Λ k) +
      c * ((1 - δ) / (2 * τ * β)) * ‖Λ k - Λ (k - 1)‖ ^ 2 + lyapunovConstC0 p f L := rfl

/-- Evaluation formula for `lyapunovSeq`. -/
@[simp, grind =] theorem lyapunovSeq_apply (f : Matrix.SymmFrobenius (Fin n) → ℝ) (β τ δ L c : ℝ)
    (X : ℕ → Matrix (Fin n) (Fin p) ℝ) (Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)) (k : ℕ) :
    lyapunovSeq f β τ δ L c X Y Λ k = preSurrogate f β τ δ (X k) (Y k) (Λ k) +
      c * ((1 - δ) / (2 * τ * β)) * ‖Λ k - Λ (k - 1)‖ ^ 2 + lyapunovConstC0 p f L := rfl

/-- Lyapunov descent constant $c_1 = \frac{1}{\eta} - \frac{\beta + L}{2} -
\frac{2 c \tau \beta}{\delta}$. -/
def lyapunovC1 (β τ δ η L c : ℝ) : ℝ := 1 / η - (β + L) / 2 - 2 * c * τ * β / δ

/-- Lyapunov descent constant $c_2 = (\frac{\gamma}{n} - \frac{2 c \tau}{\delta}) \beta$. -/
def lyapunovC2 (n : ℕ) (β τ δ γ c : ℝ) : ℝ := (γ / (n : ℝ) - 2 * c * τ / δ) * β

/-- Lyapunov descent constant $c_3 = \frac{1}{\tau \beta}(\frac{c\delta}{4} -
(1 - \delta)(1 - \frac{\delta}{2}))$. -/
def lyapunovC3 (β τ δ c : ℝ) : ℝ := (1 / (τ * β)) * (c * δ / 4 - (1 - δ) * (1 - δ / 2))

/-- Positivity of `lyapunovC1 β τ δ η L c` under `HasDASSPAssumptions`. -/
theorem lyapunovC1_pos {f : Matrix.SymmFrobenius (Fin n) → ℝ} {β τ δ η L γ c : ℝ}
    {Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)}
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) : 0 < lyapunovC1 β τ δ η L c := by
  have h1 : τ < (δ / (2 * c)) * ((1 / η - (β + L) / 2) / β) :=
    hasp.tau_lt.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (div_nonneg hasp.delta_pos.le (mul_nonneg two_pos.le hasp.c_pos.le)))
  have h2 : (2 * c / δ) * τ < (1 / η - (β + L) / 2) / β := by
    have h := mul_lt_mul_of_pos_left h1 (div_pos (mul_pos two_pos hasp.c_pos) hasp.delta_pos)
    have hid : (2 * c / δ) * (δ / (2 * c) * ((1 / η - (β + L) / 2) / β)) =
        (1 / η - (β + L) / 2) / β := by field_simp [hasp.c_pos.ne', hasp.delta_pos.ne']
    linarith
  have h3 := (lt_div_iff₀ hasp.beta_pos).mp h2
  have heq : 2 * c * τ * β / δ = (2 * c / δ * τ) * β := by ring
  rw [lyapunovC1]; linarith

/-- Positivity of `lyapunovC2 n β τ δ γ c` under `HasDASSPAssumptions`. -/
theorem lyapunovC2_pos {f : Matrix.SymmFrobenius (Fin n) → ℝ} {β τ δ η L γ c : ℝ}
    {Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)}
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) : 0 < lyapunovC2 n β τ δ γ c := by
  have h1 : τ < (δ / (2 * c)) * (γ / (n : ℝ)) :=
    hasp.tau_lt.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (div_nonneg hasp.delta_pos.le (mul_nonneg two_pos.le hasp.c_pos.le)))
  have h2 : 2 * c * τ / δ < γ / (n : ℝ) := by
    have h := mul_lt_mul_of_pos_left h1 (div_pos (mul_pos two_pos hasp.c_pos) hasp.delta_pos)
    have hid : (2 * c / δ) * (δ / (2 * c) * (γ / (n : ℝ))) = γ / (n : ℝ) := by
      field_simp [hasp.c_pos.ne', hasp.delta_pos.ne']
    have heq : 2 * c * τ / δ = (2 * c / δ) * τ := by ring
    linarith
  rw [lyapunovC2]; exact mul_pos (sub_pos.mpr h2) hasp.beta_pos

/-- Positivity of `lyapunovC3 β τ δ c` under `HasDASSPAssumptions`. -/
theorem lyapunovC3_pos {f : Matrix.SymmFrobenius (Fin n) → ℝ} {β τ δ η L γ c : ℝ}
    {Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)}
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) : 0 < lyapunovC3 β τ δ c := by
  have h1 : 2 * (1 - δ) * (2 - δ) < c * δ := (div_lt_iff₀ hasp.delta_pos).mp hasp.c_gt
  rw [lyapunovC3]
  exact mul_pos (one_div_pos.mpr (mul_pos hasp.tau_pos hasp.beta_pos)) (sub_pos.mpr (by linarith))

section SequenceLemmas

variable {f : Matrix.SymmFrobenius (Fin n) → ℝ} {W : Fin m → Matrix.SymmFrobenius (Fin n)}
  {b : Fin m → ℝ} {β τ δ η L γ c : ℝ} {Y_init Λ₀ : Matrix.SymmFrobenius (Fin n)}
  {X : ℕ → Matrix (Fin n) (Fin p) ℝ} {Y Λ : ℕ → Matrix.SymmFrobenius (Fin n)}

/-- Lyapunov descent inequality for `k ≥ 1` under `HasDASSPAssumptions`. -/
theorem lyapunovSeq_succ_sub_le
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) {k : ℕ} (hk : 1 ≤ k) :
    lyapunovSeq f β τ δ L c X Y Λ (k + 1) - lyapunovSeq f β τ δ L c X Y Λ k ≤
      -lyapunovC1 β τ δ η L c * ‖Y (k + 1) - Y k‖ ^ 2 -
      lyapunovC2 n β τ δ γ c * ‖symmProjector (X (k + 1)) - symmProjector (X k)‖ ^ 2 -
      lyapunovC3 β τ δ c * ‖Λ (k + 1) - Λ k‖ ^ 2 := by
  let ε : ℝ := 4 * τ * β / δ
  have hε : 0 < ε := by
    have := hasp.tau_pos; have := hasp.beta_pos; have := hasp.delta_pos; positivity
  have hT := preSurrogate_succ_sub_le hseq hasp.beta_pos hasp.tau_pos.ne' hasp.eta_pos
    hasp.hasLipschitzGrad hasp.gamma_pos.le k (hasp.eigengap_le k)
  have hC := dual_diff_compensation_le hseq hasp.beta_pos hasp.tau_pos hasp.delta_pos.le
    hasp.delta_lt_one.le hε hε hk
  have hsum := add_le_add hT (mul_le_mul_of_nonneg_left hC hasp.c_pos.le)
  have hc1 : lyapunovC1 β τ δ η L c = (1 / η - (β + L) / 2) - c * (ε / 2) := by
    dsimp only [ε, lyapunovC1]; field_simp [hasp.delta_pos.ne']; ring
  have hc2 : lyapunovC2 n β τ δ γ c = (β * γ / (n : ℝ)) - c * (ε / 2) := by
    dsimp only [ε, lyapunovC2]; field_simp [hasp.delta_pos.ne']; ring
  have hc3 : lyapunovC3 β τ δ c =
      c * (δ / (2 * τ * β) - 1 / (2 * ε) - 1 / (2 * ε)) -
        (1 - δ) * (1 - δ / 2) / (τ * β) := by
    dsimp only [ε, lyapunovC3]
    field_simp [hasp.tau_pos.ne', hasp.beta_pos.ne', hasp.delta_pos.ne']; ring
  have hdiff : lyapunovSeq f β τ δ L c X Y Λ (k + 1) - lyapunovSeq f β τ δ L c X Y Λ k =
      (preSurrogate f β τ δ (X (k + 1)) (Y (k + 1)) (Λ (k + 1)) -
        preSurrogate f β τ δ (X k) (Y k) (Λ k)) +
        (c * ((1 - δ) / (2 * τ * β)) * ‖Λ (k + 1) - Λ k‖ ^ 2 -
          c * ((1 - δ) / (2 * τ * β)) * ‖Λ k - Λ (k - 1)‖ ^ 2) := by
    simp only [lyapunovSeq_apply, Nat.add_sub_cancel]; ring
  have hrhs : -(1 / η - (β + L) / 2) * ‖Y (k + 1) - Y k‖ ^ 2 -
      (β * γ / (n : ℝ)) * ‖symmProjector (X (k + 1)) - symmProjector (X k)‖ ^ 2 +
      ((1 - δ) * (1 - δ / 2) / (τ * β)) * ‖Λ (k + 1) - Λ k‖ ^ 2 +
      c * (((1 - δ) / (2 * τ * β)) * ‖Λ k - Λ (k - 1)‖ ^ 2 -
        (δ / (2 * τ * β) - 1 / (2 * ε) - 1 / (2 * ε)) * ‖Λ (k + 1) - Λ k‖ ^ 2 +
        (ε / 2) * ‖Y (k + 1) - Y k‖ ^ 2 +
        (ε / 2) * ‖symmProjector (X (k + 1)) - symmProjector (X k)‖ ^ 2) -
      c * (((1 - δ) / (2 * τ * β)) * ‖Λ k - Λ (k - 1)‖ ^ 2) =
      -lyapunovC1 β τ δ η L c * ‖Y (k + 1) - Y k‖ ^ 2 -
        lyapunovC2 n β τ δ γ c * ‖symmProjector (X (k + 1)) - symmProjector (X k)‖ ^ 2 -
        lyapunovC3 β τ δ c * ‖Λ (k + 1) - Λ k‖ ^ 2 := by
    rw [hc1, hc2, hc3]; ring
  rw [hdiff]; linarith

/-- Monotonicity of `lyapunovSeq` on `k ≥ 1`. -/
theorem lyapunovSeq_antitone_one
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    lyapunovSeq f β τ δ L c X Y Λ k₂ ≤ lyapunovSeq f β τ δ L c X Y Λ k₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := lyapunovSeq_succ_sub_le hseq hasp (k := k₁ + d) (by omega)
    have hc1 := (lyapunovC1_pos hasp).le; have hc2 := (lyapunovC2_pos hasp).le
    have hc3 := (lyapunovC3_pos hasp).le
    have hsub : lyapunovSeq f β τ δ L c X Y Λ (k₁ + d + 1) ≤
        lyapunovSeq f β τ δ L c X Y Λ (k₁ + d) := by
      nlinarith [sq_nonneg ‖Y (k₁ + d + 1) - Y (k₁ + d)‖,
        sq_nonneg ‖symmProjector (X (k₁ + d + 1)) - symmProjector (X (k₁ + d))‖,
        sq_nonneg ‖Λ (k₁ + d + 1) - Λ (k₁ + d)‖]
    exact hsub.trans (ih (by omega))

/-- Lower bound for `lyapunovSeq` in terms of dual norms for all `k ≥ 1`. -/
theorem lyapunovSeq_ge_dual_sq
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) {k : ℕ} (hk : 1 ≤ k) :
    (δ * (1 - δ) / (2 * τ * β)) * ‖Λ k‖ ^ 2 +
      ((1 - δ) ^ 2 / (2 * τ * β)) * (‖Λ k‖ ^ 2 - ‖Λ (k - 1)‖ ^ 2) ≤
      lyapunovSeq f β τ δ L c X Y Λ k := by
  have hR_eq : alignmentResidual (X k) (Y k) = (τ * β)⁻¹ • (Λ k - (1 - δ) • Λ (k - 1)) := by
    have hr := hseq.alignmentResidual_succ_eq hasp.tau_pos.ne' hasp.beta_pos.ne' (k - 1)
    rwa [Nat.sub_add_cancel hk] at hr
  have hf_low : f (Y k) ≥ f 0 - (1 / 2 : ℝ) * ‖gradient f 0‖ ^ 2 - ((L + 1) / 2) * ‖Y k‖ ^ 2 := by
    have hdesc := hasp.hasLipschitzGrad.neg.apply_le_add_inner_add_div_norm_sq 0 (Y k)
    simp only [Pi.neg_apply, inner_neg_left, sub_zero] at hdesc
    have hcs : -inner ℝ (gradient f 0) (Y k) ≤
        (1 / 2 : ℝ) * ‖gradient f 0‖ ^ 2 + (1 / 2 : ℝ) * ‖Y k‖ ^ 2 := by
      have h1 := neg_le_abs (inner ℝ (gradient f 0) (Y k))
      have h2 := abs_real_inner_le_norm (gradient f 0) (Y k)
      nlinarith [sq_nonneg (‖gradient f 0‖ - ‖Y k‖)]
    linarith
  have hY_sq : ‖Y k‖ ^ 2 ≤ 2 * (‖alignmentResidual (X k) (Y k)‖ ^ 2 + (p : ℝ)) := by
    have htri : ‖Y k‖ ≤ ‖alignmentResidual (X k) (Y k)‖ + ‖symmProjector (X k)‖ :=
      (congrArg norm (show Y k = alignmentResidual (X k) (Y k) + symmProjector (X k) by
        simp [alignmentResidual_apply])).trans_le (norm_add_le _ _)
    have hp_sq := norm_sq_symmProjector_of_mem_stiefel (hseq.x_mem_stiefel k)
    nlinarith [norm_nonneg (Y k), norm_nonneg (alignmentResidual (X k) (Y k)),
      norm_nonneg (symmProjector (X k)),
      sq_nonneg (‖alignmentResidual (X k) (Y k)‖ - ‖symmProjector (X k)‖)]
  have hpart1 : 0 ≤ f (Y k) + (β / 2) * ‖alignmentResidual (X k) (Y k)‖ ^ 2 +
      c * ((1 - δ) / (2 * τ * β)) * ‖Λ k - Λ (k - 1)‖ ^ 2 + lyapunovConstC0 p f L := by
    have hC0 : lyapunovConstC0 p f L =
        (1 / 2 : ℝ) * ‖gradient f 0‖ ^ 2 + (L + 1) * (p : ℝ) - f 0 := rfl
    have hL1 : 0 ≤ L + 1 := by linarith [hasp.L_pos]
    have hβ2 : 0 ≤ β / 2 - (L + 1) := by linarith [hasp.beta_gt]
    have hc_nn : 0 ≤ c * ((1 - δ) / (2 * τ * β)) * ‖Λ k - Λ (k - 1)‖ ^ 2 := by
      have := hasp.c_pos; have := sub_pos.mpr hasp.delta_lt_one
      have := hasp.tau_pos; have := hasp.beta_pos; positivity
    nlinarith [sq_nonneg ‖alignmentResidual (X k) (Y k)‖]
  have hpart2 : ((1 - δ) ^ 2 / (2 * τ * β)) * (‖Λ k‖ ^ 2 - ‖Λ (k - 1)‖ ^ 2) ≤
      inner ℝ ((1 - δ) • Λ k) (alignmentResidual (X k) (Y k)) -
        (δ * (1 - δ) / (τ * β)) * ‖Λ k‖ ^ 2 := by
    rw [hR_eq, real_inner_smul_left, real_inner_smul_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hns := norm_sub_sq_real (Λ k) (Λ (k - 1))
    have h1d_nn : 0 ≤ (1 - δ) ^ 2 / (2 * τ * β) := by
      have := hasp.tau_pos; have := hasp.beta_pos; positivity
    have hid : (1 - δ) * ((τ * β)⁻¹ * (‖Λ k‖ ^ 2 - (1 - δ) * inner ℝ (Λ k) (Λ (k - 1)))) -
        (δ * (1 - δ) / (τ * β)) * ‖Λ k‖ ^ 2 =
        ((1 - δ) ^ 2 / (2 * τ * β)) * (‖Λ k‖ ^ 2 - ‖Λ (k - 1)‖ ^ 2 + ‖Λ k - Λ (k - 1)‖ ^ 2) := by
      rw [hns]; field_simp [hasp.tau_pos.ne', hasp.beta_pos.ne']; ring
    rw [hid]; nlinarith [sq_nonneg ‖Λ k - Λ (k - 1)‖]
  have hsplit : lyapunovSeq f β τ δ L c X Y Λ k =
      (f (Y k) + (β / 2) * ‖alignmentResidual (X k) (Y k)‖ ^ 2 +
        c * ((1 - δ) / (2 * τ * β)) * ‖Λ k - Λ (k - 1)‖ ^ 2 + lyapunovConstC0 p f L) +
      (inner ℝ ((1 - δ) • Λ k) (alignmentResidual (X k) (Y k)) -
        (δ * (1 - δ) / (τ * β)) * ‖Λ k‖ ^ 2) +
      (δ * (1 - δ) / (2 * τ * β)) * ‖Λ k‖ ^ 2 := by
    simp only [lyapunovSeq_apply, preSurrogate_apply, dampedAugLagrangian_apply,
      alignmentResidual_apply]
    ring
  linarith

/-- Nonnegativity of `lyapunovSeq` for all `k ≥ 1`. -/
theorem lyapunovSeq_nonneg
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ lyapunovSeq f β τ δ L c X Y Λ k := by
  by_contra hlt; push Not at hlt
  let C := (1 - δ) ^ 2 / (2 * τ * β)
  have hC_nn : 0 ≤ C := by have := hasp.tau_pos; have := hasp.beta_pos; positivity
  have hlow : ∀ j : ℕ, C * (‖Λ (j + 1)‖ ^ 2 - ‖Λ j‖ ^ 2) ≤
      lyapunovSeq f β τ δ L c X Y Λ (j + 1) := fun j ↦ by
    have hj := lyapunovSeq_ge_dual_sq hseq hasp (k := j + 1) (by omega)
    have hd_nn : 0 ≤ (δ * (1 - δ) / (2 * τ * β)) * ‖Λ (j + 1)‖ ^ 2 := by
      have := hasp.delta_pos; have := sub_pos.mpr hasp.delta_lt_one
      have := hasp.tau_pos; have := hasp.beta_pos; positivity
    simpa [C] using le_trans (le_add_of_nonneg_left hd_nn) hj
  have hsum_low : ∀ K : ℕ, -C * ‖Λ 0‖ ^ 2 ≤
      ∑ j ∈ Finset.range K, lyapunovSeq f β τ δ L c X Y Λ (j + 1) := fun K ↦ by
    have htel : ∑ j ∈ Finset.range K, C * (‖Λ (j + 1)‖ ^ 2 - ‖Λ j‖ ^ 2) =
        C * (‖Λ K‖ ^ 2 - ‖Λ 0‖ ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun j ↦ ‖Λ j‖ ^ 2)]
    calc -C * ‖Λ 0‖ ^ 2 ≤ C * (‖Λ K‖ ^ 2 - ‖Λ 0‖ ^ 2) := by nlinarith [sq_nonneg ‖Λ K‖]
      _ = ∑ j ∈ Finset.range K, C * (‖Λ (j + 1)‖ ^ 2 - ‖Λ j‖ ^ 2) := htel.symm
      _ ≤ ∑ j ∈ Finset.range K, lyapunovSeq f β τ δ L c X Y Λ (j + 1) :=
          Finset.sum_le_sum fun j _ ↦ hlow j
  let P : ℝ := ∑ j ∈ Finset.range (k - 1), lyapunovSeq f β τ δ L c X Y Λ (j + 1)
  have htail : ∀ N : ℕ, ∑ j ∈ Finset.range (k - 1 + N),
      lyapunovSeq f β τ δ L c X Y Λ (j + 1) ≤
      P + (N : ℝ) * lyapunovSeq f β τ δ L c X Y Λ k := fun N ↦ by
    induction N with
    | zero => simp [P]
    | succ N ih =>
      rw [← add_assoc, Finset.sum_range_succ]; push_cast
      linarith [lyapunovSeq_antitone_one hseq hasp hk (by omega : k ≤ k - 1 + N + 1)]
  obtain ⟨N, hN⟩ := exists_nat_gt ((P + C * ‖Λ 0‖ ^ 2) / (-lyapunovSeq f β τ δ L c X Y Λ k))
  have hN' : P + C * ‖Λ 0‖ ^ 2 < (N : ℝ) * (-lyapunovSeq f β τ δ L c X Y Λ k) :=
    (div_lt_iff₀ (neg_pos.mpr hlt)).mp hN
  linarith [hsum_low (k - 1 + N), htail N]

/-- Lower boundedness of `Set.range (lyapunovSeq f β τ δ L c X Y Λ)`. -/
theorem bddBelow_lyapunovSeq
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) :
    BddBelow (Set.range (lyapunovSeq f β τ δ L c X Y Λ)) := by
  refine ⟨min 0 (lyapunovSeq f β τ δ L c X Y Λ 0), ?_⟩
  rintro _ ⟨k, rfl⟩
  cases k with
  | zero => exact min_le_right _ _
  | succ k => exact (min_le_left _ _).trans (lyapunovSeq_nonneg hseq hasp (k + 1) (by omega))

private lemma summable_of_lyapunov_bound {a : ℕ → ℝ} {c_coef : ℝ} (hc : 0 < c_coef)
    (ha_nn : ∀ k, 0 ≤ a k) {Ψ : ℕ → ℝ} (hΨ_nn : ∀ k, 1 ≤ k → 0 ≤ Ψ k)
    (hstep : ∀ k, 1 ≤ k → c_coef * a k ≤ Ψ k - Ψ (k + 1)) : Summable a := by
  have hshift : Summable (fun k : ℕ ↦ c_coef * a (k + 1)) := by
    refine summable_of_sum_range_le (c := Ψ 1) (fun k ↦ mul_nonneg hc.le (ha_nn (k + 1)))
      (fun N ↦ ?_)
    calc ∑ k ∈ Finset.range N, c_coef * a (k + 1)
        ≤ ∑ k ∈ Finset.range N, (Ψ (k + 1) - Ψ (k + 1 + 1)) :=
          Finset.sum_le_sum fun k _ ↦ hstep (k + 1) (by omega)
      _ = Ψ 1 - Ψ (N + 1) := by
          simpa [Nat.add_assoc] using Finset.sum_range_sub' (fun j ↦ Ψ (j + 1)) N
      _ ≤ Ψ 1 := sub_le_self _ (hΨ_nn (N + 1) (by omega))
  exact (summable_nat_add_iff 1).mp ((summable_mul_left_iff hc.ne').mp hshift)

private lemma tendsto_zero_of_summable_norm_sq {E : Type*} [NormedAddCommGroup E]
    {u : ℕ → E} (hs : Summable (fun k ↦ ‖u k‖ ^ 2)) : Tendsto u atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hs.tendsto_atTop_zero (ε ^ 2) (sq_pos_of_pos hε)] with k
    hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  nlinarith [norm_nonneg (u k)]

/-- Square-summability of `‖Y (k + 1) - Y k‖`. -/
theorem summable_norm_y_succ_sub_sq
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) :
    Summable (fun k : ℕ ↦ ‖Y (k + 1) - Y k‖ ^ 2) :=
  summable_of_lyapunov_bound (lyapunovC1_pos hasp) (fun _ ↦ sq_nonneg _)
    (lyapunovSeq_nonneg hseq hasp) fun k hk ↦ by
      have hd := lyapunovSeq_succ_sub_le hseq hasp hk
      have hc2 := (lyapunovC2_pos hasp).le; have hc3 := (lyapunovC3_pos hasp).le
      nlinarith [sq_nonneg ‖symmProjector (X (k + 1)) - symmProjector (X k)‖,
        sq_nonneg ‖Λ (k + 1) - Λ k‖]

/-- Square-summability of `‖symmProjector (X (k + 1)) - symmProjector (X k)‖`. -/
theorem summable_norm_symmProjector_succ_sub_sq
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) :
    Summable (fun k : ℕ ↦ ‖symmProjector (X (k + 1)) - symmProjector (X k)‖ ^ 2) :=
  summable_of_lyapunov_bound (lyapunovC2_pos hasp) (fun _ ↦ sq_nonneg _)
    (lyapunovSeq_nonneg hseq hasp) fun k hk ↦ by
      have hd := lyapunovSeq_succ_sub_le hseq hasp hk
      have hc1 := (lyapunovC1_pos hasp).le; have hc3 := (lyapunovC3_pos hasp).le
      nlinarith [sq_nonneg ‖Y (k + 1) - Y k‖, sq_nonneg ‖Λ (k + 1) - Λ k‖]

/-- Square-summability of `‖Λ (k + 1) - Λ k‖`. -/
theorem summable_norm_dual_succ_sub_sq
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) :
    Summable (fun k : ℕ ↦ ‖Λ (k + 1) - Λ k‖ ^ 2) :=
  summable_of_lyapunov_bound (lyapunovC3_pos hasp) (fun _ ↦ sq_nonneg _)
    (lyapunovSeq_nonneg hseq hasp) fun k hk ↦ by
      have hd := lyapunovSeq_succ_sub_le hseq hasp hk
      have hc1 := (lyapunovC1_pos hasp).le; have hc2 := (lyapunovC2_pos hasp).le
      nlinarith [sq_nonneg ‖Y (k + 1) - Y k‖,
        sq_nonneg ‖symmProjector (X (k + 1)) - symmProjector (X k)‖]

/-- Vanishing of `Y (k + 1) - Y k` as `k → ∞`. -/
theorem tendsto_y_succ_sub
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) :
    Tendsto (fun k : ℕ ↦ Y (k + 1) - Y k) atTop (𝓝 0) :=
  tendsto_zero_of_summable_norm_sq (summable_norm_y_succ_sub_sq hseq hasp)

/-- Vanishing of `symmProjector (X (k + 1)) - symmProjector (X k)` as `k → ∞`. -/
theorem tendsto_symmProjector_succ_sub
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) :
    Tendsto (fun k : ℕ ↦ symmProjector (X (k + 1)) - symmProjector (X k)) atTop (𝓝 0) :=
  tendsto_zero_of_summable_norm_sq (summable_norm_symmProjector_succ_sub_sq hseq hasp)

/-- Vanishing of `Λ (k + 1) - Λ k` as `k → ∞`. -/
theorem tendsto_dual_succ_sub
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) :
    Tendsto (fun k : ℕ ↦ Λ (k + 1) - Λ k) atTop (𝓝 0) :=
  tendsto_zero_of_summable_norm_sq (summable_norm_dual_succ_sub_sq hseq hasp)

/-- Vanishing of the projected gradient `projectedGrad f W β δ (X (k + 1)) (Y k) (Λ k)` as
`k → ∞`. -/
theorem tendsto_projectedGrad
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) :
    Tendsto (fun k : ℕ ↦ projectedGrad f W β δ (X (k + 1)) (Y k) (Λ k)) atTop (𝓝 0) := by
  have heq : (fun k : ℕ ↦ projectedGrad f W β δ (X (k + 1)) (Y k) (Λ k)) =
      fun k ↦ (-η⁻¹) • (Y (k + 1) - Y k) := funext fun k ↦ by
    rw [hseq.2.2.2.2.1 k, yStep_sub_eq, smul_neg, neg_smul, neg_neg, smul_smul,
      inv_mul_cancel₀ hasp.eta_pos.ne', one_smul]
  rw [heq, ← smul_zero (-η⁻¹)]
  exact (tendsto_y_succ_sub hseq hasp).const_smul (-η⁻¹)

/-- Explicit uniform upper bound on `‖Λ k‖ ^ 2` for all `k : ℕ`. -/
theorem norm_sq_dual_le_of_hasDASSPAssumptions
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) (k : ℕ) :
    ‖Λ k‖ ^ 2 ≤ ‖Λ 0‖ ^ 2 + (2 * τ * β / (δ * (1 - δ))) * lyapunovSeq f β τ δ L c X Y Λ 1 := by
  have h1d : 0 < 1 - δ := sub_pos.mpr hasp.delta_lt_one
  have hΨ1 : 0 ≤ lyapunovSeq f β τ δ L c X Y Λ 1 := lyapunovSeq_nonneg hseq hasp 1 le_rfl
  induction k with
  | zero =>
    have hnn : 0 ≤ (2 * τ * β / (δ * (1 - δ))) * lyapunovSeq f β τ δ L c X Y Λ 1 := by
      have := hasp.tau_pos; have := hasp.beta_pos; have := hasp.delta_pos; positivity
    linarith
  | succ k ih =>
    have hge := lyapunovSeq_ge_dual_sq hseq hasp (k := k + 1) (by omega)
    have hle := lyapunovSeq_antitone_one hseq hasp le_rfl (by omega : 1 ≤ k + 1)
    have hcomb : (δ * (1 - δ) / (2 * τ * β)) * ‖Λ (k + 1)‖ ^ 2 +
        ((1 - δ) ^ 2 / (2 * τ * β)) * (‖Λ (k + 1)‖ ^ 2 - ‖Λ k‖ ^ 2) ≤
        lyapunovSeq f β τ δ L c X Y Λ 1 := by simpa [Nat.add_sub_cancel] using hge.trans hle
    have hfac : 0 < 2 * τ * β / (1 - δ) := by
      have := hasp.tau_pos; have := hasp.beta_pos; positivity
    have hmul := mul_le_mul_of_nonneg_left hcomb hfac.le
    have hlhs : (2 * τ * β / (1 - δ)) * ((δ * (1 - δ) / (2 * τ * β)) * ‖Λ (k + 1)‖ ^ 2 +
        ((1 - δ) ^ 2 / (2 * τ * β)) * (‖Λ (k + 1)‖ ^ 2 - ‖Λ k‖ ^ 2)) =
        ‖Λ (k + 1)‖ ^ 2 - (1 - δ) * ‖Λ k‖ ^ 2 := by
      field_simp [hasp.tau_pos.ne', hasp.beta_pos.ne', h1d.ne']; ring
    have hrhs_ind := mul_le_mul_of_nonneg_left ih h1d.le
    have hexp : (1 - δ) * (‖Λ 0‖ ^ 2 +
        (2 * τ * β / (δ * (1 - δ))) * lyapunovSeq f β τ δ L c X Y Λ 1) +
        (2 * τ * β / (1 - δ)) * lyapunovSeq f β τ δ L c X Y Λ 1 =
        (1 - δ) * ‖Λ 0‖ ^ 2 + (2 * τ * β / (δ * (1 - δ))) * lyapunovSeq f β τ δ L c X Y Λ 1 := by
      field_simp [hasp.delta_pos.ne', h1d.ne']; ring
    have h0_le : (1 - δ) * ‖Λ 0‖ ^ 2 ≤ ‖Λ 0‖ ^ 2 := by nlinarith [hasp.delta_pos, sq_nonneg ‖Λ 0‖]
    linarith

/-- Boundedness of the dual sequence `Set.range Λ`. -/
theorem isBounded_range_dual_of_hasDASSPAssumptions
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) :
    Bornology.IsBounded (Set.range Λ) := by
  let R := Real.sqrt (‖Λ 0‖ ^ 2 + (2 * τ * β / (δ * (1 - δ))) * lyapunovSeq f β τ δ L c X Y Λ 1)
  refine (Metric.isBounded_closedBall (x := (0 : Matrix.SymmFrobenius (Fin n))) (r := R)).subset ?_
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact Real.le_sqrt_of_sq_le (norm_sq_dual_le_of_hasDASSPAssumptions hseq hasp k)

/-- Boundedness of the primal sequence `Set.range Y`. -/
theorem isBounded_range_y_of_hasDASSPAssumptions
    (hseq : IsDASSPSequence f W b β τ δ (fun _ ↦ η) Y_init Λ₀ X Y Λ)
    (hasp : HasDASSPAssumptions (p := p) f β τ δ η L γ c Y Λ) :
    Bornology.IsBounded (Set.range Y) := by
  let RΛ := Real.sqrt (‖Λ 0‖ ^ 2 + (2 * τ * β / (δ * (1 - δ))) * lyapunovSeq f β τ δ L c X Y Λ 1)
  have hΛ_bd : ∀ k, ‖Λ k‖ ≤ RΛ := fun k ↦
    Real.le_sqrt_of_sq_le (norm_sq_dual_le_of_hasDASSPAssumptions hseq hasp k)
  let RY := max ‖Y 0‖ (Real.sqrt (p : ℝ) + (2 - δ) / (τ * β) * RΛ)
  refine (Metric.isBounded_closedBall (x := (0 : Matrix.SymmFrobenius (Fin n))) (r := RY)).subset
    ?_
  rintro _ ⟨k, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
  cases k with
  | zero => exact le_max_left _ _
  | succ k =>
    refine le_trans ?_ (le_max_right _ _)
    have hsplit : Y (k + 1) = symmProjector (X (k + 1)) +
        alignmentResidual (X (k + 1)) (Y (k + 1)) := by simp [alignmentResidual_apply]
    have hnorm_P : ‖symmProjector (X (k + 1))‖ = Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_sq (norm_nonneg _),
        norm_sq_symmProjector_of_mem_stiefel (hseq.x_mem_stiefel (k + 1))]
    have h1d : 0 < 1 - δ := sub_pos.mpr hasp.delta_lt_one
    have htb : 0 < τ * β := mul_pos hasp.tau_pos hasp.beta_pos
    have hnorm_R : ‖alignmentResidual (X (k + 1)) (Y (k + 1))‖ ≤ (2 - δ) / (τ * β) * RΛ := by
      rw [hseq.alignmentResidual_succ_eq hasp.tau_pos.ne' hasp.beta_pos.ne' k, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr htb.le)]
      calc (τ * β)⁻¹ * ‖Λ (k + 1) - (1 - δ) • Λ k‖
          ≤ (τ * β)⁻¹ * (‖Λ (k + 1)‖ + (1 - δ) * ‖Λ k‖) := by
            refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (inv_nonneg.mpr htb.le)
            rw [norm_smul, Real.norm_of_nonneg h1d.le]
        _ ≤ (τ * β)⁻¹ * (RΛ + (1 - δ) * RΛ) := mul_le_mul_of_nonneg_left
            (add_le_add (hΛ_bd (k + 1)) (mul_le_mul_of_nonneg_left (hΛ_bd k) h1d.le))
            (inv_nonneg.mpr htb.le)
        _ = (2 - δ) / (τ * β) * RΛ := by ring
    exact (congrArg norm hsplit).trans_le ((norm_add_le _ _).trans (add_le_add hnorm_P.le hnorm_R))

end SequenceLemmas

end LyapunovAndBoundedness

end Papers.arxiv_2608_05682
