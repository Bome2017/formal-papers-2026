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

public import Papers.arxiv_2605_30905.PastExtragradientPotential

/-!
# Regularized Past-Extragradient (Reg-PEG) Trajectory and Last-Iterate Residual Bound

Establishes the moving-zero Lyapunov trajectory bound $\|x_k - x_0\| \le 2 \|x_0 - x^*\|$ and the
accelerated $O(L R / k)$ last-iterate operator-residual bound
$r_F(x_k) = \|F(x_k)\| \le \frac{256 L \|x_0 - x^*\|}{k + 63}$ for the operator-side
Tikhonov-regularized past-extragradient (Reg-PEG) method in `arXiv:2605.30905`
(`arXiv:2605.30905v1`), proved under standard Lean axioms.

## Main declarations

- Trajectory boundedness: `norm_regPastExtragradientSeq_sub_anchor_le_of_params`,
  `norm_regPastExtragradientSeq_sub_anchor_le`.
- Last-iterate residual bound: `operatorResidual_regPastExtragradientSeq_le_of_params`,
  `operatorResidual_regPastExtragradientSeq_le`.

## Source correspondence

Anchored to `me_og_rev.tex` (`arXiv:2605.30905v1`):
- `\label{lem:reg-og-traj-bound}` (`me_og_rev.tex:126-208`):
  `norm_regPastExtragradientSeq_sub_anchor_le_of_params`,
  `norm_regPastExtragradientSeq_sub_anchor_le`.
- `\label{thm:reg_og}` (`me_og_rev.tex:89-94`, proof `me_og_rev.tex:316-473`):
  `operatorResidual_regPastExtragradientSeq_le_of_params`,
  `operatorResidual_regPastExtragradientSeq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_30905

open scoped InnerProductSpace NNReal

section Convergence

private lemma norm_add_sq_le_two_mul {X : Type*} [SeminormedAddCommGroup X] (u v : X) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  nlinarith [norm_nonneg (u + v), sq_nonneg (‖u‖ - ‖v‖)]

private lemma sqrt_one_sub_le {x : ℝ} (hx : x ≤ 1) :
    Real.sqrt (1 - x) ≤ 1 - x / 2 := by
  refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
  nlinarith [sq_nonneg x]

private lemma lipschitzWith_quarter_scaledRegOp {H : Type*}
    [SeminormedAddCommGroup H] [NormedSpace ℝ H] {F : H → H} {L : ℝ≥0}
    (hLip : LipschitzWith L F) (x₀ : H) {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hsum : η * (L : ℝ) + δ ≤ 1 / 4) :
    LipschitzWith (1 / 4) (scaledRegOp F x₀ η δ) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (norm_scaledRegOp_sub_le hLip x₀ hη hδ u v).trans ?_
  exact mul_le_mul_of_nonneg_right (by push_cast; exact hsum) (norm_nonneg _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Schedule-parameterized trajectory bound for Reg-PEG: when $\tilde{x}_{-1} = x_0$,
$\eta = 1 / (8 L)$, and $\delta_k = 8 / (k + 64)$ for all $k \ge 0$, every iterate satisfies
$\|x_k - x_0\| \le 2 \|x_0 - x^*\|$. -/
theorem norm_regPastExtragradientSeq_sub_anchor_le_of_params
    {F : H → H} {L : ℝ≥0} (hL : 0 < L) (hMono : IsMonotoneOperator F)
    (hLip : LipschitzWith L F) (x₀ yInit : H) {xStar : H} (hxStar : F xStar = 0)
    {η : ℝ} {δ : ℕ → ℝ} (hyInit : yInit = x₀) (hη : η = 1 / (8 * (L : ℝ)))
    (hδ : ∀ n : ℕ, δ n = 8 / ((n : ℝ) + 64)) (k : ℕ) :
    ‖regPastExtragradientSeq F x₀ yInit η δ k - x₀‖ ≤ 2 * ‖x₀ - xStar‖ := by
  set R : ℝ := ‖x₀ - xStar‖
  have hR : 0 ≤ R := norm_nonneg _
  have hL_real : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hη_pos : 0 < η := by
    rw [hη]
    positivity
  have hηL : η * (L : ℝ) = 1 / 8 := by
    rw [hη]
    field_simp [hL_real.ne']
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by
    rw [hδ n]
    positivity
  have hδ_le_eighth : ∀ n : ℕ, δ n ≤ 1 / 8 := fun n ↦ by
    rw [hδ n, div_le_iff₀ (by positivity)]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hLip_G : ∀ n : ℕ, LipschitzWith (1 / 4) (scaledRegOp F x₀ η (δ n)) := fun n ↦
    lipschitzWith_quarter_scaledRegOp hLip x₀ hη_pos.le (hδ_pos n).le
      (by linarith [hδ_le_eighth n])
  have hStrong_G : ∀ n : ℕ, IsStronglyMonotoneOperator (δ n) (scaledRegOp F x₀ η (δ n)) :=
    fun n ↦ isStronglyMonotoneOperator_scaledRegOp hMono x₀ hη_pos.le (δ n)
  set x : ℕ → H := regPastExtragradientSeq F x₀ yInit η δ
  set z : ℕ → H := regPastExtragradientPastAux F x₀ yInit η δ
  set xStarG : ℕ → H := fun n ↦ scaledRegZero F x₀ η (δ n)
  have hxStarG_spec : ∀ n : ℕ, scaledRegOp F x₀ η (δ n) (xStarG n) = 0 := fun n ↦
    scaledRegZero_spec hMono hLip x₀ hη_pos.le (hδ_pos n)
  have hxStarG_anchor : ∀ n : ℕ, ‖xStarG n - x₀‖ ≤ R := fun n ↦
    norm_scaledRegZero_sub_anchor_le hMono hLip x₀ hxStar hη_pos.le (hδ_pos n)
  set B : ℕ → ℝ := fun m ↦
    Real.sqrt (‖x (m + 1) - xStarG m‖ ^ 2 + (1 / 16 : ℝ) * ‖z (m + 1) - z m‖ ^ 2)
  have hB_le : ∀ m : ℕ, B m ≤ R := by
    intro m
    induction m with
    | zero =>
      have hstep0 := norm_regPastExtragradientSeq_sub_zero_sq_le
        (yInit := yInit) (hδ_pos 0).le (hStrong_G 0) (hLip_G 0) (hxStarG_spec 0)
      rw [← regPastExtragradientPastAux_succ] at hstep0
      change ‖x 1 - xStarG 0‖ ^ 2 ≤
        (1 - δ 0) * ‖x 0 - xStarG 0‖ ^ 2 - (1 - 2 * δ 0) * ‖x 0 - z 1‖ ^ 2 +
          (1 / 16 : ℝ) * ‖z 1 - z 0‖ ^ 2 at hstep0
      have hx0 : x 0 = x₀ := regPastExtragradientSeq_zero F x₀ yInit η δ
      have hz0 : z 0 = x₀ := (regPastExtragradientPastAux_zero F x₀ yInit η δ).trans hyInit
      have hznorm : ‖z 1 - z 0‖ = ‖x 0 - z 1‖ := by
        rw [hx0, hz0, norm_sub_rev]
      have hδ0_pos : 0 < δ 0 := hδ_pos 0
      have hδ0_le : δ 0 ≤ 1 / 8 := hδ_le_eighth 0
      have hcoeff_nonpos : (-(1 - 2 * δ 0) + 1 / 8) * ‖x 0 - z 1‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      have h1_sub_le : (1 - δ 0) * ‖x 0 - xStarG 0‖ ^ 2 ≤ ‖x 0 - xStarG 0‖ ^ 2 := by
        nlinarith [sq_nonneg ‖x 0 - xStarG 0‖]
      have hanchor0 : ‖x 0 - xStarG 0‖ ^ 2 ≤ R ^ 2 := by
        have h0 : ‖x 0 - xStarG 0‖ ≤ R := by
          rw [hx0, norm_sub_rev]
          exact hxStarG_anchor 0
        nlinarith [norm_nonneg (x 0 - xStarG 0)]
      refine Real.sqrt_le_iff.mpr ⟨hR, ?_⟩
      rw [hznorm] at hstep0 ⊢
      linarith
    | succ m ih =>
      have hstep := norm_regPastExtragradientSeq_sub_zero_sq_le
        (yInit := yInit) (hδ_pos (m + 1)).le (hStrong_G (m + 1)) (hLip_G (m + 1))
        (hxStarG_spec (m + 1))
      rw [← regPastExtragradientPastAux_succ] at hstep
      change ‖x (m + 2) - xStarG (m + 1)‖ ^ 2 ≤
        (1 - δ (m + 1)) * ‖x (m + 1) - xStarG (m + 1)‖ ^ 2 -
          (1 - 2 * δ (m + 1)) * ‖x (m + 1) - z (m + 2)‖ ^ 2 +
          (1 / 16 : ℝ) * ‖z (m + 2) - z (m + 1)‖ ^ 2 at hstep
      have htri_z :
          ‖z (m + 2) - z (m + 1)‖ ^ 2 ≤
            2 * ‖x (m + 1) - z (m + 2)‖ ^ 2 + 2 * ‖x (m + 1) - z (m + 1)‖ ^ 2 := by
        have hsum : (z (m + 2) - x (m + 1)) + (x (m + 1) - z (m + 1)) = z (m + 2) - z (m + 1) := by
          abel
        have h := norm_add_sq_le_two_mul (z (m + 2) - x (m + 1)) (x (m + 1) - z (m + 1))
        rwa [hsum, norm_sub_rev (z (m + 2)) (x (m + 1))] at h
      have hz_m1 : z (m + 1) = x m - scaledRegOp F x₀ η (δ m) (z m) := by
        dsimp only [x, z]
        rw [regPastExtragradientPastAux_succ, regPastExtragradientAuxSeq_apply]
      have hx_m1 : x (m + 1) = x m - scaledRegOp F x₀ η (δ m) (z (m + 1)) := by
        dsimp only [x, z]
        rw [regPastExtragradientSeq_succ, regPastExtragradientPastAux_succ]
      have hprev_diff :
          x (m + 1) - z (m + 1) =
            scaledRegOp F x₀ η (δ m) (z m) - scaledRegOp F x₀ η (δ m) (z (m + 1)) := by
        rw [hx_m1, hz_m1]
        abel
      have hprev_lip : ‖x (m + 1) - z (m + 1)‖ ≤ (1 / 4 : ℝ) * ‖z (m + 1) - z m‖ := by
        rw [hprev_diff]
        have hd := (hLip_G m).dist_le_mul (z m) (z (m + 1))
        rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (z m) (z (m + 1))] at hd
        push_cast at hd
        exact hd
      have hprev_sq : 2 * ‖x (m + 1) - z (m + 1)‖ ^ 2 ≤ (1 / 8 : ℝ) * ‖z (m + 1) - z m‖ ^ 2 := by
        nlinarith [norm_nonneg (x (m + 1) - z (m + 1))]
      have hδ1_pos : 0 < δ (m + 1) := hδ_pos (m + 1)
      have hδ1_le : δ (m + 1) ≤ 1 / 8 := hδ_le_eighth (m + 1)
      have htri_z' :
          ‖z (m + 2) - z (m + 1)‖ ^ 2 ≤
            2 * ‖x (m + 1) - z (m + 2)‖ ^ 2 + (1 / 8 : ℝ) * ‖z (m + 1) - z m‖ ^ 2 :=
        htri_z.trans (add_le_add_right hprev_sq _)
      have hmul_tri := mul_le_mul_of_nonneg_left htri_z'
        (by linarith : 0 ≤ (1 - 2 * δ (m + 1)) / 2)
      have hcoeff_z2 :
          0 ≤ (6 / 16 - δ (m + 1)) * ‖z (m + 2) - z (m + 1)‖ ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      have hcoeff_z1 :
          0 ≤ δ (m + 1) / 16 * ‖z (m + 1) - z m‖ ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      have hlyap_sq :
          ‖x (m + 2) - xStarG (m + 1)‖ ^ 2 + (1 / 16 : ℝ) * ‖z (m + 2) - z (m + 1)‖ ^ 2 ≤
            (1 - δ (m + 1)) *
              (‖x (m + 1) - xStarG (m + 1)‖ ^ 2 + (1 / 16 : ℝ) * ‖z (m + 1) - z m‖ ^ 2) := by
        linarith
      set Q : ℝ :=
        Real.sqrt (‖x (m + 1) - xStarG (m + 1)‖ ^ 2 + (1 / 16 : ℝ) * ‖z (m + 1) - z m‖ ^ 2)
      have hB_succ_le_Q : B (m + 1) ≤ (1 - δ (m + 1) / 2) * Q := by
        calc B (m + 1)
            ≤ Real.sqrt ((1 - δ (m + 1)) *
                (‖x (m + 1) - xStarG (m + 1)‖ ^ 2 + (1 / 16 : ℝ) * ‖z (m + 1) - z m‖ ^ 2)) :=
              Real.sqrt_le_sqrt hlyap_sq
          _ = Real.sqrt (1 - δ (m + 1)) * Q := Real.sqrt_mul (by linarith) _
          _ ≤ (1 - δ (m + 1) / 2) * Q :=
              mul_le_mul_of_nonneg_right (sqrt_one_sub_le (by linarith)) (Real.sqrt_nonneg _)
      have hquarter_sq :
          ‖(1 / 4 : ℝ) • (z (m + 1) - z m)‖ ^ 2 = (1 / 16 : ℝ) * ‖z (m + 1) - z m‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        ring
      have hQ_le : Q ≤ B m + ‖xStarG m - xStarG (m + 1)‖ := by
        have hp := sqrt_norm_sq_add_norm_sq_le
          (a := x (m + 1) - xStarG (m + 1))
          (b := (1 / 4 : ℝ) • (z (m + 1) - z m))
          (c := x (m + 1) - xStarG m)
          (d := (1 / 4 : ℝ) • (z (m + 1) - z m)) le_rfl
        have hsub : (x (m + 1) - xStarG (m + 1)) - (x (m + 1) - xStarG m) =
            xStarG m - xStarG (m + 1) := by abel
        rw [hquarter_sq, hsub] at hp
        exact hp
      have hδ_mono : δ (m + 1) ≤ δ m := by
        rw [hδ (m + 1), hδ m]
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        push_cast
        linarith
      have hstab : ‖xStarG m - xStarG (m + 1)‖ ≤ (δ m - δ (m + 1)) / δ m * R :=
        norm_scaledRegZero_sub_le_of_ge hMono hLip x₀ hxStar hη_pos.le hδ1_pos hδ_mono
      have hm64_pos : 0 < (m : ℝ) + 64 := by positivity
      have hm65_pos : 0 < (m : ℝ) + 65 := by positivity
      have hcast_m1 : ((m + 1 : ℕ) : ℝ) + 64 = (m : ℝ) + 65 := by
        push_cast
        ring
      have hratio : (δ m - δ (m + 1)) / δ m = 1 / ((m : ℝ) + 65) := by
        rw [hδ m, hδ (m + 1), hcast_m1]
        field_simp [hm64_pos.ne', hm65_pos.ne']
        ring
      have hhalf_δ : 1 / ((m : ℝ) + 65) ≤ δ (m + 1) / 2 := by
        rw [hδ (m + 1), hcast_m1]
        have hnum : (1 : ℝ) ≤ 8 / 2 := by norm_num
        calc 1 / ((m : ℝ) + 65)
            ≤ (8 / 2) / ((m : ℝ) + 65) := div_le_div_of_nonneg_right hnum hm65_pos.le
          _ = 8 / ((m : ℝ) + 65) / 2 := by ring
      set t : ℝ := 1 / ((m : ℝ) + 65)
      have ht_le_one : t ≤ 1 := by
        dsimp only [t]
        rw [div_le_one₀ hm65_pos]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      calc B (m + 1)
          ≤ (1 - δ (m + 1) / 2) * Q := hB_succ_le_Q
        _ ≤ (1 - δ (m + 1) / 2) * (B m + ‖xStarG m - xStarG (m + 1)‖) :=
            mul_le_mul_of_nonneg_left hQ_le (by linarith)
        _ ≤ (1 - δ (m + 1) / 2) * (R + t * R) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ih ?_) (by linarith)
            rwa [hratio] at hstab
        _ ≤ (1 - t) * (R + t * R) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = R - t ^ 2 * R := by ring
        _ ≤ R := by nlinarith [sq_nonneg t]
  cases k with
  | zero =>
    dsimp only [x]
    rw [regPastExtragradientSeq_zero, sub_self, norm_zero]
    positivity
  | succ m =>
    have hxm_le_B : ‖x (m + 1) - xStarG m‖ ≤ B m := by
      calc ‖x (m + 1) - xStarG m‖
          = Real.sqrt (‖x (m + 1) - xStarG m‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ B m := Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    calc ‖x (m + 1) - x₀‖
        ≤ ‖x (m + 1) - xStarG m‖ + ‖xStarG m - x₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub (x (m + 1)) (xStarG m) x₀
      _ ≤ R + R := add_le_add (hxm_le_B.trans (hB_le m)) (hxStarG_anchor m)
      _ = 2 * R := by ring

/-- Boundedness of the Reg-PEG trajectory on the canonical schedule $\eta = 1 / (8 L)$,
$\delta_k = 8 / (k + 64)$, and $\tilde{x}_{-1} = x_0$: for all $k \ge 0$,
$\|x_k - x_0\| \le 2 \|x_0 - x^*\|$. -/
theorem norm_regPastExtragradientSeq_sub_anchor_le
    {F : H → H} {L : ℝ≥0} (hL : 0 < L) (hMono : IsMonotoneOperator F)
    (hLip : LipschitzWith L F) (x₀ : H) {xStar : H} (hxStar : F xStar = 0) (k : ℕ) :
    ‖regPastExtragradientSeq F x₀ x₀ (1 / (8 * (L : ℝ))) regPastExtragradientDelta k - x₀‖ ≤
      2 * ‖x₀ - xStar‖ :=
  norm_regPastExtragradientSeq_sub_anchor_le_of_params hL hMono hLip x₀ x₀ hxStar
    rfl rfl regPastExtragradientDelta_apply k

/-- Schedule-parameterized last-iterate operator-residual bound for Reg-PEG: when
$\tilde{x}_{-1} = x_0$, $\eta = 1 / (8 L)$, and $\delta_k = 8 / (k + 64)$ for all $k \ge 0$, every
iterate $k \ge 1$ satisfies $r_F(x_k) = \|F(x_k)\| \le \frac{256 L \|x_0 - x^*\|}{k + 63}$. -/
theorem operatorResidual_regPastExtragradientSeq_le_of_params
    {F : H → H} {L : ℝ≥0} (hL : 0 < L) (hMono : IsMonotoneOperator F)
    (hLip : LipschitzWith L F) (x₀ yInit : H) {xStar : H} (hxStar : F xStar = 0)
    {η : ℝ} {δ : ℕ → ℝ} (hyInit : yInit = x₀) (hη : η = 1 / (8 * (L : ℝ)))
    (hδ : ∀ n : ℕ, δ n = 8 / ((n : ℝ) + 64)) {k : ℕ} (hk : 1 ≤ k) :
    operatorResidual F (regPastExtragradientSeq F x₀ yInit η δ k) ≤
      256 * (L : ℝ) * ‖x₀ - xStar‖ / ((k : ℝ) + 63) := by
  set R : ℝ := ‖x₀ - xStar‖
  have hR : 0 ≤ R := norm_nonneg _
  have hL_real : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hη_pos : 0 < η := by
    rw [hη]
    positivity
  have hηL : η * (L : ℝ) = 1 / 8 := by
    rw [hη]
    field_simp [hL_real.ne']
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by
    rw [hδ n]
    positivity
  have hδ_le_eighth : ∀ n : ℕ, δ n ≤ 1 / 8 := fun n ↦ by
    rw [hδ n, div_le_iff₀ (by positivity)]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  set x : ℕ → H := regPastExtragradientSeq F x₀ yInit η δ
  set z : ℕ → H := regPastExtragradientPastAux F x₀ yInit η δ
  set G : ℕ → H → H := fun n ↦ scaledRegOp F x₀ η (δ n)
  have htraj : ∀ n : ℕ, ‖x n - x₀‖ ≤ 2 * R :=
    norm_regPastExtragradientSeq_sub_anchor_le_of_params hL hMono hLip x₀ yInit hxStar
      hyInit hη hδ
  set E : ℕ → ℝ := fun n ↦ Real.sqrt (pegPotential (G (n - 1) (x n)) (G (n - 1) (z n)))
  have hstep1 : ∀ n : ℕ,
      E (n + 1) ≤ (1 - δ n / 4) * Real.sqrt (pegPotential (G n (x n)) (G n (z n))) := by
    intro n
    have hStrong : IsStronglyMonotoneOperator (δ n) (G n) :=
      isStronglyMonotoneOperator_scaledRegOp hMono x₀ hη_pos.le (δ n)
    have hc_eq : G n (z (n + 1)) = x n - x (n + 1) := by
      dsimp only [x, z, G]
      rw [regPastExtragradientSeq_succ, regPastExtragradientPastAux_succ]
      abel
    have hdc_eq : x (n + 1) - z (n + 1) = G n (z n) - G n (z (n + 1)) := by
      dsimp only [x, z, G]
      rw [regPastExtragradientSeq_succ, regPastExtragradientPastAux_succ,
        regPastExtragradientAuxSeq_apply]
      abel
    have hmono_step :
        δ n * ‖G n (z (n + 1))‖ ^ 2 ≤ ⟪G n (x n) - G n (x (n + 1)), G n (z (n + 1))⟫_ℝ := by
      rw [hc_eq]
      exact hStrong (x n) (x (n + 1))
    have hlip_step :
        ‖G n (x (n + 1)) - G n (z (n + 1))‖ ≤ (1 / 3 : ℝ) * ‖G n (z (n + 1)) - G n (z n)‖ := by
      have h1 := norm_scaledRegOp_sub_le hLip x₀ hη_pos.le (hδ_pos n).le (x (n + 1)) (z (n + 1))
      have hsum : η * (L : ℝ) + δ n ≤ 1 / 3 := by linarith [hδ_le_eighth n]
      calc ‖G n (x (n + 1)) - G n (z (n + 1))‖
          ≤ (η * (L : ℝ) + δ n) * ‖x (n + 1) - z (n + 1)‖ := h1
        _ ≤ (1 / 3 : ℝ) * ‖x (n + 1) - z (n + 1)‖ :=
            mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
        _ = (1 / 3 : ℝ) * ‖G n (z (n + 1)) - G n (z n)‖ := by
            rw [hdc_eq, norm_sub_rev]
    have hδ_le_third : δ n ≤ 1 / 3 := by linarith [hδ_le_eighth n]
    have hpot := pegPotential_le (hδ_pos n) hδ_le_third hmono_step hlip_step
    have hpot_nn : 0 ≤ pegPotential (G n (x n)) (G n (z n)) := by
      rw [pegPotential_apply]
      positivity
    change Real.sqrt (pegPotential (G n (x (n + 1))) (G n (z (n + 1)))) ≤ _
    calc Real.sqrt (pegPotential (G n (x (n + 1))) (G n (z (n + 1))))
        ≤ Real.sqrt ((1 - δ n / 2) * pegPotential (G n (x n)) (G n (z n))) :=
          Real.sqrt_le_sqrt hpot
      _ = Real.sqrt (1 - δ n / 2) * Real.sqrt (pegPotential (G n (x n)) (G n (z n))) :=
          Real.sqrt_mul (by linarith) _
      _ ≤ (1 - δ n / 4) * Real.sqrt (pegPotential (G n (x n)) (G n (z n))) := by
          have hsqrt : Real.sqrt (1 - δ n / 2) ≤ 1 - δ n / 4 := by
            simpa only [show (δ n / 2) / 2 = δ n / 4 by ring] using
              sqrt_one_sub_le (x := δ n / 2) (by linarith)
          exact mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
  have hE_rec : ∀ m : ℕ, 1 ≤ m →
      E (m + 1) ≤ (1 - (1 / 4 : ℝ) * δ m) * (E m + 2 * (δ (m - 1) - δ m) * R) := by
    intro m _
    have hδ_mono : δ m ≤ δ (m - 1) := by
      rw [hδ m, hδ (m - 1)]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      linarith [show ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr (Nat.sub_le m 1)]
    set u : H := F (x m) - F (z m)
    set w : H := x m - z m
    have hG_diff_eq : ∀ d : ℝ,
        scaledRegOp F x₀ η d (x m) - scaledRegOp F x₀ η d (z m) = η • u + d • w := fun d ↦ by
      dsimp only [u, w]
      rw [scaledRegOp_apply, scaledRegOp_apply, smul_sub, smul_sub, smul_sub, smul_sub]
      abel
    have hG_diff_sq : ∀ d : ℝ,
        ‖scaledRegOp F x₀ η d (x m) - scaledRegOp F x₀ η d (z m)‖ ^ 2 =
          ‖η • u‖ ^ 2 + 2 * η * d * ⟪u, w⟫_ℝ + d ^ 2 * ‖w‖ ^ 2 := fun d ↦ by
      rw [hG_diff_eq d, norm_add_sq_real, inner_smul_left, inner_smul_right, norm_smul d w,
        Real.norm_eq_abs, mul_pow, sq_abs]
      simp only [conj_trivial]
      ring
    have hF_mono : 0 ≤ ⟪u, w⟫_ℝ := hMono (x m) (z m)
    have hδ_sq_le : δ m ^ 2 ≤ δ (m - 1) ^ 2 := by
      nlinarith [hδ_pos m, hδ_pos (m - 1)]
    have hdiff_norm_sq_le :
        ‖G m (x m) - G m (z m)‖ ^ 2 ≤ ‖G (m - 1) (x m) - G (m - 1) (z m)‖ ^ 2 := by
      dsimp only [G]
      rw [hG_diff_sq (δ m), hG_diff_sq (δ (m - 1))]
      have hterm1 : 2 * η * (δ m - δ (m - 1)) * ⟪u, w⟫_ℝ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) hF_mono
      have hterm2 : (δ m ^ 2 - δ (m - 1) ^ 2) * ‖w‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      linarith
    have hdiff_norm_le :
        ‖G m (x m) - G m (z m)‖ ≤ ‖G (m - 1) (x m) - G (m - 1) (z m)‖ := by
      nlinarith [norm_nonneg (G m (x m) - G m (z m)),
        norm_nonneg (G (m - 1) (x m) - G (m - 1) (z m))]
    have hsqrt2_sq : ∀ v : H, ‖Real.sqrt 2 • v‖ ^ 2 = 2 * ‖v‖ ^ 2 := fun v ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hbd_sqrt2 :
        ‖Real.sqrt 2 • (G m (x m) - G m (z m))‖ ≤
          ‖Real.sqrt 2 • (G (m - 1) (x m) - G (m - 1) (z m))‖ := by
      rw [norm_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left hdiff_norm_le (norm_nonneg _)
    have hperturb := sqrt_norm_sq_add_norm_sq_le
      (a := G m (x m)) (c := G (m - 1) (x m)) hbd_sqrt2
    rw [hsqrt2_sq, hsqrt2_sq, ← pegPotential_apply, ← pegPotential_apply] at hperturb
    have hdrift_eq : ‖G m (x m) - G (m - 1) (x m)‖ = (δ (m - 1) - δ m) * ‖x m - x₀‖ := by
      have hv : G m (x m) - G (m - 1) (x m) = -((δ (m - 1) - δ m) • (x m - x₀)) := by
        dsimp only [G]
        rw [scaledRegOp_apply, scaledRegOp_apply, sub_smul]
        abel
      rw [hv, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hδ_mono)]
    have hdrift_le :
        Real.sqrt (pegPotential (G m (x m)) (G m (z m))) ≤ E m + 2 * (δ (m - 1) - δ m) * R := by
      calc Real.sqrt (pegPotential (G m (x m)) (G m (z m)))
          ≤ E m + (δ (m - 1) - δ m) * ‖x m - x₀‖ := by
            rwa [hdrift_eq] at hperturb
        _ ≤ E m + (δ (m - 1) - δ m) * (2 * R) :=
            add_le_add_right
              (mul_le_mul_of_nonneg_left (htraj m) (sub_nonneg.mpr hδ_mono)) (E m)
        _ = E m + 2 * (δ (m - 1) - δ m) * R := by ring
    have hfactor_nn : 0 ≤ 1 - δ m / 4 := by linarith [hδ_le_eighth m]
    calc E (m + 1)
        ≤ (1 - δ m / 4) * Real.sqrt (pegPotential (G m (x m)) (G m (z m))) := hstep1 m
      _ ≤ (1 - δ m / 4) * (E m + 2 * (δ (m - 1) - δ m) * R) :=
          mul_le_mul_of_nonneg_left hdrift_le hfactor_nn
      _ = (1 - (1 / 4 : ℝ) * δ m) * (E m + 2 * (δ (m - 1) - δ m) * R) := by ring
  have hE₀_le : E 0 ≤ (1 / 8 : ℝ) * R := by
    have hx0 : x 0 = x₀ := regPastExtragradientSeq_zero F x₀ yInit η δ
    have hz0 : z 0 = x₀ := (regPastExtragradientPastAux_zero F x₀ yInit η δ).trans hyInit
    have hpot0 : pegPotential (G 0 (x 0)) (G 0 (z 0)) = ‖G 0 x₀‖ ^ 2 := by
      rw [hx0, hz0, pegPotential_apply, sub_self, norm_zero]
      ring
    have hG0 : G 0 x₀ = η • (F x₀ - F xStar) := by
      dsimp only [G]
      rw [scaledRegOp_apply, hxStar, sub_zero, sub_self, smul_zero, add_zero]
    have hFlip : ‖F x₀ - F xStar‖ ≤ (L : ℝ) * R := by
      simpa only [dist_eq_norm] using hLip.dist_le_mul x₀ xStar
    change Real.sqrt (pegPotential (G 0 (x 0)) (G 0 (z 0))) ≤ _
    rw [hpot0, Real.sqrt_sq (norm_nonneg _), hG0, norm_smul, Real.norm_of_nonneg hη_pos.le]
    calc η * ‖F x₀ - F xStar‖
        ≤ η * ((L : ℝ) * R) := mul_le_mul_of_nonneg_left hFlip hη_pos.le
      _ = (η * (L : ℝ)) * R := by ring
      _ = (1 / 8 : ℝ) * R := by rw [hηL]
  have hE₁_le : E 1 ≤ (1 / 8 : ℝ) * R := by
    have h0 := hstep1 0
    change E 1 ≤ (1 - δ 0 / 4) * E 0 at h0
    have hE0_nn : 0 ≤ E 0 := Real.sqrt_nonneg _
    have h1_le : (1 - δ 0 / 4) * E 0 ≤ E 0 := by nlinarith [hδ_pos 0]
    exact (h0.trans h1_le).trans hE₀_le
  have hE_bound : E k ≤ 16 * R / ((k : ℝ) + 63) := by
    have hrec := scalar_recurrence_bound_of_schedule
      (c := 2) (c₁ := 1 / 8) (α := 8) (β := 64) (γ := 1 / 4) (R := R)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR
      (by norm_num) (by norm_num) hδ hE₁_le hE_rec hk
    have hmax : max ((2 : ℝ) * 8 / (1 / 4 * 8 - 1)) (1 / 8 * 64) = 16 := by norm_num
    rw [hmax, show (k : ℝ) + 64 - 1 = (k : ℝ) + 63 by ring] at hrec
    simpa only [mul_comm R 16] using hrec
  have hk_cast : ((k - 1 : ℕ) : ℝ) + 64 = (k : ℝ) + 63 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
    ring
  have hδ_prev : δ (k - 1) = 8 / ((k : ℝ) + 63) := by
    rw [hδ (k - 1), hk_cast]
  have hG_le_E : ‖G (k - 1) (x k)‖ ≤ E k := by
    calc ‖G (k - 1) (x k)‖
        = Real.sqrt (‖G (k - 1) (x k)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ E k := by
          dsimp only [E]
          rw [pegPotential_apply]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hF_decomp : η • F (x k) = G (k - 1) (x k) - δ (k - 1) • (x k - x₀) := by
    dsimp only [G]
    rw [scaledRegOp_apply]
    abel
  have hηF_le : η * ‖F (x k)‖ ≤ 32 * R / ((k : ℝ) + 63) := by
    calc η * ‖F (x k)‖
        = ‖η • F (x k)‖ := by rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
      _ ≤ ‖G (k - 1) (x k)‖ + ‖δ (k - 1) • (x k - x₀)‖ := by
          rw [hF_decomp]
          exact norm_sub_le _ _
      _ = ‖G (k - 1) (x k)‖ + δ (k - 1) * ‖x k - x₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hδ_pos (k - 1)).le]
      _ ≤ 16 * R / ((k : ℝ) + 63) + (8 / ((k : ℝ) + 63)) * (2 * R) :=
          add_le_add (hG_le_E.trans hE_bound)
            (by rw [← hδ_prev]; exact mul_le_mul_of_nonneg_left (htraj k) (hδ_pos (k - 1)).le)
      _ = 32 * R / ((k : ℝ) + 63) := by ring
  rw [operatorResidual_apply]
  have h8L_η : (8 * (L : ℝ)) * η = 1 := by
    rw [hη]
    field_simp [hL_real.ne']
  calc ‖F (x k)‖
      = ((8 * (L : ℝ)) * η) * ‖F (x k)‖ := by rw [h8L_η, one_mul]
    _ = (8 * (L : ℝ)) * (η * ‖F (x k)‖) := by ring
    _ ≤ (8 * (L : ℝ)) * (32 * R / ((k : ℝ) + 63)) :=
        mul_le_mul_of_nonneg_left hηF_le (by positivity)
    _ = 256 * (L : ℝ) * R / ((k : ℝ) + 63) := by ring

/-- Last-iterate residual bound for Reg-PEG on the canonical schedule $\eta = 1 / (8 L)$,
$\delta_k = 8 / (k + 64)$, and $\tilde{x}_{-1} = x_0$: for all $k \ge 1$,
$r_F(x_k) = \|F(x_k)\| \le \frac{256 L \|x_0 - x^*\|}{k + 63}$. -/
theorem operatorResidual_regPastExtragradientSeq_le
    {F : H → H} {L : ℝ≥0} (hL : 0 < L) (hMono : IsMonotoneOperator F)
    (hLip : LipschitzWith L F) (x₀ : H) {xStar : H} (hxStar : F xStar = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    operatorResidual F
        (regPastExtragradientSeq F x₀ x₀ (1 / (8 * (L : ℝ))) regPastExtragradientDelta k) ≤
      256 * (L : ℝ) * ‖x₀ - xStar‖ / ((k : ℝ) + 63) :=
  operatorResidual_regPastExtragradientSeq_le_of_params hL hMono hLip x₀ x₀ hxStar
    rfl rfl regPastExtragradientDelta_apply hk

end Convergence

end Papers.arxiv_2605_30905
