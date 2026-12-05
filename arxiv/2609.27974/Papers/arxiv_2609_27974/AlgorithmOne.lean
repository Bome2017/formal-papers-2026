module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Zakaria Mazgouri, Michel
   Théra, "Splitting Algorithms Using Pairs Monotonicity to Solve the Sum of Two Non-monotone
   Operators Problem", arXiv:2609.27974, https://arxiv.org/abs/2609.27974. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.Basic
public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.CompactRContinuity
public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.RContinuity
public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.Resolvent
public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.WeakConvergence
public import PaperLib.Optimization.TrustRegion.ConvergenceRate

/-!
# Generalized Forward–Backward Splitting Algorithm (Algorithm 1)

This module formalizes Algorithm 1 and Theorems 1, 2, and 3 from Section 3 of
*Splitting Algorithms Using Pairs Monotonicity to Solve the Sum of Two Non-monotone Operators
Problem* (`arXiv:2609.27974`, `Sum_LMT_2026.tex`, lines 487–738):

- **Algorithm 1** (`MonotoneOperator.IsAlgOneSeq`): for `A, v : H → H`, `B : H → Set H`, and
  `γ > 0`, iteratively chooses `x (k + 1) ∈ (γ B + v)⁻¹ (v (x k) - γ • A (x k))`, which is
  always well-defined under the full-range condition `ran(γ B + v) = H`
  (`MonotoneOperator.exists_isAlgOneSeq`) and satisfies
  `v (x (k + 1)) = T_{γ B}^v (v (x k) - γ • A (x k))` when `(B, v)` is monotone.
- **Strong convergence and linear rates under `(A, v)` strong monotonicity (Theorem 1)**:
  `MonotoneOperator.algOne_tendsto_of_isPairStronglyMonotone`,
  `MonotoneOperator.algOne_v_convergesQLinearly_of_isPairStronglyMonotone`, and
  `MonotoneOperator.algOne_convergesRLinearly_of_isPairStronglyMonotone`.
- **Linear convergence of `v (x k)` under `(B, v)` strong monotonicity (Theorem 2)**:
  `MonotoneOperator.algOne_v_convergesQLinearly_of_isSetPairStronglyMonotone`.
- **Convergence under pair cocoercivity (Theorem 3)**:
  `MonotoneOperator.algOne_apply_tendsto_of_isPairCocoercive`,
  `MonotoneOperator.algOne_tendsto_of_isPairCocoercive`,
  `MonotoneOperator.algOne_v_convergesQLinearly_of_isPairCocoercive_symm`, and
  `MonotoneOperator.algOne_convergesRLinearly_of_isPairCocoercive_symm`.

## Source correspondence

- `Sum_LMT_2026.tex`:
  - Algorithm 1 (`x_{k+1} ∈ (γ B + v)⁻¹(v(x_k) - γ A(x_k))`): `IsAlgOneSeq`, `exists_isAlgOneSeq`
  -  (Theorem 1): `algOne_tendsto_of_isPairStronglyMonotone`,
    `algOne_v_convergesQLinearly_of_isPairStronglyMonotone`,
    `algOne_convergesRLinearly_of_isPairStronglyMonotone`
  -  (Theorem 2): `algOne_v_convergesQLinearly_of_isSetPairStronglyMonotone`
  -  (Theorem 3): `algOne_apply_tendsto_of_isPairCocoercive`,
    `algOne_tendsto_of_isPairCocoercive`,
    `algOne_v_convergesQLinearly_of_isPairCocoercive_symm`,
    `algOne_convergesRLinearly_of_isPairCocoercive_symm`

## Formalization Notes

See `README.md#formalization-notes` / `Errata.lean` regarding the minor proof-step claim `0 < κ < 1`
in the proof
of Theorem 3(b) (`κ = 1` occurs when `(A, v)` is nonconstant with `α = L` and `γ = 1 / L`); the
theorem statement itself remains true unconditionally and is proved without assuming `κ < 1`.
-/

@[expose] public section

open Filter Set Topology
open PaperLib.MonotoneOperator
open scoped InnerProductSpace

namespace MonotoneOperator

section AlgorithmOneDef

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- A sequence `x : ℕ → H` satisfies the generalized forward–backward splitting recurrence for
`(A, B, v, γ)` if `x (k + 1) ∈ (γ B + v)⁻¹ (v (x k) - γ • A (x k))` for every `k : ℕ`. -/
def IsAlgOneSeq (A v : H → H) (B : H → Set H) (γ : ℝ) (x : ℕ → H) : Prop :=
  ∀ k : ℕ, x (k + 1) ∈ opInv (opAdd (opSmul γ B) (ofFun v)) (v (x k) - γ • A (x k))

/-- Definitional unfolding of `MonotoneOperator.IsAlgOneSeq`. -/
theorem isAlgOneSeq_def (A v : H → H) (B : H → Set H) (γ : ℝ) (x : ℕ → H) :
    IsAlgOneSeq A v B γ x =
      (∀ k : ℕ, x (k + 1) ∈ opInv (opAdd (opSmul γ B) (ofFun v)) (v (x k) - γ • A (x k))) :=
  rfl

/-- Characterization of `MonotoneOperator.IsAlgOneSeq`. -/
@[simp, grind =]
theorem isAlgOneSeq_iff {A v : H → H} {B : H → Set H} {γ : ℝ} {x : ℕ → H} :
    IsAlgOneSeq A v B γ x ↔
      ∀ k : ℕ, ∃ b ∈ B (x (k + 1)), γ • b + v (x (k + 1)) = v (x k) - γ • A (x k) := by
  simp only [isAlgOneSeq_def, mem_opInv_iff, mem_opAdd_iff, mem_opSmul_iff, mem_ofFun_iff]
  constructor
  · intro h k
    rcases h k with ⟨_, ⟨b, hb, rfl⟩, _, rfl, hsum⟩
    exact ⟨b, hb, hsum⟩
  · intro h k
    rcases h k with ⟨b, hb, hsum⟩
    exact ⟨γ • b, ⟨b, hb, rfl⟩, v (x (k + 1)), rfl, hsum⟩

/-- Existence of a generalized forward–backward splitting sequence (`IsAlgOneSeq`) starting from
any initial point `x₀ : H` under the full-range condition `ran(γ B + v) = H`. -/
theorem exists_isAlgOneSeq {A v : H → H} {B : H → Set H} {γ : ℝ}
    (hran : operatorRange (opAdd (opSmul γ B) (ofFun v)) = Set.univ) (x₀ : H) :
    ∃ x : ℕ → H, x 0 = x₀ ∧ IsAlgOneSeq A v B γ x := by
  classical
  have hstep : ∀ y : H, ∃ z : H, z ∈ opInv (opAdd (opSmul γ B) (ofFun v)) (v y - γ • A y) := by
    intro y
    have hy : v y - γ • A y ∈ operatorRange (opAdd (opSmul γ B) (ofFun v)) := hran ▸ mem_univ _
    exact mem_operatorRange_iff.mp hy
  choose step hstep_spec using hstep
  let x : ℕ → H := Nat.rec x₀ (fun _ cur ↦ step cur)
  exact ⟨x, rfl, fun k ↦ hstep_spec (x k)⟩

end AlgorithmOneDef

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma transformedResolvent_eq_of_isAlgOneSeq {A v : H → H} {B : H → Set H} {γ : ℝ}
    (hγ : 0 < γ) (hB : IsSetPairMonotone B (ofFun v)) {x : ℕ → H}
    (hx : IsAlgOneSeq A v B γ x) (k : ℕ) :
    v (x (k + 1)) = transformedResolvent (opSmul γ B) v (v (x k) - γ • A (x k)) := by
  have hmem : v (x k) - γ • A (x k) ∈ opAdd (opSmul γ B) (ofFun v) (x (k + 1)) :=
    mem_opInv_iff.mp (hx k)
  exact (transformedResolvent_eq_of_mem (hB.opSmul_left hγ.le) hmem).symm

private lemma norm_sq_v_succ_sub_le {A v : H → H} {B : H → Set H} {γ : ℝ}
    (hγ : 0 < γ) (hB : IsSetPairMonotone B (ofFun v))
    (hran : operatorRange (opAdd (opSmul γ B) (ofFun v)) = Set.univ)
    {x : ℕ → H} (hx : IsAlgOneSeq A v B γ x) {x_star : H}
    (hx_star : x_star ∈ zeroSet (opAdd (ofFun A) B)) (k : ℕ) :
    ‖v (x (k + 1)) - v x_star‖ ^ 2 ≤
      ‖v (x k) - v x_star‖ ^ 2 - 2 * γ * ⟪A (x k) - A x_star, v (x k) - v x_star⟫_ℝ +
        γ ^ 2 * ‖A (x k) - A x_star‖ ^ 2 := by
  have hT_nonexp : LipschitzWith 1 (transformedResolvent (opSmul γ B) v) :=
    lipschitzWith_one_transformedResolvent hγ hB hran
  have hstep_eq := transformedResolvent_eq_of_isAlgOneSeq hγ hB hx k
  have hfix_eq := transformedResolvent_sub_smul_eq_of_mem_zeroSet hγ hB hx_star
  have hnonexp :
      ‖v (x (k + 1)) - v x_star‖ ≤
        ‖(v (x k) - γ • A (x k)) - (v x_star - γ • A x_star)‖ := by
    calc ‖v (x (k + 1)) - v x_star‖
        = ‖transformedResolvent (opSmul γ B) v (v (x k) - γ • A (x k)) -
            transformedResolvent (opSmul γ B) v (v x_star - γ • A x_star)‖ := by
          rw [hstep_eq, hfix_eq]
      _ ≤ ‖(v (x k) - γ • A (x k)) - (v x_star - γ • A x_star)‖ := by
          simpa [dist_eq_norm] using
            hT_nonexp.dist_le_mul (v (x k) - γ • A (x k)) (v x_star - γ • A x_star)
  have hsq :
      ‖v (x (k + 1)) - v x_star‖ ^ 2 ≤
        ‖(v (x k) - v x_star) - γ • (A (x k) - A x_star)‖ ^ 2 := by
    have hdiff :
        (v (x k) - γ • A (x k)) - (v x_star - γ • A x_star) =
          (v (x k) - v x_star) - γ • (A (x k) - A x_star) := by
      rw [smul_sub]
      abel
    rw [← hdiff]
    exact pow_le_pow_left₀ (norm_nonneg _) hnonexp 2
  have hexp :
      ‖(v (x k) - v x_star) - γ • (A (x k) - A x_star)‖ ^ 2 =
        ‖v (x k) - v x_star‖ ^ 2 - 2 * γ * ⟪A (x k) - A x_star, v (x k) - v x_star⟫_ℝ +
          γ ^ 2 * ‖A (x k) - A x_star‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow,
      real_inner_smul_right, real_inner_comm (v (x k) - v x_star) (A (x k) - A x_star)]
    ring
  linarith

omit [InnerProductSpace ℝ H] in
private lemma geometric_decay_of_step (u : ℕ → H) (u_star : H) {q : ℝ} (hq : 0 ≤ q)
    (hstep : ∀ k : ℕ, ‖u (k + 1) - u_star‖ ≤ q * ‖u k - u_star‖) (k : ℕ) :
    ‖u k - u_star‖ ≤ q ^ k * ‖u 0 - u_star‖ := by
  induction k with
  | zero => simp
  | succ m ih =>
    calc ‖u (m + 1) - u_star‖
        ≤ q * ‖u m - u_star‖ := hstep m
      _ ≤ q * (q ^ m * ‖u 0 - u_star‖) := mul_le_mul_of_nonneg_left ih hq
      _ = q ^ (m + 1) * ‖u 0 - u_star‖ := by rw [pow_succ']; ring

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
private lemma tendsto_zero_of_antitone_descent {c : ℝ} (hc : 0 < c)
    (a b : ℕ → ℝ) (ha_nn : ∀ k, 0 ≤ a k) (hb_nn : ∀ k, 0 ≤ b k)
    (hdesc : ∀ k, a (k + 1) ≤ a k - c * b k) :
    Tendsto b atTop (𝓝 0) := by
  have hanti : Antitone a := antitone_nat_of_succ_le fun k ↦ by
    have := mul_nonneg hc.le (hb_nn k)
    linarith [hdesc k]
  have hbdd : BddBelow (range a) := ⟨0, by rintro _ ⟨k, rfl⟩; exact ha_nn k⟩
  have ha_lim : Tendsto a atTop (𝓝 (⨅ k, a k)) := tendsto_atTop_ciInf hanti hbdd
  have ha_shift : Tendsto (fun k ↦ a (k + 1)) atTop (𝓝 (⨅ k, a k)) :=
    ha_lim.comp (tendsto_add_atTop_nat 1)
  have hdiff_lim : Tendsto (fun k ↦ (a k - a (k + 1)) / c) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ a k - a (k + 1)) atTop (𝓝 ((⨅ k, a k) - ⨅ k, a k)) :=
      ha_lim.sub ha_shift
    rw [sub_self] at h0
    simpa using h0.div_const c
  refine squeeze_zero hb_nn (fun k ↦ ?_) hdiff_lim
  exact (le_div_iff₀ hc).mpr (by linarith [hdesc k])

end Helpers

section TheoremOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma algOne_norm_sq_descent_of_isPairStronglyMonotone
    {A v : H → H} {B : H → Set H} {α L γ : ℝ}
    (hγ_pos : 0 < γ)
    (hA_sm : IsPairStronglyMonotone α A v)
    (hA_lip : ∀ x y : H, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hB_mono : IsSetPairMonotone B (ofFun v))
    (hran : operatorRange (opAdd (opSmul γ B) (ofFun v)) = Set.univ)
    {x : ℕ → H} (hx : IsAlgOneSeq A v B γ x)
    {x_star : H} (hx_star : x_star ∈ zeroSet (opAdd (ofFun A) B)) (k : ℕ) :
    ‖v (x (k + 1)) - v x_star‖ ^ 2 ≤
      ‖v (x k) - v x_star‖ ^ 2 - (2 * γ * α - γ ^ 2 * L ^ 2) * ‖x k - x_star‖ ^ 2 := by
  have h1 := norm_sq_v_succ_sub_le hγ_pos hB_mono hran hx hx_star k
  have hsm : α * ‖x k - x_star‖ ^ 2 ≤ ⟪A (x k) - A x_star, v (x k) - v x_star⟫_ℝ :=
    hA_sm (x k) x_star
  have hlip_sq : ‖A (x k) - A x_star‖ ^ 2 ≤ L ^ 2 * ‖x k - x_star‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hA_lip (x k) x_star) 2
    rwa [mul_pow] at hsq
  have h1_mul :
      2 * γ * (α * ‖x k - x_star‖ ^ 2) ≤
        2 * γ * ⟪A (x k) - A x_star, v (x k) - v x_star⟫_ℝ :=
    mul_le_mul_of_nonneg_left hsm (by positivity)
  have h2_mul : γ ^ 2 * ‖A (x k) - A x_star‖ ^ 2 ≤ γ ^ 2 * (L ^ 2 * ‖x k - x_star‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hlip_sq (sq_nonneg γ)
  linarith

/-- **Strong convergence under `(A, v)` strong monotonicity**: in a real inner product space `H`,
if `S = zer(A + B) ≠ ∅`, `(A, v)` is `α`-strongly monotone (`α > 0`), `A` is `L`-Lipschitz
(`L > 0`), `0 < γ < 2 α / L ^ 2`, `(B, v)` is monotone, and `ran(γ B + v) = H`, then every
generalized forward–backward sequence (`IsAlgOneSeq A v B γ x`) converges strongly to the unique
solution `x_star ∈ S`. -/
theorem algOne_tendsto_of_isPairStronglyMonotone
    {A v : H → H} {B : H → Set H} {α L γ : ℝ}
    (hS : (zeroSet (opAdd (ofFun A) B)).Nonempty)
    (hα : 0 < α) (hL : 0 < L) (hγ_pos : 0 < γ) (hγ_lt : γ < 2 * α / L ^ 2)
    (hA_sm : IsPairStronglyMonotone α A v)
    (hA_lip : ∀ x y : H, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hB_mono : IsSetPairMonotone B (ofFun v))
    (hran : operatorRange (opAdd (opSmul γ B) (ofFun v)) = Set.univ)
    {x : ℕ → H} (hx : IsAlgOneSeq A v B γ x) :
    ∃! x_star : H, x_star ∈ zeroSet (opAdd (ofFun A) B) ∧ Tendsto x atTop (𝓝 x_star) := by
  obtain ⟨x_star, hx_star⟩ := hS
  have hsub := subsingleton_zeroSet_of_isPairStronglyMonotone hα hA_sm hB_mono
  have hβ : 0 < 2 * γ * α - γ ^ 2 * L ^ 2 := by
    have hlt : γ * L ^ 2 < 2 * α := (lt_div_iff₀ (sq_pos_of_pos hL)).mp hγ_lt
    nlinarith [hγ_pos]
  have hsq_lim : Tendsto (fun k ↦ ‖x k - x_star‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_antitone_descent hβ (fun k ↦ ‖v (x k) - v x_star‖ ^ 2)
      (fun k ↦ ‖x k - x_star‖ ^ 2) (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
      (algOne_norm_sq_descent_of_isPairStronglyMonotone hγ_pos hA_sm hA_lip hB_mono hran hx hx_star)
  have hnorm_lim : Tendsto (fun k ↦ ‖x k - x_star‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  have hx_lim : Tendsto x atTop (𝓝 x_star) := tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim
  exact ⟨x_star, ⟨hx_star, hx_lim⟩, fun y ⟨hy, _⟩ ↦ hsub hy hx_star⟩

/-- **Q-linear convergence of `v(x_k)` under `(A, v)` strong monotonicity**: in a real inner
product space `H`, if `S = zer(A + B) ≠ ∅`, `(A, v)` is `α`-strongly monotone (`α > 0`), `A` is
`L`-Lipschitz (`L > 0`), `0 < γ < 2 α / L ^ 2`, `(B, v)` is monotone, `v` is `L_v`-Lipschitz, and
`ran(γ B + v) = H`, then for every generalized forward–backward sequence `x` (`IsAlgOneSeq`),
`(v (x k))` converges Q-linearly to `v x_star` for the unique solution `x_star ∈ S`. -/
theorem algOne_v_convergesQLinearly_of_isPairStronglyMonotone
    {A v : H → H} {B : H → Set H} {α L L_v γ : ℝ}
    (hS : (zeroSet (opAdd (ofFun A) B)).Nonempty)
    (hα : 0 < α) (hL : 0 < L) (hγ_pos : 0 < γ) (hγ_lt : γ < 2 * α / L ^ 2)
    (hA_sm : IsPairStronglyMonotone α A v)
    (hA_lip : ∀ x y : H, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hB_mono : IsSetPairMonotone B (ofFun v))
    (hv_lip : ∀ x y : H, ‖v x - v y‖ ≤ L_v * ‖x - y‖)
    (hran : operatorRange (opAdd (opSmul γ B) (ofFun v)) = Set.univ)
    {x : ℕ → H} (hx : IsAlgOneSeq A v B γ x) :
    ∃! x_star : H, x_star ∈ zeroSet (opAdd (ofFun A) B) ∧
      ∃ q : ℝ, Optimization.ConvergesQLinearlyTo (fun k ↦ v (x k)) (v x_star) q ∧
        ∀ k : ℕ, ‖v (x k) - v x_star‖ ≤ q ^ k * ‖v (x 0) - v x_star‖ := by
  obtain ⟨x_star, hx_star⟩ := hS
  have hsub := subsingleton_zeroSet_of_isPairStronglyMonotone hα hA_sm hB_mono
  have hβ : 0 < 2 * γ * α - γ ^ 2 * L ^ 2 := by
    have hlt : γ * L ^ 2 < 2 * α := (lt_div_iff₀ (sq_pos_of_pos hL)).mp hγ_lt
    nlinarith [hγ_pos]
  by_cases hnt : Nontrivial H
  · have hα_le : α ≤ L * L_v :=
      hA_sm.le_mul_of_nontrivial hA_lip hv_lip hL.le
    have hLv_pos : 0 < L_v := by
      have hmul_pos : 0 < L * L_v := hα.trans_le hα_le
      exact pos_of_mul_pos_right hmul_pos hL.le
    have hβ_le : 2 * γ * α - γ ^ 2 * L ^ 2 ≤ L_v ^ 2 := by
      have hsq1 : (2 * γ * α - γ ^ 2 * L ^ 2) * L ^ 2 = α ^ 2 - (γ * L ^ 2 - α) ^ 2 := by ring
      have hsq2 : α ^ 2 ≤ (L * L_v) ^ 2 := pow_le_pow_left₀ hα.le hα_le 2
      have hle_L2 : (2 * γ * α - γ ^ 2 * L ^ 2) * L ^ 2 ≤ L_v ^ 2 * L ^ 2 := by
        nlinarith [sq_nonneg (γ * L ^ 2 - α)]
      exact le_of_mul_le_mul_right hle_L2 (sq_pos_of_pos hL)
    set r : ℝ := 1 - (2 * γ * α - γ ^ 2 * L ^ 2) / L_v ^ 2
    have hr_nn : 0 ≤ r := by
      dsimp only [r]
      rw [sub_nonneg, div_le_one (sq_pos_of_pos hLv_pos)]
      exact hβ_le
    have hr_lt : r < 1 := by
      dsimp only [r]
      linarith [div_pos hβ (sq_pos_of_pos hLv_pos)]
    set q : ℝ := max (1 / 2) (Real.sqrt r)
    have hq_pos : 0 < q := lt_max_of_lt_left (by norm_num)
    have hq_lt : q < 1 := max_lt (by norm_num) (by
      rw [Real.sqrt_lt' zero_lt_one, one_pow]
      exact hr_lt)
    have hstep : ∀ k : ℕ, ‖v (x (k + 1)) - v x_star‖ ≤ q * ‖v (x k) - v x_star‖ := by
      intro k
      have hd := algOne_norm_sq_descent_of_isPairStronglyMonotone hγ_pos hA_sm hA_lip hB_mono
        hran hx hx_star k
      have hv_le : ‖v (x k) - v x_star‖ ≤ L_v * ‖x k - x_star‖ := hv_lip (x k) x_star
      have hv_sq : ‖v (x k) - v x_star‖ ^ 2 / L_v ^ 2 ≤ ‖x k - x_star‖ ^ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hLv_pos)]
        have hRHS : 0 ≤ L_v * ‖x k - x_star‖ := (norm_nonneg _).trans hv_le
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hv_le 2
        linarith [show (L_v * ‖x k - x_star‖) ^ 2 = ‖x k - x_star‖ ^ 2 * L_v ^ 2 by ring]
      have hsq_r :
          ‖v (x (k + 1)) - v x_star‖ ^ 2 ≤ r * ‖v (x k) - v x_star‖ ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hv_sq hβ.le
        have hrew : (2 * γ * α - γ ^ 2 * L ^ 2) * (‖v (x k) - v x_star‖ ^ 2 / L_v ^ 2) =
            ((2 * γ * α - γ ^ 2 * L ^ 2) / L_v ^ 2) * ‖v (x k) - v x_star‖ ^ 2 := by ring
        dsimp only [r]
        linarith
      have hsq_q : ‖v (x (k + 1)) - v x_star‖ ^ 2 ≤ (q * ‖v (x k) - v x_star‖) ^ 2 := by
        have hsq_r_q : r ≤ q ^ 2 := by
          rw [← Real.sq_sqrt hr_nn]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
        rw [mul_pow]
        exact hsq_r.trans (mul_le_mul_of_nonneg_right hsq_r_q (sq_nonneg _))
      nlinarith [norm_nonneg (v (x (k + 1)) - v x_star),
        mul_nonneg hq_pos.le (norm_nonneg (v (x k) - v x_star))]
    refine ⟨x_star, ⟨hx_star, q, ⟨hq_pos, hq_lt, Eventually.of_forall fun k ↦ by
      simpa [dist_eq_norm] using hstep k⟩,
      geometric_decay_of_step (fun k ↦ v (x k)) (v x_star) hq_pos.le hstep⟩, ?_⟩
    rintro y ⟨hy, -⟩
    exact hsub hy hx_star
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hstep : ∀ k : ℕ, ‖v (x (k + 1)) - v x_star‖ ≤ (1 / 2 : ℝ) * ‖v (x k) - v x_star‖ := by
      intro k
      rw [Subsingleton.elim (x (k + 1)) x_star, Subsingleton.elim (x k) x_star, sub_self, norm_zero,
        mul_zero]
    refine ⟨x_star, ⟨hx_star, 1 / 2, ⟨by norm_num, by norm_num, Eventually.of_forall fun k ↦ by
      simpa [dist_eq_norm] using hstep k⟩,
      geometric_decay_of_step (fun k ↦ v (x k)) (v x_star) (by norm_num) hstep⟩, ?_⟩
    rintro y ⟨hy, -⟩
    exact hsub hy hx_star

/-- **R-linear convergence of `(x_k)` under `(A, v)` strong monotonicity**: in a real inner
product space `H`, if `S = zer(A + B) ≠ ∅`, `(A, v)` is `α`-strongly monotone (`α > 0`), `A` is
`L`-Lipschitz (`L > 0`), `0 < γ < 2 α / L ^ 2`, `(B, v)` is monotone, `v` is `L_v`-Lipschitz,
`v⁻¹ : ran v → H` is `L_inv`-Lipschitz (`∀ x y, ‖x - y‖ ≤ L_inv * ‖v x - v y‖`), and
`ran(γ B + v) = H`, then every generalized forward–backward sequence `x` (`IsAlgOneSeq`)
converges R-linearly to the unique solution `x_star ∈ S`. -/
theorem algOne_convergesRLinearly_of_isPairStronglyMonotone
    {A v : H → H} {B : H → Set H} {α L L_v L_inv γ : ℝ}
    (hS : (zeroSet (opAdd (ofFun A) B)).Nonempty)
    (hα : 0 < α) (hL : 0 < L) (hγ_pos : 0 < γ) (hγ_lt : γ < 2 * α / L ^ 2)
    (hA_sm : IsPairStronglyMonotone α A v)
    (hA_lip : ∀ x y : H, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hB_mono : IsSetPairMonotone B (ofFun v))
    (hv_lip : ∀ x y : H, ‖v x - v y‖ ≤ L_v * ‖x - y‖)
    (hv_inv_lip : ∀ x y : H, ‖x - y‖ ≤ L_inv * ‖v x - v y‖)
    (hran : operatorRange (opAdd (opSmul γ B) (ofFun v)) = Set.univ)
    {x : ℕ → H} (hx : IsAlgOneSeq A v B γ x) :
    ∃! x_star : H, x_star ∈ zeroSet (opAdd (ofFun A) B) ∧
      ∃ C ≥ (0 : ℝ), ∃ q ∈ Set.Ioo (0 : ℝ) 1,
        ∀ k : ℕ, ‖x k - x_star‖ ≤ C * q ^ k := by
  have hsub := subsingleton_zeroSet_of_isPairStronglyMonotone hα hA_sm hB_mono
  obtain ⟨x_star, ⟨hx_star, q, hq, hdecay⟩, -⟩ :=
    algOne_v_convergesQLinearly_of_isPairStronglyMonotone hS hα hL hγ_pos hγ_lt hA_sm hA_lip
      hB_mono hv_lip hran hx
  have hL_inv_nn : 0 ≤ max L_inv 0 := le_max_right _ _
  have hC_nn : 0 ≤ max L_inv 0 * ‖v (x 0) - v x_star‖ :=
    mul_nonneg hL_inv_nn (norm_nonneg _)
  refine ⟨x_star, ⟨hx_star, max L_inv 0 * ‖v (x 0) - v x_star‖, hC_nn, q, ⟨hq.1, hq.2.1⟩,
    fun k ↦ ?_⟩, fun y ⟨hy, _⟩ ↦ hsub hy hx_star⟩
  have hinv_k : ‖x k - x_star‖ ≤ max L_inv 0 * ‖v (x k) - v x_star‖ :=
    (hv_inv_lip (x k) x_star).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  calc ‖x k - x_star‖
      ≤ max L_inv 0 * ‖v (x k) - v x_star‖ := hinv_k
    _ ≤ max L_inv 0 * (q ^ k * ‖v (x 0) - v x_star‖) :=
        mul_le_mul_of_nonneg_left (hdecay k) hL_inv_nn
    _ = (max L_inv 0 * ‖v (x 0) - v x_star‖) * q ^ k := by ring

end TheoremOne

section TheoremTwo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Q-linear convergence of `v(x_k)` under `(B, v)` strong monotonicity**: in a real inner
product space `H`, if `S = zer(A + B) ≠ ∅`, `(A, v)` is monotone and `L`-Lipschitz (`L > 0`),
`(B, v)` is `α`-strongly monotone (`α > 0`), `v` is `L_v`-Lipschitz (`L_v > 0`),
`0 < γ < α L⁻² L_v⁻²`, and `ran(γ B + v) = H`, then every generalized forward–backward sequence
`(x k)` (`IsAlgOneSeq A v B γ x`) satisfies Q-linear convergence of `(v (x k))` to `v x_star`
with factor `√((1 + γ² L²) / (1 + αγ L_v⁻²))` for the unique solution `x_star ∈ S`. -/
theorem algOne_v_convergesQLinearly_of_isSetPairStronglyMonotone
    {A v : H → H} {B : H → Set H} {α L L_v γ : ℝ}
    (hS : (zeroSet (opAdd (ofFun A) B)).Nonempty)
    (hα : 0 < α) (hL : 0 < L) (hLv : 0 < L_v)
    (hγ_pos : 0 < γ) (hγ_lt : γ < α * (L ^ 2)⁻¹ * (L_v ^ 2)⁻¹)
    (hA_mono : IsPairMonotone A v)
    (hB_sm : IsSetPairStronglyMonotone α B (ofFun v))
    (hA_lip : IsPairLipschitz L A v)
    (hv_lip : ∀ x y : H, ‖v x - v y‖ ≤ L_v * ‖x - y‖)
    (hran : operatorRange (opAdd (opSmul γ B) (ofFun v)) = Set.univ)
    {x : ℕ → H} (hx : IsAlgOneSeq A v B γ x) :
    ∃! x_star : H, x_star ∈ zeroSet (opAdd (ofFun A) B) ∧
      let κ : ℝ := (1 + γ ^ 2 * L ^ 2) / (1 + α * γ * L_v⁻¹ ^ 2)
      0 < κ ∧ κ < 1 ∧
        Optimization.ConvergesQLinearlyTo (fun k ↦ v (x k)) (v x_star) (Real.sqrt κ) ∧
        ∀ k : ℕ, ‖v (x k) - v x_star‖ ≤ (Real.sqrt κ) ^ k * ‖v (x 0) - v x_star‖ := by
  obtain ⟨x_star, hx_star⟩ := hS
  have hB_mono := hB_sm.isSetPairMonotone hα.le
  have hsub := subsingleton_zeroSet_of_isSetPairStronglyMonotone hα hA_mono hB_sm
  set κ : ℝ := (1 + γ ^ 2 * L ^ 2) / (1 + α * γ * L_v⁻¹ ^ 2)
  have hden_pos : 0 < 1 + α * γ * L_v⁻¹ ^ 2 := by positivity
  have hnum_pos : 0 < 1 + γ ^ 2 * L ^ 2 := by positivity
  have hκ_pos : 0 < κ := div_pos hnum_pos hden_pos
  have hκ_lt : κ < 1 := by
    dsimp only [κ]
    rw [div_lt_one hden_pos]
    have hmul : γ * L ^ 2 < α * (L_v ^ 2)⁻¹ := by
      have h1 : γ * L ^ 2 < (α * (L ^ 2)⁻¹ * (L_v ^ 2)⁻¹) * L ^ 2 :=
        mul_lt_mul_of_pos_right hγ_lt (sq_pos_of_pos hL)
      have hrew : α * (L ^ 2)⁻¹ * (L_v ^ 2)⁻¹ * L ^ 2 = α * (L_v ^ 2)⁻¹ := by
        field_simp [hL.ne', hLv.ne']
      linarith
    have hmul_γ : γ ^ 2 * L ^ 2 < α * γ * L_v⁻¹ ^ 2 := by
      have h2 := mul_lt_mul_of_pos_left hmul hγ_pos
      have hrew : γ * (α * (L_v ^ 2)⁻¹) = α * γ * L_v⁻¹ ^ 2 := by
        rw [inv_pow]
        ring
      linarith [show γ * (γ * L ^ 2) = γ ^ 2 * L ^ 2 by ring]
    linarith
  have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  have hsqrt_lt : Real.sqrt κ < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    exact hκ_lt
  have hstep : ∀ k : ℕ, ‖v (x (k + 1)) - v x_star‖ ≤ Real.sqrt κ * ‖v (x k) - v x_star‖ := by
    intro k
    have hres_sq := norm_sq_transformedResolvent_sub_le hα hγ_pos hLv hB_sm hv_lip hran
      (v (x k) - γ • A (x k)) (v x_star - γ • A x_star)
    rw [← transformedResolvent_eq_of_isAlgOneSeq hγ_pos hB_mono hx k,
      transformedResolvent_sub_smul_eq_of_mem_zeroSet hγ_pos hB_mono hx_star] at hres_sq
    have hexp :
        ‖(v (x k) - γ • A (x k)) - (v x_star - γ • A x_star)‖ ^ 2 =
          ‖v (x k) - v x_star‖ ^ 2 - 2 * γ * ⟪A (x k) - A x_star, v (x k) - v x_star⟫_ℝ +
            γ ^ 2 * ‖A (x k) - A x_star‖ ^ 2 := by
      rw [show (v (x k) - γ • A (x k)) - (v x_star - γ • A x_star) =
          (v (x k) - v x_star) - γ • (A (x k) - A x_star) by rw [smul_sub]; abel,
        norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow,
        real_inner_smul_right, real_inner_comm (v (x k) - v x_star) (A (x k) - A x_star)]
      ring
    have hA_nn : 0 ≤ ⟪A (x k) - A x_star, v (x k) - v x_star⟫_ℝ := hA_mono (x k) x_star
    have hA_sq : ‖A (x k) - A x_star‖ ^ 2 ≤ L ^ 2 * ‖v (x k) - v x_star‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hA_lip (x k) x_star) 2
      rwa [mul_pow] at hsq
    have hdiff_le :
        ‖(v (x k) - γ • A (x k)) - (v x_star - γ • A x_star)‖ ^ 2 ≤
          (1 + γ ^ 2 * L ^ 2) * ‖v (x k) - v x_star‖ ^ 2 := by
      have h1 : 0 ≤ 2 * γ * ⟪A (x k) - A x_star, v (x k) - v x_star⟫_ℝ :=
        mul_nonneg (by positivity) hA_nn
      have h2 : γ ^ 2 * ‖A (x k) - A x_star‖ ^ 2 ≤ γ ^ 2 * (L ^ 2 * ‖v (x k) - v x_star‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hA_sq (sq_nonneg γ)
      linarith
    have hsq_κ :
        ‖v (x (k + 1)) - v x_star‖ ^ 2 ≤ κ * ‖v (x k) - v x_star‖ ^ 2 := by
      calc ‖v (x (k + 1)) - v x_star‖ ^ 2
          ≤ (1 + α * γ * L_v⁻¹ ^ 2)⁻¹ *
              ‖(v (x k) - γ • A (x k)) - (v x_star - γ • A x_star)‖ ^ 2 := hres_sq
        _ ≤ (1 + α * γ * L_v⁻¹ ^ 2)⁻¹ * ((1 + γ ^ 2 * L ^ 2) * ‖v (x k) - v x_star‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr hden_pos.le)
        _ = κ * ‖v (x k) - v x_star‖ ^ 2 := by dsimp only [κ]; ring
    have hsq_sqrt :
        ‖v (x (k + 1)) - v x_star‖ ^ 2 ≤ (Real.sqrt κ * ‖v (x k) - v x_star‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hκ_pos.le]
      exact hsq_κ
    nlinarith [norm_nonneg (v (x (k + 1)) - v x_star),
      mul_nonneg hsqrt_pos.le (norm_nonneg (v (x k) - v x_star))]
  refine ⟨x_star, ⟨hx_star, hκ_pos, hκ_lt, ⟨hsqrt_pos, hsqrt_lt, Eventually.of_forall fun k ↦ by
    simpa [dist_eq_norm] using hstep k⟩,
    geometric_decay_of_step (fun k ↦ v (x k)) (v x_star) hsqrt_pos.le hstep⟩, ?_⟩
  rintro y ⟨hy, -⟩
  exact hsub hy hx_star

end TheoremTwo

section TheoremThree

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Convergence of `A(x_k)` under `(A, v)` cocoercivity**: in a real inner product space `H`,
if `(A, v)` is `α`-cocoercive, `(B, v)` is monotone, `0 < γ < 2 * α`, `ran(γ B + v) = H`, and
`x_star ∈ zer(A + B)`, then every generalized forward–backward sequence (`IsAlgOneSeq A v B γ x`)
satisfies `A (x k) → A x_star`. -/
theorem algOne_apply_tendsto_of_isPairCocoercive
    {A v : H → H} {B : H → Set H} {α γ : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt : γ < 2 * α)
    (hA_coco : IsPairCocoercive α A v)
    (hB_mono : IsSetPairMonotone B (ofFun v))
    (hran : operatorRange (opAdd (opSmul γ B) (ofFun v)) = Set.univ)
    {x : ℕ → H} (hx : IsAlgOneSeq A v B γ x)
    {x_star : H} (hx_star : x_star ∈ zeroSet (opAdd (ofFun A) B)) :
    Tendsto (fun k ↦ A (x k)) atTop (𝓝 (A x_star)) := by
  have hβ : 0 < γ * (2 * α - γ) := mul_pos hγ_pos (sub_pos.mpr hγ_lt)
  have hdesc : ∀ k : ℕ, ‖v (x (k + 1)) - v x_star‖ ^ 2 ≤
      ‖v (x k) - v x_star‖ ^ 2 - (γ * (2 * α - γ)) * ‖A (x k) - A x_star‖ ^ 2 := by
    intro k
    have h1 := norm_sq_v_succ_sub_le hγ_pos hB_mono hran hx hx_star k
    have hco : α * ‖A (x k) - A x_star‖ ^ 2 ≤ ⟪A (x k) - A x_star, v (x k) - v x_star⟫_ℝ :=
      hA_coco (x k) x_star
    have h2 : 2 * γ * (α * ‖A (x k) - A x_star‖ ^ 2) ≤
        2 * γ * ⟪A (x k) - A x_star, v (x k) - v x_star⟫_ℝ :=
      mul_le_mul_of_nonneg_left hco (by positivity)
    linarith
  have hsq_lim : Tendsto (fun k ↦ ‖A (x k) - A x_star‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_antitone_descent hβ (fun k ↦ ‖v (x k) - v x_star‖ ^ 2)
      (fun k ↦ ‖A (x k) - A x_star‖ ^ 2) (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) hdesc
  have hnorm_lim : Tendsto (fun k ↦ ‖A (x k) - A x_star‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

/-- **Strong convergence under `(A, v)` cocoercivity and continuous `A⁻¹`**: in a real inner
product space `H`, if `S = zer(A + B) ≠ ∅`, `(A, v)` is `α`-cocoercive (`α > 0`), `(B, v)` is
monotone, `0 < γ < 2 * α`, `A` is injective with continuous inverse `A⁻¹ : ran A → H`, and
`ran(γ B + v) = H`, then every generalized forward–backward sequence `x` (`IsAlgOneSeq A v B γ x`)
converges strongly to the unique solution `x_star ∈ S`. -/
theorem algOne_tendsto_of_isPairCocoercive
    {A v : H → H} {B : H → Set H} {α γ : ℝ}
    (hS : (zeroSet (opAdd (ofFun A) B)).Nonempty)
    (hα : 0 < α) (hγ_pos : 0 < γ) (hγ_lt : γ < 2 * α)
    (hA_coco : IsPairCocoercive α A v)
    (hB_mono : IsSetPairMonotone B (ofFun v))
    (hA_inj : Function.Injective A)
    (hA_inv_cont : Continuous (Equiv.ofInjective A hA_inj).symm)
    (hran : operatorRange (opAdd (opSmul γ B) (ofFun v)) = Set.univ)
    {x : ℕ → H} (hx : IsAlgOneSeq A v B γ x) :
    ∃! x_star : H, x_star ∈ zeroSet (opAdd (ofFun A) B) ∧ Tendsto x atTop (𝓝 x_star) := by
  obtain ⟨x_star, hx_star⟩ := hS
  have hsub : (zeroSet (opAdd (ofFun A) B)).Subsingleton := fun y hy z hz ↦
    hA_inj (eq_of_mem_zeroSet_of_isPairCocoercive hα hA_coco hB_mono hy hz)
  have hA_lim :=
    algOne_apply_tendsto_of_isPairCocoercive hγ_pos hγ_lt hA_coco hB_mono hran hx hx_star
  let e := Equiv.ofInjective A hA_inj
  have hrange_lim :
      Tendsto (fun k ↦ (⟨A (x k), mem_range_self (x k)⟩ : Set.range A)) atTop
        (𝓝 ⟨A x_star, mem_range_self x_star⟩) :=
    tendsto_subtype_rng.mpr hA_lim
  have hx_lim : Tendsto x atTop (𝓝 x_star) := by
    have hcomp := (hA_inv_cont.tendsto ⟨A x_star, mem_range_self x_star⟩).comp hrange_lim
    simpa [e, Function.comp_def] using hcomp
  exact ⟨x_star, ⟨hx_star, hx_lim⟩, fun y ⟨hy, _⟩ ↦ hsub hy hx_star⟩

/-- **Q-linear convergence of `v(x_k)` under `(v, A)` cocoercivity**: in a real inner product
space `H`, if `(v, A)` is `α`-cocoercive (`α > 0`), `(A, v)` is `L`-Lipschitz (`L > 0`), `(B, v)`
is monotone, `0 < γ < 2 * α / L ^ 2`, `ran(γ B + v) = H`, and `x_star ∈ zer(A + B)`, then for
every generalized forward–backward sequence `x` (`IsAlgOneSeq A v B γ x`), `(v (x k))`
converges Q-linearly to `v x_star` with geometric decay bound. -/
theorem algOne_v_convergesQLinearly_of_isPairCocoercive_symm
    {A v : H → H} {B : H → Set H} {α L γ : ℝ}
    (hα : 0 < α) (hL : 0 < L) (hγ_pos : 0 < γ) (hγ_lt : γ < 2 * α / L ^ 2)
    (hA_coco : IsPairCocoercive α v A)
    (hA_lip : IsPairLipschitz L A v)
    (hB_mono : IsSetPairMonotone B (ofFun v))
    (hran : operatorRange (opAdd (opSmul γ B) (ofFun v)) = Set.univ)
    {x : ℕ → H} (hx : IsAlgOneSeq A v B γ x)
    {x_star : H} (hx_star : x_star ∈ zeroSet (opAdd (ofFun A) B)) :
    ∃ q : ℝ, Optimization.ConvergesQLinearlyTo (fun k ↦ v (x k)) (v x_star) q ∧
      ∀ k : ℕ, ‖v (x k) - v x_star‖ ≤ q ^ k * ‖v (x 0) - v x_star‖ := by
  by_cases hnc : ∃ u w : H, v u ≠ v w
  · have hα_le : α ≤ L := hA_coco.le_of_isPairLipschitz hA_lip hnc
    set κ : ℝ := γ * (2 * α - γ * L ^ 2)
    have hκ_pos : 0 < κ := by
      have hlt : γ * L ^ 2 < 2 * α := (lt_div_iff₀ (sq_pos_of_pos hL)).mp hγ_lt
      exact mul_pos hγ_pos (sub_pos.mpr hlt)
    have hκ_le : κ ≤ 1 := by
      have h1 : κ * L ^ 2 = α ^ 2 - (γ * L ^ 2 - α) ^ 2 := by dsimp only [κ]; ring
      have h2 : α ^ 2 ≤ L ^ 2 := by nlinarith [hα.le]
      have h3 : κ * L ^ 2 ≤ 1 * L ^ 2 := by nlinarith [sq_nonneg (γ * L ^ 2 - α)]
      exact le_of_mul_le_mul_right h3 (sq_pos_of_pos hL)
    set q : ℝ := max (1 / 2) (Real.sqrt (1 - κ))
    have hq_pos : 0 < q := lt_max_of_lt_left (by norm_num)
    have hq_lt : q < 1 := max_lt (by norm_num) (by
      rw [Real.sqrt_lt' zero_lt_one, one_pow]
      linarith)
    have hstep : ∀ k : ℕ, ‖v (x (k + 1)) - v x_star‖ ≤ q * ‖v (x k) - v x_star‖ := by
      intro k
      have h1 := norm_sq_v_succ_sub_le hγ_pos hB_mono hran hx hx_star k
      have hco : α * ‖v (x k) - v x_star‖ ^ 2 ≤ ⟪v (x k) - v x_star, A (x k) - A x_star⟫_ℝ :=
        hA_coco (x k) x_star
      rw [real_inner_comm] at hco
      have hlip_sq : ‖A (x k) - A x_star‖ ^ 2 ≤ L ^ 2 * ‖v (x k) - v x_star‖ ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (hA_lip (x k) x_star) 2
        rwa [mul_pow] at hsq
      have hsq_κ : ‖v (x (k + 1)) - v x_star‖ ^ 2 ≤ (1 - κ) * ‖v (x k) - v x_star‖ ^ 2 := by
        have h2γ := mul_le_mul_of_nonneg_left hco (by positivity : 0 ≤ 2 * γ)
        have hγ2 := mul_le_mul_of_nonneg_left hlip_sq (sq_nonneg γ)
        dsimp only [κ]
        linarith
      have hsq_q : ‖v (x (k + 1)) - v x_star‖ ^ 2 ≤ (q * ‖v (x k) - v x_star‖) ^ 2 := by
        have hle_q2 : 1 - κ ≤ q ^ 2 := by
          rw [← Real.sq_sqrt (sub_nonneg.mpr hκ_le)]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
        rw [mul_pow]
        exact hsq_κ.trans (mul_le_mul_of_nonneg_right hle_q2 (sq_nonneg _))
      nlinarith [norm_nonneg (v (x (k + 1)) - v x_star),
        mul_nonneg hq_pos.le (norm_nonneg (v (x k) - v x_star))]
    exact ⟨q, ⟨hq_pos, hq_lt, Eventually.of_forall fun k ↦ by
      simpa [dist_eq_norm] using hstep k⟩,
      geometric_decay_of_step (fun k ↦ v (x k)) (v x_star) hq_pos.le hstep⟩
  · push Not at hnc
    have hstep : ∀ k : ℕ, ‖v (x (k + 1)) - v x_star‖ ≤ (1 / 2 : ℝ) * ‖v (x k) - v x_star‖ := by
      intro k
      rw [hnc (x (k + 1)) x_star, hnc (x k) x_star, sub_self, norm_zero, mul_zero]
    exact ⟨1 / 2, ⟨by norm_num, by norm_num, Eventually.of_forall fun k ↦ by
      simpa [dist_eq_norm] using hstep k⟩,
      geometric_decay_of_step (fun k ↦ v (x k)) (v x_star) (by norm_num) hstep⟩

/-- **R-linear convergence of `(x_k)` under `(v, A)` cocoercivity**: in a real inner product space
`H`, if `S = zer(A + B) ≠ ∅`, `(v, A)` is `α`-cocoercive (`α > 0`), `(A, v)` is `L`-Lipschitz
(`L > 0`), `(B, v)` is monotone, `0 < γ < 2 * α / L ^ 2`, `v⁻¹ : ran v → H` is `L_inv`-Lipschitz
(`∀ x y, ‖x - y‖ ≤ L_inv * ‖v x - v y‖`), and `ran(γ B + v) = H`, then every generalized
forward–backward sequence `x` (`IsAlgOneSeq A v B γ x`) converges R-linearly to the unique
solution `x_star ∈ S`. -/
theorem algOne_convergesRLinearly_of_isPairCocoercive_symm
    {A v : H → H} {B : H → Set H} {α L L_inv γ : ℝ}
    (hS : (zeroSet (opAdd (ofFun A) B)).Nonempty)
    (hα : 0 < α) (hL : 0 < L) (hγ_pos : 0 < γ) (hγ_lt : γ < 2 * α / L ^ 2)
    (hA_coco : IsPairCocoercive α v A)
    (hA_lip : IsPairLipschitz L A v)
    (hB_mono : IsSetPairMonotone B (ofFun v))
    (hv_inv_lip : ∀ x y : H, ‖x - y‖ ≤ L_inv * ‖v x - v y‖)
    (hran : operatorRange (opAdd (opSmul γ B) (ofFun v)) = Set.univ)
    {x : ℕ → H} (hx : IsAlgOneSeq A v B γ x) :
    ∃! x_star : H, x_star ∈ zeroSet (opAdd (ofFun A) B) ∧
      ∃ C ≥ (0 : ℝ), ∃ q ∈ Set.Ioo (0 : ℝ) 1,
        ∀ k : ℕ, ‖x k - x_star‖ ≤ C * q ^ k := by
  obtain ⟨x_star, hx_star⟩ := hS
  have hsub : (zeroSet (opAdd (ofFun A) B)).Subsingleton := fun y hy z hz ↦ by
    have hv_eq := eq_apply_of_mem_zeroSet_of_isPairCocoercive_symm hα hA_coco hB_mono hy hz
    have h0 := hv_inv_lip y z
    rw [hv_eq, sub_self, norm_zero, mul_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  obtain ⟨q, hq, hdecay⟩ := algOne_v_convergesQLinearly_of_isPairCocoercive_symm hα hL hγ_pos hγ_lt
    hA_coco hA_lip hB_mono hran hx hx_star
  have hL_inv_nn : 0 ≤ max L_inv 0 := le_max_right _ _
  have hC_nn : 0 ≤ max L_inv 0 * ‖v (x 0) - v x_star‖ :=
    mul_nonneg hL_inv_nn (norm_nonneg _)
  refine ⟨x_star, ⟨hx_star, max L_inv 0 * ‖v (x 0) - v x_star‖, hC_nn, q, ⟨hq.1, hq.2.1⟩,
    fun k ↦ ?_⟩, fun y ⟨hy, _⟩ ↦ hsub hy hx_star⟩
  have hinv_k : ‖x k - x_star‖ ≤ max L_inv 0 * ‖v (x k) - v x_star‖ :=
    (hv_inv_lip (x k) x_star).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  calc ‖x k - x_star‖
      ≤ max L_inv 0 * ‖v (x k) - v x_star‖ := hinv_k
    _ ≤ max L_inv 0 * (q ^ k * ‖v (x 0) - v x_star‖) :=
        mul_le_mul_of_nonneg_left (hdecay k) hL_inv_nn
    _ = (max L_inv 0 * ‖v (x 0) - v x_star‖) * q ^ k := by ring

end TheoremThree

end MonotoneOperator
