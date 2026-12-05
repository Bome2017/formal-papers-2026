module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Overman, "Planning Against Learning
   in Rank-1 Games", arXiv:2608.18067, https://arxiv.org/abs/2608.18067. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18067.Curvature

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control Formulations, Weak-Learning Expansion, and Discrete-Time MWU Identity

Formalizes Appendices A.5, A.7, and A.8 of William Overman,
*"Planning Against Learning in Rank-1 Games"* (`arXiv:2608.18067`):

- **Appendix A.5** (`app:control`, `main.tex:1035-1083`):
  - Rank-one HJB zero-sum cancellation (`eq:rankone-hjb`) under `V(τ, h) = Φ_η(h) + U(τ, h)`.
  - Pontryagin switching-score derivative (`eq:costate`): `s'_i = ∑_j x_j (u_i ∂_j g - u_j ∂_i g)`.
- **Appendix A.7** (`app:small-eta`, `main.tex:1114-1147`):
  - Weak-learning first-order Taylor expansions of `y(z)`, `g(z)`, and contiguous block-schedule
    path integrals (`eq:small-eta-order`) with explicit `O(η² ‖B‖² ‖u‖ ‖v‖₁ T³)` bounds.
- **Appendix A.8** (`app:discrete`, `main.tex:1148-1181`):
  - Discrete-time MWU dynamics `h_{t+1} = h_t + Bᵀ x_t`, `y_t = ∇Φ_η(h_t)`.
  - Bregman–KL identity `D_{Φ_η}(h_{t+1}, h_t) = η⁻¹ KL(y_t ‖ y_{t+1})` bridged to
    `Cslib.GameTheory.PredictionMarket.lmsrCost_bregmanDivergence_eq`, Gibbs nonnegativity, and
    the **Proposition (Discrete rank-one decomposition)** (`main.tex:1169-1179`).
-/

public section

open Finset Matrix MeasureTheory Set
open Cslib.GameTheory Cslib.GameTheory.PredictionMarket

namespace Papers.arxiv_2608_18067

section ControlFormulations

/-- **Appendix A.5 (`eq:rankone-hjb`, `main.tex:1038-1055`)**:
substituting `V(τ, h) = Φ_η(h) + U(τ, h)` cancels the zero-sum terms in the Hamilton–Jacobi–Bellman
Bellman operator whenever `A + B = u vᵀ` and `∇_h Φ_η(h) = y(h)`. -/
theorem rankOne_hjb_transform {ι κ : Type*} [Fintype κ] [Nonempty κ] {η : ℝ} (hη : 0 < η)
    {A B : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} (hAB : IsRankOneFactorization A B u v)
    (h : κ → ℝ) (gradU : κ → ℝ) (i : ι) :
    HasFDerivAt (logPartition η) (dotCLM (softmax η h)) h ∧
      (A *ᵥ softmax η h) i + (B *ᵥ (softmax η h + gradU)) i =
        u i * (v ⬝ᵥ softmax η h) + (B *ᵥ gradU) i := by
  refine ⟨hasFDerivAt_logPartition hη h, ?_⟩
  have hA : A = Matrix.vecMulVec u v - B := eq_sub_of_add_eq (isRankOneFactorization_iff.1 hAB)
  rw [hA, Matrix.sub_mulVec, Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply]
  have huv : (Matrix.vecMulVec u v *ᵥ softmax η h) i = u i * (v ⬝ᵥ softmax η h) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc]
    rw [← Finset.mul_sum]
  rw [huv]
  ring

/-- **Appendix A.5 (`eq:costate`, `main.tex:1057-1083`)**:
along any differentiable trajectory `z(t)` with `z'(t) = x(t)` and Pontryagin costate `p(t)`
satisfying `p'(t) = -(uᵀ x(t)) ∇g(z(t))`, the switching score `s_i(t) = p_i(t) + u_i g(z(t))` has
derivative `s'_i(t) = ∑_j x_j(t) (u_i ∂_j g(z(t)) - u_j ∂_i g(z(t)))`. -/
theorem pontryagin_switching_score_deriv {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (u : ι → ℝ) (v : κ → ℝ) {z p x : ℝ → ι → ℝ} {t : ℝ}
    (hz : HasDerivAt z (x t) t)
    (hp : HasDerivAt p (-(u ⬝ᵥ x t) • gradRankOneField η B h₀ v (z t)) t) (i : ι) :
    HasDerivAt (fun s ↦ p s i + u i * rankOneField η B h₀ v (z s))
      (∑ j : ι, x t j *
        (u i * gradRankOneField η B h₀ v (z t) j -
          u j * gradRankOneField η B h₀ v (z t) i)) t := by
  have hpi : HasDerivAt (fun s ↦ p s i) (-(u ⬝ᵥ x t) * gradRankOneField η B h₀ v (z t) i) t := by
    simpa only [Pi.smul_apply, smul_eq_mul] using (hasDerivAt_pi.1 hp i)
  have hg : HasDerivAt (fun s ↦ rankOneField η B h₀ v (z s))
      (x t ⬝ᵥ gradRankOneField η B h₀ v (z t)) t := by
    simpa only [Function.comp_def, dotCLM_apply] using
      (hasFDerivAt_rankOneField η B h₀ v (z t)).comp_hasDerivAt t hz
  have hsum := hpi.add (hg.const_mul (u i))
  convert hsum using 1
  simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, neg_mul, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

end ControlFormulations

section WeakLearningExpansion

/-- Uniform distribution `ȳ = (1 / m) 1` (`app:small-eta`, `main.tex:1119`). -/
noncomputable def uniformStrategy (κ : Type*) [Fintype κ] : κ → ℝ :=
  fun _ ↦ (Fintype.card κ : ℝ)⁻¹

/-- Softmax covariance matrix at `h = 0`: `C₀ = diag(ȳ) - ȳ ȳᵀ` (`main.tex:1121`). -/
noncomputable def uniformCovMatrix (κ : Type*) [Fintype κ] [DecidableEq κ] : Matrix κ κ ℝ :=
  Matrix.diagonal (uniformStrategy κ) -
    Matrix.vecMulVec (uniformStrategy κ) (uniformStrategy κ)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Entrywise supremum norm `max_{i, j} |B i j|` of a finite real matrix. -/
noncomputable def matSupNorm (B : Matrix ι κ ℝ) : ℝ :=
  ‖(fun i j ↦ B i j : ι → κ → ℝ)‖

/-- Nonnegativity of `matSupNorm`. -/
theorem matSupNorm_nonneg (B : Matrix ι κ ℝ) : 0 ≤ matSupNorm B :=
  norm_nonneg _

/-- Entry bound `|B i j| ≤ matSupNorm B`. -/
theorem abs_entry_le_matSupNorm (B : Matrix ι κ ℝ) (i : ι) (j : κ) :
    |B i j| ≤ matSupNorm B :=
  (norm_le_pi_norm (B i) j).trans (norm_le_pi_norm (fun i j ↦ B i j : ι → κ → ℝ) i)

/-- Weak-learning linear sensitivity vector `w = B C₀ v` (`main.tex:1123`). -/
noncomputable def weakLearningVec [DecidableEq κ] (B : Matrix ι κ ℝ) (v : κ → ℝ) : ι → ℝ :=
  B *ᵥ (uniformCovMatrix κ *ᵥ v)

private theorem continuous_sum_fn_cd {α β : Type*} [TopologicalSpace α] (s : Finset β)
    (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert b s hbs ih =>
    have h1 : Continuous (f b) := hf b (Finset.mem_insert_self b s)
    have h2 : Continuous (fun a ↦ ∑ c ∈ s, f c a) :=
      ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    have h12 : Continuous (fun a ↦ f b a + ∑ c ∈ s, f c a) := h1.add h2
    simpa [Finset.sum_insert hbs] using h12

/-- **Appendix A.7 (`main.tex:1125-1128`)**:
explicit first-order Taylor expansion of `softmax η h` around `h = 0`:
`‖softmax η h - (ȳ + η C₀ h)‖ ≤ 3 η² ‖h‖²`. -/
theorem softmax_firstOrder_bound [Nonempty κ] [DecidableEq κ] (η : ℝ) (h : κ → ℝ) :
    ‖softmax η h - (uniformStrategy κ + η • (uniformCovMatrix κ *ᵥ h))‖ ≤
      3 * η ^ 2 * ‖h‖ ^ 2 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  set yBar := uniformStrategy κ
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have h0 : softmax η (0 : κ → ℝ) j = yBar j := softmax_zero η j
  have hC0j : (uniformCovMatrix κ *ᵥ h) j = yBar j * h j - yBar j * (h ⬝ᵥ yBar) := by
    rw [uniformCovMatrix, Matrix.sub_mulVec, Pi.sub_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc,
      ← Finset.mul_sum]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm (yBar k) (h k)
  let φ (s : ℝ) : ℝ := softmax η (s • h) j
  let φ' (s : ℝ) : ℝ := η * (softmax η (s • h) j * h j -
    softmax η (s • h) j * (h ⬝ᵥ softmax η (s • h)))
  have hφ_deriv (s : ℝ) : HasDerivAt φ (φ' s) s := by
    have hline : HasDerivAt (fun t : ℝ ↦ t • h) h s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const h
    simpa only [φ, φ', Function.comp_def, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
      dotCLM_apply, smul_eq_mul] using
      (hasFDerivAt_softmax_coord η (s • h) j).comp_hasDerivAt s hline
  have hφ'_cont : Continuous φ' := by
    have hsm : Continuous (fun s : ℝ ↦ softmax η (s • h)) :=
      (continuous_softmax η).comp (continuous_id.smul continuous_const)
    have hdot : Continuous (fun s : ℝ ↦ h ⬝ᵥ softmax η (s • h)) := by
      simp only [dotProduct]
      exact continuous_sum_fn_cd Finset.univ _ fun k _ ↦
        continuous_const.mul ((continuous_apply k).comp hsm)
    have hj := (continuous_apply j).comp hsm
    exact continuous_const.mul ((hj.mul continuous_const).sub (hj.mul hdot))
  have hftc : φ 1 - φ 0 = ∫ s in (0 : ℝ)..1, φ' s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hφ_deriv s)
      (hφ'_cont.intervalIntegrable 0 1)).symm
  have hφ'0 : φ' 0 = η * (uniformCovMatrix κ *ᵥ h) j := by
    have hsm0 : softmax η ((0 : ℝ) • h) = yBar := by
      funext k; simp [yBar, uniformStrategy]
    rw [hC0j]
    simp only [φ', hsm0]
  have hdiff_eq : softmax η h j - (yBar j + η * (uniformCovMatrix κ *ᵥ h) j) =
      ∫ s in (0 : ℝ)..1, (φ' s - φ' 0) := by
    have h1 : φ 1 = softmax η h j := by simp [φ]
    have h2 : φ 0 = yBar j := by simp [φ, h0]
    rw [intervalIntegral.integral_sub (hφ'_cont.intervalIntegrable 0 1) intervalIntegrable_const,
      ← hftc, h1, h2, intervalIntegral.integral_const, sub_zero, one_smul, hφ'0]
    ring
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  rw [hdiff_eq]
  have hpt_bound : ∀ s ∈ Icc (0 : ℝ) 1, |φ' s - φ' 0| ≤ 6 * η ^ 2 * ‖h‖ ^ 2 * s := by
    intro s hs
    have hsm0 : softmax η ((0 : ℝ) • h) = yBar := by
      funext k; simp [yBar, uniformStrategy]
    set ys := softmax η (s • h)
    have hlip_nn : 0 ≤ 2 * |η| * (s * ‖h‖) :=
      mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg η)) (mul_nonneg hs.1 (norm_nonneg h))
    have hlip : ∀ k : κ, |ys k - yBar k| ≤ 2 * |η| * (s * ‖h‖) := fun k ↦ by
      have hd := (lipschitzWith_softmax (κ := κ) η).dist_le_mul (s • h) 0
      rw [Real.coe_toNNReal _ (by positivity)] at hd
      have hk : |ys k - yBar k| ≤ dist ys (softmax η 0) := by
        rw [← Real.dist_eq]
        simpa only [← hsm0, zero_smul] using dist_le_pi_dist ys (softmax η 0) k
      have hnorm : dist (s • h) (0 : κ → ℝ) = s * ‖h‖ := by
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact hk.trans (hnorm ▸ hd)
    have hdot_ys : |h ⬝ᵥ ys| ≤ ‖h‖ := by
      calc |∑ k : κ, h k * ys k|
          ≤ ∑ k : κ, |h k * ys k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : κ, ‖h‖ * ys k := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul, abs_of_nonneg (softmax_nonneg η _ k)]
            exact mul_le_mul_of_nonneg_right (norm_le_pi_norm h k) (softmax_nonneg η _ k)
        _ = ‖h‖ := by rw [← Finset.mul_sum, sum_softmax, mul_one]
    have hdot_diff : |h ⬝ᵥ ys - h ⬝ᵥ yBar| ≤ (Fintype.card κ : ℝ) * (2 * |η| * s * ‖h‖ ^ 2) := by
      rw [← dotProduct_sub]
      calc |∑ k : κ, h k * (ys k - yBar k)|
          ≤ ∑ k : κ, |h k * (ys k - yBar k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : κ, 2 * |η| * s * ‖h‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]
            calc |h k| * |ys k - yBar k|
                ≤ ‖h‖ * (2 * |η| * (s * ‖h‖)) :=
                  mul_le_mul (norm_le_pi_norm h k) (hlip k) (abs_nonneg _) (norm_nonneg _)
              _ = 2 * |η| * s * ‖h‖ ^ 2 := by ring
        _ = (Fintype.card κ : ℝ) * (2 * |η| * s * ‖h‖ ^ 2) := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsplit : φ' s - φ' 0 =
        η * ((ys j - yBar j) * h j - (ys j - yBar j) * (h ⬝ᵥ ys) -
          yBar j * (h ⬝ᵥ ys - h ⬝ᵥ yBar)) := by
      simp only [φ', hsm0, ys]; ring
    rw [hsplit, abs_mul]
    have ht1 : |(ys j - yBar j) * h j| ≤ 2 * |η| * s * ‖h‖ ^ 2 := by
      rw [abs_mul]
      calc |ys j - yBar j| * |h j|
          ≤ (2 * |η| * (s * ‖h‖)) * ‖h‖ :=
            mul_le_mul (hlip j) (norm_le_pi_norm h j) (abs_nonneg _) hlip_nn
        _ = 2 * |η| * s * ‖h‖ ^ 2 := by ring
    have ht2 : |(ys j - yBar j) * (h ⬝ᵥ ys)| ≤ 2 * |η| * s * ‖h‖ ^ 2 := by
      rw [abs_mul]
      calc |ys j - yBar j| * |h ⬝ᵥ ys|
          ≤ (2 * |η| * (s * ‖h‖)) * ‖h‖ :=
            mul_le_mul (hlip j) hdot_ys (abs_nonneg _) hlip_nn
        _ = 2 * |η| * s * ‖h‖ ^ 2 := by ring
    have ht3 : |yBar j * (h ⬝ᵥ ys - h ⬝ᵥ yBar)| ≤ 2 * |η| * s * ‖h‖ ^ 2 := by
      rw [abs_mul]
      dsimp only [yBar, uniformStrategy]
      rw [abs_of_pos (inv_pos.2 hcard_pos)]
      calc (Fintype.card κ : ℝ)⁻¹ * |h ⬝ᵥ ys - h ⬝ᵥ yBar|
          ≤ (Fintype.card κ : ℝ)⁻¹ * ((Fintype.card κ : ℝ) * (2 * |η| * s * ‖h‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hdot_diff (inv_nonneg.2 hcard_pos.le)
        _ = 2 * |η| * s * ‖h‖ ^ 2 := by field_simp [hcard_pos.ne']
    have htri : |(ys j - yBar j) * h j - (ys j - yBar j) * (h ⬝ᵥ ys) -
          yBar j * (h ⬝ᵥ ys - h ⬝ᵥ yBar)| ≤ 6 * |η| * s * ‖h‖ ^ 2 := by
      have h1 := abs_sub ((ys j - yBar j) * h j - (ys j - yBar j) * (h ⬝ᵥ ys))
        (yBar j * (h ⬝ᵥ ys - h ⬝ᵥ yBar))
      have h2 := abs_sub ((ys j - yBar j) * h j) ((ys j - yBar j) * (h ⬝ᵥ ys))
      linarith
    calc |η| * |(ys j - yBar j) * h j - (ys j - yBar j) * (h ⬝ᵥ ys) -
            yBar j * (h ⬝ᵥ ys - h ⬝ᵥ yBar)|
        ≤ |η| * (6 * |η| * s * ‖h‖ ^ 2) := mul_le_mul_of_nonneg_left htri (abs_nonneg η)
      _ = 6 * (|η| ^ 2) * ‖h‖ ^ 2 * s := by ring
      _ = 6 * η ^ 2 * ‖h‖ ^ 2 * s := by rw [sq_abs]
  have hint_s : ∫ s in (0 : ℝ)..1, (6 * η ^ 2 * ‖h‖ ^ 2 * s) = 3 * η ^ 2 * ‖h‖ ^ 2 := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ 3 * η ^ 2 * ‖h‖ ^ 2 * r ^ 2)
          (6 * η ^ 2 * ‖h‖ ^ 2 * s) s := fun s _ ↦ by
      convert (hasDerivAt_pow 2 s).const_mul (3 * η ^ 2 * ‖h‖ ^ 2) using 1
      ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    simpa using h
  calc |∫ s in (0 : ℝ)..1, (φ' s - φ' 0)|
      ≤ ∫ s in (0 : ℝ)..1, |φ' s - φ' 0| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ s in (0 : ℝ)..1, (6 * η ^ 2 * ‖h‖ ^ 2 * s) :=
        intervalIntegral.integral_mono_on zero_le_one
          ((hφ'_cont.sub continuous_const).abs.intervalIntegrable 0 1)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1) hpt_bound
    _ = 3 * η ^ 2 * ‖h‖ ^ 2 := hint_s

/-- **Appendix A.7 (`main.tex:1125-1132`)**:
uniform weak-learning first-order Taylor expansion of `y(z)` and `g(z)` on `domD T` at `h⁰ = 0`. -/
theorem weakLearning_field_expansion [Nonempty κ] [DecidableEq κ] {T : ℝ} (hT : 0 ≤ T) (η : ℝ)
    (B : Matrix ι κ ℝ) (v : κ → ℝ) {z : ι → ℝ} (hz : z ∈ domD T) :
    ‖stateStrategy η B 0 z - (uniformStrategy κ + η • (uniformCovMatrix κ *ᵥ (Bᵀ *ᵥ z)))‖ ≤
        3 * η ^ 2 * (matSupNorm B) ^ 2 * T ^ 2 ∧
      |rankOneField η B 0 v z - (v ⬝ᵥ uniformStrategy κ + η * (weakLearningVec B v ⬝ᵥ z))| ≤
        3 * (∑ j : κ, |v j|) * η ^ 2 * (matSupNorm B) ^ 2 * T ^ 2 := by
  have hnorm_Bz : ‖Bᵀ *ᵥ z‖ ≤ matSupNorm B * T := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (matSupNorm_nonneg B) hT)]
    intro j
    rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    calc |∑ i : ι, Bᵀ j i * z i|
        ≤ ∑ i : ι, |B i j * z i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, matSupNorm B * z i := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg ((mem_domD_iff.1 hz).1 i)]
          exact mul_le_mul_of_nonneg_right (abs_entry_le_matSupNorm B i j) ((mem_domD_iff.1 hz).1 i)
      _ = matSupNorm B * ∑ i : ι, z i := by rw [← Finset.mul_sum]
      _ ≤ matSupNorm B * T := mul_le_mul_of_nonneg_left (mem_domD_iff.1 hz).2 (matSupNorm_nonneg B)
  have hy := softmax_firstOrder_bound η (Bᵀ *ᵥ z)
  have hsq : ‖Bᵀ *ᵥ z‖ ^ 2 ≤ (matSupNorm B) ^ 2 * T ^ 2 := by
    nlinarith [norm_nonneg (Bᵀ *ᵥ z), mul_nonneg (matSupNorm_nonneg B) hT]
  have hy_bound :
      ‖stateStrategy η B 0 z - (uniformStrategy κ + η • (uniformCovMatrix κ *ᵥ (Bᵀ *ᵥ z)))‖ ≤
        3 * η ^ 2 * (matSupNorm B) ^ 2 * T ^ 2 := by
    rw [stateStrategy_eq, zero_add]
    calc ‖softmax η (Bᵀ *ᵥ z) - (uniformStrategy κ + η • (uniformCovMatrix κ *ᵥ (Bᵀ *ᵥ z)))‖
        ≤ 3 * η ^ 2 * ‖Bᵀ *ᵥ z‖ ^ 2 := hy
      _ ≤ 3 * η ^ 2 * ((matSupNorm B) ^ 2 * T ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 3 * η ^ 2 * (matSupNorm B) ^ 2 * T ^ 2 := by ring
  refine ⟨hy_bound, ?_⟩
  have hC0_symm : (uniformCovMatrix κ)ᵀ = uniformCovMatrix κ := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp [uniformCovMatrix]
    · simp [uniformCovMatrix, Matrix.vecMulVec_apply, hjk, Ne.symm hjk, mul_comm]
  have hlin_eq : v ⬝ᵥ (uniformCovMatrix κ *ᵥ (Bᵀ *ᵥ z)) = weakLearningVec B v ⬝ᵥ z := by
    rw [weakLearningVec, dotProduct_comm (B *ᵥ _), Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hC0_symm, dotProduct_comm, Matrix.transpose_transpose]
  have hg_diff : rankOneField η B 0 v z -
      (v ⬝ᵥ uniformStrategy κ + η * (weakLearningVec B v ⬝ᵥ z)) =
      v ⬝ᵥ (stateStrategy η B 0 z -
        (uniformStrategy κ + η • (uniformCovMatrix κ *ᵥ (Bᵀ *ᵥ z)))) := by
    rw [rankOneField_eq, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hlin_eq]
  rw [hg_diff]
  calc |v ⬝ᵥ (stateStrategy η B 0 z -
          (uniformStrategy κ + η • (uniformCovMatrix κ *ᵥ (Bᵀ *ᵥ z))))|
      ≤ ∑ j : κ, |v j * (stateStrategy η B 0 z -
          (uniformStrategy κ + η • (uniformCovMatrix κ *ᵥ (Bᵀ *ᵥ z)))) j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : κ, |v j| * (3 * η ^ 2 * (matSupNorm B) ^ 2 * T ^ 2) := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ j).trans hy_bound) (abs_nonneg _)
    _ = 3 * (∑ j : κ, |v j|) * η ^ 2 * (matSupNorm B) ^ 2 * T ^ 2 := by rw [← Finset.sum_mul]; ring

/-- **Appendix A.7 (`eq:small-eta-order`, `main.tex:1133-1146`)**:
first-order path-integral expansion along a contiguous block schedule with ordering `π : Fin n ≃ ι`
and block lengths `q ∈ T Δ_ι`: the exact linear term equals
`(vᵀ ȳ)(uᵀ q) + (η / 2) ∑_i u_i w_i q_i² + η ∑_{r < s} w_{π r} u_{π s} q_{π r} q_{π s}`,
with explicit `O(η² (matSupNorm B)² ‖u‖ ‖v‖₁ T³)` remainder. -/
theorem weakLearning_block_order_expansion [Nonempty κ] [DecidableEq ι] [DecidableEq κ]
    {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (η : ℝ) (B : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ)
    (π : Fin n ≃ ι) {q : ι → ℝ} (hq : q ∈ scaledSimplex T) :
    let prefixZ (r : Fin n) : ι → ℝ :=
      ∑ k ∈ Finset.univ.filter (· < r), q (π k) • Pi.single (π k) 1
    let pathInt : ℝ :=
      ∑ r : Fin n, u (π r) * ∫ s in (0 : ℝ)..q (π r),
        rankOneField η B 0 v (prefixZ r + s • Pi.single (π r) 1)
    let w := weakLearningVec B v
    let approx : ℝ :=
      (v ⬝ᵥ uniformStrategy κ) * (u ⬝ᵥ q) +
        (η / 2) * (∑ i : ι, u i * w i * q i ^ 2) +
        η * ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·),
          w (π r) * u (π s) * q (π r) * q (π s)
    |pathInt - approx| ≤ 3 * (∑ j : κ, |v j|) * η ^ 2 * (matSupNorm B) ^ 2 * ‖u‖ * T ^ 3 := by
  intro prefixZ pathInt w approx
  have hq_nn : ∀ i, 0 ≤ q i := (mem_scaledSimplex_iff.1 hq).1
  have hq_sum : ∑ i : ι, q i = T := (mem_scaledSimplex_iff.1 hq).2
  have hpt_dom : ∀ (r : Fin n), ∀ s ∈ Icc (0 : ℝ) (q (π r)),
      prefixZ r + s • Pi.single (π r) (1 : ℝ) ∈ domD T := by
    intro r s hs
    refine mem_domD_iff.2 ⟨fun i ↦ ?_, ?_⟩
    · simp only [prefixZ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine add_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hq_nn (π k))
        (by by_cases h : i = π k <;> simp [h])) ?_
      exact mul_nonneg hs.1 (by by_cases h : i = π r <;> simp [h])
    · simp only [prefixZ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib]
      have h1 :
          ∑ i : ι, ∑ k ∈ Finset.univ.filter (· < r),
              q (π k) * (Pi.single (π k) (1 : ℝ) : ι → ℝ) i =
          ∑ k ∈ Finset.univ.filter (· < r), q (π k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ by
          simp [Pi.single_apply, mul_ite]
      have h2 : ∑ i : ι, s * (Pi.single (π r) (1 : ℝ) : ι → ℝ) i = s := by
        simp [Pi.single_apply, mul_ite]
      rw [h1, h2]
      have hr_not : r ∉ Finset.univ.filter (· < r) := by simp
      calc (∑ k ∈ Finset.univ.filter (· < r), q (π k)) + s
          ≤ (∑ k ∈ Finset.univ.filter (· < r), q (π k)) + q (π r) := by linarith [hs.2]
        _ = ∑ k ∈ insert r (Finset.univ.filter (· < r)), q (π k) := by
            rw [Finset.sum_insert hr_not, add_comm]
        _ ≤ ∑ k : Fin n, q (π k) :=
            Finset.sum_le_univ_sum_of_nonneg fun k ↦ hq_nn (π k)
        _ = ∑ i : ι, q i := Equiv.sum_comp π q
        _ = T := hq_sum
  have hlin_blk (r : Fin n) :
      u (π r) * ∫ s in (0 : ℝ)..q (π r),
          (v ⬝ᵥ uniformStrategy κ + η * (w ⬝ᵥ (prefixZ r + s • Pi.single (π r) 1))) =
        (v ⬝ᵥ uniformStrategy κ) * (u (π r) * q (π r)) +
          (η / 2) * (u (π r) * w (π r) * q (π r) ^ 2) +
          η * ∑ k ∈ Finset.univ.filter (· < r), w (π k) * u (π r) * q (π k) * q (π r) := by
    have hdot_p : w ⬝ᵥ prefixZ r = ∑ k ∈ Finset.univ.filter (· < r), w (π k) * q (π k) := by
      simp only [prefixZ, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ by
        simp [Pi.single_apply]
    have hpt_eq (s : ℝ) :
        v ⬝ᵥ uniformStrategy κ + η * (w ⬝ᵥ (prefixZ r + s • Pi.single (π r) 1)) =
          (v ⬝ᵥ uniformStrategy κ + η * (w ⬝ᵥ prefixZ r)) + (η * w (π r)) * s := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
      ring
    simp_rw [hpt_eq]
    have hint_lin :
        ∫ s in (0 : ℝ)..q (π r),
            ((v ⬝ᵥ uniformStrategy κ + η * (w ⬝ᵥ prefixZ r)) + (η * w (π r)) * s) =
          (v ⬝ᵥ uniformStrategy κ + η * (w ⬝ᵥ prefixZ r)) * q (π r) +
            (η * w (π r)) * (q (π r) ^ 2 / 2) := by
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) (q (π r)),
          HasDerivAt (fun t : ℝ ↦ (v ⬝ᵥ uniformStrategy κ + η * (w ⬝ᵥ prefixZ r)) * t +
              (η * w (π r)) * (t ^ 2 / 2))
            ((v ⬝ᵥ uniformStrategy κ + η * (w ⬝ᵥ prefixZ r)) + (η * w (π r)) * s) s := fun s _ ↦ by
        have h1 := (hasDerivAt_id' s).const_mul (v ⬝ᵥ uniformStrategy κ + η * (w ⬝ᵥ prefixZ r))
        have h2 := ((hasDerivAt_pow 2 s).div_const 2).const_mul (η * w (π r))
        convert h1.add h2 using 1
        ring
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 _)
      simpa using h
    rw [hint_lin, hdot_p]
    have hsum_eq :
        u (π r) * (η * (∑ k ∈ Finset.univ.filter (· < r), w (π k) * q (π k)) * q (π r)) =
        η * ∑ k ∈ Finset.univ.filter (· < r), w (π k) * u (π r) * q (π k) * q (π r) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith [hsum_eq]
  have happrox_eq : approx = ∑ r : Fin n,
      u (π r) * ∫ s in (0 : ℝ)..q (π r),
        (v ⬝ᵥ uniformStrategy κ + η * (w ⬝ᵥ (prefixZ r + s • Pi.single (π r) 1))) := by
    simp_rw [hlin_blk, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ r : Fin n, u (π r) * q (π r) = u ⬝ᵥ q := by
      simpa only [dotProduct] using Equiv.sum_comp π fun i ↦ u i * q i
    have h2 : ∑ r : Fin n, u (π r) * w (π r) * q (π r) ^ 2 = ∑ i : ι, u i * w i * q i ^ 2 :=
      Equiv.sum_comp π fun i ↦ u i * w i * q i ^ 2
    have h3 : (∑ r : Fin n, ∑ k ∈ Finset.univ.filter (· < r),
          w (π k) * u (π r) * q (π k) * q (π r)) =
        ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (r < ·),
          w (π r) * u (π s) * q (π r) * q (π s) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [h1, h2, h3]
  set C : ℝ := 3 * (∑ j : κ, |v j|) * η ^ 2 * (matSupNorm B) ^ 2 * T ^ 2
  rw [happrox_eq]
  simp only [pathInt, ← Finset.sum_sub_distrib]
  calc |∑ r : Fin n, (u (π r) * (∫ s in (0 : ℝ)..q (π r),
            rankOneField η B 0 v (prefixZ r + s • Pi.single (π r) 1)) -
          u (π r) * (∫ s in (0 : ℝ)..q (π r),
            (v ⬝ᵥ uniformStrategy κ + η * (w ⬝ᵥ (prefixZ r + s • Pi.single (π r) 1)))))|
      ≤ ∑ r : Fin n, |u (π r) * (∫ s in (0 : ℝ)..q (π r),
            rankOneField η B 0 v (prefixZ r + s • Pi.single (π r) 1)) -
          u (π r) * (∫ s in (0 : ℝ)..q (π r),
            (v ⬝ᵥ uniformStrategy κ + η * (w ⬝ᵥ (prefixZ r + s • Pi.single (π r) 1))))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin n, ‖u‖ * (C * q (π r)) := Finset.sum_le_sum fun r _ ↦ by
        rw [← mul_sub, abs_mul]
        have hcont1 : Continuous (fun s : ℝ ↦
            rankOneField η B 0 v (prefixZ r + s • Pi.single (π r) 1)) :=
          (continuous_rankOneField η B 0 v).comp
            (continuous_const.add (continuous_id.smul continuous_const))
        have hcont2 : Continuous (fun s : ℝ ↦
            v ⬝ᵥ uniformStrategy κ + η * (w ⬝ᵥ (prefixZ r + s • Pi.single (π r) 1))) := by
          have hdot_c : Continuous (fun z : ι → ℝ ↦ w ⬝ᵥ z) := by
            simp only [dotProduct]
            exact continuous_sum_fn_cd Finset.univ _ fun i _ ↦
              continuous_const.mul (continuous_apply i)
          exact continuous_const.add (continuous_const.mul (hdot_c.comp
            (continuous_const.add (continuous_id.smul continuous_const))))
        rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 _)
          (hcont2.intervalIntegrable 0 _)]
        have hint_le : |∫ s in (0 : ℝ)..q (π r),
            (rankOneField η B 0 v (prefixZ r + s • Pi.single (π r) 1) -
              (v ⬝ᵥ uniformStrategy κ + η * (w ⬝ᵥ (prefixZ r + s • Pi.single (π r) 1))))| ≤
            C * q (π r) := by
          have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := C) fun s hs ↦ by
            rw [uIoc_of_le (hq_nn (π r))] at hs
            rw [Real.norm_eq_abs]
            exact (weakLearning_field_expansion hT η B v
              (hpt_dom r s ⟨hs.1.le, hs.2⟩)).2
          simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg (hq_nn (π r))] using h
        exact mul_le_mul (norm_le_pi_norm u (π r)) hint_le (abs_nonneg _) (norm_nonneg u)
    _ = ‖u‖ * (C * ∑ r : Fin n, q (π r)) := by simp_rw [← Finset.mul_sum]
    _ = 3 * (∑ j : κ, |v j|) * η ^ 2 * (matSupNorm B) ^ 2 * ‖u‖ * T ^ 3 := by
        rw [Equiv.sum_comp π q, hq_sum]
        simp only [C]
        ring

end WeakLearningExpansion

section DiscreteMWU

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Discrete-time MWU cumulative payoff state `h_{t+1} = h_t + Bᵀ x_t` (`app:discrete`,
`main.tex:1151-1156`). -/
def discreteState (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (x : ℕ → ι → ℝ) : ℕ → κ → ℝ
  | 0 => h₀
  | t + 1 => discreteState B h₀ x t + Bᵀ *ᵥ x t

/-- Discrete-time MWU learner strategy `y_t = softmax_η(h_t)` (`main.tex:1155`). -/
noncomputable def discreteStrategy (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (x : ℕ → ι → ℝ)
    (t : ℕ) : κ → ℝ :=
  softmax η (discreteState B h₀ x t)

/-- Bregman divergence of `Φ_η`: `D_{Φ_η}(h', h) = Φ_η(h') - Φ_η(h) - (h' - h)ᵀ ∇Φ_η(h)`
(`main.tex:1158-1161`). -/
noncomputable def bregmanLogPartition (η : ℝ) (h' h : κ → ℝ) : ℝ :=
  logPartition η h' - logPartition η h - (h' - h) ⬝ᵥ softmax η h

/-- Kullback–Leibler divergence `KL(p ‖ q) = ∑_j p_j log (p_j / q_j)` on a finite action set
(`main.tex:1166`). -/
noncomputable def discreteKL (p q : κ → ℝ) : ℝ :=
  ∑ j : κ, p j * Real.log (p j / q j)

omit [Fintype κ] in
/-- Initial state of `discreteState`. -/
theorem discreteState_zero (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (x : ℕ → ι → ℝ) :
    discreteState B h₀ x 0 = h₀ := by
  rw [discreteState]

omit [Fintype κ] in
/-- Step recurrence of `discreteState`. -/
theorem discreteState_succ (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (x : ℕ → ι → ℝ) (t : ℕ) :
    discreteState B h₀ x (t + 1) = discreteState B h₀ x t + Bᵀ *ᵥ x t := by
  rw [discreteState]

/-- Equation lemma for `discreteStrategy`. -/
theorem discreteStrategy_eq (η : ℝ) (B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (x : ℕ → ι → ℝ) (t : ℕ) :
    discreteStrategy η B h₀ x t = softmax η (discreteState B h₀ x t) := by
  rw [discreteStrategy]

/-- Equation lemma for `bregmanLogPartition`. -/
theorem bregmanLogPartition_eq (η : ℝ) (h' h : κ → ℝ) :
    bregmanLogPartition η h' h =
      logPartition η h' - logPartition η h - (h' - h) ⬝ᵥ softmax η h := by
  rw [bregmanLogPartition]

/-- Equation lemma for `discreteKL`. -/
theorem discreteKL_eq (p q : κ → ℝ) :
    discreteKL p q = ∑ j : κ, p j * Real.log (p j / q j) := by
  rw [discreteKL]

/-- Bridge between `bregmanLogPartition` and `Cslib.GameTheory.PredictionMarket.bregmanDivergence`
for `lmsrCost η⁻¹`. -/
theorem bregmanLogPartition_eq_lmsrCost_bregman (η : ℝ) (h' h : κ → ℝ) :
    bregmanLogPartition η h' h =
      bregmanDivergence (lmsrCost η⁻¹) (lmsrPrice η⁻¹) h' h := by
  rw [bregmanLogPartition, bregmanDivergence_apply, logPartition_eq_lmsrCost,
    logPartition_eq_lmsrCost, softmax_eq_lmsrPrice]

/-- **Appendix A.8 (`main.tex:1163-1167`)**:
`D_{Φ_η}(h', h) = η⁻¹ KL(softmax_η(h) ‖ softmax_η(h'))`, derived directly from
`Cslib.GameTheory.PredictionMarket.lmsrCost_bregmanDivergence_eq`. -/
theorem discrete_bregman_eq_klDiv [Nonempty κ] {η : ℝ} (hη : 0 < η) (h' h : κ → ℝ) :
    bregmanLogPartition η h' h = η⁻¹ * discreteKL (softmax η h) (softmax η h') := by
  rw [bregmanLogPartition_eq_lmsrCost_bregman,
    lmsrCost_bregmanDivergence_eq (inv_pos.2 hη) h h']
  congr 1
  rw [discreteKL, ScoringRule.expectedScore_apply, ScoringRule.expectedScore_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [logScore_score, ← softmax_eq_lmsrPrice]
  rw [Real.log_div (softmax_pos η h j).ne' (softmax_pos η h' j).ne', mul_sub]

/-- Gibbs' inequality: `KL(p ‖ q) ≥ 0` for mixed strategies `p, q` with `q > 0`
(`main.tex:1180`). -/
theorem discreteKL_nonneg {p q : κ → ℝ} (hp : IsMixedStrategy p) (hq : IsMixedStrategy q)
    (hq_pos : ∀ j : κ, 0 < q j) : 0 ≤ discreteKL p q := by
  have hterm : ∀ j : κ, p j - q j ≤ p j * Real.log (p j / q j) := by
    intro j
    rcases eq_or_lt_of_le (hp.nonneg j) with hp0 | hp_pos
    · rw [← hp0]; simp [(hq_pos j).le]
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos j) hp_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hdiv : p j * (q j / p j - 1) = q j - p j := by field_simp [hp_pos.ne']
      have hinv : Real.log (q j / p j) = -Real.log (p j / q j) := by
        rw [Real.log_div (hq_pos j).ne' hp_pos.ne', Real.log_div hp_pos.ne' (hq_pos j).ne']
        ring
      rw [hdiv, hinv, mul_neg] at hmul
      linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  rw [Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self] at hsum
  exact hsum

/-- **Proposition (Discrete rank-one decomposition)** (`app:discrete`, `main.tex:1169-1179`):
for `A + B = u vᵀ`, `η > 0`, and any discrete optimizer sequence `x : ℕ → ι → ℝ`,
`∑_{t < T} x_tᵀ A y_t = Φ_η(h_0) - Φ_η(h_T) + ∑_{t < T} (uᵀ x_t)(vᵀ y_t)`
`+ η⁻¹ ∑_{t < T} KL(y_t ‖ y_{t+1})`. -/
theorem discrete_rankOne_decomposition [Nonempty κ] {η : ℝ} (hη : 0 < η)
    {A B : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} (hAB : IsRankOneFactorization A B u v)
    (h₀ : κ → ℝ) (x : ℕ → ι → ℝ) (T : ℕ) :
    let h := discreteState B h₀ x
    let y := discreteStrategy η B h₀ x
    (∑ t ∈ Finset.range T, x t ⬝ᵥ (A *ᵥ y t)) =
      logPartition η h₀ - logPartition η (h T) +
        (∑ t ∈ Finset.range T, (u ⬝ᵥ x t) * (v ⬝ᵥ y t)) +
        η⁻¹ * ∑ t ∈ Finset.range T, discreteKL (y t) (y (t + 1)) := by
  intro h y
  have hA : A = Matrix.vecMulVec u v - B := eq_sub_of_add_eq (isRankOneFactorization_iff.1 hAB)
  have hstep (t : ℕ) :
      x t ⬝ᵥ (A *ᵥ y t) =
        (logPartition η (h t) - logPartition η (h (t + 1))) +
          (u ⬝ᵥ x t) * (v ⬝ᵥ y t) +
          η⁻¹ * discreteKL (y t) (y (t + 1)) := by
    have hdiff_h : h (t + 1) - h t = Bᵀ *ᵥ x t := by
      simp [h, discreteState]
    have hBdot : x t ⬝ᵥ (B *ᵥ y t) = (h (t + 1) - h t) ⬝ᵥ y t := by
      rw [hdiff_h, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    have hbreg : x t ⬝ᵥ (B *ᵥ y t) =
        logPartition η (h (t + 1)) - logPartition η (h t) -
          bregmanLogPartition η (h (t + 1)) (h t) := by
      have hBdot' : x t ⬝ᵥ (B *ᵥ softmax η (h t)) = (h (t + 1) - h t) ⬝ᵥ softmax η (h t) := by
        simpa only [y, discreteStrategy] using hBdot
      simp only [bregmanLogPartition, y, discreteStrategy]
      linarith [hBdot']
    have hkl : bregmanLogPartition η (h (t + 1)) (h t) = η⁻¹ * discreteKL (y t) (y (t + 1)) :=
      discrete_bregman_eq_klDiv hη (h (t + 1)) (h t)
    rw [hA, Matrix.sub_mulVec, dotProduct_sub, dotProduct_vecMulVec_mulVec, hbreg, hkl]
    ring
  simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htele : ∑ t ∈ Finset.range T, (logPartition η (h t) - logPartition η (h (t + 1))) =
      logPartition η h₀ - logPartition η (h T) := by
    have hsub := Finset.sum_range_sub (fun t ↦ logPartition η (h t)) T
    have hneg : ∑ t ∈ Finset.range T, (logPartition η (h t) - logPartition η (h (t + 1))) =
        -(∑ t ∈ Finset.range T, (logPartition η (h (t + 1)) - logPartition η (h t))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hneg, hsub]
    simp only [h, discreteState]
    ring
  rw [htele]

end DiscreteMWU

end Papers.arxiv_2608_18067
