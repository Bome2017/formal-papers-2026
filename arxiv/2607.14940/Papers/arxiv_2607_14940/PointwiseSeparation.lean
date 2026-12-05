module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phevos Paschalidis, Constantinos
   Daskalakis, Devavrat Shah, "Causal Inference for Sequential Settings under Interference and
   Latent Confounding", arXiv:2607.14940 (v1), https://arxiv.org/abs/2607.14940. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14940.AuxConcentration

/-!
# Pointwise Random and Deterministic Separation of the Sequential MPLE Objective

Pointwise high-probability curvature and parameter-identifiability bounds for the sequential
maximum pseudo-likelihood objective `seqMpleObj` along a Markovian Dobrushin Ising trajectory in
Paschalidis, Daskalakis, and Shah (`arXiv:2607.14940v1`):

1. **Pointwise random separation**: combines the trajectory Taylor lower bound, conditional
   Hessian expectation lower bound, and self-normalized Bernstein martingale concentration to upper
   bound the probability that `seqMpleObj` fails to separate when `randDist` is large.
2. **External-field identifiability**: combines single-step spin anti-concentration, intervention
   excitability (`HasExcitableInterventions`), and sub-Gaussian martingale concentration of shifted
   external-field norms for `2 ≤ T`.
3. **Random-to-deterministic distance transfer**: splits into spatial-dominant and
   external-field-dominant parameter regimes to lower bound `randDist` by `detDist` with high
   probability for `2 ≤ T`.
4. **Pointwise deterministic separation**: synthesizes pointwise random separation with the
   random-to-deterministic distance transfer to obtain high-probability separation of `seqMpleObj`
   whenever `u₂ ^ 2 ≤ detDist`.

Both uniform Dobrushin-margin formulations (`|θStar.xi| ≤ α < 1`, yielding constants depending only
on `α` and `c_exc` for downstream uniform covering arguments) and fixed-model corollaries
(`_of_model`) are provided.

## Main declarations

- `Papers.«arxiv-2607.14940».pointwise_random_separation`,
  `Papers.«arxiv-2607.14940».pointwise_random_separation_of_model`
- `Papers.«arxiv-2607.14940».detDistH_mul_div_frobSq`,
  `Papers.«arxiv-2607.14940».extField_identifiability`,
  `Papers.«arxiv-2607.14940».extField_identifiability_of_model`
- `Papers.«arxiv-2607.14940».rand_to_det_separation`,
  `Papers.«arxiv-2607.14940».rand_to_det_separation_of_model`
- `Papers.«arxiv-2607.14940».pointwise_deterministic_separation`,
  `Papers.«arxiv-2607.14940».pointwise_deterministic_separation_of_model`

## Source correspondence (`arXiv:2607.14940v1`, `main_revised.tex`)

- Appendix B (`L863–880`, `L904–1038`): `\label{lem:pointwise_random}`
  (`pointwise_random_separation`, `pointwise_random_separation_of_model`).
- Appendix B.2 & Appendix C.2 (`L1095–1108`, `L1555–1679`): `\label{lem:ext_field_identifiability}`
  (`detDistH_mul_div_frobSq`, `extField_identifiability`, `extField_identifiability_of_model`).
- Appendix B.2 (`L1054–1061`, `L1111–1135`): `\label{lem:rand_to_det}` (`rand_to_det_separation`,
  `rand_to_det_separation_of_model`).
- Appendix B & Appendix B.2 (`L873–880`, `L1043–1083`): `\label{lem:pointwise_deterministic}`
  (`pointwise_deterministic_separation`, `pointwise_deterministic_separation_of_model`).
-/

public section

open Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2607_14940

/-! ### 1. Exponential, algebraic, and trajectory-reindexing helpers -/
section Helpers

private lemma isingSpin_sq (b : Bool) : isingSpin b ^ 2 = 1 := by
  cases b <;> simp [isingSpin_true, isingSpin_false]

private lemma exp_neg_le_half_of_one_le {B : ℝ} (hB : 1 ≤ B) :
    Real.exp (-B) ≤ (1 / 2 : ℝ) := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine (Real.exp_le_exp.mpr (by linarith : -B ≤ -1)).trans ?_
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) he1

private lemma exp_neg_five_mul_le_inv_thirty_two {B : ℝ} (hB : 1 ≤ B) :
    Real.exp (-5 * B) ≤ (1 / 32 : ℝ) := by
  have h1 : Real.exp (-B) ^ 5 ≤ (1 / 2 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_le_half_of_one_le hB) 5
  rw [← Real.exp_nat_mul, show ((5 : ℕ) : ℝ) * -B = -5 * B by push_cast; ring] at h1
  exact h1.trans_eq (by norm_num)

private lemma exp_neg_three_mul_le_inv_eight {B : ℝ} (hB : 1 ≤ B) :
    Real.exp (-3 * B) ≤ (1 / 8 : ℝ) := by
  have h1 : Real.exp (-B) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_le_half_of_one_le hB) 3
  rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * -B = -3 * B by push_cast; ring] at h1
  exact h1.trans_eq (by norm_num)

private lemma exp_neg_le_const_mul_exp_neg_local {γ c₀ B : ℝ} (hγ : 0 < γ) (hB : 1 ≤ B) :
    Real.exp (-(c₀ + max 0 (-Real.log γ)) * B) ≤ γ * Real.exp (-c₀ * B) := by
  set m : ℝ := max 0 (-Real.log γ)
  have hlog : -m * B ≤ Real.log γ := by
    nlinarith [le_max_left 0 (-Real.log γ), le_max_right 0 (-Real.log γ)]
  exact (by rw [← Real.exp_add]; congr 1; ring :
    Real.exp (-(c₀ + m) * B) = Real.exp (-m * B) * Real.exp (-c₀ * B)).trans_le
    ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hlog) (Real.exp_pos _).le).trans_eq
      (by rw [Real.exp_log hγ]))

private lemma sq_le_exp_two_mul_of_nonneg {B : ℝ} (hB : 0 ≤ B) :
    B ^ 2 ≤ Real.exp (2 * B) := by
  have h1 : B ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
  exact (pow_le_pow_left₀ hB h1 2).trans_eq
    (by rw [← Real.exp_nat_mul]; push_cast; ring_nf)

private lemma log_two_le_log_mul_of_le {N T : ℕ} (hN : 2 ≤ N) (hT : 1 ≤ T) :
    Real.log 2 ≤ Real.log ((N : ℝ) * (T : ℝ)) :=
  Real.log_le_log (by norm_num) (by exact_mod_cast (by nlinarith : 2 ≤ N * T))

private lemma detDistH_nonneg {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θStar θ : ModelParam N T) : 0 ≤ detDistH Γ θStar θ := by
  rw [detDistH_def]
  refine mul_nonneg (mul_nonneg (Nat.cast_nonneg T) (matrixFrobSq_nonneg Γ)) ?_
  exact add_nonneg (add_nonneg (div_nonneg (matrixFrobSq_nonneg _) (by positivity))
    (sq_nonneg _)) (sq_nonneg _)

private lemma detDistXi_nonneg {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θStar θ : ModelParam N T) : 0 ≤ detDistXi Γ θStar θ := by
  rw [detDistXi_def]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg T) (matrixFrobSq_nonneg Γ)) (sq_nonneg _)

private lemma detDist_nonneg {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θStar θ : ModelParam N T) : 0 ≤ detDist Γ θStar θ := by
  rw [detDist_eq_detDistH_add_detDistXi]
  exact add_nonneg (detDistH_nonneg Γ θStar θ) (detDistXi_nonneg Γ θStar θ)

private lemma sum_prevState_eq_zero_add_sum_shift {T : ℕ} {S : Type*} (hT : 1 ≤ T)
    (L : Fin T → S → ℝ) (x0 : S) (x : Fin T → S) :
    ∑ t : Fin T, L t (prevState x0 x t) =
      L ⟨0, by omega⟩ x0 +
        ∑ s : Fin T, if hs : s.val + 1 < T then L ⟨s.val + 1, hs⟩ (x s) else 0 := by
  cases T with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_succ, prevState_zero, Fin.sum_univ_castSucc]
    have hlast : (if hs : (Fin.last m).val + 1 < m + 1 then
        L ⟨(Fin.last m).val + 1, hs⟩ (x (Fin.last m)) else 0) = 0 := by simp
    rw [hlast, add_zero]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun s _ ↦ ?_)
    rw [prevState_succ]
    have hs_lt : (s.castSucc).val + 1 < m + 1 := by simp [Fin.val_castSucc]
    rw [dite_eq_left_of_eq_true (eq_true hs_lt)]
    rfl

private lemma sum_zero_add_sum_dite_succ_lt {T : ℕ} (hT : 1 ≤ T) (g : Fin T → ℝ) :
    g ⟨0, by omega⟩ + (∑ s : Fin T, if hs : s.val + 1 < T then g ⟨s.val + 1, hs⟩ else 0) =
      ∑ t : Fin T, g t :=
  (sum_prevState_eq_zero_add_sum_shift hT (fun t (_ : Unit) ↦ g t) () (fun _ ↦ ())).symm

private lemma sum_dite_succ_lt_const {T : ℕ} (hT : 1 ≤ T) (c : ℝ) :
    (∑ s : Fin T, if _hs : s.val + 1 < T then c else 0) = ((T : ℝ) - 1) * c := by
  have h1 := sum_zero_add_sum_dite_succ_lt hT (fun _ ↦ c)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  linarith

private lemma sum_dite_succ_lt_add {T : ℕ} (f₁ f₂ : ∀ s : Fin T, s.val + 1 < T → ℝ) :
    (∑ s : Fin T, if hs : s.val + 1 < T then (f₁ s hs + f₂ s hs) else 0) =
      (∑ s : Fin T, if hs : s.val + 1 < T then f₁ s hs else 0) +
        (∑ s : Fin T, if hs : s.val + 1 < T then f₂ s hs else 0) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp

private lemma sum_dite_succ_lt_le {T : ℕ} {f₁ f₂ : ∀ s : Fin T, s.val + 1 < T → ℝ}
    (hle : ∀ s hs, f₁ s hs ≤ f₂ s hs) :
    (∑ s : Fin T, if hs : s.val + 1 < T then f₁ s hs else 0) ≤
      ∑ s : Fin T, if hs : s.val + 1 < T then f₂ s hs else 0 :=
  Finset.sum_le_sum fun s _ ↦ by
    split_ifs with hs
    · exact hle s hs
    · exact le_rfl

private lemma sum_dite_succ_lt_le_sum_of_nonneg {T : ℕ} (hT : 1 ≤ T) {g : Fin T → ℝ}
    (hg : ∀ t, 0 ≤ g t) :
    (∑ s : Fin T, if hs : s.val + 1 < T then g ⟨s.val + 1, hs⟩ else 0) ≤
      ∑ t : Fin T, g t := by
  have h1 := sum_zero_add_sum_dite_succ_lt hT g
  linarith [hg ⟨0, by omega⟩]

end Helpers

/-! ### 2. Pointwise random separation (Lemma 1) -/
section PointwiseRandom

/-- Uniform Dobrushin-margin pointwise random separation bound: for any `0 ≤ α < 1`, there exist
constants `c₁, C₁ > 0` depending only on `α` such that for every `1 ≤ T`, bounded-interaction true
model `(Γ, θStar, B)` with `|θStar.xi| ≤ α`, `θStar, θ ∈ paramSpace N T k B`, and `u₁ > 0`, the
trajectory probability that `seqMpleObj Γ θ z x0 x < seqMpleObj Γ θStar z x0 x + exp(-c₁ B) u₁²`
while `u₁² ≤ randDist Γ θStar θ z x0 x` is at most `C₁ log(N T) exp(-exp(-c₁ B) u₁²)`. -/
theorem pointwise_random_separation {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ c₁ > 0, ∃ C₁ > 0,
      ∀ {N T k : ℕ}, 1 ≤ T → ∀ (Γ : Matrix (Fin N) (Fin N) ℝ)
        (θStar θ : ModelParam N T) (B : ℝ) (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool),
        HasBoundedInteraction Γ θStar B → |θStar.xi| ≤ α →
        θStar ∈ paramSpace N T k B → θ ∈ paramSpace N T k B →
        ∀ u₁ : ℝ, 0 < u₁ →
          finProb (trajProb Γ θStar z x0)
            {x | seqMpleObj Γ θ z x0 x <
                seqMpleObj Γ θStar z x0 x + Real.exp (-c₁ * B) * u₁ ^ 2 ∧
              u₁ ^ 2 ≤ randDist Γ θStar θ z x0 x} ≤
            C₁ * Real.log ((N : ℝ) * (T : ℝ)) * Real.exp (-Real.exp (-c₁ * B) * u₁ ^ 2) := by
  obtain ⟨c₄, hc₄, hmean⟩ := sum_condExpect_score_add_hessian_ge_randDist hα0 hα1
  obtain ⟨c₅, hc₅, c₅', hc₅', C₅, hC₅, hconc⟩ := martingale_conc_score_add_hessian hα0 hα1
  let m₅ : ℝ := max 0 (-Real.log (c₅' / 4))
  let c₁ : ℝ := max (c₄ + 1) (2 * (c₄ + c₅) + m₅)
  have hc₁ : 0 < c₁ := lt_max_of_lt_left (by positivity)
  refine ⟨c₁, hc₁, C₅, hC₅, ?_⟩
  intro N T k hT Γ θStar θ B z x0 hBound hxi hθStar hθ u₁ hu₁
  rcases (hasBoundedInteraction_iff Γ θStar B).mp hBound with
    ⟨hΓ_symm, hΓ_diag, hΓ_inf, hB1, _⟩
  have hN2 : 2 ≤ N := two_le_of_diag_zero_of_infNorm_eq_one hΓ_diag hΓ_inf
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) * (T : ℝ)) :=
    le_trans (Real.log_pos (by norm_num)).le (log_two_le_log_mul_of_le hN2 hT)
  let u₅ : ℝ := Real.exp (-(c₄ + c₅) * B) * u₁ / 2
  have hu₅_nn : 0 ≤ u₅ := by positivity
  let G : Set (Fin T → Fin N → Bool) :=
    {x | |∑ t : Fin T,
        (scoreTerm Γ θStar θ z t (prevState x0 x t) (x t) +
          hessianLower Γ θStar θ B z t (prevState x0 x t) (x t) -
          ∑ xCurr : Fin N → Bool, stepProb Γ θStar z t (prevState x0 x t) xCurr *
            (scoreTerm Γ θStar θ z t (prevState x0 x t) xCurr +
              hessianLower Γ θStar θ B z t (prevState x0 x t) xCurr))| ≤
      Real.exp (c₅ * B) * max (u₅ * Real.sqrt (randDist Γ θStar θ z x0 x)) (u₅ ^ 2)}
  let E_bad : Set (Fin T → Fin N → Bool) :=
    {x | seqMpleObj Γ θ z x0 x < seqMpleObj Γ θStar z x0 x + Real.exp (-c₁ * B) * u₁ ^ 2 ∧
      u₁ ^ 2 ≤ randDist Γ θStar θ z x0 x}
  have hc₁_sep : Real.exp (-c₁ * B) ≤ (1 / 2 : ℝ) * Real.exp (-c₄ * B) := by
    have hle : -c₁ * B ≤ -(c₄ + 1) * B := by nlinarith [le_max_left (c₄ + 1) (2 * (c₄ + c₅) + m₅)]
    refine (Real.exp_le_exp.mpr hle).trans ?_
    rw [show -(c₄ + 1) * B = -B + -c₄ * B by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (exp_neg_le_half_of_one_le hB1) (Real.exp_pos _).le
  have hsub : E_bad ⊆ Gᶜ := fun x ⟨hobj_lt, hu_le_r⟩ hxG ↦ by
    set r := randDist Γ θStar θ z x0 x
    have hr_nn : 0 ≤ r := le_trans (sq_nonneg u₁) hu_le_r
    have hu₁_le_sqrt : u₁ ≤ Real.sqrt r :=
      (Real.sqrt_sq hu₁.le).symm.trans_le (Real.sqrt_le_sqrt hu_le_r)
    have hmax1 : Real.exp (c₅ * B) * (u₅ * Real.sqrt r) ≤
        (1 / 2 : ℝ) * Real.exp (-c₄ * B) * r := by
      have hrew : Real.exp (c₅ * B) * (u₅ * Real.sqrt r) =
          (1 / 2 : ℝ) * Real.exp (-c₄ * B) * (u₁ * Real.sqrt r) := by
        dsimp only [u₅]
        rw [show Real.exp (c₅ * B) * (Real.exp (-(c₄ + c₅) * B) * u₁ / 2 * Real.sqrt r) =
            (1 / 2 : ℝ) * (Real.exp (c₅ * B) * Real.exp (-(c₄ + c₅) * B)) *
              (u₁ * Real.sqrt r) by ring,
          ← Real.exp_add, show c₅ * B + -(c₄ + c₅) * B = -c₄ * B by ring]
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (mul_le_mul_of_nonneg_right hu₁_le_sqrt (Real.sqrt_nonneg r)).trans_eq
        (Real.mul_self_sqrt hr_nn)
    have hmax2 : Real.exp (c₅ * B) * u₅ ^ 2 ≤ (1 / 2 : ℝ) * Real.exp (-c₄ * B) * r := by
      have hrew : Real.exp (c₅ * B) * u₅ ^ 2 =
          (1 / 4 : ℝ) * Real.exp (-(2 * c₄ + c₅) * B) * u₁ ^ 2 := by
        dsimp only [u₅]
        rw [div_pow, mul_pow, ← Real.exp_nat_mul]
        rw [show Real.exp (c₅ * B) *
              (Real.exp (((2 : ℕ) : ℝ) * (-(c₄ + c₅) * B)) * u₁ ^ 2 / 2 ^ 2) =
            (1 / 4 : ℝ) * (Real.exp (c₅ * B) *
              Real.exp (((2 : ℕ) : ℝ) * (-(c₄ + c₅) * B))) * u₁ ^ 2 by ring,
          ← Real.exp_add]
        congr 2; push_cast; ring
      rw [hrew]
      have hexp_le : Real.exp (-(2 * c₄ + c₅) * B) ≤ Real.exp (-c₄ * B) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h1 : (1 / 4 : ℝ) * Real.exp (-(2 * c₄ + c₅) * B) ≤
          (1 / 2 : ℝ) * Real.exp (-c₄ * B) := by
        nlinarith [Real.exp_pos (-(2 * c₄ + c₅) * B), Real.exp_pos (-c₄ * B)]
      exact mul_le_mul h1 hu_le_r (sq_nonneg u₁) (by positivity)
    have hdev_bound : Real.exp (c₅ * B) * max (u₅ * Real.sqrt r) (u₅ ^ 2) ≤
        (1 / 2 : ℝ) * Real.exp (-c₄ * B) * r := by
      rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
      exact max_le hmax1 hmax2
    have htay := seqMpleObj_sub_ge_sum_score_add_hessian hΓ_symm hΓ_diag hΓ_inf
      hθStar hθ z x0 x
    have hm := hmean Γ θStar θ B z x0 x hBound hxi
    have hdecomp : (∑ t : Fin T, scoreTerm Γ θStar θ z t (prevState x0 x t) (x t)) +
          (∑ t : Fin T, hessianLower Γ θStar θ B z t (prevState x0 x t) (x t)) =
        (∑ t : Fin T, ∑ xCurr : Fin N → Bool, stepProb Γ θStar z t (prevState x0 x t) xCurr *
            (scoreTerm Γ θStar θ z t (prevState x0 x t) xCurr +
              hessianLower Γ θStar θ B z t (prevState x0 x t) xCurr)) +
          ∑ t : Fin T, (scoreTerm Γ θStar θ z t (prevState x0 x t) (x t) +
            hessianLower Γ θStar θ B z t (prevState x0 x t) (x t) -
            ∑ xCurr : Fin N → Bool, stepProb Γ θStar z t (prevState x0 x t) xCurr *
              (scoreTerm Γ θStar θ z t (prevState x0 x t) xCurr +
                hessianLower Γ θStar θ B z t (prevState x0 x t) xCurr)) := by
      simp only [← Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    have hdev_ge := (neg_le_abs _).trans (hxG.trans hdev_bound)
    have hdiff_ge : (1 / 2 : ℝ) * Real.exp (-c₄ * B) * r ≤
        seqMpleObj Γ θ z x0 x - seqMpleObj Γ θStar z x0 x := by linarith
    have hsep_ge : Real.exp (-c₁ * B) * u₁ ^ 2 ≤ (1 / 2 : ℝ) * Real.exp (-c₄ * B) * r :=
      (mul_le_mul_of_nonneg_right hc₁_sep (sq_nonneg u₁)).trans
        (mul_le_mul_of_nonneg_left hu_le_r (by positivity))
    linarith
  have hprob_compl : finProb (trajProb Γ θStar z x0) Gᶜ ≤
      C₅ * Real.log ((N : ℝ) * (T : ℝ)) * Real.exp (-c₅' * u₅ ^ 2) := by
    have hc := hconc hT Γ θStar θ B z x0 hBound hxi hθStar hθ u₅ hu₅_nn
    linarith [finProb_compl (trajProb_sum_eq_one Γ θStar z x0) G]
  refine (finProb_mono (trajProb_nonneg Γ θStar z x0) hsub).trans (hprob_compl.trans ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hC₅.le hlog_nn)
  have hu₅_sq : c₅' * u₅ ^ 2 = (c₅' / 4) * Real.exp (-(2 * (c₄ + c₅)) * B) * u₁ ^ 2 := by
    dsimp only [u₅]
    rw [div_pow, mul_pow, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (-(c₄ + c₅) * B) = -(2 * (c₄ + c₅)) * B by push_cast; ring]
    ring
  have hc₁_tail : Real.exp (-c₁ * B) ≤ (c₅' / 4) * Real.exp (-(2 * (c₄ + c₅)) * B) := by
    have hle : -c₁ * B ≤ -(2 * (c₄ + c₅) + m₅) * B := by
      nlinarith [le_max_right (c₄ + 1) (2 * (c₄ + c₅) + m₅)]
    exact (Real.exp_le_exp.mpr hle).trans
      (exp_neg_le_const_mul_exp_neg_local (c₀ := 2 * (c₄ + c₅)) (by positivity) hB1)
  have hprod := mul_le_mul_of_nonneg_right hc₁_tail (sq_nonneg u₁)
  linarith [hu₅_sq, hprod]

/-- Fixed-model pointwise random separation bound under Assumptions 1 and 2 (`HasLowRankLatent`
and `HasBoundedInteraction`): constants `c₁, C₁ > 0` depend only on `|θStar.xi|` and hold
uniformly over all `θ ∈ paramSpace N T k B`, interventions `z`, initial states `x0`, and
`u₁ > 0`. -/
theorem pointwise_random_separation_of_model {N T k : ℕ} (hT : 1 ≤ T)
    {Γ : Matrix (Fin N) (Fin N) ℝ} {θStar : ModelParam N T} {B : ℝ}
    (hLow : HasLowRankLatent k θStar) (hBound : HasBoundedInteraction Γ θStar B) :
    ∃ c₁ > 0, ∃ C₁ > 0,
      ∀ (θ : ModelParam N T), θ ∈ paramSpace N T k B →
      ∀ (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) (u₁ : ℝ), 0 < u₁ →
        finProb (trajProb Γ θStar z x0)
          {x | seqMpleObj Γ θ z x0 x <
              seqMpleObj Γ θStar z x0 x + Real.exp (-c₁ * B) * u₁ ^ 2 ∧
            u₁ ^ 2 ≤ randDist Γ θStar θ z x0 x} ≤
          C₁ * Real.log ((N : ℝ) * (T : ℝ)) * Real.exp (-Real.exp (-c₁ * B) * u₁ ^ 2) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hsep⟩ :=
    pointwise_random_separation (abs_nonneg θStar.xi) hBound.2.2.2.2.1
  exact ⟨c₁, hc₁, C₁, hC₁, fun θ hθ z x0 u₁ hu₁ ↦
    hsep hT Γ θStar θ B z x0 hBound le_rfl (hBound.mem_paramSpace hLow) hθ u₁ hu₁⟩

end PointwiseRandom

/-! ### 3. External-field identifiability (Lemma 7) -/
section ExtFieldIdentifiability

/-- Exact scaling identity relating the unnormalized squared external-field parameter norm to
`detDistH Γ θStar θ` whenever `1 ≤ T` and `matrixInfNorm Γ = 1`. -/
theorem detDistH_mul_div_frobSq {N T : ℕ} (hT : 1 ≤ T) {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ_inf : matrixInfNorm Γ = 1) (θStar θ : ModelParam N T) :
    matrixFrobSq (θ.latents - θStar.latents) +
        (N : ℝ) * (T : ℝ) * ((θ.beta - θStar.beta) ^ 2 + (θ.eta - θStar.eta) ^ 2) =
      detDistH Γ θStar θ * ((N : ℝ) / matrixFrobSq Γ) := by
  have hFrob_pos : 0 < matrixFrobSq Γ := frobSq_pos_of_infNorm_eq_one hΓ_inf
  have hN_ne : (N : ℝ) ≠ 0 := by
    rintro h0
    have hN0 : N = 0 := Nat.cast_eq_zero.mp h0
    subst hN0
    simp [matrixFrobSq_def] at hFrob_pos
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [detDistH_def]
  field_simp [hFrob_pos.ne', hN_ne, hT_ne]
  ring

private lemma quad_spin_lower_of_mean_le_one {m₀ dη μ_i γ : ℝ}
    (hμ : μ_i ^ 2 ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (γ / 4) * (m₀ ^ 2 + dη ^ 2) ≤ (m₀ + dη * μ_i) ^ 2 + γ * dη ^ 2 := by
  have hm_sq : m₀ ^ 2 ≤ 2 * (m₀ + dη * μ_i) ^ 2 + 2 * dη ^ 2 := by
    have h1 : (dη * μ_i) ^ 2 ≤ dη ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg dη) hμ
    nlinarith [sq_nonneg ((m₀ + dη * μ_i) - dη * μ_i), sq_nonneg ((m₀ + dη * μ_i) + dη * μ_i)]
  nlinarith [sq_nonneg (m₀ + dη * μ_i), sq_nonneg dη]

private lemma stepProb_extField_sq_ge {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θStar θ : ModelParam N T} {γ : ℝ} {z : Fin T → Fin N → Bool}
    (hvar_step : ∀ (s : Fin T) (xPrev : Fin N → Bool) (a : Fin N → ℝ),
      γ * ∑ j : Fin N, a j ^ 2 ≤
        ∑ σ : Fin N → Bool,
            stepProb Γ θStar z s xPrev σ * (∑ j : Fin N, a j * isingSpin (σ j)) ^ 2 -
          (∑ σ : Fin N → Bool,
            stepProb Γ θStar z s xPrev σ * ∑ j : Fin N, a j * isingSpin (σ j)) ^ 2)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (s t' : Fin T) (xPrev : Fin N → Bool) :
    (γ / 4) * ((∑ i : Fin N, ((θ.latents i t' - θStar.latents i t') +
          (θ.beta - θStar.beta) * isingSpin (z t' i)) ^ 2) +
        (N : ℝ) * (θ.eta - θStar.eta) ^ 2) ≤
      ∑ σ : Fin N → Bool, stepProb Γ θStar z s xPrev σ *
        ∑ i : Fin N, (extField (θ.sub θStar) z t' σ i) ^ 2 := by
  set μ := stepProb Γ θStar z s xPrev
  have hμ_nn := stepProb_nonneg Γ θStar z s xPrev
  have hμ_sum := stepProb_sum_eq_one Γ θStar z s xPrev
  set dη : ℝ := θ.eta - θStar.eta
  let m : Fin N → ℝ := fun i ↦
    (θ.latents i t' - θStar.latents i t') + (θ.beta - θStar.beta) * isingSpin (z t' i)
  have hrhs : ∑ σ : Fin N → Bool, μ σ * ∑ i : Fin N, (extField (θ.sub θStar) z t' σ i) ^ 2 =
      ∑ i : Fin N, ∑ σ : Fin N → Bool, μ σ * (m i + dη * isingSpin (σ i)) ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun σ _ ↦ by congr 2
  have hlhs : (γ / 4) * ((∑ i : Fin N, m i ^ 2) + (N : ℝ) * dη ^ 2) =
      ∑ i : Fin N, (γ / 4) * (m i ^ 2 + dη ^ 2) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hrhs, hlhs]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let μ_i : ℝ := ∑ σ : Fin N → Bool, μ σ * isingSpin (σ i)
  have hμ_abs : |μ_i| ≤ 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun σ _ ↦ ?_).trans_eq hμ_sum
    rw [abs_mul, abs_of_nonneg (hμ_nn σ), abs_isingSpin, mul_one]
  have hμ_sq : μ_i ^ 2 ≤ 1 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg μ_i) hμ_abs 2
    rwa [sq_abs, one_pow] at h1
  have hv := hvar_step s xPrev (fun j ↦ if j = i then dη else 0)
  have ha_sq : (∑ j : Fin N, (if j = i then dη else 0) ^ 2) = dη ^ 2 := by
    simp [ite_pow]
  have ha_lin (σ : Fin N → Bool) :
      (∑ j : Fin N, (if j = i then dη else 0) * isingSpin (σ j)) = dη * isingSpin (σ i) := by
    simp
  simp_rw [ha_sq, ha_lin] at hv
  have hexpand : ∑ σ : Fin N → Bool, μ σ * (m i + dη * isingSpin (σ i)) ^ 2 -
        (m i + dη * μ_i) ^ 2 =
      ∑ σ : Fin N → Bool, μ σ * (dη * isingSpin (σ i)) ^ 2 -
        (∑ σ : Fin N → Bool, μ σ * (dη * isingSpin (σ i))) ^ 2 := by
    have hsum1 : ∑ σ : Fin N → Bool, μ σ * (m i + dη * isingSpin (σ i)) ^ 2 =
        m i ^ 2 * (∑ σ : Fin N → Bool, μ σ) +
          2 * m i * dη * μ_i + ∑ σ : Fin N → Bool, μ σ * (dη * isingSpin (σ i)) ^ 2 := by
      simp only [μ_i, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ ↦ by ring
    have hsum2 : ∑ σ : Fin N → Bool, μ σ * (dη * isingSpin (σ i)) = dη * μ_i := by
      simp only [μ_i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ by ring
    rw [hsum1, hμ_sum, mul_one, hsum2]
    ring
  dsimp only [μ] at hexpand ⊢
  linarith [hv, hexpand, quad_spin_lower_of_mean_le_one (m₀ := m i) (dη := dη) hμ_sq hγ0 hγ1]

private def shiftedExtFieldSq {N T : ℕ} (θStar θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (s : Fin T) (σ : Fin N → Bool) : ℝ :=
  if hs : s.val + 1 < T then
    ∑ i : Fin N, (extField (θ.sub θStar) z ⟨s.val + 1, hs⟩ σ i) ^ 2
  else 0

private noncomputable def condShiftedExtFieldSq {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θStar θ : ModelParam N T) (z : Fin T → Fin N → Bool) (s : Fin T)
    (xPrev : Fin N → Bool) : ℝ :=
  ∑ τ : Fin N → Bool, stepProb Γ θStar z s xPrev τ * shiftedExtFieldSq θStar θ z s τ

private noncomputable def centeredShiftedExtFieldSq {N T : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (θStar θ : ModelParam N T) (z : Fin T → Fin N → Bool) (s : Fin T)
    (xPrev σ : Fin N → Bool) : ℝ :=
  shiftedExtFieldSq θStar θ z s σ - condShiftedExtFieldSq Γ θStar θ z s xPrev

private def shiftedExtFieldVarProxy {N T : ℕ} (θStar θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (s : Fin T) (_xPrev : Fin N → Bool) : ℝ :=
  if hs : s.val + 1 < T then
    ∑ i : Fin N,
      (2 * (θ.eta - θStar.eta) *
        ((θ.latents i ⟨s.val + 1, hs⟩ - θStar.latents i ⟨s.val + 1, hs⟩) +
          (θ.beta - θStar.beta) * isingSpin (z ⟨s.val + 1, hs⟩ i))) ^ 2
  else 0

private lemma shiftedExtFieldSq_affine {N T : ℕ} (θStar θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) {s : Fin T} (hs : s.val + 1 < T) (σ : Fin N → Bool) :
    let m : Fin N → ℝ := fun i ↦
      (θ.latents i ⟨s.val + 1, hs⟩ - θStar.latents i ⟨s.val + 1, hs⟩) +
        (θ.beta - θStar.beta) * isingSpin (z ⟨s.val + 1, hs⟩ i)
    let dη : ℝ := θ.eta - θStar.eta
    shiftedExtFieldSq θStar θ z s σ =
      (∑ i : Fin N, (2 * dη * m i) * isingSpin (σ i)) +
        ∑ i : Fin N, (m i ^ 2 + dη ^ 2) := by
  intro m dη
  simp only [shiftedExtFieldSq, hs, ↓reduceDIte, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hext_eq : extField (θ.sub θStar) z ⟨s.val + 1, hs⟩ σ i =
      m i + dη * isingSpin (σ i) := rfl
  rw [hext_eq, add_sq, mul_pow, isingSpin_sq, mul_one]
  ring

private lemma stepProb_centeredShiftedExtFieldSq_mgf {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    {θStar θ : ModelParam N T} {B α : ℝ} (hα1 : α < 1)
    (hBound : HasBoundedInteraction Γ θStar B) (hxi : |θStar.xi| ≤ α)
    (z : Fin T → Fin N → Bool) (μ : ℝ) (s : Fin T) (xPrev : Fin N → Bool) :
    ∑ σ : Fin N → Bool, stepProb Γ θStar z s xPrev σ *
        Real.exp (μ * centeredShiftedExtFieldSq Γ θStar θ z s xPrev σ) ≤
      Real.exp (subgaussianMgfConst 2 ((1 - α) / 4) * μ ^ 2 *
        shiftedExtFieldVarProxy θStar θ z s xPrev) := by
  have hp_nn := stepProb_nonneg Γ θStar z s xPrev
  have hp_sum := stepProb_sum_eq_one Γ θStar z s xPrev
  have hD_mean : ∑ σ : Fin N → Bool,
      stepProb Γ θStar z s xPrev σ * centeredShiftedExtFieldSq Γ θStar θ z s xPrev σ = 0 := by
    simp only [centeredShiftedExtFieldSq, condShiftedExtFieldSq, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul, sub_self]
  have hA_nn : 0 ≤ shiftedExtFieldVarProxy θStar θ z s xPrev := by
    rw [shiftedExtFieldVarProxy]; split_ifs
    · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · exact le_rfl
  refine tail_to_mgf_subgaussian_of_nonneg (stepProb Γ θStar z s xPrev)
    (centeredShiftedExtFieldSq Γ θStar θ z s xPrev)
    (C := 2) (c := (1 - α) / 4) (A := shiftedExtFieldVarProxy θStar θ z s xPrev)
    μ hp_nn hp_sum hD_mean (by norm_num) (by linarith) hA_nn ?_ ?_
  · intro hA0 σ _
    by_cases hs : s.val + 1 < T
    · simp only [shiftedExtFieldVarProxy, hs, ↓reduceDIte] at hA0
      have ha0 : ∀ i : Fin N,
          2 * (θ.eta - θStar.eta) *
            ((θ.latents i ⟨s.val + 1, hs⟩ - θStar.latents i ⟨s.val + 1, hs⟩) +
              (θ.beta - θStar.beta) * isingSpin (z ⟨s.val + 1, hs⟩ i)) = 0 := fun i ↦
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          hA0 i (Finset.mem_univ i))
      have hconst (τ : Fin N → Bool) : shiftedExtFieldSq θStar θ z s τ =
          ∑ i : Fin N, (((θ.latents i ⟨s.val + 1, hs⟩ - θStar.latents i ⟨s.val + 1, hs⟩) +
            (θ.beta - θStar.beta) * isingSpin (z ⟨s.val + 1, hs⟩ i)) ^ 2 +
            (θ.eta - θStar.eta) ^ 2) := by
        rw [shiftedExtFieldSq_affine θStar θ z hs τ]
        simp [ha0]
      simp only [centeredShiftedExtFieldSq, condShiftedExtFieldSq, hconst,
        ← Finset.sum_mul, hp_sum, one_mul, sub_self]
    · simp [centeredShiftedExtFieldSq, condShiftedExtFieldSq, shiftedExtFieldSq, hs]
  · intro hA_pos w hw
    have hs : s.val + 1 < T := by
      by_contra hnot; simp [shiftedExtFieldVarProxy, hnot] at hA_pos
    let a : Fin N → ℝ := fun i ↦
      2 * (θ.eta - θStar.eta) *
        ((θ.latents i ⟨s.val + 1, hs⟩ - θStar.latents i ⟨s.val + 1, hs⟩) +
          (θ.beta - θStar.beta) * isingSpin (z ⟨s.val + 1, hs⟩ i))
    let b : ℝ := ∑ i : Fin N,
      (((θ.latents i ⟨s.val + 1, hs⟩ - θStar.latents i ⟨s.val + 1, hs⟩) +
        (θ.beta - θStar.beta) * isingSpin (z ⟨s.val + 1, hs⟩ i)) ^ 2 +
        (θ.eta - θStar.eta) ^ 2)
    have hA_eq : shiftedExtFieldVarProxy θStar θ z s xPrev = ∑ i : Fin N, a i ^ 2 := by
      simp [shiftedExtFieldVarProxy, hs, a]
    have ha_pos : 0 < ∑ i : Fin N, a i ^ 2 := hA_eq ▸ hA_pos
    have hfun : centeredShiftedExtFieldSq Γ θStar θ z s xPrev =
        fun σ ↦ (∑ i : Fin N, a i * isingSpin (σ i) + b) -
          ∑ τ : Fin N → Bool, stepProb Γ θStar z s xPrev τ *
            (∑ i : Fin N, a i * isingSpin (τ i) + b) := by
      funext σ
      simp only [centeredShiftedExtFieldSq, condShiftedExtFieldSq,
        shiftedExtFieldSq_affine θStar θ z hs, a, b]
    rw [hA_eq, hfun]
    exact stepProb_affine_concentration hα1 hBound hxi z s xPrev a b ha_pos hw

private lemma sum_shiftedExtFieldVarProxy_le {N T k : ℕ} (hT1 : 1 ≤ T)
    {θStar θ : ModelParam N T} {B : ℝ}
    (hetaStar : |θStar.eta| ≤ B) (hθ : θ ∈ paramSpace N T k B)
    (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) (x : Fin T → Fin N → Bool) :
    ∑ s : Fin T, shiftedExtFieldVarProxy θStar θ z s (prevState x0 x s) ≤
      32 * B ^ 2 * (matrixFrobSq (θ.latents - θStar.latents) +
        (N : ℝ) * (T : ℝ) * ((θ.beta - θStar.beta) ^ 2 + (θ.eta - θStar.eta) ^ 2)) := by
  set dη : ℝ := θ.eta - θStar.eta
  let m : Fin T → Fin N → ℝ := fun t i ↦
    (θ.latents i t - θStar.latents i t) + (θ.beta - θStar.beta) * isingSpin (z t i)
  have hdη_abs : |dη| ≤ 2 * B := by
    linarith [abs_sub θ.eta θStar.eta, (mem_paramSpace_iff.mp hθ).2.2.2.1, hetaStar]
  have hdη_sq : dη ^ 2 ≤ 4 * B ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg dη) hdη_abs 2
    rw [sq_abs] at h1; linarith
  have hsum_A_le_all :
      ∑ s : Fin T, shiftedExtFieldVarProxy θStar θ z s (prevState x0 x s) ≤
        4 * dη ^ 2 * ∑ t : Fin T, ∑ i : Fin N, m t i ^ 2 := by
    have hpull : ∑ s : Fin T, shiftedExtFieldVarProxy θStar θ z s (prevState x0 x s) =
        ∑ s : Fin T, if hs : s.val + 1 < T then
          4 * dη ^ 2 * ∑ i : Fin N, m ⟨s.val + 1, hs⟩ i ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [shiftedExtFieldVarProxy]
      split_ifs with hs
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [m, dη]; ring
      · rfl
    rw [hpull, Finset.mul_sum]
    exact sum_dite_succ_lt_le_sum_of_nonneg hT1 fun t ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hm_le_two : ∑ t : Fin T, ∑ i : Fin N, m t i ^ 2 ≤
      2 * matrixFrobSq (θ.latents - θStar.latents) +
        2 * (N : ℝ) * (T : ℝ) * (θ.beta - θStar.beta) ^ 2 := by
    have hpt (t : Fin T) (i : Fin N) : m t i ^ 2 ≤
        2 * (θ.latents i t - θStar.latents i t) ^ 2 + 2 * (θ.beta - θStar.beta) ^ 2 := by
      have hsp : ((θ.beta - θStar.beta) * isingSpin (z t i)) ^ 2 =
          (θ.beta - θStar.beta) ^ 2 := by rw [mul_pow, isingSpin_sq, mul_one]
      dsimp only [m]
      nlinarith [sq_nonneg ((θ.latents i t - θStar.latents i t) -
        (θ.beta - θStar.beta) * isingSpin (z t i))]
    refine (Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ hpt t i).trans_eq ?_
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_comm]
    simp only [matrixFrobSq_def, Matrix.sub_apply]
    ring
  have h1 : 4 * dη ^ 2 * (∑ t : Fin T, ∑ i : Fin N, m t i ^ 2) ≤
      4 * (4 * B ^ 2) * (2 * matrixFrobSq (θ.latents - θStar.latents) +
        2 * (N : ℝ) * (T : ℝ) * (θ.beta - θStar.beta) ^ 2) :=
    mul_le_mul (by linarith) hm_le_two
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  have hnn_eta : 0 ≤ 32 * B ^ 2 * ((N : ℝ) * (T : ℝ) * dη ^ 2) := by positivity
  linarith

private lemma sum_condShiftedExtFieldSq_ge {N T k : ℕ} (hT : 2 ≤ T)
    {Γ : Matrix (Fin N) (Fin N) ℝ} {θStar θ : ModelParam N T} {B c_ac c_exc : ℝ}
    (hc_ac : 0 < c_ac) (hB1 : 1 ≤ B)
    {z : Fin T → Fin N → Bool} (x0 : Fin N → Bool) (x : Fin T → Fin N → Bool)
    (hvar_step : ∀ (s : Fin T) (xPrev : Fin N → Bool) (a : Fin N → ℝ),
      Real.exp (-c_ac * B) * ∑ j : Fin N, a j ^ 2 ≤
        ∑ σ : Fin N → Bool,
            stepProb Γ θStar z s xPrev σ * (∑ j : Fin N, a j * isingSpin (σ j)) ^ 2 -
          (∑ σ : Fin N → Bool,
            stepProb Γ θStar z s xPrev σ * ∑ j : Fin N, a j * isingSpin (σ j)) ^ 2)
    (hExc : HasExcitableInterventions k B c_exc θStar z) (hθ : θ ∈ paramSpace N T k B) :
    (1 / 16 : ℝ) * Real.exp (-(c_ac + max 0 c_exc) * B) *
        (matrixFrobSq (θ.latents - θStar.latents) +
          (N : ℝ) * (T : ℝ) * ((θ.beta - θStar.beta) ^ 2 + (θ.eta - θStar.eta) ^ 2)) ≤
      (∑ i : Fin N, (extField (θ.sub θStar) z ⟨0, by omega⟩ x0 i) ^ 2) +
        ∑ s : Fin T, condShiftedExtFieldSq Γ θStar θ z s (prevState x0 x s) := by
  have hT1 : 1 ≤ T := by omega
  set γ : ℝ := Real.exp (-c_ac * B)
  have hγ0 : 0 ≤ γ := (Real.exp_pos _).le
  have hγ1 : γ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  set c_e : ℝ := max 0 c_exc
  have hc_e_nn : 0 ≤ c_e := le_max_left 0 c_exc
  set dη : ℝ := θ.eta - θStar.eta
  let m : Fin T → Fin N → ℝ := fun t i ↦
    (θ.latents i t - θStar.latents i t) + (θ.beta - θStar.beta) * isingSpin (z t i)
  let L : Fin T → (Fin N → Bool) → ℝ := fun t σ ↦
    ∑ i : Fin N, (extField (θ.sub θStar) z t σ i) ^ 2
  set t0 : Fin T := ⟨0, by omega⟩
  have hL0_ge : (γ / 16) * (∑ i : Fin N, m t0 i ^ 2) - (γ / 8) * (N : ℝ) * dη ^ 2 ≤ L t0 x0 := by
    have hm0_le : ∑ i : Fin N, m t0 i ^ 2 ≤ 2 * L t0 x0 + 2 * (N : ℝ) * dη ^ 2 := by
      have hpt (i : Fin N) : m t0 i ^ 2 ≤
          2 * (extField (θ.sub θStar) z t0 x0 i) ^ 2 + 2 * dη ^ 2 := by
        have hext_eq : extField (θ.sub θStar) z t0 x0 i =
            m t0 i + dη * isingSpin (x0 i) := rfl
        have hsp : (dη * isingSpin (x0 i)) ^ 2 = dη ^ 2 := by
          rw [mul_pow, isingSpin_sq, mul_one]
        rw [hext_eq]
        nlinarith only [hsp, sq_nonneg ((m t0 i + dη * isingSpin (x0 i)) - dη * isingSpin (x0 i)),
          sq_nonneg ((m t0 i + dη * isingSpin (x0 i)) + dη * isingSpin (x0 i))]
      refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq ?_
      simp only [L, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    have hL0_nn : 0 ≤ L t0 x0 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith only [hm0_le, hL0_nn, hγ0, hγ1]
  have hEY_eq (s : Fin T) : condShiftedExtFieldSq Γ θStar θ z s (prevState x0 x s) =
      if hs : s.val + 1 < T then
        ∑ σ : Fin N → Bool, stepProb Γ θStar z s (prevState x0 x s) σ * L ⟨s.val + 1, hs⟩ σ
      else 0 := by
    by_cases hs : s.val + 1 < T <;> simp [condShiftedExtFieldSq, shiftedExtFieldSq, L, hs]
  have hEY_term (s : Fin T) (hs : s.val + 1 < T) :
      (γ / 16) * (∑ i : Fin N, m ⟨s.val + 1, hs⟩ i ^ 2) +
          (γ / 4) * (N : ℝ) * dη ^ 2 ≤
        ∑ σ : Fin N → Bool, stepProb Γ θStar z s (prevState x0 x s) σ *
          L ⟨s.val + 1, hs⟩ σ := by
    have hstep_ge := stepProb_extField_sq_ge (θ := θ) hvar_step hγ0 hγ1
      s ⟨s.val + 1, hs⟩ (prevState x0 x s)
    have hm_nn : 0 ≤ ∑ i : Fin N, m ⟨s.val + 1, hs⟩ i ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hmul_nn := mul_nonneg hγ0 hm_nn
    dsimp only [L, m, dη] at hstep_ge hmul_nn ⊢
    rw [mul_add] at hstep_ge
    linarith only [hstep_ge, hmul_nn]
  have hEY_sum_ge :
      (γ / 16) * (∑ s : Fin T, if hs : s.val + 1 < T then
          ∑ i : Fin N, m ⟨s.val + 1, hs⟩ i ^ 2 else 0) +
        ((T : ℝ) - 1) * ((γ / 4) * (N : ℝ) * dη ^ 2) ≤
        ∑ s : Fin T, condShiftedExtFieldSq Γ θStar θ z s (prevState x0 x s) := by
    simp_rw [hEY_eq]
    refine le_trans ?_ (sum_dite_succ_lt_le hEY_term)
    rw [sum_dite_succ_lt_add, sum_dite_succ_lt_const hT1]
    have hpull : (∑ s : Fin T, if hs : s.val + 1 < T then
          (γ / 16) * ∑ i : Fin N, m ⟨s.val + 1, hs⟩ i ^ 2 else 0) =
        (γ / 16) * ∑ s : Fin T, if hs : s.val + 1 < T then
          ∑ i : Fin N, m ⟨s.val + 1, hs⟩ i ^ 2 else 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
    rw [hpull]
  have hm_all : (∑ i : Fin N, m t0 i ^ 2) +
        (∑ s : Fin T, if hs : s.val + 1 < T then
          ∑ i : Fin N, m ⟨s.val + 1, hs⟩ i ^ 2 else 0) =
      matrixFrobSq ((θ.latents - θStar.latents) + (θ.beta - θStar.beta) • intervMatrix z) := by
    rw [sum_zero_add_sum_dite_succ_lt hT1 (fun t ↦ ∑ i : Fin N, m t i ^ 2),
      Finset.sum_comm, matrixFrobSq_def]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by
      simp [m, intervMatrix_apply]
  have hdη_coeff : (γ / 16) * ((N : ℝ) * (T : ℝ) * dη ^ 2) ≤
      ((T : ℝ) - 1) * ((γ / 4) * (N : ℝ) * dη ^ 2) - (γ / 8) * (N : ℝ) * dη ^ 2 := by
    have hT2_real : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hfac : 0 ≤ (γ / 16) * ((N : ℝ) * dη ^ 2) :=
      mul_nonneg (div_nonneg hγ0 (by norm_num)) (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg dη))
    nlinarith only [hT2_real, hfac]
  have hcomb1 : (γ / 16) *
        (matrixFrobSq ((θ.latents - θStar.latents) +
            (θ.beta - θStar.beta) • intervMatrix z) +
          (N : ℝ) * (T : ℝ) * dη ^ 2) ≤
      L t0 x0 + ∑ s : Fin T, condShiftedExtFieldSq Γ θStar θ z s (prevState x0 x s) := by
    have hadd := add_le_add hL0_ge hEY_sum_ge
    rw [← hm_all]
    linarith only [hadd, hdη_coeff]
  have hexc_bound := (hasExcitableInterventions_iff k B c_exc θStar z).mp hExc θ hθ
  have hexp_le_exc : Real.exp (-c_e * B) ≤ Real.exp (-c_exc * B) :=
    Real.exp_le_exp.mpr (by nlinarith only [hB1, le_max_right 0 c_exc])
  have hexp_le_one : Real.exp (-c_e * B) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith only [hB1, hc_e_nn])
  set W : ℝ := matrixFrobSq (θ.latents - θStar.latents) +
    (N : ℝ) * (T : ℝ) * ((θ.beta - θStar.beta) ^ 2 + (θ.eta - θStar.eta) ^ 2)
  have hW_to_M : Real.exp (-c_e * B) * W ≤
      matrixFrobSq ((θ.latents - θStar.latents) + (θ.beta - θStar.beta) • intervMatrix z) +
        (N : ℝ) * (T : ℝ) * dη ^ 2 := by
    have hnn_ab : 0 ≤ matrixFrobSq (θ.latents - θStar.latents) +
        (N : ℝ) * (T : ℝ) * (θ.beta - θStar.beta) ^ 2 :=
      add_nonneg (matrixFrobSq_nonneg (θ.latents - θStar.latents))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg T)) (sq_nonneg _))
    have hpart1 : Real.exp (-c_e * B) *
          (matrixFrobSq (θ.latents - θStar.latents) +
            (N : ℝ) * (T : ℝ) * (θ.beta - θStar.beta) ^ 2) ≤
        matrixFrobSq ((θ.latents - θStar.latents) +
          (θ.beta - θStar.beta) • intervMatrix z) :=
      (mul_le_mul_of_nonneg_right hexp_le_exc hnn_ab).trans hexc_bound
    have hpart2 : Real.exp (-c_e * B) * ((N : ℝ) * (T : ℝ) * dη ^ 2) ≤
        (N : ℝ) * (T : ℝ) * dη ^ 2 :=
      mul_le_of_le_one_left
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg T)) (sq_nonneg dη))
        hexp_le_one
    have hW_eq : Real.exp (-c_e * B) * W =
        Real.exp (-c_e * B) * (matrixFrobSq (θ.latents - θStar.latents) +
          (N : ℝ) * (T : ℝ) * (θ.beta - θStar.beta) ^ 2) +
        Real.exp (-c_e * B) * ((N : ℝ) * (T : ℝ) * dη ^ 2) := by
      dsimp only [W, dη]
      rw [mul_add ((N : ℝ) * (T : ℝ)), ← add_assoc, mul_add]
    exact hW_eq.trans_le (add_le_add hpart1 hpart2)
  have hprod_eq : (γ / 16) * (Real.exp (-c_e * B) * W) =
      (1 / 16 : ℝ) * Real.exp (-(c_ac + c_e) * B) * W := by
    dsimp only [γ]
    rw [show (Real.exp (-c_ac * B) / 16) * (Real.exp (-c_e * B) * W) =
        (1 / 16 : ℝ) * (Real.exp (-c_ac * B) * Real.exp (-c_e * B)) * W by ring,
      ← Real.exp_add, show -c_ac * B + -c_e * B = -(c_ac + c_e) * B by ring]
  exact hprod_eq.symm.trans_le
    ((mul_le_mul_of_nonneg_left hW_to_M (div_nonneg hγ0 (by norm_num))).trans hcomb1)

/-- Uniform Dobrushin-margin external-field identifiability bound (`2 ≤ T`): for any `0 ≤ α < 1`
and intervention excitability constant `c_exc : ℝ`, there exist constants `c₇, C₇ > 0` depending
only on `(α, c_exc)` such that under `HasBoundedInteraction`, `|θStar.xi| ≤ α`,
`HasExcitableInterventions`, and `θ ∈ paramSpace N T k B`, the trajectory-summed squared external
field difference exceeds `exp(-c₇ B) (‖A - A*‖_F² + N T ((β - β*)² + (η - η*)²))` with probability
at least `1 - C₇ exp(-exp(-c₇ B) detDistH Γ θStar θ)`. -/
theorem extField_identifiability {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (c_exc : ℝ) :
    ∃ c₇ > 0, ∃ C₇ > 0,
      ∀ {N T k : ℕ}, 2 ≤ T → ∀ (Γ : Matrix (Fin N) (Fin N) ℝ)
        (θStar θ : ModelParam N T) (B : ℝ) (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool),
        HasBoundedInteraction Γ θStar B → |θStar.xi| ≤ α →
        HasExcitableInterventions k B c_exc θStar z → θ ∈ paramSpace N T k B →
        1 - C₇ * Real.exp (-Real.exp (-c₇ * B) * detDistH Γ θStar θ) ≤
          finProb (trajProb Γ θStar z x0)
            {x | Real.exp (-c₇ * B) *
                (matrixFrobSq (θ.latents - θStar.latents) +
                  (N : ℝ) * (T : ℝ) *
                    ((θ.beta - θStar.beta) ^ 2 + (θ.eta - θStar.eta) ^ 2)) ≤
              ∑ t : Fin T, ∑ i : Fin N,
                (extField (θ.sub θStar) z t (prevState x0 x t) i) ^ 2} := by
  obtain ⟨c_ac, hc_ac, hvar⟩ := stepProb_linear_variance_ge hα0 hα1
  let c_e : ℝ := max 0 c_exc
  have hc_e_nn : 0 ≤ c_e := le_max_left 0 c_exc
  let C_mgf : ℝ := subgaussianMgfConst 2 ((1 - α) / 4)
  have hC_mgf : 0 < C_mgf := subgaussianMgfConst_pos (by norm_num) (by linarith)
  let κ : ℝ := 1 / (131072 * C_mgf)
  have hκ : 0 < κ := by positivity
  let c₇ : ℝ := max (c_ac + c_e + 5) (2 * (c_ac + c_e) + 2 + max 0 (-Real.log κ))
  have hc₇ : 0 < c₇ := lt_max_of_lt_left (by positivity)
  refine ⟨c₇, hc₇, 2, by norm_num, ?_⟩
  intro N T k hT Γ θStar θ B z x0 hBound hxi hExc hθ
  have hT1 : 1 ≤ T := by omega
  rcases (hasBoundedInteraction_iff Γ θStar B).mp hBound with
    ⟨_, _, hΓ_inf, hB1, _, _, _, hetaStar⟩
  have hB_nn : 0 ≤ B := by linarith
  set W : ℝ := matrixFrobSq (θ.latents - θStar.latents) +
    (N : ℝ) * (T : ℝ) * ((θ.beta - θStar.beta) ^ 2 + (θ.eta - θStar.eta) ^ 2)
  have hW_nn : 0 ≤ W :=
    add_nonneg (matrixFrobSq_nonneg _)
      (mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  let L : Fin T → (Fin N → Bool) → ℝ := fun t σ ↦
    ∑ i : Fin N, (extField (θ.sub θStar) z t σ i) ^ 2
  let E_good : Set (Fin T → Fin N → Bool) :=
    {x | Real.exp (-c₇ * B) * W ≤ ∑ t : Fin T, L t (prevState x0 x t)}
  rcases hW_nn.eq_or_lt with hW0 | hW_pos
  · have huniv : (Set.univ : Set (Fin T → Fin N → Bool)) ⊆ E_good := fun x _ ↦ by
      simp only [E_good, Set.mem_ofPred_eq, ← hW0, mul_zero]
      exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hprob1 : 1 ≤ finProb (trajProb Γ θStar z x0) E_good := by
      simpa [finProb_univ, trajProb_sum_eq_one Γ θStar z x0] using
        finProb_mono (trajProb_nonneg Γ θStar z x0) huniv
    linarith [Real.exp_pos (-Real.exp (-c₇ * B) * detDistH Γ θStar θ)]
  · set t0 : Fin T := ⟨0, by omega⟩
    let v : ℝ := Real.sqrt (32 * B ^ 2 * W)
    have hv_pos : 0 < v := Real.sqrt_pos.mpr (by positivity)
    have hv_sq : v ^ 2 = 32 * B ^ 2 * W := Real.sq_sqrt (by positivity)
    let u : ℝ := (1 / 32 : ℝ) * Real.exp (-(c_ac + c_e) * B) * W
    have hu_nn : 0 ≤ u := by positivity
    have hmart := martingale_subgaussian_bound x0 (stepProb Γ θStar z)
      (centeredShiftedExtFieldSq Γ θStar θ z) (shiftedExtFieldVarProxy θStar θ z)
      (C := C_mgf) (u := u) (v := v)
      (fun t _ _ ↦ stepProb_nonneg Γ θStar z t _ _) hC_mgf hu_nn hv_pos
      (fun μ s xPrev ↦ stepProb_centeredShiftedExtFieldSq_mgf hα1 hBound hxi z μ s xPrev)
    rw [← trajProb_def] at hmart
    have hc₇_sep : Real.exp (-c₇ * B) ≤ (1 / 32 : ℝ) * Real.exp (-(c_ac + c_e) * B) := by
      have hle : -c₇ * B ≤ -(c_ac + c_e + 5) * B := by
        nlinarith [le_max_left (c_ac + c_e + 5)
          (2 * (c_ac + c_e) + 2 + max 0 (-Real.log κ))]
      refine (Real.exp_le_exp.mpr hle).trans ?_
      rw [show -(c_ac + c_e + 5) * B = -5 * B + -(c_ac + c_e) * B by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (exp_neg_five_mul_le_inv_thirty_two hB1) (Real.exp_pos _).le
    have hcompl_sub : E_goodᶜ ⊆
        {x | u ≤ |∑ s : Fin T, centeredShiftedExtFieldSq Γ θStar θ z s (prevState x0 x s) (x s)| ∧
          ∑ s : Fin T, shiftedExtFieldVarProxy θStar θ z s (prevState x0 x s) ≤ v ^ 2} :=
      fun x hx ↦ by
        refine ⟨?_, (sum_shiftedExtFieldVarProxy_le hT1 hetaStar hθ z x0 x).trans_eq hv_sq.symm⟩
        simp only [E_good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
        have hshift : ∑ t : Fin T, L t (prevState x0 x t) =
            L t0 x0 + ∑ s : Fin T, shiftedExtFieldSq θStar θ z s (x s) :=
          sum_prevState_eq_zero_add_sum_shift hT1 L x0 x
        have hD_sum : ∑ s : Fin T, shiftedExtFieldSq θStar θ z s (x s) =
            (∑ s : Fin T, condShiftedExtFieldSq Γ θStar θ z s (prevState x0 x s)) +
              ∑ s : Fin T, centeredShiftedExtFieldSq Γ θStar θ z s (prevState x0 x s) (x s) := by
          simp only [centeredShiftedExtFieldSq, Finset.sum_sub_distrib]; ring
        have hmean_lb : (1 / 16 : ℝ) * Real.exp (-(c_ac + c_e) * B) * W ≤
            L t0 x0 + ∑ s : Fin T, condShiftedExtFieldSq Γ θStar θ z s (prevState x0 x s) :=
          sum_condShiftedExtFieldSq_ge hT hc_ac hB1 x0 x
            (fun r xP a ↦ hvar Γ θStar B z r xP a hBound hxi) hExc hθ
        have h2u : (1 / 16 : ℝ) * Real.exp (-(c_ac + c_e) * B) * W = 2 * u := by
          dsimp only [u]; ring
        have hsep_W : Real.exp (-c₇ * B) * W ≤ u :=
          mul_le_mul_of_nonneg_right hc₇_sep hW_pos.le
        have habs := neg_le_abs
          (∑ s : Fin T, centeredShiftedExtFieldSq Γ θStar θ z s (prevState x0 x s) (x s))
        by_contra hlt; push Not at hlt
        linarith only [hx, hshift, hD_sum, hmean_lb, h2u, hsep_W, hlt, habs]
    have hbad_le : finProb (trajProb Γ θStar z x0) E_goodᶜ ≤
        2 * Real.exp (-Real.exp (-c₇ * B) * detDistH Γ θStar θ) := by
      refine (finProb_mono (trajProb_nonneg Γ θStar z x0) hcompl_sub).trans (hmart.trans ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hu_div : u ^ 2 / (4 * C_mgf * v ^ 2) =
          κ * (Real.exp (-(2 * (c_ac + c_e)) * B) / B ^ 2) * W := by
        dsimp only [u, κ]
        rw [hv_sq, mul_pow, mul_pow, ← Real.exp_nat_mul,
          show ((2 : ℕ) : ℝ) * (-(c_ac + c_e) * B) = -(2 * (c_ac + c_e)) * B by push_cast; ring]
        field_simp [hC_mgf.ne', (by linarith : B ≠ 0), hW_pos.ne']
        ring
      have hB_inv : Real.exp (-(2 * (c_ac + c_e) + 2) * B) ≤
          Real.exp (-(2 * (c_ac + c_e)) * B) / B ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        refine (mul_le_mul_of_nonneg_left (sq_le_exp_two_mul_of_nonneg hB_nn)
          (Real.exp_pos _).le).trans_eq ?_
        rw [← Real.exp_add]; congr 1; ring
      have hc₇_tail : Real.exp (-c₇ * B) ≤
          κ * (Real.exp (-(2 * (c_ac + c_e)) * B) / B ^ 2) := by
        have hle : -c₇ * B ≤ -(2 * (c_ac + c_e) + 2 + max 0 (-Real.log κ)) * B := by
          nlinarith [le_max_right (c_ac + c_e + 5)
            (2 * (c_ac + c_e) + 2 + max 0 (-Real.log κ))]
        exact (Real.exp_le_exp.mpr hle).trans
          ((exp_neg_le_const_mul_exp_neg_local (c₀ := 2 * (c_ac + c_e) + 2) hκ hB1).trans
            (mul_le_mul_of_nonneg_left hB_inv hκ.le))
      have hdet_le_W : detDistH Γ θStar θ ≤ W :=
        (le_mul_of_one_le_right (detDistH_nonneg Γ θStar θ)
          ((one_le_div (frobSq_pos_of_infNorm_eq_one hΓ_inf)).mpr
            (frobSq_le_card_of_infNorm_eq_one hΓ_inf))).trans_eq
          (detDistH_mul_div_frobSq hT1 hΓ_inf θStar θ).symm
      rw [hu_div]
      have h1 : Real.exp (-c₇ * B) * detDistH Γ θStar θ ≤ Real.exp (-c₇ * B) * W :=
        mul_le_mul_of_nonneg_left hdet_le_W (Real.exp_pos _).le
      have h2 : Real.exp (-c₇ * B) * W ≤
          κ * (Real.exp (-(2 * (c_ac + c_e)) * B) / B ^ 2) * W :=
        mul_le_mul_of_nonneg_right hc₇_tail hW_pos.le
      linarith only [h1, h2]
    change _ ≤ finProb (trajProb Γ θStar z x0) E_good
    have hcompl := finProb_compl (trajProb_sum_eq_one Γ θStar z x0) E_good
    linarith only [hbad_le, hcompl]

/-- Fixed-model external-field identifiability bound (`2 ≤ T`): constants `c₇, C₇ > 0` depend only
on `(|θStar.xi|, c_exc)` and hold uniformly over all `θ ∈ paramSpace N T k B` and initial states
`x0`. -/
theorem extField_identifiability_of_model {N T k : ℕ} (hT : 2 ≤ T)
    {Γ : Matrix (Fin N) (Fin N) ℝ} {θStar : ModelParam N T} {B c_exc : ℝ}
    {z : Fin T → Fin N → Bool}
    (hBound : HasBoundedInteraction Γ θStar B)
    (hExc : HasExcitableInterventions k B c_exc θStar z) :
    ∃ c₇ > 0, ∃ C₇ > 0,
      ∀ (θ : ModelParam N T), θ ∈ paramSpace N T k B →
      ∀ (x0 : Fin N → Bool),
        1 - C₇ * Real.exp (-Real.exp (-c₇ * B) * detDistH Γ θStar θ) ≤
          finProb (trajProb Γ θStar z x0)
            {x | Real.exp (-c₇ * B) *
                (matrixFrobSq (θ.latents - θStar.latents) +
                  (N : ℝ) * (T : ℝ) *
                    ((θ.beta - θStar.beta) ^ 2 + (θ.eta - θStar.eta) ^ 2)) ≤
              ∑ t : Fin T, ∑ i : Fin N,
                (extField (θ.sub θStar) z t (prevState x0 x t) i) ^ 2} := by
  obtain ⟨c₇, hc₇, C₇, hC₇, hext⟩ :=
    extField_identifiability (abs_nonneg θStar.xi) hBound.2.2.2.2.1 c_exc
  exact ⟨c₇, hc₇, C₇, hC₇, fun θ hθ x0 ↦ hext hT Γ θStar θ B z x0 hBound le_rfl hExc hθ⟩

end ExtFieldIdentifiability

/-! ### 4. Random-to-deterministic distance transfer (Lemma 6) -/
section RandToDet

private lemma condRadiusSq_sum_ge_half_extField_sub {N T : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ}
    (hΓ_inf : matrixInfNorm Γ = 1) (θStar θ : ModelParam N T)
    (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool) (x : Fin T → Fin N → Bool) :
    (1 / 2 : ℝ) * (∑ t : Fin T, ∑ i : Fin N,
          (extField (θ.sub θStar) z t (prevState x0 x t) i) ^ 2) -
        detDistXi Γ θStar θ * ((N : ℝ) / matrixFrobSq Γ) ≤
      randDist Γ θStar θ z x0 x := by
  have hFrob_pos : 0 < matrixFrobSq Γ := frobSq_pos_of_infNorm_eq_one hΓ_inf
  have hxi_term : detDistXi Γ θStar θ * ((N : ℝ) / matrixFrobSq Γ) =
      ∑ _t : Fin T, ∑ _i : Fin N, (θ.xi - θStar.xi) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, detDistXi_def]
    field_simp [hFrob_pos.ne']
  rw [hxi_term, Finset.mul_sum, ← Finset.sum_sub_distrib, randDist_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, condRadiusSq_def]
  have hnn_xi : 0 ≤ (θ.xi - θStar.xi) ^ 2 * matrixFrobSq Γ :=
    mul_nonneg (sq_nonneg _) (matrixFrobSq_nonneg Γ)
  refine le_trans ?_ (le_add_of_nonneg_right hnn_xi)
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set xPrev := prevState x0 x t
  set μ := stepProb Γ θStar z t xPrev
  have hμ_nn := stepProb_nonneg Γ θStar z t xPrev
  have hμ_sum := stepProb_sum_eq_one Γ θStar z t xPrev
  let a_i : ℝ := ∑ σ : Fin N → Bool,
    μ σ * ((θ.xi - θStar.xi) * ∑ j : Fin N, Γ i j * isingSpin (σ j))
  set b_i : ℝ := extField (θ.sub θStar) z t xPrev i
  have hmean_eq : (∑ σ : Fin N → Bool,
        μ σ * siteLocalField Γ (θ.sub θStar) z t xPrev σ i) = a_i + b_i := by
    have hpt (σ : Fin N → Bool) : siteLocalField Γ (θ.sub θStar) z t xPrev σ i =
        ((θ.xi - θStar.xi) * ∑ j : Fin N, Γ i j * isingSpin (σ j)) + b_i := by
      simp only [siteLocalField_def, isingLocalField_def, ModelParam.sub_xi, Matrix.smul_apply,
        smul_eq_mul, Finset.mul_sum, b_i]
      exact congrArg (· + b_i) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    simp_rw [hpt, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hμ_sum, one_mul]
  have ha_abs : |a_i| ≤ |θ.xi - θStar.xi| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun σ _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, hμ_sum, one_mul])
    rw [abs_mul, abs_of_nonneg (hμ_nn σ)]
    refine mul_le_mul_of_nonneg_left ?_ (hμ_nn σ)
    rw [abs_mul]
    have hrow : |∑ j : Fin N, Γ i j * isingSpin (σ j)| ≤ 1 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : (∑ j : Fin N, |Γ i j * isingSpin (σ j)|) = ∑ j : Fin N, |Γ i j| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_isingSpin, mul_one]
      rw [h1]
      exact hΓ_inf ▸ row_abs_sum_le_matrixInfNorm Γ i
    exact mul_le_of_le_one_right (abs_nonneg _) hrow
  have ha_sq : a_i ^ 2 ≤ (θ.xi - θStar.xi) ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg a_i) ha_abs 2
    rwa [sq_abs, sq_abs] at h1
  rw [hmean_eq]
  nlinarith [sq_nonneg (2 * a_i + b_i)]

/-- Uniform Dobrushin-margin high-probability lower bound of `randDist` by `detDist` (`2 ≤ T`):
for any `0 ≤ α < 1` and `c_exc : ℝ`, there exist constants `c₆, C₆ > 0` depending only on
`(α, c_exc)` such that `exp(-c₆ B) detDist Γ θStar θ ≤ randDist Γ θStar θ z x0 x` holds with
probability at least `1 - C₆ exp(-exp(-c₆ B) detDist Γ θStar θ)`. -/
theorem rand_to_det_separation {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (c_exc : ℝ) :
    ∃ c₆ > 0, ∃ C₆ > 0,
      ∀ {N T k : ℕ}, 2 ≤ T → ∀ (Γ : Matrix (Fin N) (Fin N) ℝ)
        (θStar θ : ModelParam N T) (B : ℝ) (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool),
        HasBoundedInteraction Γ θStar B → |θStar.xi| ≤ α →
        HasExcitableInterventions k B c_exc θStar z → θ ∈ paramSpace N T k B →
        1 - C₆ * Real.exp (-Real.exp (-c₆ * B) * detDist Γ θStar θ) ≤
          finProb (trajProb Γ θStar z x0)
            {x | Real.exp (-c₆ * B) * detDist Γ θStar θ ≤ randDist Γ θStar θ z x0 x} := by
  obtain ⟨c₇, hc₇, C₇, hC₇, hext⟩ := extField_identifiability hα0 hα1 c_exc
  let c₆ : ℝ := c₇ + 3
  refine ⟨c₆, by positivity, C₇, hC₇, ?_⟩
  intro N T k hT Γ θStar θ B z x0 hBound hxi hExc hθ
  have hT1 : 1 ≤ T := by omega
  rcases (hasBoundedInteraction_iff Γ θStar B).mp hBound with ⟨_, _, hΓ_inf, hB1, _⟩
  have hdH_nn := detDistH_nonneg Γ θStar θ
  have hdXi_nn := detDistXi_nonneg Γ θStar θ
  have hc₆_le : Real.exp (-c₆ * B) ≤ (1 / 8 : ℝ) * Real.exp (-c₇ * B) := by
    dsimp only [c₆]
    rw [show -(c₇ + 3) * B = -3 * B + -c₇ * B by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (exp_neg_three_mul_le_inv_eight hB1) (Real.exp_pos _).le
  by_cases hcase : (1 / 4 : ℝ) * Real.exp (-c₇ * B) * detDistH Γ θStar θ ≤ detDistXi Γ θStar θ
  · have hdet_le_xi : Real.exp (-c₆ * B) * detDist Γ θStar θ ≤ detDistXi Γ θStar θ := by
      have hdH_le : detDistH Γ θStar θ ≤ 4 * Real.exp (c₇ * B) * detDistXi Γ θStar θ := by
        have hmul := mul_le_mul_of_nonneg_left hcase (by positivity : 0 ≤ 4 * Real.exp (c₇ * B))
        rwa [show 4 * Real.exp (c₇ * B) *
              ((1 / 4 : ℝ) * Real.exp (-c₇ * B) * detDistH Γ θStar θ) =
            (Real.exp (c₇ * B) * Real.exp (-c₇ * B)) * detDistH Γ θStar θ by ring,
          ← Real.exp_add, show c₇ * B + -c₇ * B = 0 by ring, Real.exp_zero, one_mul] at hmul
      have hdXi_le : detDistXi Γ θStar θ ≤ Real.exp (c₇ * B) * detDistXi Γ θStar θ :=
        le_mul_of_one_le_left hdXi_nn (Real.one_le_exp (by nlinarith))
      have hsum_le : detDist Γ θStar θ ≤ 5 * Real.exp (c₇ * B) * detDistXi Γ θStar θ := by
        rw [detDist_eq_detDistH_add_detDistXi]; linarith
      calc Real.exp (-c₆ * B) * detDist Γ θStar θ
          ≤ ((1 / 8 : ℝ) * Real.exp (-c₇ * B)) *
              (5 * Real.exp (c₇ * B) * detDistXi Γ θStar θ) :=
            mul_le_mul hc₆_le hsum_le (detDist_nonneg Γ θStar θ) (by positivity)
        _ = (5 / 8 : ℝ) * ((Real.exp (-c₇ * B) * Real.exp (c₇ * B)) * detDistXi Γ θStar θ) := by
            ring
        _ = (5 / 8 : ℝ) * detDistXi Γ θStar θ := by
            rw [← Real.exp_add, show -c₇ * B + c₇ * B = 0 by ring, Real.exp_zero, one_mul]
        _ ≤ detDistXi Γ θStar θ := by linarith
    have huniv : (Set.univ : Set (Fin T → Fin N → Bool)) ⊆
        {x | Real.exp (-c₆ * B) * detDist Γ θStar θ ≤ randDist Γ θStar θ z x0 x} :=
      fun x _ ↦ hdet_le_xi.trans (detDistXi_le_randDist Γ θStar θ z x0 x)
    have hprob1 : 1 ≤ finProb (trajProb Γ θStar z x0)
        {x | Real.exp (-c₆ * B) * detDist Γ θStar θ ≤ randDist Γ θStar θ z x0 x} := by
      simpa [finProb_univ, trajProb_sum_eq_one Γ θStar z x0] using
        finProb_mono (trajProb_nonneg Γ θStar z x0) huniv
    linarith [mul_pos hC₇ (Real.exp_pos (-Real.exp (-c₆ * B) * detDist Γ θStar θ))]
  · push Not at hcase
    have hexp7_le1 : Real.exp (-c₇ * B) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hdet_le_dH : detDist Γ θStar θ ≤ (5 / 4 : ℝ) * detDistH Γ θStar θ := by
      rw [detDist_eq_detDistH_add_detDistXi]
      have hxi_le : detDistXi Γ θStar θ ≤ (1 / 4 : ℝ) * detDistH Γ θStar θ :=
        hcase.le.trans (mul_le_mul_of_nonneg_right
          (by linarith : (1 / 4 : ℝ) * Real.exp (-c₇ * B) ≤ 1 / 4) hdH_nn)
      linarith
    have hc₆_d_le : Real.exp (-c₆ * B) * detDist Γ θStar θ ≤
        (1 / 4 : ℝ) * Real.exp (-c₇ * B) * detDistH Γ θStar θ := by
      calc Real.exp (-c₆ * B) * detDist Γ θStar θ
          ≤ ((1 / 8 : ℝ) * Real.exp (-c₇ * B)) * ((5 / 4 : ℝ) * detDistH Γ θStar θ) :=
            mul_le_mul hc₆_le hdet_le_dH (detDist_nonneg Γ θStar θ) (by positivity)
        _ = (5 / 32 : ℝ) * Real.exp (-c₇ * B) * detDistH Γ θStar θ := by ring
        _ ≤ (1 / 4 : ℝ) * Real.exp (-c₇ * B) * detDistH Γ θStar θ := by
            nlinarith [mul_nonneg (Real.exp_pos (-c₇ * B)).le hdH_nn]
    let E_ext : Set (Fin T → Fin N → Bool) :=
      {x | Real.exp (-c₇ * B) *
          (matrixFrobSq (θ.latents - θStar.latents) +
            (N : ℝ) * (T : ℝ) * ((θ.beta - θStar.beta) ^ 2 + (θ.eta - θStar.eta) ^ 2)) ≤
        ∑ t : Fin T, ∑ i : Fin N,
          (extField (θ.sub θStar) z t (prevState x0 x t) i) ^ 2}
    have hsub : E_ext ⊆
        {x | Real.exp (-c₆ * B) * detDist Γ θStar θ ≤ randDist Γ θStar θ z x0 x} :=
      fun x hx ↦ by
        simp only [E_ext, Set.mem_ofPred_eq,
          detDistH_mul_div_frobSq hT1 hΓ_inf θStar θ] at hx
        have hlb := condRadiusSq_sum_ge_half_extField_sub hΓ_inf θStar θ z x0 x
        have hratio_ge1 : 1 ≤ (N : ℝ) / matrixFrobSq Γ :=
          (one_le_div (frobSq_pos_of_infNorm_eq_one hΓ_inf)).mpr
            (frobSq_le_card_of_infNorm_eq_one hΓ_inf)
        have hdiff_ge : (1 / 4 : ℝ) * Real.exp (-c₇ * B) * detDistH Γ θStar θ ≤
            (1 / 2 : ℝ) * Real.exp (-c₇ * B) * detDistH Γ θStar θ - detDistXi Γ θStar θ := by
          linarith
        have hprod_ge : (1 / 4 : ℝ) * Real.exp (-c₇ * B) * detDistH Γ θStar θ ≤
            ((1 / 2 : ℝ) * Real.exp (-c₇ * B) * detDistH Γ θStar θ - detDistXi Γ θStar θ) *
              ((N : ℝ) / matrixFrobSq Γ) :=
          (le_mul_of_one_le_right (by positivity) hratio_ge1).trans
            (mul_le_mul_of_nonneg_right hdiff_ge (by linarith))
        have hcomb : ((1 / 2 : ℝ) * Real.exp (-c₇ * B) * detDistH Γ θStar θ -
              detDistXi Γ θStar θ) * ((N : ℝ) / matrixFrobSq Γ) ≤
            (1 / 2 : ℝ) * (∑ t : Fin T, ∑ i : Fin N,
                (extField (θ.sub θStar) z t (prevState x0 x t) i) ^ 2) -
              detDistXi Γ θStar θ * ((N : ℝ) / matrixFrobSq Γ) := by
          have h1 := mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 1 / 2)
          linarith [show (1 / 2 : ℝ) * (Real.exp (-c₇ * B) *
              (detDistH Γ θStar θ * ((N : ℝ) / matrixFrobSq Γ))) =
            ((1 / 2 : ℝ) * Real.exp (-c₇ * B) * detDistH Γ θStar θ) *
              ((N : ℝ) / matrixFrobSq Γ) by ring]
        exact hc₆_d_le.trans (hprod_ge.trans (hcomb.trans hlb))
    have hext_prob := hext hT Γ θStar θ B z x0 hBound hxi hExc hθ
    have htail_le : C₇ * Real.exp (-Real.exp (-c₇ * B) * detDistH Γ θStar θ) ≤
        C₇ * Real.exp (-Real.exp (-c₆ * B) * detDist Γ θStar θ) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₇.le
      nlinarith [hc₆_d_le, mul_nonneg (Real.exp_pos (-c₇ * B)).le hdH_nn]
    exact (by linarith : 1 - C₇ * Real.exp (-Real.exp (-c₆ * B) * detDist Γ θStar θ) ≤
      1 - C₇ * Real.exp (-Real.exp (-c₇ * B) * detDistH Γ θStar θ)).trans
      (hext_prob.trans (finProb_mono (trajProb_nonneg Γ θStar z x0) hsub))

/-- Fixed-model random-to-deterministic distance transfer (`2 ≤ T`): constants `c₆, C₆ > 0` depend
only on `(|θStar.xi|, c_exc)` and hold uniformly over all `θ ∈ paramSpace N T k B` and initial
states `x0`. -/
theorem rand_to_det_separation_of_model {N T k : ℕ} (hT : 2 ≤ T)
    {Γ : Matrix (Fin N) (Fin N) ℝ} {θStar : ModelParam N T} {B c_exc : ℝ}
    {z : Fin T → Fin N → Bool}
    (hBound : HasBoundedInteraction Γ θStar B)
    (hExc : HasExcitableInterventions k B c_exc θStar z) :
    ∃ c₆ > 0, ∃ C₆ > 0,
      ∀ (θ : ModelParam N T), θ ∈ paramSpace N T k B →
      ∀ (x0 : Fin N → Bool),
        1 - C₆ * Real.exp (-Real.exp (-c₆ * B) * detDist Γ θStar θ) ≤
          finProb (trajProb Γ θStar z x0)
            {x | Real.exp (-c₆ * B) * detDist Γ θStar θ ≤ randDist Γ θStar θ z x0 x} := by
  obtain ⟨c₆, hc₆, C₆, hC₆, hr2d⟩ :=
    rand_to_det_separation (abs_nonneg θStar.xi) hBound.2.2.2.2.1 c_exc
  exact ⟨c₆, hc₆, C₆, hC₆, fun θ hθ x0 ↦ hr2d hT Γ θStar θ B z x0 hBound le_rfl hExc hθ⟩

end RandToDet

/-! ### 5. Pointwise deterministic separation (Lemma 2) -/
section PointwiseDeterministic

/-- Uniform Dobrushin-margin pointwise deterministic separation bound (`2 ≤ T`): for any `0 ≤ α < 1`
and `c_exc : ℝ`, there exist constants `c₂, C₂ > 0` depending only on `(α, c_exc)` such that under
Assumptions 1–3 (`HasLowRankLatent`, `HasBoundedInteraction`, `HasExcitableInterventions`) with
`|θStar.xi| ≤ α`, for every `θ ∈ paramSpace N T k B` and `0 < u₂` with `u₂² ≤ detDist Γ θStar θ`,
`seqMpleObj Γ θStar z x0 x + exp(-c₂ B) u₂² ≤ seqMpleObj Γ θ z x0 x` holds with probability at
least `1 - C₂ log(N T) exp(-exp(-c₂ B) u₂²)`. -/
theorem pointwise_deterministic_separation {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (c_exc : ℝ) :
    ∃ c₂ > 0, ∃ C₂ > 0,
      ∀ {N T k : ℕ}, 2 ≤ T → ∀ (Γ : Matrix (Fin N) (Fin N) ℝ)
        (θStar θ : ModelParam N T) (B : ℝ) (z : Fin T → Fin N → Bool) (x0 : Fin N → Bool),
        HasLowRankLatent k θStar → HasBoundedInteraction Γ θStar B → |θStar.xi| ≤ α →
        HasExcitableInterventions k B c_exc θStar z → θ ∈ paramSpace N T k B →
        ∀ u₂ : ℝ, 0 < u₂ → u₂ ^ 2 ≤ detDist Γ θStar θ →
          1 - C₂ * Real.log ((N : ℝ) * (T : ℝ)) * Real.exp (-Real.exp (-c₂ * B) * u₂ ^ 2) ≤
            finProb (trajProb Γ θStar z x0)
              {x | seqMpleObj Γ θStar z x0 x + Real.exp (-c₂ * B) * u₂ ^ 2 ≤
                seqMpleObj Γ θ z x0 x} := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hrand⟩ := pointwise_random_separation hα0 hα1
  obtain ⟨c₆, hc₆, C₆, hC₆, hr2d⟩ := rand_to_det_separation hα0 hα1 c_exc
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c₂ : ℝ := c₁ + c₆
  let C₂ : ℝ := C₁ + C₆ / Real.log 2
  refine ⟨c₂, by positivity, C₂, by positivity, ?_⟩
  intro N T k hT Γ θStar θ B z x0 hLow hBound hxi hExc hθ u₂ hu₂ hu₂_le
  have hT1 : 1 ≤ T := by omega
  rcases (hasBoundedInteraction_iff Γ θStar B).mp hBound with ⟨_, hΓ_diag, hΓ_inf, hB1, _⟩
  have hN2 : 2 ≤ N := two_le_of_diag_zero_of_infNorm_eq_one hΓ_diag hΓ_inf
  have hlog_ge : Real.log 2 ≤ Real.log ((N : ℝ) * (T : ℝ)) :=
    log_two_le_log_mul_of_le hN2 hT1
  let u₁ : ℝ := Real.sqrt (Real.exp (-c₆ * B) * u₂ ^ 2)
  have hu₁_pos : 0 < u₁ := Real.sqrt_pos.mpr (by positivity)
  have hu₁_sq : u₁ ^ 2 = Real.exp (-c₆ * B) * u₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hc₂_eq : Real.exp (-c₁ * B) * u₁ ^ 2 = Real.exp (-c₂ * B) * u₂ ^ 2 := by
    rw [hu₁_sq, ← mul_assoc, ← Real.exp_add]
    congr 2; dsimp only [c₂]; ring
  let E_sep : Set (Fin T → Fin N → Bool) :=
    {x | seqMpleObj Γ θStar z x0 x + Real.exp (-c₂ * B) * u₂ ^ 2 ≤ seqMpleObj Γ θ z x0 x}
  let E_bad1 : Set (Fin T → Fin N → Bool) :=
    {x | seqMpleObj Γ θ z x0 x < seqMpleObj Γ θStar z x0 x + Real.exp (-c₁ * B) * u₁ ^ 2 ∧
      u₁ ^ 2 ≤ randDist Γ θStar θ z x0 x}
  let E_r2d : Set (Fin T → Fin N → Bool) :=
    {x | Real.exp (-c₆ * B) * detDist Γ θStar θ ≤ randDist Γ θStar θ z x0 x}
  have hsub : E_sepᶜ ⊆ E_bad1 ∪ E_r2dᶜ := fun x hx ↦ by
    simp only [E_sep, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
    by_cases hxr : x ∈ E_r2d
    · refine Or.inl ⟨by linarith [hc₂_eq], ?_⟩
      rw [hu₁_sq]
      exact (mul_le_mul_of_nonneg_left hu₂_le (Real.exp_pos _).le).trans hxr
    · exact Or.inr hxr
  have h1 := hrand hT1 Γ θStar θ B z x0 hBound hxi (hBound.mem_paramSpace hLow) hθ u₁ hu₁_pos
  change finProb (trajProb Γ θStar z x0) E_bad1 ≤ _ at h1
  rw [show -Real.exp (-c₁ * B) * u₁ ^ 2 = -Real.exp (-c₂ * B) * u₂ ^ 2 by linarith [hc₂_eq]] at h1
  have h2_compl : finProb (trajProb Γ θStar z x0) E_r2dᶜ ≤
      C₆ * Real.exp (-Real.exp (-c₆ * B) * detDist Γ θStar θ) := by
    have h2 := hr2d hT Γ θStar θ B z x0 hBound hxi hExc hθ
    linarith [finProb_compl (trajProb_sum_eq_one Γ θStar z x0) E_r2d]
  have h2_le : finProb (trajProb Γ θStar z x0) E_r2dᶜ ≤
      (C₆ / Real.log 2) * Real.log ((N : ℝ) * (T : ℝ)) *
        Real.exp (-Real.exp (-c₂ * B) * u₂ ^ 2) := by
    refine h2_compl.trans ?_
    have hexp_le : Real.exp (-Real.exp (-c₆ * B) * detDist Γ θStar θ) ≤
        Real.exp (-Real.exp (-c₂ * B) * u₂ ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hc₂_le_c₆ : Real.exp (-c₂ * B) ≤ Real.exp (-c₆ * B) :=
        Real.exp_le_exp.mpr (by dsimp only [c₂]; nlinarith)
      have hprod : Real.exp (-c₂ * B) * u₂ ^ 2 ≤ Real.exp (-c₆ * B) * detDist Γ θStar θ :=
        mul_le_mul hc₂_le_c₆ hu₂_le (sq_nonneg u₂) (Real.exp_pos _).le
      linarith
    have hC₆_log : C₆ ≤ (C₆ / Real.log 2) * Real.log ((N : ℝ) * (T : ℝ)) := by
      have hdiv1 : 1 ≤ Real.log ((N : ℝ) * (T : ℝ)) / Real.log 2 :=
        (one_le_div hlog2_pos).mpr hlog_ge
      nlinarith [show (C₆ / Real.log 2) * Real.log ((N : ℝ) * (T : ℝ)) =
        C₆ * (Real.log ((N : ℝ) * (T : ℝ)) / Real.log 2) by ring]
    exact mul_le_mul hC₆_log hexp_le (Real.exp_pos _).le
      (mul_nonneg (by positivity) (hlog2_pos.le.trans hlog_ge))
  have hp_nn := trajProb_nonneg Γ θStar z x0
  have hcompl_le : finProb (trajProb Γ θStar z x0) E_sepᶜ ≤
      C₂ * Real.log ((N : ℝ) * (T : ℝ)) * Real.exp (-Real.exp (-c₂ * B) * u₂ ^ 2) := by
    refine ((finProb_mono hp_nn hsub).trans (finProb_union_le hp_nn _ _)).trans ?_
    exact (add_le_add h1 h2_le).trans_eq (by dsimp only [C₂]; ring)
  change _ ≤ finProb (trajProb Γ θStar z x0) E_sep
  linarith [finProb_compl (trajProb_sum_eq_one Γ θStar z x0) E_sep]

/-- Fixed-model pointwise deterministic separation bound (`2 ≤ T`) under Assumptions 1–3: constants
`c₂, C₂ > 0` depend only on `(|θStar.xi|, c_exc)` and hold uniformly over all
`θ ∈ paramSpace N T k B`, initial states `x0`, and thresholds `0 < u₂` with
`u₂² ≤ detDist Γ θStar θ`. -/
theorem pointwise_deterministic_separation_of_model {N T k : ℕ} (hT : 2 ≤ T)
    {Γ : Matrix (Fin N) (Fin N) ℝ} {θStar : ModelParam N T} {B c_exc : ℝ}
    {z : Fin T → Fin N → Bool}
    (hLow : HasLowRankLatent k θStar)
    (hBound : HasBoundedInteraction Γ θStar B)
    (hExc : HasExcitableInterventions k B c_exc θStar z) :
    ∃ c₂ > 0, ∃ C₂ > 0,
      ∀ (θ : ModelParam N T), θ ∈ paramSpace N T k B →
      ∀ (x0 : Fin N → Bool) (u₂ : ℝ), 0 < u₂ → u₂ ^ 2 ≤ detDist Γ θStar θ →
        1 - C₂ * Real.log ((N : ℝ) * (T : ℝ)) * Real.exp (-Real.exp (-c₂ * B) * u₂ ^ 2) ≤
          finProb (trajProb Γ θStar z x0)
            {x | seqMpleObj Γ θStar z x0 x + Real.exp (-c₂ * B) * u₂ ^ 2 ≤
              seqMpleObj Γ θ z x0 x} := by
  obtain ⟨c₂, hc₂, C₂, hC₂, hdet⟩ :=
    pointwise_deterministic_separation (abs_nonneg θStar.xi) hBound.2.2.2.2.1 c_exc
  exact ⟨c₂, hc₂, C₂, hC₂, fun θ hθ x0 u₂ hu₂ hu₂_le ↦
    hdet hT Γ θStar θ B z x0 hLow hBound le_rfl hExc hθ u₂ hu₂ hu₂_le⟩

end PointwiseDeterministic

end Papers.arxiv_2607_14940
