module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Halder, Jaume de Haro, Supriya Pan,
   Emmanuel N. Saridakis, Tapan Saha, Subenoy Chakraborty, "Accelerating scaling solutions from
   dark matter particle creation", arXiv:2604.21770 (v2), https://arxiv.org/abs/2604.21770, DOI:
   https://doi.org/10.1016/j.physletb.2026.140483. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21770.StabilityTools

import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.PiecewiseSmooth
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Block-Upper-Triangular 4D Hurwitz Stability

Proves `isLocallyAsymptoticallyStable_blockUpper_of_hurwitz`, establishing local asymptotic
stability on `(ℝ × ℝ) × (ℝ × ℝ)` at equilibria `(p₀, 0)` whose Fréchet derivative has
block-upper-triangular form `(u, v) ↦ (M u + B v, (lam₁ v₁, lam₂ v₂))` with `M` Hurwitz
(`M.trace < 0`, `0 < M.det`) and `lam₁, lam₂ < 0`. Used to lift 2D Hurwitz attractors (`A₄`, `B₄`,
`E₅`) to the 4D FLRW baryon-and-radiation extended system in `Extended4D.lean`.

## Main declarations

* `isLocallyAsymptoticallyStable_blockUpper_of_hurwitz`

## Source correspondence

- Analytical ODE machinery supporting the 4D baryon+radiation stability remarks in Sec. 3
  (`Matter_Creation+interaction.tex`, lines 538–540, 655, 715, 776, 857, 928).

## Formalization notes

None.
-/

public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2604_21770

private def prodFinTwoCLE : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)
    ((ContinuousLinearMap.proj (0 : Fin 2)).prod (ContinuousLinearMap.proj (1 : Fin 2)))
    (fun ⟨_, _⟩ ↦ rfl) (fun y ↦ by ext i; fin_cases i <;> rfl)

private lemma prodFinTwoCLE_apply_zero (p : ℝ × ℝ) : prodFinTwoCLE p 0 = p.1 := rfl
private lemma prodFinTwoCLE_apply_one (p : ℝ × ℝ) : prodFinTwoCLE p 1 = p.2 := rfl

private lemma prod_norm_sq_le_sum_sq (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  change (max |p.1| |p.2|) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2
  rcases max_cases |p.1| |p.2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm, sq_abs] <;>
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

private lemma sum_sq_le_two_mul_prod_norm_sq (p : ℝ × ℝ) : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h1 : |p.1| ≤ ‖p‖ := le_max_left _ _
  have h2 : |p.2| ≤ ‖p‖ := le_max_right _ _
  nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2, norm_nonneg p]

private lemma prod_norm_eq_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) :
    prodFinTwoCLE (ODE.prodMatrixCLM M p) = M *ᵥ prodFinTwoCLE p := by
  ext i; fin_cases i <;> simp [prodFinTwoCLE_apply_zero, prodFinTwoCLE_apply_one,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma abs_dotProduct_mulVec_le (Q : Matrix (Fin 2) (Fin 2) ℝ) (p q : ℝ × ℝ) :
    |prodFinTwoCLE p ⬝ᵥ (Q *ᵥ prodFinTwoCLE q)| ≤
      (|Q 0 0| + |Q 0 1| + |Q 1 0| + |Q 1 1| + 1) * ‖p‖ * ‖q‖ := by
  have ht : ∀ a b c : ℝ, |a| ≤ ‖p‖ → |c| ≤ ‖q‖ → |a * (b * c)| ≤ |b| * ‖p‖ * ‖q‖ := by
    intro a b c ha hc; rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul ha hc (abs_nonneg c) (norm_nonneg p), abs_nonneg b]
  rw [show prodFinTwoCLE p ⬝ᵥ (Q *ᵥ prodFinTwoCLE q) =
      p.1 * (Q 0 0 * q.1) + p.1 * (Q 0 1 * q.2) +
        p.2 * (Q 1 0 * q.1) + p.2 * (Q 1 1 * q.2) by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, prodFinTwoCLE_apply_zero,
      prodFinTwoCLE_apply_one]; ring]
  have ha1 := abs_add_le
    (p.1 * (Q 0 0 * q.1) + p.1 * (Q 0 1 * q.2) + p.2 * (Q 1 0 * q.1))
    (p.2 * (Q 1 1 * q.2))
  nlinarith [ht p.1 (Q 0 0) q.1 (le_max_left _ _) (le_max_left _ _),
    ht p.1 (Q 0 1) q.2 (le_max_left _ _) (le_max_right _ _),
    ht p.2 (Q 1 0) q.1 (le_max_right _ _) (le_max_left _ _),
    ht p.2 (Q 1 1) q.2 (le_max_right _ _) (le_max_right _ _),
    abs_add_le (p.1 * (Q 0 0 * q.1) + p.1 * (Q 0 1 * q.2)) (p.2 * (Q 1 0 * q.1)),
    abs_add_le (p.1 * (Q 0 0 * q.1)) (p.1 * (Q 0 1 * q.2)), norm_nonneg p, norm_nonneg q]

private lemma lt_barrier_Icc_of_hasDerivWithinAt_nonpos {V V' : ℝ → ℝ} {T B : ℝ}
    (hV : ContinuousOn V (Icc 0 T)) (hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : V 0 < B) (hdec : ∀ s ∈ Ico 0 T, V s ≤ B → V' s ≤ 0) :
    ∀ t ∈ Icc 0 T, V t < B := fun t ht ↦ by
  by_contra hnot; push Not at hnot
  let S : Set ℝ := {s ∈ Icc 0 t | B ≤ V s}
  have hV_sub : ContinuousOn V (Icc 0 t) := hV.mono (Icc_subset_Icc_right ht.2)
  have hmem : sInf S ∈ S :=
    (hV_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV_sub.mono (Icc_subset_Icc_right hmem.1.2))
    (fun s hs ↦ hVd s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩)
    (fun s hs ↦ by
      have hlt : V s < B := by
        by_contra hge; push Not at hge
        exact not_le_of_gt hs.2
          (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hge⟩)
      simpa using hdec s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩ hlt.le)
    ⟨hmem.1.1, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle; linarith [hmem.2]

private lemma tendsto_const_mul_exp_neg_atTop (A : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun t : ℝ ↦ A * Real.exp (-μ * t)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq, mul_zero, neg_mul] using tendsto_const_nhds (x := A) |>.mul
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hμ))

private lemma blockUpper_quadForm_deriv
    {M : Matrix (Fin 2) (Fin 2) ℝ} {B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    {L : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ))}
    {F : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ)}
    {p₀ : ℝ × ℝ} {lam₁ lam₂ c : ℝ}
    (hL : ∀ u v : ℝ × ℝ, L (u, v) = (ODE.prodMatrixCLM M u + B v, (lam₁ * v.1, lam₂ * v.2)))
    {x : ℝ → (ℝ × ℝ) × (ℝ × ℝ)} {t : ℝ}
    (hx : HasDerivWithinAt x (F (x t)) (Ici t) t) :
    let Q := ODE.planarHurwitzLyapunov M
    let u' : ℝ × ℝ := (x t).1 - p₀
    let v' : ℝ × ℝ := (x t).2
    let e : (ℝ × ℝ) × (ℝ × ℝ) := F (x t) - L (x t - (p₀, 0))
    HasDerivWithinAt
      (fun s ↦ prodFinTwoCLE ((x s).1 - p₀) ⬝ᵥ (Q *ᵥ prodFinTwoCLE ((x s).1 - p₀)) +
        c * ((x s).2.1 ^ 2 + (x s).2.2 ^ 2))
      (2 * M.trace * M.det * (u'.1 ^ 2 + u'.2 ^ 2) +
        2 * (prodFinTwoCLE (B v') ⬝ᵥ (Q *ᵥ prodFinTwoCLE u')) +
        2 * (prodFinTwoCLE e.1 ⬝ᵥ (Q *ᵥ prodFinTwoCLE u')) +
        2 * c * (lam₁ * v'.1 ^ 2 + lam₂ * v'.2 ^ 2) +
        2 * c * (v'.1 * e.2.1 + v'.2 * e.2.2))
      (Ici t) t := by
  intro Q u' v' e
  have hx1 : HasDerivWithinAt (fun s ↦ prodFinTwoCLE ((x s).1 - p₀))
      (prodFinTwoCLE (F (x t)).1) (Ici t) t := by
    have hf1 :=
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t hx
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', ContinuousLinearEquiv.coe_coe]
      using prodFinTwoCLE.hasFDerivAt.comp_hasDerivWithinAt t (hf1.sub_const p₀)
  have hq1 := ODE.hasDerivWithinAt_dotProduct_mulVec_finTwo Q hx1
  have hsplit : prodFinTwoCLE (F (x t)).1 = M *ᵥ prodFinTwoCLE u' +
      (prodFinTwoCLE (B v') + prodFinTwoCLE e.1) := by
    have he1 : (F (x t)).1 = ODE.prodMatrixCLM M u' + (B v' + e.1) := by
      have hpt : x t - (p₀, (0 : ℝ × ℝ)) = (u', v') := by ext <;> simp [u', v']
      have hsub : e.1 = (F (x t)).1 - (L (u', v')).1 := by simp [e, hpt]
      have hLp : (L (u', v')).1 = ODE.prodMatrixCLM M u' + B v' := congrArg Prod.fst (hL u' v')
      rw [hsub, ← add_assoc, ← hLp, add_sub_cancel]
    rw [he1, map_add, map_add, prod_norm_eq_mulVec]
  have hlin : (M *ᵥ prodFinTwoCLE u') ⬝ᵥ (Q *ᵥ prodFinTwoCLE u') +
      prodFinTwoCLE u' ⬝ᵥ (Q *ᵥ (M *ᵥ prodFinTwoCLE u')) =
      2 * M.trace * M.det * (u'.1 ^ 2 + u'.2 ^ 2) := by
    rw [show (M *ᵥ prodFinTwoCLE u') ⬝ᵥ (Q *ᵥ prodFinTwoCLE u') +
          prodFinTwoCLE u' ⬝ᵥ (Q *ᵥ (M *ᵥ prodFinTwoCLE u')) =
          prodFinTwoCLE u' ⬝ᵥ ((Q * M + Mᵀ * Q) *ᵥ prodFinTwoCLE u') by
        simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]; ring,
      ODE.planarHurwitzLyapunov_mul_add_transpose_mul]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, prodFinTwoCLE_apply_zero,
      prodFinTwoCLE_apply_one]; ring
  have hsym : ∀ z : Fin 2 → ℝ, prodFinTwoCLE u' ⬝ᵥ (Q *ᵥ z) = z ⬝ᵥ (Q *ᵥ prodFinTwoCLE u') := by
    intro z
    have h01 : Q 0 1 = Q 1 0 := by
      simpa using congrFun (congrFun (ODE.planarHurwitzLyapunov_transpose M) 1) 0
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01]; ring
  have hq1' : HasDerivWithinAt
      (fun s ↦ prodFinTwoCLE ((x s).1 - p₀) ⬝ᵥ (Q *ᵥ prodFinTwoCLE ((x s).1 - p₀)))
      (2 * M.trace * M.det * (u'.1 ^ 2 + u'.2 ^ 2) +
        2 * (prodFinTwoCLE (B v') ⬝ᵥ (Q *ᵥ prodFinTwoCLE u')) +
        2 * (prodFinTwoCLE e.1 ⬝ᵥ (Q *ᵥ prodFinTwoCLE u')))
      (Ici t) t := by
    refine hq1.congr_deriv ?_
    rw [hsplit, add_dotProduct, add_dotProduct, Matrix.mulVec_add, Matrix.mulVec_add,
      dotProduct_add, dotProduct_add, hsym (prodFinTwoCLE (B v')), hsym (prodFinTwoCLE e.1)]
    dsimp only [u', v'] at hlin ⊢
    linarith
  have hv1 : HasDerivWithinAt (fun s ↦ (x s).2.1) (F (x t)).2.1 (Ici t) t := by
    have hd := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)) |>.hasFDerivAt.comp_hasDerivWithinAt t hx
    simpa [Function.comp_def] using hd
  have hv2 : HasDerivWithinAt (fun s ↦ (x s).2.2) (F (x t)).2.2 (Ici t) t := by
    have hd := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)) |>.hasFDerivAt.comp_hasDerivWithinAt t hx
    simpa [Function.comp_def] using hd
  have hq2 : HasDerivWithinAt (fun s ↦ c * ((x s).2.1 ^ 2 + (x s).2.2 ^ 2))
      (2 * c * (lam₁ * v'.1 ^ 2 + lam₂ * v'.2 ^ 2) +
        2 * c * (v'.1 * e.2.1 + v'.2 * e.2.2)) (Ici t) t := by
    have hsq := ((hv1.pow 2).add (hv2.pow 2)).const_mul c
    refine hsq.congr_deriv ?_
    have hpt : x t - (p₀, (0 : ℝ × ℝ)) = (u', v') := by ext <;> simp [u', v']
    have he21 : (F (x t)).2.1 = lam₁ * v'.1 + e.2.1 := by
      have hsub : e.2.1 = (F (x t)).2.1 - (L (u', v')).2.1 := by simp [e, hpt]
      have hLp : (L (u', v')).2.1 = lam₁ * v'.1 := congrArg (fun q ↦ q.2.1) (hL u' v')
      linarith
    have he22 : (F (x t)).2.2 = lam₂ * v'.2 + e.2.2 := by
      have hsub : e.2.2 = (F (x t)).2.2 - (L (u', v')).2.2 := by simp [e, hpt]
      have hLp : (L (u', v')).2.2 = lam₂ * v'.2 := congrArg (fun q ↦ q.2.2) (hL u' v')
      linarith
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, v']
    rw [he21, he22]
    dsimp only [v']
    ring
  exact (hq1'.add hq2).congr_deriv (by ring)

private lemma continuousOn_blockUpperQuadForm (Q : Matrix (Fin 2) (Fin 2) ℝ) (p₀ : ℝ × ℝ) (c : ℝ)
    {x : ℝ → (ℝ × ℝ) × (ℝ × ℝ)} {s : Set ℝ} (hx : ContinuousOn x s) :
    ContinuousOn (fun r ↦ prodFinTwoCLE ((x r).1 - p₀) ⬝ᵥ (Q *ᵥ prodFinTwoCLE ((x r).1 - p₀)) +
      c * ((x r).2.1 ^ 2 + (x r).2.2 ^ 2)) s :=
  (show Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      prodFinTwoCLE (q.1 - p₀) ⬝ᵥ (Q *ᵥ prodFinTwoCLE (q.1 - p₀)) +
        c * (q.2.1 ^ 2 + q.2.2 ^ 2) by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, prodFinTwoCLE_apply_zero,
      prodFinTwoCLE_apply_one]; fun_prop).comp_continuousOn hx

private lemma blockUpper_step_arith {T1 T2 T3 T4 T5 U W D Vq γ KB Bnorm c η lam μ Cmax : ℝ}
    (hγ : 0 < γ) (hW : 0 ≤ W)
    (h1 : T1 = -2 * γ * U)
    (h2 : T2 ≤ (γ / 2) * U + (2 * KB ^ 2 * Bnorm ^ 2 / γ) * W)
    (h3 : T3 ≤ 2 * KB * η * D)
    (h4 : T4 ≤ -2 * c * lam * W)
    (h5 : T5 ≤ 4 * c * η * D)
    (hη : (2 * KB + 4 * c) * η * D ≤ (γ / 2) * (U + W))
    (hclam : 2 * c * lam = 4 * KB ^ 2 * Bnorm ^ 2 / γ + 2 * γ)
    (hV : Vq ≤ Cmax * (U + W))
    (hμC : μ * Cmax = γ)
    (hμ : 0 ≤ μ) :
    T1 + T2 + T3 + T4 + T5 ≤ -μ * Vq := by
  have hX : 0 ≤ (2 * KB ^ 2 * Bnorm ^ 2 / γ) * W := mul_nonneg (by positivity) hW
  have hgW : 0 ≤ γ * W := mul_nonneg hγ.le hW
  have h4' : T4 ≤ -2 * ((2 * KB ^ 2 * Bnorm ^ 2 / γ) * W) - 2 * (γ * W) := by
    have hmul : 2 * c * lam * W =
        2 * ((2 * KB ^ 2 * Bnorm ^ 2 / γ) * W) + 2 * (γ * W) := by
      calc 2 * c * lam * W = (2 * c * lam) * W := by ring
        _ = (4 * KB ^ 2 * Bnorm ^ 2 / γ + 2 * γ) * W := by rw [hclam]
        _ = 2 * ((2 * KB ^ 2 * Bnorm ^ 2 / γ) * W) + 2 * (γ * W) := by ring
    linarith
  have h1' : T1 = -2 * (γ * U) := by rw [h1]; ring
  have h2' : T2 ≤ (γ * U) / 2 + (2 * KB ^ 2 * Bnorm ^ 2 / γ) * W := by
    linarith [show (γ / 2) * U = (γ * U) / 2 by ring]
  have h12 : T1 + T2 + T4 ≤ -(3 / 2) * (γ * U) - 2 * (γ * W) := by linarith
  have h35 : T3 + T5 ≤ (γ * U) / 2 + (γ * W) / 2 := by
    have hsum : 2 * KB * η * D + 4 * c * η * D = (2 * KB + 4 * c) * η * D := by ring
    have hrhs : (γ / 2) * (U + W) = (γ * U) / 2 + (γ * W) / 2 := by ring
    linarith
  have hV' : -(γ * U) - (γ * W) ≤ -μ * Vq := by
    have hm := mul_le_mul_of_nonneg_left hV hμ
    rw [← mul_assoc, hμC] at hm
    linarith [show γ * (U + W) = γ * U + γ * W by ring]
  linarith

/-- **Block-Upper-Triangular 4D Hurwitz Stability Theorem**: if `F (p₀, 0) = 0` and `F` has
Fréchet derivative `L` at `(p₀, 0)` of block-upper-triangular form
`(u, v) ↦ (M u + B v, (lam₁ v₁, lam₂ v₂))` with `M.trace < 0`, `0 < M.det`, `lam₁ < 0`, and
`lam₂ < 0`, then `(p₀, 0)` is locally asymptotically stable for `F`. -/
theorem isLocallyAsymptoticallyStable_blockUpper_of_hurwitz
    {F : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ)}
    {p₀ : ℝ × ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ} {B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)}
    {L : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ))} {lam₁ lam₂ : ℝ}
    (hF0 : F (p₀, 0) = 0) (hF' : HasFDerivAt F L (p₀, 0))
    (hL : ∀ u v : ℝ × ℝ, L (u, v) = (ODE.prodMatrixCLM M u + B v, (lam₁ * v.1, lam₂ * v.2)))
    (htr : M.trace < 0) (hdet : 0 < M.det) (hlam₁ : lam₁ < 0) (hlam₂ : lam₂ < 0) :
    ODE.IsLocallyAsymptoticallyStable F (p₀, 0) := by
  let Q := ODE.planarHurwitzLyapunov M
  let C : ℝ := M.det + (Mᵀ * M).trace
  have htrM : 0 ≤ (Mᵀ * M).trace := by
    rw [ODE.trace_transpose_mul_self_finTwo]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  let γ : ℝ := (-M.trace) * M.det
  have hγ : 0 < γ := mul_pos (neg_pos.mpr htr) hdet
  let KB : ℝ := |Q 0 0| + |Q 0 1| + |Q 1 0| + |Q 1 1| + 1
  have hKB : 0 < KB := by positivity
  let lam : ℝ := min (-lam₁) (-lam₂)
  have hlam : 0 < lam := lt_min (neg_pos.mpr hlam₁) (neg_pos.mpr hlam₂)
  let c : ℝ := (2 * KB ^ 2 * ‖B‖ ^ 2 / γ + γ) / lam
  have hc : 0 < c := div_pos (by positivity) hlam
  let η : ℝ := γ / (2 * (2 * KB + 4 * c))
  have hη : 0 < η := div_pos hγ (by positivity)
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hF'.isLittleO) hη)
  let Cmax : ℝ := max C c
  have hCmax : 0 < Cmax := lt_max_of_lt_left hC
  let mmin : ℝ := min M.det c
  have hmmin : 0 < mmin := lt_min hdet hc
  let μ : ℝ := γ / Cmax
  have hμ : 0 < μ := div_pos hγ hCmax
  let V : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦
    prodFinTwoCLE (q.1 - p₀) ⬝ᵥ (Q *ᵥ prodFinTwoCLE (q.1 - p₀)) +
      c * (q.2.1 ^ 2 + q.2.2 ^ 2)
  have hV_low : ∀ q : (ℝ × ℝ) × (ℝ × ℝ), mmin * ‖q - (p₀, 0)‖ ^ 2 ≤ V q := fun q ↦ by
    have hq1 : M.det * ‖q.1 - p₀‖ ^ 2 ≤
        prodFinTwoCLE (q.1 - p₀) ⬝ᵥ (Q *ᵥ prodFinTwoCLE (q.1 - p₀)) :=
      (mul_le_mul_of_nonneg_left (prod_norm_sq_le_sum_sq (q.1 - p₀)) hdet.le).trans
        (ODE.planarHurwitzLyapunov_quadForm_lower M (prodFinTwoCLE (q.1 - p₀)))
    have hq2 : c * ‖q.2‖ ^ 2 ≤ c * (q.2.1 ^ 2 + q.2.2 ^ 2) :=
      mul_le_mul_of_nonneg_left (prod_norm_sq_le_sum_sq q.2) hc.le
    have hn : ‖q - (p₀, 0)‖ ^ 2 ≤ ‖q.1 - p₀‖ ^ 2 + ‖q.2‖ ^ 2 := by
      change (max ‖q.1 - p₀‖ ‖q.2 - 0‖) ^ 2 ≤ ‖q.1 - p₀‖ ^ 2 + ‖q.2‖ ^ 2
      rw [sub_zero]
      rcases max_cases ‖q.1 - p₀‖ ‖q.2‖ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
      · linarith [sq_nonneg ‖q.2‖]
      · linarith [sq_nonneg ‖q.1 - p₀‖]
    have h1 : mmin * ‖q.1 - p₀‖ ^ 2 ≤ M.det * ‖q.1 - p₀‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : mmin * ‖q.2‖ ^ 2 ≤ c * ‖q.2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hn hmmin.le
    dsimp only [V]
    linarith
  have hV_up : ∀ q : (ℝ × ℝ) × (ℝ × ℝ),
      V q ≤ Cmax * ((q.1 - p₀).1 ^ 2 + (q.1 - p₀).2 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2)) := fun q ↦ by
    have hu := ODE.planarHurwitzLyapunov_quadForm_upper M (prodFinTwoCLE (q.1 - p₀))
    simp only [prodFinTwoCLE_apply_zero, prodFinTwoCLE_apply_one] at hu
    have h1 : C * ((q.1 - p₀).1 ^ 2 + (q.1 - p₀).2 ^ 2) ≤
        Cmax * ((q.1 - p₀).1 ^ 2 + (q.1 - p₀).2 ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h2 : c * (q.2.1 ^ 2 + q.2.2 ^ 2) ≤ Cmax * (q.2.1 ^ 2 + q.2.2 ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    dsimp only [V]
    linarith
  have hV_up_norm : ∀ q : (ℝ × ℝ) × (ℝ × ℝ), V q ≤ 4 * Cmax * ‖q - (p₀, 0)‖ ^ 2 := fun q ↦ by
    have h1 := sum_sq_le_two_mul_prod_norm_sq (q.1 - p₀)
    have h2 := sum_sq_le_two_mul_prod_norm_sq q.2
    have hn1 : ‖q.1 - p₀‖ ≤ ‖q - (p₀, 0)‖ := le_max_left _ _
    have hn2 : ‖q.2‖ ≤ ‖q - (p₀, 0)‖ := by
      have : ‖q.2 - 0‖ ≤ ‖q - (p₀, 0)‖ := le_max_right _ _
      simpa using this
    have hsq1 : ‖q.1 - p₀‖ ^ 2 ≤ ‖q - (p₀, 0)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn1 2
    have hsq2 : ‖q.2‖ ^ 2 ≤ ‖q - (p₀, 0)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn2 2
    have hmul : Cmax * ((q.1 - p₀).1 ^ 2 + (q.1 - p₀).2 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2)) ≤
        4 * Cmax * ‖q - (p₀, 0)‖ ^ 2 := by
      have hs : (q.1 - p₀).1 ^ 2 + (q.1 - p₀).2 ^ 2 + (q.2.1 ^ 2 + q.2.2 ^ 2) ≤
          4 * ‖q - (p₀, 0)‖ ^ 2 := by linarith
      exact (mul_le_mul_of_nonneg_left hs hCmax.le).trans_eq (by ring)
    exact (hV_up q).trans hmul
  have hV_dec : ∀ q : (ℝ × ℝ) × (ℝ × ℝ), ‖q - (p₀, 0)‖ < ρ →
      let u' : ℝ × ℝ := q.1 - p₀
      let v' : ℝ × ℝ := q.2
      let e : (ℝ × ℝ) × (ℝ × ℝ) := F q - L (q - (p₀, 0))
      2 * M.trace * M.det * (u'.1 ^ 2 + u'.2 ^ 2) +
        2 * (prodFinTwoCLE (B v') ⬝ᵥ (Q *ᵥ prodFinTwoCLE u')) +
        2 * (prodFinTwoCLE e.1 ⬝ᵥ (Q *ᵥ prodFinTwoCLE u')) +
        2 * c * (lam₁ * v'.1 ^ 2 + lam₂ * v'.2 ^ 2) +
        2 * c * (v'.1 * e.2.1 + v'.2 * e.2.2) ≤ -μ * V q := fun q hq ↦ by
    dsimp only
    let u' : ℝ × ℝ := q.1 - p₀
    let v' : ℝ × ℝ := q.2
    let e : (ℝ × ℝ) × (ℝ × ℝ) := F q - L (q - (p₀, 0))
    have hrem : ‖e‖ ≤ η * ‖q - (p₀, 0)‖ := by
      simpa only [e, hF0, sub_zero] using hρ_ball (y := q) (by rwa [dist_eq_norm])
    have he1 : ‖e.1‖ ≤ η * ‖q - (p₀, 0)‖ := (le_max_left ‖e.1‖ ‖e.2‖).trans hrem
    have he2 : ‖e.2‖ ≤ η * ‖q - (p₀, 0)‖ := (le_max_right ‖e.1‖ ‖e.2‖).trans hrem
    have hu_le : ‖u'‖ ≤ ‖q - (p₀, 0)‖ := le_max_left _ _
    have hv_le : ‖v'‖ ≤ ‖q - (p₀, 0)‖ := by
      have : ‖q.2 - 0‖ ≤ ‖q - (p₀, 0)‖ := le_max_right _ _
      simpa [v'] using this
    have hnorm_sq : ‖q - (p₀, 0)‖ ^ 2 ≤ (u'.1 ^ 2 + u'.2 ^ 2) + (v'.1 ^ 2 + v'.2 ^ 2) := by
      have h1 : ‖u'‖ ^ 2 ≤ u'.1 ^ 2 + u'.2 ^ 2 := prod_norm_sq_le_sum_sq u'
      have h2 : ‖v'‖ ^ 2 ≤ v'.1 ^ 2 + v'.2 ^ 2 := prod_norm_sq_le_sum_sq v'
      change (max ‖u'‖ ‖v' - 0‖) ^ 2 ≤ _
      rw [sub_zero]
      rcases max_cases ‖u'‖ ‖v'‖ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
      · linarith [sq_nonneg v'.1, sq_nonneg v'.2]
      · linarith [sq_nonneg u'.1, sq_nonneg u'.2]
    have hB_est : 2 * (prodFinTwoCLE (B v') ⬝ᵥ (Q *ᵥ prodFinTwoCLE u')) ≤
        (γ / 2) * (u'.1 ^ 2 + u'.2 ^ 2) +
          (2 * KB ^ 2 * ‖B‖ ^ 2 / γ) * (v'.1 ^ 2 + v'.2 ^ 2) := by
      have hdot := (abs_le.mp (abs_dotProduct_mulVec_le Q (B v') u')).2
      have hBv : ‖B v'‖ ≤ ‖B‖ * ‖v'‖ := B.le_opNorm v'
      have hyoung : 2 * (KB * (‖B‖ * ‖v'‖) * ‖u'‖) ≤
          (γ / 2) * ‖u'‖ ^ 2 + (2 * KB ^ 2 * ‖B‖ ^ 2 / γ) * ‖v'‖ ^ 2 := by
        have hsq : 0 ≤ (γ * ‖u'‖ - 2 * KB * ‖B‖ * ‖v'‖) ^ 2 / (2 * γ) :=
          div_nonneg (sq_nonneg _) (by positivity)
        have hid : (γ * ‖u'‖ - 2 * KB * ‖B‖ * ‖v'‖) ^ 2 / (2 * γ) =
            (γ / 2) * ‖u'‖ ^ 2 + (2 * KB ^ 2 * ‖B‖ ^ 2 / γ) * ‖v'‖ ^ 2 -
              2 * (KB * (‖B‖ * ‖v'‖) * ‖u'‖) := by
          field_simp [hγ.ne']; ring
        linarith
      have h1 : prodFinTwoCLE (B v') ⬝ᵥ (Q *ᵥ prodFinTwoCLE u') ≤
          KB * (‖B‖ * ‖v'‖) * ‖u'‖ :=
        hdot.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBv hKB.le) (norm_nonneg _))
      have h2 := mul_le_mul_of_nonneg_left (prod_norm_sq_le_sum_sq u') (by positivity : 0 ≤ γ / 2)
      have h3 := mul_le_mul_of_nonneg_left (prod_norm_sq_le_sum_sq v')
        (by positivity : 0 ≤ 2 * KB ^ 2 * ‖B‖ ^ 2 / γ)
      linarith
    have he1_est : 2 * (prodFinTwoCLE e.1 ⬝ᵥ (Q *ᵥ prodFinTwoCLE u')) ≤
        2 * KB * η * ‖q - (p₀, 0)‖ ^ 2 := by
      have hdot := (abs_le.mp (abs_dotProduct_mulVec_le Q e.1 u')).2
      have hprod : ‖e.1‖ * ‖u'‖ ≤ (η * ‖q - (p₀, 0)‖) * ‖q - (p₀, 0)‖ :=
        mul_le_mul he1 hu_le (norm_nonneg u') (by positivity)
      have hmul : prodFinTwoCLE e.1 ⬝ᵥ (Q *ᵥ prodFinTwoCLE u') ≤
          KB * η * ‖q - (p₀, 0)‖ ^ 2 := by
        refine hdot.trans ?_
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hprod hKB.le).trans_eq (by ring)
      linarith
    have he2_est : 2 * c * (v'.1 * e.2.1 + v'.2 * e.2.2) ≤
        4 * c * η * ‖q - (p₀, 0)‖ ^ 2 := by
      have hv1 : |v'.1| ≤ ‖v'‖ := le_max_left _ _
      have hv2 : |v'.2| ≤ ‖v'‖ := le_max_right _ _
      have ha1 : |e.2.1| ≤ ‖e.2‖ := le_max_left _ _
      have ha2 : |e.2.2| ≤ ‖e.2‖ := le_max_right _ _
      have hsum : v'.1 * e.2.1 + v'.2 * e.2.2 ≤ 2 * (‖q - (p₀, 0)‖ * (η * ‖q - (p₀, 0)‖)) := by
        have h1 : v'.1 * e.2.1 ≤ |v'.1 * e.2.1| := le_abs_self _
        have h2 : v'.2 * e.2.2 ≤ |v'.2 * e.2.2| := le_abs_self _
        rw [abs_mul] at h1 h2
        have hp1 : |v'.1| * |e.2.1| ≤ ‖q - (p₀, 0)‖ * (η * ‖q - (p₀, 0)‖) :=
          mul_le_mul (hv1.trans hv_le) (ha1.trans he2) (abs_nonneg _) (norm_nonneg _)
        have hp2 : |v'.2| * |e.2.2| ≤ ‖q - (p₀, 0)‖ * (η * ‖q - (p₀, 0)‖) :=
          mul_le_mul (hv2.trans hv_le) (ha2.trans he2) (abs_nonneg _) (norm_nonneg _)
        linarith
      exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * c)).trans_eq (by ring)
    have herr_sum : (2 * KB + 4 * c) * η * ‖q - (p₀, 0)‖ ^ 2 ≤
        (γ / 2) * ((u'.1 ^ 2 + u'.2 ^ 2) + (v'.1 ^ 2 + v'.2 ^ 2)) := by
      have hcoef : (2 * KB + 4 * c) * η = γ / 2 := by
        have hpos : 2 * KB + 4 * c ≠ 0 := by positivity
        dsimp [η]; field_simp [hpos]
      rw [hcoef]
      exact mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
    have hdiag : 2 * c * (lam₁ * v'.1 ^ 2 + lam₂ * v'.2 ^ 2) ≤
        -2 * c * lam * (v'.1 ^ 2 + v'.2 ^ 2) := by
      have h1 : lam₁ * v'.1 ^ 2 ≤ -lam * v'.1 ^ 2 :=
        mul_le_mul_of_nonneg_right
          (by have : lam ≤ -lam₁ := min_le_left _ _; linarith) (sq_nonneg _)
      have h2 : lam₂ * v'.2 ^ 2 ≤ -lam * v'.2 ^ 2 :=
        mul_le_mul_of_nonneg_right
          (by have : lam ≤ -lam₂ := min_le_right _ _; linarith) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 2 * c)).trans_eq
        (by ring)
    have hc_lam : 2 * c * lam = 4 * KB ^ 2 * ‖B‖ ^ 2 / γ + 2 * γ := by
      dsimp [c]; field_simp [hlam.ne']; ring
    have hmu_eq : μ * Cmax = γ := by dsimp [μ]; field_simp [hCmax.ne']
    exact blockUpper_step_arith hγ (by positivity)
      (show 2 * M.trace * M.det * (u'.1 ^ 2 + u'.2 ^ 2) =
        -2 * γ * (u'.1 ^ 2 + u'.2 ^ 2) by dsimp [γ]; ring)
      hB_est he1_est hdiag he2_est herr_sum hc_lam (hV_up q) hmu_eq hμ.le
  have hV_init : ∀ {r : ℝ} {q : (ℝ × ℝ) × (ℝ × ℝ)},
      0 < r → ‖q - (p₀, 0)‖ < Real.sqrt (mmin / (4 * Cmax)) * r →
      V q < mmin * r ^ 2 := fun {r q} _ hq ↦ by
    have hsq := sq_lt_sq' (by linarith [norm_nonneg (q - (p₀, 0))]) hq
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    exact (hV_up_norm q).trans_lt
      ((mul_lt_mul_of_pos_left hsq (by positivity : 0 < 4 * Cmax)).trans_eq
        (by field_simp [hCmax.ne']))
  have hnorm_le_of_V : ∀ {r : ℝ} {q : (ℝ × ℝ) × (ℝ × ℝ)}, 0 < r → V q ≤ mmin * r ^ 2 →
      ‖q - (p₀, 0)‖ ≤ r := fun {r q} hr hVq ↦
    le_of_pow_le_pow_left₀ two_ne_zero hr.le
      (le_of_mul_le_mul_left ((hV_low q).trans hVq) hmmin)
  have hnorm_lt_of_V : ∀ {r : ℝ} {q : (ℝ × ℝ) × (ℝ × ℝ)}, 0 < r → V q < mmin * r ^ 2 →
      ‖q - (p₀, 0)‖ < r := fun {r q} hr hVq ↦
    lt_of_pow_lt_pow_left₀ 2 hr.le
      (lt_of_mul_lt_mul_left ((hV_low q).trans_lt hVq) hmmin.le)
  refine ⟨⟨hF0, fun ε hε ↦ ?_⟩, Real.sqrt (mmin / (4 * Cmax)) * (ρ / 2),
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (half_pos hρ), fun x hx hinit ↦ ?_⟩
  · let r : ℝ := min ε (ρ / 2)
    have hr : 0 < r := lt_min hε (half_pos hρ)
    refine ⟨Real.sqrt (mmin / (4 * Cmax)) * r,
      mul_pos (Real.sqrt_pos.mpr (by positivity)) hr, fun T _ x hx hinit t ht ↦ ?_⟩
    have hVt := lt_barrier_Icc_of_hasDerivWithinAt_nonpos
      (continuousOn_blockUpperQuadForm Q p₀ c hx.continuousOn)
      (fun s hs ↦ blockUpper_quadForm_deriv hL (hx.hasDerivWithinAt_Ici hs))
      (hV_init hr hinit)
      (fun s _ hVs ↦ (hV_dec (x s)
        ((hnorm_le_of_V hr hVs).trans_lt
          ((min_le_right _ _).trans_lt (half_lt_self hρ)))).trans
        (mul_nonpos_of_nonpos_of_nonneg (by linarith)
          ((mul_nonneg hmmin.le (sq_nonneg _)).trans (hV_low (x s))))) t ht
    exact (hnorm_lt_of_V hr hVt).trans_le (min_le_left _ _)
  · have hr : 0 < ρ / 2 := half_pos hρ
    have hlim_sq : Tendsto (fun t : ℝ ↦ ‖x t - (p₀, 0)‖ ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_mul_exp_neg_atTop (V (x 0) / mmin) hμ)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
            have hbar := ODE.le_of_hasDerivWithinAt_le_neg_below_barrier hμ
              (mul_pos hmmin (sq_pos_of_pos hr))
              (continuousOn_blockUpperQuadForm Q p₀ c hx.continuousOn)
              (fun s hs ↦ blockUpper_quadForm_deriv hL (hx.hasDerivWithinAt_Ici hs))
              (hV_init hr hinit).le
              (fun s _ hVs ↦ hV_dec (x s)
                ((hnorm_le_of_V hr hVs).trans_lt (half_lt_self hρ))) ht
            rw [sub_zero] at hbar
            rw [div_mul_eq_mul_div, le_div_iff₀ hmmin]
            have hmul : mmin * ‖x t - (p₀, 0)‖ ^ 2 ≤ V (x 0) * Real.exp (-μ * t) :=
              (hV_low (x t)).trans hbar.2
            linarith [mul_comm mmin (‖x t - (p₀, 0)‖ ^ 2)])
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hlim_sq

end Papers.arxiv_2604_21770
