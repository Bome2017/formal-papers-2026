module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Romano, Ole Morten Aamo, "The role of
   distributed friction dynamics on heave-induced motion of offshore drilling systems:
   modelling, analysis, and simulations", arXiv:2610.22189 (v3),
   https://arxiv.org/abs/2610.22189. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22189.LaminarGrowth
public import Papers.arxiv_2610_22189.SmallGainStability

/-!
# Global Small-Gain Stability, Input-to-State Stability, and Linear-Growth Remark

This module combines the local blow-up alternative (`LocalWellPosedness`), global laminar
well-posedness (`LaminarGrowth`), and small-gain box-invariance/ISS estimates (`SmallGainStability`)
to formalize Section 3.2.2 (, , Eqs. (57a)–(57b), (152))
of `arXiv:2610.22189v3` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_22189.c0NormState_eq_jointStateL1Norm`: exact equality between `c0NormState`
  and `jointStateL1Norm`.
* `Papers.arxiv_2610_22189.maximalExistenceTime_eq_top_of_smallGain`: exclusion of finite-time
  explosion under the small-gain margin condition (`t_{max} = ∞`, ).
* `Papers.arxiv_2610_22189.thm_global_stability_and_iss`: full global boundedness and ISS
  theorem (, –`2`, and
  for `0 < R.ε`).
* `Papers.arxiv_2610_22189.remark_global_stability_linear_growth`: Neumann-resolvent box margin
  selection under global linear growth.
* `Papers.arxiv_2610_22189.global_iss_of_unrestricted_smallGain`: trajectory-level global
  boundedness and ISS corollary under box-independent growth bounds.

## Source correspondence

* `manuscript.tex` (`arXiv:2610.22189v3`), Section 3.2.2
  (, lines 728–780) and Appendix A.3.2 (,
  lines 1848–1853).

## Formalization Notes

See `Papers/arxiv_2610_22189/README.md` (`## Formalization Notes`) for full details:
* Eq. (152) (, line 1830) requires `0 < R.ε` for exponential fading
  memory; for general `R.ε ≥ 0`, the uniform ISS estimates of Eqs. (57a)–(57b) hold
  unconditionally in `R.ε`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22189

open Set Real Matrix MeasureTheory Filter
open scoped ENNReal Topology

/-! ### 1. Equivalence of `C^0([0, 1]; ℓ^1)` norms and exclusion of finite-time blow-up -/

/-- Exact identity between `c0NormState X w` and `jointStateL1Norm X w`. -/
theorem c0NormState_eq_jointStateL1Norm {n₁ n₂ : ℕ}
    (X : ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → Fin 8 → ℝ) :
    c0NormState X w = jointStateL1Norm X w := by
  change sSup ((fun z ↦ l1NormState (X z) (w z)) '' Icc (0 : ℝ) 1) = jointStateL1Norm X w
  rw [jointStateL1Norm_def]
  exact congrArg sSup <| Set.image_congr fun z _ ↦ by
    rw [l1NormState_def, l1NormX_eq_sum, l1NormW_eq_sum]

private theorem h0_bdd_l1 {nU : ℕ}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ}
    (hH0_bdd : BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ))) :
    ∃ M_H ≥ 0, ∀ t ≥ 0, l1NormW (H 0 0 (U t)) ≤ M_H := by
  obtain ⟨MH, hMH⟩ := hH0_bdd
  refine ⟨2 * √2 * max 0 MH, by positivity, fun t ht ↦ ?_⟩
  rw [l1NormW_eq_sum]
  exact (norm_toLp_fin8_l1_equiv (H 0 0 (U t))).2.trans <|
    mul_le_mul_of_nonneg_left ((hMH ⟨t, ht, rfl⟩).trans (le_max_right 0 MH)) (by positivity)

private theorem g0_contOn_Icc {n₁ n₂ : ℕ}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    (hG_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      Gsrc q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun z ↦ Gsrc 0 0 z) (Icc 0 1) :=
  hG_cont.comp ((continuous_const (y := (0 : FrBDIdx n₁ n₂ → ℝ))).prodMk
    ((continuous_const (y := (0 : Fin 8 → ℝ))).prodMk continuous_id)).continuousOn
    fun _ hz ↦ ⟨trivial, trivial, hz⟩

private theorem x0_coord_contOn {n₁ n₂ : ℕ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ}
    (hX₀_cont : ContinuousOn X₀ (Icc 0 1)) (k : FrBDIdx n₁ n₂) :
    ContinuousOn (fun z ↦ X₀ z k) (Icc 0 1) :=
  (continuous_apply k).comp_continuousOn hX₀_cont

/-- Exclusion of finite-time blow-up under the small-gain condition: `maximalExistenceTime = ⊤`,
giving a unique global generalised solution
remaining strictly inside `riemannStrictBox wBar` with the causal resolvent and uniform `ℓ^1` state
bounds. -/
theorem maximalExistenceTime_eq_top_of_smallGain {n₁ n₂ nU : ℕ}
    (R : KelvinVoigtRheology n₁ n₂) {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1))
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    (hμ_lip : ∀ M ≥ 0, ∃ L_μ ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v₁ v₂,
      |v₁| ≤ M → |v₂| ≤ M → |R.μ v₁ z - R.μ v₂ z| ≤ L_μ * |v₁ - v₂|)
    {wBar ψ0 φ0 φf : Fin 4 → ℝ} {ψ φ : Fin 4 → Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    (hψ0_nn : ∀ i, 0 ≤ ψ0 i) (hψ_nn : ∀ i j, 0 ≤ ψ i j)
    (hφ0_nn : ∀ i, 0 ≤ φ0 i) (hφ_nn : ∀ i j, 0 ≤ φ i j) (hφf_nn : ∀ i, 0 ≤ φf i)
    (hη : IsEtaPartition η)
    (hρ : spectralRadius ℂ
      ((thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)).map Complex.ofRealHom) < 1)
    (hG_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      Gsrc q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    (hG_lip : ∀ M ≥ 0, ∃ L_G ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ M → l1NormState X₂ w₂ ≤ M →
        l1NormW (Gsrc X₁ w₁ z - Gsrc X₂ w₂ z) ≤ L_G * l1NormState (X₁ - X₂) (w₁ - w₂))
    (hG_symm : ∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
      wPos (Gsrc Xv wv z) i = wNeg (Gsrc Xv wv z) i)
    (hG_bound : ∀ (Xp : ℝ → FrBDIdx n₁ n₂ → ℝ) (wp : ℝ → Fin 8 → ℝ),
      (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
      wp ∈ riemannBox wBar → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
        ‖riemannPair (Gsrc (Xp z) (wp z) z) i‖ ≤
          φ0 i * riemannFullL2Norm (fun ζ ↦ Gsrc 0 0 ζ) +
          (∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) +
          φf i * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1))
    (hH_cont : Continuous fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin nU → ℝ) ↦ H q.1 q.2.1 q.2.2)
    (hH_lip : ∃ L_H ≥ 0, ∀ a₁ b₁ a₂ b₂ u,
      l1NormW (H a₁ b₁ u - H a₂ b₂ u) ≤ L_H * ((∑ i, |a₁ i - a₂ i|) + ∑ i, |b₁ i - b₂ i|))
    (hU_cont : ContinuousOn U (Ici 0))
    (hH0_bdd : BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)))
    (hH_bound : ∀ (wp : ℝ → Fin 8 → ℝ) (u : Fin nU → ℝ),
      wp ∈ riemannBox wBar → ∀ i : Fin 4,
        ‖riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i‖ ≤
          ψ0 i * ‖WithLp.toLp 2 (H 0 0 u)‖ + ∑ j : Fin 4, ψ i j * riemannSubsysNorm wp j)
    (hX₀_cont : ContinuousOn X₀ (Icc 0 1))
    (hw₀_cont : ContinuousOn w₀ (Icc 0 1))
    (hcompat : ZerothOrderCompatible H w₀ (U 0))
    (hmargin : ∀ i : Fin 4,
      (aDecayMatrix (fun j ↦ repairedK lam j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
        bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
          globalInputVec R μ₁ μ₂ Gsrc H U X₀) i <
      ((1 - thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)) *ᵥ wBar) i) :
    maximalExistenceTime lam (frbdRiemannSource R) Gsrc H U X₀ w₀ = ⊤ ∧
      ∃ (X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
        IsGlobalGeneralisedSolution lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w ∧
        (∀ T ≥ 0, ∀ X' w',
          IsGeneralisedSolutionOn lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X' w' T →
          ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, X' z t = X z t ∧ w' z t = w z t) ∧
        ∃ ν : Fin 4 → ℝ, (∀ i, 0 < ν i) ∧ ∀ t ≥ 0,
          (fun z ↦ w z t) ∈ riemannStrictBox wBar ∧
          (fun z ↦ w z t) ∈ riemannBox wBar ∧
          (∀ i : Fin 4, riemannSubsysNorm (fun z ↦ w z t) i ≤ wBar i - ν i) ∧
          (∀ i : Fin 4,
            riemannSubsysNorm (fun z ↦ w z t) i ≤
              (((1 - thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂))⁻¹) *ᵥ
                (aDecayMatrix (fun j ↦ repairedK lam j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
                  bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
                    causalInputVec R μ₁ μ₂ Gsrc H U X₀ t)) i) ∧
          jointStateL1Norm (fun z ↦ X z t) (fun z ↦ w z t) ≤
            R.constCX1 μ₁ μ₂ X₀ + R.constCX2 μ₂ * riemannVelCoeff * wBar 3 +
              2 * √2 * ∑ i : Fin 4, wBar i := by
  obtain ⟨hF_cont, hF_lip⟩ := frbdRiemannSource_locallyLipschitz R hμ_lip
  have hG0_cont := g0_contOn_Icc hG_cont
  have hX₀_coord := x0_coord_contOn hX₀_cont
  have hH_bd := h0_bdd_l1 hH0_bdd
  obtain ⟨X, w, htMax_pos, hbefore, _, huniq, hblow⟩ :=
    thm_local_wellPosedness hlam hF_cont hG_cont hF_lip hG_lip hH_cont hH_lip hU_cont hH_bd
      hX₀_cont hw₀_cont hcompat
  let tMax := maximalExistenceTime lam (frbdRiemannSource R) Gsrc H U X₀ w₀
  obtain ⟨ν, hν_pos, hboot⟩ := thm_smallGain_bootstrap_and_box_invariance R hlam hμ₁_cont hμ₂_cont
    hμ₁_nonneg hgrowth hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη hρ hG_symm hG0_cont hG_bound hH0_bdd
    hH_bound hX₀_coord hw₀_cont hmargin htMax_pos hbefore
  have htMax_top : tMax = ⊤ := by
    by_contra hfin
    have htMax_p : 0 < tMax.toReal := ENNReal.toReal_pos htMax_pos.ne' hfin
    have hofR : ENNReal.ofReal tMax.toReal = tMax := ENNReal.ofReal_toReal hfin
    set M_unif : ℝ := R.constCX1 μ₁ μ₂ X₀ + R.constCX2 μ₂ * riemannVelCoeff * wBar 3 +
      2 * √2 * ∑ i : Fin 4, wBar i
    obtain ⟨t, ht_ge, ht_ioo⟩ := ((Filter.tendsto_atTop.mp (hblow hfin)) (M_unif + 1)).and
      (Ioo_mem_nhdsLT htMax_p) |>.exists
    have ht_lt : ENNReal.ofReal t < tMax :=
      hofR ▸ (ENNReal.ofReal_lt_ofReal_iff htMax_p).mpr ht_ioo.2
    have hbd := (hboot t ht_ioo.1.le ht_lt t ⟨ht_ioo.1.le, le_rfl⟩).2.2.2.2
    rw [← c0NormState_eq_jointStateL1Norm] at hbd
    linarith
  have hall : ∀ T : ℝ, ENNReal.ofReal T < tMax := fun T ↦ by
    rw [htMax_top]; exact ENNReal.ofReal_lt_top
  refine ⟨htMax_top, X, w, fun T hT _ ↦ hbefore T hT (hall T),
    fun T hT X' w' hsol' ↦ huniq T hT (hall T) X' w' hsol',
    ν, hν_pos, fun t ht ↦ hboot t ht (hall t) t ⟨ht, le_rfl⟩⟩

/-! ### 2. Main global boundedness and ISS theorem -/

/-- **Global boundedness and input-to-state stability** (,
Eqs. (57a)–(57b), and ): under the small-gain spectral-radius assumption and
strict margin condition , the ODE-PDE interconnection admits a unique
global generalised solution that stays in `riemannStrictBox wBar`, obeys uniform ISS bounds
( and ) for all `R.ε ≥ 0`, and obeys
the sharp matrix exponential ISS estimate whenever `0 < R.ε`. -/
theorem thm_global_stability_and_iss {n₁ n₂ nU : ℕ}
    (R : KelvinVoigtRheology n₁ n₂) {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1))
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    (hμ_lip : ∀ M ≥ 0, ∃ L_μ ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v₁ v₂,
      |v₁| ≤ M → |v₂| ≤ M → |R.μ v₁ z - R.μ v₂ z| ≤ L_μ * |v₁ - v₂|)
    {wBar ψ0 φ0 φf : Fin 4 → ℝ} {ψ φ : Fin 4 → Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    (hψ0_nn : ∀ i, 0 ≤ ψ0 i) (hψ_nn : ∀ i j, 0 ≤ ψ i j)
    (hφ0_nn : ∀ i, 0 ≤ φ0 i) (hφ_nn : ∀ i j, 0 ≤ φ i j) (hφf_nn : ∀ i, 0 ≤ φf i)
    (hη : IsEtaPartition η)
    (hρ : spectralRadius ℂ
      ((thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)).map Complex.ofRealHom) < 1)
    (hG_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      Gsrc q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    (hG_lip : ∀ M ≥ 0, ∃ L_G ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ M → l1NormState X₂ w₂ ≤ M →
        l1NormW (Gsrc X₁ w₁ z - Gsrc X₂ w₂ z) ≤ L_G * l1NormState (X₁ - X₂) (w₁ - w₂))
    (hG_symm : ∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
      wPos (Gsrc Xv wv z) i = wNeg (Gsrc Xv wv z) i)
    (hG_bound : ∀ (Xp : ℝ → FrBDIdx n₁ n₂ → ℝ) (wp : ℝ → Fin 8 → ℝ),
      (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
      wp ∈ riemannBox wBar → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
        ‖riemannPair (Gsrc (Xp z) (wp z) z) i‖ ≤
          φ0 i * riemannFullL2Norm (fun ζ ↦ Gsrc 0 0 ζ) +
          (∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) +
          φf i * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1))
    (hH_cont : Continuous fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin nU → ℝ) ↦ H q.1 q.2.1 q.2.2)
    (hH_lip : ∃ L_H ≥ 0, ∀ a₁ b₁ a₂ b₂ u,
      l1NormW (H a₁ b₁ u - H a₂ b₂ u) ≤ L_H * ((∑ i, |a₁ i - a₂ i|) + ∑ i, |b₁ i - b₂ i|))
    (hU_cont : ContinuousOn U (Ici 0))
    (hH0_bdd : BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)))
    (hH_bound : ∀ (wp : ℝ → Fin 8 → ℝ) (u : Fin nU → ℝ),
      wp ∈ riemannBox wBar → ∀ i : Fin 4,
        ‖riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i‖ ≤
          ψ0 i * ‖WithLp.toLp 2 (H 0 0 u)‖ + ∑ j : Fin 4, ψ i j * riemannSubsysNorm wp j)
    (hX₀_cont : ContinuousOn X₀ (Icc 0 1))
    (hw₀_cont : ContinuousOn w₀ (Icc 0 1))
    (hcompat : ZerothOrderCompatible H w₀ (U 0))
    (hmargin : ∀ i : Fin 4,
      (aDecayMatrix (fun j ↦ repairedK lam j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
        bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
          globalInputVec R μ₁ μ₂ Gsrc H U X₀) i <
      ((1 - thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)) *ᵥ wBar) i) :
    ∃ (X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
      IsGlobalGeneralisedSolution lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w ∧
      (∀ T ≥ 0, ∀ X' w',
        IsGeneralisedSolutionOn lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X' w' T →
        ∀ z ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, X' z t = X z t ∧ w' z t = w z t) ∧
      (∀ t ≥ 0,
        (fun z ↦ w z t) ∈ riemannStrictBox wBar ∧ (fun z ↦ w z t) ∈ riemannBox wBar) ∧
      (∃ Θ_X > 0, ∃ Θ_w > 0, ∃ γ > 0, ∃ δ > 0, ∀ t ≥ 0,
        riemannFullL2Norm (fun z ↦ w z t) ≤
          Θ_w * riemannFullL2Norm w₀ * Real.exp (-δ * t) +
            γ * (R.constCf1 μ₁ μ₂ X₀ + riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
              sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)) ∧
        jointStateL1Norm (fun z ↦ X z t) (fun z ↦ w z t) ≤
          Θ_X * riemannFullL2Norm w₀ +
            γ * (R.constCX1 μ₁ μ₂ X₀ + R.constCf1 μ₁ μ₂ X₀ +
              riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
              sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t))) ∧
      (0 < R.ε →
        ∃ ε₀ > 0, ∃ ε ∈ Ioo (0 : ℝ) ε₀, ∃ ϱ > 0, ∃ δ > 0, ∀ t ≥ 0, ∀ i : Fin 4,
          riemannSubsysNorm (fun z ↦ w z t) i ≤
            (((1 - (1 + ε) • thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂))⁻¹) *ᵥ
              (Real.exp (-δ * t) •
                  (aDecayMatrix (fun j ↦ repairedK lam j 0) lam ϱ *ᵥ initSubsysNormVec w₀) +
                (1 + ε) • (bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ
                  causalInputVec R μ₁ μ₂ Gsrc H U X₀ t))) i) := by
  obtain ⟨_, X, w, hsol, huniq, _, _, hbox_all⟩ :=
    maximalExistenceTime_eq_top_of_smallGain R hlam hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth hμ_lip
      hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη hρ hG_cont hG_lip hG_symm hG_bound hH_cont hH_lip
      hU_cont hH0_bdd hH_bound hX₀_cont hw₀_cont hcompat hmargin
  have hG0_cont := g0_contOn_Icc hG_cont
  have hX₀_coord := x0_coord_contOn hX₀_cont
  obtain ⟨Θ_X, hΘX, Θ_w, hΘw, γ, hγ, δ, hδ, hiss⟩ :=
    thm_smallGain_uniform_iss R hlam hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth hψ0_nn hψ_nn hφ0_nn
      hφ_nn hφf_nn hη hρ
  refine ⟨X, w, hsol, huniq, fun t ht ↦ ⟨(hbox_all t ht).1, (hbox_all t ht).2.1⟩,
    ⟨Θ_X, hΘX, Θ_w, hΘw, γ, hγ, δ, hδ, fun t ht ↦
      hiss hG_symm hG0_cont hG_bound hH0_bdd hH_bound hX₀_coord hw₀_cont hmargin
        (by simp : (0 : ℝ≥0∞) < ⊤) hsol t ht ENNReal.ofReal_lt_top t ⟨ht, le_rfl⟩⟩,
    fun hε_pos ↦ ?_⟩
  obtain ⟨ε₀, hε₀, ε, hε, ϱ, hϱ, δ', hδ', hsharp⟩ :=
    thm_smallGain_sharp_matrix_iss_of_eps_pos R hε_pos hlam hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth
      hψ0_nn hψ_nn hφ0_nn hφ_nn hφf_nn hη hρ hG_symm hG0_cont hG_bound hH0_bdd hH_bound hX₀_coord
      hw₀_cont hmargin (by simp : (0 : ℝ≥0∞) < ⊤) hsol
  exact ⟨ε₀, hε₀, ε, hε, ϱ, hϱ, δ', hδ', fun t ht i ↦
    hsharp t ht ENNReal.ofReal_lt_top t ⟨ht, le_rfl⟩ i⟩

/-! ### 3. Linear-growth margin selection -/

/-- Global linear-growth margin selection (, `manuscript.tex:778–780`): when
`Θ` is entrywise nonnegative and `spectralRadius ℂ (Θ.map Complex.ofRealHom) < 1`, `(1 - Θ)⁻¹`
exists, is entrywise nonnegative with diagonal entries `≥ 1`, and for any `rhs : Fin 4 → ℝ` there
exists `cw > 0` such that `wBar := cw • ((1 - Θ)⁻¹ *ᵥ fun _ ↦ 1)` satisfies `wBar ≥ 0` and
`(1 - Θ) *ᵥ wBar = fun _ ↦ cw` strictly above `rhs`. -/
theorem remark_global_stability_linear_growth
    {Θ : Matrix (Fin 4) (Fin 4) ℝ} (hΘ_nn : ∀ i j, 0 ≤ Θ i j)
    (hρ : spectralRadius ℂ (Θ.map Complex.ofRealHom) < 1) :
    IsUnit (1 - Θ) ∧
    (∀ i j, 0 ≤ ((1 - Θ)⁻¹) i j) ∧
    (∀ i, 1 ≤ ((1 - Θ)⁻¹) i i) ∧
    (∀ c : ℝ, (1 - Θ) *ᵥ (c • ((1 - Θ)⁻¹ *ᵥ fun _ ↦ 1)) = fun _ ↦ c) ∧
    ∀ rhs : Fin 4 → ℝ, ∃ cw : ℝ, 0 < cw ∧
      let wBar := cw • ((1 - Θ)⁻¹ *ᵥ fun _ ↦ 1)
      (∀ i, 0 < wBar i) ∧ (∀ i, 0 ≤ wBar i) ∧ ∀ i, rhs i < ((1 - Θ) *ᵥ wBar) i := by
  obtain ⟨ε₀, hε₀, hRes, _⟩ := exists_neumann_resolvent_of_spectralRadius_lt_one hΘ_nn hρ
  obtain ⟨hUnit, _, hnn, hdiag⟩ := hRes 0 ⟨le_rfl, hε₀.le⟩
  simp only [add_zero, one_smul] at hUnit hnn hdiag
  have hmul : ∀ c : ℝ, (1 - Θ) *ᵥ (c • ((1 - Θ)⁻¹ *ᵥ fun _ ↦ 1)) = fun _ ↦ c := fun c ↦ by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hUnit), Matrix.one_mulVec]
    ext i; simp
  refine ⟨hUnit, hnn, hdiag, hmul, fun rhs ↦ ?_⟩
  set cw : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty fun i : Fin 4 ↦ max 0 (rhs i)
  have hcw_pos : 0 < cw := by
    have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i : Fin 4 ↦ max 0 (rhs i) :=
      (le_max_left 0 (rhs 0)).trans
        (Finset.le_sup' (f := fun i : Fin 4 ↦ max 0 (rhs i)) (Finset.mem_univ 0))
    linarith
  refine ⟨cw, hcw_pos, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hsum_ge : 1 ≤ ((1 - Θ)⁻¹ *ᵥ fun _ ↦ 1) i := by
      rw [Matrix.mulVec, dotProduct]
      calc
        (1 : ℝ) ≤ ((1 - Θ)⁻¹) i i * 1 := by linarith [hdiag i]
        _ ≤ ∑ j : Fin 4, ((1 - Θ)⁻¹) i j * 1 :=
          Finset.single_le_sum (fun j _ ↦ mul_nonneg (hnn i j) zero_le_one) (Finset.mem_univ i)
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_pos hcw_pos (by linarith)
  · have hsum_ge : 0 ≤ ((1 - Θ)⁻¹ *ᵥ fun _ ↦ 1) i := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn i j) zero_le_one
    rw [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hcw_pos.le hsum_ge
  · rw [hmul cw]
    have hle : rhs i ≤ Finset.univ.sup' Finset.univ_nonempty fun j : Fin 4 ↦ max 0 (rhs j) :=
      (le_max_right 0 (rhs i)).trans
        (Finset.le_sup' (f := fun j : Fin 4 ↦ max 0 (rhs j)) (Finset.mem_univ i))
    dsimp [cw]; linarith

/-- Under global `wBar`-independent `hG_bound` and `hH_bound`, every
compatible input-initial triple `(U, X₀, w₀)` admits a box radius `wBar` fulfilling
`thm_global_stability_and_iss` and hence global boundedness and ISS. -/
theorem global_iss_of_unrestricted_smallGain {n₁ n₂ nU : ℕ}
    (R : KelvinVoigtRheology n₁ n₂) {lam : Fin 4 → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁_cont : ContinuousOn μ₁ (Icc 0 1))
    (hμ₂_cont : ContinuousOn μ₂ (Icc 0 1))
    (hμ₁_nonneg : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ μ₁ z)
    (hgrowth : ∀ val, ∀ z ∈ Icc (0 : ℝ) 1, R.μ val z ≤ μ₁ z + μ₂ z * regAbs R.ε val)
    (hμ_lip : ∀ M ≥ 0, ∃ L_μ ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ v₁ v₂,
      |v₁| ≤ M → |v₂| ≤ M → |R.μ v₁ z - R.μ v₂ z| ≤ L_μ * |v₁ - v₂|)
    {ψ0 φ0 φf : Fin 4 → ℝ} {ψ φ : Fin 4 → Fin 4 → ℝ} {η : Fin 4 → Fin 3 → ℝ}
    {Gsrc : (FrBDIdx n₁ n₂ → ℝ) → (Fin 8 → ℝ) → ℝ → (Fin 8 → ℝ)}
    {H : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin nU → ℝ) → (Fin 8 → ℝ)}
    {U : ℝ → Fin nU → ℝ} {X₀ : ℝ → FrBDIdx n₁ n₂ → ℝ} {w₀ : ℝ → Fin 8 → ℝ}
    (hψ0_nn : ∀ i, 0 ≤ ψ0 i) (hψ_nn : ∀ i j, 0 ≤ ψ i j)
    (hφ0_nn : ∀ i, 0 ≤ φ0 i) (hφ_nn : ∀ i j, 0 ≤ φ i j) (hφf_nn : ∀ i, 0 ≤ φf i)
    (hη : IsEtaPartition η)
    (hρ : spectralRadius ℂ
      ((thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂)).map Complex.ofRealHom) < 1)
    (hG_cont : ContinuousOn (fun q : (FrBDIdx n₁ n₂ → ℝ) × (Fin 8 → ℝ) × ℝ ↦
      Gsrc q.1 q.2.1 q.2.2) (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1))
    (hG_lip : ∀ M ≥ 0, ∃ L_G ≥ 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ X₁ w₁ X₂ w₂,
      l1NormState X₁ w₁ ≤ M → l1NormState X₂ w₂ ≤ M →
        l1NormW (Gsrc X₁ w₁ z - Gsrc X₂ w₂ z) ≤ L_G * l1NormState (X₁ - X₂) (w₁ - w₂))
    (hG_symm : ∀ Xv wv, ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
      wPos (Gsrc Xv wv z) i = wNeg (Gsrc Xv wv z) i)
    (hG_global : ∀ (Xp : ℝ → FrBDIdx n₁ n₂ → ℝ) (wp : ℝ → Fin 8 → ℝ),
      (∀ k, ContinuousOn (fun z ↦ Xp z k) (Icc 0 1)) →
      ContinuousOn wp (Icc 0 1) → ∀ z ∈ Icc (0 : ℝ) 1, ∀ i : Fin 4,
        ‖riemannPair (Gsrc (Xp z) (wp z) z) i‖ ≤
          φ0 i * riemannFullL2Norm (fun ζ ↦ Gsrc 0 0 ζ) +
          (∑ j : Fin 4, φ i j * riemannSubsysNorm wp j) +
          φf i * sSup ((fun ζ ↦ |Xp ζ (.inl ())|) '' Icc (0 : ℝ) 1))
    (hH_cont : Continuous fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin nU → ℝ) ↦ H q.1 q.2.1 q.2.2)
    (hH_lip : ∃ L_H ≥ 0, ∀ a₁ b₁ a₂ b₂ u,
      l1NormW (H a₁ b₁ u - H a₂ b₂ u) ≤ L_H * ((∑ i, |a₁ i - a₂ i|) + ∑ i, |b₁ i - b₂ i|))
    (hU_cont : ContinuousOn U (Ici 0))
    (hH0_bdd : BddAbove ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Ici (0 : ℝ)))
    (hH_global : ∀ (wp : ℝ → Fin 8 → ℝ) (u : Fin nU → ℝ),
      ContinuousOn wp (Icc 0 1) → ∀ i : Fin 4,
        ‖riemannPair (H (wPos (wp 1)) (wNeg (wp 0)) u) i‖ ≤
          ψ0 i * ‖WithLp.toLp 2 (H 0 0 u)‖ + ∑ j : Fin 4, ψ i j * riemannSubsysNorm wp j)
    (hX₀_cont : ContinuousOn X₀ (Icc 0 1))
    (hw₀_cont : ContinuousOn w₀ (Icc 0 1))
    (hcompat : ZerothOrderCompatible H w₀ (U 0)) :
    ∃ (wBar : Fin 4 → ℝ) (X : ℝ → ℝ → FrBDIdx n₁ n₂ → ℝ) (w : ℝ → ℝ → Fin 8 → ℝ),
      (∀ i, 0 < wBar i) ∧
      IsGlobalGeneralisedSolution lam (frbdRiemannSource R) Gsrc H U X₀ w₀ X w ∧
      (∀ t ≥ 0, (fun z ↦ w z t) ∈ riemannStrictBox wBar) ∧
      (∃ Θ_X > 0, ∃ Θ_w > 0, ∃ γ > 0, ∃ δ > 0, ∀ t ≥ 0,
        riemannFullL2Norm (fun z ↦ w z t) ≤
          Θ_w * riemannFullL2Norm w₀ * Real.exp (-δ * t) +
            γ * (R.constCf1 μ₁ μ₂ X₀ + riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
              sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t)) ∧
        jointStateL1Norm (fun z ↦ X z t) (fun z ↦ w z t) ≤
          Θ_X * riemannFullL2Norm w₀ +
            γ * (R.constCX1 μ₁ μ₂ X₀ + R.constCf1 μ₁ μ₂ X₀ +
              riemannFullL2Norm (fun z ↦ Gsrc 0 0 z) +
              sSup ((fun s ↦ ‖WithLp.toLp 2 (H 0 0 (U s))‖) '' Icc (0 : ℝ) t))) := by
  have hη_pos : ∀ i j, 0 < η i j := (isEtaPartition_iff.mp hη).1
  have hK_nn : ∀ i j, 0 ≤ repairedK lam i j := fun i j ↦ by
    fin_cases j <;> simp [sqrt_nonneg, inv_nonneg.mpr (hlam i).le]
  have hΘ_nn : ∀ i j,
      0 ≤ thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂) i j :=
    thetaMatrix_nonneg hK_nn hψ_nn hφ_nn hφf_nn (fun i j ↦ (hη_pos i j).le)
      (R.constCf2_pos hμ₂_cont).le
  set rhs : Fin 4 → ℝ :=
    aDecayMatrix (fun j ↦ repairedK lam j 0) lam 0 *ᵥ initSubsysNormVec w₀ +
      bGainMatrix (repairedK lam) ψ0 φ0 φf η *ᵥ globalInputVec R μ₁ μ₂ Gsrc H U X₀
  obtain ⟨_, _, _, _, hrem⟩ := remark_global_stability_linear_growth hΘ_nn hρ
  obtain ⟨cw, _, hwBar_pos, _, hmargin⟩ := hrem rhs
  set wBar := cw • ((1 - thetaMatrix (repairedK lam) ψ φ φf η (R.constCf2 μ₂))⁻¹ *ᵥ fun _ ↦ 1)
  obtain ⟨X, w, hsol, _, hbox, ⟨Θ_X, hΘX, Θ_w, hΘw, γ, hγ, δ, hδ, hiss⟩, _⟩ :=
    thm_global_stability_and_iss R hlam hμ₁_cont hμ₂_cont hμ₁_nonneg hgrowth hμ_lip hψ0_nn hψ_nn
      hφ0_nn hφ_nn hφf_nn hη hρ hG_cont hG_lip hG_symm
      (fun Xp wp hXp hwp ↦ hG_global Xp wp hXp (mem_riemannBox_iff.mp hwp).1)
      hH_cont hH_lip hU_cont hH0_bdd
      (fun wp u hwp ↦ hH_global wp u (mem_riemannBox_iff.mp hwp).1)
      hX₀_cont hw₀_cont hcompat hmargin
  exact ⟨wBar, X, w, hwBar_pos, hsol, fun t ht ↦ (hbox t ht).1,
    Θ_X, hΘX, Θ_w, hΘw, γ, hγ, δ, hδ, fun t ht ↦ hiss t ht⟩

end Papers.arxiv_2610_22189
