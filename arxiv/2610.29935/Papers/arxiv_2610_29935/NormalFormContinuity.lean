module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29935.NormalFormOperators

/-!
# Time Continuity, Curve Continuity, and Galerkin Agreement for Bundled Normal-Form Operators

This module establishes norm-continuity in $t \in \mathbb{R}$ and along continuous trajectories
$u \in C([0, T]; H^s_0(\mathbb{T}))$ for the bundled normal-form boundary and drift operators
`nfBoundary` and `nfDrift`, together with exact `4 * L ≤ N` Galerkin agreement (`M = some N` vs.
`M = none`) on frequency-localized inputs.

## Source correspondence

* Section 3 and Section 5.2 of
  `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2610_29935

section ContinuityAndGalerkin

private lemma continuous_oscPhase_local (k : ℤ) : Continuous (fun t : ℝ ↦ oscPhase t k) := by
  have heq : (fun t : ℝ ↦ oscPhase t k) =
      fun t : ℝ ↦ Complex.exp (Complex.I * ((t * (k : ℝ) : ℝ) : ℂ)) := by
    funext t; exact oscPhase_def t k
  rw [heq]
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))

theorem continuous_tsum_of_finite_supp {ι : Type*} (S : Finset ι)
    {F : ℝ → ι → ℂ} (hsupp : ∀ t p, p ∉ S → F t p = 0)
    (hc : ∀ p ∈ S, Continuous (fun t : ℝ ↦ F t p)) :
    Continuous (fun t : ℝ ↦ ∑' p : ι, F t p) := by
  have heq : (fun t : ℝ ↦ ∑' p : ι, F t p) = fun t : ℝ ↦ ∑ p ∈ S, F t p := by
    funext t; exact tsum_eq_sum (hsupp t)
  rw [heq]
  exact continuous_finset_sum_local S hc

theorem supp_dirichletProjRealZero {s : ℝ} (L : ℕ) (u : RealHSpaceZero s)
    (k : ℤ) (hk : ¬ |k| ≤ (L : ℤ)) :
    (dirichletProjRealZero s L u).coeff k = 0 := by
  simp [coeff_dirichletProjRealZero, hk]

theorem mul_tsum_eq_zero_of_forall_zero {ι : Type*} (c : ℂ) {f : ι → ℂ}
    (hf : ∀ x : ι, f x = 0) : c * (∑' x : ι, f x) = 0 := by
  simp [hf]

theorem not_le_conv2_of_gt (L : ℕ) {B : ℕ} (hLB : 2 * L ≤ B) {n : ℤ}
    (hn : ¬ |n| ≤ (B : ℤ)) (n₁ : ℤ) :
    ¬ |n₁| ≤ (L : ℤ) ∨ ¬ |n - n₁| ≤ (L : ℤ) := by
  by_cases h1 : |n₁| ≤ (L : ℤ)
  · refine Or.inr fun h2 ↦ hn ?_
    have htri := abs_add_le n₁ (n - n₁)
    rw [show n₁ + (n - n₁) = n by ring] at htri
    omega
  · exact Or.inl h1

theorem not_le_conv3_of_gt (L : ℕ) {B : ℕ} (hLB : 3 * L ≤ B) {n : ℤ}
    (hn : ¬ |n| ≤ (B : ℤ)) (p : ℤ × ℤ) :
    ¬ |p.1| ≤ (L : ℤ) ∨ ¬ |p.2| ≤ (L : ℤ) ∨ ¬ |n - p.1 - p.2| ≤ (L : ℤ) := by
  by_cases h1 : |p.1| ≤ (L : ℤ)
  · by_cases h2 : |p.2| ≤ (L : ℤ)
    · refine Or.inr (Or.inr fun h3 ↦ hn ?_)
      have h12 := abs_add_le p.1 p.2
      have h123 := abs_add_le (p.1 + p.2) (n - p.1 - p.2)
      rw [show p.1 + p.2 + (n - p.1 - p.2) = n by ring] at h123
      omega
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1

theorem not_le_conv4_of_gt (L : ℕ) {B : ℕ} (hLB : 4 * L ≤ B) {n : ℤ}
    (hn : ¬ |n| ≤ (B : ℤ)) (p : ℤ × ℤ × ℤ) :
    ¬ |p.1| ≤ (L : ℤ) ∨ ¬ |p.2.1| ≤ (L : ℤ) ∨
      ¬ |p.2.2| ≤ (L : ℤ) ∨ ¬ |n - p.1 - p.2.1 - p.2.2| ≤ (L : ℤ) := by
  by_cases h1 : |p.1| ≤ (L : ℤ)
  · by_cases h2 : |p.2.1| ≤ (L : ℤ)
    · by_cases h3 : |p.2.2| ≤ (L : ℤ)
      · refine Or.inr (Or.inr (Or.inr fun h4 ↦ hn ?_))
        have h12 := abs_add_le p.1 p.2.1
        have h123 := abs_add_le (p.1 + p.2.1) p.2.2
        have h1234 := abs_add_le (p.1 + p.2.1 + p.2.2) (n - p.1 - p.2.1 - p.2.2)
        rw [show p.1 + p.2.1 + p.2.2 + (n - p.1 - p.2.1 - p.2.2) = n by ring] at h1234
        omega
      · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1

theorem not_mem_box1 {L : ℕ} {n₁ : ℤ}
    (h : n₁ ∉ Finset.Icc (-(L : ℤ)) (L : ℤ)) : ¬ |n₁| ≤ (L : ℤ) :=
  fun hle ↦ h (Finset.mem_Icc.2 (abs_le.1 hle))

theorem not_mem_box2 {L : ℕ} {p : ℤ × ℤ}
    (h : p ∉ Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)) :
    ¬ |p.1| ≤ (L : ℤ) ∨ ¬ |p.2| ≤ (L : ℤ) := by
  by_cases h1 : |p.1| ≤ (L : ℤ)
  · exact Or.inr fun h2 ↦
      h (Finset.mem_product.2 ⟨Finset.mem_Icc.2 (abs_le.1 h1), Finset.mem_Icc.2 (abs_le.1 h2)⟩)
  · exact Or.inl h1

theorem not_mem_box3 {L : ℕ} {p : ℤ × ℤ × ℤ}
    (h : p ∉ Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ
      (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ))) :
    ¬ |p.1| ≤ (L : ℤ) ∨ ¬ |p.2.1| ≤ (L : ℤ) ∨ ¬ |p.2.2| ≤ (L : ℤ) := by
  by_cases h1 : |p.1| ≤ (L : ℤ)
  · by_cases h2 : |p.2.1| ≤ (L : ℤ)
    · exact Or.inr (Or.inr fun h3 ↦ h (Finset.mem_product.2 ⟨Finset.mem_Icc.2 (abs_le.1 h1),
        Finset.mem_product.2 ⟨Finset.mem_Icc.2 (abs_le.1 h2),
          Finset.mem_Icc.2 (abs_le.1 h3)⟩⟩))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1

private lemma continuous_nfBoundary_finite {s K : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K)
    (M : Option ℕ) (L : ℕ) (u : RealHSpaceZero s) :
    Continuous (fun t : ℝ ↦ nfBoundary K M t (dirichletProjRealZero s L u)) := by
  let uL := dirichletProjRealZero s L u
  have hK0 : 0 ≤ K := by linarith
  have huL_s : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → uL.coeff k = 0 := supp_dirichletProjRealZero L u
  let S1 : Finset ℤ := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let S2 : Finset (ℤ × ℤ) := S1 ×ˢ S1
  refine continuous_of_finite_mode_support (3 * L) (fun t n hn ↦ ?_) (fun n ↦ ?_)
  · rw [nfBoundary, RealHSpaceZero.coeff_add, coeff_opB2 hs hK0, coeff_opB3 hs hK0]
    have h1 : opB2Coeff K M t uL.coeff uL.coeff n = 0 := by
      rw [opB2Coeff_def]
      refine (tsum_congr fun n₁ ↦ ?_).trans tsum_zero
      rcases not_le_conv2_of_gt L (by omega) hn n₁ with h | h <;> simp [huL_s _ h]
    have h2 : opB3Coeff K M t uL.coeff uL.coeff uL.coeff n = 0 := by
      rw [opB3Coeff_def]
      refine mul_tsum_eq_zero_of_forall_zero _ fun p ↦ ?_
      rcases not_le_conv3_of_gt L le_rfl hn p with h | h | h <;> simp [huL_s _ h]
    rw [h1, h2, add_zero]
  · have hc1 : Continuous (fun t : ℝ ↦ opB2Coeff K M t uL.coeff uL.coeff n) := by
      simp only [opB2Coeff_def]
      refine continuous_tsum_of_finite_supp S1
        (fun t n₁ hn₁ ↦ by simp [huL_s n₁ (not_mem_box1 hn₁)]) (fun n₁ _ ↦ ?_)
      split_ifs
      · exact (((continuous_oscPhase_local _).div_const _).mul continuous_const).mul
          continuous_const
      · exact continuous_const
    have hc2 : Continuous (fun t : ℝ ↦ opB3Coeff K M t uL.coeff uL.coeff uL.coeff n) := by
      simp only [opB3Coeff_def]
      refine continuous_const.mul (continuous_tsum_of_finite_supp S2 (fun t p hp ↦ ?_)
        (fun p _ ↦ ?_))
      · rcases not_mem_box2 hp with h | h <;> simp [huL_s _ h]
      · split_ifs
        · exact ((((continuous_oscPhase_local _).div_const _).mul continuous_const).mul
            continuous_const).mul continuous_const
        · exact continuous_const
    have heq : (fun t : ℝ ↦ (nfBoundary K M t uL).coeff n) =
        fun t : ℝ ↦ opB2Coeff K M t uL.coeff uL.coeff n +
          opB3Coeff K M t uL.coeff uL.coeff uL.coeff n := by
      funext t
      rw [nfBoundary, RealHSpaceZero.coeff_add, coeff_opB2 hs hK0, coeff_opB3 hs hK0]
    rw [heq]
    exact hc1.add hc2

/-- Fixed-state time continuity of `nfBoundary K M · u` ($s \ge 0$, $K \ge 1$). -/
theorem continuous_nfBoundary_time {s K : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K)
    (M : Option ℕ) (u : RealHSpaceZero s) :
    Continuous (fun t : ℝ ↦ nfBoundary K M t u) := by
  have hlim_u : Tendsto (fun L : ℕ ↦ ‖u - dirichletProjRealZero s L u‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := u)).sub (tendsto_dirichletProjRealZero u)).norm
  set C : ℝ := (2 * constB2 * ‖u‖ + 3 * constB3 * ‖u‖ ^ 2) * K ^ (-(1 / 8 : ℝ))
  refine continuous_of_uniform_approx
    (FL := fun L t ↦ nfBoundary K M t (dirichletProjRealZero s L u))
    (fun L ↦ continuous_nfBoundary_finite hs hK M L u)
    (err := fun L ↦ C * ‖u - dirichletProjRealZero s L u‖)
    (by simpa only [mul_zero] using hlim_u.const_mul C) fun L t ↦ ?_
  exact norm_nfBoundary_sub_le_of_ball hs hK (norm_nonneg u) M t le_rfl
    (norm_dirichletProjRealZero_le L u)

private lemma continuous_nfDrift_finite {s K : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K)
    (M : Option ℕ) (L : ℕ) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (u : RealHSpaceZero s) :
    Continuous (fun t : ℝ ↦ nfDrift K M t (hsTrunc s L Φ) (dirichletProjRealZero s L u)) := by
  let uL := dirichletProjRealZero s L u
  let ΦL := hsTrunc s L Φ
  have hK0 : 0 ≤ K := by linarith
  have hΦL : ΦL.IsHilbertSchmidt := hsTrunc_isHilbertSchmidt s L Φ
  have huL_s : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → uL.coeff k = 0 := supp_dirichletProjRealZero L u
  let S1 : Finset ℤ := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let S2 : Finset (ℤ × ℤ) := S1 ×ˢ S1
  let S3 : Finset (ℤ × ℤ × ℤ) := S1 ×ˢ (S1 ×ˢ S1)
  have hcoeff_eq : ∀ (t : ℝ) (n : ℤ), (nfDrift K M t ΦL uL).coeff n =
      opN11Coeff K M t uL.coeff uL.coeff n +
        opN21Coeff K M t uL.coeff uL.coeff uL.coeff n +
        opN31Coeff K M t uL.coeff uL.coeff uL.coeff uL.coeff n +
        opN32Coeff K M t uL.coeff uL.coeff uL.coeff uL.coeff n +
        opQ2Coeff K M t ΦL n + opQ31Coeff K M t uL.coeff ΦL n +
        opQ32Coeff K M t uL.coeff ΦL n := fun t n ↦ by
    dsimp only [nfDrift]
    repeat rw [RealHSpaceZero.coeff_add]
    rw [coeff_opN11 hs hK0, coeff_opN21 hs hK, coeff_opN31 hs hK0, coeff_opN32 hs hK0,
      coeff_opQ2 hs hK0 M t hΦL, coeff_opQ31 hs hK0 M t uL hΦL, coeff_opQ32 hs hK0 M t uL hΦL]
  refine continuous_of_finite_mode_support (4 * L) (fun t n hn ↦ ?_) (fun n ↦ ?_)
  · rw [hcoeff_eq t n]
    have hz1 : opN11Coeff K M t uL.coeff uL.coeff n = 0 := by
      rw [opN11Coeff_def]; refine mul_tsum_eq_zero_of_forall_zero _ fun n₁ ↦ ?_
      rcases not_le_conv2_of_gt L (by omega) hn n₁ with h | h <;> simp [huL_s _ h]
    have hz2 : opN21Coeff K M t uL.coeff uL.coeff uL.coeff n = 0 := by
      rw [opN21Coeff_def]; refine mul_tsum_eq_zero_of_forall_zero _ fun p ↦ ?_
      rcases not_le_conv3_of_gt L (by omega) hn p with h | h | h <;> simp [huL_s _ h]
    have hz31 : opN31Coeff K M t uL.coeff uL.coeff uL.coeff uL.coeff n = 0 := by
      rw [opN31Coeff_def]; refine mul_tsum_eq_zero_of_forall_zero _ fun p ↦ ?_
      rcases not_le_conv4_of_gt L le_rfl hn p with h | h | h | h <;> simp [huL_s _ h]
    have hz32 : opN32Coeff K M t uL.coeff uL.coeff uL.coeff uL.coeff n = 0 := by
      rw [opN32Coeff_def]; refine mul_tsum_eq_zero_of_forall_zero _ fun p ↦ ?_
      rcases not_le_conv4_of_gt L le_rfl hn p with h | h | h | h <;> simp [huL_s _ h]
    have hzq2 : opQ2Coeff K M t ΦL n = 0 := by
      rw [opQ2Coeff_def]; refine mul_tsum_eq_zero_of_forall_zero _ fun n₁ ↦ ?_
      rw [phiPhiStar_hsTrunc_eq_zero_of_gt L Φ (not_le_conv2_of_gt L (by omega) hn n₁)]; simp
    have hzq31 : opQ31Coeff K M t uL.coeff ΦL n = 0 := by
      rw [opQ31Coeff_def]; refine mul_tsum_eq_zero_of_forall_zero _ fun p ↦ ?_
      rcases not_le_conv3_of_gt L (by omega) hn p with h | h | h
      · rw [phiPhiStar_hsTrunc_eq_zero_of_gt L Φ (Or.inl h)]; simp
      · simp [huL_s _ h]
      · rw [phiPhiStar_hsTrunc_eq_zero_of_gt L Φ (Or.inr h)]; simp
    have hzq32 : opQ32Coeff K M t uL.coeff ΦL n = 0 := by
      rw [opQ32Coeff_def]; refine mul_tsum_eq_zero_of_forall_zero _ fun p ↦ ?_
      rcases not_le_conv3_of_gt L (by omega) hn p with h | h | h
      · rw [phiPhiStar_hsTrunc_eq_zero_of_gt L Φ (Or.inl h)]; simp
      · rw [phiPhiStar_hsTrunc_eq_zero_of_gt L Φ (Or.inr h)]; simp
      · simp [huL_s _ h]
    simp [hz1, hz2, hz31, hz32, hzq2, hzq31, hzq32]
  · have hc1 : Continuous (fun t : ℝ ↦ opN11Coeff K M t uL.coeff uL.coeff n) := by
      simp only [opN11Coeff_def]
      refine continuous_const.mul (continuous_tsum_of_finite_supp S1
        (fun t n₁ hn₁ ↦ by simp [huL_s n₁ (not_mem_box1 hn₁)]) (fun n₁ _ ↦ ?_))
      split_ifs
      · exact ((continuous_oscPhase_local _).mul continuous_const).mul continuous_const
      · exact continuous_const
    have hc2 : Continuous (fun t : ℝ ↦ opN21Coeff K M t uL.coeff uL.coeff uL.coeff n) := by
      simp only [opN21Coeff_def]
      refine continuous_const.mul (continuous_tsum_of_finite_supp S2
        (fun t p hp ↦ by rcases not_mem_box2 hp with h | h <;> simp [huL_s _ h])
        (fun p _ ↦ ?_))
      split_ifs
      · exact ((((continuous_oscPhase_local _).div_const _).mul continuous_const).mul
          continuous_const).mul continuous_const
      · exact continuous_const
    have hc31 : Continuous (fun t : ℝ ↦
        opN31Coeff K M t uL.coeff uL.coeff uL.coeff uL.coeff n) := by
      simp only [opN31Coeff_def]
      refine continuous_const.mul (continuous_tsum_of_finite_supp S3
        (fun t p hp ↦ by rcases not_mem_box3 hp with h | h | h <;> simp [huL_s _ h])
        (fun p _ ↦ ?_))
      split_ifs
      · exact ((((((continuous_oscPhase_local _).const_mul _).div_const _).mul
          continuous_const).mul continuous_const).mul continuous_const).mul continuous_const
      · exact continuous_const
    have hc32 : Continuous (fun t : ℝ ↦
        opN32Coeff K M t uL.coeff uL.coeff uL.coeff uL.coeff n) := by
      simp only [opN32Coeff_def]
      refine continuous_const.mul (continuous_tsum_of_finite_supp S3
        (fun t p hp ↦ by rcases not_mem_box3 hp with h | h | h <;> simp [huL_s _ h])
        (fun p _ ↦ ?_))
      split_ifs
      · exact (((((continuous_oscPhase_local _).div_const _).mul continuous_const).mul
          continuous_const).mul continuous_const).mul continuous_const
      · exact continuous_const
    have hcq2 : Continuous (fun t : ℝ ↦ opQ2Coeff K M t ΦL n) := by
      simp only [opQ2Coeff_def]
      refine continuous_const.mul (continuous_tsum_of_finite_supp S1
        (fun t n₁ hn₁ ↦ by
          rw [phiPhiStar_hsTrunc_eq_zero_of_gt L Φ (Or.inl (not_mem_box1 hn₁))]; simp)
        (fun n₁ _ ↦ ?_))
      split_ifs
      · exact ((continuous_oscPhase_local _).div_const _).mul continuous_const
      · exact continuous_const
    have hcq31 : Continuous (fun t : ℝ ↦ opQ31Coeff K M t uL.coeff ΦL n) := by
      simp only [opQ31Coeff_def]
      refine continuous_const.mul (continuous_tsum_of_finite_supp S2
        (fun t p hp ↦ by
          rcases not_mem_box2 hp with h | h
          · rw [phiPhiStar_hsTrunc_eq_zero_of_gt L Φ (Or.inl h)]; simp
          · simp [huL_s _ h])
        (fun p _ ↦ ?_))
      split_ifs
      · exact (((continuous_oscPhase_local _).div_const _).mul continuous_const).mul
          continuous_const
      · exact continuous_const
    have hcq32 : Continuous (fun t : ℝ ↦ opQ32Coeff K M t uL.coeff ΦL n) := by
      simp only [opQ32Coeff_def]
      refine continuous_const.mul (continuous_tsum_of_finite_supp S2
        (fun t p hp ↦ by
          rw [phiPhiStar_hsTrunc_eq_zero_of_gt L Φ (not_mem_box2 hp)]; simp)
        (fun p _ ↦ ?_))
      split_ifs
      · exact (((continuous_oscPhase_local _).div_const _).mul continuous_const).mul
          continuous_const
      · exact continuous_const
    have heq : (fun t : ℝ ↦ (nfDrift K M t ΦL uL).coeff n) = _ :=
      funext fun t ↦ hcoeff_eq t n
    rw [heq]
    exact (((((hc1.add hc2).add hc31).add hc32).add hcq2).add hcq31).add hcq32

/-- Fixed-state time continuity of `nfDrift K M · Φ u` ($s \ge 0$, $K \ge 1$, $\Phi$ HS). -/
theorem continuous_nfDrift_time {s K : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K)
    (M : Option ℕ) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt)
    (u : RealHSpaceZero s) :
    Continuous (fun t : ℝ ↦ nfDrift K M t Φ u) := by
  have hK0 : 0 ≤ K := by linarith
  have hlim_u : Tendsto (fun L : ℕ ↦ ‖u - dirichletProjRealZero s L u‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := u)).sub (tendsto_dirichletProjRealZero u)).norm
  have hlim_phi := tendsto_hilbertSchmidtNorm_sub_hsTrunc Φ hΦ
  set Cu : ℝ := K * (2 * constN11 * ‖u‖ + 3 * constN21 * ‖u‖ ^ 2) +
    4 * (constN31 + constN32) * ‖u‖ ^ 3 +
    (constQ31 + constQ32) * Φ.hilbertSchmidtNorm ^ 2
  set Cphi : ℝ := (constQ2 + (constQ31 + constQ32) * ‖u‖) * (2 * Φ.hilbertSchmidtNorm)
  have herr_lim : Tendsto (fun L : ℕ ↦ Cu * ‖u - dirichletProjRealZero s L u‖ +
      Cphi * (Φ - hsTrunc s L Φ).hilbertSchmidtNorm) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ ↦ Cu * ‖u - dirichletProjRealZero s L u‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlim_u.const_mul Cu
    have h2 : Tendsto (fun L : ℕ ↦ Cphi * (Φ - hsTrunc s L Φ).hilbertSchmidtNorm)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hlim_phi.const_mul Cphi
    simpa only [add_zero] using h1.add h2
  refine continuous_of_uniform_approx
    (FL := fun L t ↦ nfDrift K M t (hsTrunc s L Φ) (dirichletProjRealZero s L u))
    (fun L ↦ continuous_nfDrift_finite hs hK M L Φ u)
    herr_lim fun L t ↦ ?_
  let uL := dirichletProjRealZero s L u
  let ΦL := hsTrunc s L Φ
  have hΦL : ΦL.IsHilbertSchmidt := hsTrunc_isHilbertSchmidt s L Φ
  have huL_le : ‖uL‖ ≤ ‖u‖ := norm_dirichletProjRealZero_le L u
  have hΦL_le : ΦL.hilbertSchmidtNorm ≤ Φ.hilbertSchmidtNorm :=
    hilbertSchmidtNorm_hsTrunc_le s L Φ hΦ
  have hd1 : ‖nfDrift K M t Φ u - nfDrift K M t Φ uL‖ ≤ Cu * ‖u - uL‖ :=
    norm_nfDrift_sub_le_of_ball hs hK (norm_nonneg u) M t hΦ le_rfl huL_le
  have hd2 : ‖nfDrift K M t Φ uL - nfDrift K M t ΦL uL‖ ≤
      Cphi * (Φ - ΦL).hilbertSchmidtNorm := by
    refine (norm_nfDrift_sub_phi_le hs hK0 M t hΦ hΦL uL).trans ?_
    have hc1 : constQ2 + (constQ31 + constQ32) * ‖uL‖ ≤
        constQ2 + (constQ31 + constQ32) * ‖u‖ := by
      nlinarith [constQ31_pos, constQ32_pos, huL_le]
    have hc2 : Φ.hilbertSchmidtNorm + ΦL.hilbertSchmidtNorm ≤ 2 * Φ.hilbertSchmidtNorm := by
      linarith
    have hp1 : 0 ≤ Φ.hilbertSchmidtNorm + ΦL.hilbertSchmidtNorm := by
      linarith [ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ,
        ContinuousLinearMap.hilbertSchmidtNorm_nonneg ΦL]
    have hp2 : 0 ≤ (Φ - ΦL).hilbertSchmidtNorm :=
      ContinuousLinearMap.hilbertSchmidtNorm_nonneg _
    have hc0 : 0 ≤ constQ2 + (constQ31 + constQ32) * ‖u‖ :=
      add_nonneg constQ2_pos.le
        (mul_nonneg (add_nonneg constQ31_pos.le constQ32_pos.le) (norm_nonneg u))
    have hm := mul_le_mul hc1 hc2 hp1 hc0
    exact mul_le_mul_of_nonneg_right hm hp2
  calc ‖nfDrift K M t Φ u - nfDrift K M t ΦL uL‖
      ≤ ‖nfDrift K M t Φ u - nfDrift K M t Φ uL‖ +
          ‖nfDrift K M t Φ uL - nfDrift K M t ΦL uL‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ Cu * ‖u - uL‖ + Cphi * (Φ - ΦL).hilbertSchmidtNorm := add_le_add hd1 hd2

theorem continuous_nfBoundary_apply {s K : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K)
    (M : Option ℕ) (t : ℝ) : Continuous (nfBoundary (s := s) K M t) :=
  continuous_apply_of_lip
    (fun R hR ↦ ⟨(2 * constB2 * R + 3 * constB3 * R ^ 2) * K ^ (-(1 / 8 : ℝ)),
      mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) constB2_pos.le) hR)
        (mul_nonneg (mul_nonneg (by norm_num) constB3_pos.le) (sq_nonneg R)))
        (Real.rpow_nonneg (by linarith) _),
      fun r _ _ hu hv ↦ norm_nfBoundary_sub_le_of_ball hs hK hR M r hu hv⟩) t

theorem continuousOn_nfBoundary_curve {s K : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K)
    (M : Option ℕ) {T : ℝ≥0} {u : ℝ≥0 → RealHSpaceZero s} (hu : ContinuousOn u (Iic T)) :
    ContinuousOn (fun t : ℝ≥0 ↦ nfBoundary K M (t : ℝ) (u t)) (Iic T) :=
  continuousOn_curve_nnreal_of_time_and_lip
    (continuous_nfBoundary_time hs hK M)
    (fun R hR ↦ ⟨(2 * constB2 * R + 3 * constB3 * R ^ 2) * K ^ (-(1 / 8 : ℝ)),
      mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) constB2_pos.le) hR)
        (mul_nonneg (mul_nonneg (by norm_num) constB3_pos.le) (sq_nonneg R)))
        (Real.rpow_nonneg (by linarith) _),
      fun r _ _ hu hv ↦ norm_nfBoundary_sub_le_of_ball hs hK hR M r hu hv⟩) hu

theorem continuous_nfDrift_apply {s K : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K)
    (M : Option ℕ) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt) (t : ℝ) :
    Continuous (nfDrift K M t Φ) :=
  continuous_apply_of_lip
    (fun R hR ↦ ⟨K * (2 * constN11 * R + 3 * constN21 * R ^ 2) +
        4 * (constN31 + constN32) * R ^ 3 + (constQ31 + constQ32) * Φ.hilbertSchmidtNorm ^ 2,
      add_nonneg (add_nonneg
        (mul_nonneg (by linarith) (add_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) constN11_pos.le) hR)
          (mul_nonneg (mul_nonneg (by norm_num) constN21_pos.le) (sq_nonneg R))))
        (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg constN31_pos.le constN32_pos.le))
          (pow_nonneg hR 3)))
        (mul_nonneg (add_nonneg constQ31_pos.le constQ32_pos.le) (sq_nonneg _)),
      fun r _ _ hu hv ↦ norm_nfDrift_sub_le_of_ball hs hK hR M r hΦ hu hv⟩) t

theorem continuousOn_nfDrift_curve_nnreal {s K : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K)
    (M : Option ℕ) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt)
    {T : ℝ≥0} {u : ℝ≥0 → RealHSpaceZero s} (hu : ContinuousOn u (Iic T)) :
    ContinuousOn (fun t : ℝ≥0 ↦ nfDrift K M (t : ℝ) Φ (u t)) (Iic T) :=
  continuousOn_curve_nnreal_of_time_and_lip
    (continuous_nfDrift_time hs hK M hΦ)
    (fun R hR ↦ ⟨K * (2 * constN11 * R + 3 * constN21 * R ^ 2) +
        4 * (constN31 + constN32) * R ^ 3 + (constQ31 + constQ32) * Φ.hilbertSchmidtNorm ^ 2,
      add_nonneg (add_nonneg
        (mul_nonneg (by linarith) (add_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) constN11_pos.le) hR)
          (mul_nonneg (mul_nonneg (by norm_num) constN21_pos.le) (sq_nonneg R))))
        (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg constN31_pos.le constN32_pos.le))
          (pow_nonneg hR 3)))
        (mul_nonneg (add_nonneg constQ31_pos.le constQ32_pos.le) (sq_nonneg _)),
      fun r _ _ hu hv ↦ norm_nfDrift_sub_le_of_ball hs hK hR M r hΦ hu hv⟩) hu

theorem continuousOn_nfDrift_curve_Icc {s K : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K)
    (M : Option ℕ) {Φ : RealHSpace 0 →L[ℝ] RealHSpace s} (hΦ : Φ.IsHilbertSchmidt)
    {T : ℝ≥0} {u : ℝ≥0 → RealHSpaceZero s} (hu : ContinuousOn u (Iic T)) :
    ContinuousOn (fun r : ℝ ↦ nfDrift K M r Φ (u r.toNNReal)) (Icc (0 : ℝ) T) :=
  continuousOn_curve_Icc_of_time_and_lip
    (continuous_nfDrift_time hs hK M hΦ)
    (fun R hR ↦ ⟨K * (2 * constN11 * R + 3 * constN21 * R ^ 2) +
        4 * (constN31 + constN32) * R ^ 3 + (constQ31 + constQ32) * Φ.hilbertSchmidtNorm ^ 2,
      add_nonneg (add_nonneg
        (mul_nonneg (by linarith) (add_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) constN11_pos.le) hR)
          (mul_nonneg (mul_nonneg (by norm_num) constN21_pos.le) (sq_nonneg R))))
        (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg constN31_pos.le constN32_pos.le))
          (pow_nonneg hR 3)))
        (mul_nonneg (add_nonneg constQ31_pos.le constQ32_pos.le) (sq_nonneg _)),
      fun r _ _ hu hv ↦ norm_nfDrift_sub_le_of_ball hs hK hR M r hΦ hu hv⟩) hu

/-- Exact Galerkin agreement `M = some N` vs `M = none` for `nfBoundary` when `4 * L ≤ N` and
`u` is supported on `|k| ≤ L`. -/
theorem nfBoundary_some_eq_none_of_supp {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K)
    {L N : ℕ} (hLN : 4 * L ≤ N) (t : ℝ) {u : RealHSpaceZero s}
    (hu : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → u.coeff k = 0) :
    nfBoundary K (some N) t u = nfBoundary K none t u := by
  refine ext_realHSpaceZero fun n ↦ ?_
  simp only [nfBoundary, RealHSpaceZero.coeff_add, coeff_opB2 hs hK, coeff_opB3 hs hK]
  rw [opB2Coeff_some_eq_none_of_supp hLN K t hu hu n,
    opB3Coeff_some_eq_none_of_supp hLN K t hu hu hu n]

/-- Exact Galerkin agreement `M = some N` vs `M = none` for `nfDrift` on `hsTrunc s L Φ` when
`4 * L ≤ N` and `u` is supported on `|k| ≤ L`. -/
theorem nfDrift_some_eq_none_of_supp {s K : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K)
    {L N : ℕ} (hLN : 4 * L ≤ N) (t : ℝ) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s)
    {u : RealHSpaceZero s} (hu : ∀ k : ℤ, ¬ |k| ≤ (L : ℤ) → u.coeff k = 0) :
    nfDrift K (some N) t (hsTrunc s L Φ) u = nfDrift K none t (hsTrunc s L Φ) u := by
  have hK0 : 0 ≤ K := by linarith
  have hΦL : (hsTrunc s L Φ).IsHilbertSchmidt := hsTrunc_isHilbertSchmidt s L Φ
  refine ext_realHSpaceZero fun n ↦ ?_
  dsimp only [nfDrift]
  repeat rw [RealHSpaceZero.coeff_add]
  rw [coeff_opN11 hs hK0, coeff_opN21 hs hK, coeff_opN31 hs hK0, coeff_opN32 hs hK0,
    coeff_opQ2 hs hK0 (some N) t hΦL, coeff_opQ31 hs hK0 (some N) t u hΦL,
    coeff_opQ32 hs hK0 (some N) t u hΦL,
    coeff_opN11 hs hK0, coeff_opN21 hs hK, coeff_opN31 hs hK0, coeff_opN32 hs hK0,
    coeff_opQ2 hs hK0 none t hΦL, coeff_opQ31 hs hK0 none t u hΦL,
    coeff_opQ32 hs hK0 none t u hΦL,
    opN11Coeff_some_eq_none_of_supp hLN K t hu hu n,
    opN21Coeff_some_eq_none_of_supp hLN K t hu hu hu n,
    opN31Coeff_some_eq_none_of_supp hLN K t hu hu hu hu n,
    opN32Coeff_some_eq_none_of_supp hLN K t hu hu hu hu n,
    opQ2Coeff_some_eq_none_of_hsTrunc hLN K t Φ n,
    opQ31Coeff_some_eq_none_of_hsTrunc hLN K t hu Φ n,
    opQ32Coeff_some_eq_none_of_hsTrunc hLN K t hu Φ n]

end ContinuityAndGalerkin

end Papers.arxiv_2610_29935
