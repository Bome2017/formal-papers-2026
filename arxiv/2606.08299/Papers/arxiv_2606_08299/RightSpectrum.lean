module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "Octonionic structure
   operator and its right spectrum", arXiv:2606.08299, https://arxiv.org/abs/2606.08299v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08299.BlocksOneTwelve
public import Papers.arxiv_2606_08299.BlocksSixEight

/-!
# The Octonionic Right Spectrum of $h$ and Eigenspace Dimensions

Formalizes Sections 7 and 8 of Grigorian (arXiv:2606.08299):
- Theorem `thm:right-spectrum-main` (`rightEigenspace`, `isRightEigenvalue`,
  `hasSliceRightEigenvalue`, `sliceRightSpectrum_iff`, `sliceRightSpectrum_nonreal_iff`):
  classification of right eigenvalues $\lambda = \mu + Q\hat{u}$ in a complex slice
  $\mathbb{C}_{\hat{u}}$ via the quartic (`quarticPoly`) and circle (`circlePoly`) loci.
- Remark `rem:loci-geometry` (`quarticPoly_and_circlePoly_iff`, `quarticPoly_discriminant`,
  `quarticPoly_disjoint_branches`): exact three intersection points $(0,0)$ and
  $(-5/2, \pm\sqrt{15}/2)$, and separation of the two quartic branches across the negative
  discriminant interval of $100\mu^2 + 236\mu + 1 < 0$.
- Corollary `cor:full-right-spectrum` (`rightSpectrum`, `rightSpectrum_mem_iff_slice`,
  `rightSpectrum_mem_iff_radial`, `rightSpectrum_nonreal_mem_iff`,
  `rightSpectrum_g2_invariant`) and Section 8 trace--norm equations (`quarticTraceNorm`,
  `circleTraceNorm`, `rightSpectrum_mem_iff_traceNorm`).
- Corollary `cor:right-eigenspace-dimensions` (`finrank_rightEigenspace_quartic`,
  `rightEigenspace_quartic_eq_span`, `finrank_rightEigenspace_circle`,
  `rightEigenspace_circle_eq_range`, `rightEigenspace_intersection_eq_sup`,
  `finrank_rightEigenspace_intersection`, `finrank_rightEigenspace_real_*`).
- Concrete non-vacuity (`nonvacuity_rightSpectrum`) on `V := imaginary ℝ`, `iso := refl`,
  `u := fanoBasis 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08299

open Module TauCeti TauCeti.CayleyDickson TauCeti.DivisionOctonionReal SpecialHolonomy
open scoped InnerProductSpace TensorProduct

section RightSpectrum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem fdV_rsp (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : FiniteDimensional ℝ V :=
  iso.symm.toLinearEquiv.finiteDimensional

/-- The right eigenspace $E_\lambda = \ker(h - R_\lambda) \subseteq W$ for any octonion
$\lambda \in \mathbb{O}$. -/
def rightEigenspace (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (lam : DivisionOctonionReal) :
    Submodule ℝ (octW V) :=
  LinearMap.ker (structureOp iso - rightMulW V lam)

theorem rightEigenspace_def (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (lam : DivisionOctonionReal) :
    rightEigenspace iso lam = LinearMap.ker (structureOp iso - rightMulW V lam) := by
  simp only [rightEigenspace]

theorem mem_rightEigenspace_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (lam : DivisionOctonionReal)
    {w : octW V} : w ∈ rightEigenspace iso lam ↔ structureOp iso w = rightMulW V lam w := by
  simp only [rightEigenspace_def, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]

/-- An octonion $\lambda \in \mathbb{O}$ is a right eigenvalue of $h$ iff $\ker(h - R_\lambda)$
is nontrivial. -/
def isRightEigenvalue (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (lam : DivisionOctonionReal) : Prop :=
  rightEigenspace iso lam ≠ ⊥

theorem isRightEigenvalue_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (lam : DivisionOctonionReal) :
    isRightEigenvalue iso lam ↔ ∃ w : octW V, w ≠ 0 ∧ structureOp iso w = rightMulW V lam w := by
  simp only [isRightEigenvalue, rightEigenspace_def, Submodule.ne_bot_iff, LinearMap.mem_ker,
    LinearMap.sub_apply, sub_eq_zero]
  exact ⟨fun ⟨w, heq, hne⟩ ↦ ⟨w, hne, heq⟩, fun ⟨w, hne, heq⟩ ↦ ⟨w, heq, hne⟩⟩

/-- Slice octonion $\lambda = \mu + Q\hat u \in \mathbb{C}_{\hat u} = \mathbb{R} \oplus
\mathbb{R}\hat u$. -/
def sliceOct (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u : V) (μ Q : ℝ) : DivisionOctonionReal :=
  μ • (1 : DivisionOctonionReal) + Q • (iso u).1

theorem sliceOct_def (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u : V) (μ Q : ℝ) :
    sliceOct iso u μ Q = μ • (1 : DivisionOctonionReal) + Q • (iso u).1 := by
  simp only [sliceOct]

theorem rightEigenspace_sliceOct (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u : V) (μ Q : ℝ) :
    rightEigenspace iso (sliceOct iso u μ Q) = LinearMap.ker (opH iso u Q - μ • LinearMap.id) :=
  ker_structureOp_sub_rightMulW_eq iso u μ Q

/-- Decomposes any $w \in W$ into its four orthogonal $\mathrm{SU}(3)$-block components
$w_{\mathbf{1}}, w_{\mathbf{6}}, w_{\mathbf{8}}, w_{\mathbf{12}}$. -/
private theorem exists_su3_four_components (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    (w : octW V) :
    ∃ w1 ∈ su3BlockOne iso u, ∃ w6 ∈ su3BlockSix iso u,
      ∃ w8 ∈ su3BlockEight iso u, ∃ w12 ∈ su3BlockTwelve iso u,
        w = w1 + w6 + w8 + w12 := by
  have htop : w ∈ (⊤ : Submodule ℝ (octW V)) := Submodule.mem_top
  rw [← su3Block_sup_eq_top iso hu] at htop
  obtain ⟨w168, hw168, w12, hw12, hsum3⟩ := Submodule.mem_sup.mp htop
  obtain ⟨w16, hw16, w8, hw8, hsum2⟩ := Submodule.mem_sup.mp hw168
  obtain ⟨w1, hw1, w6, hw6, hsum1⟩ := Submodule.mem_sup.mp hw16
  refine ⟨w1, hw1, w6, hw6, w8, hw8, w12, hw12, ?_⟩
  rw [← hsum3, ← hsum2, ← hsum1]

private theorem eq_zero_of_sum_su3Four (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    {w1 w6 w8 w12 : octW V}
    (h1 : w1 ∈ su3BlockOne iso u) (h6 : w6 ∈ su3BlockSix iso u)
    (h8 : w8 ∈ su3BlockEight iso u) (h12 : w12 ∈ su3BlockTwelve iso u)
    (hsum : w1 + w6 + w8 + w12 = 0) :
    w1 = 0 ∧ w6 = 0 ∧ w8 = 0 ∧ w12 = 0 := by
  have hi {x y : octW V} {i j : Fin 4} (hij : i ≠ j)
      (hx : x ∈ su3Summand iso u i) (hy : y ∈ su3Summand iso u j) : ⟪x, y⟫_ℝ = 0 :=
    Submodule.isOrtho_iff_inner_eq.mp (su3Summand_isOrtho iso hu hij) x hx y hy
  have hz (x : octW V) (h : ⟪x, x⟫_ℝ = 0) : x = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp h
  have hs (z : octW V) : ⟪w1, z⟫_ℝ + ⟪w6, z⟫_ℝ + ⟪w8, z⟫_ℝ + ⟪w12, z⟫_ℝ = 0 := by
    have := congrArg (fun x ↦ ⟪x, z⟫_ℝ) hsum
    simpa only [inner_add_left, inner_zero_left] using this
  have h1' : w1 ∈ su3Summand iso u 0 := by simpa using h1
  have h6' : w6 ∈ su3Summand iso u 1 := by simpa using h6
  have h8' : w8 ∈ su3Summand iso u 2 := by simpa using h8
  have h12' : w12 ∈ su3Summand iso u 3 := by simpa using h12
  refine ⟨hz w1 ?_, hz w6 ?_, hz w8 ?_, hz w12 ?_⟩
  · have := hs w1
    rw [hi (by decide) h6' h1', hi (by decide) h8' h1', hi (by decide) h12' h1'] at this; linarith
  · have := hs w6
    rw [hi (by decide) h1' h6', hi (by decide) h8' h6', hi (by decide) h12' h6'] at this; linarith
  · have := hs w8
    rw [hi (by decide) h1' h8', hi (by decide) h6' h8', hi (by decide) h12' h8'] at this; linarith
  · have := hs w12
    rw [hi (by decide) h1' h12', hi (by decide) h6' h12', hi (by decide) h8' h12'] at this; linarith

/-- On any $H_{u, Q}$-eigenspace for $Q \neq 0$, only the $\mathbf{1}^{\oplus 4}$- and
$\mathbf{8}^{\oplus 2}$-blocks can contribute:
$\ker(H_{u, Q} - \mu\,\mathrm{id}) =
(\ker(H_{u, Q} - \mu\,\mathrm{id}) \cap \mathbf{1}^{\oplus 4}) \sqcup
(\ker(H_{u, Q} - \mu\,\mathrm{id}) \cap \mathbf{8}^{\oplus 2})$. -/
theorem ker_opH_eq_inf_one_sup_inf_eight (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    {μ Q : ℝ} (hQ : Q ≠ 0) :
    LinearMap.ker (opH iso u Q - μ • LinearMap.id) =
      (LinearMap.ker (opH iso u Q - μ • LinearMap.id) ⊓ su3BlockOne iso u) ⊔
        (LinearMap.ker (opH iso u Q - μ • LinearMap.id) ⊓ su3BlockEight iso u) := by
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  intro w hw
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hw
  obtain ⟨w1, h1, w6, h6, w8, h8, w12, h12, rfl⟩ := exists_su3_four_components iso hu w
  have hw1 : opH iso u Q w1 - μ • w1 ∈ su3BlockOne iso u :=
    Submodule.sub_mem _ (opH_mem_su3BlockOne iso hu Q h1) (Submodule.smul_mem _ _ h1)
  have hw6 : opH iso u Q w6 - μ • w6 ∈ su3BlockSix iso u :=
    Submodule.sub_mem _ (opH_mem_su3BlockSix iso hu Q h6) (Submodule.smul_mem _ _ h6)
  have hw8 : opH iso u Q w8 - μ • w8 ∈ su3BlockEight iso u :=
    Submodule.sub_mem _ (opH_mem_su3BlockEight iso hu Q h8) (Submodule.smul_mem _ _ h8)
  have hw12 : opH iso u Q w12 - μ • w12 ∈ su3BlockTwelve iso u :=
    Submodule.sub_mem _ (opH_mem_su3BlockTwelve iso Q h12) (Submodule.smul_mem _ _ h12)
  have hsum : (opH iso u Q w1 - μ • w1) + (opH iso u Q w6 - μ • w6) +
      (opH iso u Q w8 - μ • w8) + (opH iso u Q w12 - μ • w12) = 0 := by
    have h0 : opH iso u Q (w1 + w6 + w8 + w12) - μ • (w1 + w6 + w8 + w12) = 0 := sub_eq_zero.mpr hw
    rw [map_add, map_add, map_add, smul_add, smul_add, smul_add] at h0
    calc (opH iso u Q w1 - μ • w1) + (opH iso u Q w6 - μ • w6) +
          (opH iso u Q w8 - μ • w8) + (opH iso u Q w12 - μ • w12)
        = (opH iso u Q w1 + opH iso u Q w6 + opH iso u Q w8 + opH iso u Q w12) -
            (μ • w1 + μ • w6 + μ • w8 + μ • w12) := by module
      _ = 0 := h0
  obtain ⟨e1, e6, e8, e12⟩ := eq_zero_of_sum_su3Four iso hu hw1 hw6 hw8 hw12 hsum
  have hw6_0 : w6 = 0 := eq_zero_of_opH_eq_smul_su3BlockSix iso hu hQ μ h6 (sub_eq_zero.mp e6)
  have hw12_0 : w12 = 0 :=
    eq_zero_of_opH_eq_smul_su3BlockTwelve iso hu hQ μ h12 (sub_eq_zero.mp e12)
  rw [hw6_0, hw12_0, add_zero, add_zero]
  refine Submodule.mem_sup.mpr ⟨w1, ⟨?_, h1⟩, w8, ⟨?_, h8⟩, rfl⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply]
    exact e1
  · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply]
    exact e8

/-- Disjointness of the $\mathbf{1}^{\oplus 4}$- and $\mathbf{8}^{\oplus 2}$-block contributions
to any $H_{u, Q}$-eigenspace. -/
theorem disjoint_ker_opH_one_eight (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    (μ Q : ℝ) :
    Disjoint
      (LinearMap.ker (opH iso u Q - μ • LinearMap.id) ⊓ su3BlockOne iso u)
      (LinearMap.ker (opH iso u Q - μ • LinearMap.id) ⊓ su3BlockEight iso u) := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  rintro w ⟨⟨_, h1⟩, ⟨_, h8⟩⟩
  have h1' : w ∈ su3Summand iso u 0 := by simpa using h1
  have h8' : w ∈ su3Summand iso u 2 := by simpa using h8
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp
    (Submodule.isOrtho_iff_inner_eq.mp (su3Summand_isOrtho iso hu (by decide)) w h1' w h8')

/-- **Theorem `thm:right-spectrum-main`**: for a fixed unit vector $u \in V$, an octonion
$\lambda = \mu + Q\hat u$ in the slice $\mathbb{C}_{\hat u} = \mathbb{R} \oplus \mathbb{R}\hat u$
is a right eigenvalue of $h$ iff $(\mu, Q)$ lies on the quartic `quarticPoly μ Q = 0` or the
circle `circlePoly μ Q = 0`. -/
theorem sliceRightSpectrum_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1) (μ Q : ℝ) :
    isRightEigenvalue iso (sliceOct iso u μ Q) ↔ quarticPoly μ Q = 0 ∨ circlePoly μ Q = 0 := by
  rw [isRightEigenvalue, rightEigenspace_sliceOct]
  by_cases hQ : Q = 0
  · subst hQ
    have hop : opH iso u 0 = structureOp iso := by
      ext w; simp [opH_apply]
    rw [hop]
    have hreal : LinearMap.ker (structureOp iso - μ • LinearMap.id) ≠ ⊥ ↔
        μ = -7 ∨ μ = -4 ∨ μ = 0 ∨ μ = realEigMinus ∨ μ = realEigPlus := by
      have := Set.ext_iff.mp (realSpectrum_structureOp iso) μ
      simpa only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] using this
    rw [hreal, quarticPoly_zero_Q, circlePoly_def]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · left; ring
      · right; ring
      · left; ring
      · left
        have hq := (realEig_quad_iff realEigMinus).mpr (Or.inl rfl)
        rw [hq]; ring
      · left
        have hq := (realEig_quad_iff realEigPlus).mpr (Or.inr rfl)
        rw [hq]; ring
    · rintro (hq | hc)
      · rw [mul_eq_zero, mul_eq_zero] at hq
        rcases hq with (rfl | h7) | hquad
        · right; right; left; rfl
        · left; linarith
        · rcases (realEig_quad_iff μ).mp hquad with rfl | rfl
          · right; right; right; left; rfl
          · right; right; right; right; rfl
      · have hm : μ * (μ + 4) = 0 := by linarith
        rcases mul_eq_zero.mp hm with rfl | h4
        · right; right; left; rfl
        · right; left; linarith
  · constructor
    · intro hne
      by_contra hneither
      push Not at hneither
      apply hne
      rw [ker_opH_eq_inf_one_sup_inf_eight iso hu hQ,
        ker_opH_inf_su3BlockOne_eq_bot iso hu hneither.1,
        ker_opH_inf_su3BlockEight_eq_bot iso hu hneither.2, bot_sup_eq]
    · rintro (hq | hc)
      · obtain ⟨w, hw1, hwne, heig⟩ := (exists_nonzero_mem_su3BlockOne_opH_iff iso hu μ Q).mpr hq
        rw [Submodule.ne_bot_iff]
        exact ⟨w, by simpa [LinearMap.mem_ker, sub_eq_zero] using heig, hwne⟩
      · obtain ⟨w, hw8, hwne, heig⟩ := (exists_nonzero_mem_su3BlockEight_opH_iff iso hu μ Q).mpr hc
        rw [Submodule.ne_bot_iff]
        exact ⟨w, by simpa [LinearMap.mem_ker, sub_eq_zero] using heig, hwne⟩

/-- Set form of **Theorem `thm:right-spectrum-main`**: the slice spectral locus in $\mathbb{R}^2$
is the union of the quartic and circle curves. -/
theorem sliceRightSpectrum_set_eq (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1) :
    {p : ℝ × ℝ | isRightEigenvalue iso (sliceOct iso u p.1 p.2)} =
      {p : ℝ × ℝ | quarticPoly p.1 p.2 = 0 ∨ circlePoly p.1 p.2 = 0} := by
  ext ⟨μ, Q⟩
  exact sliceRightSpectrum_iff iso hu μ Q

/-- Non-real right eigenvalues in the slice $\mathbb{C}_{\hat u}$ (**Theorem
`thm:right-spectrum-main`**, second statement). -/
theorem sliceRightSpectrum_nonreal_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    {μ Q : ℝ} (hQ : Q ≠ 0) :
    isRightEigenvalue iso (sliceOct iso u μ Q) ∧
      sliceOct iso u μ Q ∉ Set.range (fun r : ℝ ↦ r • (1 : DivisionOctonionReal)) ↔
      quarticPoly μ Q = 0 ∨ circlePoly μ Q = 0 := by
  have hnonreal :
      sliceOct iso u μ Q ∉ Set.range (fun r : ℝ ↦ r • (1 : DivisionOctonionReal)) := by
    rintro ⟨r, hr⟩
    have him := congrArg octImagPart hr
    simp only [sliceOct_def, map_add, map_smul, octImagPart_one, smul_zero, zero_add,
      octImagPart_coe] at him
    have hn := congrArg norm him
    rw [norm_zero, norm_smul, iso.norm_map, hu, mul_one, Real.norm_eq_abs, eq_comm, abs_eq_zero]
      at hn
    exact hQ hn
  simp only [hnonreal, not_false_eq_true, and_true, sliceRightSpectrum_iff iso hu μ Q]

/-! ### Remark `rem:loci-geometry`: intersections and disjoint branches -/

/-- **Remark `rem:loci-geometry` (intersections)**: the quartic locus `quarticPoly μ Q = 0` and
the circle locus `circlePoly μ Q = 0` intersect at exactly the three points
$(0, 0)$ and $(-5/2, \pm\sqrt{15}/2)$. -/
theorem quarticPoly_and_circlePoly_iff (μ Q : ℝ) :
    quarticPoly μ Q = 0 ∧ circlePoly μ Q = 0 ↔
      (μ = 0 ∧ Q = 0) ∨
      (μ = -5 / 2 ∧ Q = Real.sqrt 15 / 2) ∨
      (μ = -5 / 2 ∧ Q = -Real.sqrt 15 / 2) := by
  have h15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨hq, hc⟩
    have hid : quarticPoly μ Q - (μ ^ 2 + 2 * μ - 14 + Q ^ 2) * circlePoly μ Q =
        15 * Q ^ 2 - 9 * μ ^ 2 := by
      rw [quarticPoly_def, circlePoly_def]; ring
    rw [quarticPoly_def] at hq
    rw [circlePoly_def] at hc
    have hQ2 : Q ^ 2 = -(μ ^ 2 + 4 * μ) := by linarith
    have hlin : μ * (2 * μ + 5) = 0 := by
      rw [← quarticPoly_def] at hq
      rw [← circlePoly_def] at hc
      rw [hq, hc] at hid
      nlinarith
    rcases mul_eq_zero.mp hlin with rfl | h25
    · left; refine ⟨rfl, ?_⟩
      have : Q ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp this
    · have hμ : μ = -5 / 2 := by linarith
      have hQsq : Q ^ 2 = (Real.sqrt 15 / 2) ^ 2 := by rw [hQ2, hμ]; nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hQsq with hpos | hneg
      · right; left; exact ⟨hμ, hpos⟩
      · right; right; exact ⟨hμ, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · constructor <;> [rw [quarticPoly_def]; rw [circlePoly_def]] <;> ring
    · constructor <;> [rw [quarticPoly_def]; rw [circlePoly_def]] <;> nlinarith
    · constructor <;> [rw [quarticPoly_def]; rw [circlePoly_def]] <;> nlinarith

/-- Quadratic expression for $Y = Q^2$ on the quartic locus:
`quarticPoly μ Q = (Q^2)^2 + (2μ^2 + 6μ + 1) Q^2 + (μ^4 + 6μ^3 - 15μ^2 - 56μ)`. -/
theorem quarticPoly_as_quadratic_in_sq (μ Q : ℝ) :
    4 * quarticPoly μ Q =
      (2 * Q ^ 2 + (2 * μ ^ 2 + 6 * μ + 1)) ^ 2 - (100 * μ ^ 2 + 236 * μ + 1) := by
  rw [quarticPoly_def]; ring

/-- Whenever `quarticPoly μ Q = 0`, the discriminant $100\mu^2 + 236\mu + 1 \ge 0$, so the
quartic locus splits into two disjoint $\mu$-branches separated by the open interval where
$100\mu^2 + 236\mu + 1 < 0$ (which includes e.g. $[-2, -1/200]$ and separates
$[-7, \mu_{\mathrm{fold}}]$ from $[0, \mu_+]$). -/
theorem quarticPoly_discriminant_nonneg {μ Q : ℝ} (hq : quarticPoly μ Q = 0) :
    0 ≤ 100 * μ ^ 2 + 236 * μ + 1 := by
  have h := quarticPoly_as_quadratic_in_sq μ Q
  rw [hq, mul_zero] at h
  nlinarith [sq_nonneg (2 * Q ^ 2 + (2 * μ ^ 2 + 6 * μ + 1))]

/-- Separation of the two branches of the quartic locus (Figure `fig:loci` & `rem:loci-geometry`):
any point $(\mu, Q)$ with `quarticPoly μ Q = 0` lies either in the left closed loop
$-7 \le \mu \le (-59 - 24\sqrt{6})/50 < 0$ or in the right closed loop
$0 \le \mu \le \mu_+$. -/
theorem quarticPoly_two_branches {μ Q : ℝ} (hq : quarticPoly μ Q = 0) :
    (-7 ≤ μ ∧ μ ≤ (-59 - 24 * Real.sqrt 6) / 50) ∨
    (0 ≤ μ ∧ μ ≤ realEigPlus) := by
  have hdisc := quarticPoly_discriminant_nonneg hq
  have hc : 25 * (100 * μ ^ 2 + 236 * μ + 1) = (50 * μ + 59) ^ 2 - (24 * Real.sqrt 6) ^ 2 := by
    have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hge : (24 * Real.sqrt 6) ^ 2 ≤ (50 * μ + 59) ^ 2 := by linarith
  have hs6_lo : (2 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs6_hi : Real.sqrt 6 < (5 / 2 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h33_lo : (5 : ℝ) < Real.sqrt 33 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h33_hi : Real.sqrt 33 < 6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hm_lo : (-5 / 2 : ℝ) < realEigMinus := by rw [realEigMinus_def]; linarith
  have hm_hi : realEigMinus < -2 := by rw [realEigMinus_def]; linarith
  have hp_lo : (3 : ℝ) < realEigPlus := by rw [realEigPlus_def]; linarith
  have hp_hi : realEigPlus < 7 / 2 := by rw [realEigPlus_def]; linarith
  have hfac : μ ^ 4 + 6 * μ ^ 3 - 15 * μ ^ 2 - 56 * μ =
      μ * (μ + 7) * (μ - realEigMinus) * (μ - realEigPlus) := by
    have heq : (μ - realEigMinus) * (μ - realEigPlus) = μ ^ 2 - μ - 8 := by
      rw [realEigMinus_def, realEigPlus_def]
      have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
      nlinarith
    calc μ ^ 4 + 6 * μ ^ 3 - 15 * μ ^ 2 - 56 * μ
        = μ * (μ + 7) * (μ ^ 2 - μ - 8) := by ring
      _ = μ * (μ + 7) * ((μ - realEigMinus) * (μ - realEigPlus)) := by rw [heq]
      _ = μ * (μ + 7) * (μ - realEigMinus) * (μ - realEigPlus) := by ring
  have hbranch : μ ≤ (-59 - 24 * Real.sqrt 6) / 50 ∨ (-59 + 24 * Real.sqrt 6) / 50 ≤ μ := by
    by_cases hpos : 0 ≤ 50 * μ + 59
    · right
      have hab : 24 * Real.sqrt 6 ≤ 50 * μ + 59 := by
        nlinarith [Real.sqrt_nonneg 6]
      linarith
    · left
      push Not at hpos
      have hab : 24 * Real.sqrt 6 ≤ -(50 * μ + 59) := by
        nlinarith [Real.sqrt_nonneg 6]
      linarith
  rcases hbranch with hL | hR
  · left
    refine ⟨?_, hL⟩
    by_contra hlt; push Not at hlt
    have a1 : μ < 0 := by linarith
    have a2 : μ + 7 < 0 := by linarith
    have a3 : μ - realEigMinus < 0 := by linarith
    have a4 : μ - realEigPlus < 0 := by linarith
    have hP : 0 < μ * (μ + 7) * (μ - realEigMinus) * (μ - realEigPlus) :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg a1 a2) a3) a4
    have hB : 0 < 2 * μ ^ 2 + 6 * μ + 1 := by nlinarith
    have hQ4 : 0 ≤ Q ^ 4 := by positivity
    have hBQ2 : 0 ≤ (2 * μ ^ 2 + 6 * μ + 1) * Q ^ 2 :=
      mul_nonneg (le_of_lt hB) (sq_nonneg Q)
    rw [quarticPoly_def] at hq
    have hdecomp : quarticPoly μ Q =
        Q ^ 4 + (2 * μ ^ 2 + 6 * μ + 1) * Q ^ 2 +
          μ * (μ + 7) * (μ - realEigMinus) * (μ - realEigPlus) := by
      rw [quarticPoly_def, ← hfac]; ring
    rw [quarticPoly_def] at hdecomp
    linarith
  · right
    have hgt0 : (-59 + 24 * Real.sqrt 6) / 50 > -1 / 4 := by linarith
    have hB : 0 < 2 * μ ^ 2 + 6 * μ + 1 := by nlinarith
    have hQ4 : 0 ≤ Q ^ 4 := by positivity
    have hBQ2 : 0 ≤ (2 * μ ^ 2 + 6 * μ + 1) * Q ^ 2 :=
      mul_nonneg (le_of_lt hB) (sq_nonneg Q)
    have hdecomp : quarticPoly μ Q =
        Q ^ 4 + (2 * μ ^ 2 + 6 * μ + 1) * Q ^ 2 +
          μ * (μ + 7) * (μ - realEigMinus) * (μ - realEigPlus) := by
      rw [quarticPoly_def, ← hfac]; ring
    have hP : μ * (μ + 7) * (μ - realEigMinus) * (μ - realEigPlus) ≤ 0 := by linarith
    have hμneg : 0 ≤ μ := by
      by_contra hlt; push Not at hlt
      have a1 : μ < 0 := hlt
      have a2 : 0 < μ + 7 := by linarith
      have a3 : 0 < μ - realEigMinus := by linarith
      have a4 : μ - realEigPlus < 0 := by linarith
      have : 0 < μ * (μ + 7) * (μ - realEigMinus) * (μ - realEigPlus) :=
        mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos a1 a2) a3) a4
      linarith
    refine ⟨hμneg, ?_⟩
    by_contra hgt; push Not at hgt
    have a1 : 0 < μ := by linarith
    have a2 : 0 < μ + 7 := by linarith
    have a3 : 0 < μ - realEigMinus := by linarith
    have a4 : 0 < μ - realEigPlus := by linarith
    have : 0 < μ * (μ + 7) * (μ - realEigMinus) * (μ - realEigPlus) := by positivity
    linarith

/-! ### Corollary `cor:full-right-spectrum` and Section 8 trace--norm formulation -/

/-- The full octonionic right spectrum $\mathrm{Spec}_{\mathrm{right}}(h) \subseteq \mathbb{O}$. -/
def rightSpectrum (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : Set DivisionOctonionReal :=
  {lam : DivisionOctonionReal | isRightEigenvalue iso lam}

@[simp] theorem mem_rightSpectrum_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (lam : DivisionOctonionReal) :
    lam ∈ rightSpectrum iso ↔ isRightEigenvalue iso lam := by
  rfl

/-- $G_2$-equivariance of $h$ gives $G_2$-invariance of `rightSpectrum`: if
$h(w) = w\lambda$ and $\gamma \in G_2$, then $h(\gamma\cdot w) = (\gamma\cdot w)\gamma(\lambda)$. -/
theorem rightSpectrum_algAut_invariant (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (g : AlgAut)
    (lam : DivisionOctonionReal) :
    g lam ∈ rightSpectrum iso ↔ lam ∈ rightSpectrum iso := by
  suffices hfwd : ∀ (f : AlgAut) (z : DivisionOctonionReal),
      isRightEigenvalue iso z → isRightEigenvalue iso (f z) from
    ⟨fun hg ↦ by simpa using hfwd g⁻¹ (g lam) hg, fun h ↦ hfwd g lam h⟩
  intro f z hz
  rw [isRightEigenvalue_iff] at hz ⊢
  obtain ⟨w, hwne, heq⟩ := hz
  refine ⟨diagAction iso f w, fun h0 ↦ hwne ((diagAction iso f).injective (by simpa using h0)), ?_⟩
  rw [structureOp_diagAction iso f w, heq, diagAction_rightMulW]

private theorem exists_unitV_of_octImag (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (lam : DivisionOctonionReal) :
    ∃ u : V, ‖u‖ = 1 ∧ lam = sliceOct iso u lam.fst.re ‖octImagPart lam‖ := by
  by_cases him : octImagPart lam = 0
  · refine ⟨iso.symm (fanoBasis 0), ?_, ?_⟩
    · rw [iso.symm.norm_map, fanoBasis.orthonormal.1 0]
    · rw [sliceOct_def, him, norm_zero, zero_smul, add_zero]
      have hl := congrArg Subtype.val him
      rw [coe_octImagPart, Submodule.coe_zero, sub_eq_zero] at hl
      exact hl
  · have hnpos : ‖octImagPart lam‖ ≠ 0 := norm_ne_zero_iff.mpr him
    let u : V := (‖octImagPart lam‖)⁻¹ • iso.symm (octImagPart lam)
    refine ⟨u, ?_, ?_⟩
    · simp only [u, norm_smul, _root_.norm_inv, iso.symm.norm_map, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hnpos]
    · rw [sliceOct_def, map_smul, iso.apply_symm_apply, Submodule.coe_smul,
        smul_smul, mul_inv_cancel₀ hnpos, one_smul, coe_octImagPart, add_sub_cancel]

/-- **Corollary `cor:full-right-spectrum` (slice union)**:
$\lambda \in \mathrm{Spec}_{\mathrm{right}}(h)$ iff there exists a unit vector $u \in V$ and
$(\mu, Q)$ on the quartic or circle locus such that $\lambda = \mu + Q\hat u$. -/
theorem rightSpectrum_mem_iff_exists_unitV (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (lam : DivisionOctonionReal) :
    lam ∈ rightSpectrum iso ↔
      ∃ (u : V), ‖u‖ = 1 ∧ ∃ μ Q : ℝ,
        lam = sliceOct iso u μ Q ∧ (quarticPoly μ Q = 0 ∨ circlePoly μ Q = 0) := by
  constructor
  · intro hlam
    obtain ⟨u, hu, hlam_eq⟩ := exists_unitV_of_octImag iso lam
    refine ⟨u, hu, lam.fst.re, ‖octImagPart lam‖, hlam_eq, ?_⟩
    rw [mem_rightSpectrum_iff, hlam_eq] at hlam
    exact (sliceRightSpectrum_iff iso hu lam.fst.re ‖octImagPart lam‖).mp hlam
  · rintro ⟨u, hu, μ, Q, rfl, hloci⟩
    exact (sliceRightSpectrum_iff iso hu μ Q).mpr hloci

/-- **Corollary `cor:full-right-spectrum` (radial hypersurface form)**:
$\lambda \in \mathrm{Spec}_{\mathrm{right}}(h)$ iff $(\mu, r) = (\mathrm{Re}(\lambda),
|\mathrm{Im}(\lambda)|)$ lies on the quartic or circle locus. -/
theorem rightSpectrum_mem_iff_radial (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (lam : DivisionOctonionReal) :
    lam ∈ rightSpectrum iso ↔
      quarticPoly lam.fst.re ‖octImagPart lam‖ = 0 ∨
        circlePoly lam.fst.re ‖octImagPart lam‖ = 0 := by
  obtain ⟨u, hu, hlam⟩ := exists_unitV_of_octImag iso lam
  conv_lhs => rw [hlam]
  exact sliceRightSpectrum_iff iso hu lam.fst.re ‖octImagPart lam‖

/-- Unit-imaginary-octonion form of **Corollary `cor:full-right-spectrum`**:
$\lambda \in \mathrm{Spec}_{\mathrm{right}}(h)$ iff $\lambda = \mu + Q\hat u$ for some unit
$\hat u \in \mathrm{Im}\,\mathbb{O}$ and $(\mu, Q)$ in the quartic or circle locus. -/
theorem rightSpectrum_mem_iff_exists_unitImag (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (lam : DivisionOctonionReal) :
    lam ∈ rightSpectrum iso ↔
      ∃ (uhat : imaginary ℝ), ‖uhat‖ = 1 ∧ ∃ μ Q : ℝ,
        lam = μ • (1 : DivisionOctonionReal) + Q • uhat.1 ∧
          (quarticPoly μ Q = 0 ∨ circlePoly μ Q = 0) := by
  rw [rightSpectrum_mem_iff_exists_unitV]
  constructor
  · rintro ⟨u, hu, μ, Q, rfl, h⟩
    exact ⟨iso u, by simp [hu], μ, Q, sliceOct_def iso u μ Q, h⟩
  · rintro ⟨uhat, huhat, μ, Q, rfl, h⟩
    refine ⟨iso.symm uhat, by simp [huhat], μ, Q, ?_, h⟩
    simp [sliceOct_def]

/-- Quartic trace--norm polynomial (`eq:quartic-trace-norm` in Section 8):
$N^2 + (3T + 1)N - 4T^2 - 28T$. -/
def quarticTraceNormPoly (T N : ℝ) : ℝ :=
  N ^ 2 + (3 * T + 1) * N - 4 * T ^ 2 - 28 * T

/-- Circle trace--norm polynomial (`eq:circle-trace-norm` in Section 8): $N + 2T$. -/
def circleTraceNormPoly (T N : ℝ) : ℝ := N + 2 * T

theorem quarticTraceNormPoly_eq (μ Q : ℝ) :
    quarticTraceNormPoly (2 * μ) (μ ^ 2 + Q ^ 2) = quarticPoly μ Q := by
  rw [quarticTraceNormPoly, quarticPoly_def]; ring

theorem circleTraceNormPoly_eq (μ Q : ℝ) :
    circleTraceNormPoly (2 * μ) (μ ^ 2 + Q ^ 2) = circlePoly μ Q := by
  rw [circleTraceNormPoly, circlePoly_def]; ring

private theorem trace_oct_eq_two_re (lam : DivisionOctonionReal) :
    TauCeti.CayleyDickson.trace lam = 2 * lam.fst.re :=
  TauCeti.CayleyDickson.trace_apply (R := ℝ) lam

private theorem normSq_oct_eq_re_sq_add_imag_norm_sq (lam : DivisionOctonionReal) :
    TauCeti.CayleyDickson.normSq lam = lam.fst.re ^ 2 + ‖octImagPart lam‖ ^ 2 := by
  have h1 : lam = lam.fst.re • (1 : DivisionOctonionReal) + (octImagPart lam).1 := by simp
  conv_lhs => rw [h1]
  rw [TauCeti.CayleyDickson.normSq_add_of_mem _ (octImagPart lam).2,
    TauCeti.CayleyDickson.normSq_smul, map_one, mul_one,
    TauCeti.CayleyDickson.normSq_eq_norm_mul_self, ← Submodule.norm_coe, ← sq]
  have hre : imaginaryForm (lam.fst.re • (1 : DivisionOctonionReal)) (octImagPart lam).1 = 0 := by
    rw [← inner_eq_imaginaryForm_of_mem (octImagPart lam).2, real_inner_smul_left,
      one_inner_of_mem_imaginary (octImagPart lam).2, mul_zero]
  rw [hre, mul_zero, add_zero]

/-- **Section 8 trace--norm characterization** (`eq:quartic-trace-norm` & `eq:circle-trace-norm`):
$\lambda \in \mathrm{Spec}_{\mathrm{right}}(h)$ iff either
$N(\lambda)^2 + (3T(\lambda) + 1)N(\lambda) - 4T(\lambda)^2 - 28T(\lambda) = 0$ or
$N(\lambda) + 2T(\lambda) = 0$, where $T(\lambda) = \lambda + \bar\lambda$ and
$N(\lambda) = \lambda\bar\lambda$. -/
theorem rightSpectrum_mem_iff_traceNorm (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    (lam : DivisionOctonionReal) :
    lam ∈ rightSpectrum iso ↔
      quarticTraceNormPoly (TauCeti.CayleyDickson.trace lam)
        (TauCeti.CayleyDickson.normSq lam) = 0 ∨
      circleTraceNormPoly (TauCeti.CayleyDickson.trace lam)
        (TauCeti.CayleyDickson.normSq lam) = 0 := by
  rw [rightSpectrum_mem_iff_radial, trace_oct_eq_two_re, normSq_oct_eq_re_sq_add_imag_norm_sq,
    quarticTraceNormPoly_eq, circleTraceNormPoly_eq]

/-! ### Corollary `cor:right-eigenspace-dimensions`: explicit eigenspaces & dimensions -/

/-- **Corollary `cor:right-eigenspace-dimensions`, item 1**: for $Q \neq 0$, if $(\mu, Q)$ lies on
the quartic locus but not the circle locus, then `rightEigenspace` is $1$-dimensional and spanned by
$v_1(\mu, Q) \in \mathbf{1}^{\oplus 4}$. -/
theorem rightEigenspace_quartic_only (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    {μ Q : ℝ} (hQ : Q ≠ 0) (hq : quarticPoly μ Q = 0) (hc : circlePoly μ Q ≠ 0) :
    rightEigenspace iso (sliceOct iso u μ Q) = Submodule.span ℝ {v1Vec iso u μ Q} := by
  rw [rightEigenspace_sliceOct, ker_opH_eq_inf_one_sup_inf_eight iso hu hQ,
    ker_opH_inf_su3BlockOne_eq_span iso hu hQ hq,
    ker_opH_inf_su3BlockEight_eq_bot iso hu hc, sup_bot_eq]

theorem finrank_rightEigenspace_quartic_only (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    {μ Q : ℝ} (hQ : Q ≠ 0) (hq : quarticPoly μ Q = 0) (hc : circlePoly μ Q ≠ 0) :
    Module.finrank ℝ (rightEigenspace iso (sliceOct iso u μ Q)) = 1 := by
  rw [rightEigenspace_quartic_only iso hu hQ hq hc]
  exact finrank_span_singleton (v1Vec_ne_zero iso hu hQ)

/-- **Corollary `cor:right-eigenspace-dimensions`, item 2**: for $Q \neq 0$, if $(\mu, Q)$ lies on
the circle locus but not the quartic locus, then `rightEigenspace` is $8$-dimensional and equals
$\{Q\alpha + \mu\omega_\alpha : \alpha \in \mathbf{8}\}$. -/
theorem rightEigenspace_circle_only (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    {μ Q : ℝ} (hQ : Q ≠ 0) (hq : quarticPoly μ Q ≠ 0) (hc : circlePoly μ Q = 0) :
    rightEigenspace iso (sliceOct iso u μ Q) = LinearMap.range (eightEigEmbed iso u μ Q) := by
  rw [rightEigenspace_sliceOct, ker_opH_eq_inf_one_sup_inf_eight iso hu hQ,
    ker_opH_inf_su3BlockOne_eq_bot iso hu hq,
    ker_opH_inf_su3BlockEight_eq_range iso hu hQ hc, bot_sup_eq]

theorem finrank_rightEigenspace_circle_only (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    {μ Q : ℝ} (hQ : Q ≠ 0) (hq : quarticPoly μ Q ≠ 0) (hc : circlePoly μ Q = 0) :
    Module.finrank ℝ (rightEigenspace iso (sliceOct iso u μ Q)) = 8 := by
  let _ := fdV_rsp iso
  rw [rightEigenspace_circle_only iso hu hQ hq hc,
    LinearMap.finrank_range_of_inj (eightEigEmbed_injective iso hu hQ),
    finrank_su3EightSymm iso hu]

/-- At $(-5/2, Q)$ with $Q^2 = 15/4$, $(7/6) \cdot v_1(-5/2, Q) =
105\eta_1 - 10Q\eta_2 - 35\eta_3 + 28Q\eta_4$. -/
theorem intersection_oneBlock_vector_eq (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u : V) {Q : ℝ}
    (hQ2 : Q ^ 2 = 15 / 4) :
    (7 / 6 : ℝ) • v1Vec iso u (-5 / 2) Q =
      (105 : ℝ) • eta1 u - (10 * Q) • eta2 iso - (35 : ℝ) • eta3 iso u +
        (28 * Q) • eta4 iso u := by
  rw [v1Vec_def, v1Coords_zero, v1Coords_one, v1Coords_two, v1Coords_three]
  have c0 : (7 / 6 : ℝ) * (6 * (Q ^ 2 - (-5 / 2) ^ 2 - 7 * (-5 / 2))) = 105 := by nlinarith
  have c1 : (7 / 6 : ℝ) * (-(6 * Q / 7) * (Q ^ 2 + (-5 / 2) ^ 2)) = -(10 * Q) := by
    calc (7 / 6 : ℝ) * (-(6 * Q / 7) * (Q ^ 2 + (-5 / 2) ^ 2))
        = -Q * (Q ^ 2 + 25 / 4) := by ring
      _ = -(10 * Q) := by rw [hQ2]; ring
  have c2 : (7 / 6 : ℝ) * -(Q ^ 2 * (-5 / 2 + 6) + (-5 / 2) * (-5 / 2 + 1) * (-5 / 2 + 7)) =
      -35 := by nlinarith
  have c3 : (7 / 6 : ℝ) * (Q * (Q ^ 2 + (-5 / 2 + 7) ^ 2)) = 28 * Q := by nlinarith
  rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
    c0, c1, c2, c3]
  module

/-- At $\mu = -5/2$, $(-2) \cdot \mathrm{eightEigEmbed}(\alpha) =
-2Q\alpha + 5\omega_\alpha$. -/
theorem intersection_eightBlock_vector_eq (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u : V) (Q : ℝ)
    (α : su3EightSymm iso u) :
    (-2 : ℝ) • eightEigEmbed iso u (-5 / 2) Q α =
      -(2 * Q) • tensorOfEnd iso α.1 + (5 : ℝ) • tensorOfEnd iso (omegaEnd iso u α.1) := by
  rw [eightEigEmbed_apply, smul_add, smul_smul, smul_smul]
  have ha : (-2 : ℝ) * Q = -(2 * Q) := by ring
  have hb : (-2 : ℝ) * (-5 / 2 : ℝ) = 5 := by norm_num
  rw [ha, hb]

/-- **Corollary `cor:right-eigenspace-dimensions`, item 3 (decomposition)**: at the two non-real
intersection points $\mu = -5/2$, $Q = \pm \sqrt{15}/2$, the right eigenspace is the direct sum
of the $1$-dimensional span in $\mathbf{1}^{\oplus 4}$ and the $8$-dimensional image in
$\mathbf{8}^{\oplus 2}$ (given explicitly by $105\eta_1 - 10Q\eta_2 - 35\eta_3 + 28Q\eta_4$ and
$-2Q\alpha + 5\omega_\alpha$). -/
theorem rightEigenspace_intersection_eq_sup (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    {Q : ℝ} (hQ : Q = Real.sqrt 15 / 2 ∨ Q = -Real.sqrt 15 / 2) :
    let vInt := (105 : ℝ) • eta1 u - (10 * Q) • eta2 iso - (35 : ℝ) • eta3 iso u +
      (28 * Q) • eta4 iso u
    rightEigenspace iso (sliceOct iso u (-5 / 2) Q) =
      Submodule.span ℝ {vInt} ⊔ LinearMap.range (eightEigEmbed iso u (-5 / 2) Q) := by
  have hs_ne : Real.sqrt 15 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hQne : Q ≠ 0 := by
    rcases hQ with rfl | rfl
    · exact div_ne_zero hs_ne (by norm_num)
    · exact div_ne_zero (neg_ne_zero.mpr hs_ne) (by norm_num)
  have hQ2 : Q ^ 2 = 15 / 4 := by
    have hs : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    rcases hQ with rfl | rfl <;> nlinarith
  have hpts : quarticPoly (-5 / 2) Q = 0 ∧ circlePoly (-5 / 2) Q = 0 := by
    rw [quarticPoly_and_circlePoly_iff]
    rcases hQ with rfl | rfl
    · right; left; exact ⟨rfl, rfl⟩
    · right; right; exact ⟨rfl, rfl⟩
  have hspan : Submodule.span ℝ {((105 : ℝ) • eta1 u - (10 * Q) • eta2 iso -
        (35 : ℝ) • eta3 iso u + (28 * Q) • eta4 iso u)} =
      Submodule.span ℝ {v1Vec iso u (-5 / 2) Q} := by
    rw [← intersection_oneBlock_vector_eq iso u hQ2]
    exact Submodule.span_singleton_smul_eq (by norm_num) _
  dsimp only
  rw [hspan, rightEigenspace_sliceOct, ker_opH_eq_inf_one_sup_inf_eight iso hu hQne,
    ker_opH_inf_su3BlockOne_eq_span iso hu hQne hpts.1,
    ker_opH_inf_su3BlockEight_eq_range iso hu hQne hpts.2]

theorem finrank_rightEigenspace_intersection (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    {Q : ℝ} (hQ : Q = Real.sqrt 15 / 2 ∨ Q = -Real.sqrt 15 / 2) :
    Module.finrank ℝ (rightEigenspace iso (sliceOct iso u (-5 / 2) Q)) = 9 := by
  let _ := fdV_rsp iso
  have hs_ne : Real.sqrt 15 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hQne : Q ≠ 0 := by
    rcases hQ with rfl | rfl
    · exact div_ne_zero hs_ne (by norm_num)
    · exact div_ne_zero (neg_ne_zero.mpr hs_ne) (by norm_num)
  have hQ2 : Q ^ 2 = 15 / 4 := by
    have hs : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    rcases hQ with rfl | rfl <;> nlinarith
  have hpts : quarticPoly (-5 / 2) Q = 0 ∧ circlePoly (-5 / 2) Q = 0 := by
    rw [quarticPoly_and_circlePoly_iff]
    rcases hQ with rfl | rfl
    · right; left; exact ⟨rfl, rfl⟩
    · right; right; exact ⟨rfl, rfl⟩
  let A := LinearMap.ker (opH iso u Q - (-5 / 2 : ℝ) • LinearMap.id) ⊓ su3BlockOne iso u
  let B := LinearMap.ker (opH iso u Q - (-5 / 2 : ℝ) • LinearMap.id) ⊓ su3BlockEight iso u
  have hdisj : Disjoint A B := disjoint_ker_opH_one_eight iso hu (-5 / 2) Q
  have heq : rightEigenspace iso (sliceOct iso u (-5 / 2) Q) = A ⊔ B := by
    rw [rightEigenspace_sliceOct, ker_opH_eq_inf_one_sup_inf_eight iso hu hQne]
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [← heq, hdisj.eq_bot, finrank_bot, add_zero,
    finrank_ker_opH_inf_su3BlockOne iso hu hQne hpts.1,
    finrank_ker_opH_inf_su3BlockEight iso hu hQne hpts.2] at hadd
  omega

/-- **Corollary `cor:right-eigenspace-dimensions`, item 4**: for $Q = 0$, the right eigenspaces
recover the ordinary real eigenspaces of $h$ with dimensions $1, 14, 27, 7, 7$. -/
theorem rightEigenspace_smul_one (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (μ : ℝ) :
    rightEigenspace iso (μ • (1 : DivisionOctonionReal)) =
      LinearMap.ker (structureOp iso - μ • LinearMap.id) := by
  rw [← show sliceOct iso (iso.symm (fanoBasis 0)) μ 0 = μ • (1 : DivisionOctonionReal) by
    simp [sliceOct_def], rightEigenspace_sliceOct]
  congr 1; ext w; simp [opH_apply]

theorem finrank_rightEigenspace_neg_seven (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Module.finrank ℝ (rightEigenspace iso ((-7 : ℝ) • (1 : DivisionOctonionReal))) = 1 := by
  rw [rightEigenspace_smul_one, finrank_ker_structureOp_neg_seven]

theorem finrank_rightEigenspace_neg_four (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Module.finrank ℝ (rightEigenspace iso ((-4 : ℝ) • (1 : DivisionOctonionReal))) = 14 := by
  rw [rightEigenspace_smul_one, finrank_ker_structureOp_neg_four]

theorem finrank_rightEigenspace_zero (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Module.finrank ℝ (rightEigenspace iso (0 : DivisionOctonionReal)) = 27 := by
  have h0 : (0 : DivisionOctonionReal) = (0 : ℝ) • (1 : DivisionOctonionReal) :=
    (zero_smul ℝ _).symm
  rw [h0, rightEigenspace_smul_one, finrank_ker_structureOp_zero]

theorem finrank_rightEigenspace_realEigMinus (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Module.finrank ℝ (rightEigenspace iso (realEigMinus • (1 : DivisionOctonionReal))) = 7 := by
  rw [rightEigenspace_smul_one, finrank_ker_structureOp_realEigMinus]

theorem finrank_rightEigenspace_realEigPlus (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Module.finrank ℝ (rightEigenspace iso (realEigPlus • (1 : DivisionOctonionReal))) = 7 := by
  rw [rightEigenspace_smul_one, finrank_ker_structureOp_realEigPlus]

/-! ### Explicit non-vacuity on `V = imaginary ℝ` -/

/-- Non-vacuity witness instantiating the entire right-spectral theory on `V := imaginary ℝ`,
`iso := LinearIsometryEquiv.refl ℝ (imaginary ℝ)`, and `u := fanoBasis 0`:
explicitly exhibits a nonzero point on the quartic (`(-5/2, √15/2)`), on the circle (`(-2, 2)`),
a 9-dimensional intersection eigenspace, and the 56-dimensional sum of real eigenspaces. -/
theorem nonvacuity_rightSpectrum :
    let iso : imaginary ℝ ≃ₗᵢ[ℝ] imaginary ℝ := LinearIsometryEquiv.refl ℝ (imaginary ℝ)
    let u : imaginary ℝ := fanoBasis 0
    ‖u‖ = 1 ∧
    (sliceOct iso u (-5 / 2) (Real.sqrt 15 / 2) ∈ rightSpectrum iso ∧
      Module.finrank ℝ (rightEigenspace iso (sliceOct iso u (-5 / 2) (Real.sqrt 15 / 2))) = 9) ∧
    (sliceOct iso u (-2) 2 ∈ rightSpectrum iso ∧
      Module.finrank ℝ (rightEigenspace iso (sliceOct iso u (-2) 2)) = 8) ∧
    Module.finrank ℝ (rightEigenspace iso ((-7 : ℝ) • (1 : DivisionOctonionReal))) +
      Module.finrank ℝ (rightEigenspace iso ((-4 : ℝ) • (1 : DivisionOctonionReal))) +
      Module.finrank ℝ (rightEigenspace iso (0 : DivisionOctonionReal)) +
      Module.finrank ℝ (rightEigenspace iso (realEigMinus • (1 : DivisionOctonionReal))) +
      Module.finrank ℝ (rightEigenspace iso (realEigPlus • (1 : DivisionOctonionReal))) = 56 := by
  intro iso u
  have hu : ‖u‖ = 1 := fanoBasis.orthonormal.1 0
  have hq_circ : quarticPoly (-2) 2 ≠ 0 := by
    rw [quarticPoly_def]; norm_num
  have hc_circ : circlePoly (-2) 2 = 0 := by
    rw [circlePoly_def]; norm_num
  have hmem_int : sliceOct iso u (-5 / 2) (Real.sqrt 15 / 2) ∈ rightSpectrum iso := by
    rw [mem_rightSpectrum_iff, sliceRightSpectrum_iff iso hu]
    right
    exact (quarticPoly_and_circlePoly_iff (-5 / 2) (Real.sqrt 15 / 2)).mpr
      (Or.inr (Or.inl ⟨rfl, rfl⟩)) |>.2
  have hmem_circ : sliceOct iso u (-2) 2 ∈ rightSpectrum iso := by
    rw [mem_rightSpectrum_iff, sliceRightSpectrum_iff iso hu]
    exact Or.inr hc_circ
  refine ⟨hu,
    ⟨hmem_int, finrank_rightEigenspace_intersection iso hu (Or.inl rfl)⟩,
    ⟨hmem_circ, finrank_rightEigenspace_circle_only iso hu (by norm_num) hq_circ hc_circ⟩,
    ?_⟩
  rw [finrank_rightEigenspace_neg_seven, finrank_rightEigenspace_neg_four,
    finrank_rightEigenspace_zero, finrank_rightEigenspace_realEigMinus,
    finrank_rightEigenspace_realEigPlus]

end RightSpectrum

end Papers.arxiv_2606_08299

end
