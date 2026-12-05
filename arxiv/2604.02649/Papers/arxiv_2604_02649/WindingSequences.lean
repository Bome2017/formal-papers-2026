module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergi Burniol Clotet, Françoise Dal'Bo,
   Sergio Herrero Vila, "Bellis strong stable sets on infinite hyperbolic surfaces",
   arXiv:2604.02649, https://arxiv.org/abs/2604.02649. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02649.Defs
public import Papers.arxiv_2604_02649.Winding

import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2604_02649.NestedSequence
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation

/-!
# Nested Winding Sequences and Limit Vectors on Hyperbolic Surfaces

Formalizes Section 4 (Proposition 10, ) and Subsection 4.1 (,
, and Remark ) of Burniol Clotet, Dal'Bo, and Herrero Vila
(`arXiv:2604.02649`).

## Main declarations

* `pointProj`, `surfBasepoint`, `countable_of_discrete_psl`, `translationLength_inv`
* `exists_nestedSequence_of_crosses_closed_geodesics` (Proposition 10, )
* `betaProd`, `tailProd`, `seqVector`, `rotToReal`, `betaReal`, `vAlphaReal`, `vAlpha`,
  `tendsto_seqVector` (Lemma 11, ),
  `inv_betaProd_smul_vAlphaReal_gt_attractingReal`
* `inv_betaProd_smul_I_mem_rightHalfPlane`, `exists_crossing_seqVector`, `windingTimeSeq`,
  `cauchySeq_windingTimeSeq` (Prop. 12, ), `rAlpha`, `wAlpha`,
  `tendsto_geodesicFlow_seqVector`, `exists_horocycleFlow_eq_inv_betaProd_geodesicFlow`,
  `surfProj_wAlpha_mem_closure_horocycleOrbit` (Remark, )

## Source correspondence

* `STRONG_STABLE_SETS.tex` (`arXiv:2604.02649`, Section 4):
  Prop. 10 (`716-810`), Lemma 11 (`851-909`), winding recursion (`932-942`), Prop. 12 (`959-973`),
  and Remark (`975-980`).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2604_02649

open Filter Metric MulAction Set Topology UpperHalfPlane TauCeti.UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real
open Matrix.ProjectiveSpecialLinearGroup (mk_smul_infty_eq_coe_iff upperRightHom)
open Matrix.SpecialLinearGroup (coe_dilation dilation dilation_zero)

/-! ### 1. Surface Basepoints, Countability of Discrete Subgroups, and Inverse Length -/

/-- Canonical covering projection $\mathbb{H}^2 \to S = \Gamma \backslash \mathbb{H}^2$. -/
def pointProj (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) : HyperbolicSurface Γ :=
  Quotient.mk (MulAction.orbitRel Γ ℍ) z
theorem pointProj_def (Γ : Subgroup PSL(2, ℝ)) (z : ℍ) :
    pointProj Γ z = Quotient.mk (MulAction.orbitRel Γ ℍ) z := by rfl
@[simp] theorem pointProj_smul (Γ : Subgroup PSL(2, ℝ)) (γ : Γ) (z : ℍ) :
    pointProj Γ ((γ : PSL(2, ℝ)) • z) = pointProj Γ z := Quotient.sound ⟨γ, rfl⟩
theorem pointProj_eq_iff (Γ : Subgroup PSL(2, ℝ)) (z w : ℍ) :
    pointProj Γ z = pointProj Γ w ↔ ∃ γ : Γ, (γ : PSL(2, ℝ)) • w = z := by
  rw [pointProj_def, pointProj_def, Quotient.eq]; rfl

/-- Basepoint projection $T^1 S \to S$ obtained by descending `basepoint` to $\Gamma$-quotients. -/
def surfBasepoint (Γ : Subgroup PSL(2, ℝ)) : UnitTangentSurface Γ → HyperbolicSurface Γ :=
  Quotient.map' basepoint fun _ _ ⟨γ, hγ⟩ ↦ ⟨γ, by
    change (γ : PSL(2, ℝ)) • basepoint _ = basepoint _
    rw [← basepoint_mul]; exact congrArg basepoint hγ⟩
@[simp] theorem surfBasepoint_surfProj (Γ : Subgroup PSL(2, ℝ)) (v : PSL(2, ℝ)) :
    surfBasepoint Γ (surfProj Γ v) = pointProj Γ (basepoint v) := by rfl
theorem surfBasepoint_surfGeodesicFlow (Γ : Subgroup PSL(2, ℝ)) (t : ℝ) (v : PSL(2, ℝ)) :
    surfBasepoint Γ (surfGeodesicFlow Γ t (surfProj Γ v)) = pointProj Γ (geodesicLine v t) := by
  rw [surfGeodesicFlow_surfProj, surfBasepoint_surfProj, basepoint_geodesicFlow]

private theorem finite_ball_of_discrete (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (R : ℝ) :
    {g : Γ | dist ((g : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I ≤ R}.Finite := by
  have hprop : IsProperMap fun g : Γ ↦ (g : PSL(2, ℝ)) • UpperHalfPlane.I :=
    isProperMap_psl_smul_I.comp
      Subgroup.isClosed_of_discreteTopology.isClosedEmbedding_subtypeVal.isProperMap
  rw [show {g : Γ | dist ((g : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I ≤ R} =
      (fun g : Γ ↦ (g : PSL(2, ℝ)) • UpperHalfPlane.I) ⁻¹'
        Metric.closedBall UpperHalfPlane.I R by ext g; simp [Metric.mem_closedBall]]
  exact (hprop.isCompact_preimage (isCompact_closedBall UpperHalfPlane.I R)).finite_of_discrete

/-- Every discrete subgroup of $\mathrm{PSL}(2, \mathbb{R})$ is countable. -/
theorem countable_of_discrete_psl (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] : Countable Γ := by
  have huniv : (Set.univ : Set Γ) =
      ⋃ N : ℕ, {g : Γ | dist ((g : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I ≤ N} := by
    ext g; simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
    exact ⟨⌈dist ((g : PSL(2, ℝ)) • UpperHalfPlane.I) UpperHalfPlane.I⌉₊, Nat.le_ceil _⟩
  rw [← Set.countable_univ_iff, huniv]
  exact Set.countable_iUnion fun N ↦ (finite_ball_of_discrete Γ N).countable

/-- Inversion preserves hyperbolic translation length: $\ell(\gamma^{-1}) = \ell(\gamma)$. -/
theorem translationLength_inv {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    translationLength (isHyperbolic_inv_iff.2 hg) = translationLength hg := by
  rw [← dist_smul_eq_translationLength_of_mem_axis (isHyperbolic_inv_iff.2 hg)
    (by rw [range_geodesicLine_hyperbolicAxis_inv hg]; exact ⟨0, rfl⟩),
    ← dist_smul_eq_translationLength_of_mem_axis hg ⟨0, rfl⟩,
    ← (isometry_smul ℍ g).dist_eq, smul_inv_smul, dist_comm]

/-! ### 2. Extraction of a Nested Sequence (Proposition 10) -/

private theorem hyperbolicAxis_congr {g₁ g₂ : PSL(2, ℝ)} (h₁ : IsHyperbolic g₁)
    (h₂ : IsHyperbolic g₂) (h : g₁ = g₂) : hyperbolicAxis h₁ = hyperbolicAxis h₂ := by subst h; rfl

private theorem translationLength_congr {g₁ g₂ : PSL(2, ℝ)} (h₁ : IsHyperbolic g₁)
    (h₂ : IsHyperbolic g₂) (h : g₁ = g₂) :
    translationLength h₁ = translationLength h₂ := by subst h; rfl

private theorem exists_axis_point_dist_I_le_of_side_bdd {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {a b M : ℝ} (ha_neg : a < 0) (hb_pos : 0 < b) (hab_ge : 1 ≤ -a * b)
    (ha : repellingFixedPoint hg = (a : OnePoint ℝ))
    (hb : attractingFixedPoint hg = (b : OnePoint ℝ)) (hbdd : b ≤ M ∨ -M ≤ a) :
    ∃ z ∈ Set.range (geodesicLine (hyperbolicAxis hg)),
      dist UpperHalfPlane.I z ≤ Real.arcosh (M ^ 2 / 2 + 1) := by
  let p : ℝ → ℝ := fun x ↦ (x - a) * (b - x) - 1
  have hp0 : 0 ≤ p 0 := by dsimp [p]; linarith
  have hx_ex : ∃ x : ℝ, |x| ≤ M ∧ (x - a) * (b - x) = 1 := by
    rcases hbdd with hbM | haM
    · obtain ⟨x, hx, hpx⟩ := intermediate_value_Icc' hb_pos.le
        (by fun_prop : Continuous p).continuousOn ⟨by dsimp [p]; linarith, hp0⟩
      exact ⟨x, abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩, by dsimp [p] at hpx; linarith⟩
    · obtain ⟨x, hx, hpx⟩ := intermediate_value_Icc ha_neg.le
        (by fun_prop : Continuous p).continuousOn ⟨by dsimp [p]; linarith, hp0⟩
      exact ⟨x, abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩, by dsimp [p] at hpx; linarith⟩
  obtain ⟨x, hx_abs, hxm⟩ := hx_ex
  let z : ℍ := UpperHalfPlane.mk ⟨x, 1⟩ one_pos
  refine ⟨z, (mem_range_axis_iff_im_sq_eq hg (ha_neg.trans hb_pos) ha hb z).mpr
    (by simp [z, hxm]), ?_⟩
  have hB : 1 ≤ M ^ 2 / 2 + 1 := by linarith [sq_nonneg M]
  have hle := Real.cosh_le_cosh.mp (show Real.cosh (dist UpperHalfPlane.I z) ≤
      Real.cosh (Real.arcosh (M ^ 2 / 2 + 1)) by
    rw [UpperHalfPlane.cosh_dist', Real.cosh_arcosh hB]
    simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, z, UpperHalfPlane.mk_re,
      UpperHalfPlane.mk_im]
    linarith [(sq_abs x).symm ▸ pow_le_pow_left₀ (abs_nonneg x) hx_abs 2])
  rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg (Real.arcosh_nonneg hB)] at hle

private theorem eq_range_geodesicLine_one_of_endpoint_eq_infty {g : PSL(2, ℝ)}
    (hg : IsHyperbolic g)
    (hcross : ∃ t ≥ 0, geodesicLine tildeU0 t ∈ Set.range (geodesicLine (hyperbolicAxis hg)))
    (hinf : repellingFixedPoint hg = ∞ ∨ attractingFixedPoint hg = ∞) :
    Set.range (geodesicLine (hyperbolicAxis hg)) = Set.range (geodesicLine (1 : PSL(2, ℝ))) := by
  obtain ⟨s, hs, _⟩ := exists_eq_dilation_of_endpoint_eq_infty hg hcross hinf
  rw [← range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq hg (by
    rw [hs, smul_range_geodesicLine, mul_one, ← one_mul ((dilation s : SL(2, ℝ)) : PSL(2, ℝ)),
      range_geodesicLine_mul_dilation])]

private theorem discreteTopology_conj_closure (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (f : PSL(2, ℝ)) (γ' : ℕ → Γ) :
    DiscreteTopology (Subgroup.closure (Set.range fun n ↦ f * (γ' n : PSL(2, ℝ)) * f⁻¹)) := by
  let F := Subgroup.closure (Set.range fun n ↦ f * (γ' n : PSL(2, ℝ)) * f⁻¹)
  have hmem (x : F) : f⁻¹ * (x : PSL(2, ℝ)) * f ∈ Γ :=
    Subgroup.closure_induction (p := fun y _ ↦ f⁻¹ * y * f ∈ Γ)
      (by rintro _ ⟨n, rfl⟩; simp [mul_assoc, (γ' n).2]) (by simp [Γ.one_mem])
      (fun x y _ _ hx hy ↦ by
        rw [show f⁻¹ * (x * y) * f = (f⁻¹ * x * f) * (f⁻¹ * y * f) by group]; exact Γ.mul_mem hx hy)
      (fun x _ hx ↦ by
        rw [show f⁻¹ * x⁻¹ * f = (f⁻¹ * x * f)⁻¹ by group]; exact Γ.inv_mem hx) x.2
  let φ : F → Γ := fun x ↦ ⟨f⁻¹ * (x : PSL(2, ℝ)) * f, hmem x⟩
  have hφ_inj : Function.Injective φ := fun _ _ hxy ↦
    Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val hxy)))
  rw [discreteTopology_iff_isOpen_singleton]; intro x
  rw [← show φ ⁻¹' {φ x} = {x} by ext y; simp only [mem_preimage, mem_singleton_iff, hφ_inj.eq_iff]]
  exact (isOpen_discrete {φ x}).preimage
    (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)

private theorem oriented_of_mem_axis {g : PSL(2, ℝ)} (hg : IsHyperbolic g) {a b t₀ : ℝ}
    (hab : a < b) (ha : repellingFixedPoint hg = (a : OnePoint ℝ))
    (hb : attractingFixedPoint hg = (b : OnePoint ℝ)) (ht₀ : 0 ≤ t₀)
    (hcross : geodesicLine tildeU0 t₀ ∈ Set.range (geodesicLine (hyperbolicAxis hg))) :
    a < 0 ∧ 0 < b ∧ 1 ≤ -a * b := by
  have him := (mem_range_axis_iff_im_sq_eq hg hab ha hb (geodesicLine tildeU0 t₀)).mp hcross
  rw [tildeU0_def, geodesicLine_one_apply, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im,
    zero_sub] at him
  have hexp : 1 ≤ Real.exp t₀ ^ 2 := one_le_pow₀ (Real.one_le_exp ht₀)
  exact ⟨by nlinarith, by nlinarith, by linarith⟩

private theorem exists_oriented_hyperbolic_conj {Γ : Subgroup PSL(2, ℝ)} {f : PSL(2, ℝ)} {γ : Γ}
    (hg : IsHyperbolic (f * (γ : PSL(2, ℝ)) * f⁻¹))
    (hfin : repellingFixedPoint hg ≠ ∞ ∧ attractingFixedPoint hg ≠ ∞)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hcross : geodesicLine tildeU0 t₀ ∈ Set.range (geodesicLine (hyperbolicAxis hg))) :
    ∃ γ' : Γ, ∃ h' : IsHyperbolic (f * (γ' : PSL(2, ℝ)) * f⁻¹),
      ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ 1 ≤ -a * b ∧
        repellingFixedPoint h' = (a : OnePoint ℝ) ∧ attractingFixedPoint h' = (b : OnePoint ℝ) ∧
        Set.range (geodesicLine (hyperbolicAxis h')) =
          Set.range (geodesicLine (hyperbolicAxis hg)) ∧
        translationLength h' = translationLength hg := by
  obtain ⟨a₀, ha₀⟩ := OnePoint.ne_infty_iff_exists.1 hfin.1
  obtain ⟨b₀, hb₀⟩ := OnePoint.ne_infty_iff_exists.1 hfin.2
  rcases lt_or_gt_of_ne (fun h ↦ attractingFixedPoint_ne_repellingFixedPoint hg
    (hb₀.symm.trans ((congrArg ((↑) : ℝ → OnePoint ℝ) h).symm.trans ha₀))) with hab | hba
  · obtain ⟨ha0, hb0, h1⟩ := oriented_of_mem_axis hg hab ha₀.symm hb₀.symm ht₀ hcross
    exact ⟨γ, hg, a₀, b₀, ha0, hb0, h1, ha₀.symm, hb₀.symm, rfl, rfl⟩
  · have heq : f * ((γ⁻¹ : Γ) : PSL(2, ℝ)) * f⁻¹ = (f * (γ : PSL(2, ℝ)) * f⁻¹)⁻¹ := by
      simp [mul_inv_rev, mul_assoc]
    have hinv : IsHyperbolic (f * ((γ⁻¹ : Γ) : PSL(2, ℝ)) * f⁻¹) := by
      rw [heq]; exact isHyperbolic_inv_iff.2 hg
    have ha' : repellingFixedPoint hinv = (b₀ : OnePoint ℝ) := by
      simpa only [heq, ← hb₀] using repellingFixedPoint_inv hg
    have hb' : attractingFixedPoint hinv = (a₀ : OnePoint ℝ) := by
      simpa only [heq, ← ha₀] using attractingFixedPoint_inv hg
    have hrange' : Set.range (geodesicLine (hyperbolicAxis hinv)) =
        Set.range (geodesicLine (hyperbolicAxis hg)) := by
      simpa only [heq] using range_geodesicLine_hyperbolicAxis_inv hg
    obtain ⟨hb0, ha0, h1⟩ := oriented_of_mem_axis hinv hba ha' hb' ht₀ (hrange'.symm ▸ hcross)
    exact ⟨γ⁻¹, hinv, b₀, a₀, hb0, ha0, h1, ha', hb', hrange',
      by simpa only [heq] using translationLength_inv hg⟩

private theorem dist_smul_I_le_of_conj {f γ : PSL(2, ℝ)} (hg : IsHyperbolic (f * γ * f⁻¹))
    {z : ℍ} (hz : z ∈ Set.range (geodesicLine (hyperbolicAxis hg))) {C L : ℝ}
    (hIz : dist UpperHalfPlane.I z ≤ C) (hlen : translationLength hg ≤ L) :
    dist (γ • UpperHalfPlane.I) UpperHalfPlane.I ≤
      2 * C + L + 2 * dist (f⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I := by
  have h1 := dist_triangle ((f * γ * f⁻¹) • UpperHalfPlane.I) ((f * γ * f⁻¹) • z)
    UpperHalfPlane.I
  have h2 := dist_triangle ((f * γ * f⁻¹) • z) z UpperHalfPlane.I
  rw [(isometry_smul ℍ (f * γ * f⁻¹)).dist_eq UpperHalfPlane.I z] at h1
  rw [dist_smul_eq_translationLength_of_mem_axis hg hz, dist_comm z UpperHalfPlane.I] at h2
  have hconj : dist (γ • (f⁻¹ • UpperHalfPlane.I)) (f⁻¹ • UpperHalfPlane.I) =
      dist ((f * γ * f⁻¹) • UpperHalfPlane.I) UpperHalfPlane.I := by
    rw [← (isometry_smul ℍ f).dist_eq (γ • (f⁻¹ • UpperHalfPlane.I)) (f⁻¹ • UpperHalfPlane.I)]
    simp only [← mul_smul, mul_assoc, mul_inv_cancel, one_smul]
  have h3 := dist_triangle (γ • UpperHalfPlane.I) (γ • (f⁻¹ • UpperHalfPlane.I)) UpperHalfPlane.I
  have h4 := dist_triangle (γ • (f⁻¹ • UpperHalfPlane.I)) (f⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I
  rw [(isometry_smul ℍ γ).dist_eq UpperHalfPlane.I (f⁻¹ • UpperHalfPlane.I),
    dist_comm UpperHalfPlane.I (f⁻¹ • UpperHalfPlane.I)] at h3
  rw [hconj] at h4; linarith

/-- **Proposition 10** (`arXiv:2604.02649`, ): if a geodesic ray
$u(\mathbb{R}^+) \subset T^1 S$ crosses infinitely many distinct closed geodesics whose lengths
converge to $0$, then there exist a sequence $(\gamma_n')_{n \ge 0}$ in $\Gamma$ and an isometry
$f \in \mathrm{PSL}(2, \mathbb{R})$ such that $(f \gamma_n' f^{-1})_{n \ge 0}$ is a nested
sequence and $f^{-1}(\tilde u_0)$ projects to $u$. -/
theorem exists_nestedSequence_of_crosses_closed_geodesics
    (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] (u : UnitTangentSurface Γ)
    (γ₀ : ℕ → Γ) (hγ₀ : ∀ n, IsHyperbolic (γ₀ n : PSL(2, ℝ)))
    (hdistinct : Function.Injective fun n ↦
      pointProj Γ '' Set.range (geodesicLine (hyperbolicAxis (hγ₀ n))))
    (hcross : ∀ n, ∃ t ≥ 0,
      surfBasepoint Γ (surfGeodesicFlow Γ t u) ∈
        pointProj Γ '' Set.range (geodesicLine (hyperbolicAxis (hγ₀ n))))
    (htend : Tendsto (fun n ↦ translationLength (hγ₀ n)) atTop (𝓝 0)) :
    ∃ (γ' : ℕ → Γ) (f : PSL(2, ℝ))
      (_ : IsNestedSequence (fun n ↦ f * (γ' n : PSL(2, ℝ)) * f⁻¹)),
        surfProj Γ (f⁻¹ * tildeU0) = u := by
  classical
  obtain ⟨u', rfl⟩ := Quotient.exists_rep u
  let f : PSL(2, ℝ) := u'⁻¹
  have hlift : surfProj Γ (f⁻¹ * tildeU0) = surfProj Γ u' := by simp [f, tildeU0_def]
  have hconj_ex (n : ℕ) : ∃ (h : Γ) (t : ℝ), 0 ≤ t ∧
      geodesicLine u' t ∈ (h : PSL(2, ℝ)) • Set.range (geodesicLine (hyperbolicAxis (hγ₀ n))) := by
    obtain ⟨t, ht, z, hz, hpt⟩ := hcross n
    change pointProj Γ z = surfBasepoint Γ (surfGeodesicFlow Γ t (surfProj Γ u')) at hpt
    rw [surfBasepoint_surfGeodesicFlow] at hpt
    obtain ⟨h, hh⟩ := (pointProj_eq_iff _ _ _).1 hpt.symm; exact ⟨h, t, ht, z, hz, hh⟩
  choose h t₀ ht₀_nonneg hcross_h using hconj_ex
  let γ₁ : ℕ → Γ := fun n ↦ h n * γ₀ n * (h n)⁻¹
  let δ₀ : ℕ → PSL(2, ℝ) := fun n ↦ f * (γ₁ n : PSL(2, ℝ)) * f⁻¹
  have hγ₁_eq (n : ℕ) : (γ₁ n : PSL(2, ℝ)) =
      (h n : PSL(2, ℝ)) * (γ₀ n : PSL(2, ℝ)) * (h n : PSL(2, ℝ))⁻¹ := by simp [γ₁]
  have hγ₁_hyp (n : ℕ) : IsHyperbolic (γ₁ n : PSL(2, ℝ)) := by
    rw [hγ₁_eq n]; exact isHyperbolic_conj (h n : PSL(2, ℝ)) (hγ₀ n)
  have hδ₀_hyp (n : ℕ) : IsHyperbolic (δ₀ n) := isHyperbolic_conj f (hγ₁_hyp n)
  have hδ₀_range (n : ℕ) : Set.range (geodesicLine (hyperbolicAxis (hδ₀_hyp n))) =
      f • ((h n : PSL(2, ℝ)) • Set.range (geodesicLine (hyperbolicAxis (hγ₀ n)))) := by
    rw [range_geodesicLine_hyperbolicAxis_conj f (hγ₁_hyp n),
      hyperbolicAxis_congr (hγ₁_hyp n) (isHyperbolic_conj (h n : PSL(2, ℝ)) (hγ₀ n)) (hγ₁_eq n),
      range_geodesicLine_hyperbolicAxis_conj (h n : PSL(2, ℝ)) (hγ₀ n)]
  have hδ₀_cross (n : ℕ) :
      geodesicLine tildeU0 (t₀ n) ∈ Set.range (geodesicLine (hyperbolicAxis (hδ₀_hyp n))) := by
    rw [hδ₀_range n, Set.mem_smul_set_iff_inv_smul_mem, show f⁻¹ = u' from inv_inv u',
      smul_geodesicLine, tildeU0_def, mul_one]; exact hcross_h n
  have hδ₀_len (n : ℕ) : translationLength (hδ₀_hyp n) = translationLength (hγ₀ n) := by
    rw [translationLength_conj f (hγ₁_hyp n), translationLength_congr (hγ₁_hyp n)
      (isHyperbolic_conj (h n : PSL(2, ℝ)) (hγ₀ n)) (hγ₁_eq n), translationLength_conj]
  have hδ₀_inj : Function.Injective fun n ↦
      Set.range (geodesicLine (hyperbolicAxis (hδ₀_hyp n))) := by
    intro m n heq
    have hsmul := MulAction.injective f ((hδ₀_range m).symm.trans (heq.trans (hδ₀_range n)))
    have himg (k : ℕ) :
        pointProj Γ '' ((h k : PSL(2, ℝ)) • Set.range (geodesicLine (hyperbolicAxis (hγ₀ k)))) =
          pointProj Γ '' Set.range (geodesicLine (hyperbolicAxis (hγ₀ k))) := Set.ext fun p ↦
      ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, (pointProj_smul Γ (h k) z).symm⟩,
        by rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, pointProj_smul Γ (h k) z⟩⟩
    exact hdistinct ((himg m).symm.trans ((congrArg (pointProj Γ '' ·) hsmul).trans (himg n)))
  let P0 := ∃ n₀, Set.range (geodesicLine (hyperbolicAxis (hδ₀_hyp n₀))) =
    Set.range (geodesicLine (1 : PSL(2, ℝ)))
  let N₀ : ℕ := if h : P0 then h.choose + 1 else 0
  have hfin_end (k : ℕ) : repellingFixedPoint (hδ₀_hyp (k + N₀)) ≠ ∞ ∧
      attractingFixedPoint (hδ₀_hyp (k + N₀)) ≠ ∞ := by
    by_contra hnot; rw [not_and_or, not_not, not_not] at hnot
    have hvis := eq_range_geodesicLine_one_of_endpoint_eq_infty (hδ₀_hyp (k + N₀))
      ⟨t₀ (k + N₀), ht₀_nonneg _, hδ₀_cross _⟩ hnot
    by_cases h : P0
    · have hN₀ : N₀ = h.choose + 1 := by simp only [N₀, h, ↓reduceDIte]
      exact (by omega : k + N₀ ≠ h.choose) (hδ₀_inj (hvis.trans h.choose_spec.symm))
    · exact h ⟨k + N₀, hvis⟩
  choose γ₂ hδ₂_hyp a b ha_neg hb_pos hprod_ge ha_eq hb_eq hδ₂_range hδ₂_len using
    fun k ↦ exists_oriented_hyperbolic_conj (hδ₀_hyp (k + N₀)) (hfin_end k)
      (ht₀_nonneg (k + N₀)) (hδ₀_cross (k + N₀))
  have hγ₂_inj : Function.Injective γ₂ := fun j k heq ↦ add_right_cancel <|
    @hδ₀_inj (j + N₀) (k + N₀) <| by
      dsimp only
      rw [← hδ₂_range j, ← hδ₂_range k, hyperbolicAxis_congr (hδ₂_hyp j) (hδ₂_hyp k) (by rw [heq])]
  have hlen_tend : Tendsto (fun k ↦ translationLength (hδ₂_hyp k)) atTop (𝓝 0) :=
    (htend.comp (tendsto_add_atTop_nat N₀)).congr fun k ↦ ((hδ₂_len k).trans (hδ₀_len _)).symm
  have hdiv : Tendsto b atTop atTop ∧ Tendsto a atTop atBot := by
    by_contra hnot
    have hfreq : ∃ M : ℝ, ∀ N : ℕ, ∃ k ≥ N, b k ≤ M ∨ -M ≤ a k := by
      by_cases hb : Tendsto b atTop atTop
      · have ha : ¬ Tendsto a atTop atBot := fun ha ↦ hnot ⟨hb, ha⟩
        rw [Filter.tendsto_atBot] at ha; push Not at ha; obtain ⟨L, hL⟩ := ha
        rw [frequently_atTop] at hL
        exact ⟨-L, fun N ↦ let ⟨k, hkN, hkL⟩ := hL N; ⟨k, hkN, Or.inr (by linarith)⟩⟩
      · rw [Filter.tendsto_atTop] at hb; push Not at hb; obtain ⟨U, hU⟩ := hb
        rw [frequently_atTop] at hU
        exact ⟨U, fun N ↦ let ⟨k, hkN, hkU⟩ := hU N; ⟨k, hkN, Or.inl hkU.le⟩⟩
    obtain ⟨M, hfreqM⟩ := hfreq
    let ψ : ℕ → ℕ := Nat.rec (hfreqM 0).choose fun _ prev ↦ (hfreqM (prev + 1)).choose
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (hfreqM (ψ n + 1)).choose_spec.1
    have hψ_bdd (m : ℕ) : b (ψ m) ≤ M ∨ -M ≤ a (ψ m) :=
      m.casesOn (hfreqM 0).choose_spec.2 fun n ↦ (hfreqM (ψ n + 1)).choose_spec.2
    obtain ⟨L, hL⟩ := hlen_tend.bddAbove_range
    refine (Set.infinite_range_of_injective (hγ₂_inj.comp hψ_mono.injective))
      ((finite_ball_of_discrete Γ (2 * Real.arcosh (M ^ 2 / 2 + 1) + L +
        2 * dist (f⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I)).subset fun _ ⟨m, hm⟩ ↦ hm ▸ ?_)
    obtain ⟨z, hz_mem, hz_dist⟩ := exists_axis_point_dist_I_le_of_side_bdd (hδ₂_hyp (ψ m))
      (ha_neg (ψ m)) (hb_pos (ψ m)) (hprod_ge (ψ m)) (ha_eq (ψ m)) (hb_eq (ψ m)) (hψ_bdd m)
    exact dist_smul_I_le_of_conj (hδ₂_hyp (ψ m)) hz_mem hz_dist (hL ⟨ψ m, rfl⟩)
  have hprod_atTop : Tendsto (fun k ↦ -a k * b k) atTop atTop :=
    (tendsto_neg_atBot_atTop.comp hdiv.2).atTop_mul_atTop₀ hdiv.1
  have hinit_ex : ∃ k : ℕ, 1 < -a k * b k :=
    ((Filter.tendsto_atTop.1 hprod_atTop) 2).exists.imp fun _ hk ↦ by linarith
  have hstep_ex (prev : ℕ) : ∃ k : ℕ, prev < k ∧ b prev < b k ∧ a k < a prev ∧
      translationLength (hδ₂_hyp k) < translationLength (hδ₂_hyp prev) ∧ 1 < -a k * b k := by
    have h1 := eventually_gt_atTop prev
    have h2 := Filter.tendsto_atTop.1 hdiv.1 (b prev + 1)
    have h3 := Filter.tendsto_atBot.1 hdiv.2 (a prev - 1)
    have h4 := (tendsto_order.1 hlen_tend).2 _ (translationLength_pos (hδ₂_hyp prev))
    have h5 := Filter.tendsto_atTop.1 hprod_atTop 2
    exact (h1.and (h2.and (h3.and (h4.and h5)))).exists.imp fun k ⟨h1, h2, h3, h4, h5⟩ ↦
      ⟨h1, by linarith, by linarith, h4, by linarith⟩
  let φ : ℕ → ℕ := Nat.rec hinit_ex.choose fun _ prev ↦ (hstep_ex prev).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ (hstep_ex (φ n)).choose_spec.1
  have hφ_prod (n : ℕ) : 1 < -a (φ n) * b (φ n) :=
    n.casesOn hinit_ex.choose_spec fun m ↦ (hstep_ex (φ m)).choose_spec.2.2.2.2
  let γ' : ℕ → Γ := fun n ↦ γ₂ (φ n)
  let τ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * Real.log (-a (φ n) * b (φ n))
  refine ⟨γ', f, ⟨fun n ↦ hδ₂_hyp (φ n), discreteTopology_conj_closure Γ f γ',
    b ∘ φ, fun n ↦ hb_pos (φ n), fun n ↦ hb_eq (φ n),
    strictMono_nat_of_lt_succ fun n ↦ (hstep_ex (φ n)).choose_spec.2.1,
    a ∘ φ, fun n ↦ ha_neg (φ n), fun n ↦ ha_eq (φ n),
    strictAnti_nat_of_succ_lt fun n ↦ (hstep_ex (φ n)).choose_spec.2.2.1,
    τ, fun n ↦ mul_pos (by norm_num) (Real.log_pos (hφ_prod n)), fun n ↦ ?_,
    strictAnti_nat_of_succ_lt fun n ↦ (hstep_ex (φ n)).choose_spec.2.2.2.1,
    hlen_tend.comp hφ_mono.tendsto_atTop⟩, hlift⟩
  refine (mem_range_axis_iff_im_sq_eq (hδ₂_hyp (φ n)) ((ha_neg (φ n)).trans (hb_pos (φ n)))
    (ha_eq (φ n)) (hb_eq (φ n)) (geodesicLine tildeU0 (τ n))).mpr ?_
  simp only [tildeU0_def, geodesicLine_one_apply, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im]
  rw [sq, ← Real.exp_add, show τ n + τ n = Real.log (-a (φ n) * b (φ n)) by dsimp [τ]; ring,
    Real.exp_log (by linarith [hφ_prod n])]; ring

/-! ### 3. Products, Sequence Vectors, and Lemma 11 -/

/-- Partial product $\beta_n = \alpha_0 \alpha_1 \cdots \alpha_n$. -/
def betaProd (α : ℕ → PSL(2, ℝ)) : ℕ → PSL(2, ℝ)
  | 0 => α 0
  | n + 1 => betaProd α n * α (n + 1)
@[simp] theorem betaProd_zero (α : ℕ → PSL(2, ℝ)) : betaProd α 0 = α 0 := by rfl
@[simp] theorem betaProd_succ (α : ℕ → PSL(2, ℝ)) (n : ℕ) :
    betaProd α (n + 1) = betaProd α n * α (n + 1) := by rfl
theorem betaProd_mem_of_mem {α : ℕ → PSL(2, ℝ)} {Γ : Subgroup PSL(2, ℝ)}
    (hα : ∀ n, α n ∈ Γ) (n : ℕ) : betaProd α n ∈ Γ :=
  Nat.rec (hα 0) (fun _ ih ↦ Γ.mul_mem ih (hα _)) n

/-- Contiguous tail product $\alpha_k \alpha_{k+1} \cdots \alpha_m$. -/
def tailProd (α : ℕ → PSL(2, ℝ)) (k m : ℕ) : PSL(2, ℝ) :=
  ((List.range (m + 1 - k)).map fun i ↦ α (k + i)).prod
theorem tailProd_def (α : ℕ → PSL(2, ℝ)) (k m : ℕ) :
    tailProd α k m = ((List.range (m + 1 - k)).map fun i ↦ α (k + i)).prod := by rfl
@[simp] theorem tailProd_self (α : ℕ → PSL(2, ℝ)) (k : ℕ) : tailProd α k k = α k := by
  simp [tailProd_def]
theorem tailProd_succ (α : ℕ → PSL(2, ℝ)) {k m : ℕ} (hkm : k ≤ m + 1) :
    tailProd α k (m + 1) = tailProd α k m * α (m + 1) := by
  rw [tailProd_def, tailProd_def, show m + 1 + 1 - k = (m + 1 - k) + 1 by omega,
    List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
  congr 2; omega
theorem tailProd_zero_eq_betaProd (α : ℕ → PSL(2, ℝ)) (n : ℕ) :
    tailProd α 0 n = betaProd α n :=
  Nat.rec (by rw [tailProd_self, betaProd_zero])
    (fun _ ih ↦ by rw [tailProd_succ α (Nat.zero_le _), ih, betaProd_succ]) n
theorem betaProd_mul_tailProd (α : ℕ → PSL(2, ℝ)) {k m : ℕ} (hkm : k ≤ m) :
    betaProd α k * tailProd α (k + 1) m = betaProd α m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm; clear hkm
  induction d with
  | zero => simp [tailProd_def]
  | succ d ih => rw [← add_assoc, tailProd_succ α (by omega), ← mul_assoc, ih, betaProd_succ]
theorem tailProd_eq_mul_succ (α : ℕ → PSL(2, ℝ)) {k m : ℕ} (hkm : k ≤ m) :
    tailProd α k m = α k * tailProd α (k + 1) m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm; clear hkm
  induction d with
  | zero => simp [tailProd_def]
  | succ d ih =>
    rw [← add_assoc, tailProd_succ α (by omega), tailProd_succ α (by omega), ih, mul_assoc]

/-- The approximating sequence of unit tangent vectors $\tilde v_n \in T^1\mathbb{H}^2$. -/
def seqVector (α : ℕ → PSL(2, ℝ)) (n : ℕ) : PSL(2, ℝ) :=
  unitTangentOf UpperHalfPlane.I (betaProd α n • (∞ : OnePoint ℝ))
theorem seqVector_def (α : ℕ → PSL(2, ℝ)) (n : ℕ) :
    seqVector α n = unitTangentOf UpperHalfPlane.I (betaProd α n • (∞ : OnePoint ℝ)) := by rfl
@[simp] theorem basepoint_seqVector (α : ℕ → PSL(2, ℝ)) (n : ℕ) :
    basepoint (seqVector α n) = UpperHalfPlane.I :=
  basepoint_unitTangentOf UpperHalfPlane.I (betaProd α n • (∞ : OnePoint ℝ))
@[simp] theorem forwardEndpoint_seqVector (α : ℕ → PSL(2, ℝ)) (n : ℕ) :
    forwardEndpoint (seqVector α n) = betaProd α n • (∞ : OnePoint ℝ) :=
  forwardEndpoint_unitTangentOf UpperHalfPlane.I (betaProd α n • (∞ : OnePoint ℝ))

private def rotMatrix (x : ℝ) : SL(2, ℝ) :=
  let s := Real.sqrt (1 + x ^ 2)
  ⟨Matrix.of ![![x / s, -(1 / s)], ![1 / s, x / s]], by
    have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs2 : s ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
    simp only [Matrix.det_fin_two_of]; field_simp [hs0]; linarith⟩

/-- Explicit continuous section `ℝ → PSL(2, ℝ)` sending `x` to `unitTangentOf I x`. -/
def rotToReal (x : ℝ) : PSL(2, ℝ) := ((rotMatrix x : SL(2, ℝ)) : PSL(2, ℝ))

theorem unitTangentOf_I_coe (x : ℝ) :
    unitTangentOf UpperHalfPlane.I (x : OnePoint ℝ) = rotToReal x := by
  refine (eq_unitTangentOf ?_ ?_).symm
  · rw [basepoint_eq_smul_I]; dsimp [rotToReal]
    rw [UpperHalfPlane.pslMk_smul, Matrix.SpecialLinearGroup.smul_I_eq_I_iff]; simp [rotMatrix]
  · rw [forwardEndpoint_def]; dsimp [rotToReal]; rw [mk_smul_infty_eq_coe_iff]
    refine ⟨div_ne_zero one_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne', ?_⟩
    simp only [rotMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring

theorem continuous_rotToReal : Continuous rotToReal := by
  have hs0 : ∀ x : ℝ, Real.sqrt (1 + x ^ 2) ≠ 0 :=
    fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsc : Continuous fun x : ℝ ↦ Real.sqrt (1 + x ^ 2) := by fun_prop
  have hmat : Continuous fun x : ℝ ↦ (rotMatrix x : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [rotMatrix, Matrix.of_apply] <;>
      first | exact continuous_id.div hsc hs0 | exact (continuous_const.div hsc hs0).neg |
        exact continuous_const.div hsc hs0
  exact continuous_quot_mk.comp (Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.2 hmat)

private def mobiusStep (a b ℓ x : ℝ) : ℝ :=
  (a * (b - x) + b * Real.exp ℓ * (x - a)) / ((b - x) + Real.exp ℓ * (x - a))

private theorem alpha_smul_mobiusStep {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) (k : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    α k • (x : OnePoint ℝ) = (mobiusStep (hα.repellingReal k) (hα.attractingReal k)
      (translationLength (hα.hyperbolic k)) x : OnePoint ℝ) :=
  (hyperbolic_smul_coe_of_nonneg (hα.hyperbolic k) (hα.repellingReal_neg k)
    (hα.attractingReal_pos k) (hα.repellingFixedPoint_eq k)
    (hα.attractingFixedPoint_eq k) hx).2

private def tailReal {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) (k : ℕ) : ℕ → ℝ
  | 0 => (hα.attractingReal k * Real.exp (translationLength (hα.hyperbolic k)) -
      hα.repellingReal k) / (Real.exp (translationLength (hα.hyperbolic k)) - 1)
  | d + 1 => mobiusStep (hα.repellingReal k) (hα.attractingReal k)
      (translationLength (hα.hyperbolic k)) (tailReal hα (k + 1) d)

private theorem tailReal_spec {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) (k d : ℕ) :
    hα.attractingReal k < tailReal hα k d ∧
      tailProd α k (k + d) • (∞ : OnePoint ℝ) = (tailReal hα k d : OnePoint ℝ) := by
  induction d generalizing k with
  | zero => obtain ⟨hgt, heq⟩ := hyperbolic_smul_infty_eq (hα.hyperbolic k)
              ((hα.repellingReal_neg k).trans (hα.attractingReal_pos k))
              (hα.repellingFixedPoint_eq k) (hα.attractingFixedPoint_eq k)
            exact ⟨hgt, by simpa [tailReal, tailProd_self] using heq⟩
  | succ d ih =>
    obtain ⟨hgt, heq⟩ := ih (k + 1)
    have hnn : 0 ≤ tailReal hα (k + 1) d := ((hα.attractingReal_pos (k + 1)).trans hgt).le
    refine ⟨hyperbolic_smul_gt_attractingReal (hα.hyperbolic k) (hα.repellingReal_neg k)
      (hα.attractingReal_pos k) ((hα.attractingReal_strictMono (Nat.lt_succ_self k)).trans hgt), ?_⟩
    rw [show k + (d + 1) = (k + 1) + d by omega, tailProd_eq_mul_succ α (by omega),
      mul_smul, heq, alpha_smul_mobiusStep hα k hnn]; rfl

private theorem tailReal_strictAnti_step {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) (k d : ℕ) :
    tailReal hα k (d + 1) < tailReal hα k d := by
  induction d generalizing k with
  | zero => exact (hyperbolic_smul_strictMono_nonneg (hα.hyperbolic k) (hα.repellingReal_neg k)
              (hα.attractingReal_pos k)).2 _
              ((hα.attractingReal_pos (k + 1)).trans (tailReal_spec hα (k + 1) 0).1).le
  | succ d ih =>
    exact (hyperbolic_smul_strictMono_nonneg (hα.hyperbolic k) (hα.repellingReal_neg k)
      (hα.attractingReal_pos k)).1
      ((hα.attractingReal_pos (k + 1)).trans (tailReal_spec hα (k + 1) (d + 1)).1).le
      ((hα.attractingReal_pos (k + 1)).trans (tailReal_spec hα (k + 1) d).1).le (ih (k + 1))

/-- Strict monotonicity of the tail endpoints:
$\alpha_k^+ < \alpha_k \cdots \alpha_{m+1}(\infty) < \alpha_k \cdots \alpha_m(\infty)$. -/
theorem tailProd_smul_infty_lt {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α)
    {k m : ℕ} (hkm : k ≤ m) :
    ∃ y₁ y₀ : ℝ, hα.attractingReal k < y₁ ∧ y₁ < y₀ ∧
      tailProd α k (m + 1) • (∞ : OnePoint ℝ) = (y₁ : OnePoint ℝ) ∧
      tailProd α k m • (∞ : OnePoint ℝ) = (y₀ : OnePoint ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  exact ⟨tailReal hα k (d + 1), tailReal hα k d, (tailReal_spec hα k (d + 1)).1,
    tailReal_strictAnti_step hα k d,
    by rw [show k + d + 1 = k + (d + 1) by omega]; exact (tailReal_spec hα k (d + 1)).2,
    (tailReal_spec hα k d).2⟩

theorem tailProd_smul_infty_real {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α)
    {k m : ℕ} (hkm : k ≤ m) :
    ∃ y : ℝ, hα.attractingReal k < y ∧ tailProd α k m • (∞ : OnePoint ℝ) = (y : OnePoint ℝ) :=
  let ⟨_, y₀, hlt, hlt', _, hy₀⟩ := tailProd_smul_infty_lt hα hkm; ⟨y₀, hlt.trans hlt', hy₀⟩

private theorem tailReal_strictAnti {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) (k : ℕ) :
    StrictAnti (tailReal hα k) := strictAnti_nat_of_succ_lt (tailReal_strictAnti_step hα k)

/-- Real coordinate of $\beta_n(\infty) \in \mathbb{R} \subset \partial\mathbb{H}^2$. -/
def betaReal {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) (n : ℕ) : ℝ := tailReal hα 0 n
theorem betaProd_smul_infty_eq {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) (n : ℕ) :
    betaProd α n • (∞ : OnePoint ℝ) = (betaReal hα n : OnePoint ℝ) := by
  simpa only [betaReal, ← tailProd_zero_eq_betaProd, zero_add] using (tailReal_spec hα 0 n).2
theorem attractingReal_zero_lt_betaReal {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) (n : ℕ) :
    hα.attractingReal 0 < betaReal hα n := (tailReal_spec hα 0 n).1
theorem betaProd_smul_infty_strictAnti {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) :
    StrictAnti (betaReal hα) := tailReal_strictAnti hα 0

/-- The limit ideal endpoint $\tilde v_\alpha(+\infty) = \lim_{n \to \infty} \beta_n(\infty)$. -/
def vAlphaReal {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) : ℝ := ⨅ n : ℕ, betaReal hα n
theorem vAlphaReal_def {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) :
    vAlphaReal hα = ⨅ n : ℕ, betaReal hα n := by rfl

private def tailLimit {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) (k : ℕ) : ℝ :=
  ⨅ d : ℕ, tailReal hα k d

private theorem tendsto_tailReal {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) (k : ℕ) :
    Tendsto (tailReal hα k) atTop (𝓝 (tailLimit hα k)) :=
  tendsto_atTop_ciInf (tailReal_strictAnti hα k).antitone
    ⟨hα.attractingReal k, by rintro _ ⟨d, rfl⟩; exact (tailReal_spec hα k d).1.le⟩

private theorem alpha_smul_tailLimit {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) (k : ℕ) :
    α k • (tailLimit hα (k + 1) : OnePoint ℝ) = (tailLimit hα k : OnePoint ℝ) ∧
      hα.attractingReal k < tailLimit hα k := by
  have hk1_le : hα.attractingReal (k + 1) ≤ tailLimit hα (k + 1) := ge_of_tendsto
    (tendsto_tailReal hα (k + 1)) (Eventually.of_forall fun d ↦ (tailReal_spec hα (k + 1) d).1.le)
  have hk1_gt := (hα.attractingReal_strictMono (Nat.lt_succ_self k)).trans_le hk1_le
  have hk1_nn : 0 ≤ tailLimit hα (k + 1) := ((hα.attractingReal_pos k).trans hk1_gt).le
  have hexp : 1 < Real.exp (translationLength (hα.hyperbolic k)) :=
    Real.one_lt_exp_iff.mpr (translationLength_pos (hα.hyperbolic k))
  have hcont : ContinuousAt (mobiusStep (hα.repellingReal k) (hα.attractingReal k)
      (translationLength (hα.hyperbolic k))) (tailLimit hα (k + 1)) :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by
      nlinarith [mul_nonneg (sub_pos.mpr hexp).le hk1_nn, hα.attractingReal_pos k,
        hα.repellingReal_neg k, Real.exp_pos (translationLength (hα.hyperbolic k))])
  have heq_step : tailLimit hα k = mobiusStep (hα.repellingReal k) (hα.attractingReal k)
      (translationLength (hα.hyperbolic k)) (tailLimit hα (k + 1)) :=
    tendsto_nhds_unique ((tendsto_tailReal hα k).comp (tendsto_add_atTop_nat 1))
      (hcont.tendsto.comp (tendsto_tailReal hα (k + 1)))
  refine ⟨by rw [alpha_smul_mobiusStep hα k hk1_nn]
             exact congrArg ((↑) : ℝ → OnePoint ℝ) heq_step.symm, ?_⟩
  rw [heq_step]
  exact hyperbolic_smul_gt_attractingReal (hα.hyperbolic k) (hα.repellingReal_neg k)
    (hα.attractingReal_pos k) hk1_gt

theorem tendsto_betaReal {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) :
    Tendsto (betaReal hα) atTop (𝓝 (vAlphaReal hα)) := tendsto_tailReal hα 0

theorem tendsto_betaProd_smul_infty {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) :
    Tendsto (fun n ↦ betaProd α n • (∞ : OnePoint ℝ)) atTop (𝓝 (vAlphaReal hα : OnePoint ℝ)) :=
  (OnePoint.continuous_coe.continuousAt.tendsto.comp (tendsto_betaReal hα)).congr
    fun n ↦ (betaProd_smul_infty_eq hα n).symm

/-- The limit unit tangent vector $\tilde v_\alpha \in T^1\mathbb{H}^2$ based at $i$ pointing
toward $\tilde v_\alpha(+\infty)$. -/
def vAlpha {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) : PSL(2, ℝ) :=
  unitTangentOf UpperHalfPlane.I (vAlphaReal hα : OnePoint ℝ)
theorem vAlpha_def {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) :
    vAlpha hα = unitTangentOf UpperHalfPlane.I (vAlphaReal hα : OnePoint ℝ) := by rfl
@[simp] theorem basepoint_vAlpha {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) :
    basepoint (vAlpha hα) = UpperHalfPlane.I :=
  basepoint_unitTangentOf UpperHalfPlane.I (vAlphaReal hα : OnePoint ℝ)
@[simp] theorem forwardEndpoint_vAlpha {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) :
    forwardEndpoint (vAlpha hα) = (vAlphaReal hα : OnePoint ℝ) :=
  forwardEndpoint_unitTangentOf UpperHalfPlane.I (vAlphaReal hα : OnePoint ℝ)

/-- **Lemma 11** (`arXiv:2604.02649`, ): the approximating sequence
$(\tilde v_n)_{n \ge 0}$ converges to $\tilde v_\alpha$ in $T^1\mathbb{H}^2 \simeq
\mathrm{PSL}(2, \mathbb{R})$. -/
theorem tendsto_seqVector {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) :
    Tendsto (seqVector α) atTop (𝓝 (vAlpha hα)) := by
  have h1 := continuous_rotToReal.continuousAt.tendsto.comp (tendsto_betaReal hα)
  rw [← unitTangentOf_I_coe (vAlphaReal hα), ← vAlpha_def hα] at h1
  refine h1.congr fun n ↦ ?_; dsimp only [Function.comp_def]
  rw [← unitTangentOf_I_coe (betaReal hα n), ← betaProd_smul_infty_eq hα n, ← seqVector_def]

/-- Strict separation of $\tilde v_\alpha(+\infty)$ and its pullbacks $(\beta_n)^{-1}(\tilde
v_\alpha(+\infty))$ past the attracting fixed points $\alpha_0^+$ and $\alpha_{n+1}^+$. -/
theorem inv_betaProd_smul_vAlphaReal_gt_attractingReal {α : ℕ → PSL(2, ℝ)}
    (hα : IsNestedSequence α) :
    hα.attractingReal 0 < vAlphaReal hα ∧
      ∀ n : ℕ, ∃ y : ℝ, hα.attractingReal (n + 1) < y ∧
        (betaProd α n)⁻¹ • (vAlphaReal hα : OnePoint ℝ) = (y : OnePoint ℝ) := by
  refine ⟨(alpha_smul_tailLimit hα 0).2, fun n ↦ ?_⟩
  have hstep : ∀ m : ℕ, betaProd α m • (tailLimit hα (m + 1) : OnePoint ℝ) =
      (tailLimit hα 0 : OnePoint ℝ) :=
    Nat.rec (by rw [betaProd_zero]; exact (alpha_smul_tailLimit hα 0).1)
      fun m ih ↦ by rw [betaProd_succ, mul_smul, (alpha_smul_tailLimit hα (m + 1)).1, ih]
  exact ⟨tailLimit hα (n + 1), (alpha_smul_tailLimit hα (n + 1)).2,
    by rw [inv_smul_eq_iff]; exact (hstep n).symm⟩

/-! ### 4. Winding Recursion, Winding Time (Prop 12), and Remark -/

private theorem inv_smul_rightHalfPlane_axis {g : PSL(2, ℝ)} (hg : IsHyperbolic g) :
    g⁻¹ • rightHalfPlane (hyperbolicAxis hg) = rightHalfPlane (hyperbolicAxis hg) := by
  rw [inv_smul_eq_iff]; conv_rhs => arg 1; rw [eq_conj_dilation_translationLength hg]
  rw [smul_rightHalfPlane, mul_assoc, mul_assoc, inv_mul_cancel, mul_one,
    rightHalfPlane_mul_dilation]

/-- Inductively, $\beta_n^{-1}(i)$ stays in the right half-plane bounded by the axis of
$\alpha_{n+1}$. -/
theorem inv_betaProd_smul_I_mem_rightHalfPlane {α : ℕ → PSL(2, ℝ)}
    (hα : IsNestedSequence α) (n : ℕ) :
    (betaProd α n)⁻¹ • UpperHalfPlane.I ∈
      rightHalfPlane (hyperbolicAxis (hα.hyperbolic (n + 1))) := by
  have hI_mem : UpperHalfPlane.I ∈ rightHalfPlane (hyperbolicAxis (hα.hyperbolic 0)) := by
    have hab := (hα.repellingReal_neg 0).trans (hα.attractingReal_pos 0)
    refine (mem_rightHalfPlane_axis_iff_im_sq_lt (hα.hyperbolic 0) hab
      (hα.repellingFixedPoint_eq 0) (hα.attractingFixedPoint_eq 0) UpperHalfPlane.I).mpr ?_
    have him := (mem_range_axis_iff_im_sq_eq (hα.hyperbolic 0) hab (hα.repellingFixedPoint_eq 0)
      (hα.attractingFixedPoint_eq 0) (geodesicLine tildeU0 (hα.crossingTime 0))).mp
      (hα.crossingTime_mem_axis 0)
    rw [tildeU0_def, geodesicLine_one_apply, UpperHalfPlane.mk_re, UpperHalfPlane.mk_im] at him
    have h1 := Real.one_lt_exp_iff.mpr (hα.crossingTime_pos 0)
    simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, one_pow]; nlinarith
  have hnest (k : ℕ) {z : ℍ} (hz : z ∈ rightHalfPlane (hyperbolicAxis (hα.hyperbolic k))) :
      z ∈ rightHalfPlane (hyperbolicAxis (hα.hyperbolic (k + 1))) := by
    have hab_k := (hα.repellingReal_neg k).trans (hα.attractingReal_pos k)
    have hlt := (mem_rightHalfPlane_axis_iff_im_sq_lt (hα.hyperbolic k) hab_k
      (hα.repellingFixedPoint_eq k) (hα.attractingFixedPoint_eq k) z).mp hz
    refine (mem_rightHalfPlane_axis_iff_im_sq_lt (hα.hyperbolic (k + 1))
      ((hα.repellingReal_neg (k + 1)).trans (hα.attractingReal_pos (k + 1)))
      (hα.repellingFixedPoint_eq (k + 1)) (hα.attractingFixedPoint_eq (k + 1)) z).mpr ?_
    have ha_lt := hα.repellingReal_strictAnti (Nat.lt_succ_self k)
    have hb_lt := hα.attractingReal_strictMono (Nat.lt_succ_self k)
    rcases mul_pos_iff.mp (lt_of_le_of_lt (sq_nonneg z.im) hlt) with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · exact hlt.trans (by nlinarith)
    · exfalso; linarith
  have hmain : ∀ m : ℕ, (betaProd α m)⁻¹ • UpperHalfPlane.I ∈
      rightHalfPlane (hyperbolicAxis (hα.hyperbolic m)) :=
    Nat.rec (by rw [betaProd_zero, ← inv_smul_rightHalfPlane_axis (hα.hyperbolic 0)]
                exact Set.smul_mem_smul_set hI_mem)
      fun m ih ↦ by
        rw [betaProd_succ, mul_inv_rev, mul_smul,
          ← inv_smul_rightHalfPlane_axis (hα.hyperbolic (m + 1))]
        exact Set.smul_mem_smul_set (hnest m ih)
  exact hnest n (hmain n)

/-- The geodesic ray $\tilde v_n(\mathbb{R}^+)$ crosses the conjugated axis
$\beta_n(\alpha_{n+1}^-, \alpha_{n+1}^+)$. -/
theorem exists_crossing_seqVector {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) (n : ℕ) :
    ∃ t > 0, geodesicLine (seqVector α n) t ∈
      Set.range (geodesicLine (hyperbolicAxis
        (isHyperbolic_conj (betaProd α n) (hα.hyperbolic (n + 1))))) := by
  let u := (betaProd α n)⁻¹ * seqVector α n
  let z₀ := (betaProd α n)⁻¹ • UpperHalfPlane.I
  have hu_infty : u • (∞ : OnePoint ℝ) = ∞ := by
    dsimp [u]; rw [mul_smul, ← forwardEndpoint_def, forwardEndpoint_seqVector, inv_smul_smul]
  obtain ⟨c, s, hcs⟩ := exists_eq_upperRightHom_mul_dilation hu_infty
  have hz₀_eq : z₀ = UpperHalfPlane.mk ⟨c, Real.exp s⟩ (Real.exp_pos s) := by
    have h0 : u • UpperHalfPlane.I = z₀ := by
      dsimp [u, z₀]; rw [mul_smul, ← basepoint_eq_smul_I, basepoint_seqVector]
    rw [← h0, hcs, mul_smul, upperRightHom_smul, UpperHalfPlane.pslMk_smul,
      ← geodesicLine_one_eq_dilation_smul_I, geodesicLine_one_apply]
    apply UpperHalfPlane.ext_re_im <;> simp
  have hgeod (t : ℝ) : geodesicLine u t =
      UpperHalfPlane.mk ⟨z₀.re, z₀.im * Real.exp t⟩ (mul_pos z₀.im_pos (Real.exp_pos t)) := by
    rw [hcs, geodesicLine_mul_dilation, ← mul_one (upperRightHom c), ← smul_geodesicLine,
      upperRightHom_smul, geodesicLine_one_apply]
    apply UpperHalfPlane.ext_re_im <;> simp [hz₀_eq, Real.exp_add]
  have hab := (hα.repellingReal_neg (n + 1)).trans (hα.attractingReal_pos (n + 1))
  have hlt := (mem_rightHalfPlane_axis_iff_im_sq_lt (hα.hyperbolic (n + 1)) hab
    (hα.repellingFixedPoint_eq (n + 1)) (hα.attractingFixedPoint_eq (n + 1)) z₀).mp
    (inv_betaProd_smul_I_mem_rightHalfPlane hα n)
  have hz₀_sq : 0 < z₀.im ^ 2 := sq_pos_of_pos z₀.im_pos
  let q := (z₀.re - hα.repellingReal (n + 1)) * (hα.attractingReal (n + 1) - z₀.re) / z₀.im ^ 2
  let t : ℝ := (1 / 2 : ℝ) * Real.log q
  refine ⟨t, mul_pos (by norm_num) (Real.log_pos ((one_lt_div hz₀_sq).mpr hlt)), ?_⟩
  rw [range_geodesicLine_hyperbolicAxis_conj, Set.mem_smul_set_iff_inv_smul_mem,
    smul_geodesicLine, show (betaProd α n)⁻¹ * seqVector α n = u from rfl]
  refine (mem_range_axis_iff_im_sq_eq (hα.hyperbolic (n + 1)) hab
    (hα.repellingFixedPoint_eq (n + 1)) (hα.attractingFixedPoint_eq (n + 1))
    (geodesicLine u t)).mpr ?_
  have hre : (geodesicLine u t).re = z₀.re := by rw [hgeod t]; rfl
  have him : (geodesicLine u t).im = z₀.im * Real.exp t := by rw [hgeod t]; rfl
  have hexp : Real.exp t ^ 2 = q := by rw [sq, ← Real.exp_add, show t + t = Real.log q by
    dsimp [t]; ring, Real.exp_log (div_pos (hz₀_sq.trans hlt) hz₀_sq)]
  rw [hre, him, mul_pow, hexp, mul_div_cancel₀ _ hz₀_sq.ne']

theorem seqVector_zero_eq_wind (α : ℕ → PSL(2, ℝ)) : seqVector α 0 = wind (α 0) tildeU0 := by
  rw [wind_def]; exact eq_unitTangentOf (by rw [basepoint_seqVector, basepoint_tildeU0])
    (by rw [forwardEndpoint_seqVector, betaProd_zero, forwardEndpoint_tildeU0])

theorem seqVector_succ_eq_wind (α : ℕ → PSL(2, ℝ)) (n : ℕ) :
    seqVector α (n + 1) =
      wind (betaProd α n * α (n + 1) * (betaProd α n)⁻¹) (seqVector α n) := by
  rw [wind_def]; refine eq_unitTangentOf (by rw [basepoint_seqVector, basepoint_seqVector]) ?_
  rw [forwardEndpoint_seqVector, betaProd_succ, forwardEndpoint_seqVector, ← mul_smul]
  congr 1; group

/-- Cumulative winding time $r_n = B_\infty(\beta_n^{-1} i, i)$. -/
def windingTimeSeq (α : ℕ → PSL(2, ℝ)) (n : ℕ) : ℝ :=
  busemann (∞ : OnePoint ℝ) ((betaProd α n)⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I
theorem windingTimeSeq_def (α : ℕ → PSL(2, ℝ)) (n : ℕ) :
    windingTimeSeq α n =
      busemann (∞ : OnePoint ℝ) ((betaProd α n)⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I := by rfl
theorem windingTimeSeq_zero (α : ℕ → PSL(2, ℝ)) :
    windingTimeSeq α 0 = windingTime (α 0) tildeU0 := by
  rw [windingTimeSeq_def, windingTime_def, betaProd_zero, forwardEndpoint_tildeU0,
    basepoint_tildeU0]
theorem windingTimeSeq_succ_sub (α : ℕ → PSL(2, ℝ)) (n : ℕ) :
    windingTimeSeq α (n + 1) - windingTimeSeq α n =
      windingTime (betaProd α n * α (n + 1) * (betaProd α n)⁻¹) (seqVector α n) := by
  rw [windingTimeSeq_def, windingTimeSeq_def,
    busemann_add (∞ : OnePoint ℝ) ((betaProd α (n + 1))⁻¹ • UpperHalfPlane.I)
      ((betaProd α n)⁻¹ • UpperHalfPlane.I) UpperHalfPlane.I, add_sub_cancel_right]
  conv_lhs => rw [← busemann_smul (betaProd α n)]
  rw [windingTime_def, forwardEndpoint_seqVector, basepoint_seqVector, smul_inv_smul,
    betaProd_succ, ← mul_smul]; congr 2; group
theorem abs_windingTimeSeq_zero_le {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) :
    |windingTimeSeq α 0| ≤ translationLength (hα.hyperbolic 0) := by
  rw [windingTimeSeq_zero]; exact abs_windingTime_le_translationLength (hα.hyperbolic 0)
    ⟨hα.crossingTime 0, (hα.crossingTime_pos 0).le, hα.crossingTime_mem_axis 0⟩
theorem abs_windingTimeSeq_succ_sub_le {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) (n : ℕ) :
    |windingTimeSeq α (n + 1) - windingTimeSeq α n| ≤
      translationLength (hα.hyperbolic (n + 1)) := by
  rw [windingTimeSeq_succ_sub]; obtain ⟨t, ht, hmem⟩ := exists_crossing_seqVector hα n
  have hle := abs_windingTime_le_translationLength
    (isHyperbolic_conj (betaProd α n) (hα.hyperbolic (n + 1))) ⟨t, ht.le, hmem⟩
  rwa [translationLength_conj] at hle

/-- Convergence of $(r_n)_{n \ge 0}$ under $\ell(\alpha_n) \le 2^{-n}$. -/
theorem cauchySeq_windingTimeSeq_of_le {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α)
    (hbound : ∀ n, translationLength (hα.hyperbolic n) ≤ 1 / 2 ^ n) :
    ∃ r : ℝ, Tendsto (windingTimeSeq α) atTop (𝓝 r) :=
  cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric_two (C := 1) fun n ↦ by
    rw [Real.dist_eq, abs_sub_comm]
    exact (abs_windingTimeSeq_succ_sub_le hα n).trans
      ((hbound (n + 1)).trans_eq (by rw [pow_succ]; ring))

/-- **Proposition 12** (`arXiv:2604.02649`, ): if $\ell(\alpha_n) < 2^{-n}$ for
all $n \ge 0$, then $(r_n)_{n \ge 0}$ converges to a real number $r_\alpha$. -/
theorem cauchySeq_windingTimeSeq {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α)
    (hbound : ∀ n, translationLength (hα.hyperbolic n) < 1 / 2 ^ n) :
    ∃ r : ℝ, Tendsto (windingTimeSeq α) atTop (𝓝 r) :=
  cauchySeq_windingTimeSeq_of_le hα fun n ↦ (hbound n).le

/-- The limiting winding time $r_\alpha := \lim_{n \to \infty} r_n \in \mathbb{R}$. -/
def rAlpha (α : ℕ → PSL(2, ℝ)) : ℝ := limUnder atTop (windingTimeSeq α)
theorem rAlpha_def (α : ℕ → PSL(2, ℝ)) :
    rAlpha α = limUnder atTop (windingTimeSeq α) := by rfl
theorem tendsto_windingTimeSeq_of_le {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α)
    (hbound : ∀ n, translationLength (hα.hyperbolic n) ≤ 1 / 2 ^ n) :
    Tendsto (windingTimeSeq α) atTop (𝓝 (rAlpha α)) :=
  let ⟨_, hr⟩ := cauchySeq_windingTimeSeq_of_le hα hbound; by rwa [rAlpha_def, hr.limUnder_eq]

/-- The limiting strong-stable candidate $\tilde w_\alpha := g_{r_\alpha}(\tilde v_\alpha)$. -/
def wAlpha {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) : PSL(2, ℝ) :=
  geodesicFlow (rAlpha α) (vAlpha hα)
theorem wAlpha_def {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) :
    wAlpha hα = geodesicFlow (rAlpha α) (vAlpha hα) := by rfl
@[simp] theorem forwardEndpoint_wAlpha {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) :
    forwardEndpoint (wAlpha hα) = (vAlphaReal hα : OnePoint ℝ) := by
  rw [wAlpha_def, forwardEndpoint_geodesicFlow, forwardEndpoint_vAlpha]

/-- Convergence $g_{r_n}(\tilde v_n) \to \tilde w_\alpha$ in $T^1\mathbb{H}^2$. -/
theorem tendsto_geodesicFlow_seqVector {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α)
    (hbound : ∀ n, translationLength (hα.hyperbolic n) ≤ 1 / 2 ^ n) :
    Tendsto (fun n ↦ geodesicFlow (windingTimeSeq α n) (seqVector α n))
      atTop (𝓝 (wAlpha hα)) := by
  have hmat : Continuous fun t : ℝ ↦ (dilation t : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [coe_dilation, Matrix.of_apply] <;> fun_prop
  have hflow : Continuous fun p : ℝ × PSL(2, ℝ) ↦ geodesicFlow p.1 p.2 :=
    continuous_snd.mul (continuous_quot_mk.comp
      ((Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.2 hmat).comp continuous_fst))
  rw [wAlpha_def]
  exact hflow.continuousAt.tendsto.comp
    ((tendsto_windingTimeSeq_of_le hα hbound).prodMk_nhds (tendsto_seqVector hα))

/-- **Remark** (, universal cover identity): for every $n \ge 0$,
$\beta_n^{-1} g_{r_n}(\tilde v_n) \in h_{\mathbb{R}}(\tilde u_0)$. -/
theorem exists_horocycleFlow_eq_inv_betaProd_geodesicFlow (α : ℕ → PSL(2, ℝ)) (n : ℕ) : ∃ s : ℝ,
    (betaProd α n)⁻¹ * geodesicFlow (windingTimeSeq α n) (seqVector α n) =
      horocycleFlow s tildeU0 := by
  let w := (betaProd α n)⁻¹ * geodesicFlow (windingTimeSeq α n) (seqVector α n)
  have hw_infty : w • (∞ : OnePoint ℝ) = ∞ := by
    dsimp [w]; rw [mul_smul, ← forwardEndpoint_def, forwardEndpoint_geodesicFlow,
      forwardEndpoint_seqVector, inv_smul_smul]
  obtain ⟨s, r, hsr⟩ := exists_eq_upperRightHom_mul_dilation hw_infty
  have hbuse : busemann (∞ : OnePoint ℝ) UpperHalfPlane.I (w • UpperHalfPlane.I) = 0 := by
    rw [busemann_add (∞ : OnePoint ℝ) UpperHalfPlane.I ((betaProd α n)⁻¹ • UpperHalfPlane.I)
      (w • UpperHalfPlane.I),
      show busemann (∞ : OnePoint ℝ) UpperHalfPlane.I ((betaProd α n)⁻¹ • UpperHalfPlane.I) =
        -windingTimeSeq α n by rw [busemann_swap, windingTimeSeq_def],
      ← busemann_smul (betaProd α n), smul_inv_smul,
      show betaProd α n • (w • UpperHalfPlane.I) =
          geodesicLine (seqVector α n) (windingTimeSeq α n) by
        dsimp [w]
        rw [← mul_smul, mul_inv_cancel_left, ← basepoint_eq_smul_I, basepoint_geodesicFlow],
      ← forwardEndpoint_seqVector α n, ← basepoint_seqVector α n, basepoint_def,
      busemann_geodesicLine, sub_zero, neg_add_cancel]
  have hr : r = 0 := by
    rw [busemann_infty, UpperHalfPlane.I_im, Real.log_one, sub_zero] at hbuse
    have him : (w • UpperHalfPlane.I).im = Real.exp r := by
      rw [hsr, mul_smul, upperRightHom_smul, UpperHalfPlane.vadd_im, UpperHalfPlane.pslMk_smul,
        ← geodesicLine_one_eq_dilation_smul_I, geodesicLine_one_apply, UpperHalfPlane.mk_im]
    rwa [him, Real.log_exp] at hbuse
  exact ⟨s, by change w = horocycleFlow s tildeU0; rw [hsr, hr, dilation_zero,
    QuotientGroup.mk_one, mul_one, horocycleFlow_def, tildeU0_def, one_mul]⟩

/-- **Remark** (`arXiv:2604.02649`, ): if $\alpha_n \in \Gamma$ and
$\ell(\alpha_n) \le 2^{-n}$ for all $n \ge 0$, then $w_\alpha \in \overline{h_{\mathbb{R}} u_0}$
in $T^1 S$. -/
theorem surfProj_wAlpha_mem_closure_horocycleOrbit (Γ : Subgroup PSL(2, ℝ))
    {α : ℕ → PSL(2, ℝ)} (hα : IsNestedSequence α) (hsub : ∀ n, α n ∈ Γ)
    (hbound : ∀ n, translationLength (hα.hyperbolic n) ≤ 1 / 2 ^ n) :
    surfProj Γ (wAlpha hα) ∈ closure (horocycleOrbit Γ (surfProj Γ tildeU0)) := by
  refine mem_closure_of_tendsto (continuous_quotient_mk'.continuousAt.tendsto.comp
    (tendsto_geodesicFlow_seqVector hα hbound)) (Eventually.of_forall fun n ↦ ?_)
  obtain ⟨s, hs⟩ := exists_horocycleFlow_eq_inv_betaProd_geodesicFlow α n
  refine ⟨s, ?_⟩; dsimp only [Function.comp_def]
  rw [surfHorocycleFlow_surfProj, show geodesicFlow (windingTimeSeq α n) (seqVector α n) =
    betaProd α n * horocycleFlow s tildeU0 by rw [← hs, mul_inv_cancel_left]]
  exact (surfProj_smul Γ ⟨betaProd α n, betaProd_mem_of_mem hsub n⟩ _).symm

end Papers.arxiv_2604_02649
